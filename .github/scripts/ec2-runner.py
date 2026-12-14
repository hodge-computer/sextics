#!/usr/bin/env python3
"""Launch and tear down ephemeral, single-job AWS EC2 GitHub Actions runners."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

SUPPORTED_AZS = ("us-east-1a", "us-east-1b", "us-east-1c", "us-east-1d", "us-east-1f")
MANAGED_TAG_KEY = "ManagedBy"
MANAGED_TAG_VALUE = "sextics-ci-runner"
FALLBACK_RUNNER_URL = (
    "https://github.com/actions/runner/releases/download/"
    "v2.339.0/actions-runner-linux-x64-2.339.0.tar.gz"
)


def run(cmd, *, env=None, check=True):
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def gh_env():
    token = os.environ.get("RUNNER_ADMIN_PAT", "").strip()
    if not token:
        raise RuntimeError("RUNNER_ADMIN_PAT environment variable is required")
    env = os.environ.copy()
    env["GH_TOKEN"] = token
    return env


def latest_ubuntu_ami(region):
    out = run([
        "aws", "ec2", "describe-images",
        "--region", region,
        "--owners", "099720109477",
        "--filters",
        "Name=name,Values=ubuntu/images/hvm-ssd-gp3/ubuntu-noble-24.04-amd64-server-*",
        "Name=state,Values=available",
        "--query", "sort_by(Images, &CreationDate)[-1].ImageId",
        "--output", "text",
    ]).stdout.strip()
    if not out or out == "None":
        raise RuntimeError("Could not resolve latest Ubuntu 24.04 AMI")
    return out


def latest_runner_url(env):
    proc = run([
        "gh", "api", "repos/actions/runner/releases/latest",
        "--jq",
        '.assets[] | select(.name | test("^actions-runner-linux-x64-[0-9].*\\\\.tar\\\\.gz$")) | .browser_download_url',
    ], env=env, check=False)
    url = proc.stdout.strip().splitlines()[0] if proc.stdout.strip() else ""
    return url if url.startswith("https://") else FALLBACK_RUNNER_URL


def candidate_subnets(region):
    raw = run([
        "aws", "ec2", "describe-subnets",
        "--region", region,
        "--filters", "Name=default-for-az,Values=true",
        "--query", "Subnets[*].{Id:SubnetId,AZ:AvailabilityZone}",
        "--output", "json",
    ]).stdout
    subnets = json.loads(raw)
    by_az = {s["AZ"]: s["Id"] for s in subnets}
    return [(az, by_az[az]) for az in SUPPORTED_AZS if az in by_az]


def build_userdata(*, repo, reg_token, runner_name, runner_label, runner_url, max_minutes):
    return f"""#!/usr/bin/env bash
set -euo pipefail
exec > >(tee -a /var/log/sextics-runner-init.log /dev/console) 2>&1

# Hard belt-and-suspenders cap: self-shutdown (and terminate via InstanceInitiatedShutdownBehavior=terminate).
shutdown -h +{int(max_minutes)} "Hard CI runtime safety cap reached" &

cleanup_userdata() {{
  rm -f /var/lib/cloud/instances/*/user-data* /var/lib/cloud/instance/user-data* || true
}}
trap cleanup_userdata EXIT

export DEBIAN_FRONTEND=noninteractive
apt-get update -y
if ! apt-cache show gh >/dev/null 2>&1; then
  apt-get install -y --no-install-recommends software-properties-common
  add-apt-repository -y universe
  apt-get update -y
fi
apt-get install -y --no-install-recommends \\
  docker.io curl git jq zstd tar xz-utils ca-certificates gnupg unzip gh iptables \\
  python3 python3-venv zlib1g libssl3 libffi8 libsqlite3-0 libbz2-1.0 liblzma5

systemctl enable --now docker

useradd -m -s /bin/bash runner
usermod -aG docker runner

# Block EC2 metadata access for the non-root runner user so user-data cannot be read post-boot.
iptables -I OUTPUT -m owner --uid-owner runner -d 169.254.169.254/32 -j REJECT || true

RUNNER_DIR=/home/runner/actions-runner
mkdir -p "$RUNNER_DIR"
curl -fsSL {json.dumps(runner_url)} -o /tmp/actions-runner.tar.gz
tar xzf /tmp/actions-runner.tar.gz -C "$RUNNER_DIR"
rm -f /tmp/actions-runner.tar.gz
chown -R runner:runner /home/runner

"$RUNNER_DIR/bin/installdependencies.sh" || true
docker pull ubuntu:24.04 || true
su - runner -c "docker info >/dev/null"

REG_TOKEN={json.dumps(reg_token)}
su - runner -c "cd '$RUNNER_DIR' && ./config.sh --url 'https://github.com/{repo}' --token '$REG_TOKEN' --name '{runner_name}' --labels '{runner_label}' --ephemeral --unattended --disableupdate"

cleanup_userdata
unset REG_TOKEN

# Run exactly one job (--ephemeral exits immediately afterward), then self-terminate.
set +e
su - runner -c "cd '$RUNNER_DIR' && ./run.sh"
set -e
shutdown -h now
"""


def find_instances(region, *, run_id, job_tag, explicit_id=""):
    ids = set()
    if explicit_id:
        ids.add(explicit_id)
    raw = run([
        "aws", "ec2", "describe-instances",
        "--region", region,
        "--filters",
        f"Name=tag:{MANAGED_TAG_KEY},Values={MANAGED_TAG_VALUE}",
        f"Name=tag:RunId,Values={run_id}",
        f"Name=tag:JobTag,Values={job_tag}",
        "Name=instance-state-name,Values=pending,running,stopping,stopped",
        "--query", "Reservations[*].Instances[*].InstanceId",
        "--output", "json",
    ]).stdout
    for group in json.loads(raw):
        for iid in group:
            if iid:
                ids.add(iid)
    return sorted(ids)


def terminate_instances(region, instance_ids):
    if not instance_ids:
        print("No running managed EC2 instances found to terminate.", flush=True)
        return
    print(f"Terminating EC2 instance(s): {', '.join(instance_ids)}", flush=True)
    run(["aws", "ec2", "terminate-instances", "--region", region, "--instance-ids", *instance_ids])


def remove_github_runner(repo, runner_name, env):
    if not runner_name:
        return
    proc = run(
        ["gh", "api", f"repos/{repo}/actions/runners?name={runner_name}", "--jq", ".runners[].id"],
        env=env,
        check=False,
    )
    for rid in proc.stdout.strip().splitlines():
        rid = rid.strip()
        if rid.isdigit():
            print(f"Removing GitHub runner registration id={rid} ({runner_name})", flush=True)
            run(["gh", "api", "-X", "DELETE", f"repos/{repo}/actions/runners/{rid}"], env=env, check=False)


def cmd_start(args):
    env = gh_env()
    runner_label = f"ephemeral-{args.job_tag}-{args.run_id}-{args.run_attempt}"
    runner_name = f"sextics-{args.job_tag}-{args.run_id}-{args.run_attempt}"

    reg_token = run(
        ["gh", "api", "-X", "POST", f"repos/{args.repo}/actions/runners/registration-token", "--jq", ".token"],
        env=env,
    ).stdout.strip()
    if not reg_token:
        raise RuntimeError("Failed to mint GitHub runner registration token")
    print(f"::add-mask::{reg_token}", flush=True)

    ami_id = latest_ubuntu_ami(args.region)
    runner_url = latest_runner_url(env)
    subnets = candidate_subnets(args.region)
    if not subnets:
        raise RuntimeError(f"No default subnets found in supported AZs: {SUPPORTED_AZS}")

    userdata = build_userdata(
        repo=args.repo,
        reg_token=reg_token,
        runner_name=runner_name,
        runner_label=runner_label,
        runner_url=runner_url,
        max_minutes=args.max_minutes,
    )
    block_devices = json.dumps([{
        "DeviceName": "/dev/sda1",
        "Ebs": {
            "VolumeSize": args.disk_gb,
            "VolumeType": "gp3",
            "DeleteOnTermination": True,
        },
    }])
    tags = [
        {"Key": "Name", "Value": runner_name},
        {"Key": MANAGED_TAG_KEY, "Value": MANAGED_TAG_VALUE},
        {"Key": "RunId", "Value": str(args.run_id)},
        {"Key": "RunAttempt", "Value": str(args.run_attempt)},
        {"Key": "JobTag", "Value": args.job_tag},
        {"Key": "RunnerLabel", "Value": runner_label},
    ]
    tag_specs = json.dumps([
        {"ResourceType": "instance", "Tags": tags},
        {"ResourceType": "volume", "Tags": tags},
    ])

    instance_id = ""
    last_err = None
    with tempfile.TemporaryDirectory(prefix="sextics-runner-ud-") as td:
        ud_path = os.path.join(td, "userdata.sh")
        with open(ud_path, "w") as f:
            f.write(userdata)
        os.chmod(ud_path, 0o600)
        for az, subnet_id in subnets:
            print(f"Launching {args.instance_type} in {az} ({subnet_id}) using {ami_id}...", flush=True)
            proc = run([
                "aws", "ec2", "run-instances",
                "--region", args.region,
                "--image-id", ami_id,
                "--instance-type", args.instance_type,
                "--subnet-id", subnet_id,
                "--security-group-ids", args.security_group,
                "--block-device-mappings", block_devices,
                "--instance-initiated-shutdown-behavior", "terminate",
                "--metadata-options", "HttpEndpoint=enabled,HttpTokens=required,HttpPutResponseHopLimit=1",
                "--tag-specifications", tag_specs,
                "--user-data", f"file://{ud_path}",
                "--query", "Instances[0].InstanceId",
                "--output", "text",
            ], check=False)
            if proc.returncode == 0 and proc.stdout.strip().startswith("i-"):
                instance_id = proc.stdout.strip()
                print(f"Launched EC2 instance {instance_id} in {az}.", flush=True)
                break
            last_err = proc.stderr.strip() or proc.stdout.strip()
            print(f"AZ {az} launch failed ({last_err}); trying next AZ...", flush=True)

    if not instance_id:
        raise RuntimeError(f"Failed to launch {args.instance_type} in any supported AZ: {last_err}")

    # Persist outputs immediately so even a timeout/cancel lets stop-runner know the instance_id.
    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a") as f:
            print(f"instance_id={instance_id}", file=f)
            print(f"runner_label={runner_label}", file=f)
            print(f"runner_name={runner_name}", file=f)

    # Wait for the ephemeral runner to register and report status=online on GitHub.
    time.sleep(5)
    deadline = time.monotonic() + args.ready_timeout
    try:
        while time.monotonic() < deadline:
            st_proc = run([
                "aws", "ec2", "describe-instances",
                "--region", args.region,
                "--instance-ids", instance_id,
                "--query", "Reservations[0].Instances[0].State.Name",
                "--output", "text",
            ], check=False)
            state = st_proc.stdout.strip() if st_proc.returncode == 0 else ""
            if state in ("shutting-down", "terminated", "stopping", "stopped"):
                raise RuntimeError(f"EC2 instance {instance_id} entered state '{state}' before runner came online")

            proc = run(
                ["gh", "api", f"repos/{args.repo}/actions/runners?name={runner_name}"],
                env=env,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                runners = json.loads(proc.stdout).get("runners", [])
                for r in runners:
                    if r.get("name") == runner_name and r.get("status") == "online":
                        print(f"Runner {runner_name} ({instance_id}) is online and ready.", flush=True)
                        return
            time.sleep(5)
        raise RuntimeError(f"Timed out after {args.ready_timeout}s waiting for runner {runner_name} ({instance_id}) to come online")
    except Exception:
        print(f"Boot failed; terminating {instance_id} to avoid orphan billing...", flush=True)
        terminate_instances(args.region, [instance_id])
        remove_github_runner(args.repo, runner_name, env)
        raise


def cmd_stop(args):
    ids = find_instances(args.region, run_id=args.run_id, job_tag=args.job_tag, explicit_id=args.instance_id)
    terminate_instances(args.region, ids)
    if args.runner_name and os.environ.get("RUNNER_ADMIN_PAT", "").strip():
        remove_github_runner(args.repo, args.runner_name, gh_env())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_start = sub.add_parser("start")
    p_start.add_argument("--repo", required=True)
    p_start.add_argument("--run-id", required=True)
    p_start.add_argument("--run-attempt", required=True)
    p_start.add_argument("--job-tag", required=True)
    p_start.add_argument("--security-group", required=True)
    p_start.add_argument("--instance-type", default="r7i.8xlarge")
    p_start.add_argument("--disk-gb", type=int, default=200)
    p_start.add_argument("--max-minutes", type=int, default=660)
    p_start.add_argument("--ready-timeout", type=int, default=420)
    p_start.add_argument("--region", default="us-east-1")

    p_stop = sub.add_parser("stop")
    p_stop.add_argument("--repo", required=True)
    p_stop.add_argument("--run-id", required=True)
    p_stop.add_argument("--run-attempt", required=True)
    p_stop.add_argument("--job-tag", required=True)
    p_stop.add_argument("--instance-id", default="")
    p_stop.add_argument("--runner-name", default="")
    p_stop.add_argument("--region", default="us-east-1")

    args = parser.parse_args()
    if args.cmd == "start":
        cmd_start(args)
    else:
        cmd_stop(args)


if __name__ == "__main__":
    main()
