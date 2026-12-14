#!/bin/sh
# Run from a Sextics formal/lean directory with HodgeComputer.Verify built.
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp -R "$packet/Proposal" "$out/"
cp "$packet/Audit.lean" "$out/"
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --version
  lean -j2 --root="$1" -o "$1/Proposal/KleinOrbit.olean" "$1/Proposal/KleinOrbit.lean"
  leanchecker --verbose Proposal.KleinOrbit
  lean --root="$1" "$1/Audit.lean"
' verify "$out"
