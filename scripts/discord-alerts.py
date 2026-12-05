#!/usr/bin/env python3
"""Announce atlas entries, accepted solves, and new discussion comments in Discord."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

STATE_KEY = 'notifications/discord-state.json'
DISCUSSION_PREFIX = 'notifications/discussion-comments/'
SITE = 'https://hodge.computer'
REPO = 'https://github.com/hodge-computer/sextics'
USER_AGENT = 'hodge.computer solve announcements'


def snapshot(index):
    records = index['records']
    return {'schemaVersion': 1,
            'instances': sorted(r['id'] for r in records),
            'solves': sorted(r['id'] for r in records
                             if r['formalStatus'] == 'proved')}


def validate_state(state):
    if state.get('schemaVersion') != 1:
        raise ValueError('Unsupported Discord notification state')
    for key in ('instances', 'solves'):
        if not isinstance(state.get(key), list) or not all(
                isinstance(x, str) and re.fullmatch(r'[A-Za-z0-9-]+', x) for x in state[key]):
            raise ValueError('Invalid Discord notification state')
    if not set(state['solves']) <= set(state['instances']):
        raise ValueError('Notification state contains an unknown solve')
    return state


def pending_events(index, state):
    """Retain past IDs across reorders, edits, rollbacks, and repeated deployments."""
    current = snapshot(index)
    added = set(current['instances']) - set(state['instances'])
    solved = set(current['solves']) - set(state['solves'])
    events = []
    for number, record in enumerate(index['records'], 1):
        rid = record['id']
        # An entry introduced already solved gets one solve announcement.
        if rid in solved:
            events.append(('solve', number, record))
        elif rid in added:
            events.append(('instance', number, record))
    return events


def payload(kind, number, record, site):
    rid = record['id']
    title = record['title']
    embed = {'title': f'{"New solve" if kind == "solve" else "New atlas instance"} · {number:02d}',
             'description': title, 'url': f'{SITE}/#case/{rid}',
             'color': 0x6ECCA8 if kind == 'solve' else 0x9CBCE4}
    if kind == 'solve':
        full = json.loads((site / record['path']).read_text())
        login = full['credit']['githubLogin']
        pr = full['pullRequest']
        if not re.fullmatch(r'[A-Za-z0-9-]+', login) or pr['url'] != f'{REPO}/pull/{int(pr["number"])}':
            raise ValueError('Invalid solve attribution or PR link')
        embed['fields'] = [
            {'name': 'Contributor', 'value': f'[`{login}`](https://github.com/{login})', 'inline': True},
            {'name': 'Accepted proof', 'value': f'[PR #{pr["number"]}]({pr["url"]})', 'inline': True}]
    else:
        embed['fields'] = [{'name': 'Open target', 'value': f'[Explore and discuss]({SITE}/#case/{rid}/discussion)'}]
    return {'embeds': [embed], 'allowed_mentions': {'parse': []}}


def s3_read(bucket, key, *, optional=False):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'object.json'
        result = subprocess.run(['aws', 's3api', 'get-object', '--bucket', bucket,
                                 '--key', key, str(path)], capture_output=True, text=True)
        if result.returncode:
            if optional and '(NoSuchKey)' in result.stderr:
                return None
            raise RuntimeError(f'Could not read notification input s3://{bucket}/{key}')
        return json.loads(path.read_text())


def s3_write(bucket, state, *, key=STATE_KEY):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'state.json'
        path.write_text(json.dumps(state, indent=2) + '\n')
        subprocess.run(['aws', 's3api', 'put-object', '--bucket', bucket, '--key', key,
                        '--body', str(path), '--server-side-encryption', 'AES256',
                        '--content-type', 'application/json', '--cache-control', 'no-store'],
                       check=True, stdout=subprocess.DEVNULL)


def s3_delete(bucket, key):
    if not re.fullmatch(r'notifications/discussion-comments/[0-9]+\.json', key):
        raise ValueError('Refusing to delete unexpected S3 notification key')
    subprocess.run(['aws', 's3api', 'delete-object', '--bucket', bucket, '--key', key],
                   check=True, stdout=subprocess.DEVNULL)


def s3_list(bucket, prefix=DISCUSSION_PREFIX):
    keys = []
    token = None
    while True:
        cmd = ['aws', 's3api', 'list-objects-v2', '--bucket', bucket, '--prefix', prefix]
        if token is not None:
            cmd.extend(['--continuation-token', token])
        output = subprocess.check_output(cmd, text=True)
        page = json.loads(output) if output.strip() else {}
        keys.extend(item['Key'] for item in page.get('Contents', []))
        if not page.get('IsTruncated'):
            return keys
        token = page['NextContinuationToken']


def webhook_endpoint(webhook, *, suffix='', query=''):
    url = urllib.parse.urlsplit(webhook)
    if (url.scheme != 'https' or url.netloc != 'discord.com' or
            not re.fullmatch(r'/api(?:/v\d+)?/webhooks/\d+/[A-Za-z0-9._-]+', url.path)):
        raise ValueError('Expected a Discord incoming webhook URL')
    return urllib.parse.urlunsplit((url.scheme, url.netloc, url.path.rstrip('/') + suffix, query, ''))


def send(webhook, message):
    # wait=true confirms Discord saved the message; never print the secret URL.
    endpoint = webhook_endpoint(webhook, query='wait=true')
    request = urllib.request.Request(endpoint, json.dumps(message).encode(),
                                     {'Content-Type': 'application/json',
                                      'User-Agent': USER_AGENT})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                result = json.load(response)
            message_id = result.get('id')
            if not isinstance(message_id, str) or not re.fullmatch(r'[0-9]+', message_id):
                raise RuntimeError('Discord did not confirm a saved message')
            return message_id
        except urllib.error.HTTPError as error:
            if error.code == 429 and attempt < 3:
                delay = min(60, max(1, float(json.loads(error.read()).get('retry_after', 5))))
                time.sleep(delay)
                continue
            raise RuntimeError(f'Discord rejected the announcement (HTTP {error.code})') from None
        except (urllib.error.URLError, TimeoutError):
            # Delivery may already have occurred. Do not blindly duplicate it.
            raise RuntimeError('Discord delivery could not be confirmed; inspect the channel before retrying') from None


def delete_message(webhook, message_id):
    if not isinstance(message_id, str) or not re.fullmatch(r'[0-9]+', message_id):
        raise ValueError('Invalid Discord message ID')
    # Never print the secret webhook URL.
    endpoint = webhook_endpoint(webhook, suffix=f'/messages/{message_id}')
    request = urllib.request.Request(endpoint, method='DELETE',
                                     headers={'User-Agent': USER_AGENT})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=30):
                return 'deleted'
        except urllib.error.HTTPError as error:
            if error.code == 404:
                return 'already-deleted'
            if error.code == 429 and attempt < 3:
                delay = min(60, max(1, float(json.loads(error.read()).get('retry_after', 5))))
                time.sleep(delay)
                continue
            raise RuntimeError(f'Discord rejected message deletion (HTTP {error.code})') from None
        except (urllib.error.URLError, TimeoutError):
            raise RuntimeError('Discord message deletion could not be confirmed; retry safely') from None


def wait_for_site(site):
    expected = json.loads((site / 'assets/atlas/index.json').read_text())
    for attempt in range(40):
        try:
            with urllib.request.urlopen(f'{SITE}/assets/atlas/index.json?announcement={time.time_ns()}',
                                        timeout=10) as response:
                if json.load(response) == expected:
                    return
        except (OSError, ValueError):
            pass
        time.sleep(3)
    raise RuntimeError('The deployed atlas is not visible yet; retry deployment to send pending alerts')


def announce(index, state, site, deliver, save):
    for kind, number, record in pending_events(index, state):
        deliver(payload(kind, number, record, site))
        rid = record['id']
        state['instances'] = sorted(set(state['instances']) | {rid})
        if kind == 'solve':
            state['solves'] = sorted(set(state['solves']) | {rid})
        save(state)
        print(f'Announced {kind}: {rid}', flush=True)


def discussion_payload(event, site):
    """Use the event only as data; never evaluate or relay the comment body."""
    if event.get('action') != 'created':
        return None
    if event.get('repository', {}).get('full_name') != 'hodge-computer/sextics':
        raise ValueError('Unexpected discussion repository')
    comment, discussion = event['comment'], event['discussion']
    comment_id, number = comment['id'], discussion['number']
    if any(type(value) is not int or value <= 0 for value in (comment_id, number)):
        raise ValueError('Invalid discussion or comment ID')
    url = f'{REPO}/discussions/{number}#discussioncomment-{comment_id}'
    if comment.get('html_url') != url:
        raise ValueError('Unexpected discussion comment URL')
    login = comment['user']['login']
    if not isinstance(login, str) or not re.fullmatch(r'[A-Za-z0-9-]+(?:\[bot\])?', login):
        raise ValueError('Invalid discussion author')
    mapping = json.loads((site / 'discussions/index.json').read_text())
    if mapping['repository'] != 'hodge-computer/sextics':
        raise ValueError('Unexpected discussion mapping repository')
    matches = [rid for rid, thread in mapping['instances'].items() if thread['number'] == number]
    if len(matches) > 1:
        raise ValueError('Ambiguous discussion mapping')
    heading = 'New discussion comment'
    title = discussion['title']
    if matches:
        rid = matches[0]
        catalogue = json.loads((site / 'data/catalogue.json').read_text())['instanceIds']
        if rid not in catalogue:
            raise ValueError('Discussion instance is absent from the atlas')
        atlas_number = catalogue.index(rid) + 1
        heading += f' · {atlas_number:02d}'
        url = f'{SITE}/#case/{rid}/discussion/{comment_id}'
    # Titles of non-atlas discussions are user content. Render them as text.
    title = re.sub(r'([\\`*_~|\[\]()<>])', r'\\\1', ' '.join(title.split())[:512])
    return comment_id, {
        'embeds': [{'title': heading, 'description': title, 'url': url,
                    'color': 0xB6A0D6,
                    'fields': [{'name': 'Commenter', 'value': f'`{login}`', 'inline': True},
                               {'name': 'Discussion', 'value': f'[Read comment]({url})', 'inline': True}]}],
        'allowed_mentions': {'parse': []},
    }


def validate_discussion_record(record, comment_id):
    if (not isinstance(record, dict) or record.get('schemaVersion') != 1 or
            record.get('commentId') != comment_id or
            not isinstance(record.get('discordMessageId'), str) or
            not re.fullmatch(r'[0-9]+', record['discordMessageId'])):
        raise ValueError('Invalid discussion notification state')
    return record['discordMessageId']


def announce_discussion(event, site, deliver, read, save):
    item = discussion_payload(event, site)
    if item is None:
        print('No new discussion comment to announce.')
        return
    comment_id, message = item
    # Separate keys let unrelated comments arrive concurrently without losing state.
    key = f'{DISCUSSION_PREFIX}{comment_id}.json'
    prior = read(key)
    if prior is not None:
        validate_discussion_record(prior, comment_id)
        print(f'Discussion comment already announced: {comment_id}')
        return
    message_id = deliver(message)
    save(key, {'schemaVersion': 1, 'commentId': comment_id, 'discordMessageId': message_id})
    print(f'Announced discussion comment: {comment_id}', flush=True)


def delete_discussion(event, remove_message, read, remove_key):
    if event.get('action') != 'deleted':
        return
    if event.get('repository', {}).get('full_name') != 'hodge-computer/sextics':
        raise ValueError('Unexpected discussion repository')
    comment_id = event['comment']['id']
    if type(comment_id) is not int or comment_id <= 0:
        raise ValueError('Invalid discussion comment ID')
    key = f'{DISCUSSION_PREFIX}{comment_id}.json'
    prior = read(key)
    if prior is None:
        print(f'No recorded Discord alert for deleted comment: {comment_id}')
        return
    message_id = validate_discussion_record(prior, comment_id)
    status = remove_message(message_id)
    remove_key(key)
    print(f'Removed Discord alert for deleted comment {comment_id} ({status})', flush=True)


def handle_discussion_event(event, site, deliver, remove_message, read, save, remove_key):
    action = event.get('action')
    if action == 'created':
        announce_discussion(event, site, deliver, read, save)
    elif action == 'deleted':
        delete_discussion(event, remove_message, read, remove_key)
    else:
        print(f'Ignoring discussion comment action: {action}')


def gh_graphql(query, variables):
    cmd = ['gh', 'api', 'graphql', '-f', f'query={query}']
    for name, value in variables.items():
        if value is not None:
            cmd.extend(['-f', f'{name}={value}'])
    data = json.loads(subprocess.check_output(cmd, text=True))
    if data.get('errors'):
        raise RuntimeError(f'GitHub GraphQL query failed: {data["errors"]}')
    return data['data']


def live_discussion_comment_ids():
    """Return every live discussion comment and reply databaseId in hodge-computer/sextics."""
    discussions_query = '''
    query($after: String) {
      repository(owner: "hodge-computer", name: "sextics") {
        discussions(first: 20, after: $after) {
          pageInfo { hasNextPage endCursor }
          nodes {
            id
            comments(first: 50) {
              pageInfo { hasNextPage endCursor }
              nodes {
                id
                databaseId
                replies(first: 30) {
                  pageInfo { hasNextPage endCursor }
                  nodes { databaseId }
                }
              }
            }
          }
        }
      }
    }'''
    comments_query = '''
    query($id: ID!, $after: String) {
      node(id: $id) {
        ... on Discussion {
          comments(first: 50, after: $after) {
            pageInfo { hasNextPage endCursor }
            nodes {
              id
              databaseId
              replies(first: 30) {
                pageInfo { hasNextPage endCursor }
                nodes { databaseId }
              }
            }
          }
        }
      }
    }'''
    replies_query = '''
    query($id: ID!, $after: String) {
      node(id: $id) {
        ... on DiscussionComment {
          replies(first: 50, after: $after) {
            pageInfo { hasNextPage endCursor }
            nodes { databaseId }
          }
        }
      }
    }'''
    live_ids = set()

    def collect_replies(comment_node):
        conn = comment_node['replies']
        while True:
            for reply in conn['nodes']:
                live_ids.add(int(reply['databaseId']))
            if not conn['pageInfo']['hasNextPage']:
                break
            conn = gh_graphql(replies_query, {'id': comment_node['id'],
                                              'after': conn['pageInfo']['endCursor']})['node']['replies']

    cursor = None
    while True:
        conn = gh_graphql(discussions_query, {'after': cursor})['repository']['discussions']
        for disc in conn['nodes']:
            c_conn = disc['comments']
            while True:
                for comment in c_conn['nodes']:
                    live_ids.add(int(comment['databaseId']))
                    collect_replies(comment)
                if not c_conn['pageInfo']['hasNextPage']:
                    break
                c_conn = gh_graphql(comments_query, {'id': disc['id'],
                                                     'after': c_conn['pageInfo']['endCursor']})['node']['comments']
        if not conn['pageInfo']['hasNextPage']:
            break
        cursor = conn['pageInfo']['endCursor']
    return live_ids


def reconcile_discussions(live_ids, list_keys, read, remove_message, remove_key):
    if not live_ids:
        raise RuntimeError('Refusing to reconcile against an empty live discussion comment set')
    keys = sorted(list_keys())
    removed = 0
    for key in keys:
        match = re.fullmatch(r'notifications/discussion-comments/([0-9]+)\.json', key)
        if not match:
            continue
        comment_id = int(match.group(1))
        if comment_id in live_ids:
            continue
        prior = read(key)
        if prior is None:
            continue
        message_id = validate_discussion_record(prior, comment_id)
        status = remove_message(message_id)
        remove_key(key)
        removed += 1
        print(f'Reconciled deleted comment {comment_id} (message {message_id}: {status})', flush=True)
    print(f'Reconciled {removed} orphaned discussion alerts out of {len(keys)} receipts.', flush=True)
    return removed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('prepare', 'send', 'discussion', 'reconcile'))
    parser.add_argument('--bucket', required=True)
    parser.add_argument('--site', type=Path, required=True)
    args = parser.parse_args()
    webhook = os.environ.get('DISCORD_SOLVE_WEBHOOK_URL', '')
    if not webhook:
        print('Discord notifications are disabled: repository secret is not configured.')
        return
    if args.phase == 'discussion':
        if os.environ.get('GITHUB_EVENT_NAME') != 'discussion_comment':
            raise ValueError('Expected a GitHub discussion_comment event')
        event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
        handle_discussion_event(
            event, args.site,
            lambda message: send(webhook, message),
            lambda message_id: delete_message(webhook, message_id),
            lambda key: s3_read(args.bucket, key, optional=True),
            lambda key, value: s3_write(args.bucket, value, key=key),
            lambda key: s3_delete(args.bucket, key))
        return
    if args.phase == 'reconcile':
        reconcile_discussions(
            live_discussion_comment_ids(),
            lambda: s3_list(args.bucket, DISCUSSION_PREFIX),
            lambda key: s3_read(args.bucket, key, optional=True),
            lambda message_id: delete_message(webhook, message_id),
            lambda key: s3_delete(args.bucket, key))
        return
    state = s3_read(args.bucket, STATE_KEY, optional=True)
    if args.phase == 'prepare':
        if state is None:
            # First activation starts from what is already live, before upload.
            # Persist it now so a failed first send can be retried safely.
            state = snapshot(s3_read(args.bucket, 'assets/atlas/index.json'))
            s3_write(args.bucket, validate_state(state))
            print('Initialized notifications from the existing published atlas.')
        else:
            validate_state(state)
        return
    if state is None:
        raise RuntimeError('Notification baseline was not prepared before deployment')
    validate_state(state)
    index = json.loads((args.site / 'assets/atlas/index.json').read_text())
    if pending_events(index, state):
        wait_for_site(args.site)
        announce(index, state, args.site, lambda message: send(webhook, message),
                 lambda value: s3_write(args.bucket, value))
    else:
        print('No new atlas entries or accepted solves to announce.')


if __name__ == '__main__':
    main()
