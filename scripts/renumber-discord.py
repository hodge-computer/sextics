"""Replace atlas numbers with stable IDs in historical Discord announcements."""

import argparse
from dataclasses import dataclass
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import time
import urllib.request

CHANNEL = '1562094352262758461'
SITE = 'https://hodge.computer'
# Only the reviewed comment deliveries and manually identified announcements may be edited.
LAST_COMMENT = 20583050
RECEIPTS = '72b9b3a6e3f59adf30f1f9397d1fd7ce68d532409ee5227219b8657a558364d2'
# Historical references from the 89-entry catalogue, independent of today's ordering.
ORIGINAL_NUMBERS = {
    'fixed-witness-hesse-cofactor-d4-rational': 18,
    'klein-rational': 42,
    'cycle-three': 54,
    'mixed-biweight': 55,
    'off-paired': 56,
    'mixed-polar': 57,
    'dense-rational': 58,
    'cycle-q2': 60,
    'holdout-bundle': 61,
    'reflection-coupled-fano': 62,
    'cyclic-triple-fano': 63,
    'split-ternary-q2': 64,
    'polarized-k3-remainder': 66,
    'klein-coupled-character': 67,
    'symmetric-sextic-residual': 68,
    'rank-one-biquartic': 69,
    'four-plus-two-residual': 71,
    'quadric-contact-residual': 72,
    'one-reflection-skew': 74,
    'holdout-moving-branch': 75,
    'reflection-coupled-residual': 77,
    'cyclic-triple-residual': 78,
    'short-power-presentation': 79,
    'quadratic-cubic-pullback': 80,
    'eight-plane-configuration': 81,
    'diagonal-permutation': 82,
    'klein-conjugate-invariant': 83,
    'short-power-five': 84,
    'reflection-k3-swap': 85,
    'triple-deck-k3': 86,
    'cycle-hesse': 87,
    'fourth-conic': 88,
    'klein-exchange-fixed': 89,
}
# The original sender kept no delivery receipts for these two kinds of alert.
INSTANCES = {
    77: '1562111780002730025',
    78: '1562111784100429987',
    79: '1562482866179412133',
    80: '1562482872000978975',
    81: '1562482875897483307',
    82: '1562482882230886471',
    83: '1578615879451545622',
    84: '1584389335652901016',
    85: '1584389343609364481',
    86: '1584389348126629960',
    87: '1584389352623046769',
    88: '1584389357039657072',
    89: '1584389361007329415',
}
SOLVES = {
    54: '1562275328037097484',
    55: '1562430814325706754',
    56: '1582988302070325421',
    57: '1562617863284457574',
    60: '1582124044331782217',
    61: '1562216631621517323',
    63: '1562111775850369157',
    64: '1562200818650845215',
    68: '1574480916871512155',
    71: '1577481107107225661',
    72: '1580706564371779646',
    75: '1562456665431744533',
    83: '1582828573650063474',
    84: '1584530467871395851',
    86: '1584530208428527720',
    89: '1584529891057991852',
}


class Stop(Exception):
    """Only report errors which do not contain secrets or remote content."""


def require(ok, reason):
    if not ok:
        raise Stop(reason)


def digest(lines):
    return hashlib.sha256(''.join(line + '\n' for line in lines).encode()).hexdigest()


@dataclass(frozen=True)
class Alert:
    message: str
    kind: str
    number: int = 0
    comment: int = 0


def inventory(folder):
    pairs = []
    for path in folder.glob('*.json'):
        item = json.loads(path.read_text())
        cid, mid = item['commentId'], item['discordMessageId']
        require(item['schemaVersion'] == 1 and path.name == f'{cid}.json'
                and type(cid) is int and re.fullmatch(r'[0-9]+', mid), 'Invalid receipt')
        pairs.append((cid, mid))
    # New receipts can arrive during a retry. Verify them without extending write access.
    reviewed = sorted((cid, mid) for cid, mid in pairs if cid <= LAST_COMMENT)
    require(digest(f'{cid} {mid}' for cid, mid in reviewed) == RECEIPTS,
            'Comment deliveries changed. Refresh the inventory before applying.')
    alerts = [Alert(mid, 'New atlas instance', number) for number, mid in INSTANCES.items()]
    alerts += [Alert(mid, 'New solve', number) for number, mid in SOLVES.items()]
    alerts += [Alert(mid, 'New discussion comment', comment=cid) for cid, mid in pairs]
    require(len(alerts) == len({a.message for a in alerts}), 'Duplicate message ID')
    return sorted(alerts, key=lambda a: int(a.message))


def check_live(ids):
    with urllib.request.urlopen(f'{SITE}/assets/atlas/index.json?discord-check={time.time_ns()}',
                                timeout=20) as response:
        published = [r['id'] for r in json.load(response)['records']]
    require(published == ids, 'The published atlas does not match this revision.')


class Webhook:
    def __init__(self, url):
        match = re.fullmatch(r'https://discord\.com/api/(?:v\d+/)?webhooks/(\d+)/([\w.-]+)', url)
        require(match, 'Missing or invalid Discord webhook')
        self.id = match[1]
        self.path = f'/api/v10/webhooks/{self.id}/{match[2]}/messages/'
        self.conn = http.client.HTTPSConnection('discord.com', timeout=25)
        self.ready = 0

    def request(self, mid, embed=None):
        # The only write is an edit of one existing embed. Never follow redirects.
        method = 'GET' if embed is None else 'PATCH'
        body = None if embed is None else json.dumps({'embeds': [embed]})
        headers = {'User-Agent': 'DiscordBot (https://hodge.computer, 1.0)',
                   'Content-Type': 'application/json'}
        for attempt in range(6):
            time.sleep(max(0, self.ready - time.monotonic()))
            try:
                self.conn.request(method, self.path + mid, body, headers)
                response = self.conn.getresponse()
                raw = response.read()
                if response.getheader('X-RateLimit-Remaining') == '0':
                    self.ready = time.monotonic() + float(response.getheader('X-RateLimit-Reset-After', 1)) + .1
                if response.status == 429:
                    delay = response.getheader('Retry-After') or json.loads(raw)['retry_after']
                    self.ready = max(self.ready, time.monotonic() + float(delay) + .1)
                    continue
                if response.status == 200:
                    return json.loads(raw)
                if response.status < 500:
                    raise Stop(f'{method} rejected (HTTP {response.status})')
            except (OSError, http.client.HTTPException, ValueError):
                self.conn.close()
            # If a PATCH may have taken effect, read it back instead of resending.
            if embed is not None:
                return None
            time.sleep(2 ** attempt)
        raise Stop(f'{method} retry limit reached')


def inspect(alert, message, webhook_id, ids):
    require(message['id'] == alert.message and message['channel_id'] == CHANNEL
            and message['webhook_id'] == webhook_id, 'Unexpected message, channel or webhook')
    require(not message['content'] and not message['attachments'] and not message.get('components')
            and len(message['embeds']) == 1, 'Unexpected message layout')
    # Preserve the exact source fields, including older descriptions and links.
    # Discord also returns read-only metadata, which is not part of an edit.
    embed = message['embeds'][0]
    require(embed.get('type', 'rich') == 'rich'
            and not any(embed.get(k) for k in ('image', 'thumbnail', 'author', 'footer', 'timestamp', 'flags')),
            'Unexpected embed layout')
    source = {k: embed[k] for k in ('title', 'url', 'description', 'color', 'fields')}
    rid = source['url'].removeprefix(SITE + '/#case/').split('/')[0]
    require(rid in ids, 'Unrecognized atlas target')
    url = SITE + '/#case/' + rid
    if alert.comment:
        url += f'/discussion/{alert.comment}'
    require(source['url'] == url, 'Unexpected stable link or comment ID')
    desired = f'{alert.kind} · `{rid}`'
    if alert.comment > LAST_COMMENT:
        require(source['title'] == desired, 'A later alert needs review')
    else:
        old = ORIGINAL_NUMBERS.get(rid)
        require(old is not None, 'Unreviewed historical target')
        if not alert.comment:
            require(old == alert.number, 'Wrong instance for announcement')
        original = f'{alert.kind} · {old:02d}'
        require(source['title'] in (original, desired), 'Unexpected title or number')
    return source, dict(source, title=desired)


def migrate(hook, alerts, ids, apply):
    require(ORIGINAL_NUMBERS.keys() <= set(ids), 'A historical target is missing from the atlas.')

    def read(alert):
        return inspect(alert, hook.request(alert.message), hook.id, ids)

    pending = []
    for i, alert in enumerate(alerts, 1):
        try:
            source, desired = read(alert)
        except Stop as exc:
            raise Stop(f'Inventory entry {i} ({alert.kind} {alert.comment or alert.number}): {exc}') from None
        print(f'{i:3}  {source["title"]} -> {desired["title"]}  {source["url"]}')
        if source != desired:
            pending.append((alert, source, desired))

    print(f'Checked {len(alerts)} announcements. {len(pending)} edits needed.')
    if not apply or not pending:
        print('No edits sent.')
        return

    check_live(ids)
    for index, (alert, source, desired) in enumerate(pending, 1):
        try:
            current, _ = read(alert)
            if current != desired:
                require(current == source, 'The message changed during inventory')
                hook.request(alert.message, desired)
                for delay in (0, 1, 3):
                    time.sleep(delay)
                    verified, _ = read(alert)
                    if verified != source:
                        break
                require(verified == desired, 'Edit could not be verified. Re-run the inventory.')
        except Stop as exc:
            raise Stop(f'Edit {index} of {len(pending)}: {exc}') from None
        print(f'Verified {index}/{len(pending)}  {desired["title"]}')
    print(f'Complete. All {len(alerts)} messages have the expected stable IDs.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipts', type=Path)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    ids = json.loads(Path('data/catalogue.json').read_text())['instanceIds']
    hook = Webhook(os.environ.get('DISCORD_SOLVE_WEBHOOK_URL', ''))
    migrate(hook, inventory(args.receipts), ids, args.apply)


if __name__ == '__main__':
    try:
        main()
    except Stop as exc:
        raise SystemExit(str(exc)) from None
    except Exception as exc:
        # Do not print request URLs, credentials or raw response bodies.
        raise SystemExit(f'Migration stopped ({type(exc).__name__}). Check inputs and retry.') from None
