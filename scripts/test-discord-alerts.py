#!/usr/bin/env python3
"""Unit tests for Discord announcements, deletion, and reconciliation."""
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import urllib.error
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('discord_alerts', ROOT / 'scripts/discord-alerts.py')
alerts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(alerts)

WEBHOOK = 'https://discord.com/api/webhooks/1234567890/test-token-value'


class FakeResponse:
    def __init__(self, status=204):
        self.status = status

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


class DiscordAlertsTests(unittest.TestCase):
    def test_atlas_alerts_use_instance_ids_across_reorders(self):
        with TemporaryDirectory() as folder:
            site = Path(folder)
            (site / 'record.json').write_text(json.dumps({
                'credit': {'githubLogin': 'solver'},
                'pullRequest': {'number': 5, 'url': f'{alerts.REPO}/pull/5'}}))
            records = [{'id': 'target-a', 'title': 'A', 'formalStatus': 'proved', 'path': 'record.json'},
                       {'id': 'target-b', 'title': 'B', 'formalStatus': 'open'}]
            state = alerts.snapshot({'records': []})
            messages = []
            alerts.announce({'records': records}, state, site, messages.append, lambda _: None)
            self.assertEqual([m['embeds'][0]['title'] for m in messages],
                             ['New solve · `target-a`', 'New atlas instance · `target-b`'])
            self.assertEqual(alerts.pending_events({'records': records[::-1]}, state), [])

    def test_notification_state_preserves_announcements_and_validates_ids(self):
        state = alerts.validate_state({'instances': ['example'], 'solves': ['example'], 'extra': 1})
        self.assertEqual(state, {'instances': ['example'], 'solves': ['example']})
        self.assertEqual(alerts.pending_events(
            {'records': [{'id': 'example', 'formalStatus': 'proved'}]}, state), [])
        for invalid in (None, {}, {'instances': [], 'solves': ['example']}):
            with self.assertRaises(ValueError):
                alerts.validate_state(invalid)

    def test_discussion_alert_labels_only_atlas_targets(self):
        with TemporaryDirectory() as folder:
            site = Path(folder)
            (site / 'discussions').mkdir()
            (site / 'data').mkdir()
            (site / 'discussions/index.json').write_text(json.dumps({
                'repository': 'hodge-computer/sextics', 'instances': {'target-a': {'number': 7}}}))
            (site / 'data/catalogue.json').write_text(json.dumps({'instanceIds': ['target-a']}))
            for number, heading in [(7, 'New discussion comment · `target-a`'), (8, 'New discussion comment')]:
                event = {'action': 'created', 'repository': {'full_name': 'hodge-computer/sextics'},
                         'discussion': {'title': 'Topic', 'number': number},
                         'comment': {'id': 1, 'user': {'login': 'reader'},
                                     'html_url': f'{alerts.REPO}/discussions/{number}#discussioncomment-1'}}
                _, message = alerts.discussion_payload(event, site)
                self.assertEqual(message['embeds'][0]['title'], heading)

    def test_delete_message_treats_204_and_404_as_success(self):
        with patch.object(alerts.urllib.request, 'urlopen', return_value=FakeResponse(204)) as mock_open:
            self.assertEqual(alerts.delete_message(WEBHOOK, '987654321'), 'deleted')
        request = mock_open.call_args.args[0]
        self.assertEqual(request.get_method(), 'DELETE')
        self.assertTrue(request.full_url.endswith('/messages/987654321'))

        not_found = urllib.error.HTTPError(WEBHOOK, 404, 'Not Found', {}, None)
        with patch.object(alerts.urllib.request, 'urlopen', side_effect=not_found):
            self.assertEqual(alerts.delete_message(WEBHOOK, '987654321'), 'already-deleted')

    def test_delete_discussion_removes_message_and_s3_receipt(self):
        store = {
            'notifications/discussion-comments/20155876.json': {
                'commentId': 20155876,
                'discordMessageId': '1578000000000000001',
            }
        }
        removed_messages = []
        event = {
            'action': 'deleted',
            'repository': {'full_name': 'hodge-computer/sextics'},
            'comment': {'id': 20155876},
        }
        alerts.handle_discussion_event(
            event, ROOT,
            lambda _msg: self.fail('should not send on delete'),
            lambda mid: (removed_messages.append(mid), 'already-deleted')[1],
            lambda key: store.get(key),
            lambda _k, _v: self.fail('should not write tombstones on delete'),
            lambda key: store.pop(key))
        self.assertEqual(removed_messages, ['1578000000000000001'])
        self.assertEqual(store, {})

    def test_delete_discussion_is_noop_when_receipt_absent(self):
        event = {
            'action': 'deleted',
            'repository': {'full_name': 'hodge-computer/sextics'},
            'comment': {'id': 42},
        }
        alerts.delete_discussion(
            event,
            lambda _mid: self.fail('should not call Discord when no receipt exists'),
            lambda _key: None,
            lambda _key: self.fail('should not delete S3 key when no receipt exists'))

    def test_reconcile_removes_only_orphaned_receipts_without_tombstones(self):
        store = {
            'notifications/discussion-comments/100.json': {
                'commentId': 100, 'discordMessageId': '111',
            },
            'notifications/discussion-comments/200.json': {
                'commentId': 200, 'discordMessageId': '222',
            },
            'notifications/discussion-comments/300.json': {
                'commentId': 300, 'discordMessageId': '333',
            },
        }
        deleted_msgs = []
        removed = alerts.reconcile_discussions(
            live_ids={200},
            list_keys=lambda: list(store.keys()),
            read=lambda key: store.get(key),
            remove_message=lambda mid: (deleted_msgs.append(mid), 'deleted' if mid == '111' else 'already-deleted')[1],
            remove_key=lambda key: store.pop(key))
        self.assertEqual(removed, 2)
        self.assertEqual(deleted_msgs, ['111', '333'])
        self.assertEqual(list(store.keys()), ['notifications/discussion-comments/200.json'])

    def test_reconcile_refuses_empty_live_set(self):
        with self.assertRaises(RuntimeError):
            alerts.reconcile_discussions(set(), lambda: [], lambda _k: None, lambda _m: None, lambda _k: None)

    def test_s3_delete_rejects_non_comment_keys(self):
        with self.assertRaises(ValueError):
            alerts.s3_delete('bucket', 'notifications/discord-state.json')


if __name__ == '__main__':
    unittest.main()
