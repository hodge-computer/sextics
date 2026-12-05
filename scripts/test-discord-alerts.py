#!/usr/bin/env python3
"""Unit tests for Discord discussion comment creation, deletion, and reconciliation."""
import importlib.util
from pathlib import Path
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
                'schemaVersion': 1,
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
                'schemaVersion': 1, 'commentId': 100, 'discordMessageId': '111',
            },
            'notifications/discussion-comments/200.json': {
                'schemaVersion': 1, 'commentId': 200, 'discordMessageId': '222',
            },
            'notifications/discussion-comments/300.json': {
                'schemaVersion': 1, 'commentId': 300, 'discordMessageId': '333',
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
