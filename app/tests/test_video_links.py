"""Video links: the YouTube address, the FreeTube address, and the fallback when FreeTube cannot be started."""

import re
import unittest
from unittest import mock

from phl245 import data

try:                                    # the interface module needs GTK 4; the link functions do not
    from phl245.ui import common
except (ImportError, ValueError):       # pragma: no cover - GTK not available
    common = None


class Links(unittest.TestCase):
    def test_addresses(self):
        self.assertEqual(data.video_url("abc"), "https://www.youtube.com/watch?v=abc")
        self.assertEqual(data.video_url("abc", 95), "https://www.youtube.com/watch?v=abc&t=95s")
        self.assertEqual(data.freetube_url("abc", 95), "freetube://https://www.youtube.com/watch?v=abc&t=95s")
        self.assertEqual(data.freetube_url("abc"), "freetube://" + data.video_url("abc"))
        # a citation of 00:00 keeps its start time; a button with no time has none
        self.assertEqual(data.video_url("abc", 0), "https://www.youtube.com/watch?v=abc&t=0s")
        self.assertNotIn("t=", data.video_url("abc", None))

    def test_every_video_id_is_plain(self):
        for v in data.load_videos():
            for key in ("id", "alt_id"):
                if v.get(key):
                    self.assertRegex(v[key], re.compile(r"^[A-Za-z0-9_-]{11}$"), v)

    @unittest.skipIf(common is None, "GTK 4 is not available")
    def test_a_dismissed_chooser_ends_the_request(self):
        from gi.repository import GLib, Gtk

        class Launcher:
            def __init__(self, code):
                self.code = code

            def launch(self, _window, _cancel, done):
                done(self, None)

            def launch_finish(self, _result):
                raise GLib.Error.new_literal(Gtk.dialog_error_quark(), "closed", self.code)

        for code, reported in ((Gtk.DialogError.DISMISSED, 0), (Gtk.DialogError.CANCELLED, 0),
                               (Gtk.DialogError.FAILED, 1)):
            errors, made = [], []

            def new(uri, code=code, made=made):
                made.append(uri)
                return Launcher(code)

            with mock.patch.object(common.Gtk.UriLauncher, "new", new):
                common.open_video(None, "abc", 30, errors.append)
            # dismissed: one request and no report; failed: FreeTube, then the browser, then one report
            self.assertEqual((len(made), len(errors)), ((1, 0) if not reported else (2, 1)), code)

    @unittest.skipIf(common is None, "GTK 4 is not available")
    def test_freetube_first_then_the_browser(self):
        opened, errors = [], []

        def fake_open(_window, uri, on_error=None):
            opened.append(uri)
            if uri.startswith("freetube:") or fail_all:
                on_error("no application")

        with mock.patch.object(common, "open_uri", fake_open):
            fail_all = False
            common.open_video(None, "abc", 30, errors.append)
            self.assertEqual(opened, ["freetube://https://www.youtube.com/watch?v=abc&t=30s",
                                      "https://www.youtube.com/watch?v=abc&t=30s"])
            self.assertEqual(errors, [])                    # the browser took it: nothing to report
            opened.clear()
            fail_all = True
            common.open_video(None, "abc", None, errors.append)
            self.assertEqual(len(opened), 2)
            self.assertEqual(errors, ["no application"])     # both failed: the user is told


if __name__ == "__main__":
    unittest.main()
