"""The import reader enforces its byte limit on the bytes actually read (round 2, finding 14)."""
import unittest

from phl245.readlimit import TooLarge, read_limited


class FakeStream:
    """An input stream of `data` (or endless zeros when data is None) that hands out at most `give`
    bytes per read, and records every request."""

    def __init__(self, data=b"", give=7, endless=False, fail_at=None):
        self.data, self.give, self.endless, self.fail_at = data, give, endless, fail_at
        self.requests, self.pos, self.closed = [], 0, False
        self.reads = 0
        self.pending = []

    def read_bytes_async(self, count, priority, cancellable, callback):
        self.requests.append(count)
        self.reads += 1
        self.pending.append((count, callback))

    def run(self):
        while self.pending:
            count, callback = self.pending.pop(0)
            callback(self, ("result", count))

    def read_bytes_finish(self, result):
        count = result[1]
        if self.fail_at is not None and self.reads > self.fail_at:
            raise OSError("disk fell off")
        n = min(count, self.give)
        if self.endless:
            return b"\0" * n
        block = self.data[self.pos:self.pos + n]
        self.pos += len(block)
        return block

    def close_async(self, priority, cancellable, callback):
        self.closed = True

    def close_finish(self, res):
        return True


def read(stream, limit, chunk=10):
    out = []
    read_limited(stream, limit, lambda data, err: out.append((data, err)), chunk=chunk)
    stream.run()
    assert len(out) == 1, "done must be called exactly once"
    return out[0]


class ReadLimited(unittest.TestCase):
    def test_a_stream_within_the_limit_is_read_whole(self):
        payload = bytes(range(256)) * 3
        for limit in (len(payload), len(payload) + 1, 5000):
            for give in (1, 7, 10, 1000):
                stream = FakeStream(payload, give=give)
                data, err = read(stream, limit)
                self.assertEqual((data, err), (payload, None), (limit, give))
                self.assertTrue(stream.closed)

    def test_an_empty_stream_is_empty(self):
        self.assertEqual(read(FakeStream(b""), 100), (b"", None))

    def test_one_byte_too_many_is_refused(self):
        stream = FakeStream(b"x" * 101, give=1000)
        data, err = read(stream, 100)
        self.assertIsNone(data)
        self.assertIsInstance(err, TooLarge)
        self.assertTrue(stream.closed)

    def test_an_endless_stream_stops_at_the_limit(self):
        # a file that reports size 0 but never ends (like /dev/zero): never more than limit+1 bytes
        stream = FakeStream(endless=True, give=10 ** 9)
        data, err = read(stream, 1000, chunk=64)
        self.assertIsNone(data)
        self.assertIsInstance(err, TooLarge)
        self.assertLessEqual(sum(stream.requests), 1001)
        self.assertTrue(all(1 <= n <= 64 for n in stream.requests))
        self.assertEqual(stream.requests[-1], 1001 - sum(stream.requests[:-1]))
        self.assertTrue(stream.closed)

    def test_exactly_the_limit_is_allowed(self):
        data, err = read(FakeStream(b"y" * 50, give=50), 50)
        self.assertEqual((data, err), (b"y" * 50, None))

    def test_a_failing_read_is_reported_not_raised(self):
        stream = FakeStream(b"z" * 100, give=5, fail_at=3)
        data, err = read(stream, 1000)
        self.assertIsNone(data)
        self.assertIsInstance(err, OSError)
        self.assertTrue(stream.closed)

    def test_a_failure_to_start_is_reported(self):
        class Broken(FakeStream):
            def read_bytes_async(self, *a):
                raise RuntimeError("no")
        data, err = read(Broken(), 10)
        self.assertIsNone(data)
        self.assertIsInstance(err, RuntimeError)

    def test_gbytes_like_blocks_are_accepted(self):
        class Boxed:
            def __init__(self, b):
                self.b = b

            def get_data(self):
                return self.b

        class BoxedStream(FakeStream):
            def read_bytes_finish(self, result):
                return Boxed(super().read_bytes_finish(result))
        self.assertEqual(read(BoxedStream(b"hello", give=2), 100), (b"hello", None))


if __name__ == "__main__":
    unittest.main()
