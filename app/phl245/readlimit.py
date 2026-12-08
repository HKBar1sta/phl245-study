"""Read an input stream without trusting any size the file system reports.

A file's reported size can be wrong (zero for /proc files and pipes, or changed after it was read),
so the limit is enforced on the bytes actually read. Kept free of GTK so that it can be unit-tested
with a stand-in stream; it needs only the stream methods Gio.InputStream has.
"""

from __future__ import annotations

CHUNK = 1 << 20          # bytes asked for at a time
PRIORITY = 0             # GLib.PRIORITY_DEFAULT


class TooLarge(Exception):
    """The stream produced more than the allowed number of bytes."""


def read_limited(stream, limit: int, done, chunk: int = CHUNK) -> None:
    """Read stream until its end, or until it has produced more than `limit` bytes, asking for
    `limit + 1` bytes in all at most, in pieces of at most `chunk`. The stream is closed afterwards.
    Then done(data, error) is called once: (bytes, None) when the whole stream came to at most
    `limit` bytes, (None, TooLarge) when it came to more, (None, the exception) when a read failed."""
    data = bytearray()

    def finish(result, error) -> None:
        def closed(source, res) -> None:
            try:
                source.close_finish(res)
            except Exception:                        # noqa: BLE001 - the data is already decided
                pass

        try:
            stream.close_async(PRIORITY, None, closed)
        except Exception:                            # noqa: BLE001
            pass
        done(result, error)

    def ask() -> None:
        stream.read_bytes_async(min(chunk, limit + 1 - len(data)), PRIORITY, None, got)

    def got(_source, res) -> None:
        try:
            block = stream.read_bytes_finish(res)
            if not isinstance(block, (bytes, bytearray)):
                block = block.get_data()             # a GLib.Bytes
            block = block or b""
        except Exception as err:                     # noqa: BLE001 - a GLib.Error, reported as is
            finish(None, err)
            return
        if not block:                                # end of the stream
            finish(bytes(data), None)
            return
        data.extend(block)
        if len(data) > limit:
            finish(None, TooLarge(f"more than {limit} bytes"))
            return
        ask()

    try:
        ask()
    except Exception as err:                         # noqa: BLE001
        finish(None, err)
