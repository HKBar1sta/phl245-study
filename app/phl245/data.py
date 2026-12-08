"""Read-only course data shipped with the app."""

from __future__ import annotations

import json
import os

CONTENT_DIR = os.path.join(os.path.dirname(__file__), "content")

KIND_LABEL = {"intro": "Introduction", "lecture": "Lecture", "skill": "Skill",
              "l2010": "Logic 2010 demo", "example": "Example problem"}

UNIT_TOPIC = {0: "Course introduction"}


def load_videos() -> list[dict]:
    with open(os.path.join(CONTENT_DIR, "videos.json"), encoding="utf-8") as fh:
        videos = json.load(fh)
    for v in videos:
        UNIT_TOPIC.setdefault(v["unit"], v["unit_topic"])
    return videos


def unit_title(unit: int) -> str:
    if unit == 0:
        return "Before Unit 1"
    return f"Unit {unit} · {UNIT_TOPIC.get(unit, '')}"


def video_url(video_id: str, seconds: int | None = None) -> str:
    url = f"https://www.youtube.com/watch?v={video_id}"
    if seconds is not None:               # 0 is a start time too: a citation of 00:00 means the start
        url += f"&t={int(seconds)}s"
    return url


def freetube_url(video_id: str, seconds: int | None = None) -> str:
    """The same video as a link for the FreeTube app, which registers the `freetube:` link type and
    strips that prefix from what it is given (FreeTube src/main/index.js, `baseUrl`)."""
    return "freetube://" + video_url(video_id, seconds)


def load_unit(unit: int) -> dict | None:
    """Notes, cards and questions for a unit, or None when that unit is not written yet."""
    path = os.path.join(CONTENT_DIR, f"unit{unit}.json")
    if not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)
