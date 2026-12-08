# PHL245 Study

A personal, offline study app for PHL245 (Modern Symbolic Logic), built from the course lecturer's public
YouTube videos. It is **not an official course resource** and is not endorsed by the lecturer or the university.

It is a GTK4 / libadwaita desktop app for Linux, written in Python 3 with the standard library only and packaged
as a Flatpak.

## What it does
- **Units 1 to 9:** notes, flashcards (spaced repetition) and quizzes; symbolization drills in Units 3, 5 and 7.
- **Derivations:** 59 problems with a line-by-line checker (the sentential rules plus UI, EG, EI, QN, AV and UD).
- **Models:** 35 problems on invalidity, consistency and truth-functional expansions, and your own sentences.
- **Truth tables, a notation trainer and "find a truth-value assignment" practice.**
- **Videos:** a tracker for the 106 course videos with notes, and a link from every note, card and question to
  the moment in the lecture it comes from. Video links open in [FreeTube](https://freetubeapp.io/) when it is
  installed, and in the web browser otherwise.
- **Progress:** a page showing what is done in each unit and tool.

Progress is stored on your computer only (`~/.var/app/local.schoolapps.PHL245/data/phl245/study.sqlite`); the
app's menu has Export backup and Import backup. The app has no network access.

## Install
Needs Flatpak and the GNOME Platform runtime, version 51 (`flatpak install flathub org.gnome.Platform//51`).

```sh
cd app
./build.sh install          # runs the tests and the content check, builds and installs for this user
./smoke.sh                  # optional: starts the built app headless and opens every page
flatpak run local.schoolapps.PHL245
```

If flatpak's icon check cannot run on your system (`flatpak-validate-icon: Permission denied`, as on secureblue),
the build says so and carries on without the app icon. `PHL245_ICON=0 ./build.sh install` skips the icon outright.

Remove: `flatpak uninstall --user local.schoolapps.PHL245` (add `--delete-data` to erase your progress too).

## Layout
| Path | What |
|---|---|
| `app/phl245/logic/` | parser, truth tables, derivation checker, models, expansions, grading (pure Python, unit-tested) |
| `app/phl245/content/` | notes, flashcards, quiz questions and drills per unit; the derivation and model problems; the video index |
| `app/phl245/ui/` | the interface |
| `app/tests/` | unit tests: `cd app && python3 -W ignore -m unittest discover -s tests -t .` |
| `app/tools/validate_content.py` | content checks run by every build |
| `app/CONTENT_SCHEMA.md` | the format and rules of the content files |

A few tests compare the content with transcriptions of the lecture boards that are not part of this repository;
they are skipped here.

## How the content was made
- Every note, card and question cites a lecture timestamp or a textbook chapter. Formulas that were shown on
  screen but not read aloud are marked "Reconstructed from speech".
- Where the lecturer misspoke or a board has a slip, the statement stays quoted as his and the correction is a
  separate block marked as the app's, with a checkable reason.
- Every model, truth value, expansion and derivation in the content is computed by the app's own logic code.
- The source is automatic captions and one video frame every 30 seconds, so mistakes are possible. Check
  anything that matters against the lectures.

This app was written with AI assistance (Claude, with independent reviews by Codex).

## Licence
The code is under the MIT licence (see `LICENSE`). The study content in `app/phl245/content/` is derived from
the lecturer's lectures; it is shared for personal study, and the MIT licence does not cover the lecturer's
material.
