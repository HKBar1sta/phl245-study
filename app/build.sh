#!/usr/bin/env bash
# Build the PHL245 Study Flatpak bundle with flatpak's own build commands.
# Nothing is compiled, so the installed GNOME runtime serves as both SDK and runtime
# (flatpak-builder and the SDK are not needed).
#   ./build.sh            build dist/phl245-study.flatpak
#   ./build.sh install    build, then install it for this user
#   PHL245_ICON=0 ./build.sh   build without the app icon
set -euo pipefail
cd "$(dirname "$0")"
APP_ID=local.schoolapps.PHL245
RUNTIME=org.gnome.Platform
BRANCH=51
OUT=../build
rm -rf "$OUT/app" "$OUT/repo"
mkdir -p "$OUT" ../dist

python3 -W ignore -m unittest discover -s tests -t . -q
# The validator remembers its model searches in app/.validate_cache.json (not packaged: only phl245/ is
# copied below); `python3 tools/validate_content.py --no-cache` forces a full recompute.
if [ -f tools/validate_content.py ]; then python3 tools/validate_content.py; fi

# assemble <1|0>: put the app together and export it, with (1) or without (0) the icon.
assemble() {
    rm -rf "$OUT/app" "$OUT/repo"
    flatpak build-init "$OUT/app" "$APP_ID" "$RUNTIME" "$RUNTIME" "$BRANCH" >/dev/null
    F="$OUT/app/files"
    mkdir -p "$F/bin" "$F/lib/phl245app" "$F/share/applications" \
             "$F/share/icons/hicolor/scalable/apps" "$F/share/metainfo"
    cp -r phl245 "$F/lib/phl245app/"
    find "$F/lib/phl245app" -name __pycache__ -type d -prune -exec rm -rf {} +
    cat > "$F/bin/phl245-study" <<'PY'
#!/usr/bin/env python3
import sys
sys.path.insert(0, "/app/lib/phl245app")
from phl245.app import main
sys.exit(main())
PY
    chmod 755 "$F/bin/phl245-study"
    cp packaging/$APP_ID.desktop "$F/share/applications/"
    if [ "$1" = 1 ]; then
        cp packaging/$APP_ID.svg "$F/share/icons/hicolor/scalable/apps/"
    fi
    cp packaging/$APP_ID.metainfo.xml "$F/share/metainfo/"
    flatpak build-finish "$OUT/app" --command=phl245-study \
        --socket=wayland --socket=fallback-x11 --share=ipc --device=dri >/dev/null
    flatpak build-export "$OUT/repo" "$OUT/app" >/dev/null
}

# PHL245_ICON=0 leaves the icon out (the launcher then shows a generic icon). Where flatpak's icon check
# cannot start its own sandbox (hardened systems such as secureblue, or a build run inside another
# sandbox), the export fails with "is not a valid icon"; the build then goes on without the icon.
if [ "${PHL245_ICON:-1}" = 1 ]; then
    if ! assemble 1 2>"$OUT/export.err"; then
        if grep -q "not a valid icon" "$OUT/export.err"; then
            echo "note: flatpak's icon check could not run here; building without the app icon"
            assemble 0
        else
            cat "$OUT/export.err" >&2
            exit 1
        fi
    fi
else
    assemble 0
fi
flatpak build-bundle "$OUT/repo" ../dist/phl245-study.flatpak "$APP_ID"
echo "built: $(cd ../dist && pwd)/phl245-study.flatpak"

if [ "${1:-}" = install ]; then
    flatpak install --user --noninteractive --reinstall ../dist/phl245-study.flatpak
    echo "installed: run with  flatpak run $APP_ID"
fi
