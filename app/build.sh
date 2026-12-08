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

python3 -m unittest discover -s tests -t . -q
# The validator remembers its model searches in app/.validate_cache.json (not packaged: only phl245/ is
# copied below); `python3 tools/validate_content.py --no-cache` forces a full recompute.
if [ -f tools/validate_content.py ]; then python3 tools/validate_content.py; fi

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
# PHL245_ICON=0 leaves the icon out (the launcher then shows a generic icon). Needed where flatpak's
# icon check cannot start its own sandbox, e.g. when this script runs inside another sandbox.
if [ "${PHL245_ICON:-1}" = 1 ]; then
    cp packaging/$APP_ID.svg "$F/share/icons/hicolor/scalable/apps/"
fi
cp packaging/$APP_ID.metainfo.xml "$F/share/metainfo/"

flatpak build-finish "$OUT/app" --command=phl245-study \
    --socket=wayland --socket=fallback-x11 --share=ipc --device=dri >/dev/null
flatpak build-export "$OUT/repo" "$OUT/app" >/dev/null
flatpak build-bundle "$OUT/repo" ../dist/phl245-study.flatpak "$APP_ID"
echo "built: $(cd ../dist && pwd)/phl245-study.flatpak"

if [ "${1:-}" = install ]; then
    flatpak install --user --noninteractive --reinstall ../dist/phl245-study.flatpak
    echo "installed: run with  flatpak run $APP_ID"
fi
