#!/usr/bin/env bash
# Start the built app inside its Flatpak sandbox on a private Broadway display (no window appears on
# the desktop), open every page, and fail on any error. Uses a throwaway data folder.
set -euo pipefail
cd "$(dirname "$0")"
DATA=$(mktemp -d ../build/smoke-data.XXXXXX)
trap 'rm -rf "$DATA"' EXIT
flatpak build --env=XDG_DATA_HOME="$(cd "$DATA" && pwd)" --env=PHL245_SELFTEST=1 \
    --env=GDK_BACKEND=broadway --env=BROADWAY_DISPLAY=:17 ../build/app sh -c '
    gtk4-broadwayd :17 >/dev/null 2>&1 & B=$!
    sleep 1
    timeout 60 phl245-study 2>&1; S=$?
    kill $B 2>/dev/null
    exit $S' | tee ../build/smoke.log
grep -q "SELFTEST OK" ../build/smoke.log
