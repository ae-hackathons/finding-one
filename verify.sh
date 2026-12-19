#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${OFFLINE:-0}" != 1 ]; then
  lake update
  lake exe cache get
  exec lake env env OFFLINE=1 sh verify.sh
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for mod in Excellent AuditExcellent Game Numbers Merge Lower Build Complete Table Profiles Front Support General Minimum Fixed Two RunTable RunProfiles; do
  echo "Checking $mod"
  lean -o "$build/$mod.olean" "$mod.lean"
done
echo "Proof checks completed"
