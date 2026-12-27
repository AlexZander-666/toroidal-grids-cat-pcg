#!/usr/bin/env bash
# Invoke in a fresh copy of the source bundle, once per copy.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
test ! -e .lake || { echo 'Expected a fresh source extraction' >&2; exit 50; }
source ./env.sh
sha256sum --check SOURCE.sha256
date -u '+start %FT%TZ'
uname -sm
lean --version
lake --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
lean --version | grep -q '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
(cd "$(dirname "$(command -v lean)")" && sha256sum lean leanchecker)
bash local-deps.sh
# The only linked objects are third party libraries, never any local proof file.
if compgen -G '.lake/build/lib/lean/P51*.olean' >/dev/null; then exit 51; fi
export LEAN_PATH="$PWD/.lake/build/lib/lean"
timed() {
  { printf 'running'; printf ' %q' "$@"; printf '\n'; } >&2
  /usr/bin/time -f 'user_s=%U sys_s=%S wall_s=%e rss_KiB=%M rc=%x' "$@"
}
timed lake build
timed lean -j1 -DwarningAsError=true Checks.lean
python3 -IB audit.py > Audit.lean
timed lean -j1 -DwarningAsError=true Audit.lean > axioms.log
python3 -IB audit.py axioms.log
for mod in P51Order P51Tree P51Build P51Main; do
  test -s ".lake/build/lib/lean/$mod.olean"
  test ! -L ".lake/build/lib/lean/$mod.olean"
  timed leanchecker -v "$mod"
done
sha256sum .lake/build/lib/lean/P51*.olean
sha256sum --check SOURCE.sha256
date -u '+finish %FT%TZ'
echo "Four proof modules checked"
