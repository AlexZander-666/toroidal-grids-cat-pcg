#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify.sh
source ./env.sh
export LEAN_PATH="$PWD/.lake/build/lib/lean"
cmp expected.txt axioms.log
mkdir -p .lake/packages
while read -r name pin; do
  ln -s "$(realpath "$P51_PKGS/$name")" ".lake/packages/$name"
done < deps.lock
for m in Checks Contract; do
  echo "lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/$m.olean $m.lean"
  lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean"
  leanchecker -v "$m"
  echo "$m rc=0"
done
printf '%s\n' 'import Contract' 'example : Contract.Question := Torus51.original' 'example : Contract.Both := Torus51.classification' 'example : Contract.Bridge := Torus51.cat_iff_difference' | lake env lean -DwarningAsError=true --stdin
echo 'All three canonical targets checked'
if [[ "${1:-}" = --fresh ]]; then
  /usr/bin/time -f 'fresh cpu_s=%U sys_s=%S wall_s=%e rss_KiB=%M rc=%x' leanchecker --fresh -v P51Main
fi
