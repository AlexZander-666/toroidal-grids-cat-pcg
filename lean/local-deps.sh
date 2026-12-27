#!/usr/bin/env bash
# Attach only compiled third-party modules. No P51 object is supplied here.
set -euo pipefail
source ./env.sh
out=.lake/build/lib/lean
mkdir -p "$out"
while read -r package expected; do
  pkg="$P51_PKGS/$package"
  real=$(git --no-optional-locks -C "$pkg" rev-parse HEAD)
  test "$real" = "$expected" || { echo "$package mismatch $real $expected"; exit 42; }
  test -z "$(git --no-optional-locks -C "$pkg" status --untracked-files=no --porcelain)" || exit 45
  printf 'dependency %s %s\n' "$package" "$real"
  case "$package" in
    mathlib) mod=Mathlib ;;
    batteries) mod=Batteries ;;
    aesop) mod=Aesop ;;
    proofwidgets) mod=ProofWidgets ;;
    importGraph) mod=ImportGraph ;;
    plausible) mod=Plausible ;;
    Cli) continue ;;
    Qq|LeanSearchClient) mod="$package" ;;
    *) exit 43 ;;
  esac
  lib="$pkg/.lake/build/lib/lean"
  test -d "$lib/$mod"
  for entry in "$lib/$mod" "$lib/$mod".*; do
    test -e "$entry" || continue
    target="$out/$(basename "$entry")"
    if [ -e "$target" ] || [ -L "$target" ]; then
      test -L "$target" && test "$(readlink "$target")" = "$entry" || exit 44
    else
      ln -s -- "$entry" "$target"
    fi
  done
done < deps.lock
