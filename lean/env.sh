# Source in the project directory. All imported libraries are read-only.
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export TMPDIR="$PWD"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
P51_PKGS=${P51_PKGS:-"$HOME/lean-workspace/jsp-lean/.lake/packages"}
export P51_PKGS
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for pkg in mathlib batteries Qq aesop proofwidgets plausible importGraph LeanSearchClient Cli; do
  if [ -d "$P51_PKGS/$pkg/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$P51_PKGS/$pkg/.lake/build/lib/lean"
  fi
done
