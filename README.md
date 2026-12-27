# Toroidal grids are not pairwise compatibility graphs of unweighted caterpillars

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. See the [paper](paper/torus.pdf) and [LaTeX source](paper/torus.tex).

For every m,n ≥ 3 the Cartesian product of the two cycles admits no unweighted caterpillar witness. This answers [Problem 4, page 19, Antony, Lafond, Monti and Sinaimeri, v1](https://arxiv.org/pdf/2610.14681v1#page=19). Their Theorem 9 and restriction to an induced cube already settle the case of a four-cycle factor. The proof here also treats all pairs with neither length four.

## What the proof checks

* [P51Main](lean/P51Main.lean) states Torus51.original for all finite unweighted trees. The non-leaves form an induced path. All degree-one vertices are used exactly once. One pair of nonnegative integer endpoints must work on all distinct pairs. Torus51.torusAdj unfolds both signed steps, and Torus51.classification rules out both models.
* [P51Tree](lean/P51Tree.lean) projects a walk to the spine and proves the exact distance, including coincident attachment positions. Subtraction on natural numbers truncates at zero. If the upper endpoint is below two, the graph is edgeless.
* [P51Build](lean/P51Build.lean) builds a tree on the entire occupied range including gaps and proves Torus51.cat_iff_difference for finite simple graphs with at least three vertices.
* [P51Order](lean/P51Order.lean) uses a global minimum and the same positive labels and interval throughout. In either order of the two axes, the earlier of two neighbours lies between two neighbours seen by a corner that misses it. No injectivity hypothesis or finite search is needed.
* [Contract](lean/Contract.lean) checks the expanded statement, both exclusions and the bridge. [Checks](lean/Checks.lean) separately exercises the boundary cases. The historical attribution and the observation about the induced cube are background, independent of the formal proof.

## Reproduction

Use Linux, Bash, Python 3, GNU time and coreutils, Git and the Lean 4.33.1 release including LeanChecker. Supply the nine external package checkouts in [deps.lock](lean/deps.lock), already built with this toolchain. The directory named by P51_PKGS contains one subdirectory per package, including mathlib itself. No network download occurs during verification. The procedure rebuilds all local modules from source and uses cached dependencies. The final replay imports the proof into an empty kernel environment.

```sh
sha256sum -c SHA256SUMS
bash lean/rebuild.sh --fresh
```

Use a fresh source checkout for each run. For a faster check omit --fresh. In either mode the verifier replays each local module, compares all 52 declaration type and axiom records against [expected.txt](lean/expected.txt) byte for byte, and typechecks three explicit contracts. Allowed axioms are propext, Classical.choice and Quot.sound. Only the four mathematical modules are needed by the theorem. The tests are independent of its proof. Build the paper with two runs of pdflatex on torus.tex in a separate copy of the paper directory.

## Attribution

The code and scripts are licensed under Apache-2.0. The paper remains copyright of the authors. Original dependencies are not redistributed. Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo supervised the research direction. AI assisted with code, formal verification and manuscript preparation.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
