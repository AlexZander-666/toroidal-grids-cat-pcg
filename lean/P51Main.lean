import P51Build

/-!
# Toroidal grids and pairwise compatibility graphs of unweighted caterpillars

Antony, Lafond, Monti and Sinaimeri, arXiv:2610.14681v1, Problem 4.
The two axes include the short cycles of lengths three and four.
-/

namespace Torus51

open SimpleGraph

/-- Make the two signed modular steps, with no diagonal step, explicit. -/
theorem torusAdj {m n : ℕ} (i k : Fin m) (j l : Fin n) :
    (cycleGraph m □ cycleGraph n).Adj (i,j) (k,l) ↔
      ((i - k).val = 1 ∨ (k - i).val = 1) ∧ j = l ∨
      ((j - l).val = 1 ∨ (l - j).val = 1) ∧ i = k :=
  boxProd_adj.trans (or_congr (and_congr_left' cycleGraph_adj')
    (and_congr_left' cycleGraph_adj'))

/-- Check the leaf predicate against the ordinary degree. -/
theorem leaf_iff_degree {W : Type} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (x : W) : Leaf T x ↔ T.degree x = 1 :=
  degree_eq_one_iff_existsUnique_adj.symm

/-- Problem 4. The admissible set of parameters in the question is empty. -/
theorem classification {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ CatPCG (cycleGraph m □ cycleGraph n) ∧
    ¬ Difference (cycleGraph m □ cycleGraph n) :=
  ⟨noCaterpillar hm hn, noDifference hm hn⟩

/-- An expanded statement solely in terms of an ordinary finite unweighted tree,
its degree-one vertices, an induced path on the rest and the graph distances. -/
theorem original {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj] (ht : T.IsTree)
    (k : ℕ) (s : Fin k → W) (hs : Function.Injective s)
    (internal : ∀ x, T.degree x ≠ 1 ↔ ∃ i, s i = x)
    (path : ∀ i j, T.Adj (s i) (s j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (e : Fin m × Fin n → W) (he : Function.Injective e)
    (leaves : ∀ x, T.degree x = 1 ↔ ∃ v, e v = x)
    (L U : ℕ) (hLU : L ≤ U) :
    ¬ ∀ u v, u ≠ v → ((cycleGraph m □ cycleGraph n).Adj u v ↔
      L ≤ T.dist (e u) (e v) ∧ T.dist (e u) (e v) ≤ U) :=
  fun hits ↦ noCaterpillar hm hn
    ⟨W, inferInstance, T, e, L, U, ht, ⟨k, s, hs,
      fun x ↦ (not_congr (leaf_iff_degree T x)).trans (internal x),
      fun i j ↦ (path i j).trans pathGraph_adj.symm⟩, he,
      fun x ↦ (leaf_iff_degree T x).trans (leaves x), hLU, hits⟩

end Torus51
