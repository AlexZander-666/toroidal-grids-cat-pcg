import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Four neighbours at a minimum label

One fixed interval and one fixed ordering are used throughout.
-/

namespace Torus51
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Absolute difference on nonnegative integer positions. -/
def gap (x y : ℕ) : ℕ := x - y + (y - x)

/-- No injectivity, surjectivity onto an interval or loop condition is imposed. -/
def Labelling (G : SimpleGraph V) (p : V → ℕ) (a b : ℕ) : Prop :=
  a ≤ b ∧ (∀ v, 0 < p v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ a ≤ gap (p u) (p v) ∧ gap (p u) (p v) ≤ b)

/-- Interval endpoints and a single assignment are chosen for the whole graph. -/
def Difference (G : SimpleGraph V) : Prop := ∃ p a b, Labelling G p a b

/-- The external point cannot lie between the endpoints, including equality.
Equal labels of distinct vertices are allowed. -/
theorem sameSide {o x y z w a b : ℕ}
    (hox : o ≤ x) (how : o ≤ w) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : a ≤ gap o x ∧ gap o x ≤ b) (hz : a ≤ gap o z ∧ gap o z ≤ b)
    (hwx : a ≤ gap w x ∧ gap w x ≤ b) (hwz : a ≤ gap w z ∧ gap w z ≤ b)
    (how' : ¬ (a ≤ gap o w ∧ gap o w ≤ b)) : a ≤ gap w y ∧ gap w y ≤ b := by
  unfold gap at *
  omega

variable {p : V → ℕ} {a b : ℕ}

/-- Use only on a distinct pair of vertices. -/
theorem Labelling.bounds (h : Labelling G p a b) {u v : V} (e : G.Adj u v) :
    a ≤ gap (p u) (p v) ∧ gap (p u) (p v) ≤ b :=
  (h.2.2 u v e.ne).mp e

/-- A common neighbour of the extremes that misses a minimum must see the middle. -/
theorem Labelling.corner (h : Labelling G p a b) {o x y z w : V}
    (hmin : ∀ v, p o ≤ p v) (hx : G.Adj o x) (hz : G.Adj o z)
    (hwx : G.Adj w x) (hwz : G.Adj w z) (how : o ≠ w) (hn : ¬G.Adj o w)
    (hwy : w ≠ y) (hxy : p x ≤ p y) (hyz : p y ≤ p z) : G.Adj w y :=
  (h.2.2 w y hwy).mpr
    (sameSide (hmin x) (hmin w) hxy hyz (h.bounds hx) (h.bounds hz)
      (h.bounds hwx) (h.bounds hwz) (fun t ↦ hn ((h.2.2 o w how).mpr t)))

variable {W : Type} {H : SimpleGraph W}

/-- Swapping axes pulls back the very same labelling, including both endpoints. -/
theorem Labelling.swap {q : V × W → ℕ} (h : Labelling (G □ H) q a b) :
    Labelling (H □ G) (fun v ↦ q v.swap) a b :=
  ⟨h.1, fun v ↦ h.2.1 v.swap, fun u v hne ↦
    (boxProdComm H G).map_adj_iff.symm.trans
      (h.2.2 u.swap v.swap (Prod.swap_injective.ne hne))⟩

/-- The two unequal coordinates rule out both summands of Cartesian adjacency. -/
theorem diagonal {i u : V} {j v : W} (hi : i ≠ u) (hj : j ≠ v) :
    ¬ (G □ H).Adj (i,j) (u,v) :=
  fun h ↦ Or.elim h (fun t ↦ hj t.2) (fun t ↦ hi t.2)

/-- If a horizontal neighbour is first, the later vertical neighbour and
the horizontal one determine a corner that must not see the earlier vertical one. -/
theorem noFirst {q : V × W → ℕ} (h : Labelling (G □ H) q a b)
    {i u : V} {j v w : W} (hmin : ∀ s, q (i,j) ≤ q s)
    (hu : G.Adj i u) (hw : H.Adj j w) (hne : v ≠ w)
    (hfirst : q (u,j) ≤ q (i,v)) (hlast : q (i,v) ≤ q (i,w)) : False :=
  diagonal hu.ne.symm hne.symm
    (h.corner (w := (u,w)) hmin (boxProd_adj_left.mpr hu) (boxProd_adj_right.mpr hw)
      (boxProd_adj_right.mpr hw.symm) (boxProd_adj_left.mpr hu.symm)
      (fun e ↦ hu.ne (congrArg Prod.fst e)) (diagonal hu.ne hw.ne)
      (fun e ↦ hu.ne.symm (congrArg Prod.fst e)) hfirst hlast)

/-- Arbitrarily break ties when comparing the two distinct cycle neighbours. -/
theorem orderedPair {k : ℕ} (hk : 3 ≤ k) (i : Fin k) (f : Fin k → ℕ) :
    ∃ x z, (cycleGraph k).Adj i x ∧ (cycleGraph k).Adj i z ∧ x ≠ z ∧ f x ≤ f z := by
  have h2 : 1 < ((cycleGraph k).neighborFinset i).card := by
    match k with
    | 0 | 1 | 2 => omega
    | k + 3 => exact (card_neighborFinset_eq_degree _ _).trans cycleGraph_degree_three_le ▸
        (show 1 < 2 from Nat.le_refl 2)
  obtain ⟨x, hx, z, hz, hne⟩ := Finset.one_lt_card.mp h2
  exact (le_total (f x) (f z)).elim
    (fun h ↦ ⟨x, z, (mem_neighborFinset ..).mp hx, (mem_neighborFinset ..).mp hz, hne, h⟩)
    (fun h ↦ ⟨z, x, (mem_neighborFinset ..).mp hz, (mem_neighborFinset ..).mp hx, hne.symm, h⟩)

/-- Problem 4, in the positive-integer difference model. -/
theorem noDifference {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ Difference (cycleGraph m □ cycleGraph n) := by
  rintro ⟨q, a, b, h⟩
  obtain ⟨⟨i,j⟩, _, hleast⟩ := Finset.univ.exists_min_image q
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hm0 (s) : q (i,j) ≤ q s := hleast s (Finset.mem_univ _)
  obtain ⟨u, u', hu, hu', hnu, hpu⟩ := orderedPair hm i (fun s ↦ q (s,j))
  obtain ⟨v, v', hv, hv', hnv, hpv⟩ := orderedPair hn j (fun s ↦ q (i,s))
  exact (le_total (q (u,j)) (q (i,v))).elim
    (fun hf ↦ noFirst h hm0 hu hv' hnv hf hpv)
    (fun hf ↦ noFirst h.swap (i := j) (j := i) (fun s ↦ hm0 s.swap) hv hu' hnu hf hpu)

end Torus51
