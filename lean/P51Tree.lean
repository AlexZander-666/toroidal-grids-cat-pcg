import P51Order
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The tree definition and its metric

A leaf has exactly one neighbour. The nonleaves, with their induced edges,
are indexed by the vertices of an ordinary path. Distances are Mathlib
graph distances, not a field in the representation.
-/

namespace Torus51
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {T : SimpleGraph W} {k : ℕ}

/-- Degree one, defined without a choice of adjacency decision procedure. -/
def Leaf (T : SimpleGraph W) (x : W) : Prop := ∃! y, T.Adj x y

/-- Deleting the leaves leaves exactly the indicated path. -/
structure Spine (T : SimpleGraph W) (s : Fin k → W) : Prop where
  inj : Function.Injective s
  covers : ∀ x, ¬ Leaf T x ↔ ∃ i, s i = x
  step : ∀ i j, T.Adj (s i) (s j) ↔ (pathGraph k).Adj i j

/-- All leaves are used exactly once. Only distinct vertices are tested. -/
structure Model (G : SimpleGraph V) (T : SimpleGraph W) (e : V → W) (L U : ℕ) : Prop where
  tree : T.IsTree
  spine : ∃ k, ∃ s : Fin k → W, Spine T s
  inj : Function.Injective e
  leaves : ∀ x, Leaf T x ↔ ∃ v, e v = x
  endpoints : L ≤ U
  realizes : ∀ v w, v ≠ w → (G.Adj v w ↔ L ≤ T.dist (e v) (e w) ∧ T.dist (e v) (e w) ≤ U)

/-- Cat-PCG with a finite unweighted tree and a common closed integer interval. -/
def CatPCG (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (e : V → W) (L U : ℕ), Model G T e L U

variable {x y z : W} {s : Fin k → W}

/-- Every walk leaving a leaf must start with its unique edge. -/
theorem Leaf.walkBound (hx : Leaf T x) (hxy : T.Adj x y) (hxz : x ≠ z)
    (p : T.Walk x z) : T.dist y z + 1 ≤ p.length := by
  cases p
  · exact (hxz rfl).elim
  · rename_i v e q
    exact (show T.dist y z = T.dist v z from
      congrArg (fun t ↦ T.dist t z) (ExistsUnique.unique hx hxy e)).symm ▸
        Nat.succ_le_succ (dist_le q)

/-- The first step out of a leaf costs exactly one. -/
theorem Leaf.dist (hx : Leaf T x) (hc : T.Connected) (hxy : T.Adj x y) (hxz : x ≠ z) :
    T.dist x z = T.dist y z + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x z
  have lo := hx.walkBound hxy hxz p
  have hi := hc.dist_triangle (u := x) (v := y) (w := z)
  have one := dist_eq_one_iff_adj.mpr hxy
  omega

/-- Two adjacent leaves would exhaust their connected component. -/
theorem Leaf.other [Fintype W] (hx : Leaf T x) (hc : T.Connected)
    (hsize : 2 < Fintype.card W) (hxy : T.Adj x y) : ¬ Leaf T y := by
  classical
  intro hy
  have hsub : (Finset.univ : Finset W) ⊆ {x,y} := by
    intro z _
    by_cases h : x = z
    · exact Finset.mem_insert.mpr (Or.inl h.symm)
    by_cases j : y = z
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr j.symm))
    have d := hx.dist hc hxy h
    have d' := hy.dist hc hxy.symm j
    omega
  exact hsize.not_ge (by simpa using (Finset.card_le_card hsub).trans Finset.card_le_two)

/-- Retract each leaf to its neighbour and keep every spine vertex fixed. -/
structure Projection (T : SimpleGraph W) (s : Fin k → W) (c : W → Fin k) : Prop where
  fixes : ∀ i, c (s i) = i
  hangs : ∀ t, Leaf T t → T.Adj t (s (c t))
  stays : ∀ t, ¬ Leaf T t → s (c t) = t

theorem Spine.internal (hs : Spine T s) (i : Fin k) : ¬ Leaf T (s i) :=
  (hs.covers (s i)).mpr ⟨i, rfl⟩

theorem Spine.project [Fintype W] (hs : Spine T s) (hc : T.Connected)
    (hsize : 2 < Fintype.card W) : ∃ c, Projection T s c := by
  have ext (t : W) : ∃ i, (Leaf T t → T.Adj t (s i)) ∧ (¬ Leaf T t → s i = t) := by
    by_cases ht : Leaf T t
    · obtain ⟨u, hu⟩ := ExistsUnique.exists ht
      obtain ⟨i, e⟩ := (hs.covers u).mp (Leaf.other ht hc hsize hu)
      exact ⟨i, fun _ ↦ e.symm ▸ hu, fun h ↦ (h ht).elim⟩
    obtain ⟨i, e⟩ := (hs.covers t).mp ht
    exact ⟨i, fun h ↦ (ht h).elim, fun _ ↦ e⟩
  obtain ⟨c, h⟩ := Classical.axiomOfChoice ext
  exact ⟨c, fun i ↦ hs.inj ((h (s i)).2 (hs.internal i)),
    fun t ↦ (h t).1, fun t ↦ (h t).2⟩

variable {c : W → Fin k}

/-- An edge either contracts to a point or traverses one spine edge. -/
theorem Projection.step (hc : Projection T s c) (hs : Spine T s) (e : T.Adj x y) :
    c x = c y ∨ (pathGraph k).Adj (c x) (c y) := by
  by_cases hx : Leaf T x
  · have h := ExistsUnique.unique hx e (hc.hangs x hx)
    exact Or.inl ((congrArg c h).trans (hc.fixes _)).symm
  by_cases hy : Leaf T y
  · have h := ExistsUnique.unique hy e.symm (hc.hangs y hy)
    exact Or.inl ((congrArg c h).trans (hc.fixes _))
  exact Or.inr ((hs.step _ _).mp
    ((hc.stays x hx).symm ▸ (hc.stays y hy).symm ▸ e))

theorem Projection.walk (hc : Projection T s c) (hs : Spine T s) (p : T.Walk x y) :
    gap (c x).val (c y).val ≤ p.length := by
  induction p
  · simp [gap]
  · rename_i x u y e q ih
    have h := (hc.step hs e).imp (fun h ↦ congrArg Fin.val h) pathGraph_adj.mp
    rw [Walk.length_cons]
    unfold gap at *
    omega

/-- The actual spine segment gives the reverse bound on distances along it. -/
theorem Spine.upper (hs : Spine T s) (ht : T.Connected) (i j : Fin k)
    (le : i.val ≤ j.val) : T.dist (s i) (s j) ≤ j.val - i.val := by
  obtain ⟨j, hj⟩ := j
  change i.val ≤ j at le
  induction j, le using Nat.le_induction
  · simp
  · rename_i j le ih
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have ih' := ih hj'
    have one : T.dist (s ⟨j,hj'⟩) (s ⟨j+1,hj⟩) = 1 :=
      dist_eq_one_iff_adj.mpr ((hs.step _ _).mpr (pathGraph_adj.mpr (Or.inl rfl)))
    have t := ht.dist_triangle (u := s i) (v := s ⟨j,hj'⟩) (w := s ⟨j+1,hj⟩)
    simp only at ih' ⊢
    omega

/-- No walk can shorten the spine segment. -/
theorem Projection.distance (hc : Projection T s c) (hs : Spine T s) (ht : T.Connected)
    (i j : Fin k) : T.dist (s i) (s j) = gap i.val j.val := by
  obtain ⟨p, hp⟩ := ht.exists_walk_length_eq_dist (s i) (s j)
  have lo := hc.walk hs p
  rw [hc.fixes, hc.fixes, hp] at lo
  refine Nat.le_antisymm ?_ lo
  unfold gap
  rcases le_total i.val j.val with h | h
  · exact (hs.upper ht i j h).trans (Nat.le_add_left _ _)
  · rw [dist_comm]
    exact (hs.upper ht j i h).trans (Nat.le_add_right _ _)

/-- Both leaf steps are mandatory, even for leaves on the same spine vertex. -/
theorem Projection.formula (hc : Projection T s c) (hs : Spine T s) (ht : T.Connected)
    (hx : Leaf T x) (hy : Leaf T y) (hne : x ≠ y) :
    T.dist x y = gap (c x).val (c y).val + 2 := by
  have hne' : y ≠ s (c x) := fun e ↦ hs.internal _ (e ▸ hy)
  rw [hx.dist ht (hc.hangs x hx) hne, dist_comm, hy.dist ht (hc.hangs y hy) hne',
    dist_comm, hc.distance hs ht]

variable {e : V → W} {L U : ℕ}

theorem Model.leaf (h : Model G T e L U) (u : V) : Leaf T (e u) :=
  (h.leaves _).mpr ⟨u, rfl⟩

/-- On this domain a single positive label function recovers all the leaf distances. -/
theorem Model.positions [Fintype V] [Fintype W] (h : Model G T e L U)
    (hsize : 2 < Fintype.card V) :
    ∃ p : V → ℕ, (∀ u, 0 < p u) ∧
      ∀ u v, u ≠ v → T.dist (e u) (e v) = gap (p u) (p v) + 2 := by
  obtain ⟨k, s, hs⟩ := h.spine
  obtain ⟨c, hc⟩ := hs.project h.tree.connected
    (hsize.trans_le (Fintype.card_le_of_injective _ h.inj))
  refine ⟨fun t ↦ (c (e t)).val + 1, fun _ ↦ Nat.zero_lt_succ _, ?_⟩
  intro u v huv
  rw [hc.formula hs h.tree.connected (h.leaf u) (h.leaf v) (h.inj.ne huv)]
  simp [gap]

/-- Truncate the lower endpoint at zero after subtracting two. -/
theorem Model.recover [Fintype V] [Fintype W] (h : Model G T e L U)
    (hsize : 2 < Fintype.card V) (hu : 2 ≤ U) :
    ∃ p, Labelling G p (L - 2) (U - 2) := by
  obtain ⟨p, hp, hd⟩ := h.positions hsize
  refine ⟨p, Nat.sub_le_sub_right h.endpoints 2, hp, ?_⟩
  intro u v huv
  rw [h.realizes u v huv, hd u v huv]
  omega

/-- If the upper endpoint lies below two, the graph must be edgeless.
In that case constant positive labels and interval [1,1] suffice. -/
theorem CatPCG.difference [Fintype V] (h : CatPCG G) (hsize : 2 < Fintype.card V) :
    Difference G := by
  obtain ⟨W, fW, T, e, L, U, t⟩ := h
  by_cases hu : 2 ≤ U
  · obtain ⟨p, hp⟩ := t.recover hsize hu
    exact ⟨p, L - 2, U - 2, hp⟩
  obtain ⟨p, _, hd⟩ := t.positions hsize
  refine ⟨fun _ ↦ 1, 1, 1, le_rfl, fun _ ↦ Nat.zero_lt_succ _, ?_⟩
  intro u v hne
  rw [t.realizes u v hne, hd u v hne]
  simp only [gap]
  omega

/-- In the original unweighted tree model no toroidal grid of these sizes is represented. -/
theorem noCaterpillar {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ CatPCG (cycleGraph m □ cycleGraph n) := by
  intro h
  apply noDifference hm hn (h.difference _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.lt_of_lt_of_le (show 2 < 3 * 3 by decide) (Nat.mul_le_mul hm hn)

end Torus51
