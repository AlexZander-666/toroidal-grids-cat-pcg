import P51Tree

/-!
# Building the actual witness back from labels

For any finite graph with at least three vertices use precisely the segment
from the least to the greatest label. Endpoints are occupied. Interior
positions can be empty, and several leaves can share an attachment.
-/

namespace Torus51
open SimpleGraph Sum

variable {V : Type} {r : ℕ}

/-- An unweighted path with one pendant vertex for each input vertex. -/
def frame (f : V → Fin (r + 1)) : SimpleGraph (Fin (r + 1) ⊕ V) where
  Adj
    | inl i, inl j => (pathGraph (r + 1)).Adj i j
    | inl i, inr v => f v = i
    | inr v, inl i => f v = i
    | inr _, inr _ => False
  symm.symm
    | inl _, inl _, e => Adj.symm e
    | inl _, inr _, e => e
    | inr _, inl _, e => e
    | inr _, inr _, e => e
  loopless.irrefl
    | inl _ => SimpleGraph.irrefl _
    | inr _ => id

variable (f : V → Fin (r + 1))

/-- Spine edges are mapped identically into the frame. -/
def spineMap : pathGraph (r + 1) →g frame f :=
  ⟨inl, fun {_ _} e ↦ e⟩

def retract : (Fin (r + 1) ⊕ V) → Fin (r + 1) := Sum.elim id f

theorem reaches :
    ∀ x, (frame f).Reachable x (inl (retract f x))
  | inl _ => Reachable.rfl
  | inr v => Adj.reachable (show (frame f).Adj (inr v) (inl (f v)) from rfl)

theorem frameConnected : (frame f).Connected :=
  (connected_iff _).mpr ⟨fun x y ↦ (reaches f x).trans
    ((Reachable.map (spineMap f) (pathGraph_preconnected (r + 1)
      (retract f x) (retract f y))).trans (reaches f y).symm), ⟨inl 0⟩⟩

/-- There are at most r spine edges and one new edge per original vertex. -/
def edgeCode : Fin r ⊕ V → (frame f).edgeSet
  | inl i => ⟨s(inl i.castSucc, inl i.succ),
    (mem_edgeSet _).mpr (pathGraph_adj.mpr (Or.inl rfl))⟩
  | inr v => ⟨s(inr v, inl (f v)), (mem_edgeSet _).mpr rfl⟩

theorem edgeCode_onto : Function.Surjective (edgeCode f) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i x y
  have h := (mem_edgeSet _).mp he
  rcases x with i | u <;> rcases y with j | v
  · rcases pathGraph_adj.mp h with h1 | h2
    · let t : Fin r := ⟨i.val, by omega⟩
      exact ⟨inl t, Subtype.ext (Sym2.eq_iff.mpr
        (Or.inl ⟨rfl, congrArg inl (Fin.ext h1)⟩))⟩
    · let t : Fin r := ⟨j.val, by omega⟩
      exact ⟨inl t, Subtype.ext (Sym2.eq_iff.mpr
        (Or.inr ⟨rfl, congrArg inl (Fin.ext h2)⟩))⟩
  · exact ⟨inr v, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, congrArg inl h⟩))⟩
  · exact ⟨inr u, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨rfl, congrArg inl h⟩))⟩
  · exact False.elim h

/-- Connected, with exactly one fewer edge than vertices. -/
theorem frameTree [Fintype V] : (frame f).IsTree := by
  have h := Nat.card_le_card_of_surjective _ (edgeCode_onto f)
  refine isTree_iff_connected_and_card.mpr
    ⟨frameConnected f, Nat.le_antisymm ?_ (frameConnected f).card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_sum, Nat.card_fin] at h ⊢
  omega

/-- The designated vertices are leaves, regardless of collisions in f. -/
theorem frameLeaf (u : V) : Leaf (frame f) (inr u) :=
  ⟨inl (f u), rfl, fun
    | inl _, h => congrArg inl (Eq.symm h)
    | inr _, h => False.elim h⟩

variable [Fintype V]

/-- Occupied endpoints and internal path positions have degree at least two.
When r = 0 this also checks the centre of the star. -/
theorem frameInternal (hsize : 2 < Fintype.card V)
    (hlo : ∃ u, (f u).val = 0) (hhi : ∃ u, (f u).val = r) (i : Fin (r + 1)) :
    ¬ Leaf (frame f) (inl i) := by
  have hW : 2 < Fintype.card (Fin (r + 1) ⊕ V) :=
    hsize.trans_le (Fintype.card_le_of_injective inr inr_injective)
  have occupied (u : V) (h : (f u).val = i.val) : ¬ Leaf (frame f) (inl i) :=
    (frameLeaf f u).other (frameConnected f) hW (Fin.ext h)
  by_cases hl : i.val = 0
  · obtain ⟨u, hu⟩ := hlo
    exact occupied u (hu.trans hl.symm)
  by_cases hr : i.val = r
  · obtain ⟨v, hv⟩ := hhi
    exact occupied v (hv.trans hr.symm)
  let l : Fin (r + 1) := ⟨i.val - 1, by omega⟩
  let j : Fin (r + 1) := ⟨i.val + 1, by omega⟩
  have h₁ : (frame f).Adj (inl i) (inl l) :=
    pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl)))
  have h₂ : (frame f).Adj (inl i) (inl j) := pathGraph_adj.mpr (Or.inl rfl)
  intro ht
  have e : i.val - 1 = i.val + 1 :=
    congrArg Fin.val (inl_injective (ExistsUnique.unique ht h₁ h₂))
  omega

variable (hsize : 2 < Fintype.card V)
  (hlo : ∃ u, (f u).val = 0) (hhi : ∃ u, (f u).val = r)

include hsize hlo hhi

theorem frameLeaves : ∀ t, Leaf (frame f) t ↔ ∃ v : V, inr v = t
  | inl i => ⟨fun h ↦ (frameInternal f hsize hlo hhi i h).elim,
      fun ⟨_, e⟩ ↦ (inl_ne_inr e.symm).elim⟩
  | inr v => ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ frameLeaf f v⟩

theorem frameSpine : Spine (frame f) inl where
  inj := inl_injective
  covers
    | inl i => ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ frameInternal f hsize hlo hhi i⟩
    | inr v => ⟨fun h ↦ (h (frameLeaf f v)).elim, fun ⟨_, e⟩ ↦ (inl_ne_inr e).elim⟩
  step _ _ := Iff.rfl

theorem frameProjection : Projection (frame f) inl (retract f) where
  fixes _ := rfl
  hangs
    | inl i, h => (frameInternal f hsize hlo hhi i h).elim
    | inr _, _ => rfl
  stays
    | inl _, _ => rfl
    | inr v, h => (h (frameLeaf f v)).elim

theorem frameDistance (u v : V) (huv : u ≠ v) :
    (frame f).dist (inr u) (inr v) = gap (f u).val (f v).val + 2 :=
  (frameProjection f hsize hlo hhi).formula (frameSpine f hsize hlo hhi)
    (frameConnected f) (frameLeaf f u) (frameLeaf f v) (inr_injective.ne huv)

omit hlo hhi
variable {G : SimpleGraph V} {p : V → ℕ} {a b : ℕ}

/-- Normalize by the actual minimum and preserve all pair differences. The maximum
minus the minimum is the number of spine edges. -/
theorem Labelling.build (h : Labelling G p a b) :
    ∃ (r : ℕ) (f : V → Fin (r + 1)),
      (∃ u, (f u).val = 0) ∧ (∃ u, (f u).val = r) ∧
      (∀ u v, gap (f u).val (f v).val = gap (p u) (p v)) ∧
      Model G (frame f) inr (a + 2) (b + 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_trans (by decide : 0 < 2) hsize)
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_min_image p Finset.univ_nonempty
  obtain ⟨y, _, hy⟩ := Finset.univ.exists_max_image p Finset.univ_nonempty
  let r := p y - p x
  let g : V → Fin (r + 1) := fun u ↦
    ⟨p u - p x, Nat.lt_succ_of_le (Nat.sub_le_sub_right (hy u (Finset.mem_univ _)) _)⟩
  have left : ∃ u, (g u).val = 0 := ⟨x, Nat.sub_self (p x)⟩
  have right : ∃ u, (g u).val = r := ⟨y, rfl⟩
  have gaps (u v) : gap (g u).val (g v).val = gap (p u) (p v) := by
    have h₁ := hx u (Finset.mem_univ _)
    have h₂ := hx v (Finset.mem_univ _)
    simp only [g, gap]
    omega
  refine ⟨r, g, left, right, gaps, frameTree g, ⟨r + 1, inl,
    frameSpine g hsize left right⟩, inr_injective, frameLeaves g hsize left right,
    Nat.add_le_add_right h.1 2, ?_⟩
  intro u v huv
  rw [frameDistance g hsize left right u v huv, gaps, h.2.2 u v huv]
  omega

/-- This direction constructs a tree without assuming the answer for any graph. -/
theorem Difference.caterpillar (h : Difference G) : CatPCG G := by
  obtain ⟨q, l, u, hq⟩ := h
  obtain ⟨k, g, _, _, _, t⟩ := Labelling.build hsize hq
  exact ⟨Fin (k+1) ⊕ V, inferInstance, frame g, inr, l+2, u+2, t⟩

/-- An actual equivalence on the entire nondegenerate size domain used here. -/
theorem cat_iff_difference : CatPCG G ↔ Difference G :=
  ⟨fun h ↦ h.difference hsize, fun h ↦ Difference.caterpillar hsize h⟩

end Torus51
