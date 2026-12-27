import P51Main

open SimpleGraph

namespace Contract

def Question : Prop :=
  ∀ {m n : ℕ}, 3 ≤ m → 3 ≤ n →
  ∀ {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree →
  ∀ (k : ℕ) (s : Fin k → W), Function.Injective s →
  (∀ x, T.degree x ≠ 1 ↔ ∃ i, s i = x) →
  (∀ i j, T.Adj (s i) (s j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∀ (e : Fin m × Fin n → W), Function.Injective e →
  (∀ x, T.degree x = 1 ↔ ∃ v, e v = x) →
  ∀ (L U : ℕ), L ≤ U →
  ¬ ∀ u v, u ≠ v → ((cycleGraph m □ cycleGraph n).Adj u v ↔
     L ≤ T.dist (e u) (e v) ∧ T.dist (e u) (e v) ≤ U)

def Both : Prop :=
  ∀ {m n : ℕ}, 3 ≤ m → 3 ≤ n →
   ¬ Torus51.CatPCG (cycleGraph m □ cycleGraph n) ∧
   ¬ Torus51.Difference (cycleGraph m □ cycleGraph n)

def Bridge : Prop :=
  ∀ {V : Type} [Fintype V], 2 < Fintype.card V →
  ∀ {G : SimpleGraph V}, Torus51.CatPCG G ↔ Torus51.Difference G

example : Question := Torus51.original
example : Both := Torus51.classification
example : Bridge := Torus51.cat_iff_difference
end Contract
