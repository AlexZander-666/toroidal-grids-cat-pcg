import P51Main

/-! Small independent checks of the intended definitions, separate from the proof. -/

open SimpleGraph Torus51

/-- The wrap edge is present. -/
example : (cycleGraph 3 □ cycleGraph 4).Adj (0,0) (0,3) :=
  (torusAdj ..).mpr (by decide)

/-- The mixed step is not a diagonal edge. -/
example : ¬ (cycleGraph 3 □ cycleGraph 4).Adj (0,0) (1,1) :=
  (not_congr (torusAdj ..)).mpr (by decide)

/-- A step on the three-cycle really does wrap. -/
example : (cycleGraph 3 □ cycleGraph 4).Adj (0,0) (2,0) :=
  (torusAdj ..).mpr (by decide)

/-- Coincident positive labels on three distinct vertices are permitted. -/
example : Labelling (cycleGraph 3) (fun _ ↦ 7) 0 0 := by
  unfold Labelling
  decide +kernel

/-- Concrete four-cycle using a proper subset of the available positions. -/
example : Labelling (cycleGraph 4)
    (fun i ↦ if i.val = 0 then 1 else if i.val = 1 then 4 else if i.val = 2 then 9 else 6)
    3 5 := by
  unfold Labelling
  decide +kernel

/-- Stress tests of the two logically separate hypotheses used at the corner. -/
def close (a b x y : ℕ) : Prop := a ≤ gap x y ∧ gap x y ≤ b

/-- Drop the requirement that the corner miss the centre.
The middle can be missed even though the centre is minimal. -/
example :
    let o := 1
    let x := 3
    let y := 4
    let z := 7
    let w := 5
    o ≤ x ∧ o ≤ w ∧ x < y ∧ y < z ∧
    close 2 7 o x ∧ close 2 7 o y ∧ close 2 7 o z ∧
    close 2 7 w x ∧ close 2 7 w z ∧ close 2 7 o w ∧ ¬ close 2 7 w y := by
  unfold close
  decide +kernel

/-- Drop minimality only. The first arm lies on the other side of the centre. -/
example :
    let o := 5
    let x := 1
    let y := 7
    let z := 9
    let w := 6
    x < o ∧ o ≤ w ∧ x < y ∧ y < z ∧
    close 2 6 o x ∧ close 2 6 o y ∧ close 2 6 o z ∧
    close 2 6 w x ∧ close 2 6 w z ∧ ¬ close 2 6 o w ∧ ¬ close 2 6 w y := by
  unfold close
  decide +kernel
