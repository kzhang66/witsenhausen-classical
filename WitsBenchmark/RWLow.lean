/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40LowBand
@[expose] public section

/-! The fast tests for the prices of the rows. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace RW.GLow
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.Gain
open BW BW.Debit BW.Verify
instance d_low (q : Gain.Quote) (k r d u h C E : ℕ) : Decidable (Rows40LowCost.Strict q k r d u h C E) := by
  unfold Rows40LowCost.Strict; infer_instance
def low (q : Gain.Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ Rows40LowCost.Strict q K R (25*D) u h C E)) r R 2450 0
theorem low_ok {q : Gain.Quote} {K r R D : ℕ} (h : low q K r R D = true) : Rows40LowCost.Region q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ Rows40LowCost.Strict q K R (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows40LowCost.lastCost r = thou (Calc.charge r (r+2450))+1 := rfl
  have e3 : Rows40LowCost.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold Rows40LowCost.Region
  rw [e0,e1,e2,e3]
  exact h
end RW.GLow
end
