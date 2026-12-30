/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWLow
public import WitsBenchmark.V14NewRapidRows40Lower
public import WitsBenchmark.RWGain
public import WitsBenchmark.V14NewRapidRows40HarmBand
@[expose] public section

/-! The fast tests for the prices of the rows. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace RW.G40
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.Gain
open BW BW.Debit BW.Verify
instance d_harm (q : Gain.Quote) (k r d a u h C : ℕ) : Decidable (Rows40Harm.HarmStrict q k r d a u h C) := by
  unfold Rows40Harm.HarmStrict; infer_instance
def harm (q : Gain.Quote) (K r R d D a : ℕ) : Bool :=
  one (fun u h C => decide (35 ≤ q.m ∧ 0 < r ∧ 400 ≤ d ∧ D+a ≤ 4400 ∧ q.k ≤ 47 ∧ (1400 ≤ a ∨ 1300 ≤ a ∧ q.k ≤ 42 ∨ 1200 ≤ a ∧ q.k ≤ 38) ∧ 250000*(q.k+1)+25 ≤ 4160000 + a*(2*(d-400)+a) ∧ Rows40Harm.HarmStrict q K R D a u h C)) r R (raw% 250*((d-400+a-50)/250))
theorem harm_ok {q : Gain.Quote} {K r R d D a : ℕ} (h : harm q K r R d D a = true) : Rows40Harm.HarmBand q K r R d D a := by
  have h := one_ok (G := fun u h C => 35 ≤ q.m ∧ 0 < r ∧ 400 ≤ d ∧ D+a ≤ 4400 ∧ q.k ≤ 47 ∧ (1400 ≤ a ∨ 1300 ≤ a ∧ q.k ≤ 42 ∨ 1200 ≤ a ∧ q.k ≤ 38) ∧ 250000*(q.k+1)+25 ≤ 4160000 + a*(2*(d-400)+a) ∧ Rows40Harm.HarmStrict q K R D a u h C) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows60Rapid.rightCost r (d-400) a = thou (Calc.charge r (r+250*(((d-400)+a-50)/250)))+1 := rfl
  unfold Rows40Harm.HarmBand
  rw [e0,e1,e2]
  exact h
instance d_lower (q : Gain.Quote) (k r d u h C E : ℕ) : Decidable (Rows40LowerCost.Strict q k r d u h C E) := by
  unfold Rows40LowerCost.Strict; infer_instance
def lower (q : Gain.Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ Rows40LowerCost.Strict q K R (25*D) u h C E)) r R 2450 0
theorem lower_ok {q : Gain.Quote} {K r R D : ℕ} (h : lower q K r R D = true) : Rows40LowerCost.Region q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ Rows40LowerCost.Strict q K R (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows40LowerCost.lastCost r = thou (Calc.charge r (r+2450))+1 := rfl
  have e3 : Rows40LowerCost.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold Rows40LowerCost.Region
  rw [e0,e1,e2,e3]
  exact h
end RW.G40
end
