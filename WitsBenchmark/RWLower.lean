/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRowsLowerGrid
@[expose] public section

/-! The fast tests for the lower grid. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
/-! fast forms of the conditions -/
def validF (b : Policy) : Bool := BW.both (decide (  b.K ≤ 35 ∧ 4000 ≤ b.P ∧ b.Q ≤ 4000 ∧ b.U ≤ 193 ∧ b.A ≤ 5000 ∧
  16000000 ≤ b.P*b.Q ∧ b.P*b.U = 400*(b.A+50) ∧ b.Z+10*b.U = b.A+50 ∧
  b.Z ≤ 25*b.L ∧ 1000000*b.K+64000*b.Z ≤ 64000*25*b.L+40*b.Z*b.U ∧
  4600+8*b.Z ≤ 200*b.L ∧
  1000000*b.K+10+1940*(4600+8*b.Z) ≤ 24500000+40*b.Z*b.U+1940*200*b.L)) (RW.shP b.L b.K b.P 0)
theorem validF_ok {b : Policy} (h : validF b = true) : Valid b := by
  unfold validF at h
  rw [BW.both_iff] at h
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := of_decide_eq_true h₁
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,fun j => (Nat.sub_zero (b.P*j.val*j.val)) ▸ RW.shP_ok h₂ j j.isLt⟩
instance dSt (b : Policy) (q : Quote) (k r d u h C E F : ℕ) : Decidable (Strict b q k r d u h C E F) := by
  unfold Strict; infer_instance
def regF (b : Policy) (q : Quote) (K r R0 D : ℕ) : Bool :=
  RW.tri (fun u h C E F => decide (35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧ Strict b q K R0 (25*D) u h C E F)) r R0 b.A 0 8000
theorem regF_ok {b : Policy} {q : Quote} {K r R0 D : ℕ} (h : regF b q K r R0 D = true) : Region b q K r R0 D := by
  have h := RW.tri_ok (G := fun u h C E F => 35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧ Strict b q K R0 (25*D) u h C E F) h
  have e0 : Rows60Rapid.leftRate r = RW.thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R0 = RW.thou (Calc.loH (R0+275)) := rfl
  have e2 : cost r b.A = RW.thou (Calc.charge r (r+b.A))+1 := rfl
  have e3 : cost r 0 = RW.thou (Calc.charge r (r+0))+1 := rfl
  have e4 : cost r 8000 = RW.thou (Calc.charge r (r+8000))+1 := rfl
  unfold Region
  rw [e0,e1,e2,e3,e4]
  exact h
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end
