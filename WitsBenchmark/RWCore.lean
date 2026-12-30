/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWTac
public import WitsBenchmark.RWBand
public import WitsBenchmark.V14NewRapidRows60Core
@[expose] public section

/-! The fast tests for the bands and prices of the core rows. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace RW.Core
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open BW BW.Debit BW.Verify
def paid (b : Early.Band) : Bool := both (hdB 35 b.K b.P b.Q) (both (shP b.L b.K b.P b.B) (loT 1 0 0 b.L b.K b.P b.B))
theorem paid_ok {b : Early.Band} (h : paid b = true) : Early.Paid b := by
  unfold paid at h
  rw [both_iff,both_iff] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨h₃,h₄,h₅⟩ := hdB_ok h₀
  refine ⟨h₃,h₄,h₅,fun j => shP_ok h₁ j j.isLt,fun j => ?_⟩
  have h := loT_ok h₂ j j.isLt
  unfold Early.longOK Early.tax
  rw [Nat.zero_mul] at h
  exact h
def rais60 (b : Early.Band) : Bool := both (hdB 50 b.K b.P b.Q) (both (shR 2000 b.L b.K b.P b.B) (loT 1 0 0 b.L b.K b.P b.B))
theorem rais60_ok {b : Early.Band} (h : rais60 b = true) : Early.Raised b := by
  unfold rais60 at h
  rw [both_iff,both_iff] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨h₃,h₄,h₅⟩ := hdB_ok h₀
  refine ⟨h₃,h₄,h₅,fun j => shR_ok h₁ j j.isLt,fun j => ?_⟩
  have h := loT_ok h₂ j j.isLt
  unfold Early.longOK Early.tax
  rw [Nat.zero_mul] at h
  exact h
instance dS1 (b : Early.Band) (q : Quote) (k r d u h C E : ℕ) : Decidable (FirstGrid.Strict b q k r d u h C E) := by
  unfold FirstGrid.Strict; infer_instance
def firstG (b : Early.Band) (q : Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ 2000 ≤ b.Q ∧ FirstGrid.Strict b q K R (25*D) u h C E)) r R 8000 0
theorem firstG_ok {b : Early.Band} {q : Quote} {K r R D : ℕ} (h : firstG b q K r R D = true) : FirstGrid.Region b q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ 2000 ≤ b.Q ∧ FirstGrid.Strict b q K R (25*D) u h C E) h
  have e0 : Rows60.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : FirstGrid.lastCost r = thou (Calc.charge r (r+8000))+1 := rfl
  have e3 : FirstGrid.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold FirstGrid.Region
  rw [e0,e1,e2,e3]
  exact h
instance dS2 (q : Quote) (k r d a u h C : ℕ) : Decidable (Strict q k r d a u h C) := by
  unfold Strict; infer_instance
def bandG (q : Quote) (K r R d D a : ℕ) : Bool :=
  one (fun u h C => decide (35 ≤ q.m ∧ 0 < r ∧ 50 ≤ d+a ∧ D+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧ Strict q K R D a u h C)) r R (raw% 250*((d+a-50)/250))
theorem bandG_ok {q : Quote} {K r R d D a : ℕ} (h : bandG q K r R d D a = true) : Band q K r R d D a := by
  have h := one_ok (G := fun u h C => 35 ≤ q.m ∧ 0 < r ∧ 50 ≤ d+a ∧ D+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧ Strict q K R D a u h C) h
  have e0 : Rows60.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows60.rightCost r d a = thou (Calc.charge r (r+250*((d+a-50)/250)))+1 := rfl
  unfold Band
  rw [e0,e1,e2]
  exact h
end RW.Core
end
