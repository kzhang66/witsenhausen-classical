/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRowsLowerReserve
@[expose] public section

/-! The fast test for the schedules with a reserve. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Rows60Rapid (radius)
/-! fast forms of the conditions -/
def validF (b : Policy) : Bool := BW.both (decide (b.K ≤ 70 ∧ b.W ≤ 5000 ∧ b.A ≤ 4200 ∧ 20 ≤ b.P ∧ b.P ≤ 40 ∧ 4000 ≤ b.Q ∧
  160000 ≤ b.P*b.Q ∧ tax b 800+10000000*b.K ≤ 4000*800*(5*b.L+800) ∧ 80*b.A+2*b.P*(8000-b.W) ≤ 640000+2000*b.L))
  (BW.both (RW.shV RW.hiS b.L b.K b.W b.A b.P) (RW.loV b.L b.K b.W b.A b.P))
theorem validF_ok {b : Policy} (h : validF b = true) : Valid b := by
  unfold validF at h
  rw [BW.both_iff,BW.both_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := of_decide_eq_true h₁
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,fun j => RW.shV_ok RowsDebit.hiS_eq RowsDebit.cosHi_lt h₂ j j.isLt,fun j => RW.loV_ok h₃ j j.isLt⟩
instance dSt (b : Policy) (q : Quote) (k r d u h C E : ℕ) : Decidable (Strict b q k r d u h C E) := by
  unfold Strict; infer_instance
def regF (b : Policy) (q : Quote) (K r R0 D : ℕ) : Bool :=
  RW.two (fun u h C E => decide (35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧ Strict b q K R0 (25*D) u h C E)) r R0 b.A 8000
theorem regF_ok {b : Policy} {q : Quote} {K r R0 D : ℕ} (h : regF b q K r R0 D = true) : Region b q K r R0 D := by
  have h := RW.two_ok (G := fun u h C E => 35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧ Strict b q K R0 (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = RW.thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R0 = RW.thou (Calc.loH (R0+275)) := rfl
  have e2 : cost r b.A = RW.thou (Calc.charge r (r+b.A))+1 := rfl
  have e3 : cost r 8000 = RW.thou (Calc.charge r (r+8000))+1 := rfl
  unfold Region
  rw [e0,e1,e2,e3]
  exact h
def prF (C G k J D R0 : ℕ) (b : Policy) (gs : List Offer) : ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool) (fun r => Nat.ble (Nat.succ R0) r)
  (fun g _ ih r => BW.both (decide (g.upper % 25 = 0 ∧ k ≤ g.q.k ∧ Authorize C G J b.L k g.q.m)) (BW.both (BW.force r fun r => regF b g.q k r g.upper D) (ih (g.upper+25)))) gs
theorem prF_ok {C G k J D R0 : ℕ} {b : Policy} {gs : List Offer} : ∀ r, prF C G k J D R0 b gs r = true → Prices C G k J D R0 b r gs := by
  induction gs with
  | nil => intro r h; rw [Prices]; exact BW.ble_iff.mp h
  | cons g gs ih =>
    intro r h
    have h : BW.both (decide (g.upper % 25 = 0 ∧ k ≤ g.q.k ∧ Authorize C G J b.L k g.q.m)) (BW.both (BW.force r fun r => regF b g.q k r g.upper D) (prF C G k J D R0 b gs (g.upper+25))) = true := h
    rw [BW.both_iff,BW.both_iff,BW.Debit.fe] at h
    have h₁ := of_decide_eq_true h.1
    rw [Prices]
    exact ⟨h₁.1,h₁.2.1,h₁.2.2,regF_ok h.2.1,ih _ h.2.2⟩
/-- the whole schedule -/
def schF (C G k A B : ℕ) (xs : List Strip) : ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool) (fun d => decide (165 < d ∨ C+182*182 ≤ 400*k+d*d))
  (fun a _ ih d => BW.both (decide (a.b.L=d ∧ k < a.b.K ∧ FloorOK C k d a.D a.J)) (BW.both (validF a.b) (BW.both (prF C G k a.J a.D (radius B 181) a.b a.quotes (radius A a.J)) (ih (a.D+1))))) xs
theorem schF_ok {C G k A B : ℕ} {xs : List Strip} : ∀ d, schF C G k A B xs d = true → Schedule C G k A B d xs := by
  induction xs with
  | nil => intro d h; rw [Schedule]; exact of_decide_eq_true h
  | cons a xs ih =>
    intro d h
    have h : BW.both (decide (a.b.L=d ∧ k < a.b.K ∧ FloorOK C k d a.D a.J)) (BW.both (validF a.b) (BW.both (prF C G k a.J a.D (radius B 181) a.b a.quotes (radius A a.J)) (schF C G k A B xs (a.D+1)))) = true := h
    rw [BW.both_iff,BW.both_iff,BW.both_iff] at h
    have h₁ := of_decide_eq_true h.1
    rw [Schedule]
    exact ⟨h₁.1,validF_ok h.2.1,h₁.2.1,h₁.2.2,prF_ok _ h.2.2.1,ih _ h.2.2.2⟩
theorem sch_ok {C G k A B d : ℕ} {xs : List Strip} (h : schF C G k A B xs d = true) : Schedule C G k A B d xs := schF_ok d h
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
