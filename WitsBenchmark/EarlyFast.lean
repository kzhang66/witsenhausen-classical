/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14EarlyTier
@[expose] public section

/-! A fast test of `Gain.Early.Paid`: the 607 conditions `longOK` follow from the two end points, the 194 conditions `shortOK` are tested one by one on plain numbers. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Early
open BW BW.Debit Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
open Wits.Gaussian.V14.Saving.Hard.Price.Acc
noncomputable section
def shr1 (L K P B j : Nat) : Bool := Nat.ble (raw% (P*j*j-B)*1000000000) (raw% 10*(35-K)*cosLo j+2*L*sinLo j+4000000000000*j*j)
def lng (L K P B j : Nat) : Bool := Nat.ble (raw% P*j*j-B+10000000*K+1) (raw% 4000*j*(5*L+j))
def pd (L K P Q B : Nat) : Bool := both (both (Nat.ble K 35) (both (Nat.ble 16000000 (raw% P*Q)) (Nat.ble Q 4000)))
  (both (both (lng L K P B 194) (lng L K P B 800)) (all (shr1 L K P B) 0 194))
theorem long {P B c L j : ℕ} (h : 194 ≤ j) (h' : j ≤ 800) (a : P*194*194-B+c+1 ≤ 4000*194*(5*L+194)) (b : P*800*800-B+c+1 ≤ 4000*800*(5*L+800)) :
    P*j*j-B+c+1 ≤ 4000*j*(5*L+j) := by
  rcases Nat.le_total (P*j*j) B with h₀ | h₀
  · rw [Nat.sub_eq_zero_of_le h₀,Nat.zero_add]
    have h₁ : 4000*194*(5*L+194) ≤ 4000*j*(5*L+j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.add_le_add_left h _)
    omega
  · have a' : P*194*194+c+1 ≤ 4000*194*(5*L+194)+B := by omega
    have b' : P*800*800+c+1 ≤ 4000*800*(5*L+800)+B := by omega
    suffices P*j*j+c+1 ≤ 4000*j*(5*L+j)+B by omega
    zify at *
    have x : (0:ℤ) ≤ j-194 := by omega
    have y : (0:ℤ) ≤ 800-j := by omega
    rcases le_total (P:ℤ) 4000 with hp | hp
    · nlinarith [mul_nonneg x (Int.natCast_nonneg L),mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg x (show (0:ℤ) ≤ j+194 by omega))]
    · have k := mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg x y)
      nlinarith [mul_le_mul_of_nonneg_left a' y,mul_le_mul_of_nonneg_left b' x]
theorem paid {b : Band} (h : pd b.L b.K b.P b.Q b.B = true) : Paid b := by
  unfold pd at h
  rw [both_iff,both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,all_iff] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩,h₆⟩ := h
  refine ⟨h₁,h₂,h₃,fun j => ?_,fun j => ?_⟩
  · have := h₆ j.val j.isLt
    rw [Nat.zero_add] at this
    exact ble_iff.mp this
  · have h₇ := long (j := 194+j.val) (by omega) (by have := j.isLt; omega) (ble_iff.mp h₄) (ble_iff.mp h₅)
    exact h₇
end
end BW.Early
