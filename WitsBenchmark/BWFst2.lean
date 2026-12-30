/- Fast form of `settled` of P94Cover for marks below 7100 (the branch `fastMidCost`). Same values, statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWFst
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Fst
open Wits.Gaussian.V14.P1B94.Debit Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
open BW BW.Debit BW.Cov
noncomputable section
theorem mid_all : force Wide.packed (fun P => all (fun n => Nat.beq (dbF n) (lk P n)) 1100 3600) = true := by decide +kernel
theorem mid_eq {n : Nat} (hl : 1100 ≤ n) (hu : n < 4700) : db n = Wide.lookup n := by
  have h := mid_all
  rw [fe] at h
  have := (all_iff _ _ _).mp h (n-1100) (by omega)
  rw [show 1100+(n-1100) = n by omega] at this
  rw [← dbF_eq,← lk_eq]; exact Nat.eq_of_beq_eq_true this
def rangeQ (r s a b : Nat) : Bool := both (both (Nat.ble r (raw% 2^40)) (Nat.ble s (raw% 2^40))) (both (Nat.ble a 1100) (both (Nat.ble 6504 b) (Nat.ble b 7099)))
theorem totalQ_eq {r s a b : Nat} (h : rangeQ r s a b = true) : totalC r s a b = midSum r s a b := by
  unfold rangeQ at h
  rw [both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨hr,hs⟩,ha,hl,hu⟩ := h
  unfold totalC midSum
  rw [fe,fe,fe,partC_eq]
  refine sum_shift _ _ _ _ fun k hk => ?_
  unfold tc
  rw [dg_P hr hs (by omega) (by omega),dg_Z (by omega) (by omega) (by omega)]
  unfold midTerm midTick midP midB
  rw [show 3500+5*k = 3100+5*(20*4+k) by omega,mid_eq (n := 3100+5*(20*4+k)) (by omega) (by omega),mid_eq (n := 3100+5*(20*4+k)-a) (by omega) (by omega),
    mid_eq (n := b-(3100+5*(20*4+k)+5)) (by omega) (by omega)]
  rfl
def testQ (i j r₀ s₀ a₀ b₀ u : Nat) : Bool := force r₀ fun r => force s₀ fun s => force a₀ fun a => force b₀ fun b =>
  both (both (both (Nat.ble i 80) (Nat.ble j 200)) (rangeQ r s a b))
    (force (totalC r s a b) fun T => force (stage (raw% i+40) j) fun S =>
      F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endD r s a b))
theorem testQ_ok {i j r s a b u : Nat} (h : testQ i j r s a b u = true) : Wits.Gaussian.V14.P1B94.Debit.settled i j r s a b u := by
  unfold testQ at h
  rw [fe,fe,fe,fe] at h
  have H := both_iff.mp h
  have H₁ := both_iff.mp H.1
  have H₂ := both_iff.mp H₁.1
  have hi := ble_iff.mp H₂.1
  have hj := ble_iff.mp H₂.2
  have h' := H.2
  rw [fe,fe,totalQ_eq H₁.2,endD_eq] at h'
  have e₅ : stage (Nat.add i 40) j = stagePrice (i+40) j := stage_eq _ _ (Nat.add_le_add_right hi 40) hj
  have hb : b ≤ 7099 := by
    have R := H₁.2
    unfold rangeQ at R
    rw [both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff,ble_iff] at R
    exact R.2.2.2
  have e₆ : swiftMidCost r s a b = frac (midSum r s a b) (200000000*denom) := by
    unfold swiftMidCost; rw [if_neg (by omega),fastMidCost_eq]; rfl
  rw [e₅,← e₆] at h'
  unfold Wits.Gaussian.V14.P1B94.Debit.settled
  change F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) (shortFull r s a b) = true at h'
  revert h'
  generalize shortFull r s a b = K
  obtain ⟨top,bot,hb⟩ := K
  intro h'
  replace h' : force top (fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) = true := h'
  rw [fe,fe] at h'
  unfold fin at h'
  rw [ble_iff,tB_eq] at h'
  exact h'
end
end BW.Fst
