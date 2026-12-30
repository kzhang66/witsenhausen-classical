/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot033_T
@[expose] public section

/-! The sweep for `Paid`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
open Saving Saving.Hard.Price.Acc BW
def feeF (L A D V g B j : Nat) : Nat := BW.pick (Nat.ble (Nat.succ j) 194) (force (nearF L A j) fun x => force (bidF L V D g j) fun y => BW.pick (Nat.ble x y) y x) (raw% 4000*j*(5*L+j)+qS j-B)
theorem fee_lo (b : Plan) (U : Nat) {j : Nat} (hs : j < 194) : fee b U j = BW.pick (Nat.ble (nearF b.L (10*(35-b.K)) j) (bidF b.L (1000000*(10*(35-b.K))+2400*U*U) (2400*U*U) ((6*U+24)/25) j))
        (bidF b.L (1000000*(10*(35-b.K))+2400*U*U) (2400*U*U) ((6*U+24)/25) j) (nearF b.L (10*(35-b.K)) j) := by
  have hi : index U j < 194 := by unfold index; omega
  have e₁ : nearF b.L (10*(35-b.K)) j = near b j := by
    unfold nearF near; rw [cS_eq hs,sS_eq hs]; rfl
  have e₂ : bidF b.L (1000000*(10*(35-b.K))+2400*U*U) (2400*U*U) ((6*U+24)/25) j = bid b U j := by
    have hp : BW.pick (Nat.ble 97 (Nat.sub j ((6*U+24)/25))) 97 (Nat.sub j ((6*U+24)/25)) = index U j := by
      rw [pick_ble]; unfold index; show (if 97 ≤ j-(6*U+24)/25 then 97 else j-(6*U+24)/25) = _; split <;> omega
    unfold bidF bid; rw [hp,cS_eq hi,show 1000000*(10*(35-b.K)) = 10^7*(35-b.K) by omega]; rfl
  rw [e₁,e₂,pick_ble]; unfold fee bill; rw [if_pos hs,if_pos hs]; exact (max_def _ _)
def paidG (L K U : Nat) (xs : Strip) : Bool :=
  force (raw% 10*(35-K)) fun A => force (raw% 2400*U*U) fun D => force (raw% 1000000*A+D) fun V => force (raw% (6*U+24)/25) fun g =>
  force (raw% 10000000*K+1) fun B => sw (feeF L A D V g B) 1000 0 xs 0 0
theorem sweep_ok {b : Plan} {U : Nat} {xs : Strip} (h : paidG b.L b.K U xs = true) : Paid b U xs := by
  intro ⟨j,hj⟩
  unfold paidG at h; rw [Debit.fe,Debit.fe,Debit.fe,Debit.fe,Debit.fe] at h
  have h₁ := sw_ok _ xs 1000 0 xs [] rfl (Nat.zero_le _) h j (Nat.zero_le _) hj
  have e : feeF b.L (10*(35-b.K)) (2400*U*U) (1000000*(10*(35-b.K))+2400*U*U) ((6*U+24)/25) (10000000*b.K+1) j = fee b U j := by
    unfold feeF; rw [pick_ble]
    split
    · rename_i hs; rw [Debit.fe,Debit.fe]; exact (fee_lo b U hs).symm
    · rename_i hs
      have hs : ¬ j < 194 := hs
      unfold fee bill beyond; rw [if_neg hs,if_neg hs,← qS_eq (by omega) hj]; rfl
  exact e ▸ h₁
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
end
