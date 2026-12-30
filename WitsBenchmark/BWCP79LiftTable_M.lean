/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP62Bound
public import WitsBenchmark.V14CP64Projection
public import WitsBenchmark.V14CP63Bars
public import WitsBenchmark.V14CP62Weighted

public import WitsBenchmark.BWCP72Bands

/- Source module: BWCP64Boxes_M -/
@[expose] public section

/-! ### BWCP64Boxes -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
set_option maxHeartbeats 140000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem case108_0x5 : Grid 0 108 5 8492 3103 80 2725 491 170 4945 [(4273, 491), (4452, 491), (4579, 491), (4670, 491), (4737, 491), (4787, 491), (4825, 491), (4855, 491), (4881, 471), (4913, 398), (4945, 281)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_0x7 : Grid 0 108 7 12015 3103 130 2725 491 170 4945 [(4366, 491), (4606, 491), (4776, 491), (4900, 491), (4945, 334)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_0x10 : Grid 0 108 10 17409 3103 206 2725 491 170 4945 [(4431, 491), (4711, 491), (4908, 491), (4945, 303)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_7x7 : Grid 7 108 7 17246 3872 136 2725 491 220 5211 [(4407, 491), (4662, 491), (4831, 491), (4947, 491), (5029, 491), (5089, 491), (5135, 491), (5174, 458), (5211, 319)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_7x10 : Grid 7 108 10 26314 3872 214 2725 491 220 5211 [(4480, 491), (4778, 491), (4974, 491), (5110, 491), (5210, 491), (5211, 16)] := by fee_decide [Grid,Chain,Box,Bill]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end

/-! ### BWFee3 -/
section
/-! A Boolean test for the grids of V14CP62Bound (modules CP62Boxes, CP63Boxes, CP67Outer). Unfolding them on concrete numbers by `simp` makes the
kernel replay the unfolding, which is as dear as the old evaluation; here the implication is proved once for all arguments. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open BW
noncomputable section
theorem frc3 {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def a₁ : Nat := 3132
def a₂ : Nat := 468
def a₃ : Nat := 1425000*270
def a₄ : Nat := 25000*270
def uG : Nat := Wits.Gaussian.V14.Outer.Gap.unit
def winT (z B Q K C l h t : Nat) : Bool := force (raw% l-K+a₂) fun x => force (raw% h+B) fun y => force (tlF z y x) fun v => force (raw% 57*Nat.pow (l-Q) 2) fun q => force uG fun U =>
  both (both (Nat.ble (raw% K+a₁) l) (both (Nat.ble Q l) (Nat.ble t K)))
    (both (pick (Nat.beq t K) true (Nat.ble (raw% 1425000*C+57*Nat.pow Q 2) (raw% 100*Nat.pow t 2+q+a₃)))
      (both (Nat.ble (raw% 4*t*U) (raw% 57*(l-t)*v)) (Nat.ble (raw% (1425000*C+57*Nat.pow Q 2)*U) (raw% 1425*Nat.pow (l-t) 2*v+(100*Nat.pow t 2+q)*U))))
theorem winT_ok {z B Q K C l h t : Nat} (H : winT z B Q K C l h t = true) : Window z B Q K C l h t := by
  unfold winT at H
  simp only [frc3,both_iff,ble_iff,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq] at H
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩ := H
  unfold Window
  rw [tl_swap]
  unfold a₁ at h₁
  unfold a₂ uG at h₅ h₆
  refine ⟨h₁,h₂,h₃,?_,h₅,h₆⟩
  by_cases e : t = K
  · exact Or.inl e
  · right
    rw [show Nat.beq t K = false from by rw [Bool.eq_false_iff]; exact fun h => e (Nat.eq_of_beq_eq_true h)] at h₄
    have h₄ := ble_iff.mp h₄
    unfold a₃ at h₄
    exact h₄
def blkT (z B Q K C D : Nat) (hs : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun l => Nat.ble D l) (fun h _ ih l => both (winT z B Q K C l h.1 h.2) (ih h.1)) hs
theorem blkT_ok {z B Q K C D : Nat} : ∀ (hs : List (Nat × Nat)) (l : Nat), blkT z B Q K C D hs l = true → Block z B Q K C D l hs
  | [], l, H => by rw [Block]; exact ble_iff.mp H
  | h::hs, l, H => by
    have H' := both_iff.mp H
    rw [Block]
    exact ⟨winT_ok H'.1,blkT_ok hs h.1 H'.2⟩
def gridT (A J b z w B Q K C D : Nat) (hs : List (Nat × Nat)) : Bool := force (Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A) fun o => force (CutBills.width b) fun W =>
  both (both (both (Nat.ble (raw% W+1) o) (Nat.ble 1 z)) (both (Nat.ble w z) (Nat.ble (raw% (z-w)*25*b) (raw% z*B))))
    (both (both (cert (raw% 25*(o-W)) (raw% 25*(o+J)) z) (cert (raw% 25*o) (raw% 25*(o+J)) w))
      (both (both (Nat.ble Q D) (Nat.ble (raw% Nat.pow Q 2+25000*C) (raw% Nat.pow (D-Q) 2+a₄))) (blkT z B Q K C D hs 4025)))
def gridG (o W A J b z w B Q K C D : Nat) (hs : List (Nat × Nat)) : Prop :=
  W < o ∧ 0 < z ∧ w ≤ z ∧ (z-w)*25*b ≤ z*B ∧ CutBills.Numeric.Certified (25*(o-W)) (25*(o+J)) z ∧
  CutBills.Numeric.Certified (25*o) (25*(o+J)) w ∧ Q ≤ D ∧ Q^2+25000*C ≤ (D-Q)^2+a₄ ∧ Block z B Q K C D 4025 hs
theorem gridG_of {A J b z w B Q K C D : Nat} {hs : List (Nat × Nat)} (H : gridT A J b z w B Q K C D hs = true) : gridG (Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A) (CutBills.width b) A J b z w B Q K C D hs := by
  unfold gridT at H
  rw [frc3,frc3] at H
  generalize Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A = o at *
  generalize CutBills.width b = W at *
  have H₁ := both_iff.mp H
  have H₂ := both_iff.mp H₁.1
  have H₃ := both_iff.mp H₂.1
  have H₄ := both_iff.mp H₂.2
  have H₅ := both_iff.mp H₁.2
  have H₆ := both_iff.mp H₅.1
  have H₇ := both_iff.mp H₅.2
  have H₈ := both_iff.mp H₇.1
  exact ⟨ble_iff.mp H₃.1,ble_iff.mp H₃.2,ble_iff.mp H₄.1,ble_iff.mp H₄.2,cert_ok H₆.1,cert_ok H₆.2,ble_iff.mp H₈.1,ble_iff.mp H₈.2,blkT_ok hs 4025 H₇.2⟩
theorem grid_of {A J b z w B Q K C D : Nat} {hs : List (Nat × Nat)} (H : gridT A J b z w B Q K C D hs = true) : Grid A J b z w B Q K C D hs := by
  have h := gridG_of H
  unfold gridG a₄ at h
  unfold Grid
  rw [Nat.sub_zero]
  exact h
end
end BW.Fee
end
end

/- Source module: BWCP67Outer -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}

theorem free_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hl₀ : m ≤ a-r) (hb : WeightBand a m β)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : K+3132 ≤ l) (hK : 468 ≤ K)
    (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z)
    (hW : Numeric.trial w ≤ floorProb p A J 0) (hw : Numeric.trial w ≤ Numeric.trial z)
    (hβ : (Numeric.trial z-Numeric.trial w)*β ≤ Numeric.trial z*((B:ℝ)/1000))
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
    (u-leftSignal T (a+q))^2 * val (tally z (h+B) (l-K+468)) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (K:ℝ)+3132 ≤ l := by exact_mod_cast hl
  have hn : 3600 ≤ l-K+468 := by omega
  have hg : 0 < (((l-K+468:ℕ):ℝ)-468)/1000 := by
    have h₁ : (3600:ℝ) ≤ ((l-K+468:ℕ):ℝ) := by exact_mod_cast hn
    linarith only [h₁]
  have he : (((l-K+468:ℕ):ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    linarith only [hd.1,hj]
  have ho' : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have h₁ := subset_edge hl hK
  have hbar := barrier_cost (B:=baseOdds (Numeric.trial z) ((h:ℝ)/1000+(B:ℝ)/1000))
    ht ho' (hg.trans_le he) le_rfl measurableSet_Ioc (fun _ hy => (h₁ hy).2)
    (fun _ => mul_pos (Numeric.positive hz) (Real.exp_pos _))
    (fun _ hy => split_odds ht hp hk' hi ho hl₀ hb ha hq
      (by unfold node; positivity) hM hW (by positivity) (by unfold Numeric.trial;positivity)
      hw hβ hd.2 (by linarith only [hd.1,(h₁ hy).1]))
  rw [show (h:ℝ)/1000+(B:ℝ)/1000=((h+B:ℕ):ℝ)/1000 by push_cast;ring] at hbar
  have hh := risk_sum (D:=((h+B:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)


theorem free_payment (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hl₀ : m ≤ a-r) (hb : WeightBand a m β)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hK : 468 ≤ K) (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    {steps : List (ℕ × ℕ)} (he : Grid A J b z w B Q K C D steps) : False := by
  obtain ⟨h₀,hz,hW,hb',hz',hw',hD,hv',hG⟩ := he
  obtain ⟨hw₁,hw₂⟩ := mix_beta hW hb' hw
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp h₀ hm hz'
  have hN := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0) hp
    (by unfold origin;omega) (by norm_num) hw'
  have h₁ := size_limit hc hv (by linarith only [ho.lower]) hQ hC hD hv'
  obtain ⟨l,h,t,hx,hd⟩ := cover hG
    (by norm_num;linarith only [hl] : ((4025:ℕ):ℝ)/1000 ≤ u-a) h₁
  have hP := free_pressure ht hp hk hi ho ha hl₀ hb hq hc hx.1 hK hd hM hz hN hw₁ hw₂ hj
  have hg := paid (r:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC]
theorem tile19_109 : Grid 19 109 5 20451 5702 91 2800 504 220 5368 [(4469, 504), (4756, 504), (4939, 504), (5060, 504), (5143, 504), (5202, 504), (5246, 504), (5279, 504), (5304, 504), (5332, 428), (5368, 320)] := BW.Fee.grid_of (by decide +kernel)
theorem tile19_112 : Grid 19 112 5 21694 6090 90 2825 509 220 5420 [(4476, 509), (4764, 509), (4946, 509), (5064, 509), (5144, 509), (5200, 509), (5240, 509), (5269, 509), (5291, 509), (5307, 509), (5319, 509), (5328, 509), (5335, 509), (5342, 496), (5350, 475), (5358, 450), (5368, 424), (5380, 388), (5396, 340), (5420, 263)] := BW.Fee.grid_of (by decide +kernel)
theorem tile24_113 : Grid 24 113 5 27833 7250 93 2875 518 220 5524 [(4532, 518), (4847, 518), (5040, 518), (5163, 518), (5245, 518), (5301, 518), (5341, 518), (5370, 518), (5391, 518), (5406, 518), (5418, 518), (5427, 518), (5434, 518), (5439, 517), (5444, 502), (5449, 487), (5455, 472), (5461, 453), (5468, 433), (5476, 408), (5486, 378), (5499, 337), (5518, 273), (5524, 132)] := BW.Fee.grid_of (by decide +kernel)
theorem tile30_115 : Grid 30 115 5 38302 9110 96 2925 527 220 5628 [(4610, 527), (4962, 527), (5172, 527), (5304, 527), (5391, 527), (5451, 527), (5494, 527), (5525, 527), (5548, 527), (5569, 493), (5591, 424), (5618, 337), (5628, 175)] := BW.Fee.grid_of (by decide +kernel)
theorem tile34_117 : Grid 34 117 5 48259 10797 98 2950 531 220 5680 [(4671, 531), (5053, 531), (5278, 531), (5419, 531), (5514, 531), (5581, 531), (5630, 531), (5680, 393)] := BW.Fee.grid_of (by decide +kernel)

theorem late_limits (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (he : a < 20) (ha : 14.75 ≤ a)
    (hq : 2.725 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u) :
    2.825 < q ∧ (16 ≤ a → 2.875 < q) ∧ (17.5 ≤ a → 2.925 < q) ∧
    (18.5 ≤ a → 2.95 < q) := by
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have hc' : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {i j z w B Q K D : ℕ} {l : List (ℕ × ℕ)}
      (h : Grid i j 5 z w B Q K 220 D l) (ha' : centerLo i ≤ a)
      (hj : node j ≤ q) (hu : q ≤ (Q:ℝ)/1000) (h₁ : 468 ≤ K)
      (h₂ : 0.18*q ≤ (K:ℝ)/1000) (h₃ : q ≤ 3) : False := by
    have hg := hc.gap
    rw [Saving.Near.rate,if_pos h₃] at hg
    exact free_payment ht hp hk hi ho ha' (min_incoming hi) hb hj hc hd hv hm
      (by norm_num) h₁ (by linarith only [hg,h₂]) hu hc' h
  have h112 : 2.8 < q := by
    by_contra! hq'
    apply H tile19_109
    · norm_num [centerLo];linarith only [ha]
    · norm_num [node];linarith only [hq]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h113 : 2.825 < q := by
    by_contra! hq'
    apply H tile19_112
    · norm_num [centerLo];linarith only [ha]
    · norm_num [node];linarith only [h112]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h115 (hh : 16 ≤ a) : 2.875 < q := by
    by_contra! hq'
    apply H tile24_113
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h113]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h117 (hh : 17.5 ≤ a) : 2.925 < q := by
    by_contra! hq'
    apply H tile30_115
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h115 (by linarith only [hh])]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h118 (hh : 18.5 ≤ a) : 2.95 < q := by
    by_contra! hq'
    apply H tile34_117
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h117 (by linarith only [hh])]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  exact ⟨h113,h115,h117,h118⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end
end

/- Source module: BWCP79LiftTable_M -/
@[expose] public section

/-! ### BWCP79LiftTable -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

theorem jump12v32g4400_109 : Panel 12 109 570 32 4970 14905 4611 87 [4624, 4849, 4930, 4957, 4966, 4969, 4970, 4971] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_114 : Panel 12 114 600 32 5000 16329 5114 86 [4643, 4879, 4963, 4992, 5001] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_120 : Panel 12 120 640 32 5040 18222 5782 86 [4661, 4909, 4998, 5028, 5038, 5041] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_128 : Panel 12 128 690 32 5090 21101 6798 85 [4687, 4951, 5046, 5078, 5088, 5092] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_138 : Panel 12 138 750 32 5150 25368 8303 85 [4716, 5001, 5104, 5138, 5149, 5152] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_150 : Panel 12 150 820 32 5220 31690 10534 84 [4750, 5060, 5172, 5210, 5222] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_164 : Panel 12 164 905 32 5305 41187 13885 83 [4785, 5124, 5248, 5289, 5302, 5306] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_181 : Panel 12 181 910 32 5310 56857 19415 83 [4883, 5259, 5388] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### BWCP86FloorTable -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

theorem jump0v35g3970_109 : Panel 0 109 575 35 4545 8628 3162 80 [4348, 4463, 4513, 4534, 4543, 4547] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_115 : Panel 0 115 615 35 4585 9497 3538 79 [4368, 4495, 4550, 4574, 4583, 4587] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_123 : Panel 0 123 665 35 4635 10792 4098 78 [4394, 4536, 4599, 4625, 4636] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_133 : Panel 0 133 730 35 4700 12667 4909 77 [4421, 4582, 4654, 4684, 4696, 4701] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_146 : Panel 0 146 805 35 4775 15614 6183 76 [4458, 4644, 4727, 4762, 4775, 4780] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_161 : Panel 0 161 895 35 4865 19913 8041 75 [4492, 4705, 4802, 4843, 4859, 4865, 4867] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_179 : Panel 0 179 910 35 4880 26753 10999 74 [4586, 4845, 4955] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP72Jump -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}


theorem cross {xs : List ℕ} (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo A ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < (V:ℝ)/100)
    (hcell : Panel A J K V D z w B xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) : (D:ℝ)/1000 < u-a := by
  by_contra! hn
  obtain ⟨hw,hz,hW,hB,hm₀,hw₀,hK,hG⟩ := hcell
  obtain ⟨l,h,⟨hl,hnum⟩,hs⟩ := cover hG (by norm_num;linarith only [hd] : ((4110:ℕ):ℝ)/1000 ≤ u-a) hn
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp hw hm hm₀
  have hN := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0)
    hp (by unfold origin;omega) (by norm_num) hw₀
  obtain ⟨hw₁,hw₂⟩ := Weighted.mix_beta hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have hpay := Weighted.free_pressure ht hp hk hi ho ha (min_incoming hi) hb hq hc hl hK
    hs hM hz hN hw₁ hw₂ hj
  have hg : ((l-K:ℕ):ℝ)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_sub (by omega)]
    linarith only [hs.1,hj]
  have hsq := pow_le_pow_left₀ (by positivity) hg 2
  have hpos : 0 ≤ val (tally z (h+B) (l-K+468)) := by
    rw [val]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos.le
  refine not_lt_of_ge (le_trans ?_ ((mul_le_mul_of_nonneg_right hsq hpos).trans hpay)) hr
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr hnum
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₀
  rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [h₀]

theorem late_jump (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (18.5:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.32)
    (hq : 2.95 < q) :
    5.4 < u-a ∧ 4.7 < u-leftSignal T (a+q) ∧ 1.9 < u-(a+q) := by
  have hb := ho.slab q ⟨by linarith only [hq],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have h₂ := hb.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 34 J K 32 D z w B xs) :=
    cross ht hp hk hi ho hc (by norm_num [centerLo];linarith only [ha.1] : centerLo 34 ≤ a)
      ha.2 hd (by norm_num;linarith only [hr] : R (p.fit T) u < ((32:ℕ):ℝ)/100) h
  rcases le_total q 3.5 with h|h
  · have hm := H band700 (by norm_num [node];linarith only [hq]) (by norm_num;linarith only [h₁,h])
    norm_num at hm
    exact ⟨by linarith only [hm],by linarith only [hm,h₁,h],by linarith only [hm,h]⟩
  rcases le_total q 3.7 with h'|h'
  · have hm := H band740 (by norm_num [node];linarith only [h]) (by norm_num;linarith only [h₁,h'])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h']
  rcases le_total q 3.78 with h''|h''
  · have hm := H band756 (by norm_num [node];linarith only [h']) (by norm_num;linarith only [h₁,h''])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h'']
  rcases le_total q 3.81 with h₃|h₃
  · have hm := H band762 (by norm_num [node];linarith only [h'']) (by norm_num;linarith only [h₁,h₃])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h₃]
  have hm := H band900 (by norm_num [node];linarith only [h₃]) (by norm_num;linarith only [h₂])
  norm_num at hm
  refine ⟨by linarith only [hm],by linarith only [hm,h₂],?_⟩
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  by_contra! h₄
  have h₅ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.81 by norm_num) h₃ 2
  have h₆ := mul_nonneg (sub_nonneg.mpr h₄)
    (show 0 ≤ 1.9+(u-(a+q)) by linarith only [hm,ho.upper])
  linarith only [hc.low,h₀,hr,h₅,h₆]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP76HalfTable -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

theorem jump12v29g4500_109 : Panel 12 109 570 29 5070 14905 4611 87 [4693, 4944, 5031, 5059, 5068, 5070, 5071] := by decide +kernel
theorem jump12v29g4500_114 : Panel 12 114 600 29 5100 16329 5114 86 [4712, 4973, 5063, 5092, 5101] := by decide +kernel
theorem jump12v29g4500_120 : Panel 12 120 640 29 5140 18222 5782 86 [4730, 5003, 5097, 5128, 5137, 5140, 5141] := by decide +kernel
theorem jump12v29g4500_128 : Panel 12 128 690 29 5190 21101 6798 85 [4754, 5044, 5145, 5177, 5187, 5190, 5191] := by decide +kernel
theorem jump12v29g4500_138 : Panel 12 138 750 29 5250 25368 8303 85 [4783, 5094, 5202, 5236, 5246, 5250, 5251] := by decide +kernel
theorem jump12v29g4500_150 : Panel 12 150 820 29 5320 31690 10534 84 [4816, 5153, 5270, 5307, 5318, 5321] := by decide +kernel
theorem jump12v29g4500_164 : Panel 12 164 900 29 5400 41187 13885 83 [4851, 5218, 5347, 5387, 5399, 5403] := by decide +kernel
theorem jump12v29g4500_180 : Panel 12 180 910 29 5410 55782 19035 83 [4940, 5340, 5472] := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP80LiftTable -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

theorem jump0v29g4200_109 : Panel 0 109 570 29 4770 8628 3162 80 [4488, 4664, 4734, 4760, 4769, 4772] := by decide +kernel
theorem jump0v29g4200_114 : Panel 0 114 605 29 4805 9346 3473 79 [4504, 4689, 4763, 4790, 4800, 4804, 4805, 4806] := by decide +kernel
theorem jump0v29g4200_121 : Panel 0 121 645 29 4845 10452 3951 78 [4528, 4728, 4807, 4836, 4847] := by decide +kernel
theorem jump0v29g4200_129 : Panel 0 129 695 29 4895 11880 4568 77 [4551, 4767, 4853, 4884, 4895, 4899] := by decide +kernel
theorem jump0v29g4200_139 : Panel 0 139 755 29 4955 13949 5463 77 [4577, 4812, 4906, 4940, 4953, 4957] := by decide +kernel
theorem jump0v29g4200_151 : Panel 0 151 825 29 5025 16928 6751 76 [4607, 4865, 4969, 5007, 5021, 5026] := by decide +kernel
theorem jump0v29g4200_165 : Panel 0 165 900 29 5100 21255 8622 75 [4639, 4926, 5043, 5085, 5100, 5105] := by decide +kernel
theorem jump0v29g4200_180 : Panel 0 180 910 29 5110 27199 11192 74 [4718, 5039, 5162] := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end
end
