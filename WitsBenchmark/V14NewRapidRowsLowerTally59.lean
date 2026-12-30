/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWCP79LiftTable_M
public import WitsBenchmark.V14CP86Proof
public import WitsBenchmark.V14CP82General
public import WitsBenchmark.V14CP77Moment
public import WitsBenchmark.V14CP63Moment_M
public import WitsBenchmark.V14CP63Integral
public import WitsBenchmark.V14CP62Weighted
public import WitsBenchmark.V14CP66Atlas

public import WitsBenchmark.V14NewRapidRowsLowerSchedule_T
public import WitsBenchmark.V14CP79Lift
public import WitsBenchmark.V14NewRapidRowsLowerBands_T

public import WitsBenchmark.V14NewRapidRowsLowerReserve
public import WitsBenchmark.RWReserve

/- Source module: V14CP76Half -/
@[expose] public section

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


theorem jump12v29g4500 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 12 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((29:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    4500/1000 < u-a-0.20*q ∧ 4500/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 12 J K 29 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 4500/1000 < u-a-0.20*q := by
    rcases le_total q (node 114) with h|h114
    · have hb' := H jump12v29g4500_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 120) with h|h120
    · have hb' := H jump12v29g4500_114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 128) with h|h128
    · have hb' := H jump12v29g4500_120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 138) with h|h138
    · have hb' := H jump12v29g4500_128 h128 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 150) with h|h150
    · have hb' := H jump12v29g4500_138 h138 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 164) with h|h164
    · have hb' := H jump12v29g4500_150 h150 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 180) with h|h180
    · have hb' := H jump12v29g4500_164 h164 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump12v29g4500_180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/- Source module: V14CP80Lift -/
@[expose] public section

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


theorem jump0v29g4200 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 0 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((29:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    4200/1000 < u-a-0.20*q ∧ 4200/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 0 J K 29 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 4200/1000 < u-a-0.20*q := by
    rcases le_total q (node 114) with h|h114
    · have hb' := H jump0v29g4200_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 121) with h|h121
    · have hb' := H jump0v29g4200_114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 129) with h|h129
    · have hb' := H jump0v29g4200_121 h121 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 139) with h|h139
    · have hb' := H jump0v29g4200_129 h129 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 151) with h|h151
    · have hb' := H jump0v29g4200_139 h139 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 165) with h|h165
    · have hb' := H jump0v29g4200_151 h151 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 180) with h|h180
    · have hb' := H jump0v29g4200_165 h165 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump0v29g4200_180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩

theorem gap42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (10:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.2 < u-a-0.20*q ∧ 4.2 < u-leftSignal T (a+q) ∧
      1.48 < u-(a+q) := by
  have ha' : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [ha.1]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  obtain ⟨hg,hs⟩ := jump0v29g4200 ht hp hk hi ho hc ha' ha.2 hd
    (by norm_num;linarith only [hr]) hq' hq.2
  refine ⟨by linarith only [hg],by linarith only [hs],?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.48+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.4 with hl|hl
  · linarith only [hl,hg,hu]
  rcases le_total q 3.45 with hm|hm
  · have hpivot : Panel 0 136 690 29 4930 13292 5179 77 [4596,4829,4919,4951] := by decide +kernel
    have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at hb
    have hd' := cross ht hp hk hi ho hc ha' ha.2 hd (by norm_num;linarith only [hr])
      hpivot (by norm_num [node];linarith only [hl])
      (by norm_num;linarith only [hb.2.2.2.1,hm])
    push_cast at hd'
    linarith only [hd',hm,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.45 by norm_num) hm 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/- Source module: V14CP86Floor -/
@[expose] public section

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


theorem jump0v35g3970 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 0 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((35:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    3970/1000 < u-a-0.20*q ∧ 3970/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 0 J K 35 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 3970/1000 < u-a-0.20*q := by
    rcases le_total q (node 115) with h|h115
    · have hb' := H jump0v35g3970_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 123) with h|h123
    · have hb' := H jump0v35g3970_115 h115 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 133) with h|h133
    · have hb' := H jump0v35g3970_123 h123 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 146) with h|h146
    · have hb' := H jump0v35g3970_133 h133 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 161) with h|h161
    · have hb' := H jump0v35g3970_146 h146 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 179) with h|h179
    · have hb' := H jump0v35g3970_161 h161 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump0v35g3970_179 h179 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/- Source module: BWCP86Cells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}

theorem cells31j109 : Band 31 4300 109 536 251 8842 3216 [4741, 4821, 4837] := by fee_decide [Band,Chain,Box]
theorem cells31j119 : Band 31 4300 119 540 253 10385 3877 [4822, 4841] := by fee_decide [Band,Chain,Box]
theorem cells31j120 : Band 31 4300 120 635 298 10553 3950 [4813, 4897, 4924, 4933, 4935, 4936] := by fee_decide [Band,Chain,Box]
theorem cells31j127 : Band 31 4300 127 680 319 11812 4489 [4860, 4947, 4975, 4981] := by fee_decide [Band,Chain,Box]
theorem cells31j136 : Band 31 4300 136 725 285 13658 5280 [4904, 4989, 5016, 5025, 5026] := by fee_decide [Band,Chain,Box]
theorem cells31j145 : Band 31 4300 145 730 280 13964 6199 [4924, 5001, 5025, 5031] := by fee_decide [Band,Chain,Box]
theorem cells35j109 : Band 35 4200 109 527 247 8842 3216 [4655, 4706, 4723, 4728] := by fee_decide [Band,Chain,Box]
theorem cells35j117 : Band 35 4200 117 540 253 10056 3737 [4719, 4741] := by fee_decide [Band,Chain,Box]
theorem cells35j120 : Band 35 4200 120 610 286 10553 3950 [4731, 4787, 4806, 4811] := by fee_decide [Band,Chain,Box]
theorem cells35j122 : Band 35 4200 122 625 293 10898 4097 [4744, 4801, 4821, 4826] := by fee_decide [Band,Chain,Box]
theorem cells35j125 : Band 35 4200 125 650 305 11437 4329 [4763, 4822, 4842, 4848, 4850, 4851] := by fee_decide [Band,Chain,Box]
theorem cells35j130 : Band 35 4200 130 680 319 12257 4740 [4793, 4853, 4873, 4879, 4881] := by fee_decide [Band,Chain,Box]
theorem cells35j136 : Band 35 4200 136 710 285 13658 5280 [4823, 4882, 4902, 4908, 4910, 4911] := by fee_decide [Band,Chain,Box]
theorem cells35j142 : Band 35 4200 142 730 265 14754 5877 [4848, 4905, 4924, 4930, 4931] := by fee_decide [Band,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
end
end

/- Source module: V14CP86Risk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}


theorem jump43 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.31)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.3 < u-a-Saving.Near.rate q*q := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((31:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have h35 : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v35g3970 ht hp hk hi ho hc ha he hd h35 h109 hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 31 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H cells31j109 h109 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells31j119 h119 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 127) with h|h127
  · have hm := H cells31j120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 136) with h|h136
  · have hm := H cells31j127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 145) with h|h145
  · have hm := H cells31j136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H cells31j145 h145 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.65 ≤ q := by norm_num [node] at h146;linarith only [h146]
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₂ : u-(a+q) ≤ 1.38 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.38+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.65 by norm_num) hq₀ 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]

theorem jump42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.35)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.2 < u-a-Saving.Near.rate q*q := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have h35 : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v35g3970 ht hp hk hi ho hc ha he hd h35 h109 hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 35 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 117) with h|h117
    · have hm := H cells35j109 h109 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells35j117 h117 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 122) with h|h122
  · have hm := H cells35j120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H cells35j122 h122 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 130) with h|h130
  · have hm := H cells35j125 h125 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 136) with h|h136
  · have hm := H cells35j130 h130 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 142) with h|h142
  · have hm := H cells35j136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H cells35j142 h142 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.65 ≤ q := by norm_num [node] at h146;linarith only [h146]
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₂ : u-(a+q) ≤ 1.28 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.28+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.65 by norm_num) hq₀ 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
end
end

/- Source module: BWCP83Bands -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}

theorem cells109 : Band 0 29 4400 109 500 190 8628 3162 [4852, 4887, 4898, 4901] := by fee_decide [Band,Chain,Box]
theorem cells111 : Band 0 29 4400 111 513 190 8909 3283 [4864, 4900, 4911, 4914] := by fee_decide [Band,Chain,Box]
theorem cells114 : Band 0 29 4400 114 531 190 9346 3473 [4882, 4918, 4930, 4932] := by fee_decide [Band,Chain,Box]
theorem cells118 : Band 0 29 4400 118 540 190 9963 3739 [4910, 4941] := by fee_decide [Band,Chain,Box]
theorem cells120 : Band 0 29 4300 120 635 190 10287 3879 [4895, 4927, 4936] := by fee_decide [Band,Chain,Box]
theorem cells127 : Band 0 29 4300 127 680 190 11506 4406 [4935, 4967, 4978, 4981] := by fee_decide [Band,Chain,Box]
theorem cells136 : Band 0 29 4300 136 730 190 13292 5179 [4986, 5020, 5031] := by fee_decide [Band,Chain,Box]
theorem cells146 : Band 0 29 4300 146 790 190 15614 6183 [5039, 5075, 5086, 5090, 5091] := by fee_decide [Band,Chain,Box]
theorem cells158 : Band 0 29 4300 158 855 190 18964 7631 [5104, 5141, 5153, 5156] := by fee_decide [Band,Chain,Box]
theorem cells171 : Band 0 29 4300 171 910 175 22742 9571 [5163, 5198, 5209, 5211] := by fee_decide [Band,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
end
end

/- Source module: V14CP83Lower -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}


theorem early44 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    (q ≤ 3 → 4.4 < u-a-0.18*q ∧ 4.4 < u-leftSignal T (a+q)) ∧
    4.3 < u-a-Saving.Near.rate q*q ∧ 4.3 < u-leftSignal T (a+q) ∧
    1.5 < u-(a+q) := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((29:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v29g4200 ht hp hk hi ho hc ha he hd hV hq' hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 0 29 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc ha he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  have hlow : q ≤ 3 → 4.4 < u-a-0.18*q ∧ 4.4 < u-leftSignal T (a+q) := by
    intro hlo
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 111) with h|h111
    · have hm := H cells109 hq' (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    rcases le_total q (node 114) with h|h114
    · have hm := H cells111 h111 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    rcases le_total q (node 118) with h|h118
    · have hm := H cells114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells118 h118 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]

  have hg : 4.3 < u-a-Saving.Near.rate q*q := by
    by_cases hlo : q ≤ 3
    · rw [Saving.Near.rate,if_pos hlo]
      linarith only [(hlow hlo).1]
    rw [Saving.Near.rate,if_neg hlo]
    have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
    rcases le_total q (node 127) with h|h127
    · have hm := H cells120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 136) with h|h136
    · have hm := H cells127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 146) with h|h146
    · have hm := H cells136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 158) with h|h158
    · have hm := H cells146 h146 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 171) with h|h171
    · have hm := H cells158 h158 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 182) with h|h182
    · have hm := H cells171 h171 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]

    norm_num [node] at h182
    linarith only [h182,hq.2]
  refine ⟨hlow,hg,hg.trans_le hc.gap,?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.5+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.5 with hl|hl
  · by_cases h : q ≤ 3
    · linarith only [(hlow h).1,h,hu]
    rw [Saving.Near.rate,if_neg h] at hg
    linarith only [hl,hg,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.5 by norm_num) hl 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
end
end

/- Source module: V14CP77Gate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


theorem gap46 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (13:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.6 < u-a-Saving.Near.rate q*q ∧ 4.6 < u-leftSignal T (a+q) ∧
      1.72 < u-(a+q) := by
  have ha' : centerLo 12 ≤ a := by norm_num [centerLo];linarith only [ha.1]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hz := (High.jump12v29g4500 ht hp hk hi ho hc ha' ha.2 hd
    (by norm_num;linarith only [hr]) hq' hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K E z w : ℕ} {xs : List ℕ} (h : Panel J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      (4600+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc ha' ha.2 hr h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  have hg : 4.6 < u-a-Saving.Near.rate q*q := by
    by_cases h : q ≤ 3
    · rw [Saving.Near.rate,if_pos h]
      have hb0 := hb.2.2.2.2 ⟨by linarith only [ho.lower],h⟩
      have hm := H interval109 hq' (by norm_num;linarith only [h,hb0])
      push_cast at hm
      linarith only [hm,h]
    rw [Saving.Near.rate,if_neg h]
    have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp h]
    rcases le_total q (node 122) with h|h122
    · have hm := H interval120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 124) with h|h124
    · have hm := H interval122 h122 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 127) with h|h127
    · have hm := H interval124 h124 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 130) with h|h130
    · have hm := H interval127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 134) with h|h134
    · have hm := H interval130 h130 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 139) with h|h139
    · have hm := H interval134 h134 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 144) with h|h144
    · have hm := H interval139 h139 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 150) with h|h150
    · have hm := H interval144 h144 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 153) with h|h153
    · have hm := H interval150 h150 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 156) with h|h156
    · have hm := H interval153 h153 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 160) with h|h160
    · have hm := H interval156 h156 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 164) with h|h164
    · have hm := H interval160 h160 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 169) with h|h169
    · have hm := H interval164 h164 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 174) with h|h174
    · have hm := H interval169 h169 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 180) with h|h180
    · have hm := H interval174 h174 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 182) with h|h182
    · have hm := H interval180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]

    norm_num [node] at h182
    linarith only [h182,hq.2]
  refine ⟨hg,hg.trans_le hc.gap,?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.72+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.59 with hl|hl
  · by_cases h : q ≤ 3
    · rw [Saving.Near.rate,if_pos h] at hg
      linarith only [h,hg,hu]
    rw [Saving.Near.rate,if_neg h] at hg
    linarith only [hl,hg,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.59 by norm_num) hl 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
end
end

/- Source module: V14CP65Interval -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {A J Q C z w V : ℕ} {a q r u x v M P N : ℝ}

theorem eliminate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo A ≤ a) (he : a < 20)
    (hC : R (p.fit T) a < (C:ℝ)/1000) (hr : R (p.fit T) u < 0.70)
    (hd : 4.025 ≤ u-a) (hu : u-a ≤ 4.11) (hg : 3.5 ≤ u-leftSignal T (a+q))
    (hcell : Cell A J Q C z w V) (hq : node J ≤ q) (hQ : q ≤ node Q) : False := by
  obtain ⟨hw,hz,hZ,hW,hB,hm₀,hn₀,hw₀,hpr,hfee⟩ := hcell
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hl := min_incoming hi
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₁ := Numeric.mass (p:=p) (s:=A) (j:=J) hp hw hm hm₀
  have h₂ : 1 ≤ tail p (centerLo A-1.9)/tail p (centerLo A)-1 := by
    have h := Numeric.mass (p:=p) (s:=A) (j:=0) hp hw hm hn₀
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0)
    hp (by unfold origin;omega) (by norm_num) hw₀
  obtain ⟨h₄,h₅⟩ := Weighted.mix_beta hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have hM := (Numeric.positive hz).le
  have hN := reserve (a:=centerLo A) (q:=node J) h₁ h₂
  have hcap : Numeric.trial z ≤ 16 := by
    unfold Numeric.trial
    have hz' : (z:ℝ) ≤ 16000 := by exact_mod_cast hZ
    linarith only [hz']
  have hP : (3.7:ℝ)^2 * val (tally z 4196 4025) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hg]) (by decide)
      (by norm_num) hz ?_
    intro x hx v hv hv' hv''
    have hx₁ : 1 ≤ u-a+x := by push_cast at hx;linarith only [hd,hx.1]
    have hx₂ := hx.2.le
    have hf := split_odds (B:=0.086) ht hp hk' hi ho hl hb ha hq (by unfold node;positivity)
      h₁ h₃ (by norm_num) (by unfold Numeric.trial;positivity) h₄
      (by norm_num at h₅ ⊢;exact h₅) hu hx₁
    rw [show ((4196:ℕ):ℝ)/1000=4.11+0.086 by norm_num] at hv''
    apply raise_gap hv (hv'.trans hcap) (hv''.trans hf)
    have hc' := moment_credit (g:=3.5) (K:=0.525) ht hp hk' hi ho hl hb ha hq
      (by unfold node;positivity) hN (by positivity) hu hx₁ hopt hg (by linarith only [hd]) (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv'' (by norm_num : (0:ℝ) ≤ 0.4)).trans
        (shift_odds hM hx₂)) (by norm_num : (0:ℝ) ≤ 0.525)).trans hc'
  have hV : (V:ℝ)/1000000 ≤ R (p.fit T) u := by
    refine le_trans ?_ hP
    have h := (Nat.cast_le (α:=ℝ)).mpr hpr
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
    linarith only [h]
  rcases hfee with h|⟨h,h'⟩
  · have hx : (700000:ℝ) ≤ V := by exact_mod_cast h
    linarith only [hx,hV,hr]
  have hx : (Q:ℝ) ≤ 160 := by exact_mod_cast h
  have hx' := (Nat.cast_le (α:=ℝ)).mpr h'
  push_cast at hx'
  unfold node at hQ
  have hs := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ u-a+4.025-2*q by linarith only [hd,hQ,hx])
  linarith only [hs,hx',hQ,hV,hC,trace_square ho hc.chosen,sq_nonneg (leftSignal T (a+q)-a)]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
end
end

/- Source module: V14CP65Move -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {A J Q C z w V : ℕ} {a q r u x v M P N : ℝ}


theorem displacement (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hr : R (p.fit T) u < 0.70)
    (hd : 4.025 ≤ u-a) (hg : 3.5 ≤ u-leftSignal T (a+q))
    (hq : q ∈ Ico (2.675:ℝ) 4.55) : 4.11 < u-a := by
  by_contra! hu
  have h107 : node 107 ≤ q := by norm_num [node];linarith only [hq.1]
  have h182 : q ≤ node 182 := by norm_num [node];linarith only [hq.2]
  rcases le_total a 11.75 with ha|ha
  · have hA : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first,ha]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by
      have h : |a| ≤ 11.80 := by
        rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
        linarith only [ha]
      linarith only [hm.2.1 h]
    have H {i j z w v : ℕ} (h : Cell 0 i j 170 z w v) :=
      eliminate ht hp hk hi ho hc hA he hC hr hd hu hg h
    rcases le_total q (node 122) with hx|h122
    · exact H row0_107 h107 hx
    rcases le_total q (node 131) with hx|h131
    · exact H row0_122 h122 hx
    rcases le_total q (node 137) with hx|h137
    · exact H row0_131 h131 hx
    rcases le_total q (node 141) with hx|h141
    · exact H row0_137 h137 hx
    rcases le_total q (node 143) with hx|h143
    · exact H row0_141 h141 hx
    rcases le_total q (node 145) with hx|h145
    · exact H row0_143 h143 hx
    exact H row0_145 h145 h182
  · have hA : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [hi.first,ha]
    have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by
      linarith only [hi.risk]
    have H {i j z w v : ℕ} (h : Cell 7 i j 220 z w v) :=
      eliminate ht hp hk hi ho hc hA he hC hr hd hu hg h
    rcases le_total q (node 128) with hx|h128
    · exact H row7_107 h107 hx
    exact H row7_128 h128 h182
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
end
end

/- Source module: V14CP68Atlas -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound68
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 55000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u : ℝ}

/-- Explicit remaining search domain. The original prices and first-departure
conditions are retained. No branch restriction is postulated in the forward proof. -/
def Residual (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ∈ Ioo (10.134:ℝ) 20 ∧ IncomingData T f r a ∧
  ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    q ∈ Ico (2.725:ℝ) 4.55 ∧
    ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.27:ℝ) 0.70 ∧
      u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 4.11 < u-a ∧
      3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      (18.5 ≤ a → f u < 0.32 ∧ u=T (a+q)) ∧
      (14.75 ≤ a → 2.825 < q ∧ (16 ≤ a → 2.875 < q) ∧
        (17.5 ≤ a → 2.925 < q) ∧ (18.5 ≤ a → 2.95 < q)) ∧
      Candidate T f a q (T (a+q)) ∧
      (u=T (a+q) ∨ (u < T (a+q) ∧ 0.35 ≤ f u ∧ f (T (a+q)) < f u ∧
        (f (T (a+q)) ≤ 0.27 → 0.234 < T (a+q)-u ∧ 1.417 < T (a+q)-(a+q)) ∧
        (f (T (a+q)) ≤ 0.22 → 0.374 < T (a+q)-u ∧ 1.805 < T (a+q)-(a+q))))

theorem residual_back (h : Residual T f r a) : Rows60.AtlasExpensive T f r a := by
  obtain ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,_,u,hc,hv,_⟩ := h
  exact ⟨by linarith only [ha.2],hi,L,q,hq,hl,hg,hN,hF,ho,u,hc,hv.1⟩

theorem residual_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : IncomingData T (R (p.fit T)) r a → Marked.ThreeBounds (R (p.fit T)) a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  refine ⟨?_,residual_back⟩
  intro h
  obtain ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,hd,hg',hder,hlower,hc',hrest⟩ :=
    (Bound66.residual_of_marks ht hp hk hm).mp h
  have h₁ := CutBills.Fine.Credit.Flat.displacement ht hp hk hi ho hc ha.2 (hm hi)
    hR.2 hd hg' ⟨by linarith only [hQ.1],hQ.2⟩
  have h₂ : 18.5 ≤ a → R (p.fit T) u < 0.32 ∧ u=T (a+q) := by
    intro hx
    refine ⟨hlower hx,?_⟩
    rcases hrest with h|h
    · exact h
    linarith only [h.2.1,hlower hx]
  exact ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,h₁,hg',hder,h₂,
    fun hx => CutBills.Fine.Credit.Weighted.late_limits ht hp hk hi ho ha.2 hx hQ.1 hc hd hR.1,
    hc',hrest⟩

theorem residual_above (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 11.80 < a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  apply residual_of_marks ht hp hk
  intro hi
  exact ⟨fun h => by linarith only [h,ha,le_abs_self a],
    fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩

open Location Marked
theorem residual_by_e5
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (he : Location.Located (R (p.fit T))) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a :=
  residual_of_marks ht hp hk fun hi => he.vertex a hi.center
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound68
end
end

/- Source module: V14NewRapidRowsLowerResult_T -/
@[expose] public section

/- Link -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Saving.Near
open CutBills.Fine.Credit
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

/-- Any actual candidate that violates the strict 0.27 bound lies beyond these cutoffs. -/
def higherCut (a : ℝ) : ℝ := if a < 13 then 0.29 else 0.32

theorem higher_above (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (13:ℝ) 20)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.32 ≤ R (p.fit T) u := by
  by_contra! hr
  rcases lt_or_ge (R (p.fit T) u) 0.29 with h|h
  · obtain ⟨_,hg,hD⟩ := Drift.gap46 ht hp hk hi ho hc ha hd h hq
    exact Gain.RowsLower.exclude_low ht hp hk hi ho hc ha ⟨hv,h⟩ hq hu hg hD
  obtain ⟨_,hg,hD⟩ := High.gap44 ht hp hk hi ho hc ha hd hr hq
  have hD' : 1.25 ≤ u-(a+q) := by linarith only [hD]
  rcases lt_or_ge (R (p.fit T) u) 0.31 with h'|h'
  · exact Gain.RowsLower.exclude_next44 ht hp hk hi ho hc ha ⟨h,h'⟩ hq hu hg.le hD'
  exact Gain.RowsLower.exclude_top44 ht hp hk hi ho hc ha ⟨h',hr⟩ hq hu hg.le hD'

theorem higher_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    higherCut a ≤ R (p.fit T) u := by
  unfold higherCut
  split
  · rename_i ha
    by_contra! hr
    obtain ⟨hl,_,hg,hD⟩ := Refine.early44 ht hp hk hi ho hc he hd hr hq
    exact Gain.RowsCredit.exclude_early ht hp hk hi ho hc
      ⟨by linarith only [hi.first],ha⟩ hm ⟨hv,hr⟩ hq hu
      (fun h => (hl h).2.le) hg.le hD.le
  rename_i ha
  exact higher_above ht hp hk hi ho hc ⟨le_of_not_gt ha,he⟩ hv hd hq hu

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def higherResidual (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (higherCut a) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end

/- Result -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsCredit
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

theorem thirtyfive_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.35 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := higher_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  have hl := Polish.jump42 ht hp hk hi ho hc he hd hr hq
  have hD := distance35 hc hd hq hr hl
  have hg : ((42:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hl,hc.gap]
  let s := ⌊4*(a-10)⌋₊
  have hs : a ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(a-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 34 := by
    have h := hs.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 34 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ a < 20 := iff_of_true (by omega) he
  have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [he])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi hs.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) hs hc' h₆ hm hq' hu hc hh
    (next:=false) (by simp)
  have hb := hh.vCell
  unfold floorV at hb
  have hkl : 29 ≤ k := by
    have h : (28:ℝ) < k := by
      unfold higherCut at hcut
      split at hcut <;> linarith only [hcut,hb.2]
    have h' : 28 < k := by exact_mod_cast h
    omega
  have hku : k < 35 := by
    exact_mod_cast (show (k:ℝ) < 35 by linarith only [hr,hb.1])
  have hlate (h : 12 ≤ s) : 32 ≤ k := by
    have h' := hs.1
    unfold centerLo at h'
    have h'': 13 ≤ a := by
      linarith only [h',show (12:ℝ) ≤ s by exact_mod_cast h]
    rw [higherCut,if_neg (not_lt.mpr h'')] at hcut
    have hk' : 31 < k := by
      exact_mod_cast (show (31:ℝ) < k by linarith only [hcut,hb.2])
    omega
  have hearly (h : k < 32) : s ≤ 11 := by
    by_contra! hg'
    have := hlate (by omega)
    omega
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    rcases lt_or_ge k 31 with h31|h31
    · have hV : R (p.fit T) u < 0.31 := by
        have h : (k:ℝ) ≤ 30 := by exact_mod_cast (show k ≤ 30 by omega)
        linarith only [h,hb.2]
      have hg' : ((43:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
        norm_num
        linarith only [Polish.jump43 ht hp hk hi ho hc he hd hV hq,hc.gap]
      have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg'
      rcases show k=29 ∨ k=30 by omega with h'|h' <;> subst k
      · exact closed29x0 hp h (by omega) (by omega)
      exact closed30x0 hp h (by omega) (by omega)
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
    rcases show k=31 ∨ k=32 ∨ k=33 ∨ k=34 by omega with h'|h'|h'|h' <;> subst k
    · exact closed31x0 hp h (by omega) (by omega)
    · exact closed32x0 hp h (by omega) (by omega)
    · exact closed33x0 hp h (by omega) (by omega)
    exact closed34x0 hp h (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
  rcases show k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 by omega with h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed29x5 hp h h₅ (hearly (by decide))
  · exact closed30x5 hp h h₅ (hearly (by decide))
  · exact closed31x5 hp h h₅ (hearly (by decide))
  · exact closed32x5 hp h h₅ (by omega)
  · exact closed33x5 hp h h₅ (by omega)
  exact closed34x5 hp h h₅ (by omega)

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def residual35 (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.35:ℝ) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
end

/- Source module: V14NewRapidRowsLowerBook_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_69_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_69_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_60_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_60_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_59_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_59_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_56_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_56_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_56_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_56_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_55_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_55_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_54_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_54_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve58_59_27


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve58_59_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve61_59_25


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve61_59_25
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_53_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_53_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_52_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_52_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_52_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_52_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_51_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_51_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve64_59_23


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve64_59_23
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_51_76


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve35_51_76
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_51_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve36_51_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_51_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_51_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_50_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_50_60
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_49_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_49_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_48_56


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_48_56
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve61_49_26


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve61_49_26
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_47_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_47_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_47_56


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_47_56
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_46_56


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_46_56
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_46_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_46_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_45_52


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_45_52
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve64_49_20


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve64_49_20
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_45_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_45_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_44_56


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve38_44_56
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_44_52


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve39_44_52
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_44_60


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsReserveOrders.reserve37_44_60
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReservePack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def reserve35_69_68 : Quote := ⟨35,69,68,553402322211286592,723003584633985366,881,340,101,65856399350145826816⟩
theorem reserve35_69_68_ok : Extended reserve35_69_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_69_68) (h:=805) (by decide +kernel) Acc.RowsReserveOrders.reserve35_69_68.trialOK_here Acc.RowsReserveOrders.reserve35_69_68.pricing⟩

def reserve35_60_60 : Quote := ⟨35,60,60,691752902764108288,722981378019467142,855,337,99,61097845530141564928⟩
theorem reserve35_60_60_ok : Extended reserve35_60_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_60_60) (h:=795) (by decide +kernel) Acc.RowsReserveOrders.reserve35_60_60.trialOK_here Acc.RowsReserveOrders.reserve35_60_60.pricing⟩

def reserve35_59_68 : Quote := ⟨35,59,68,530343892119149632,622103331526078716,873,332,100,53918659434933338112⟩
theorem reserve35_59_68_ok : Extended reserve35_59_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_59_68) (h:=800) (by decide +kernel) Acc.RowsReserveOrders.reserve35_59_68.trialOK_here Acc.RowsReserveOrders.reserve35_59_68.pricing⟩

def reserve35_56_68 : Quote := ⟨35,56,68,507285462027012672,603465109774450957,868,332,99,53918659434933338112⟩
theorem reserve35_56_68_ok : Extended reserve35_56_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_56_68) (h:=795) (by decide +kernel) Acc.RowsReserveOrders.reserve35_56_68.trialOK_here Acc.RowsReserveOrders.reserve35_56_68.pricing⟩

def reserve36_56_60 : Quote := ⟨36,56,60,645636042579834368,619281987096277708,846,329,98,50022685082328965120⟩
theorem reserve36_56_60_ok : Extended reserve36_56_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve36_56_60) (h:=790) (by decide +kernel) Acc.RowsReserveOrders.reserve36_56_60.trialOK_here Acc.RowsReserveOrders.reserve36_56_60.pricing⟩

def reserve36_55_68 : Quote := ⟨36,55,68,484227031934875712,534423168750653506,861,324,99,44144864644128595968⟩
theorem reserve36_55_68_ok : Extended reserve36_55_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve36_55_68) (h:=795) (by decide +kernel) Acc.RowsReserveOrders.reserve36_55_68.trialOK_here Acc.RowsReserveOrders.reserve36_55_68.pricing⟩

def reserve37_54_68 : Quote := ⟨37,54,68,484227031934875712,466644068718931186,857,320,98,39943925344143081472⟩
theorem reserve37_54_68_ok : Extended reserve37_54_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_54_68) (h:=790) (by decide +kernel) Acc.RowsReserveOrders.reserve37_54_68.trialOK_here Acc.RowsReserveOrders.reserve37_54_68.pricing⟩

def reserve58_59_27 : Quote := ⟨58,59,27,1291272085159668992,270756070121918760,670,367,67,129344140002308390912⟩
theorem reserve58_59_27_ok : Extended reserve58_59_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve58_59_27) (h:=635) (by decide +kernel) Acc.RowsReserveOrders.reserve58_59_27.trialOK_here Acc.RowsReserveOrders.reserve58_59_27.pricing⟩

def reserve61_59_25 : Quote := ⟨61,59,25,1383505805528216832,233851757268462843,658,366,65,126150621807055863808⟩
theorem reserve61_59_25_ok : Extended reserve61_59_25 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve61_59_25) (h:=625) (by decide +kernel) Acc.RowsReserveOrders.reserve61_59_25.trialOK_here Acc.RowsReserveOrders.reserve61_59_25.pricing⟩

def reserve38_53_60 : Quote := ⟨38,53,60,553402322211286592,511324362666374685,828,324,95,44144864644128595968⟩
theorem reserve38_53_60_ok : Extended reserve38_53_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve38_53_60) (h:=775) (by decide +kernel) Acc.RowsReserveOrders.reserve38_53_60.trialOK_here Acc.RowsReserveOrders.reserve38_53_60.pricing⟩

def reserve35_52_68 : Quote := ⟨35,52,68,507285462027012672,555769691735132471,865,330,98,51289015384148770816⟩
theorem reserve35_52_68_ok : Extended reserve35_52_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_52_68) (h:=790) (by decide +kernel) Acc.RowsReserveOrders.reserve35_52_68.trialOK_here Acc.RowsReserveOrders.reserve35_52_68.pricing⟩

def reserve38_52_60 : Quote := ⟨38,52,60,553402322211286592,496553326510003837,828,322,95,41991894190096736256⟩
theorem reserve38_52_60_ok : Extended reserve38_52_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve38_52_60) (h:=775) (by decide +kernel) Acc.RowsReserveOrders.reserve38_52_60.trialOK_here Acc.RowsReserveOrders.reserve38_52_60.pricing⟩

def reserve38_51_68 : Quote := ⟨38,51,68,484227031934875712,391419861568404396,850,313,97,33531208567220457472⟩
theorem reserve38_51_68_ok : Extended reserve38_51_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve38_51_68) (h:=785) (by decide +kernel) Acc.RowsReserveOrders.reserve38_51_68.trialOK_here Acc.RowsReserveOrders.reserve38_51_68.pricing⟩

def reserve64_59_23 : Quote := ⟨64,59,23,1475739525896764672,211805371856785323,642,374,62,154080717418745757696⟩
theorem reserve64_59_23_ok : Extended reserve64_59_23 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve64_59_23) (h:=610) (by decide +kernel) Acc.RowsReserveOrders.reserve64_59_23.trialOK_here Acc.RowsReserveOrders.reserve64_59_23.pricing⟩

def reserve35_51_76 : Quote := ⟨35,51,76,484227031934875712,434815137568728548,892,301,106,24840530268079804416⟩
theorem reserve35_51_76_ok : Extended reserve35_51_76 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve35_51_76) (h:=830) (by decide +kernel) Acc.RowsReserveOrders.reserve35_51_76.trialOK_here Acc.RowsReserveOrders.reserve35_51_76.pricing⟩

def reserve36_51_68 : Quote := ⟨36,51,68,484227031934875712,493379063310974458,858,315,100,35250390393271361536⟩
theorem reserve36_51_68_ok : Extended reserve36_51_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve36_51_68) (h:=800) (by decide +kernel) Acc.RowsReserveOrders.reserve36_51_68.trialOK_here Acc.RowsReserveOrders.reserve36_51_68.pricing⟩

def reserve39_51_60 : Quote := ⟨39,51,60,530343892119149632,450986368557318995,822,319,94,38957706313461530624⟩
theorem reserve39_51_60_ok : Extended reserve39_51_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve39_51_60) (h:=770) (by decide +kernel) Acc.RowsReserveOrders.reserve39_51_60.trialOK_here Acc.RowsReserveOrders.reserve39_51_60.pricing⟩

def reserve37_50_60 : Quote := ⟨37,50,60,576460752303423488,521578038821150718,830,333,93,55283616797068148736⟩
theorem reserve37_50_60_ok : Extended reserve37_50_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_50_60) (h:=765) (by decide +kernel) Acc.RowsReserveOrders.reserve37_50_60.trialOK_here Acc.RowsReserveOrders.reserve37_50_60.pricing⟩

def reserve37_49_68 : Quote := ⟨37,49,68,484227031934875712,421911971898247910,853,313,98,33531208567220457472⟩
theorem reserve37_49_68_ok : Extended reserve37_49_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_49_68) (h:=790) (by decide +kernel) Acc.RowsReserveOrders.reserve37_49_68.trialOK_here Acc.RowsReserveOrders.reserve37_49_68.pricing⟩

def reserve39_48_56 : Quote := ⟨39,48,56,599519182395560448,455124824587473922,807,326,91,46408220253809614848⟩
theorem reserve39_48_56_ok : Extended reserve39_48_56 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve39_48_56) (h:=755) (by decide +kernel) Acc.RowsReserveOrders.reserve39_48_56.trialOK_here Acc.RowsReserveOrders.reserve39_48_56.pricing⟩

def reserve61_49_26 : Quote := ⟨61,49,26,1245155224975395072,206823990396463734,643,367,62,129344140002308390912⟩
theorem reserve61_49_26_ok : Extended reserve61_49_26 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve61_49_26) (h:=610) (by decide +kernel) Acc.RowsReserveOrders.reserve61_49_26.trialOK_here Acc.RowsReserveOrders.reserve61_49_26.pricing⟩

def reserve37_47_68 : Quote := ⟨37,47,68,484227031934875712,403723616242232616,850,321,95,40955110628455178240⟩
theorem reserve37_47_68_ok : Extended reserve37_47_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_47_68) (h:=775) (by decide +kernel) Acc.RowsReserveOrders.reserve37_47_68.trialOK_here Acc.RowsReserveOrders.reserve37_47_68.pricing⟩

def reserve39_47_56 : Quote := ⟨39,47,56,599519182395560448,441905218580220866,807,324,91,44144864644128595968⟩
theorem reserve39_47_56_ok : Extended reserve39_47_56 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve39_47_56) (h:=755) (by decide +kernel) Acc.RowsReserveOrders.reserve39_47_56.trialOK_here Acc.RowsReserveOrders.reserve39_47_56.pricing⟩

def reserve38_46_56 : Quote := ⟨38,46,56,645636042579834368,462849219158775993,813,325,92,45262397213133307904⟩
theorem reserve38_46_56_ok : Extended reserve38_46_56 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve38_46_56) (h:=760) (by decide +kernel) Acc.RowsReserveOrders.reserve38_46_56.trialOK_here Acc.RowsReserveOrders.reserve38_46_56.pricing⟩

def reserve37_46_68 : Quote := ⟨37,46,68,484227031934875712,394537609238450648,850,312,97,32703320077895979008⟩
theorem reserve37_46_68_ok : Extended reserve37_46_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_46_68) (h:=785) (by decide +kernel) Acc.RowsReserveOrders.reserve37_46_68.trialOK_here Acc.RowsReserveOrders.reserve37_46_68.pricing⟩

def reserve39_45_52 : Quote := ⟨39,45,52,691752902764108288,450736151035543654,794,333,88,55283616797068148736⟩
theorem reserve39_45_52_ok : Extended reserve39_45_52 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve39_45_52) (h:=740) (by decide +kernel) Acc.RowsReserveOrders.reserve39_45_52.trialOK_here Acc.RowsReserveOrders.reserve39_45_52.pricing⟩

def reserve64_49_20 : Quote := ⟨64,49,20,1683265396725997312,171901445040605367,627,375,59,157981289350677692416⟩
theorem reserve64_49_20_ok : Extended reserve64_49_20 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve64_49_20) (h:=595) (by decide +kernel) Acc.RowsReserveOrders.reserve64_49_20.trialOK_here Acc.RowsReserveOrders.reserve64_49_20.pricing⟩

def reserve37_45_68 : Quote := ⟨37,45,68,484227031934875712,386767889889953881,849,318,95,37995837117410041856⟩
theorem reserve37_45_68_ok : Extended reserve37_45_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_45_68) (h:=775) (by decide +kernel) Acc.RowsReserveOrders.reserve37_45_68.trialOK_here Acc.RowsReserveOrders.reserve37_45_68.pricing⟩

def reserve38_44_56 : Quote := ⟨38,44,56,645636042579834368,443170043776365111,813,322,92,41991894190096736256⟩
theorem reserve38_44_56_ok : Extended reserve38_44_56 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve38_44_56) (h:=760) (by decide +kernel) Acc.RowsReserveOrders.reserve38_44_56.trialOK_here Acc.RowsReserveOrders.reserve38_44_56.pricing⟩

def reserve39_44_52 : Quote := ⟨39,44,52,691752902764108288,444015683502278299,794,332,88,53918659434933338112⟩
theorem reserve39_44_52_ok : Extended reserve39_44_52 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve39_44_52) (h:=740) (by decide +kernel) Acc.RowsReserveOrders.reserve39_44_52.trialOK_here Acc.RowsReserveOrders.reserve39_44_52.pricing⟩

def reserve37_44_60 : Quote := ⟨37,44,60,576460752303423488,453849810935636439,825,320,94,39943925344143081472⟩
theorem reserve37_44_60_ok : Extended reserve37_44_60 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=reserve37_44_60) (h:=770) (by decide +kernel) Acc.RowsReserveOrders.reserve37_44_60.trialOK_here Acc.RowsReserveOrders.reserve37_44_60.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReservePack
end

/- Source module: V14NewRapidRowsLowerTally52 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack RowsReservePack
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false



private def run48x0 : List Strip :=
   [⟨⟨20,49,2120,1527,40,4000⟩, 30, 146,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14125⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15250⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨31,49,1930,1775,38,4211⟩, 39, 135,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13525⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13875⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14600⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨40,49,1860,2038,38,4211⟩, 44, 128,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13300⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13525⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13950⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14750⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨45,49,1790,2198,36,4445⟩, 47, 125,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13300⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13650⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14300⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15475⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨48,49,1760,2232,37,4325⟩, 49, 122,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13075⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13175⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13350⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13650⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14175⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15075⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨50,49,1730,2335,35,4572⟩, 52, 123,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13225⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13525⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14050⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14950⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨53,49,1700,2403,35,4572⟩, 56, 124,
      [⟨reserve39_48_56, reserve39_48_56_ok, 13375⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14025⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15400⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15525⟩]⟩,
    ⟨⟨57,49,1660,2529,34,4706⟩, 59, 126,
      [⟨reserve39_48_56, reserve39_48_56_ok, 13375⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13875⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14875⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15525⟩]⟩,
    ⟨⟨60,49,1620,2654,32,5000⟩, 62, 128,
      [⟨reserve39_48_56, reserve39_48_56_ok, 13225⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13300⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13450⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13750⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14325⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15450⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15525⟩]⟩,
    ⟨⟨63,49,1590,2718,32,5000⟩, 64, 129,
      [⟨reserve39_48_56, reserve39_48_56_ok, 13225⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13275⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13350⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13500⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 13775⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14325⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15350⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15525⟩]⟩,
    ⟨⟨65,49,1570,2759,32,5000⟩, 65, 130,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13450⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14050⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨66,49,1560,2780,32,5000⟩, 66, 130,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13425⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 13950⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15325⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨67,49,1550,2801,32,5000⟩, 72, 131,
      [⟨lower44_49, Gain.extend lower44_49_ok, 14750⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 15525⟩]⟩,
    ⟨⟨73,49,1490,2960,31,5162⟩, 87, 134,
      [⟨lower46_49, Gain.extend lower46_49_ok, 14175⟩,
      ⟨lower46_49, Gain.extend lower46_49_ok, 15525⟩]⟩,
    ⟨⟨88,49,1360,2982,38,4211⟩, 111, 143,
      [⟨lower50_50, Gain.extend lower50_50_ok, 14200⟩,
      ⟨high982, Gain.extend high982_ok, 15525⟩]⟩,
    ⟨⟨112,49,1320,3202,36,4445⟩, 142, 159,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15100⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15525⟩]⟩]

private theorem run48x0_ok : Schedule 6400 37 48 0 4 20 run48x0 := sch_ok (by decide +kernel)

theorem closed48x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 48 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run48x0_ok (first_valid (d:=20) (J:=160) h (by decide +kernel))


private def run48x5 : List Strip :=
   [⟨⟨20,49,2120,1560,39,4103⟩, 32, 143,
      [⟨reserve37_49_68, reserve37_49_68_ok, 16025⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 18900⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 22775⟩]⟩,
    ⟨⟨33,49,1930,1929,36,4445⟩, 43, 130,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14675⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15050⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15750⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 17125⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 19925⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 22775⟩]⟩,
    ⟨⟨44,49,1810,2226,35,4572⟩, 49, 119,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14300⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14475⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14800⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15350⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16325⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 18075⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 21350⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨50,49,1730,2372,34,4706⟩, 52, 115,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14350⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14775⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15475⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16675⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 18750⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 22450⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨53,49,1700,2478,33,4849⟩, 54, 114,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14175⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14325⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14575⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14975⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15600⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16625⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 18325⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 21175⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨55,49,1680,2523,33,4849⟩, 55, 115,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14200⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14350⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14600⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15000⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15625⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16625⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 18225⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 20875⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨56,49,1670,2583,32,5000⟩, 57, 116,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14825⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15500⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16600⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 18400⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 21750⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨58,49,1640,2457,36,4445⟩, 58, 117,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14500⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15050⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15900⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 17250⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 19575⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨59,49,1630,2671,31,5162⟩, 63, 117,
      [⟨reserve39_48_56, reserve39_48_56_ok, 14525⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15250⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 16650⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 19525⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 22775⟩]⟩,
    ⟨⟨64,49,1580,2739,32,5000⟩, 67, 120,
      [⟨reserve39_48_56, reserve39_48_56_ok, 14300⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14425⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14650⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15025⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15725⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 16975⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 19300⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 22775⟩]⟩,
    ⟨⟨68,49,1540,2821,32,5000⟩, 69, 122,
      [⟨reserve39_48_56, reserve39_48_56_ok, 14475⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 14800⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 15350⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 16325⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 18075⟩,
      ⟨reserve39_48_56, reserve39_48_56_ok, 21300⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨70,49,1520,2901,31,5162⟩, 74, 123,
      [⟨lower43_53, Gain.extend lower43_53_ok, 14500⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14975⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 16100⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 19075⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨75,49,1470,2878,34,4706⟩, 90, 126,
      [⟨lower45_49, Gain.extend lower45_49_ok, 14775⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 15675⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 17875⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 22775⟩]⟩,
    ⟨⟨91,49,1340,3131,36,4445⟩, 118, 136,
      [⟨high982, Gain.extend high982_ok, 14825⟩,
      ⟨high982, Gain.extend high982_ok, 15250⟩,
      ⟨high982, Gain.extend high982_ok, 16250⟩,
      ⟨high982, Gain.extend high982_ok, 18675⟩,
      ⟨high982, Gain.extend high982_ok, 22775⟩]⟩,
    ⟨⟨119,49,1320,3202,36,4445⟩, 150, 156,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15800⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 17875⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 22775⟩]⟩]

private theorem run48x5_ok : Schedule 8800 37 48 5 33 20 run48x5 := sch_ok (by decide +kernel)

theorem closed48x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 48 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run48x5_ok (first_valid (d:=20) (J:=160) h (by decide +kernel))


private def run49x0 : List Strip :=
   [⟨⟨20,50,2170,1559,40,4000⟩, 30, 146,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14550⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨31,50,1960,1709,40,4000⟩, 39, 135,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14050⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨40,50,1920,2129,37,4325⟩, 44, 128,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13625⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14475⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨45,50,1860,2236,37,4325⟩, 48, 123,
      [⟨reserve37_49_68, reserve37_49_68_ok, 13125⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13250⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13475⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 13875⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14600⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15525⟩]⟩,
    ⟨⟨49,50,1820,2368,36,4445⟩, 51, 124,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13550⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨52,50,1780,2457,35,4572⟩, 56, 126,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13225⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13425⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14525⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨57,50,1730,2607,34,4706⟩, 59, 128,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13325⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13600⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14100⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15075⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨60,50,1700,2673,34,4706⟩, 61, 129,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13300⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13475⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15450⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨62,50,1680,2716,34,4706⟩, 62, 130,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13400⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13700⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14250⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15250⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨63,50,1660,2530,39,4103⟩, 63, 131,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13350⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13525⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13825⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15350⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨64,50,1650,2627,37,4325⟩, 64, 131,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13700⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14925⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨65,50,1640,2684,36,4445⟩, 66, 132,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13400⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 13725⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14600⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨67,50,1620,2688,37,4325⟩, 75, 133,
      [⟨lower44_49, Gain.extend lower44_49_ok, 14000⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 15525⟩]⟩,
    ⟨⟨76,50,1540,3079,32,5000⟩, 88, 137,
      [⟨lower47_50, Gain.extend lower47_50_ok, 15525⟩]⟩,
    ⟨⟨89,50,1430,3397,31,5162⟩, 112, 145,
      [⟨lower50_50, Gain.extend lower50_50_ok, 14325⟩,
      ⟨high982, Gain.extend high982_ok, 15525⟩]⟩,
    ⟨⟨113,50,1390,3461,32,5000⟩, 133, 161,
      [⟨reserve61_59_25, reserve61_59_25_ok, 14350⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15525⟩]⟩,
    ⟨⟨134,50,1390,3461,32,5000⟩, 141, 176,
      [⟨reserve64_59_23, reserve64_59_23_ok, 14400⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 14475⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 14725⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 15525⟩]⟩]

private theorem run49x0_ok : Schedule 6400 37 49 0 4 20 run49x0 := sch_ok (by decide +kernel)

theorem closed49x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 49 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run49x0_ok (first_valid (d:=20) (J:=160) h (by decide +kernel))


private def run49x5 : List Strip :=
   [⟨⟨20,50,2170,1559,40,4000⟩, 33, 142,
      [⟨reserve37_49_68, reserve37_49_68_ok, 16075⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 19200⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 22775⟩]⟩,
    ⟨⟨34,50,1930,1892,37,4325⟩, 45, 127,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14725⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15350⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16575⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 19075⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 22775⟩]⟩,
    ⟨⟨46,50,1850,2332,35,4572⟩, 51, 117,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14250⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14400⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14675⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15150⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15975⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 17450⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 20125⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨52,50,1780,2530,33,4849⟩, 54, 116,
      [⟨reserve37_49_68, reserve37_49_68_ok, 14325⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 14650⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 15175⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 16050⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 17525⟩,
      ⟨reserve37_49_68, reserve37_49_68_ok, 20075⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨55,50,1750,2599,33,4849⟩, 57, 117,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14500⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15075⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16025⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 17600⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 20475⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨58,50,1720,2703,32,5000⟩, 62, 119,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14700⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15250⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 16250⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 18125⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 21800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 22775⟩]⟩,
    ⟨⟨63,50,1660,2530,39,4103⟩, 65, 121,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14400⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14650⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15075⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 17025⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 19200⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 22775⟩]⟩,
    ⟨⟨66,50,1630,2706,36,4445⟩, 67, 123,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14500⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14700⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15000⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15500⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 16325⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 17725⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 20100⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨68,50,1610,2669,38,4211⟩, 68, 124,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14475⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14625⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14850⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15200⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 16750⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 18325⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 21200⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨69,50,1600,2612,40,4000⟩, 71, 124,
      [⟨lower43_53, Gain.extend lower43_53_ok, 15425⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 18425⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨72,50,1580,3078,30,5334⟩, 84, 126,
      [⟨lower44_49, Gain.extend lower44_49_ok, 14875⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 16100⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 19400⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 22775⟩]⟩,
    ⟨⟨85,50,1460,3347,30,5334⟩, 107, 134,
      [⟨high981, Gain.extend high981_ok, 15075⟩,
      ⟨high981, Gain.extend high981_ok, 16175⟩,
      ⟨high981, Gain.extend high981_ok, 18700⟩,
      ⟨high981, Gain.extend high981_ok, 22775⟩]⟩,
    ⟨⟨108,50,1390,3461,32,5000⟩, 122, 149,
      [⟨reserve58_59_27, reserve58_59_27_ok, 19700⟩,
      ⟨reserve58_59_27, reserve58_59_27_ok, 22775⟩]⟩,
    ⟨⟨123,50,1390,3461,32,5000⟩, 145, 161,
      [⟨reserve64_59_23, reserve64_59_23_ok, 15925⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 18350⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 22775⟩]⟩,
    ⟨⟨146,50,1390,3461,32,5000⟩, 149, 179,
      [⟨reserve64_59_23, reserve64_59_23_ok, 15850⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 16300⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 17925⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 22775⟩]⟩]

private theorem run49x5_ok : Schedule 8800 37 49 5 33 20 run49x5 := sch_ok (by decide +kernel)

theorem closed49x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 49 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run49x5_ok (first_valid (d:=20) (J:=160) h (by decide +kernel))


private def run50x0 : List Strip :=
   [⟨⟨18,51,2260,1560,40,4000⟩, 29, 147,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13800⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14125⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14850⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨30,51,2020,1751,39,4103⟩, 38, 136,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13700⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14350⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨39,51,1930,2024,38,4211⟩, 44, 128,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13225⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13300⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13450⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13750⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14325⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15425⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨45,51,1930,2279,38,4211⟩, 46, 126,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13200⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13350⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13625⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14100⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15000⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨47,51,1900,2310,38,4211⟩, 47, 125,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13275⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13600⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14175⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15200⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨48,51,1890,2369,37,4325⟩, 50, 126,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14075⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨51,51,1860,2476,36,4445⟩, 55, 127,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13625⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14600⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨56,51,1800,2574,36,4445⟩, 59, 129,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13500⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14075⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15175⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨60,51,1760,2700,35,4572⟩, 62, 131,
      [⟨reserve39_51_60, reserve39_51_60_ok, 13375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 13600⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14000⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14725⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15525⟩]⟩,
    ⟨⟨63,51,1730,2765,35,4572⟩, 65, 132,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13325⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 13450⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 13800⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14775⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨66,51,1700,2904,33,4849⟩, 69, 134,
      [⟨lower44_50, Gain.extend lower44_50_ok, 15525⟩]⟩,
    ⟨⟨70,51,1660,2987,33,4849⟩, 81, 136,
      [⟨lower45_50, Gain.extend lower45_50_ok, 14075⟩,
      ⟨lower45_50, Gain.extend lower45_50_ok, 15525⟩]⟩,
    ⟨⟨82,51,1550,3163,35,4572⟩, 102, 142,
      [⟨lower50_50, Gain.extend lower50_50_ok, 15525⟩]⟩,
    ⟨⟨103,51,1460,3675,29,5518⟩, 120, 155,
      [⟨reserve58_59_27, reserve58_59_27_ok, 15525⟩]⟩,
    ⟨⟨121,51,1460,3716,28,5715⟩, 139, 168,
      [⟨reserve64_59_23, reserve64_59_23_ok, 14250⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 14550⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 15525⟩]⟩]

private theorem run50x0_ok : Schedule 6400 37 50 0 4 18 run50x0 := sch_ok (by decide +kernel)

theorem closed50x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 50 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run50x0_ok (first_valid (d:=18) (J:=162) h (by decide +kernel))


private def run50x5 : List Strip :=
   [⟨⟨18,51,2260,1560,40,4000⟩, 31, 145,
      [⟨reserve37_54_68, reserve37_54_68_ok, 15750⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 17850⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨32,51,1990,1891,36,4445⟩, 42, 131,
      [⟨reserve37_54_68, reserve37_54_68_ok, 15075⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 16225⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 19050⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨43,51,1930,2298,35,4572⟩, 48, 123,
      [⟨reserve37_50_60, reserve37_50_60_ok, 14475⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14800⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 15475⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 16900⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 20050⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨49,51,1880,2499,34,4706⟩, 51, 117,
      [⟨reserve37_50_60, reserve37_50_60_ok, 14275⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14500⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14950⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 15800⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 17525⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 21250⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨52,51,1850,2571,34,4706⟩, 53, 117,
      [⟨reserve37_50_60, reserve37_50_60_ok, 14175⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14200⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14250⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14350⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14550⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 14900⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 15575⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 16875⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 19525⟩,
      ⟨reserve37_50_60, reserve37_50_60_ok, 22775⟩]⟩,
    ⟨⟨54,51,1830,2618,34,4706⟩, 58, 118,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14250⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14625⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15000⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15625⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16650⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 18375⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 21775⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨59,51,1770,2751,33,4849⟩, 64, 121,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14325⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14450⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14675⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15075⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15775⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 17025⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 19375⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 22775⟩]⟩,
    ⟨⟨65,51,1710,2957,31,5162⟩, 67, 124,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14500⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14775⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15250⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 16050⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 17425⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 19900⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨68,51,1680,2946,33,4849⟩, 73, 125,
      [⟨lower43_53, Gain.extend lower43_53_ok, 14775⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15850⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 18800⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨74,51,1630,3125,32,5000⟩, 86, 129,
      [⟨lower45_50, Gain.extend lower45_50_ok, 16050⟩,
      ⟨lower45_50, Gain.extend lower45_50_ok, 20600⟩,
      ⟨lower45_50, Gain.extend lower45_50_ok, 22775⟩]⟩,
    ⟨⟨87,51,1510,3472,30,5334⟩, 114, 137,
      [⟨lower50_50, Gain.extend lower50_50_ok, 15825⟩,
      ⟨lower50_50, Gain.extend lower50_50_ok, 18650⟩,
      ⟨lower50_50, Gain.extend lower50_50_ok, 22775⟩]⟩,
    ⟨⟨115,51,1460,3675,29,5518⟩, 135, 156,
      [⟨reserve61_59_25, reserve61_59_25_ok, 17525⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 22775⟩]⟩,
    ⟨⟨136,51,1460,3797,26,6154⟩, 148, 172,
      [⟨reserve64_59_23, reserve64_59_23_ok, 15675⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 16175⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 17975⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 22775⟩]⟩]

private theorem run50x5_ok : Schedule 8800 37 50 5 33 18 run50x5 := sch_ok (by decide +kernel)

theorem closed50x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 50 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run50x5_ok (first_valid (d:=18) (J:=162) h (by decide +kernel))


private def run51x0 : List Strip :=
   [⟨⟨4,52,2760,1615,40,4000⟩, 7, 156,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14700⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨8,52,2590,1544,40,4000⟩, 12, 151,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14475⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨13,52,2410,1506,40,4000⟩, 17, 146,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14475⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨18,52,2300,1574,40,4000⟩, 23, 140,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13700⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14225⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15425⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨24,52,2180,1662,40,4000⟩, 28, 135,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13550⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14000⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14975⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨29,52,2090,1741,40,4000⟩, 32, 131,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13400⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13725⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14400⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨33,52,2010,1786,40,4000⟩, 35, 128,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13375⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13800⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14675⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨36,52,1960,1901,38,4211⟩, 37, 126,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13375⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13875⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14900⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨38,52,1930,1936,38,4211⟩, 39, 124,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13125⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13225⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13400⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13750⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14450⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨40,52,1930,1987,39,4103⟩, 40, 124,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13100⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13125⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13175⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13275⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13450⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13800⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14475⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨41,52,1930,2064,38,4211⟩, 42, 125,
      [⟨reserve36_55_68, reserve36_55_68_ok, 13300⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 13675⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14400⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨43,52,1930,2114,39,4103⟩, 43, 125,
      [⟨reserve36_55_68, reserve36_55_68_ok, 13225⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 13450⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 13875⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14675⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨44,52,1930,2226,37,4325⟩, 46, 126,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13800⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15150⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨47,52,1930,2353,37,4325⟩, 51, 127,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14150⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨52,52,1910,2563,36,4445⟩, 55, 129,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13600⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14300⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨56,52,1860,2532,39,4103⟩, 58, 130,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13725⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14250⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15150⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨59,52,1830,2743,35,4572⟩, 60, 132,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13350⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13475⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13675⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14000⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14525⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨61,52,1810,2752,36,4445⟩, 61, 133,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13375⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13525⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13750⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14125⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14700⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨62,52,1800,2810,35,4572⟩, 64, 133,
      [⟨lower43_53, Gain.extend lower43_53_ok, 13725⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 14950⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨65,52,1770,2949,33,4849⟩, 68, 135,
      [⟨lower44_51, Gain.extend lower44_51_ok, 15525⟩]⟩,
    ⟨⟨69,52,1740,3016,34,4706⟩, 80, 136,
      [⟨lower45_51, Gain.extend lower45_51_ok, 14100⟩,
      ⟨lower45_51, Gain.extend lower45_51_ok, 15525⟩]⟩,
    ⟨⟨81,52,1630,3352,32,5000⟩, 102, 143,
      [⟨high981, Gain.extend high981_ok, 13975⟩,
      ⟨high981, Gain.extend high981_ok, 15000⟩,
      ⟨high981, Gain.extend high981_ok, 15525⟩]⟩,
    ⟨⟨103,52,1520,3749,29,5518⟩, 117, 156,
      [⟨reserve58_59_27, reserve58_59_27_ok, 15525⟩]⟩,
    ⟨⟨118,52,1520,3670,31,5162⟩, 138, 167,
      [⟨reserve64_59_23, reserve64_59_23_ok, 14700⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 15525⟩]⟩]

private theorem run51x0_ok : Schedule 6400 35 51 0 4 4 run51x0 := sch_ok (by decide +kernel)

theorem closed51x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 51 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run51x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run51x5 : List Strip :=
   [⟨⟨4,52,2760,1615,40,4000⟩, 13, 150,
      [⟨reserve35_51_76, reserve35_51_76_ok, 17025⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 22775⟩]⟩,
    ⟨⟨14,52,2390,1524,40,4000⟩, 25, 138,
      [⟨reserve35_51_76, reserve35_51_76_ok, 15625⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 17725⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 22775⟩]⟩,
    ⟨⟨26,52,2140,1720,39,4103⟩, 35, 128,
      [⟨reserve35_51_76, reserve35_51_76_ok, 14825⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15575⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 17025⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 19950⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨36,52,1960,1935,37,4325⟩, 42, 121,
      [⟨reserve35_51_76, reserve35_51_76_ok, 14475⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14850⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15475⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 16575⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 18525⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22325⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨43,52,1930,2218,36,4445⟩, 45, 118,
      [⟨reserve35_51_76, reserve35_51_76_ok, 14275⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14450⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14725⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15150⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15825⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 16950⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 18800⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22325⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨46,52,1930,2380,35,4572⟩, 46, 117,
      [⟨reserve35_51_76, reserve35_51_76_ok, 14200⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14250⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14350⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14500⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 14725⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15075⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 15625⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 16500⟩,
      ⟨reserve35_51_76, reserve35_51_76_ok, 17900⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 20325⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨47,52,1930,2353,37,4325⟩, 49, 117,
      [⟨reserve36_51_68, reserve36_51_68_ok, 14450⟩,
      ⟨reserve36_51_68, reserve36_51_68_ok, 14975⟩,
      ⟨reserve36_51_68, reserve36_51_68_ok, 15900⟩,
      ⟨reserve36_51_68, reserve36_51_68_ok, 17575⟩,
      ⟨reserve36_51_68, reserve36_51_68_ok, 20775⟩,
      ⟨reserve36_51_68, reserve36_51_68_ok, 22775⟩]⟩,
    ⟨⟨50,52,1930,2515,36,4445⟩, 52, 118,
      [⟨reserve37_54_68, reserve37_54_68_ok, 14325⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14600⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15050⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15825⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 17175⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 19600⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 22775⟩]⟩,
    ⟨⟨53,52,1900,2622,35,4572⟩, 55, 120,
      [⟨reserve38_51_68, reserve38_51_68_ok, 15600⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 18175⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨56,52,1860,2532,39,4103⟩, 60, 121,
      [⟨reserve39_51_60, reserve39_51_60_ok, 15500⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 18075⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 22775⟩]⟩,
    ⟨⟨61,52,1810,2824,34,4706⟩, 66, 123,
      [⟨reserve39_51_60, reserve39_51_60_ok, 14425⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14625⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 14975⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 15600⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 16725⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 18800⟩,
      ⟨reserve39_51_60, reserve39_51_60_ok, 22775⟩]⟩,
    ⟨⟨67,52,1750,2729,40,4000⟩, 72, 126,
      [⟨lower43_53, Gain.extend lower43_53_ok, 15175⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 17375⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨73,52,1700,3174,32,5000⟩, 83, 130,
      [⟨lower45_51, Gain.extend lower45_51_ok, 17225⟩,
      ⟨lower45_51, Gain.extend lower45_51_ok, 22775⟩]⟩,
    ⟨⟨84,52,1600,3409,32,5000⟩, 106, 136,
      [⟨high981, Gain.extend high981_ok, 15875⟩,
      ⟨high981, Gain.extend high981_ok, 19025⟩,
      ⟨high981, Gain.extend high981_ok, 22775⟩]⟩,
    ⟨⟨107,52,1520,3789,28,5715⟩, 121, 151,
      [⟨reserve58_59_27, reserve58_59_27_ok, 21075⟩,
      ⟨reserve58_59_27, reserve58_59_27_ok, 22775⟩]⟩,
    ⟨⟨122,52,1520,3789,28,5715⟩, 146, 162,
      [⟨reserve64_59_23, reserve64_59_23_ok, 15825⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 17900⟩,
      ⟨reserve64_59_23, reserve64_59_23_ok, 22775⟩]⟩]

private theorem run51x5_ok : Schedule 8800 35 51 5 33 4 run51x5 := sch_ok (by decide +kernel)

theorem closed51x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 51 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run51x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run52x0 : List Strip :=
   [⟨⟨4,53,2830,1674,40,4000⟩, 8, 155,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14575⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨9,53,2630,1611,40,4000⟩, 14, 149,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14325⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨15,53,2410,1554,40,4000⟩, 21, 142,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13975⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15025⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨22,53,2270,1667,40,4000⟩, 27, 136,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13750⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14600⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨28,53,2150,1748,40,4000⟩, 32, 131,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13550⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14200⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨33,53,2060,1822,40,4000⟩, 36, 127,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13375⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13850⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14825⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨37,53,1990,1914,39,4103⟩, 39, 125,
      [⟨reserve35_52_68, reserve35_52_68_ok, 13350⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 13825⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14800⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15525⟩]⟩,
    ⟨⟨40,53,1940,1993,38,4211⟩, 43, 126,
      [⟨reserve36_55_68, reserve36_55_68_ok, 13525⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14325⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨44,53,1930,2146,38,4211⟩, 48, 127,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13950⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨49,53,1930,2358,38,4211⟩, 54, 129,
      [⟨reserve38_52_60, reserve38_52_60_ok, 13550⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14250⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15525⟩]⟩,
    ⟨⟨55,53,1930,2612,38,4211⟩, 57, 132,
      [⟨reserve38_52_60, reserve38_52_60_ok, 13375⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13575⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13950⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14675⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15525⟩]⟩,
    ⟨⟨58,53,1900,2717,37,4325⟩, 59, 133,
      [⟨reserve38_52_60, reserve38_52_60_ok, 13325⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13375⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13475⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13675⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14050⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14725⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15525⟩]⟩,
    ⟨⟨60,53,1880,2763,37,4325⟩, 60, 134,
      [⟨reserve38_52_60, reserve38_52_60_ok, 13400⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13550⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 13825⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14350⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15325⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15525⟩]⟩,
    ⟨⟨61,53,1870,2821,36,4445⟩, 63, 134,
      [⟨lower43_53, Gain.extend lower43_53_ok, 14150⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨64,53,1840,2887,36,4445⟩, 71, 136,
      [⟨lower44_52, Gain.extend lower44_52_ok, 14275⟩,
      ⟨lower44_52, Gain.extend lower44_52_ok, 15525⟩]⟩,
    ⟨⟨72,53,1770,3150,34,4706⟩, 78, 139,
      [⟨lower44_52, Gain.extend lower44_52_ok, 14100⟩,
      ⟨lower44_52, Gain.extend lower44_52_ok, 15525⟩]⟩,
    ⟨⟨79,53,1700,3367,32,5000⟩, 101, 143,
      [⟨high981, Gain.extend high981_ok, 14275⟩,
      ⟨high981, Gain.extend high981_ok, 15525⟩]⟩,
    ⟨⟨102,53,1580,3747,31,5162⟩, 120, 157,
      [⟨reserve58_59_27, reserve58_59_27_ok, 15525⟩]⟩,
    ⟨⟨121,53,1580,3747,31,5162⟩, 136, 170,
      [⟨reserve61_59_25, reserve61_59_25_ok, 14350⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 14800⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15525⟩]⟩]

private theorem run52x0_ok : Schedule 6400 35 52 0 4 4 run52x0 := sch_ok (by decide +kernel)

theorem closed52x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 52 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run52x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run52x5 : List Strip :=
   [⟨⟨4,53,2830,1674,40,4000⟩, 12, 151,
      [⟨reserve35_52_68, reserve35_52_68_ok, 16100⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 19200⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨13,53,2460,1535,40,4000⟩, 23, 140,
      [⟨reserve35_52_68, reserve35_52_68_ok, 15400⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 17025⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 21475⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨24,53,2230,1696,40,4000⟩, 33, 130,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14675⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15100⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 16000⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 18000⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨34,53,2040,1900,38,4211⟩, 40, 123,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14625⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15250⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 16500⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 19200⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨41,53,1930,2088,36,4445⟩, 45, 118,
      [⟨reserve35_52_68, reserve35_52_68_ok, 14325⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 14625⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 15175⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 16225⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 18250⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22500⟩,
      ⟨reserve35_52_68, reserve35_52_68_ok, 22775⟩]⟩,
    ⟨⟨46,53,1930,2335,35,4572⟩, 48, 118,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14600⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15400⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 16875⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 19750⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 22775⟩]⟩,
    ⟨⟨49,53,1930,2462,35,4572⟩, 51, 120,
      [⟨reserve37_54_68, reserve37_54_68_ok, 15500⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 18000⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 22775⟩]⟩,
    ⟨⟨52,53,1930,2554,36,4445⟩, 58, 121,
      [⟨reserve38_52_60, reserve38_52_60_ok, 14625⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15350⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 16800⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 19875⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨59,53,1890,2845,34,4706⟩, 62, 124,
      [⟨reserve38_52_60, reserve38_52_60_ok, 14400⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14500⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14700⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15050⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15700⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 16900⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 19200⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨63,53,1850,2972,33,4849⟩, 64, 126,
      [⟨reserve38_52_60, reserve38_52_60_ok, 14500⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14725⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15100⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15775⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 16975⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 19200⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨65,53,1830,3017,33,4849⟩, 65, 127,
      [⟨reserve38_52_60, reserve38_52_60_ok, 14525⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 14750⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15150⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 15825⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 17025⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 20125⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨66,53,1820,3039,33,4849⟩, 72, 127,
      [⟨lower43_53, Gain.extend lower43_53_ok, 15400⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 18300⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨73,53,1760,3208,33,4849⟩, 83, 131,
      [⟨lower44_52, Gain.extend lower44_52_ok, 15325⟩,
      ⟨lower44_52, Gain.extend lower44_52_ok, 17525⟩,
      ⟨lower44_52, Gain.extend lower44_52_ok, 22775⟩]⟩,
    ⟨⟨84,53,1660,3598,29,5518⟩, 105, 138,
      [⟨high981, Gain.extend high981_ok, 16825⟩,
      ⟨high981, Gain.extend high981_ok, 22775⟩]⟩,
    ⟨⟨106,53,1580,3825,29,5518⟩, 113, 152,
      [⟨reserve58_59_27, reserve58_59_27_ok, 22775⟩]⟩,
    ⟨⟨114,53,1580,3864,28,5715⟩, 137, 158,
      [⟨reserve61_59_25, reserve61_59_25_ok, 17425⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 22775⟩]⟩,
    ⟨⟨138,53,1580,3864,28,5715⟩, 145, 176,
      [⟨reserve61_59_25, reserve61_59_25_ok, 15700⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15925⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 16625⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 19125⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 22775⟩]⟩]

private theorem run52x5_ok : Schedule 8800 35 52 5 33 4 run52x5 := sch_ok (by decide +kernel)

theorem closed52x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 52 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run52x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))

/-- Conjunction of the preceding closed branches. Each proof is used directly,
    so the dependency report includes every quoted branch, both spatial ranges. -/
private theorem allClosed52 :
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 48 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 48 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 49 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 49 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 50 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 50 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 51 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 51 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 52 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 52 8800 35 → 5 ≤ s → s ≤ 33 → False) :=
  ⟨@closed48x0,
   @closed48x5,
   @closed49x0,
   @closed49x5,
   @closed50x0,
   @closed50x5,
   @closed51x0,
   @closed51x5,
   @closed52x0,
   @closed52x5⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
end

/- Source module: V14NewRapidRowsLowerTally59 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack RowsReservePack
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false



private def run53x0 : List Strip :=
   [⟨⟨4,54,2910,1767,40,4000⟩, 7, 156,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14200⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15025⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨8,54,2740,1690,40,4000⟩, 11, 152,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨12,54,2580,1631,40,4000⟩, 16, 147,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14050⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15050⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨17,54,2410,1602,40,4000⟩, 22, 141,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13625⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13925⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14600⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨23,54,2290,1698,40,4000⟩, 27, 136,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13775⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨28,54,2190,1766,40,4000⟩, 31, 132,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13675⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14250⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨32,54,2120,1832,40,4000⟩, 34, 129,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13325⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14100⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15200⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨35,54,2070,1881,40,4000⟩, 36, 127,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13325⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13675⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨37,54,2030,1935,39,4103⟩, 38, 127,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13225⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13675⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14275⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨39,54,2000,1971,39,4103⟩, 41, 127,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14400⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨42,54,1950,2050,38,4211⟩, 49, 128,
      [⟨reserve37_54_68, reserve37_54_68_ok, 14000⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨50,54,1930,2390,37,4325⟩, 56, 131,
      [⟨reserve38_53_60, reserve38_53_60_ok, 13600⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14325⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15525⟩]⟩,
    ⟨⟨57,54,1930,2652,38,4211⟩, 59, 134,
      [⟨reserve38_53_60, reserve38_53_60_ok, 13500⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 13850⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14500⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15525⟩]⟩,
    ⟨⟨60,54,1930,2849,36,4445⟩, 64, 135,
      [⟨lower43_53, Gain.extend lower43_53_ok, 14025⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 15525⟩]⟩,
    ⟨⟨65,54,1890,2946,37,4325⟩, 73, 137,
      [⟨lower44_54, Gain.extend lower44_54_ok, 13625⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 14200⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 15525⟩]⟩,
    ⟨⟨74,54,1800,3319,32,5000⟩, 86, 142,
      [⟨high980, Gain.extend high980_ok, 15525⟩]⟩,
    ⟨⟨87,54,1690,3581,33,4849⟩, 108, 149,
      [⟨high981, Gain.extend high981_ok, 14375⟩,
      ⟨high981, Gain.extend high981_ok, 15525⟩]⟩,
    ⟨⟨109,54,1640,3789,32,5000⟩, 135, 163,
      [⟨reserve61_59_25, reserve61_59_25_ok, 14275⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15075⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15525⟩]⟩]

private theorem run53x0_ok : Schedule 6400 35 53 0 4 4 run53x0 := sch_ok (by decide +kernel)

theorem closed53x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 53 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run53x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run53x5 : List Strip :=
   [⟨⟨4,54,2910,1767,40,4000⟩, 11, 152,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15700⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨12,54,2580,1631,40,4000⟩, 19, 144,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18450⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨20,54,2350,1652,40,4000⟩, 28, 135,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14950⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15700⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22075⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨29,54,2170,1811,39,4103⟩, 35, 128,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14725⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15325⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16600⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨36,54,2050,1958,38,4211⟩, 40, 123,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14525⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14975⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15850⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17625⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 21525⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨41,54,1960,2092,36,4445⟩, 44, 119,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14225⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14275⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14925⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15550⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16775⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19200⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨45,54,1930,2212,36,4445⟩, 50, 120,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14700⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15575⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 17225⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 20525⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 22775⟩]⟩,
    ⟨⟨51,54,1930,2502,35,4572⟩, 60, 122,
      [⟨reserve38_53_60, reserve38_53_60_ok, 14400⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14625⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15075⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15975⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 17800⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 21825⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 22775⟩]⟩,
    ⟨⟨61,54,1920,2872,36,4445⟩, 63, 126,
      [⟨reserve38_53_60, reserve38_53_60_ok, 14575⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14900⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15500⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 16600⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 18700⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 22775⟩]⟩,
    ⟨⟨64,54,1890,2940,36,4445⟩, 65, 128,
      [⟨reserve38_53_60, reserve38_53_60_ok, 14475⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14550⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14675⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 14900⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15275⟩,
      ⟨reserve38_53_60, reserve38_53_60_ok, 15950⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 17400⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 21800⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨66,54,1880,3074,34,4706⟩, 74, 129,
      [⟨lower43_53, Gain.extend lower43_53_ok, 15125⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 17025⟩,
      ⟨lower43_53, Gain.extend lower43_53_ok, 22775⟩]⟩,
    ⟨⟨75,54,1790,3376,31,5162⟩, 85, 134,
      [⟨lower44_54, Gain.extend lower44_54_ok, 15100⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 16450⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 20250⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 22775⟩]⟩,
    ⟨⟨86,54,1700,3674,30,5334⟩, 112, 140,
      [⟨high981, Gain.extend high981_ok, 15075⟩,
      ⟨high981, Gain.extend high981_ok, 15900⟩,
      ⟨high981, Gain.extend high981_ok, 17875⟩,
      ⟨high981, Gain.extend high981_ok, 22775⟩]⟩,
    ⟨⟨113,54,1640,3827,31,5162⟩, 143, 158,
      [⟨reserve61_59_25, reserve61_59_25_ok, 15250⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 15475⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 16275⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 19300⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 22775⟩]⟩]

private theorem run53x5_ok : Schedule 8800 35 53 5 33 4 run53x5 := sch_ok (by decide +kernel)

theorem closed53x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 53 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run53x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run54x0 : List Strip :=
   [⟨⟨4,55,2980,1837,40,4000⟩, 7, 156,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨8,55,2820,1778,40,4000⟩, 13, 150,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14075⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14675⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨14,55,2580,1682,40,4000⟩, 19, 144,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13950⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14850⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨20,55,2390,1667,40,4000⟩, 25, 138,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14750⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨26,55,2270,1758,40,4000⟩, 30, 133,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13650⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14425⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨31,55,2180,1840,40,4000⟩, 34, 129,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14075⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨35,55,2110,1902,40,4000⟩, 37, 128,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14175⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨38,55,2060,1950,40,4000⟩, 43, 129,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14050⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨44,55,1960,2073,39,4103⟩, 52, 130,
      [⟨reserve37_54_68, reserve37_54_68_ok, 14025⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨53,55,1930,2472,37,4325⟩, 58, 134,
      [⟨reserve37_54_68, reserve37_54_68_ok, 13475⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 13750⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 14225⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15075⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15525⟩]⟩,
    ⟨⟨59,55,1930,2796,35,4572⟩, 64, 136,
      [⟨lower43_55, Gain.extend lower43_55_ok, 14475⟩,
      ⟨lower43_55, Gain.extend lower43_55_ok, 15525⟩]⟩,
    ⟨⟨65,55,1930,3016,36,4445⟩, 75, 139,
      [⟨lower44_54, Gain.extend lower44_54_ok, 13675⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 14300⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 15525⟩]⟩,
    ⟨⟨76,55,1840,3400,33,4849⟩, 100, 144,
      [⟨high981, Gain.extend high981_ok, 14700⟩,
      ⟨high981, Gain.extend high981_ok, 15525⟩]⟩,
    ⟨⟨101,55,1690,3926,30,5334⟩, 125, 159,
      [⟨reserve58_59_27, reserve58_59_27_ok, 15525⟩]⟩,
    ⟨⟨126,55,1690,3926,30,5334⟩, 133, 176,
      [⟨reserve58_59_27, reserve58_59_27_ok, 14500⟩,
      ⟨reserve58_59_27, reserve58_59_27_ok, 14900⟩,
      ⟨reserve58_59_27, reserve58_59_27_ok, 15525⟩]⟩]

private theorem run54x0_ok : Schedule 6400 35 54 0 4 4 run54x0 := sch_ok (by decide +kernel)

theorem closed54x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 54 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run54x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run54x5 : List Strip :=
   [⟨⟨4,55,2980,1837,40,4000⟩, 11, 152,
      [⟨reserve35_56_68, reserve35_56_68_ok, 16050⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18875⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨12,55,2660,1715,40,4000⟩, 20, 143,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15700⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18025⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨21,55,2370,1683,40,4000⟩, 30, 133,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14925⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15750⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17700⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨31,55,2180,1840,40,4000⟩, 37, 126,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14925⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16050⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18550⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨38,55,2060,1983,39,4103⟩, 43, 120,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14300⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14800⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19000⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨44,55,1960,2107,38,4211⟩, 46, 121,
      [⟨reserve36_55_68, reserve36_55_68_ok, 16825⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 22775⟩]⟩,
    ⟨⟨47,55,1930,2287,35,4572⟩, 57, 122,
      [⟨reserve37_54_68, reserve37_54_68_ok, 14900⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 16050⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 18250⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 22775⟩]⟩,
    ⟨⟨58,55,1930,2719,36,4445⟩, 61, 127,
      [⟨reserve37_54_68, reserve37_54_68_ok, 14725⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 15250⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 16125⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 17625⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 20250⟩,
      ⟨reserve37_54_68, reserve37_54_68_ok, 22775⟩]⟩,
    ⟨⟨62,55,1930,2958,34,4706⟩, 63, 129,
      [⟨lower42_59, Gain.extend lower42_59_ok, 14600⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15000⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 16125⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 19600⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨64,55,1930,3008,35,4572⟩, 64, 129,
      [⟨lower42_59, Gain.extend lower42_59_ok, 14475⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 14550⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 14725⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15200⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 16525⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 20650⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨65,55,1930,3085,34,4706⟩, 70, 130,
      [⟨lower43_55, Gain.extend lower43_55_ok, 16375⟩,
      ⟨lower43_55, Gain.extend lower43_55_ok, 22775⟩]⟩,
    ⟨⟨71,55,1880,3273,33,4849⟩, 83, 133,
      [⟨lower44_54, Gain.extend lower44_54_ok, 15225⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 17075⟩,
      ⟨lower44_54, Gain.extend lower44_54_ok, 22775⟩]⟩,
    ⟨⟨84,55,1770,3619,32,5000⟩, 111, 140,
      [⟨high981, Gain.extend high981_ok, 15500⟩,
      ⟨high981, Gain.extend high981_ok, 17450⟩,
      ⟨high981, Gain.extend high981_ok, 22775⟩]⟩,
    ⟨⟨112,55,1690,3926,30,5334⟩, 142, 159,
      [⟨reserve61_59_25, reserve61_59_25_ok, 16325⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 20950⟩,
      ⟨reserve61_59_25, reserve61_59_25_ok, 22775⟩]⟩]

private theorem run54x5_ok : Schedule 8800 35 54 5 33 4 run54x5 := sch_ok (by decide +kernel)

theorem closed54x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 54 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run54x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run55x0 : List Strip :=
   [⟨⟨4,56,3050,1911,40,4000⟩, 8, 155,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14375⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨9,56,2850,1833,40,4000⟩, 13, 150,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14525⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨14,56,2650,1750,40,4000⟩, 20, 143,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13850⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨21,56,2420,1716,40,4000⟩, 27, 136,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13725⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14550⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨28,56,2280,1820,40,4000⟩, 33, 130,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13450⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13950⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15075⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨34,56,2170,1912,40,4000⟩, 38, 129,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14725⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨39,56,2080,1982,40,4000⟩, 47, 130,
      [⟨reserve36_55_68, reserve36_55_68_ok, 13500⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14050⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15175⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨48,56,1930,2146,39,4103⟩, 54, 133,
      [⟨reserve36_55_68, reserve36_55_68_ok, 13525⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 13950⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14725⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15525⟩]⟩,
    ⟨⟨55,56,1930,2512,37,4325⟩, 57, 136,
      [⟨lower42_59, Gain.extend lower42_59_ok, 13800⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15125⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15525⟩]⟩,
    ⟨⟨58,56,1930,2674,36,4445⟩, 64, 137,
      [⟨lower43_55, Gain.extend lower43_55_ok, 15525⟩]⟩,
    ⟨⟨65,56,1930,2936,37,4325⟩, 72, 140,
      [⟨lower43_55, Gain.extend lower43_55_ok, 14000⟩,
      ⟨lower43_55, Gain.extend lower43_55_ok, 15525⟩]⟩,
    ⟨⟨73,56,1910,3268,36,4445⟩, 95, 144,
      [⟨high980, Gain.extend high980_ok, 14250⟩,
      ⟨high980, Gain.extend high980_ok, 15525⟩]⟩,
    ⟨⟨96,56,1740,3876,33,4849⟩, 118, 157,
      [⟨high50, Gain.extend high50_ok, 13950⟩,
      ⟨high50, Gain.extend high50_ok, 14050⟩,
      ⟨high50, Gain.extend high50_ok, 14275⟩,
      ⟨high50, Gain.extend high50_ok, 14800⟩,
      ⟨high50, Gain.extend high50_ok, 15525⟩]⟩,
    ⟨⟨119,56,1740,3913,32,5000⟩, 130, 172,
      [⟨high600, Gain.extend high600_ok, 14375⟩,
      ⟨high600, Gain.extend high600_ok, 14750⟩,
      ⟨high600, Gain.extend high600_ok, 15525⟩]⟩,
    ⟨⟨131,56,1740,3913,32,5000⟩, 132, 181,
      [⟨high600, Gain.extend high600_ok, 14525⟩,
      ⟨high600, Gain.extend high600_ok, 14625⟩,
      ⟨high600, Gain.extend high600_ok, 14975⟩,
      ⟨high600, Gain.extend high600_ok, 15525⟩]⟩]

private theorem run55x0_ok : Schedule 6400 35 55 0 4 4 run55x0 := sch_ok (by decide +kernel)

theorem closed55x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 55 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run55x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run55x5 : List Strip :=
   [⟨⟨4,56,3050,1911,40,4000⟩, 13, 150,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 20750⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨14,56,2650,1750,40,4000⟩, 24, 139,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15175⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16325⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19350⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨25,56,2340,1778,40,4000⟩, 34, 129,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14925⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15950⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18350⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨35,56,2150,1924,40,4000⟩, 42, 121,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14450⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14850⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15650⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17300⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 21025⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨43,56,2010,2104,38,4211⟩, 52, 122,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14850⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15950⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 18175⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 22775⟩]⟩,
    ⟨⟨53,56,1930,2496,35,4572⟩, 58, 126,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14625⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15050⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15800⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 17100⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 19475⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 22775⟩]⟩,
    ⟨⟨59,56,1930,2751,35,4572⟩, 60, 129,
      [⟨reserve36_55_68, reserve36_55_68_ok, 14575⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 14750⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15025⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 15500⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 16275⟩,
      ⟨reserve36_55_68, reserve36_55_68_ok, 17575⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 20550⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨61,56,1930,2835,35,4572⟩, 64, 130,
      [⟨lower42_59, Gain.extend lower42_59_ok, 15475⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 18575⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨65,56,1930,2971,36,4445⟩, 77, 132,
      [⟨lower43_55, Gain.extend lower43_55_ok, 15175⟩,
      ⟨lower43_55, Gain.extend lower43_55_ok, 17025⟩,
      ⟨lower43_55, Gain.extend lower43_55_ok, 22775⟩]⟩,
    ⟨⟨78,56,1870,3500,33,4849⟩, 85, 138,
      [⟨high980, Gain.extend high980_ok, 22775⟩]⟩,
    ⟨⟨86,56,1800,3828,29,5518⟩, 108, 143,
      [⟨high980, Gain.extend high980_ok, 15625⟩,
      ⟨high980, Gain.extend high980_ok, 17725⟩,
      ⟨high500, Gain.extend high500_ok, 22775⟩]⟩,
    ⟨⟨109,56,1740,3987,30,5334⟩, 129, 158,
      [⟨high600, Gain.extend high600_ok, 18675⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩,
    ⟨⟨130,56,1740,3950,31,5162⟩, 139, 173,
      [⟨high600, Gain.extend high600_ok, 15875⟩,
      ⟨high600, Gain.extend high600_ok, 17125⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩,
    ⟨⟨140,56,1740,3950,31,5162⟩, 141, 181,
      [⟨high600, Gain.extend high600_ok, 15825⟩,
      ⟨high600, Gain.extend high600_ok, 16100⟩,
      ⟨high600, Gain.extend high600_ok, 17200⟩,
      ⟨high600, Gain.extend high600_ok, 22100⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩]

private theorem run55x5_ok : Schedule 8800 35 55 5 33 4 run55x5 := sch_ok (by decide +kernel)

theorem closed55x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 55 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run55x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run56x0 : List Strip :=
   [⟨⟨4,57,3110,1966,40,4000⟩, 9, 154,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14350⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨10,57,2880,1889,40,4000⟩, 16, 147,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14025⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14975⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨17,57,2610,1786,40,4000⟩, 24, 139,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13750⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨25,57,2380,1795,40,4000⟩, 32, 131,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13425⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13825⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14725⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨33,57,2230,1921,40,4000⟩, 39, 130,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13300⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13450⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13775⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14475⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨40,57,2100,2015,40,4000⟩, 44, 132,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13600⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14250⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨45,57,2020,2162,38,4211⟩, 48, 134,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14050⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14975⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨49,57,1960,2230,38,4211⟩, 51, 135,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13525⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13850⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14450⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨52,57,1930,2305,38,4211⟩, 53, 136,
      [⟨reserve35_56_68, reserve35_56_68_ok, 13500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 13725⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14100⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 14775⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15525⟩]⟩,
    ⟨⟨54,57,1930,2390,38,4211⟩, 56, 137,
      [⟨lower42_59, Gain.extend lower42_59_ok, 15200⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15525⟩]⟩,
    ⟨⟨57,57,1930,2586,36,4445⟩, 65, 138,
      [⟨lower43_59, Gain.extend lower43_59_ok, 14575⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 15525⟩]⟩,
    ⟨⟨66,57,1930,2968,36,4445⟩, 71, 142,
      [⟨lower43_59, Gain.extend lower43_59_ok, 14075⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 15525⟩]⟩,
    ⟨⟨72,57,1930,3292,34,4706⟩, 90, 145,
      [⟨high980, Gain.extend high980_ok, 15525⟩]⟩,
    ⟨⟨91,57,1810,3900,32,5000⟩, 113, 155,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩,
    ⟨⟨114,57,1790,4014,31,5162⟩, 130, 170,
      [⟨high600, Gain.extend high600_ok, 14500⟩,
      ⟨high600, Gain.extend high600_ok, 15525⟩]⟩]

private theorem run56x0_ok : Schedule 6400 35 56 0 4 4 run56x0 := sch_ok (by decide +kernel)

theorem closed56x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 56 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run56x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run56x5 : List Strip :=
   [⟨⟨4,57,3110,1966,40,4000⟩, 13, 150,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15875⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 18400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨14,57,2720,1820,40,4000⟩, 24, 139,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15500⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 17575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨25,57,2380,1795,40,4000⟩, 35, 128,
      [⟨reserve35_56_68, reserve35_56_68_ok, 15000⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16325⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨36,57,2170,1956,40,4000⟩, 44, 122,
      [⟨reserve35_56_68, reserve35_56_68_ok, 14575⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 15175⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 16400⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 19075⟩,
      ⟨reserve35_56_68, reserve35_56_68_ok, 22775⟩]⟩,
    ⟨⟨45,57,2020,2196,37,4325⟩, 51, 125,
      [⟨reserve36_56_60, reserve36_56_60_ok, 14875⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 16000⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 18575⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 22775⟩]⟩,
    ⟨⟨52,57,1930,2409,35,4572⟩, 57, 127,
      [⟨reserve36_56_60, reserve36_56_60_ok, 14500⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 14700⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 15075⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 15825⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 17350⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 20675⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 22775⟩]⟩,
    ⟨⟨58,57,1930,2663,35,4572⟩, 59, 130,
      [⟨reserve36_56_60, reserve36_56_60_ok, 14550⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 14675⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 14925⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 15375⟩,
      ⟨reserve36_56_60, reserve36_56_60_ok, 16250⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 18675⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨60,57,1930,2748,35,4572⟩, 65, 131,
      [⟨lower42_59, Gain.extend lower42_59_ok, 16375⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨66,57,1930,3037,34,4706⟩, 76, 134,
      [⟨lower43_59, Gain.extend lower43_59_ok, 15225⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 17075⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 22775⟩]⟩,
    ⟨⟨77,57,1920,3413,36,4445⟩, 95, 139,
      [⟨high980, Gain.extend high980_ok, 19550⟩,
      ⟨high980, Gain.extend high980_ok, 22775⟩]⟩,
    ⟨⟨96,57,1790,3978,32,5000⟩, 118, 151,
      [⟨high50, Gain.extend high50_ok, 17125⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩,
    ⟨⟨119,57,1790,3978,32,5000⟩, 139, 166,
      [⟨high600, Gain.extend high600_ok, 15700⟩,
      ⟨high600, Gain.extend high600_ok, 17000⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩]

private theorem run56x5_ok : Schedule 8800 35 56 5 33 4 run56x5 := sch_ok (by decide +kernel)

theorem closed56x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 56 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run56x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run57x0 : List Strip :=
   [⟨⟨4,58,3170,2022,40,4000⟩, 8, 155,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14350⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨9,58,2980,1961,40,4000⟩, 13, 150,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14475⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨14,58,2790,1893,40,4000⟩, 19, 144,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14125⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨20,58,2570,1814,40,4000⟩, 26, 137,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13750⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨27,58,2380,1843,40,4000⟩, 33, 130,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13400⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13800⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14700⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨34,58,2250,1954,40,4000⟩, 39, 132,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13450⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13825⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14625⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨40,58,2140,2038,40,4000⟩, 44, 134,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13475⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13800⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14450⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨45,58,2060,2120,40,4000⟩, 48, 135,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13400⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13500⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13700⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14075⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14800⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨49,58,2000,2255,38,4211⟩, 51, 137,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13475⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13550⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13700⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13975⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14475⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨52,58,1950,2295,38,4211⟩, 53, 138,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13500⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13650⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13925⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14400⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15450⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨54,58,1930,2379,37,4325⟩, 57, 138,
      [⟨lower42_59, Gain.extend lower42_59_ok, 15525⟩]⟩,
    ⟨⟨58,58,1930,2549,37,4325⟩, 71, 140,
      [⟨lower43_59, Gain.extend lower43_59_ok, 13975⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 15525⟩]⟩,
    ⟨⟨72,58,1930,3212,35,4572⟩, 103, 146,
      [⟨high980, Gain.extend high980_ok, 13800⟩,
      ⟨high980, Gain.extend high980_ok, 14300⟩,
      ⟨high980, Gain.extend high980_ok, 15525⟩]⟩,
    ⟨⟨104,58,1830,4022,32,5000⟩, 129, 164,
      [⟨high600, Gain.extend high600_ok, 14925⟩,
      ⟨high600, Gain.extend high600_ok, 15525⟩]⟩]

private theorem run57x0_ok : Schedule 6400 35 57 0 4 4 run57x0 := sch_ok (by decide +kernel)

theorem closed57x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 57 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run57x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run57x5 : List Strip :=
   [⟨⟨4,58,3170,2022,40,4000⟩, 10, 153,
      [⟨reserve35_59_68, reserve35_59_68_ok, 16925⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨11,58,2900,1926,40,4000⟩, 20, 143,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨21,58,2540,1819,40,4000⟩, 30, 133,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨31,58,2300,1898,40,4000⟩, 38, 125,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15325⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17525⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨39,58,2160,2028,40,4000⟩, 45, 124,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14875⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15950⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18225⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨46,58,2040,2119,40,4000⟩, 51, 126,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14550⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14850⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15400⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 16425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22625⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨52,58,1950,2398,35,4572⟩, 55, 129,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14625⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14950⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15500⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 16500⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18325⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 21825⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨56,58,1930,2568,34,4706⟩, 58, 130,
      [⟨lower41_64, Gain.extend lower41_64_ok, 14825⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15850⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 19200⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨59,58,1930,2591,37,4325⟩, 61, 132,
      [⟨lower42_59, Gain.extend lower42_59_ok, 19750⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨62,58,1930,2788,35,4572⟩, 75, 133,
      [⟨lower43_59, Gain.extend lower43_59_ok, 16400⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 22775⟩]⟩,
    ⟨⟨76,58,1930,3416,34,4706⟩, 107, 140,
      [⟨high980, Gain.extend high980_ok, 15650⟩,
      ⟨high980, Gain.extend high980_ok, 18225⟩,
      ⟨high980, Gain.extend high980_ok, 22775⟩]⟩,
    ⟨⟨108,58,1830,4058,31,5162⟩, 138, 160,
      [⟨high600, Gain.extend high600_ok, 16325⟩,
      ⟨high600, Gain.extend high600_ok, 21675⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩]

private theorem run57x5_ok : Schedule 8800 35 57 5 33 4 run57x5 := sch_ok (by decide +kernel)

theorem closed57x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 57 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run57x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run58x0 : List Strip :=
   [⟨⟨4,59,3230,2081,40,4000⟩, 8, 155,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14700⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨9,59,3040,2017,40,4000⟩, 14, 149,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14400⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨15,59,2820,1949,40,4000⟩, 20, 143,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨21,59,2610,1891,40,4000⟩, 27, 136,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14000⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨28,59,2400,1876,40,4000⟩, 35, 132,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14250⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨36,59,2250,1999,40,4000⟩, 42, 134,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13550⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14050⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15100⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨43,59,2130,2141,39,4103⟩, 48, 136,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13450⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13875⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨49,59,2040,2214,40,4000⟩, 52, 138,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13925⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14500⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨53,59,1980,2346,38,4211⟩, 64, 140,
      [⟨lower42_59, Gain.extend lower42_59_ok, 14050⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 15525⟩]⟩,
    ⟨⟨65,59,1930,2801,37,4325⟩, 79, 145,
      [⟨lower43_59, Gain.extend lower43_59_ok, 13800⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 14400⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 15525⟩]⟩,
    ⟨⟨80,59,1930,3437,37,4325⟩, 102, 152,
      [⟨high500, Gain.extend high500_ok, 13850⟩,
      ⟨high500, Gain.extend high500_ok, 14050⟩,
      ⟨high500, Gain.extend high500_ok, 14750⟩,
      ⟨high500, Gain.extend high500_ok, 15525⟩]⟩,
    ⟨⟨103,59,1870,3961,35,4572⟩, 127, 165,
      [⟨high600, Gain.extend high600_ok, 15525⟩]⟩]

private theorem run58x0_ok : Schedule 6400 35 58 0 4 4 run58x0 := sch_ok (by decide +kernel)

theorem closed58x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 58 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run58x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run58x5 : List Strip :=
   [⟨⟨4,59,3230,2081,40,4000⟩, 13, 150,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15900⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨14,59,2860,1968,40,4000⟩, 25, 138,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15000⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15775⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17775⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨26,59,2440,1845,40,4000⟩, 37, 126,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14750⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17575⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨38,59,2220,2040,40,4000⟩, 47, 125,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14450⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14625⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14975⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15650⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17025⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 20025⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨48,59,2050,2254,38,4211⟩, 54, 129,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14850⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15325⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 16175⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17800⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 21075⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨55,59,1950,2447,36,4445⟩, 60, 132,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15025⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 16550⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22075⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨61,59,1930,2700,35,4572⟩, 80, 134,
      [⟨lower43_59, Gain.extend lower43_59_ok, 15725⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 19500⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 22775⟩]⟩,
    ⟨⟨81,59,1930,3583,34,4706⟩, 106, 144,
      [⟨high500, Gain.extend high500_ok, 16075⟩,
      ⟨high500, Gain.extend high500_ok, 21150⟩,
      ⟨high500, Gain.extend high500_ok, 22775⟩]⟩,
    ⟨⟨107,59,1870,4103,31,5162⟩, 136, 160,
      [⟨high600, Gain.extend high600_ok, 18100⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩]

private theorem run58x5_ok : Schedule 8800 35 58 5 33 4 run58x5 := sch_ok (by decide +kernel)

theorem closed58x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 58 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run58x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run59x0 : List Strip :=
   [⟨⟨4,60,3290,2142,40,4000⟩, 9, 154,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14650⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨10,60,3070,2080,40,4000⟩, 16, 147,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14275⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨17,60,2810,1987,40,4000⟩, 23, 140,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14350⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨24,60,2570,1923,40,4000⟩, 32, 133,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14300⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨33,60,2350,1983,40,4000⟩, 41, 135,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13550⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14000⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14975⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨42,60,2190,2123,40,4000⟩, 48, 137,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13700⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14300⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15525⟩]⟩,
    ⟨⟨49,60,2070,2222,40,4000⟩, 54, 140,
      [⟨reserve35_59_68, reserve35_59_68_ok, 13550⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13675⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 13925⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 14375⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15250⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨55,60,1980,2387,38,4211⟩, 74, 142,
      [⟨lower43_59, Gain.extend lower43_59_ok, 14200⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 15525⟩]⟩,
    ⟨⟨75,60,1930,3180,37,4325⟩, 102, 151,
      [⟨high500, Gain.extend high500_ok, 14675⟩,
      ⟨high500, Gain.extend high500_ok, 15525⟩]⟩,
    ⟨⟨103,60,1910,4113,32,5000⟩, 126, 166,
      [⟨high600, Gain.extend high600_ok, 15525⟩]⟩]

private theorem run59x0_ok : Schedule 6400 35 59 0 4 4 run59x0 := sch_ok (by decide +kernel)

theorem closed59x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 59 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run59x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run59x5 : List Strip :=
   [⟨⟨4,60,3290,2142,40,4000⟩, 12, 151,
      [⟨reserve35_59_68, reserve35_59_68_ok, 16825⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨13,60,2960,2045,40,4000⟩, 21, 142,
      [⟨reserve35_59_68, reserve35_59_68_ok, 16750⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨22,60,2640,1945,40,4000⟩, 34, 129,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14800⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 15600⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 17525⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨35,60,2310,2008,40,4000⟩, 45, 126,
      [⟨reserve35_59_68, reserve35_59_68_ok, 14925⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 16075⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18675⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨46,60,2120,2243,38,4211⟩, 53, 130,
      [⟨reserve35_59_68, reserve35_59_68_ok, 15050⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 16175⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 18425⟩,
      ⟨reserve35_59_68, reserve35_59_68_ok, 22775⟩]⟩,
    ⟨⟨54,60,2000,2414,37,4325⟩, 59, 133,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15800⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 20275⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨60,60,1930,2613,35,4572⟩, 79, 135,
      [⟨lower43_59, Gain.extend lower43_59_ok, 17525⟩,
      ⟨lower43_59, Gain.extend lower43_59_ok, 22775⟩]⟩,
    ⟨⟨80,60,1930,3565,32,5000⟩, 106, 145,
      [⟨high500, Gain.extend high500_ok, 18000⟩,
      ⟨high500, Gain.extend high500_ok, 22775⟩]⟩,
    ⟨⟨107,60,1910,4148,31,5162⟩, 135, 162,
      [⟨high600, Gain.extend high600_ok, 19950⟩,
      ⟨high600, Gain.extend high600_ok, 22775⟩]⟩]

private theorem run59x5_ok : Schedule 8800 35 59 5 33 4 run59x5 := sch_ok (by decide +kernel)

theorem closed59x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 59 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run59x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))

/-- Conjunction of the preceding closed branches. Each proof is used directly,
    so the dependency report includes every quoted branch, both spatial ranges. -/
private theorem allClosed59 :
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 53 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 53 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 54 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 54 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 55 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 55 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 56 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 56 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 57 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 57 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 58 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 58 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 59 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 59 8800 35 → 5 ≤ s → s ≤ 33 → False) :=
  ⟨@closed53x0,
   @closed53x5,
   @closed54x0,
   @closed54x5,
   @closed55x0,
   @closed55x5,
   @closed56x0,
   @closed56x5,
   @closed57x0,
   @closed57x5,
   @closed58x0,
   @closed58x5,
   @closed59x0,
   @closed59x5⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
end
