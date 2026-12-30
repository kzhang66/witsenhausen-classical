/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWCP87Proof

public import WitsBenchmark.V14CP94Depot038
public import WitsBenchmark.V14NewRapidHighNextZones
public import WitsBenchmark.V14CP94Depot039


/- Source module: V14CP87Risk -/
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

theorem jump41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.38)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.1 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((38:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 38 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H anchor38j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor38j119 h119 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 124) with h|h124
  · have hm := H anchor38j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 130) with h|h130
  · have hm := H anchor38j124 h124 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 135) with h|h135
  · have hm := H anchor38j130 h130 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 140) with h|h140
  · have hm := H anchor38j135 h135 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 144) with h|h144
  · have hm := H anchor38j140 h140 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor38j144 h144 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.700 ≤ q := by norm_num [node] at h148;linarith only [h148]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 1.140 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.140+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.700 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump40 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.42)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.0 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((42:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 42 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 116) with h|h116
    · have hm := H anchor42j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor42j116 h116 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 122) with h|h122
  · have hm := H anchor42j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H anchor42j122 h122 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 129) with h|h129
  · have hm := H anchor42j125 h125 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 133) with h|h133
  · have hm := H anchor42j129 h129 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 137) with h|h137
  · have hm := H anchor42j133 h133 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 140) with h|h140
  · have hm := H anchor42j137 h137 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 143) with h|h143
  · have hm := H anchor42j140 h140 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H anchor42j143 h143 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor42j146 h146 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h4200 : ((4200:ℕ):ℝ)/1000 ≤ u-a := by
    have hq₀ : 3.700 ≤ q := by norm_num [node] at h148;linarith only [h148]
    by_contra! h
    push_cast at h
    have hl : 0 ≤ 0.5+(u-(a+q)) := by linarith only [hd,hq.2]
    have hu : 0 ≤ 0.5-(u-(a+q)) := by linarith only [h,hq₀]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.700 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,hsq,mul_nonneg hu hl]
  rcases le_total q (node 151) with h|h151
  · have hm := H anchor42j148 h148 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 152) with h|h152
  · have hm := H anchor42j151 h151 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.800 ≤ q := by norm_num [node] at h152;linarith only [h152]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.960 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.960+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.800 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump39 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.44)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    3.9 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((44:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 44 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H anchor44j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor44j119 h119 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 129) with h|h129
  · have hm := H anchor44j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 139) with h|h139
  · have hm := H anchor44j129 h129 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor44j139 h139 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 150) with h|h150
  · have hm := H anchor44j148 h148 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h4200 : ((4200:ℕ):ℝ)/1000 ≤ u-a := by
    have hq₀ : 3.750 ≤ q := by norm_num [node] at h150;linarith only [h150]
    by_contra! h
    push_cast at h
    have hl : 0 ≤ 0.5+(u-(a+q)) := by linarith only [hd,hq.2]
    have hu : 0 ≤ 0.5-(u-(a+q)) := by linarith only [h,hq₀]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.750 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,hsq,mul_nonneg hu hl]
  rcases le_total q (node 154) with h|h154
  · have hm := H anchor44j150 h150 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.850 ≤ q := by norm_num [node] at h154;linarith only [h154]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.820 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.820+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.850 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump41early (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.40)
    (hq : q ∈ Icc (2.775:ℝ) 3) :
    4.1 < u-a-Saving.Near.rate q*q := by
  have h111 : node 111 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((40:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 40 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  rw [Saving.Near.rate,if_pos hq.2]
  have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hq.2⟩
  rcases le_total q (node 112) with h|h112
  · have hm := H anchor40j111 h111 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 114) with h|h114
  · have hm := H anchor40j112 h112 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 117) with h|h117
  · have hm := H anchor40j114 h114 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h : q ≤ node 120 := by norm_num [node];exact hq.2
  · have hm := H anchor40j117 h117 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
end
end

/- Source module: V14CP94Depot048_T -/
@[expose] public section

/- V14NewRapidHighNextTest75 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_835_entry75row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=41) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  have hi := hn.indices.2.1
  by_cases h115 : i ≤ 115
  · exact smallCap (l:=101) (u:=115) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h150 : i ≤ 150
  · exact smallCap (l:=116) (u:=150) (K:=47) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h185 : i ≤ 185
  · exact smallCap (l:=151) (u:=185) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=186) (u:=209) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=210) (u:=229) (K:=18) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h259 : i ≤ 259
  · exact smallCap (l:=230) (u:=259) (K:=6) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact cap_end (a:=260) (by omega) hh (by decide) hn

theorem entry75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_entry75row48 hp hc hs (by omega) hh hn

private theorem p94_835_rear75row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h127 : i ≤ 127
  · exact smallCap (l:=106) (u:=127) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=128) (u:=175) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=176) (u:=208) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=209) (u:=225) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h235 : i ≤ 235
  · exact smallCap (l:=226) (u:=235) (K:=33) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h242 : i ≤ 242
  · exact smallCap (l:=236) (u:=242) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=243) (u:=247) (K:=24) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem rear75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_rear75row101 hp hc hs (by omega) hh hd hu hn

private theorem p94_835_center75row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h193 : i ≤ 193
  · exact discard (K:=48) (l:=133) (u:=193) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h223 : i ≤ 223
  · exact discard (K:=48) (l:=194) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact smallCap (l:=224) (u:=226) (K:=43) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem center75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_center75row123 hp hc hs (by omega) hh hd hu ht hk hn

private theorem p94_835_speed75row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 171) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h242 : i ≤ 242
  · exact discard (K:=48) (l:=232) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · exact discard (K:=48) (l:=243) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=48) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_speed75row172 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 172 ≤ j) (hh : j ≤ 176) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=80) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h247 : i ≤ 247
  · exact discard (K:=48) (l:=235) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=48) (l:=248) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_speed75row177 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 177 ≤ j) (hh : j ≤ 178) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=82) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h249 : i ≤ 249
  · exact discard (K:=48) (l:=236) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=48) (l:=250) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem speed75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 178) (hd : j+37 ≤ i) (hu : i-j < 76) (hg : 1000 ≤ spanGap i j) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h171 : j ≤ 171
  · exact p94_835_speed75row157 hp hc hs (by omega) h171 hd hu hg hk hn
  by_cases h176 : j ≤ 176
  · exact p94_835_speed75row172 hp hc hs (by omega) h176 hd hu hg hk hn
  exact p94_835_speed75row177 hp hc hs (by omega) hh hd hu hg hk hn

private theorem p94_835_raise1060row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 135) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=48) (l:=225) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=233) (u:=236) (K:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h238 : i ≤ 238
  · exact smallCap (l:=237) (u:=238) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=239) (u:=239) (K:=42) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_835_raise1060row136 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 136 ≤ j) (hh : j ≤ 140) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=48) (l:=228) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h239 : i ≤ 239
  · exact discard (K:=48) (l:=237) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact smallCap (l:=240) (u:=240) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_835_raise1060row141 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 141 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h238 : i ≤ 238
  · exact discard (K:=48) (l:=229) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h240 : i ≤ 240
  · exact discard (K:=48) (l:=239) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=48) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1060row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=73) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h241 : i ≤ 241
  · exact discard (K:=48) (l:=231) (u:=241) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact discard (K:=48) (l:=242) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=48) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1060row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=78) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=48) (l:=241) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem raise1060 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 170) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j) (ht : spanGap i j < 1060) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h135 : j ≤ 135
  · exact p94_835_raise1060row123 hp hc hs (by omega) h135 hd hu hg ht hk hn
  by_cases h140 : j ≤ 140
  · exact p94_835_raise1060row136 hp hc hs (by omega) h140 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_835_raise1060row141 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact p94_835_raise1060row150 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact p94_835_raise1060row165 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_835_raise1080row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 133) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=237) (u:=240) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=241) (u:=242) (K:=38) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_835_raise1080row134 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 134 ≤ j) (hh : j ≤ 136) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h241 : i ≤ 241
  · exact discard (K:=43) (l:=239) (u:=241) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact smallCap (l:=242) (u:=243) (K:=41) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_835_raise1080row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=43) (l:=240) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=43) (l:=243) (u:=243) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1080row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h243 : i ≤ 243
  · exact discard (K:=43) (l:=241) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=43) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1080row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h245 : i ≤ 245
  · exact discard (K:=43) (l:=242) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=43) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1080row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=43) (l:=244) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=43) (l:=248) (u:=248) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_835_raise1080row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 175) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=78) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=43) (l:=246) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem raise1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 175) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1060 ≤ spanGap i j) (ht : spanGap i j < 1080) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h133 : j ≤ 133
  · exact p94_835_raise1080row123 hp hc hs (by omega) h133 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact p94_835_raise1080row134 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_835_raise1080row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_835_raise1080row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_835_raise1080row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact p94_835_raise1080row155 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact p94_835_raise1080row165 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextExtra60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Early60 (s : Nat) := Range (Early s) 101 123
def Center60 (s : Nat) := Range (Check s 7000) 123 131

private theorem p94_836_cell60_101 : Range (Early 60) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell60_107 : Range (Early 60) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell60_113 : Range (Early 60) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell60_119 : Range (Early 60) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_60 : Early60 60 := (appendRange (appendRange p94_836_cell60_101 p94_836_cell60_107) (appendRange p94_836_cell60_113 p94_836_cell60_119))

private theorem p94_836_cell60_123 : Range (Check 60 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell60_129 : Range (Check 60 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_60 : Center60 60 := (appendRange p94_836_cell60_123 p94_836_cell60_129)

private theorem p94_836_cell61_101 : Range (Early 61) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell61_107 : Range (Early 61) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell61_113 : Range (Early 61) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell61_119 : Range (Early 61) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_61 : Early60 61 := (appendRange (appendRange p94_836_cell61_101 p94_836_cell61_107) (appendRange p94_836_cell61_113 p94_836_cell61_119))

private theorem p94_836_cell61_123 : Range (Check 61 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell61_129 : Range (Check 61 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_61 : Center60 61 := (appendRange p94_836_cell61_123 p94_836_cell61_129)

private theorem p94_836_cell62_101 : Range (Early 62) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell62_107 : Range (Early 62) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell62_113 : Range (Early 62) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell62_119 : Range (Early 62) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_62 : Early60 62 := (appendRange (appendRange p94_836_cell62_101 p94_836_cell62_107) (appendRange p94_836_cell62_113 p94_836_cell62_119))

private theorem p94_836_cell62_123 : Range (Check 62 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell62_129 : Range (Check 62 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_62 : Center60 62 := (appendRange p94_836_cell62_123 p94_836_cell62_129)

private theorem p94_836_cell63_101 : Range (Early 63) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell63_107 : Range (Early 63) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell63_113 : Range (Early 63) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell63_119 : Range (Early 63) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_63 : Early60 63 := (appendRange (appendRange p94_836_cell63_101 p94_836_cell63_107) (appendRange p94_836_cell63_113 p94_836_cell63_119))

private theorem p94_836_cell63_123 : Range (Check 63 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell63_129 : Range (Check 63 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_63 : Center60 63 := (appendRange p94_836_cell63_123 p94_836_cell63_129)

private theorem p94_836_cell64_101 : Range (Early 64) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell64_107 : Range (Early 64) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell64_113 : Range (Early 64) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell64_119 : Range (Early 64) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_64 : Early60 64 := (appendRange (appendRange p94_836_cell64_101 p94_836_cell64_107) (appendRange p94_836_cell64_113 p94_836_cell64_119))

private theorem p94_836_cell64_123 : Range (Check 64 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell64_129 : Range (Check 64 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_64 : Center60 64 := (appendRange p94_836_cell64_123 p94_836_cell64_129)

private theorem p94_836_cell65_101 : Range (Early 65) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell65_107 : Range (Early 65) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell65_113 : Range (Early 65) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell65_119 : Range (Early 65) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_65 : Early60 65 := (appendRange (appendRange p94_836_cell65_101 p94_836_cell65_107) (appendRange p94_836_cell65_113 p94_836_cell65_119))

private theorem p94_836_cell65_123 : Range (Check 65 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell65_129 : Range (Check 65 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_65 : Center60 65 := (appendRange p94_836_cell65_123 p94_836_cell65_129)

private theorem p94_836_cell66_101 : Range (Early 66) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell66_107 : Range (Early 66) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell66_113 : Range (Early 66) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell66_119 : Range (Early 66) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_66 : Early60 66 := (appendRange (appendRange p94_836_cell66_101 p94_836_cell66_107) (appendRange p94_836_cell66_113 p94_836_cell66_119))

private theorem p94_836_cell66_123 : Range (Check 66 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell66_129 : Range (Check 66 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_66 : Center60 66 := (appendRange p94_836_cell66_123 p94_836_cell66_129)

private theorem p94_836_cell67_101 : Range (Early 67) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell67_107 : Range (Early 67) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell67_113 : Range (Early 67) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell67_119 : Range (Early 67) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_67 : Early60 67 := (appendRange (appendRange p94_836_cell67_101 p94_836_cell67_107) (appendRange p94_836_cell67_113 p94_836_cell67_119))

private theorem p94_836_cell67_123 : Range (Check 67 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell67_129 : Range (Check 67 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_67 : Center60 67 := (appendRange p94_836_cell67_123 p94_836_cell67_129)

private theorem p94_836_cell68_101 : Range (Early 68) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell68_107 : Range (Early 68) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell68_113 : Range (Early 68) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell68_119 : Range (Early 68) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_68 : Early60 68 := (appendRange (appendRange p94_836_cell68_101 p94_836_cell68_107) (appendRange p94_836_cell68_113 p94_836_cell68_119))

private theorem p94_836_cell68_123 : Range (Check 68 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell68_129 : Range (Check 68 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_68 : Center60 68 := (appendRange p94_836_cell68_123 p94_836_cell68_129)

private theorem p94_836_cell69_101 : Range (Early 69) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell69_107 : Range (Early 69) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell69_113 : Range (Early 69) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_cell69_119 : Range (Early 69) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_836_passEarly60_69 : Early60 69 := (appendRange (appendRange p94_836_cell69_101 p94_836_cell69_107) (appendRange p94_836_cell69_113 p94_836_cell69_119))

private theorem p94_836_cell69_123 : Range (Check 69 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_836_cell69_129 : Range (Check 69 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_836_passCenter60_69 : Center60 69 := (appendRange p94_836_cell69_123 p94_836_cell69_129)

theorem spanEarly60_60 : Range Early60 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact p94_836_passEarly60_60
  by_cases h61 : s=61
  · subst s; exact p94_836_passEarly60_61
  by_cases h62 : s=62
  · subst s; exact p94_836_passEarly60_62
  by_cases h63 : s=63
  · subst s; exact p94_836_passEarly60_63
  by_cases h64 : s=64
  · subst s; exact p94_836_passEarly60_64
  by_cases h65 : s=65
  · subst s; exact p94_836_passEarly60_65
  by_cases h66 : s=66
  · subst s; exact p94_836_passEarly60_66
  by_cases h67 : s=67
  · subst s; exact p94_836_passEarly60_67
  by_cases h68 : s=68
  · subst s; exact p94_836_passEarly60_68
  have h : s=69 := by omega
  subst s; exact p94_836_passEarly60_69
theorem spanCenter60_60 : Range Center60 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact p94_836_passCenter60_60
  by_cases h61 : s=61
  · subst s; exact p94_836_passCenter60_61
  by_cases h62 : s=62
  · subst s; exact p94_836_passCenter60_62
  by_cases h63 : s=63
  · subst s; exact p94_836_passCenter60_63
  by_cases h64 : s=64
  · subst s; exact p94_836_passCenter60_64
  by_cases h65 : s=65
  · subst s; exact p94_836_passCenter60_65
  by_cases h66 : s=66
  · subst s; exact p94_836_passCenter60_66
  by_cases h67 : s=67
  · subst s; exact p94_836_passCenter60_67
  by_cases h68 : s=68
  · subst s; exact p94_836_passCenter60_68
  have h : s=69 := by omega
  subst s; exact p94_836_passCenter60_69
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- V14NewRapidHighNextExtra70 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_837_cell70_101 : Range (Early 70) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell70_107 : Range (Early 70) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell70_113 : Range (Early 70) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell70_119 : Range (Early 70) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_70 : Early60 70 := (appendRange (appendRange p94_837_cell70_101 p94_837_cell70_107) (appendRange p94_837_cell70_113 p94_837_cell70_119))

private theorem p94_837_cell70_123 : Range (Check 70 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell70_129 : Range (Check 70 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_70 : Center60 70 := (appendRange p94_837_cell70_123 p94_837_cell70_129)

private theorem p94_837_cell71_101 : Range (Early 71) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell71_107 : Range (Early 71) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell71_113 : Range (Early 71) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell71_119 : Range (Early 71) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_71 : Early60 71 := (appendRange (appendRange p94_837_cell71_101 p94_837_cell71_107) (appendRange p94_837_cell71_113 p94_837_cell71_119))

private theorem p94_837_cell71_123 : Range (Check 71 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell71_129 : Range (Check 71 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_71 : Center60 71 := (appendRange p94_837_cell71_123 p94_837_cell71_129)

private theorem p94_837_cell72_101 : Range (Early 72) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell72_107 : Range (Early 72) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell72_113 : Range (Early 72) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell72_119 : Range (Early 72) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_72 : Early60 72 := (appendRange (appendRange p94_837_cell72_101 p94_837_cell72_107) (appendRange p94_837_cell72_113 p94_837_cell72_119))

private theorem p94_837_cell72_123 : Range (Check 72 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell72_129 : Range (Check 72 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_72 : Center60 72 := (appendRange p94_837_cell72_123 p94_837_cell72_129)

private theorem p94_837_cell73_101 : Range (Early 73) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell73_107 : Range (Early 73) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell73_113 : Range (Early 73) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell73_119 : Range (Early 73) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_73 : Early60 73 := (appendRange (appendRange p94_837_cell73_101 p94_837_cell73_107) (appendRange p94_837_cell73_113 p94_837_cell73_119))

private theorem p94_837_cell73_123 : Range (Check 73 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell73_129 : Range (Check 73 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_73 : Center60 73 := (appendRange p94_837_cell73_123 p94_837_cell73_129)

private theorem p94_837_cell74_101 : Range (Early 74) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell74_107 : Range (Early 74) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell74_113 : Range (Early 74) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell74_119 : Range (Early 74) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_74 : Early60 74 := (appendRange (appendRange p94_837_cell74_101 p94_837_cell74_107) (appendRange p94_837_cell74_113 p94_837_cell74_119))

private theorem p94_837_cell74_123 : Range (Check 74 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell74_129 : Range (Check 74 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_74 : Center60 74 := (appendRange p94_837_cell74_123 p94_837_cell74_129)

private theorem p94_837_cell75_101 : Range (Early 75) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell75_107 : Range (Early 75) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell75_113 : Range (Early 75) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell75_119 : Range (Early 75) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_75 : Early60 75 := (appendRange (appendRange p94_837_cell75_101 p94_837_cell75_107) (appendRange p94_837_cell75_113 p94_837_cell75_119))

private theorem p94_837_cell75_123 : Range (Check 75 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell75_129 : Range (Check 75 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_75 : Center60 75 := (appendRange p94_837_cell75_123 p94_837_cell75_129)

private theorem p94_837_cell76_101 : Range (Early 76) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell76_107 : Range (Early 76) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell76_113 : Range (Early 76) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell76_119 : Range (Early 76) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_76 : Early60 76 := (appendRange (appendRange p94_837_cell76_101 p94_837_cell76_107) (appendRange p94_837_cell76_113 p94_837_cell76_119))

private theorem p94_837_cell76_123 : Range (Check 76 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell76_129 : Range (Check 76 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_76 : Center60 76 := (appendRange p94_837_cell76_123 p94_837_cell76_129)

private theorem p94_837_cell77_101 : Range (Early 77) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell77_107 : Range (Early 77) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell77_113 : Range (Early 77) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell77_119 : Range (Early 77) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_77 : Early60 77 := (appendRange (appendRange p94_837_cell77_101 p94_837_cell77_107) (appendRange p94_837_cell77_113 p94_837_cell77_119))

private theorem p94_837_cell77_123 : Range (Check 77 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell77_129 : Range (Check 77 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_77 : Center60 77 := (appendRange p94_837_cell77_123 p94_837_cell77_129)

private theorem p94_837_cell78_101 : Range (Early 78) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell78_107 : Range (Early 78) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell78_113 : Range (Early 78) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell78_119 : Range (Early 78) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_78 : Early60 78 := (appendRange (appendRange p94_837_cell78_101 p94_837_cell78_107) (appendRange p94_837_cell78_113 p94_837_cell78_119))

private theorem p94_837_cell78_123 : Range (Check 78 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell78_129 : Range (Check 78 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_78 : Center60 78 := (appendRange p94_837_cell78_123 p94_837_cell78_129)

private theorem p94_837_cell79_101 : Range (Early 79) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell79_107 : Range (Early 79) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell79_113 : Range (Early 79) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_cell79_119 : Range (Early 79) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_837_passEarly60_79 : Early60 79 := (appendRange (appendRange p94_837_cell79_101 p94_837_cell79_107) (appendRange p94_837_cell79_113 p94_837_cell79_119))

private theorem p94_837_cell79_123 : Range (Check 79 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_837_cell79_129 : Range (Check 79 7000) 129 131 := BW.Ray.check (by decide +kernel)
private theorem p94_837_passCenter60_79 : Center60 79 := (appendRange p94_837_cell79_123 p94_837_cell79_129)

theorem spanEarly60_70 : Range Early60 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact p94_837_passEarly60_70
  by_cases h71 : s=71
  · subst s; exact p94_837_passEarly60_71
  by_cases h72 : s=72
  · subst s; exact p94_837_passEarly60_72
  by_cases h73 : s=73
  · subst s; exact p94_837_passEarly60_73
  by_cases h74 : s=74
  · subst s; exact p94_837_passEarly60_74
  by_cases h75 : s=75
  · subst s; exact p94_837_passEarly60_75
  by_cases h76 : s=76
  · subst s; exact p94_837_passEarly60_76
  by_cases h77 : s=77
  · subst s; exact p94_837_passEarly60_77
  by_cases h78 : s=78
  · subst s; exact p94_837_passEarly60_78
  have h : s=79 := by omega
  subst s; exact p94_837_passEarly60_79
theorem joinEarly60 : Range Early60 60 80 := appendRange spanEarly60_60 spanEarly60_70
theorem spanCenter60_70 : Range Center60 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact p94_837_passCenter60_70
  by_cases h71 : s=71
  · subst s; exact p94_837_passCenter60_71
  by_cases h72 : s=72
  · subst s; exact p94_837_passCenter60_72
  by_cases h73 : s=73
  · subst s; exact p94_837_passCenter60_73
  by_cases h74 : s=74
  · subst s; exact p94_837_passCenter60_74
  by_cases h75 : s=75
  · subst s; exact p94_837_passCenter60_75
  by_cases h76 : s=76
  · subst s; exact p94_837_passCenter60_76
  by_cases h77 : s=77
  · subst s; exact p94_837_passCenter60_77
  by_cases h78 : s=78
  · subst s; exact p94_837_passCenter60_78
  have h : s=79 := by omega
  subst s; exact p94_837_passCenter60_79
theorem joinCenter60 : Range Center60 60 80 := appendRange spanCenter60_60 spanCenter60_70
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- V14NewRapidHighNextExtraFee -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_838_charge60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := joinEarly60 s hs hu j (by omega) (by omega)
  by_cases h115 : i ≤ 115
  · exact Toll.exclude_all_late_early (z:=51) (l:=101) (u:=115) (B:=4) (d:=20) (g:=382)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late_early (z:=51) (l:=116) (u:=126) (B:=2) (d:=5) (g:=457)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem fee60_low (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  exact p94_838_charge60row101 hp hc hs hu (by omega) hh hn

private theorem p94_838_charge60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 123 ≤ j) (hh : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := joinCenter60 s hs hu j (by omega) (by omega)
  by_cases h122 : i ≤ 122
  · exact Toll.exclude_all_late (z:=58) (l:=101) (u:=122) (B:=4) (d:=28) (g:=374)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=58) (l:=123) (u:=139) (B:=1) (d:=6) (g:=484)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem fee60_mid (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 123 ≤ j) (hh : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_838_charge60row123 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextMid60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_839_low60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h113 : i ≤ 113
  · exact smallCap (l:=106) (u:=113) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h148 : i ≤ 148
  · exact smallCap (l:=114) (u:=148) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h183 : i ≤ 183
  · exact smallCap (l:=149) (u:=183) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h203 : i ≤ 203
  · exact smallCap (l:=184) (u:=203) (K:=51) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h213 : i ≤ 213
  · exact smallCap (l:=204) (u:=213) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h219 : i ≤ 219
  · exact smallCap (l:=214) (u:=219) (K:=39) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=220) (u:=222) (K:=36) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem low60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_low60row101 hp hc hs (by omega) hh hd hu hn

private theorem p94_839_mid60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=133) (u:=175) (K:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h202 : i ≤ 202
  · exact smallCap (l:=176) (u:=202) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=203) (u:=216) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=217) (u:=223) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem mid60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_mid60row123 hp hc hs (by omega) hh hd hu hn

private theorem p94_839_begin60row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100) (_hd : j+1 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=36) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  have hi := hn.indices.2.1
  by_cases h105 : i ≤ 105
  · exact smallCap (l:=101) (u:=105) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h125 : i ≤ 125
  · exact smallCap (l:=106) (u:=125) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h155 : i ≤ 155
  · exact smallCap (l:=126) (u:=155) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h182 : i ≤ 182
  · exact smallCap (l:=156) (u:=182) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=183) (u:=200) (K:=31) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem begin60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100) (hd : j+1 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_begin60row48 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHigh451Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High451
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_845_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High451
end

/- V14NewRapidHigh451 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_846_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high451 : Quote := ⟨45,79,40,1106804644422573056,553129554015075656,776,355,86,95820495652119838720⟩
theorem high451_ok : Good high451 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_846_use_entries (q:=high451) (h:=730) (by decide +kernel) Acc.High451.trialOK_here Acc.High451.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh452Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High452
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_852_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High452
end

/- V14NewRapidHigh452 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_853_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high452 : Quote := ⟨45,104,40,1222096794883257856,707864850087248839,798,362,90,114145802919501070336⟩
theorem high452_ok : Good high452 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_853_use_entries (q:=high452) (h:=750) (by decide +kernel) Acc.High452.trialOK_here Acc.High452.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighNextCharge60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_854_charge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := zone0 s hs hu j (by omega) (by omega)
  by_cases h108 : i ≤ 108
  · exact Toll.exclude_all_late (z:=60) (l:=101) (u:=108) (B:=8) (d:=57) (g:=345)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h127 : i ≤ 127
  · exact Toll.exclude_all_late (z:=60) (l:=109) (u:=127) (B:=4) (d:=49) (g:=385)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h150 : i ≤ 150
  · exact Toll.exclude_all_late (z:=60) (l:=128) (u:=150) (B:=4) (d:=30) (g:=480)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=60) (l:=151) (u:=168) (B:=2) (d:=7) (g:=595)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem fee60_first (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_854_charge60row131 hp hc hs hu (by omega) hh hn

private theorem p94_854_charge60row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 169)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h131 : i ≤ 131
  · exact Toll.exclude_all_late (z:=68) (l:=101) (u:=131) (B:=2) (d:=67) (g:=335)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h175 : i ≤ 175
  · exact Toll.exclude_all_late (z:=68) (l:=132) (u:=175) (B:=1) (d:=36) (g:=490)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h201 : i ≤ 201
  · exact Toll.exclude_all_late (z:=68) (l:=176) (u:=201) (B:=1) (d:=0) (g:=702)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h209 : i ≤ 209
  · exact Toll.exclude_all_late (z:=68) (l:=202) (u:=209) (B:=1) (d:=0) (g:=806)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h212 : i ≤ 212
  · exact Toll.exclude_all_late (z:=68) (l:=210) (u:=212) (B:=1) (d:=0) (g:=838)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=68) (l:=213) (u:=213) (B:=1) (d:=0) (g:=850)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

private theorem p94_854_charge60row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 170 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h130 : i ≤ 130
  · exact Toll.exclude_all_late (z:=71) (l:=101) (u:=130) (B:=2) (d:=76) (g:=326)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h177 : i ≤ 177
  · exact Toll.exclude_all_late (z:=71) (l:=131) (u:=177) (B:=1) (d:=46) (g:=476)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h205 : i ≤ 205
  · exact Toll.exclude_all_late (z:=71) (l:=178) (u:=205) (B:=1) (d:=0) (g:=710)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h213 : i ≤ 213
  · exact Toll.exclude_all_late (z:=71) (l:=206) (u:=213) (B:=1) (d:=0) (g:=822)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=71) (l:=214) (u:=215) (B:=1) (d:=0) (g:=854)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem fee60_second (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_cases h169 : j ≤ 169
  · exact p94_854_charge60row160 hp hc hs hu (by omega) h169 hn
  exact p94_854_charge60row170 hp hc hs hu (by omega) hh hn

private theorem p94_854_charge60row179 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=72) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone2 s hs hu j (by omega) (by omega)
  by_cases h145 : i ≤ 145
  · exact Toll.exclude_all_late (z:=74) (l:=101) (u:=145) (B:=1) (d:=98) (g:=304)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h194 : i ≤ 194
  · exact Toll.exclude_all_late (z:=74) (l:=146) (u:=194) (B:=1) (d:=53) (g:=529)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h217 : i ≤ 217
  · exact Toll.exclude_all_late (z:=74) (l:=195) (u:=217) (B:=1) (d:=4) (g:=774)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=74) (l:=218) (u:=220) (B:=1) (d:=0) (g:=870)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem fee60_last (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  exact p94_854_charge60row179 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
end

/- Source module: V14CP94Depot049_T -/
@[expose] public section

/- V14NewRapidHighNextBarrier60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_855_ridge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 152) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=141) (u:=175) (K:=81) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=176) (u:=195) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=196) (u:=204) (K:=76) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=205) (u:=208) (K:=74) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=209) (u:=209) (K:=73) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=210) (u:=210) (K:=73) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_855_ridge60row153 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 153 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h192 : i ≤ 192
  · exact smallCap (l:=163) (u:=192) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h206 : i ≤ 206
  · exact smallCap (l:=193) (u:=206) (K:=84) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=207) (u:=211) (K:=81) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem ridge60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 159) (hd : j+10 ≤ i) (hu : i-j < 79) (ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h152 : j ≤ 152
  · exact p94_855_ridge60row131 hp hc hs (by omega) h152 hd hu ht hn
  exact p94_855_ridge60row153 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextFloor60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
theorem cap60 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : K ≤ k)
    (h₁ : 5100^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 179 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 179 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5100 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
  have ht := zone2 s hs hu j hj ((Calc.Ray.restrict hp hc hn).trans_le hb)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (full_bill hp (by omega) hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]


theorem large60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hj : 131 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) :
    900 ≤ spanGap i j ∧ j+10 ≤ i ∧ j ≤ 200 ∧ k < 105 ∧
      28275 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 35000 := by
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hg : 900 ≤ spanGap i j := by
    rcases le_or_gt 179 j with hh|hh
    · exact fee60_last hp hc hs hu hh (by omega) hn
    rcases le_or_gt 160 j with ht|ht
    · exact fee60_second hp hc hs hu ht (by omega) hn
    by_contra! hx
    have hd := fee60_first hp hc hs hu hj (by omega) hn
    exact Tight.Window.ridge60 hp hc hs hj (by omega) hd (by unfold spanGap at hx; omega) hx hn
  have hd : j+10 ≤ i := by unfold spanGap at hg; omega
  have hk : k < 105 := by
    by_contra! hk
    have h : i-j ≤ 0 := cap60 hp hc hs hu hk (by decide) hn
    omega
  unfold Gain.Rapid.radius
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextRisk60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_857_band65_10 :
    Gain.Rapid.Band high451 65 28275 35000 250 1250 4230 := by decide +kernel
private theorem p94_857_band65_51 :
    Gain.Rapid.Band high451 65 28275 35000 1275 1950 3376 := by decide +kernel
private theorem p94_857_band80_10 :
    Gain.Rapid.Band high452 80 28275 35000 250 1475 4880 := by decide +kernel
private theorem p94_857_band80_60 :
    Gain.Rapid.Band high452 80 28275 35000 1500 1675 3839 := by decide +kernel

theorem risk60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  obtain ⟨_,hj,_,_,hd,hd',_⟩ := retained hp hc hn (by omega) hk
  obtain ⟨hg,hl,hh,ht,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hi : i ≤ 416 := by omega
  rcases le_or_gt 80 k with he|he
  · have h₁ := hd' he
    by_cases h : i ≤ j+59
    · exact Gain.Rapid.exclude hp high452_ok p94_857_band80_10 hg (by omega) hi hr hR
        (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    exact Gain.Rapid.exclude hp high452_ok p94_857_band80_60 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) he
      (show k ≤ 104 by omega) (by simp) hn
  by_cases h : i ≤ j+50
  · exact Gain.Rapid.exclude hp high451_ok p94_857_band65_10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  exact Gain.Rapid.exclude hp high451_ok p94_857_band65_51 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def p94_858_offset60_58cut451 : Gain.Quote := {high451 with k := 64}
private theorem p94_858_offset60_58cut451_ok : Gain.Good p94_858_offset60_58cut451 := limit_quote high451_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone10 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 250 950 3789 := by decide +kernel
private theorem p94_858_offset60_58zone39 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 975 1475 3173 := by decide +kernel
private theorem p94_858_offset60_58zone60 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1500 1800 2802 := by decide +kernel
private theorem p94_858_offset60_58zone73 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1825 1950 2601 := by decide +kernel
private theorem p94_858_offset60_58zone79 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1975 2025 2514 := by decide +kernel
private theorem p94_858_offset60_58zone82 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 2050 2075 2473 := by decide +kernel
private def p94_858_offset60_58cut51 : Gain.Quote := {high51 with k := 64}
private theorem p94_858_offset60_58cut51_ok : Gain.Good p94_858_offset60_58cut51 := limit_quote high51_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone84 : Gain.Rapid.Band p94_858_offset60_58cut51 58 28275 35000 2100 2675 2446 := by decide +kernel
private def p94_858_offset60_58cut50 : Gain.Quote := {high50 with k := 64}
private theorem p94_858_offset60_58cut50_ok : Gain.Good p94_858_offset60_58cut50 := limit_quote high50_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone108 : Gain.Rapid.Band p94_858_offset60_58cut50 58 28275 35000 2700 3375 2152 := by decide +kernel

theorem offset60_58 (hp : p.σ=5) (hk : 58 ≤ k) (hu : k < 65)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 900 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 135)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h38 : i-j ≤ 38
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone39 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone60 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone73 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone79 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone82 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hg : 1000 ≤ spanGap i j := corner (d:=84) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut51_ok p94_858_offset60_58zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := corner (d:=108) (t:=161) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_858_offset60_58cut50_ok p94_858_offset60_58zone108 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 64 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextBelow58 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem front60 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : 40 ≤ k)
    (hn : Necessary p false s i j k m L β ξ c y w) : 131 ≤ j := by
  by_contra! hj
  have hr := risk_max s j
  have hv := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hd : i-j < 101 := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    have h₁ : 101 ≤ base i j := by unfold base; omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    omega
  have hl : 101 ≤ j := by
    by_contra! hh
    have hi := hn.indices.2.1
    exact Tight.Window.begin60 hp hc hs hn.indices.2.2.2.1 (by omega) (by omega) hd hn
  rcases le_or_gt 123 j with hh|hh
  · exact Tight.Window.mid60 hp hc hs hh (by omega)
      (fee60_mid hp hc hs hu hh (by omega) hn) hd hn
  exact Tight.Window.low60 hp hc hs hl (by omega)
    (fee60_low hp hc hs hu hl (by omega) hn) hd hn

theorem below58 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hn : Necessary p false s i j k m L β ξ c y w) : k < 58 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  have hl := risk60 hp hc hs hn
  have hj := front60 hp hc hs hu (by omega) hn
  obtain ⟨hg,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hd' : i-j ≤ 135 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_58 hp hk hl hr hR (by omega) hg (by omega) hd' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextMid61 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_860_rise960row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 141) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h216 : i ≤ 216
  · exact discard (K:=58) (l:=207) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=217) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h219 : i ≤ 219
  · exact discard (K:=58) (l:=219) (u:=219) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact smallCap (l:=220) (u:=220) (K:=57) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_860_rise960row142 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 142 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=209) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h221 : i ≤ 221
  · exact discard (K:=58) (l:=219) (u:=221) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=58) (l:=222) (u:=222) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise960row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 175) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h222 : i ≤ 222
  · exact discard (K:=58) (l:=212) (u:=222) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=58) (l:=223) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h226 : i ≤ 226
  · exact discard (K:=58) (l:=226) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=58) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise960row176 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 176 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=58) (l:=216) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=58) (l:=229) (u:=232) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem rise960 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 900 ≤ spanGap i j) (ht : spanGap i j < 960) (hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h141 : j ≤ 141
  · exact p94_860_rise960row131 hp hc hs (by omega) h141 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_860_rise960row142 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h175 : j ≤ 175
  · exact p94_860_rise960row155 hp hc hs (by omega) h175 hd hu hg ht hk hn
  exact p94_860_rise960row176 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_860_rise980row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 138) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h221 : i ≤ 221
  · exact smallCap (l:=219) (u:=221) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=222) (u:=222) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=223) (u:=223) (K:=53) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_860_rise980row139 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 139 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h223 : i ≤ 223
  · exact discard (K:=55) (l:=220) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=55) (l:=224) (u:=224) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise980row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact discard (K:=55) (l:=222) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=55) (l:=226) (u:=226) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise980row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=55) (l:=224) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h228 : i ≤ 228
  · exact discard (K:=55) (l:=228) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=55) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise980row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 189) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h231 : i ≤ 231
  · exact discard (K:=55) (l:=227) (u:=231) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact discard (K:=55) (l:=232) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=55) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise980row190 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 190 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=55) (l:=231) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem rise980 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 960 ≤ spanGap i j) (ht : spanGap i j < 980) (hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : j ≤ 138
  · exact p94_860_rise980row131 hp hc hs (by omega) h138 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_860_rise980row139 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_860_rise980row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_860_rise980row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h189 : j ≤ 189
  · exact p94_860_rise980row170 hp hc hs (by omega) h189 hd hu hg ht hk hn
  exact p94_860_rise980row190 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_860_rise1000row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=223) (u:=225) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=226) (u:=226) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_860_rise1000row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 136) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=224) (u:=226) (K:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=227) (u:=227) (K:=49) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_860_rise1000row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact discard (K:=51) (l:=224) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=51) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=228) (u:=228) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 149) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=51) (l:=226) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=51) (l:=227) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=51) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 184) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=51) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h235 : i ≤ 235
  · exact discard (K:=51) (l:=235) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_860_rise1000row185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h239 : i ≤ 239
  · exact discard (K:=51) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=51) (l:=240) (u:=240) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem rise1000 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 980 ≤ spanGap i j) (ht : spanGap i j < 1000) (hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h134 : j ≤ 134
  · exact p94_860_rise1000row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact p94_860_rise1000row135 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_860_rise1000row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_860_rise1000row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_860_rise1000row145 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_860_rise1000row150 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_860_rise1000row160 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h184 : j ≤ 184
  · exact p94_860_rise1000row170 hp hc hs (by omega) h184 hd hu hg ht hk hn
  exact p94_860_rise1000row185 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHigh980Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High980
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_866_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High980
end

/- V14NewRapidHigh980 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_867_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high980 : Quote := ⟨48,57,40,876220343501203712,364613080450569018,734,349,78,82473464912770514944⟩
theorem high980_ok : Good high980 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_867_use_entries (q:=high980) (h:=690) (by decide +kernel) Acc.High980.trialOK_here Acc.High980.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh981Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High981
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_873_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High981
end

/- V14NewRapidHigh981 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_874_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high981 : Quote := ⟨49,54,40,876220343501203712,309842887970644909,731,339,78,64230399056680034304⟩
theorem high981_ok : Good high981 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_874_use_entries (q:=high981) (h:=690) (by decide +kernel) Acc.High981.trialOK_here Acc.High981.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh982Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High982
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_880_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High982
end

/- V14NewRapidHigh982 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_881_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high982 : Quote := ⟨50,49,35,991512493961888384,303917390204300530,704,357,72,100733317519483305984⟩
theorem high982_ok : Good high982 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_881_use_entries (q:=high982) (h:=660) (by decide +kernel) Acc.High982.trialOK_here Acc.High982.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end
end

/- Source module: V14CP94Depot051 -/
@[expose] public section

/- V14NewRapidHighNextVal71 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def p94_887_cross75_37cut541 : Gain.Quote := {high541 with k := 38}
private theorem p94_887_cross75_37cut541_ok : Gain.Good p94_887_cross75_37cut541 := limit_quote high541_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone76 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 1900 2325 1756 := by decide +kernel
private theorem p94_887_cross75_37zone94 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2350 2575 1559 := by decide +kernel
private theorem p94_887_cross75_37zone104 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2600 2700 1464 := by decide +kernel
private theorem p94_887_cross75_37zone109 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2725 2750 1420 := by decide +kernel
private theorem p94_887_cross75_37zone111 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2775 2775 1403 := by decide +kernel
private theorem p94_887_cross75_37zone112 : Gain.Rapid.Band high558 37 31825 35000 2800 2950 1395 := by decide +kernel
private theorem p94_887_cross75_37zone119 : Gain.Rapid.Band high573 37 31825 35000 2975 3175 1338 := by decide +kernel
private theorem p94_887_cross75_37zone128 : Gain.Rapid.Band high573 37 31825 35000 3200 3250 1272 := by decide +kernel
private theorem p94_887_cross75_37zone131 : Gain.Rapid.Band high573 37 31825 35000 3275 3300 1251 := by decide +kernel
private theorem p94_887_cross75_37zone133 : Gain.Rapid.Band high573 37 31825 35000 3325 3325 1237 := by decide +kernel
private def p94_887_cross75_37cut640 : Gain.Quote := {high640 with k := 38}
private theorem p94_887_cross75_37cut640_ok : Gain.Good p94_887_cross75_37cut640 := limit_quote high640_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone134 : Gain.Rapid.Band p94_887_cross75_37cut640 37 31825 35000 3350 3450 1230 := by decide +kernel
private def p94_887_cross75_37cut650 : Gain.Quote := {high650 with k := 38}
private theorem p94_887_cross75_37cut650_ok : Gain.Good p94_887_cross75_37cut650 := limit_quote high650_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone139 : Gain.Rapid.Band p94_887_cross75_37cut650 37 31825 35000 3475 3775 1197 := by decide +kernel
private theorem p94_887_cross75_37zone152 : Gain.Rapid.Band p94_887_cross75_37cut650 37 31825 35000 3800 3925 1119 := by decide +kernel
private theorem p94_887_cross75_37zone158 : Gain.Rapid.Band high733 37 31825 35000 3950 4075 1086 := by decide +kernel

theorem cross75_37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 163)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h103 : i-j ≤ 103
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone94 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h108 : i-j ≤ 108
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone104 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone109 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h111 : i-j ≤ 111
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h118 : i-j ≤ 118
  · have hg : 1100 ≤ spanGap i j := corner (d:=112) (t:=136) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high558_ok p94_887_cross75_37zone112 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h127 : i-j ≤ 127
  · have hg : 1140 ≤ spanGap i j := corner (d:=119) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone119 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1140 ≤ spanGap i j := corner (d:=128) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone128 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hg : 1140 ≤ spanGap i j := corner (d:=131) (t:=152) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1140 ≤ spanGap i j := corner (d:=133) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h138 : i-j ≤ 138
  · have hg : 1280 ≤ spanGap i j := corner (d:=134) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut640_ok p94_887_cross75_37zone134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h151 : i-j ≤ 151
  · have hg : 1300 ≤ spanGap i j := corner (d:=139) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut650_ok p94_887_cross75_37zone139 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h157 : i-j ≤ 157
  · have hg : 1300 ≤ spanGap i j := corner (d:=152) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut650_ok p94_887_cross75_37zone152 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=158) (t:=175) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high733_ok p94_887_cross75_37zone158 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private def p94_887_cross75_39cut541 : Gain.Quote := {high541 with k := 40}
private theorem p94_887_cross75_39cut541_ok : Gain.Good p94_887_cross75_39cut541 := limit_quote high541_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone76 : Gain.Rapid.Band p94_887_cross75_39cut541 39 31825 35000 1900 2525 1823 := by decide +kernel
private theorem p94_887_cross75_39zone102 : Gain.Rapid.Band p94_887_cross75_39cut541 39 31825 35000 2550 2875 1543 := by decide +kernel
private def p94_887_cross75_39cut560 : Gain.Quote := {high560 with k := 40}
private theorem p94_887_cross75_39cut560_ok : Gain.Good p94_887_cross75_39cut560 := limit_quote high560_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone116 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 2900 3150 1420 := by decide +kernel
private theorem p94_887_cross75_39zone127 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 3175 3250 1334 := by decide +kernel
private theorem p94_887_cross75_39zone131 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 3275 3300 1305 := by decide +kernel
private def p94_887_cross75_39cut640 : Gain.Quote := {high640 with k := 40}
private theorem p94_887_cross75_39cut640_ok : Gain.Good p94_887_cross75_39cut640 := limit_quote high640_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone133 : Gain.Rapid.Band p94_887_cross75_39cut640 39 31825 35000 3325 3675 1291 := by decide +kernel
private def p94_887_cross75_39cut650 : Gain.Quote := {high650 with k := 40}
private theorem p94_887_cross75_39cut650_ok : Gain.Good p94_887_cross75_39cut650 := limit_quote high650_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone148 : Gain.Rapid.Band p94_887_cross75_39cut650 39 31825 35000 3700 4025 1193 := by decide +kernel

theorem cross75_39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 41)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 161)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h101 : i-j ≤ 101
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut541_ok p94_887_cross75_39zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut541_ok p94_887_cross75_39zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h126 : i-j ≤ 126
  · have hg : 1120 ≤ spanGap i j := corner (d:=116) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone116 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1120 ≤ spanGap i j := corner (d:=127) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone127 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hg : 1120 ≤ spanGap i j := corner (d:=131) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1280 ≤ spanGap i j := corner (d:=133) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut640_ok p94_887_cross75_39zone133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  have hg : 1300 ≤ spanGap i j := corner (d:=148) (t:=169) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_887_cross75_39cut650_ok p94_887_cross75_39zone148 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 40 by omega) (by simp) hn

private def p94_887_cross75_41cut548 : Gain.Quote := {high548 with k := 42}
private theorem p94_887_cross75_41cut548_ok : Gain.Good p94_887_cross75_41cut548 := limit_quote high548_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone76 : Gain.Rapid.Band p94_887_cross75_41cut548 41 31825 35000 1900 2550 1890 := by decide +kernel
private theorem p94_887_cross75_41zone103 : Gain.Rapid.Band p94_887_cross75_41cut548 41 31825 35000 2575 2850 1595 := by decide +kernel
private def p94_887_cross75_41cut550 : Gain.Quote := {high550 with k := 42}
private theorem p94_887_cross75_41cut550_ok : Gain.Good p94_887_cross75_41cut550 := limit_quote high550_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone115 : Gain.Rapid.Band p94_887_cross75_41cut550 41 31825 35000 2875 3075 1486 := by decide +kernel
private def p94_887_cross75_41cut600 : Gain.Quote := {high600 with k := 42}
private theorem p94_887_cross75_41cut600_ok : Gain.Good p94_887_cross75_41cut600 := limit_quote high600_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone124 : Gain.Rapid.Band p94_887_cross75_41cut600 41 31825 35000 3100 3275 1413 := by decide +kernel
private def p94_887_cross75_41cut640 : Gain.Quote := {high640 with k := 42}
private theorem p94_887_cross75_41cut640_ok : Gain.Good p94_887_cross75_41cut640 := limit_quote high640_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone132 : Gain.Rapid.Band p94_887_cross75_41cut640 41 31825 35000 3300 3900 1352 := by decide +kernel
private theorem p94_887_cross75_41zone157 : Gain.Rapid.Band p94_887_cross75_41cut640 41 31825 35000 3925 3950 1190 := by decide +kernel

theorem cross75_41 (hp : p.σ=5) (hk : 41 ≤ k) (hu : k < 43)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 158)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h102 : i-j ≤ 102
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut548_ok p94_887_cross75_41zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut548_ok p94_887_cross75_41zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1100 ≤ spanGap i j := corner (d:=115) (t:=144) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut550_ok p94_887_cross75_41zone115 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1200 ≤ spanGap i j := corner (d:=124) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut600_ok p94_887_cross75_41zone124 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h156 : i-j ≤ 156
  · have hg : 1280 ≤ spanGap i j := corner (d:=132) (t:=158) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut640_ok p94_887_cross75_41zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=157) (t:=179) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_887_cross75_41cut640_ok p94_887_cross75_41zone157 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 42 by omega) (by simp) hn

private theorem p94_887_cross75_36zone76 : Gain.Rapid.Band high556 36 31825 35000 1900 2500 1687 := by decide +kernel
private theorem p94_887_cross75_36zone101 : Gain.Rapid.Band high556 36 31825 35000 2525 2825 1428 := by decide +kernel
private theorem p94_887_cross75_36zone114 : Gain.Rapid.Band high556 36 31825 35000 2850 2975 1319 := by decide +kernel
private def p94_887_cross75_36cut573 : Gain.Quote := {high573 with k := 36}
private theorem p94_887_cross75_36cut573_ok : Gain.Good p94_887_cross75_36cut573 := limit_quote high573_ok (k:=36) (by decide)
private theorem p94_887_cross75_36zone120 : Gain.Rapid.Band p94_887_cross75_36cut573 36 31825 35000 3000 3100 1273 := by decide +kernel
private theorem p94_887_cross75_36zone125 : Gain.Rapid.Band high596 36 31825 35000 3125 3375 1236 := by decide +kernel
private theorem p94_887_cross75_36zone136 : Gain.Rapid.Band high646 36 31825 35000 3400 3800 1162 := by decide +kernel
private theorem p94_887_cross75_36zone153 : Gain.Rapid.Band high646 36 31825 35000 3825 3975 1062 := by decide +kernel
private theorem p94_887_cross75_36zone160 : Gain.Rapid.Band high736 36 31825 35000 4000 4100 1025 := by decide +kernel

theorem cross75_36 (hp : p.σ=5) (hk : 36 ≤ k) (hu : k < 37)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 164)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h100 : i-j ≤ 100
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone101 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h119 : i-j ≤ 119
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h124 : i-j ≤ 124
  · have hg : 1140 ≤ spanGap i j := corner (d:=120) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_36cut573_ok p94_887_cross75_36zone120 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1180 ≤ spanGap i j := corner (d:=125) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_887_cross75_36zone125 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1280 ≤ spanGap i j := corner (d:=136) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_887_cross75_36zone136 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h159 : i-j ≤ 159
  · have hg : 1280 ≤ spanGap i j := corner (d:=153) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_887_cross75_36zone153 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=160) (t:=176) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high736_ok p94_887_cross75_36zone160 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal75 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def p94_888_cross75_43cut982 : Gain.Quote := {high982 with k := 46}
private theorem p94_888_cross75_43cut982_ok : Gain.Good p94_888_cross75_43cut982 := limit_quote high982_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone76 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 1900 2325 2020 := by decide +kernel
private theorem p94_888_cross75_43zone94 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 2350 2525 1807 := by decide +kernel
private theorem p94_888_cross75_43zone102 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 2550 2600 1723 := by decide +kernel
private def p94_888_cross75_43cut548 : Gain.Quote := {high548 with k := 46}
private theorem p94_888_cross75_43cut548_ok : Gain.Good p94_888_cross75_43cut548 := limit_quote high548_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone105 : Gain.Rapid.Band p94_888_cross75_43cut548 43 31825 35000 2625 3000 1693 := by decide +kernel
private def p94_888_cross75_43cut600 : Gain.Quote := {high600 with k := 46}
private theorem p94_888_cross75_43cut600_ok : Gain.Good p94_888_cross75_43cut600 := limit_quote high600_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone121 : Gain.Rapid.Band p94_888_cross75_43cut600 43 31825 35000 3025 3375 1547 := by decide +kernel
private def p94_888_cross75_43cut640 : Gain.Quote := {high640 with k := 46}
private theorem p94_888_cross75_43cut640_ok : Gain.Good p94_888_cross75_43cut640 := limit_quote high640_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone136 : Gain.Rapid.Band p94_888_cross75_43cut640 43 31825 35000 3400 3900 1429 := by decide +kernel

theorem cross75_43 (hp : p.σ=5) (hk : 43 ≤ k) (hu : k < 47)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1060 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 156)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h101 : i-j ≤ 101
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone94 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1080 ≤ spanGap i j := corner (d:=105) (t:=139) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut548_ok p94_888_cross75_43zone105 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1200 ≤ spanGap i j := corner (d:=121) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut600_ok p94_888_cross75_43zone121 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=136) (t:=164) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_888_cross75_43cut640_ok p94_888_cross75_43zone136 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 46 by omega) (by simp) hn

private def p94_888_cross75_47cut982 : Gain.Quote := {high982 with k := 47}
private theorem p94_888_cross75_47cut982_ok : Gain.Good p94_888_cross75_47cut982 := limit_quote high982_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone76 : Gain.Rapid.Band p94_888_cross75_47cut982 47 31825 35000 1900 2750 2051 := by decide +kernel
private def p94_888_cross75_47cut550 : Gain.Quote := {high550 with k := 47}
private theorem p94_888_cross75_47cut550_ok : Gain.Good p94_888_cross75_47cut550 := limit_quote high550_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone111 : Gain.Rapid.Band p94_888_cross75_47cut550 47 31825 35000 2775 3675 1664 := by decide +kernel
private def p94_888_cross75_47cut640 : Gain.Quote := {high640 with k := 47}
private theorem p94_888_cross75_47cut640_ok : Gain.Good p94_888_cross75_47cut640 := limit_quote high640_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone148 : Gain.Rapid.Band p94_888_cross75_47cut640 47 31825 35000 3700 3775 1369 := by decide +kernel

theorem cross75_47 (hp : p.σ=5) (hk : 47 ≤ k) (hu : k < 48)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1060 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 151)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h110 : i-j ≤ 110
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_47cut982_ok p94_888_cross75_47zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1100 ≤ spanGap i j := corner (d:=111) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_47cut550_ok p94_888_cross75_47zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=148) (t:=178) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_888_cross75_47cut640_ok p94_888_cross75_47zone148 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 47 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
end

/- Source module: V14CP94Depot050 -/
@[expose] public section

/- V14NewRapidHighNextVal61 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_882_offset60_55zone10 : Gain.Rapid.Band high980 55 28275 35000 250 1700 3567 := by decide +kernel
private theorem p94_882_offset60_55zone69 : Gain.Rapid.Band high980 55 28275 35000 1725 2650 2456 := by decide +kernel
private def p94_882_offset60_55cut500 : Gain.Quote := {high500 with k := 57}
private theorem p94_882_offset60_55cut500_ok : Gain.Good p94_882_offset60_55cut500 := limit_quote high500_ok (k:=57) (by decide)
private theorem p94_882_offset60_55zone107 : Gain.Rapid.Band p94_882_offset60_55cut500 55 28275 35000 2675 3275 1979 := by decide +kernel
private def p94_882_offset60_55cut600 : Gain.Quote := {high600 with k := 57}
private theorem p94_882_offset60_55cut600_ok : Gain.Good p94_882_offset60_55cut600 := limit_quote high600_ok (k:=57) (by decide)
private theorem p94_882_offset60_55zone132 : Gain.Rapid.Band p94_882_offset60_55cut600 55 28275 35000 3300 3500 1739 := by decide +kernel

theorem offset60_55 (hp : p.σ=5) (hk : 55 ≤ k) (hu : k < 58)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 960 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 140)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h68 : i-j ≤ 68
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high980_ok p94_882_offset60_55zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high980_ok p94_882_offset60_55zone69 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1000 ≤ spanGap i j := corner (d:=107) (t:=157) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_882_offset60_55cut500_ok p94_882_offset60_55zone107 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=132) (t:=174) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_55cut600_ok p94_882_offset60_55zone132 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 57 by omega) (by simp) hn

private theorem p94_882_offset60_51zone10 : Gain.Rapid.Band high981 51 28275 35000 250 1525 3467 := by decide +kernel
private theorem p94_882_offset60_51zone62 : Gain.Rapid.Band high981 51 28275 35000 1550 2375 2470 := by decide +kernel
private theorem p94_882_offset60_51zone96 : Gain.Rapid.Band high981 51 28275 35000 2400 2750 2018 := by decide +kernel
private def p94_882_offset60_51cut500 : Gain.Quote := {high500 with k := 54}
private theorem p94_882_offset60_51cut500_ok : Gain.Good p94_882_offset60_51cut500 := limit_quote high500_ok (k:=54) (by decide)
private theorem p94_882_offset60_51zone111 : Gain.Rapid.Band p94_882_offset60_51cut500 51 28275 35000 2775 2925 1857 := by decide +kernel
private def p94_882_offset60_51cut600 : Gain.Quote := {high600 with k := 54}
private theorem p94_882_offset60_51cut600_ok : Gain.Good p94_882_offset60_51cut600 := limit_quote high600_ok (k:=54) (by decide)
private theorem p94_882_offset60_51zone118 : Gain.Rapid.Band p94_882_offset60_51cut600 51 28275 35000 2950 3625 1789 := by decide +kernel

theorem offset60_51 (hp : p.σ=5) (hk : 51 ≤ k) (hu : k < 55)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 980 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 145)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := corner (d:=111) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_882_offset60_51cut500_ok p94_882_offset60_51zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=118) (t:=159) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_51cut600_ok p94_882_offset60_51zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 54 by omega) (by simp) hn

private def p94_882_offset60_50cut981 : Gain.Quote := {high981 with k := 50}
private theorem p94_882_offset60_50cut981_ok : Gain.Good p94_882_offset60_50cut981 := limit_quote high981_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone10 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 250 1525 3330 := by decide +kernel
private theorem p94_882_offset60_50zone62 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 1550 2375 2343 := by decide +kernel
private theorem p94_882_offset60_50zone96 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 2400 2750 1903 := by decide +kernel
private def p94_882_offset60_50cut500 : Gain.Quote := {high500 with k := 50}
private theorem p94_882_offset60_50cut500_ok : Gain.Good p94_882_offset60_50cut500 := limit_quote high500_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone111 : Gain.Rapid.Band p94_882_offset60_50cut500 50 28275 35000 2775 2925 1748 := by decide +kernel
private def p94_882_offset60_50cut600 : Gain.Quote := {high600 with k := 50}
private theorem p94_882_offset60_50cut600_ok : Gain.Good p94_882_offset60_50cut600 := limit_quote high600_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone118 : Gain.Rapid.Band p94_882_offset60_50cut600 50 28275 35000 2950 3675 1682 := by decide +kernel

theorem offset60_50 (hp : p.σ=5) (hk : 50 ≤ k) (hu : k < 51)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 147)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut500_ok p94_882_offset60_50zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=118) (t:=158) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_50cut600_ok p94_882_offset60_50zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 50 by omega) (by simp) hn

private theorem p94_882_offset60_48zone10 : Gain.Rapid.Band high982 48 28275 35000 250 1425 3295 := by decide +kernel
private theorem p94_882_offset60_48zone58 : Gain.Rapid.Band high982 48 28275 35000 1450 2350 2372 := by decide +kernel
private theorem p94_882_offset60_48zone95 : Gain.Rapid.Band high982 48 28275 35000 2375 2825 1885 := by decide +kernel
private theorem p94_882_offset60_48zone114 : Gain.Rapid.Band high982 48 28275 35000 2850 3000 1692 := by decide +kernel
private def p94_882_offset60_48cut600 : Gain.Quote := {high600 with k := 49}
private theorem p94_882_offset60_48cut600_ok : Gain.Good p94_882_offset60_48cut600 := limit_quote high600_ok (k:=49) (by decide)
private theorem p94_882_offset60_48zone121 : Gain.Rapid.Band p94_882_offset60_48cut600 48 28275 35000 3025 3725 1629 := by decide +kernel

theorem offset60_48 (hp : p.σ=5) (hk : 48 ≤ k) (hu : k < 50)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 149)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h57 : i-j ≤ 57
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h94 : i-j ≤ 94
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone58 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone95 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=121) (t:=158) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_48cut600_ok p94_882_offset60_48zone121 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 49 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextBelow48 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem below48 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  have hl := below58 hp hc hs hn
  have hj := front60 hp hc hs hu (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  rcases le_or_gt 55 k with h55|h55
  · have hu' : i-j ≤ 140 := cap60 hp hc hs hu h55 (by decide) hn
    exact offset60_55 hp h55 (by omega) hr hR (by omega) g960 (by omega) hu' hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  rcases le_or_gt 51 k with h51|h51
  · have hu' : i-j ≤ 145 := cap60 hp hc hs hu h51 (by decide) hn
    exact offset60_51 hp h51 (by omega) hr hR (by omega) g980 (by omega) hu' hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 50 k with h50|h50
  · have hu' : i-j ≤ 147 := cap60 hp hc hs hu h50 (by decide) hn
    exact offset60_50 hp h50 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 149 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_48 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextGeometry75 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem front75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact Tight.Window.entry75 hp hc hs hn.indices.2.2.2.1 (by omega) hn

theorem geometry75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hu : s < 80) (hd : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ 1000 ≤ spanGap i j := by
  have h₀ : 60 ≤ s := by omega
  have hj := front75 hp hc hs hn
  have hk := below48 hp hc h₀ hn
  have hf : 123 ≤ j := by
    by_contra! hl
    exact Tight.Window.rear75 hp hc hs hj (by omega)
      (fee60_low hp hc h₀ hu hj (by omega) hn) hd hn
  rcases le_or_gt 131 j with ht|ht
  · obtain ⟨g900,hl,hh,_⟩ := large60 hp hc h₀ hu ht hn
    have g960 : 960 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise960 hp hc h₀ ht hh hl hd g900 hx (by omega) hn
    have g980 : 980 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise980 hp hc h₀ ht hh hl hd g960 hx (by omega) hn
    have g1000 : 1000 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise1000 hp hc h₀ ht hh hl hd g980 hx (by omega) hn

    exact ⟨hf,hh,g1000⟩
  refine ⟨hf,by omega,?_⟩
  by_contra! hx
  exact Tight.Window.center75 hp hc hs hf (by omega)
    (fee60_mid hp hc h₀ hu hf (by omega) hn) hd hx hk hn

theorem stride75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+76 ≤ i := by
  rcases le_or_gt 80 s with hu|hu
  · exact stride80 hp hc hu hn
  by_contra! hd
  obtain ⟨_,hj',hg⟩ := geometry75 hp hc hs hu (by omega) hn
  have ht : 157 ≤ j := by unfold spanGap at hg; omega
  have hd₀ : j+37 ≤ i := by unfold spanGap at hg; omega
  have hk := below48 hp hc (by omega) hn
  have hh := small_price hn.gate (by omega) hd (by omega)
  exact Tight.Window.speed75 hp hc hs ht hh hd₀ (by omega) hg hk hn

theorem large75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hu : s < 80) (hk : 27 ≤ k)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ 1000 ≤ spanGap i j := by
  rcases le_or_gt 126 (i-j) with hd|hd
  · have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
    have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
    have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
    have hj : 133 ≤ j := by
      by_contra! hj
      have hl := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
      have hd' : 126 ≤ base i j := by unfold base;omega
      have hh := Nat.mul_le_mul hd' hd'
      have hr := risk_max s j
      have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
      omega
    unfold spanGap
    omega
  exact geometry75 hp hc hs hu hd hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextTest76 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_885_raise1100row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 132) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=37) (l:=241) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=243) (u:=243) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h244 : i ≤ 244
  · exact smallCap (l:=244) (u:=244) (K:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h245 : i ≤ 245
  · exact smallCap (l:=245) (u:=245) (K:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=246) (u:=246) (K:=34) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_885_raise1100row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=243) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1100row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=244) (u:=247) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1100row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=37) (l:=245) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=37) (l:=248) (u:=248) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1100row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h249 : i ≤ 249
  · exact discard (K:=37) (l:=246) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=37) (l:=250) (u:=250) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1100row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h252 : i ≤ 252
  · exact discard (K:=37) (l:=248) (u:=252) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=37) (l:=253) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1100row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 180) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=251) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem raise1100 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 180) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1080 ≤ spanGap i j) (ht : spanGap i j < 1100) (hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h132 : j ≤ 132
  · exact p94_885_raise1100row123 hp hc hs (by omega) h132 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1100row133 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_885_raise1100row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1100row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_885_raise1100row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_885_raise1100row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact p94_885_raise1100row170 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_885_raise1120row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=32) (l:=245) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · exact smallCap (l:=248) (u:=248) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h249 : i ≤ 249
  · exact smallCap (l:=249) (u:=249) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=250) (u:=250) (K:=29) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_885_raise1120row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h249 : i ≤ 249
  · exact discard (K:=32) (l:=247) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=32) (l:=250) (u:=250) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1120row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h251 : i ≤ 251
  · exact discard (K:=32) (l:=248) (u:=251) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=32) (l:=252) (u:=252) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1120row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h253 : i ≤ 253
  · exact discard (K:=32) (l:=250) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=32) (l:=254) (u:=254) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1120row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h256 : i ≤ 256
  · exact discard (K:=32) (l:=252) (u:=256) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=32) (l:=257) (u:=257) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1120row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 185) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h260 : i ≤ 260
  · exact discard (K:=32) (l:=255) (u:=260) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=32) (l:=261) (u:=261) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem raise1120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 185) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1100 ≤ spanGap i j) (ht : spanGap i j < 1120) (hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h130 : j ≤ 130
  · exact p94_885_raise1120row123 hp hc hs (by omega) h130 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1120row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1120row135 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_885_raise1120row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_885_raise1120row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact p94_885_raise1120row170 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_885_raise1140row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h250 : i ≤ 250
  · exact discard (K:=29) (l:=249) (u:=250) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h251 : i ≤ 251
  · exact smallCap (l:=251) (u:=251) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h252 : i ≤ 252
  · exact smallCap (l:=252) (u:=252) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=253) (u:=253) (K:=26) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_885_raise1140row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 131) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h252 : i ≤ 252
  · exact discard (K:=29) (l:=251) (u:=252) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  by_cases h253 : i ≤ 253
  · exact discard (K:=29) (l:=253) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact smallCap (l:=254) (u:=254) (K:=28) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_885_raise1140row132 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 132 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h253 : i ≤ 253
  · exact discard (K:=29) (l:=251) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=254) (u:=254) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h254 : i ≤ 254
  · exact discard (K:=29) (l:=252) (u:=254) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=255) (u:=255) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h255 : i ≤ 255
  · exact discard (K:=29) (l:=253) (u:=255) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=256) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 151) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h257 : i ≤ 257
  · exact discard (K:=29) (l:=254) (u:=257) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=258) (u:=258) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row152 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 152 ≤ j) (hh : j ≤ 159) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h258 : i ≤ 258
  · exact discard (K:=29) (l:=255) (u:=258) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=259) (u:=259) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 174) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h261 : i ≤ 261
  · exact discard (K:=29) (l:=257) (u:=261) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=262) (u:=262) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

private theorem p94_885_raise1140row175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 190) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h265 : i ≤ 265
  · exact discard (K:=29) (l:=260) (u:=265) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)
  exact discard (K:=29) (l:=266) (u:=266) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (budget_fast (by decide +kernel)) _hk (fromCell hn)

theorem raise1140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 190) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1120 ≤ spanGap i j) (ht : spanGap i j < 1140) (hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h129 : j ≤ 129
  · exact p94_885_raise1140row123 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h131 : j ≤ 131
  · exact p94_885_raise1140row130 hp hc hs (by omega) h131 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1140row132 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_885_raise1140row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1140row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h151 : j ≤ 151
  · exact p94_885_raise1140row145 hp hc hs (by omega) h151 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_885_raise1140row152 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h174 : j ≤ 174
  · exact p94_885_raise1140row160 hp hc hs (by omega) h174 hd hu hg ht hk hn
  exact p94_885_raise1140row175 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextVal70 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def p94_886_paidEntry84 : Gain.Early.Band := ⟨84,35,4000,4000,24080001⟩
private theorem p94_886_paidEntry84_ok : Gain.Early.Paid p94_886_paidEntry84 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry103 : Gain.Early.Band := ⟨105,35,5525,2896,62927⟩
private theorem p94_886_paidEntry103_ok : Gain.Early.Paid p94_886_paidEntry103 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry107 : Gain.Early.Band := ⟨130,35,6700,2389,228716⟩
private theorem p94_886_paidEntry107_ok : Gain.Early.Paid p94_886_paidEntry107 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry108 : Gain.Early.Band := ⟨140,35,6950,2303,257140⟩
private theorem p94_886_paidEntry108_ok : Gain.Early.Paid p94_886_paidEntry108 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry113 : Gain.Early.Band := ⟨91,32,4875,3283,0⟩
private theorem p94_886_paidEntry113_ok : Gain.Early.Paid p94_886_paidEntry113 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry114 : Gain.Early.Band := ⟨100,32,5800,2759,0⟩
private theorem p94_886_paidEntry114_ok : Gain.Early.Paid p94_886_paidEntry114 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry116 : Gain.Early.Band := ⟨120,32,6475,2472,0⟩
private theorem p94_886_paidEntry116_ok : Gain.Early.Paid p94_886_paidEntry116 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry117 : Gain.Early.Band := ⟨130,32,6725,2380,0⟩
private theorem p94_886_paidEntry117_ok : Gain.Early.Paid p94_886_paidEntry117 := BW.Early.paid (by decide +kernel)
private def p94_886_paidEntry118 : Gain.Early.Band := ⟨150,32,7225,2215,0⟩
private theorem p94_886_paidEntry118_ok : Gain.Early.Paid p94_886_paidEntry118 := BW.Early.paid (by decide +kernel)

private theorem p94_886_cross75_27zone76 : FirstGrid.Region FirstGrid.band30 high579 27 31825 35000 107 := by decide +kernel
private theorem p94_886_cross75_27zone108 : FirstGrid.Region p94_886_paidEntry114 high579 27 31825 35000 129 := by decide +kernel
private theorem p94_886_cross75_27zone130 : FirstGrid.Region p94_886_paidEntry117 high589 27 31825 35000 139 := by decide +kernel
private theorem p94_886_cross75_27zone140 : FirstGrid.Region p94_886_paidEntry108 high639 27 31825 35000 153 := by decide +kernel
private theorem p94_886_cross75_27zone154 : FirstGrid.Region p94_886_paidEntry118 high709 27 31825 35000 171 := by decide +kernel
private theorem p94_886_cross75_27zone172 : FirstGrid.Region FirstGrid.band160 high780 27 31825 35000 175 := by decide +kernel

theorem cross75_27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 29)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1140 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 175)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h107 : i-j ≤ 107
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high579_ok p94_886_cross75_27zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 30 by omega) hn
  by_cases h129 : i-j ≤ 129
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry114_ok high579_ok p94_886_cross75_27zone108 hg (by omega) hi hr hR
      (show 100 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h139 : i-j ≤ 139
  · have hg : 1160 ≤ spanGap i j := corner (d:=130) (t:=137) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry117_ok high589_ok p94_886_cross75_27zone130 hg (by omega) hi hr hR
      (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h153 : i-j ≤ 153
  · have hg : 1260 ≤ spanGap i j := corner (d:=140) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high639_ok p94_886_cross75_27zone140 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h171 : i-j ≤ 171
  · have hg : 1400 ≤ spanGap i j := corner (d:=154) (t:=160) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry118_ok high709_ok p94_886_cross75_27zone154 hg (by omega) hi hr hR
      (show 150 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=172) (t:=177) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_886_cross75_27zone172 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_886_cross75_29zone76 : FirstGrid.Region FirstGrid.band30 high556 29 31825 35000 104 := by decide +kernel
private theorem p94_886_cross75_29zone105 : FirstGrid.Region p94_886_paidEntry114 high556 29 31825 35000 120 := by decide +kernel
private theorem p94_886_cross75_29zone121 : FirstGrid.Region p94_886_paidEntry116 high556 29 31825 35000 123 := by decide +kernel
private theorem p94_886_cross75_29zone124 : FirstGrid.Region p94_886_paidEntry116 high579 29 31825 35000 146 := by decide +kernel
private theorem p94_886_cross75_29zone147 : FirstGrid.Region p94_886_paidEntry108 high639 29 31825 35000 169 := by decide +kernel
private theorem p94_886_cross75_29zone170 : FirstGrid.Region FirstGrid.band160 high780 29 31825 35000 173 := by decide +kernel

theorem cross75_29 (hp : p.σ=5) (hk : 29 ≤ k) (hu : k < 30)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 173)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h104 : i-j ≤ 104
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high556_ok p94_886_cross75_29zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 30 by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry114_ok high556_ok p94_886_cross75_29zone105 hg (by omega) hi hr hR
      (show 100 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high556_ok p94_886_cross75_29zone121 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hg : 1140 ≤ spanGap i j := corner (d:=124) (t:=134) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high579_ok p94_886_cross75_29zone124 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hg : 1260 ≤ spanGap i j := corner (d:=147) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high639_ok p94_886_cross75_29zone147 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=170) (t:=178) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_886_cross75_29zone170 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_886_cross75_30zone76 : FirstGrid.Region FirstGrid.band32 high556 30 31825 35000 93 := by decide +kernel
private theorem p94_886_cross75_30zone94 : FirstGrid.Region p94_886_paidEntry113 high556 30 31825 35000 121 := by decide +kernel
private theorem p94_886_cross75_30zone122 : FirstGrid.Region p94_886_paidEntry116 high573 30 31825 35000 135 := by decide +kernel
private theorem p94_886_cross75_30zone136 : FirstGrid.Region p94_886_paidEntry117 high596 30 31825 35000 145 := by decide +kernel
private theorem p94_886_cross75_30zone146 : FirstGrid.Region p94_886_paidEntry108 high646 30 31825 35000 161 := by decide +kernel
private theorem p94_886_cross75_30zone162 : FirstGrid.Region FirstGrid.band160 high736 30 31825 35000 172 := by decide +kernel

theorem cross75_30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 32)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid32 high556_ok p94_886_cross75_30zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry113_ok high556_ok p94_886_cross75_30zone94 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=134) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high573_ok p94_886_cross75_30zone122 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 38 by omega)
      (show k < 32 by omega) hn
  by_cases h145 : i-j ≤ 145
  · have hg : 1180 ≤ spanGap i j := corner (d:=136) (t:=147) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry117_ok high596_ok p94_886_cross75_30zone136 hg (by omega) hi hr hR
      (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h161 : i-j ≤ 161
  · have hg : 1280 ≤ spanGap i j := corner (d:=146) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high646_ok p94_886_cross75_30zone146 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=162) (t:=171) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_886_cross75_30zone162 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_886_cross75_32cut556 : Gain.Quote := {high556 with k := 34}
private theorem p94_886_cross75_32cut556_ok : Gain.Good p94_886_cross75_32cut556 := limit_quote high556_ok (k:=34) (by decide)
private theorem p94_886_cross75_32zone76 : Gain.Rapid.Band p94_886_cross75_32cut556 32 31825 35000 1900 2000 1616 := by decide +kernel
private theorem p94_886_cross75_32zone81 : Gain.Rapid.Band p94_886_cross75_32cut556 32 31825 35000 2025 2075 1560 := by decide +kernel
private theorem p94_886_cross75_32zone84 : FirstGrid.Region p94_886_paidEntry84 high556 32 31825 35000 106 := by decide +kernel
private theorem p94_886_cross75_32zone107 : FirstGrid.Region p94_886_paidEntry103 high556 32 31825 35000 136 := by decide +kernel
private theorem p94_886_cross75_32zone137 : FirstGrid.Region p94_886_paidEntry107 high646 32 31825 35000 169 := by decide +kernel

theorem cross75_32 (hp : p.σ=5) (hk : 32 ≤ k) (hu : k < 35)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 169)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h80 : i-j ≤ 80
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_32cut556_ok p94_886_cross75_32zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 34 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_32cut556_ok p94_886_cross75_32zone81 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 34 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry84_ok high556_ok p94_886_cross75_32zone84 hg (by omega) hi hr hR
      (show 84 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry103_ok high556_ok p94_886_cross75_32zone107 hg (by omega) hi hr hR
      (show 105 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=137) (t:=150) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp p94_886_paidEntry107_ok high646_ok p94_886_cross75_32zone137 hg (by omega) hi hr hR
    (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_886_cross75_35acut556 : Gain.Quote := {high556 with k := 35}
private theorem p94_886_cross75_35acut556_ok : Gain.Good p94_886_cross75_35acut556 := limit_quote high556_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone76 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 1900 2425 1652 := by decide +kernel
private theorem p94_886_cross75_35azone98 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2450 2725 1424 := by decide +kernel
private theorem p94_886_cross75_35azone110 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2750 2850 1320 := by decide +kernel
private theorem p94_886_cross75_35azone115 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2875 2900 1281 := by decide +kernel
private theorem p94_886_cross75_35azone117 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2925 2925 1265 := by decide +kernel
private def p94_886_cross75_35acut573 : Gain.Quote := {high573 with k := 35}
private theorem p94_886_cross75_35acut573_ok : Gain.Good p94_886_cross75_35acut573 := limit_quote high573_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone118 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 2950 3000 1258 := by decide +kernel
private theorem p94_886_cross75_35azone121 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 3025 3025 1236 := by decide +kernel
private theorem p94_886_cross75_35azone122 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 3050 3050 1229 := by decide +kernel
private def p94_886_cross75_35acut596 : Gain.Quote := {high596 with k := 35}
private theorem p94_886_cross75_35acut596_ok : Gain.Good p94_886_cross75_35acut596 := limit_quote high596_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone123 : Gain.Rapid.Band p94_886_cross75_35acut596 35 31825 33400 3075 3250 1222 := by decide +kernel
private theorem p94_886_cross75_35azone131 : Gain.Rapid.Band p94_886_cross75_35acut596 35 31825 33400 3275 3350 1167 := by decide +kernel
private def p94_886_cross75_35acut646 : Gain.Quote := {high646 with k := 35}
private theorem p94_886_cross75_35acut646_ok : Gain.Good p94_886_cross75_35acut646 := limit_quote high646_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone135 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3375 3700 1141 := by decide +kernel
private theorem p94_886_cross75_35azone149 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3725 3850 1058 := by decide +kernel
private theorem p94_886_cross75_35azone155 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3875 3900 1026 := by decide +kernel
private def p94_886_cross75_35acut736 : Gain.Quote := {high736 with k := 35}
private theorem p94_886_cross75_35acut736_ok : Gain.Good p94_886_cross75_35acut736 := limit_quote high736_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone157 : Gain.Rapid.Band p94_886_cross75_35acut736 35 31825 33400 3925 4150 1016 := by decide +kernel

theorem cross75_35a (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 36)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 33400)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 166)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h97 : i-j ≤ 97
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone98 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone110 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone115 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone117 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1140 ≤ spanGap i j := corner (d:=121) (t:=140) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone121 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone122 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1180 ≤ spanGap i j := corner (d:=123) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut596_ok p94_886_cross75_35azone123 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1180 ≤ spanGap i j := corner (d:=131) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut596_ok p94_886_cross75_35azone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h148 : i-j ≤ 148
  · have hg : 1280 ≤ spanGap i j := corner (d:=135) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone135 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h154 : i-j ≤ 154
  · have hg : 1280 ≤ spanGap i j := corner (d:=149) (t:=165) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone149 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h156 : i-j ≤ 156
  · have hg : 1280 ≤ spanGap i j := corner (d:=155) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone155 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=157) (t:=172) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_886_cross75_35acut736_ok p94_886_cross75_35azone157 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 35 by omega) (by simp) hn

private def p94_886_cross75_35bcut556 : Gain.Quote := {high556 with k := 35}
private theorem p94_886_cross75_35bcut556_ok : Gain.Good p94_886_cross75_35bcut556 := limit_quote high556_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone76 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 1900 2500 1652 := by decide +kernel
private theorem p94_886_cross75_35bzone101 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 2525 2800 1397 := by decide +kernel
private theorem p94_886_cross75_35bzone113 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 2825 2925 1296 := by decide +kernel
private def p94_886_cross75_35bcut573 : Gain.Quote := {high573 with k := 35}
private theorem p94_886_cross75_35bcut573_ok : Gain.Good p94_886_cross75_35bcut573 := limit_quote high573_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone118 : Gain.Rapid.Band p94_886_cross75_35bcut573 35 33400 35000 2950 3050 1258 := by decide +kernel
private def p94_886_cross75_35bcut596 : Gain.Quote := {high596 with k := 35}
private theorem p94_886_cross75_35bcut596_ok : Gain.Good p94_886_cross75_35bcut596 := limit_quote high596_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone123 : Gain.Rapid.Band p94_886_cross75_35bcut596 35 33400 35000 3075 3325 1222 := by decide +kernel
private theorem p94_886_cross75_35bzone134 : Gain.Rapid.Band p94_886_cross75_35bcut596 35 33400 35000 3350 3425 1147 := by decide +kernel
private def p94_886_cross75_35bcut646 : Gain.Quote := {high646 with k := 35}
private theorem p94_886_cross75_35bcut646_ok : Gain.Good p94_886_cross75_35bcut646 := limit_quote high646_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone138 : Gain.Rapid.Band p94_886_cross75_35bcut646 35 33400 35000 3450 3775 1122 := by decide +kernel
private theorem p94_886_cross75_35bzone152 : Gain.Rapid.Band p94_886_cross75_35bcut646 35 33400 35000 3800 3925 1042 := by decide +kernel
private def p94_886_cross75_35bcut736 : Gain.Quote := {high736 with k := 35}
private theorem p94_886_cross75_35bcut736_ok : Gain.Good p94_886_cross75_35bcut736 := limit_quote high736_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone158 : Gain.Rapid.Band p94_886_cross75_35bcut736 35 33400 35000 3950 4150 1011 := by decide +kernel

theorem cross75_35b (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 36)
    (hr : 33400 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 166)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h100 : i-j ≤ 100
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone101 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone113 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut573_ok p94_886_cross75_35bzone118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1180 ≤ spanGap i j := corner (d:=123) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut596_ok p94_886_cross75_35bzone123 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h137 : i-j ≤ 137
  · have hg : 1180 ≤ spanGap i j := corner (d:=134) (t:=152) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut596_ok p94_886_cross75_35bzone134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h151 : i-j ≤ 151
  · have hg : 1280 ≤ spanGap i j := corner (d:=138) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut646_ok p94_886_cross75_35bzone138 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h157 : i-j ≤ 157
  · have hg : 1280 ≤ spanGap i j := corner (d:=152) (t:=168) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut646_ok p94_886_cross75_35bzone152 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=158) (t:=173) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_886_cross75_35bcut736_ok p94_886_cross75_35bzone158 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 35 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
end

/- Source module: V14CP94Depot052 -/
@[expose] public section

/- V14NewRapidHighNextClose75 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem risk75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  rcases le_or_gt 80 s with hu|hu
  · exact risk80 hp hc hu hn
  by_contra! hk
  have h₀ : 60 ≤ s := by omega
  have h48 := below48 hp hc h₀ hn
  have hw := stride75 hp hc hs hn
  obtain ⟨hj,hh,g1000⟩ := large75 hp hc hs hu hk hn
  have hi : i ≤ 416 := by
    have hd : i-j ≤ 175 := cap60 hp hc h₀ hu hk (by decide) hn
    omega
  have hr : 31825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  have hR : Gain.Rapid.radius s j ≤ 35000 := by unfold Gain.Rapid.radius; omega
  have hfar : spanGap i j < 1140 → i-j < 126 := by
    intro hx
    by_contra! hd
    exact not_le.mpr hx (corner (t:=133) hk hd (by decide) (by decide) hn (by decide))
  have g1060 : 1060 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1060 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1000 hx (by omega) hn
  rcases le_or_gt 47 k with h47|h47
  · have hd : i-j ≤ 151 := cap60 hp hc h₀ hu h47 (by decide) hn
    exact cross75_47 hp h47 (by omega) hr hR hi g1060 (by omega) hd hn
  rcases le_or_gt 43 k with h43|h43
  · have hd : i-j ≤ 156 := cap60 hp hc h₀ hu h43 (by decide) hn
    exact cross75_43 hp h43 (by omega) hr hR hi g1060 (by omega) hd hn
  have g1080 : 1080 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1080 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1060 hx (by omega) hn
  rcases le_or_gt 41 k with h41|h41
  · have hd : i-j ≤ 158 := cap60 hp hc h₀ hu h41 (by decide) hn
    exact cross75_41 hp h41 (by omega) hr hR hi g1080 (by omega) hd hn
  rcases le_or_gt 39 k with h39|h39
  · have hd : i-j ≤ 161 := cap60 hp hc h₀ hu h39 (by decide) hn
    exact cross75_39 hp h39 (by omega) hr hR hi g1080 (by omega) hd hn
  rcases le_or_gt 37 k with h37|h37
  · have hd : i-j ≤ 163 := cap60 hp hc h₀ hu h37 (by decide) hn
    exact cross75_37 hp h37 (by omega) hr hR hi g1080 (by omega) hd hn
  have g1100 : 1100 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1100 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1080 hx (by omega) hn
  rcases le_or_gt 36 k with h36|h36
  · have hd : i-j ≤ 164 := cap60 hp hc h₀ hu h36 (by decide) hn
    exact cross75_36 hp h36 (by omega) hr hR hi g1100 (by omega) hd hn
  rcases le_or_gt 35 k with h35|h35
  · have hd : i-j ≤ 166 := cap60 hp hc h₀ hu h35 (by decide) hn
    rcases le_or_gt 33400 (Gain.Rapid.radius s j) with ht|ht
    · exact cross75_35b hp h35 (by omega) ht hR hi g1100 (by omega) hd hn
    exact cross75_35a hp h35 (by omega) hr (by omega) hi g1100 (by omega) hd hn
  rcases le_or_gt 32 k with h32|h32
  · have hd : i-j ≤ 169 := cap60 hp hc h₀ hu h32 (by decide) hn
    exact cross75_32 hp h32 (by omega) hr hR hi g1100 (by omega) hd hn
  have g1120 : 1120 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1120 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1100 hx (by omega) hn
  rcases le_or_gt 30 k with h30|h30
  · have hd : i-j ≤ 172 := cap60 hp hc h₀ hu h30 (by decide) hn
    exact cross75_30 hp h30 (by omega) hr hR hi g1120 (by omega) hd hn
  rcases le_or_gt 29 k with h29|h29
  · have hd : i-j ≤ 173 := cap60 hp hc h₀ hu h29 (by decide) hn
    exact cross75_29 hp h29 (by omega) hr hR hi g1120 (by omega) hd hn
  have g1140 : 1140 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1140 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1120 hx (by omega) hn
  have hd : i-j ≤ 175 := cap60 hp hc h₀ hu hk (by decide) hn
  exact cross75_27 hp hk (by omega) hr hR hi g1140 (by omega) hd hn

theorem first75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  have hj := front75 hp hc hs hn
  have hk := risk75 hp hc hs hn
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) (by omega) hk hn)

def Before75 (p : Parameters) : Prop :=
  ∀ s < 75, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    ¬ firstOK i j k → ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p false s i j k m L β ξ c y w

theorem remaining_iff_before75 (hp : p.σ=5) : Remaining p false ↔ Before75 p := by
  constructor
  · intro h s hs i j k hm hg
    exact h s (by omega) i j k hm hg
  intro h s _ i j k hm hg m L β ξ c hc y w hn
  rcases le_or_gt 75 s with hs|hs
  · exact (show ¬ firstOK i j k from hg) ((first_exact i j k).mpr (first75 hp hc hs hn))
  exact h s hs i j k hm hg m L β ξ c hc y w hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
end
