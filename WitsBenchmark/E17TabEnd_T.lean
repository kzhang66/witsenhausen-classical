/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.E17TabRows





public import WitsBenchmark.CP60Switch



public import WitsBenchmark.CP63Price







public import WitsBenchmark.CP66SourceData_T





/- Source module: E17TabArc -/
@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP58ArcAll, CP59WideExtension that depend on `Retained`. -/
/-! ### from CP58ArcAll -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem five_of_trial (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : WideTrial θ (grid ht θ))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    FiveDisplacements T θ (grid ht θ) :=
  five_of_wide (physical_wide_rows hr ht ho d.setup hs)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q u v w : ℝ} {c d : Fin 14 → ℝ}
theorem nearest_phase (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : actualReads) : θ ≤ 3.348 := by
  have hm := grid_jump ht ho 6 (by decide) (by decide)
  have hn : Next T (grid ht θ 6) (grid ht θ 7) := consecutive ht θ 6 (by decide) (by decide)
  have hp : Next T (grid ht θ 7) (grid ht θ 8) := consecutive ht θ 7 (by decide) (by decide)
  rw [grid_anchor] at hn hp
  have hh := hr T ht _ _ _ ⟨ho.2.1,by linarith only [ho.2.2]⟩ hm ho.1.1
    (grid_jump ht ho 8 (by decide) (by decide)) hn hp
  have hv := ho.1.2 _ hm
  rw [abs_of_nonneg ho.2.1] at hv
  have hx : grid ht θ 6 ≤ 0 := by
    by_contra! he
    rw [abs_of_pos he] at hv
    exact (not_lt_of_ge hv hn.1)
  rw [abs_of_nonpos hx] at hv
  exact hh.nearest ho.2.2 (show 2*θ ≤ θ-grid ht θ 6 by linarith only [hv])

theorem closer_fifth (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (r : actualReads) (hθ : |θ-phase| ≤ 0.021) (hmax : θ ≤ 3.356)
    (h : Fill.Align.arcItems classical θ (grid ht θ) u v w) (he : Switches.energy u v w < 2.125e-11)
    (s : Bool) : |previous s (grid ht θ)-priorFifth s θ| < 0.280 := by
  obtain ⟨hr,hg⟩ := prior_range hθ s
  obtain ⟨hl,hu⟩ := abs_lt.mp (closer_fourth hθ hmax h he s)
  have hx : fourth s (grid ht θ) ∈ Icc (24.06:ℝ) 24.28 :=
    ⟨by linarith only [hr.1,hl],by linarith only [hr.2,hu]⟩
  obtain ⟨b,hb,hn⟩ := before_fourth ht ho s
  obtain ⟨ha,hp,_⟩ := outward_jumps ht ho s
  have hp' := (r _ (side_valid ht s).1 _ _ _
    (show fourth s (grid ht θ) ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
    hb ha hp hn (grid_out ht θ s).1).bounds
  obtain ⟨_,_,_,h₁,h₂⟩ := hp'.narrow hx
  simp only [atCut] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,hl,hu,hg.1,hg.2]

theorem aligned (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (r : actualReads) (hθ : |θ-phase| ≤ 0.021) (hmax : θ ≤ 3.356)
    (h : Fill.Align.arcItems classical θ (grid ht θ) u v w) (he : Switches.energy u v w < 2.125e-11) :
    Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hf := closer_fifth ht ho r hθ hmax h he
  have hd := template_shared θ (grid ht θ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←hd 0 (by decide) (by decide)]
    rfl
  · rw [←hd 13 (by decide) (by decide)]
    rfl
  · rw [template,if_pos (.inl rfl)]
    rfl
  · rw [template,if_pos (.inr rfl)]
    rfl
  · rw [←hd 2 (by decide) (by decide)]
    have hh := hf false
    change |-grid ht θ 2- -Outer.Arc.location 1 (Outer.Arc.argument θ)| < _ at hh
    rwa [neg_sub_neg,abs_sub_comm] at hh
  · rw [←hd 11 (by decide) (by decide)]
    exact (hf true).trans (by norm_num)
  · rw [←hd 7 (by decide) (by decide),grid_anchor]
  intro i
  have hk : ∀ j : Fin 8, Fill.Align.wideCut j ≠ 1 ∧ Fill.Align.wideCut j ≠ 12 := by decide +kernel
  rw [←hd _ (hk i).1 (hk i).2]
  exact Fill.Align.arc_displacements rfl hmax (hθ.trans (by norm_num)) h he i

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}
theorem Comparison12.changed (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (h : Comparison12 θ (grid ht θ)) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hmax : θ ≤ 3.356 := (nearest_phase ht ho hr).trans (by norm_num)
  obtain ⟨hθ,_,_,_,hd,he⟩ := h.items ho.2.1 hmax (grid_anchor ht θ)
  exact ⟨hθ,aligned ht ho hr hθ.le hmax hd he⟩

theorem Comparison12.wide (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (h : Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ compare13 θ (template θ (grid ht θ))) :
    WideTrial θ (grid ht θ) := by
  obtain ⟨hb,he⟩ := Read.Comparison12.changed hr ht ho h
  obtain ⟨hi,S,hs,hv⟩ := h13 hb he
  refine ⟨hb.le.trans (by norm_num),template θ (grid ht θ),S,?_,he.moved hb.le,hs,hi,hv⟩
  intro j h₁ h₂
  exact template_shared _ _ j (by omega) (by omega)

theorem five_of_initial (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ compare13 θ (template θ (grid ht θ)))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    Read.FiveDisplacements T θ (grid ht θ) :=
  Read.five_of_trial hr ht ho (Read.Comparison12.wide hr ht ho (h12 (nearest_phase ht ho hr)) h13) hs

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q : ℝ} {c d : Fin 14 → ℝ}
theorem physical_left (ht : T ∈ classical.canonical) (r : actualReads)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) (hl : -p ∈ Icc (0:ℝ) 34.5) :
    Asked (atCut (-p) (-q) (-a) (-Outer.intervalMean classical T p q)
      (-Outer.intervalMean classical T a p)) := by
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have h := (r _ hv _ _ _ hl (hj _ hq) (hj _ hp) (hj _ ha)
    (next_reflected ht hn') (next_reflected ht hn)).bounds
  rw [mean_flip ht,mean_flip ht] at h
  exact h

theorem wide_reads (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed d θ) (hd : ∀ j : Fin 14, j ≠ 1 → j ≠ 12 → grid ht θ j = d j)
    (hr : actualReads) (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    |pulse T (grid ht θ) i-Outer.Wide13.value i (Outer.Wide13.argument θ)| ≤ 0.237 := by
  have hm (j : Fin 8) (hl : j ≠ 0) (hh : j ≠ 7) :
      |d (Fill.Align.wideCut j)-Outer.curve (Outer.Wide13.cuts (Fill.Align.wideCut j))
        (Outer.Wide13.argument θ)| ≤ 0.0041 := by
    exact (h.central hθ j).le.trans (by rw [Fill.Align.fee,if_neg (not_or.mpr ⟨hl,hh⟩)];norm_num)
  have key : ∀ j : Fin 13, 3 ≤ j.val → j.val ≤ 9 →
      j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by decide +kernel
  rcases key i hi hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hp := Fill.wide_between (m:=-169000) (n:=-168400) (C:=(Outer.Wide13.cuts 4)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=35100) (n:=35160) (C:=Outer.minus (Outer.Wide13.cuts 4) (Outer.Wide13.constant 3)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 4-Outer.curve (Outer.Wide13.cuts 4) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 1 (by decide) (by decide)
    rw [←hd 4 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 4 ∈ Icc (15:ℝ) 20 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 3 (by decide) (by decide)) (grid_jump ht ho 4 (by decide) (by decide)) (grid_jump ht ho 5 (by decide) (by decide))
      (consecutive ht θ 3 (by decide) (by decide)) (consecutive ht θ 4 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s3 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 3) (grid ht θ 4)-
      Outer.curve (Outer.Wide13.constant 3) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=-99900) (n:=-99400) (C:=(Outer.Wide13.cuts 5)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=33400) (n:=33500) (C:=Outer.minus (Outer.Wide13.cuts 5) (Outer.Wide13.constant 4)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 5-Outer.curve (Outer.Wide13.cuts 5) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 2 (by decide) (by decide)
    rw [←hd 5 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 5 ∈ Icc (5:ℝ) 10 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 4 (by decide) (by decide)) (grid_jump ht ho 5 (by decide) (by decide)) (grid_jump ht ho 6 (by decide) (by decide))
      (consecutive ht θ 4 (by decide) (by decide)) (consecutive ht θ 5 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s1 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 4) (grid ht θ 5)-
      Outer.curve (Outer.Wide13.constant 4) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=-33200) (n:=-32700) (C:=(Outer.Wide13.cuts 6)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=32700) (n:=32800) (C:=Outer.minus (Outer.Wide13.cuts 6) (Outer.Wide13.constant 5)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 6-Outer.curve (Outer.Wide13.cuts 6) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 3 (by decide) (by decide)
    rw [←hd 6 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 6 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 5 (by decide) (by decide)) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide))
      (consecutive ht θ 5 (by decide) (by decide)) (consecutive ht θ 6 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 5) (grid ht θ 6)-
      Outer.curve (Outer.Wide13.constant 5) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=32700) (n:=33200) (C:=(Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=-33000) (n:=-32900) (C:=Outer.minus (Outer.Wide13.constant 6) (Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 7-Outer.curve (Outer.Wide13.cuts 7) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 4 (by decide) (by decide)
    rw [←hd 7 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 7 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 7 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide))
      (consecutive ht θ 6 (by decide) (by decide)) (consecutive ht θ 7 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 6) (grid ht θ 7)-
      Outer.curve (Outer.Wide13.constant 6) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=32700) (n:=33200) (C:=(Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=32700) (n:=32800) (C:=Outer.minus (Outer.Wide13.constant 7) (Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 7-Outer.curve (Outer.Wide13.cuts 7) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 4 (by decide) (by decide)
    rw [←hd 7 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 7 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 7 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide))
      (consecutive ht θ 6 (by decide) (by decide)) (consecutive ht θ 7 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 7) (grid ht θ 8)-
      Outer.curve (Outer.Wide13.constant 7) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=99400) (n:=99900) (C:=(Outer.Wide13.cuts 8)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=33400) (n:=33500) (C:=Outer.minus (Outer.Wide13.constant 8) (Outer.Wide13.cuts 8)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 8-Outer.curve (Outer.Wide13.cuts 8) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 5 (by decide) (by decide)
    rw [←hd 8 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 8 ∈ Icc (5:ℝ) 10 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 8 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide)) (grid_jump ht ho 9 (by decide) (by decide))
      (consecutive ht θ 7 (by decide) (by decide)) (consecutive ht θ 8 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s1 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 8) (grid ht θ 9)-
      Outer.curve (Outer.Wide13.constant 8) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=168400) (n:=169000) (C:=(Outer.Wide13.cuts 9)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=35100) (n:=35160) (C:=Outer.minus (Outer.Wide13.constant 9) (Outer.Wide13.cuts 9)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 9-Outer.curve (Outer.Wide13.cuts 9) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 6 (by decide) (by decide)
    rw [←hd 9 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 9 ∈ Icc (15:ℝ) 20 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 9 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 8 (by decide) (by decide)) (grid_jump ht ho 9 (by decide) (by decide)) (grid_jump ht ho 10 (by decide) (by decide))
      (consecutive ht θ 8 (by decide) (by decide)) (consecutive ht θ 9 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s3 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 9) (grid ht θ 10)-
      Outer.curve (Outer.Wide13.constant 9) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]

theorem wide_core (ht : T ∈ classical.canonical) (ho : oriented T θ) (g : Stable T (grid ht θ))
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed d θ) (hd : ∀ j : Fin 14, j ≠ 1 → j ≠ 12 → grid ht θ j = d j)
    (hr : actualReads) (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    Outer.Rows.Core (laws classical d i) T (Outer.Wide13.value i (Outer.Wide13.argument θ)) := by
  have hy : |Outer.Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have hc : Cuts d := (Outer.Wide13.family hy).cuts _ (h.moved hθ)
  have hr₁ := hd i.castSucc
    (by intro e;have := congrArg Fin.val e;change i.val = 1 at this;omega)
    (by intro e;have := congrArg Fin.val e;change i.val = 12 at this;omega)
  have hr₂ := hd i.succ
    (by intro e;have := congrArg Fin.val e;change i.val+1 = 1 at this;omega)
    (by intro e;have := congrArg Fin.val e;change i.val+1 = 12 at this;omega)
  obtain ⟨hl,hu,hw,_⟩ := physical_mean ht (consecutive ht θ i (by omega) (by omega)) (g i hi hj)
  have hm := abs_le.mp (wide_reads ht ho hθ h hd hr i hi hj)
  unfold pulse at hm
  have key : ∀ j : Fin 13, 3 ≤ j.val → j.val ≤ 9 →
      top j.succ - bottom j.castSucc ≤ 7890 := by decide +kernel
  have hx : (top i.succ:ℝ) - (bottom i.castSucc:ℝ) ≤ 7890 := by exact_mod_cast key i hi hj
  have h₁ := (hc i.castSucc).1
  have h₂ := (hc i.succ).2
  unfold Outer.Rows.coord at h₁ h₂
  rw [←hr₁] at h₁
  rw [←hr₂] at h₂
  have h₃ : leftSignal T (grid ht θ i.succ)-T (grid ht θ i.castSucc) ≤ 0.332 :=
    by linarith only [hx,hw,h₁,h₂]
  rw [laws,←hr₁,←hr₂]
  exact by_traces ht (by linarith only [hm.1,hu,h₃]) (by linarith only [hm.2,hl,h₃])
    (by linarith only [h₃])

theorem compare_of_corners (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Stable T (grid ht θ)) (hr : actualReads)
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed (template θ (grid ht θ)) θ)
    (E : corners T θ (template θ (grid ht θ))) : compare13 θ (template θ (grid ht θ)) := by
  obtain ⟨S,hm,he,hend,hv⟩ := E
  refine ⟨S,⟨hm,?_,hend⟩,hv⟩
  intro i hl hu
  have hcore := wide_core ht ho g hθ h (template_shared θ (grid ht θ)) hr i hl hu
  obtain ⟨hx,D,hd,hD⟩ := hcore
  refine ⟨?_,D,hd,?_⟩
  · filter_upwards [he i hl hu,hx] with y hy hk
    rw [hy]
    exact hk
  filter_upwards [he i hl hu,hD] with y hy hk
  rw [hy]
  exact hk

theorem five_of_corners (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (g : Stable T (grid ht θ))
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ corners T θ (template θ (grid ht θ)))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    Read.FiveDisplacements T θ (grid ht θ) := by
  refine five_of_initial hr ht ho h12 ?_ hs
  intro hθ hm
  obtain ⟨ha,hb⟩ := h13 hθ hm
  exact ⟨ha,compare_of_corners ht ho g hr hθ.le hm hb⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
/-! ### from CP59WideExtension -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 40000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ b a p q : ℝ} {c : Fin 14 → ℝ}
theorem actual_pair (ht : T ∈ classical.canonical) (s : Bool)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hl : a ∈ Icc (20:ℝ) 25) (hu : p ∈ Icc (31.59:ℝ) 32.36)
    (hb : b ∈ jumps (sideLaw s T)) (ha : a ∈ jumps (sideLaw s T))
    (hp : p ∈ jumps (sideLaw s T)) (hq : q ∈ jumps (sideLaw s T))
    (hn : Next (sideLaw s T) b a) (ho : Next (sideLaw s T) a p)
    (hm : Next (sideLaw s T) p q) :
    Nonempty (Fill.WideLift.Successive classical (orient s T) (orient s (classical.fit T))
      a p q (sideLaw s T q)) := by
  let V := sideLaw s T
  have hv : V ∈ classical.canonical := (side_valid ht s).1
  have h₁ := (r _ hv b a p ⟨by linarith only [hl.1],by linarith only [hl.2]⟩ hb ha hp hn ho).bounds
  have h₂ := (r _ hv a p q ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ ha hp hq ho hm).bounds
  have hh : 5.8 < q-p := (h₂.s6 (show p ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)).2.2.2.2.2.2.2
  have hw := w _ hv p q hu hp hq hm hh
  have hi := (outward_arc hv (h _ hv).1 (he _ hv)
    ⟨hl.1,by linarith only [hl.2]⟩ ha hp ho).1
  obtain ⟨hg,hR,hz,hj,hQ,_,hprof⟩ := outward_arc hv (h _ hv).1 (he _ hv)
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ hp hq hm
  rw [←side_fit ht s]
  refine ⟨⟨pieceAt V p,pieceAt V q,hi,hg,?_,?_,?_,?_,?_,hw.2,hz,
    (canonical_policy hv).opt q,?_,fun _ hx => (hR _ hx).le,hQ,?_⟩⟩
  · exact fun _ hx => (side_eq ht s (ho.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht s (hm.2 _ hx)).trans (piece_inner hx.2).symm
  · intro h'
    rw [piece_mean]
    obtain ⟨_,_,_,_,h₄,h₅,_⟩ := h₁.s4 h'
    exact ⟨h₄.le,h₅.le⟩
  · intro h'
    rw [piece_mean,piece_mean]
    obtain ⟨h₄,_,h₅,h₆,h₇⟩ := h₂.core h'
    exact ⟨hw.1,h₇.le,h₄.le,h₅.le,h₆.le⟩
  · intro h'
    rw [piece_mean,piece_mean]
    obtain ⟨h₄,h₅,_,h₆,_⟩ := h₂.pin (show p ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [h'.1],h'.2⟩)
    exact ⟨⟨h₄.le,h₅.le⟩,h₆.le⟩
  · rw [piece_right]
    exact (by norm_num : (4.2:ℝ) ≤ 4.6).trans hj.le
  intro _ hu' x hx
  exact (side_le ht s x).trans (incoming_from_profile hv hprof
    (by linarith only [hw.1]) hu' x hx)

theorem actual_data (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (hd : Fill.WideLift.shared c (grid ht θ)) :
    Nonempty (Fill.WideLift.Data classical T (classical.fit T) c (grid ht θ)
      (fun s => sideLaw s T (Outer.Debit.position s (grid ht θ)))) := by
  refine ⟨fun s => Classical.choice ?_⟩
  obtain ⟨b,hb,hn⟩ := before_fourth ht ho s
  obtain ⟨ha,hp,hq⟩ := outward_jumps ht ho s
  obtain ⟨h₁,h₂⟩ := grid_out ht θ s
  obtain ⟨hl,hu,_⟩ := Fill.WideLift.secondary hθ hc s
  rw [←(hd.sides s).1] at hl
  rw [←(hd.sides s).2] at hu
  rw [←(hd.sides s).1,←(hd.sides s).2]
  exact actual_pair ht s h he r w hl hu hb ha hp hq hn h₁ h₂

theorem actual_setup (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (hd : Fill.WideLift.shared c (grid ht θ)) (g : Stable T (grid ht θ)) :
    ∃ S, Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
      Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
        classical.optimum + 2*Fill.wide classical ∧
      ∀ k, EqOn (orient k S) (orient k T) (Ioo (fourth k c) (previous k c)) := by
  obtain ⟨s⟩ := actual_data ht ho h he r w hθ hc hd
  have hT := canonical_policy ht
  obtain ⟨hr,hr'⟩ := Fill.WideLift.prepared s rfl hT hθ hc true
  obtain ⟨hl,hl'⟩ := Fill.WideLift.prepared s rfl hT hθ hc false
  have h₀ (k : Bool) : ∃ t : Outer.Rows.Ray classical
      (orient k (Fill.WideLift.applied θ T c (Fill.WideLift.traceAt s)))
      (fourth k c) (previous k c) (Outer.Debit.position k c) (Fill.WideLift.constant k θ),
      t.Last13 (Fill.WideLift.topValue θ k) 49.4 := by
    obtain ⟨ha,hp,hh⟩ := Fill.WideLift.secondary hθ hc k
    obtain ⟨hx,hu,hv⟩ := Fill.WideLift.wide_positions hθ hc k
    exact (s k).selected rfl ha hp hx hh hu (fun _ hy => Fill.WideLift.on_side _ _ _ _ k hy)
  obtain ⟨l,h₁⟩ := h₀ false
  obtain ⟨v,h₂⟩ := h₀ true
  refine ⟨Fill.WideLift.applied θ T c (Fill.WideLift.traceAt s),
    ⟨Fill.both_measurable ht.1.sig ..,?_,l,v,?_,?_⟩,
    Fill.wide_extension hr' hl' hr hl hT (by norm_num [classical]),?_⟩
  · intro i hi hj
    obtain ⟨hx,D,hD,hd'⟩ := wide_core ht ho g hθ hc hd r i hi hj
    have hsame := Fill.WideLift.preserved (p:=classical) (T:=T) hθ hc
      (Fill.WideLift.traceAt s) hi hj
    refine ⟨?_,D,hD,?_⟩
    · filter_upwards [hsame,hx] with y hy hk
      rw [hy]
      exact hk
    filter_upwards [hsame,hd'] with y hy hk
    rw [hy]
    exact hk
  · rw [hc.first,neg_neg]
    exact h₁
  · rw [hc.last]
    exact h₂
  intro k
  obtain ⟨ha,hp,_⟩ := Fill.WideLift.secondary hθ hc k
  exact Fill.WideLift.identical hr hl T k (by linarith only [ha.1]) (by linarith only [hp.2])

theorem setup_of_initial (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : WideSetup θ (grid ht θ) := by
  have hs := stable_at_grid h hcore he ht ho
  refine (Read.Comparison12.wide hr ht ho (h12 (nearest_phase ht ho hr)) ?_).setup
  intro hθ hm
  obtain ⟨S,hS,hv,_⟩ := actual_setup ht ho h he hr w hθ.le hm (template_shared θ (grid ht θ)) hs
  exact ⟨h13 hθ hm,S,hS,hv⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end

/- Source module: E17TabShifts -/
@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP60Shifts that depend on `Retained`. -/
/-! ### from CP60Shifts -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {x : Fin 13 → ℝ}
  {n : Outer.Rows.Twelve.Panel}
theorem initial_start (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : actualReads)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))))
    (he : EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)))
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Start classical T (classical.fit T) θ classical.optimum (initialCuts θ (grid ht θ)) n (price12 θ) := by
  have hg : StartGeometry classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) :=
    ⟨ho.2.1,(nearest_phase ht ho hr).trans (by norm_num),initialMoved ht hv,he.first,he.next⟩
  exact hg.start hi rfl (by norm_num [classical]) (canonical_policy ht)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Trace Gain MatrixProof Outer.Ranking
def PhysicalRows := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    Reads (rankFifth T a p q)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
variable {u v m n : ℝ}
def Usable (p q m n : ℝ) := p ∈ Icc (0:ℝ) 34.5 → ∃ a, Reads (atCut p a q m n)

theorem Usable.read (h : Usable p q m n) (w : Band) (hw : w ∈ bands)
    (h₀ : w.hi ≤ 34500) (hp : w.lo ≤ 1000*p ∧ 1000*p ≤ w.hi) :
    (w.rl ≤ 1000*(q-p) ∧ 1000*(q-p) ≤ w.rh) ∧
    (w.da + w.db*p ≤ 1000000*(p-m) ∧ 1000000*(p-m) ≤ w.dc + w.dd*p) ∧
    (w.ga + w.gb*p ≤ 1000000*(n-m) ∧ 1000000*(n-m) ≤ w.gc + w.gd*p) := by
  have he : (w.hi:ℝ) ≤ 34500 := by exact_mod_cast h₀
  obtain ⟨a,ha⟩ := h ⟨by linarith only [hp.1,Nat.cast_nonneg (α:=ℝ) w.lo],
    by linarith only [hp.2,he]⟩
  obtain ⟨hr,hd,hg⟩ := ha.band w hw hp
  simp only [atCut] at hd
  rw [show (n-m)/2+(p-(n+m)/2)=p-m by ring] at hd
  exact ⟨hr,hd,hg⟩

theorem initial_rows (h : Reads (atCut θ (-p) q (-m) n)) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hp : 0 ≤ p) (hl : Usable p a m v) :
    p ∈ Icc (3.1:ℝ) 6.74 ∧ q ∈ Icc (6.49:ℝ) 10.12 ∧
    (3.1842 - 0.9846*θ ≤ m ∧ m ≤ 3.3286 - 0.9931*θ) ∧
    (3.1999 + θ ≤ n ∧ n ≤ 3.311 + 0.9926*θ) := by
  have hs := h.center ht.2
  obtain ⟨hr,hd,_⟩ := h.band post (by simp [bands]) (by
    change (0:ℕ) ≤ (1000:ℝ)*θ ∧ (1000:ℝ)*θ ≤ (3348:ℕ)
    norm_num
    constructor <;> linarith only [ht.1,ht.2])
  norm_num [atCut,post] at hs hr hd
  have hb : p ≤ 6.74 := by linarith only [hs.2.2,ht.1]
  obtain ⟨r,hr'⟩ := hl ⟨hp,by linarith only [hb]⟩
  have hg := (hr'.band near (by simp [bands]) (by
    norm_num [near,atCut]
    constructor <;> linarith only [hb,hp])).distance.1
  norm_num [atCut,near] at hg
  refine ⟨⟨?_,hb⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hs.1,hs.2.1,hr.1,hr.2,hd.1,hd.2,hg,ht.1,ht.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem left_estimates {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    |-p1-Moving.Trial.short θ 5| ≤ 0.151 ∧
    |-p2-Moving.Trial.short θ 4| ≤ 0.215 ∧
    |-p3-Moving.Trial.short θ 3| ≤ 0.295 ∧
    |-p4-Moving.Trial.short θ 2| ≤ 0.415 := by
  obtain ⟨w1,d1,g1⟩ := h1.read l1 (by simp [bands]) (by decide) (by
    norm_num [l1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [l1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read l2 (by simp [bands]) (by decide) (by
    norm_num [l2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [l2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read l3 (by simp [bands]) (by decide) (by
    norm_num [l3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [l3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [l4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_⟩
  · refine compare 5 (-66066) 1006 33 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2]
    linarith only [ht.1,ht.2,h0.1,d1.1]
  · refine compare 4 (-133725) 1036 70 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1]
  · refine compare 3 (-204564) 1090 92 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1]
  · refine compare 2 (-279917) 1163 114 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]

theorem right_estimates {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1999 + θ ≤ m0 ∧ m0 ≤ 3.311 + 0.9926*θ)
    (hx : p1 ∈ Icc (6.49:ℝ) 10.12)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    |p1-Moving.Trial.short θ 7| ≤ 0.151 ∧
    |p2-Moving.Trial.short θ 8| ≤ 0.215 ∧
    |p3-Moving.Trial.short θ 9| ≤ 0.295 ∧
    |p4-Moving.Trial.short θ 10| ≤ 0.415 := by
  obtain ⟨w1,d1,g1⟩ := h1.read r1 (by simp [bands]) (by decide) (by
    norm_num [r1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [r1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read r2 (by simp [bands]) (by decide) (by
    norm_num [r2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [r2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read r3 (by simp [bands]) (by decide) (by
    norm_num [r3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [r3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read r4 (by simp [bands]) (by decide) (by
    norm_num [r4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [r4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_⟩
  · refine compare 7 (66069) 1018 36 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2]
  · refine compare 8 (133726) 1061 69 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2]
  · refine compare 9 (204563) 1125 92 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2]
  · refine compare 10 (279932) 1205 109 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem forward (ht : T ∈ classical.canonical) (hr : PhysicalRows)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) :
    Usable p q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q) :=
  fun h => ⟨a,hr T ht a p q h ha hp hq hn hn'⟩

theorem backward (ht : T ∈ classical.canonical) (hr : PhysicalRows)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) :
    Usable (-p) (-a) (-Outer.intervalMean classical T p q) (-Outer.intervalMean classical T a p) := by
  intro hl
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have h := hr _ hv _ _ _ hl (hj _ hq) (hj _ hp) (hj _ ha)
    (next_reflected ht hn') (next_reflected ht hn)
  rw [rankFifth,mean_flip ht,mean_flip ht] at h
  exact ⟨-q,h⟩

theorem short (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) :
    Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))) := by
  let c := grid ht θ
  let M := Outer.intervalMean classical T
  have en : c 7 = θ := grid_anchor ht θ
  have he : θ ∈ Icc (0:ℝ) 3.348 := ⟨ho.2.1,Read.nearest_phase ht ho hr⟩
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  have hp : 0 ≤ -c 6 := by
    have hx : c 6 ≤ -θ := (neighbor_phase ht ho).1
    linarith only [he.1,hx]
  have h₀ : Reads (atCut θ (-(-c 6)) (c 8) (-(-M (c 6) θ)) (M θ (c 8))) := by
    rw [neg_neg,neg_neg,←en]
    have hi : c 7 ∈ Icc (0:ℝ) 34.5 := by rw [en];exact ⟨he.1,he.2.trans (by norm_num)⟩
    exact hr T ht (c 6) (c 7) (c 8) hi (hj 6 (by decide) (by decide))
      (hj 7 (by decide) (by decide)) (hj 8 (by decide) (by decide))
      (hn 6 (by decide) (by decide)) (hn 7 (by decide) (by decide))
  have hl1 : Usable (-c 6) (-c 5) (-M (c 6) (θ)) (-M (c 5) (c 6)) := by
    rw [←en]
    exact backward ht hr (hj 5 (by decide) (by decide))
      (hj 6 (by decide) (by decide)) (hj 7 (by decide) (by decide))
      (hn 5 (by decide) (by decide)) (hn 6 (by decide) (by decide))
  have hl2 : Usable (-c 5) (-c 4) (-M (c 5) (c 6)) (-M (c 4) (c 5)) := by
    exact backward ht hr (hj 4 (by decide) (by decide))
      (hj 5 (by decide) (by decide)) (hj 6 (by decide) (by decide))
      (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
  have hl3 : Usable (-c 4) (-c 3) (-M (c 4) (c 5)) (-M (c 3) (c 4)) := by
    exact backward ht hr (hj 3 (by decide) (by decide))
      (hj 4 (by decide) (by decide)) (hj 5 (by decide) (by decide))
      (hn 3 (by decide) (by decide)) (hn 4 (by decide) (by decide))
  have hl4 : Usable (-c 3) (-c 2) (-M (c 3) (c 4)) (-M (c 2) (c 3)) := by
    exact backward ht hr (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hj 4 (by decide) (by decide))
      (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
  have hr1 : Usable (c 8) (c 9) (M (θ) (c 8)) (M (c 8) (c 9)) := by
    rw [←en]
    exact forward ht hr (hj 7 (by decide) (by decide))
      (hj 8 (by decide) (by decide)) (hj 9 (by decide) (by decide))
      (hn 7 (by decide) (by decide)) (hn 8 (by decide) (by decide))
  have hr2 : Usable (c 9) (c 10) (M (c 8) (c 9)) (M (c 9) (c 10)) := by
    exact forward ht hr (hj 8 (by decide) (by decide))
      (hj 9 (by decide) (by decide)) (hj 10 (by decide) (by decide))
      (hn 8 (by decide) (by decide)) (hn 9 (by decide) (by decide))
  have hr3 : Usable (c 10) (c 11) (M (c 9) (c 10)) (M (c 10) (c 11)) := by
    exact forward ht hr (hj 9 (by decide) (by decide))
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hn 9 (by decide) (by decide)) (hn 10 (by decide) (by decide))
  have hr4 : Usable (c 11) (c 12) (M (c 10) (c 11)) (M (c 11) (c 12)) := by
    exact forward ht hr (hj 10 (by decide) (by decide))
      (hj 11 (by decide) (by decide)) (hj 12 (by decide) (by decide))
      (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  obtain ⟨hl,hu,hb,hf⟩ := initial_rows h₀ he hp hl1
  have hL := left_estimates he hb hl hl1 hl2 hl3 hl4
  have hR := right_estimates he hf hu hr1 hr2 hr3 hr4
  simp only [neg_neg] at hL
  intro i
  fin_cases i
  · exact hL.2.2.2.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.2.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.2.2.trans (by norm_num [Outer.Rows.Twelve.velocity])

theorem sides_iff (hr : PhysicalRows) : SidesOnly ↔ FirstSides := by
  constructor
  · exact fun h T ht θ ho _ => ⟨short ht ho hr,h T ht θ ho⟩
  exact fun h T ht θ ho => (h T ht θ ho (Read.nearest_phase ht ho hr)).2

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem left_means {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (hw : p1-(-θ) ≤ 8.35)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    TraceBand (-θ) p1 m0 (-Outer.Arc.value 5 (Outer.Arc.argument θ)) ∧
    TraceBand p1 p2 m1 (-Outer.Arc.value 4 (Outer.Arc.argument θ)) ∧
    TraceBand p2 p3 m2 (-Outer.Arc.value 3 (Outer.Arc.argument θ)) ∧
    TraceBand p3 p4 m3 (-Outer.Arc.value 2 (Outer.Arc.argument θ)) ∧
    p4 ∈ Icc (23.65:ℝ) 28.40 := by
  obtain ⟨w1,d1,g1⟩ := h1.read l1 (by simp [bands]) (by decide) (by
    norm_num [l1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [l1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read l2 (by simp [bands]) (by decide) (by
    norm_num [l2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [l2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read l3 (by simp [bands]) (by decide) (by
    norm_num [l3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [l3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [l4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hc0 := abs_le.mp (nominal_mean 5 (-32708) 993 25 ht (by decide +kernel))
    push_cast at hc0
    refine ⟨hw,?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,hc0.1]
    · right;linarith only [ht.1,ht.2,h0.1,hc0.1]
    linarith only [ht.1,ht.2,h0.2,hc0.2]
  · have hc1 := abs_le.mp (nominal_mean 4 (-99044) 1014 56 ht (by decide +kernel))
    push_cast at hc1
    refine ⟨by linarith only [w1.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.1]
    · right;linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,hc1.2]
  · have hc2 := abs_le.mp (nominal_mean 3 (-167943) 1059 87 ht (by decide +kernel))
    push_cast at hc2
    refine ⟨by linarith only [w2.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,hc2.1]
    · left;linarith only [hx.1,w1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,hc2.2]
  · have hc3 := abs_le.mp (nominal_mean 2 (-240817) 1124 108 ht (by decide +kernel))
    push_cast at hc3
    refine ⟨by linarith only [w3.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,hc3.1]
    · left;linarith only [hx.1,w1.1,w2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,hc3.2]
  exact ⟨by linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1],
    by linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]⟩

theorem right_means {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1999 + θ ≤ m0 ∧ m0 ≤ 3.311 + 0.9926*θ)
    (hx : p1 ∈ Icc (6.49:ℝ) 10.12)
    (hw : p1-θ ≤ 8.35)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    TraceBand θ p1 m0 (Outer.Arc.value 6 (Outer.Arc.argument θ)) ∧
    TraceBand p1 p2 m1 (Outer.Arc.value 7 (Outer.Arc.argument θ)) ∧
    TraceBand p2 p3 m2 (Outer.Arc.value 8 (Outer.Arc.argument θ)) ∧
    TraceBand p3 p4 m3 (Outer.Arc.value 9 (Outer.Arc.argument θ)) ∧
    p4 ∈ Icc (27.55:ℝ) 32.47 ∧ (|θ-phase| ≤ 0.12 → 31.37 ≤ p4) := by
  obtain ⟨w1,d1,g1⟩ := h1.read r1 (by simp [bands]) (by decide) (by
    norm_num [r1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [r1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read r2 (by simp [bands]) (by decide) (by
    norm_num [r2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [r2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read r3 (by simp [bands]) (by decide) (by
    norm_num [r3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [r3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read r4 (by simp [bands]) (by decide) (by
    norm_num [r4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [r4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hc0 := abs_le.mp (nominal_mean 6 (32717) 1000 25 ht (by decide +kernel))
    push_cast at hc0
    refine ⟨hw,?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,hc0.2]
    · right;linarith only [ht.1,ht.2,h0.1,hc0.2]
    linarith only [ht.1,ht.2,h0.2,hc0.1]
  · have hc1 := abs_le.mp (nominal_mean 7 (99045) 1033 56 ht (by decide +kernel))
    push_cast at hc1
    refine ⟨by linarith only [w1.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.2]
    · right;linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.2]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,hc1.1]
  · have hc2 := abs_le.mp (nominal_mean 8 (167937) 1089 77 ht (by decide +kernel))
    push_cast at hc2
    refine ⟨by linarith only [w2.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,hc2.2]
    · left;linarith only [hx.1,w1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,hc2.1]
  · have hc3 := abs_le.mp (nominal_mean 9 (240824) 1162 102 ht (by decide +kernel))
    push_cast at hc3
    refine ⟨by linarith only [w3.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,hc3.2]
    · left;linarith only [hx.1,w1.1,w2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,hc3.1]
  refine ⟨⟨by linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1],
    by linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]⟩,?_⟩
  intro hu
  have hb : 3.174 ≤ θ := by
    norm_num [phase,abs_le] at hu
    linarith only [hu.1]
  linarith only [hb,ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
variable {c : Fin 14 → ℝ}
theorem moment_range (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) : Means T θ (grid ht θ) ∧ Outside θ (grid ht θ) := by
  let c := grid ht θ
  let M := Outer.intervalMean classical T
  have en : c 7 = θ := grid_anchor ht θ
  have he : θ ∈ Icc (0:ℝ) 3.348 := ⟨ho.2.1,Read.nearest_phase ht ho hr⟩
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  have hp : 0 ≤ -c 6 := by
    have hx : c 6 ≤ -θ := (neighbor_phase ht ho).1
    linarith only [he.1,hx]
  have h₀ : Reads (atCut θ (-(-c 6)) (c 8) (-(-M (c 6) θ)) (M θ (c 8))) := by
    rw [neg_neg,neg_neg,←en]
    have hi : c 7 ∈ Icc (0:ℝ) 34.5 := by rw [en];exact ⟨he.1,he.2.trans (by norm_num)⟩
    exact hr T ht (c 6) (c 7) (c 8) hi (hj 6 (by decide) (by decide))
      (hj 7 (by decide) (by decide)) (hj 8 (by decide) (by decide))
      (hn 6 (by decide) (by decide)) (hn 7 (by decide) (by decide))
  have hl1 : Usable (-c 6) (-c 5) (-M (c 6) (θ)) (-M (c 5) (c 6)) := by
    rw [←en]
    exact backward ht hr (hj 5 (by decide) (by decide))
      (hj 6 (by decide) (by decide)) (hj 7 (by decide) (by decide))
      (hn 5 (by decide) (by decide)) (hn 6 (by decide) (by decide))
  have hl2 : Usable (-c 5) (-c 4) (-M (c 5) (c 6)) (-M (c 4) (c 5)) := by
    exact backward ht hr (hj 4 (by decide) (by decide))
      (hj 5 (by decide) (by decide)) (hj 6 (by decide) (by decide))
      (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
  have hl3 : Usable (-c 4) (-c 3) (-M (c 4) (c 5)) (-M (c 3) (c 4)) := by
    exact backward ht hr (hj 3 (by decide) (by decide))
      (hj 4 (by decide) (by decide)) (hj 5 (by decide) (by decide))
      (hn 3 (by decide) (by decide)) (hn 4 (by decide) (by decide))
  have hl4 : Usable (-c 3) (-c 2) (-M (c 3) (c 4)) (-M (c 2) (c 3)) := by
    exact backward ht hr (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hj 4 (by decide) (by decide))
      (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
  have hr1 : Usable (c 8) (c 9) (M (θ) (c 8)) (M (c 8) (c 9)) := by
    rw [←en]
    exact forward ht hr (hj 7 (by decide) (by decide))
      (hj 8 (by decide) (by decide)) (hj 9 (by decide) (by decide))
      (hn 7 (by decide) (by decide)) (hn 8 (by decide) (by decide))
  have hr2 : Usable (c 9) (c 10) (M (c 8) (c 9)) (M (c 9) (c 10)) := by
    exact forward ht hr (hj 8 (by decide) (by decide))
      (hj 9 (by decide) (by decide)) (hj 10 (by decide) (by decide))
      (hn 8 (by decide) (by decide)) (hn 9 (by decide) (by decide))
  have hr3 : Usable (c 10) (c 11) (M (c 9) (c 10)) (M (c 10) (c 11)) := by
    exact forward ht hr (hj 9 (by decide) (by decide))
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hn 9 (by decide) (by decide)) (hn 10 (by decide) (by decide))
  have hr4 : Usable (c 11) (c 12) (M (c 10) (c 11)) (M (c 11) (c 12)) := by
    exact forward ht hr (hj 10 (by decide) (by decide))
      (hj 11 (by decide) (by decide)) (hj 12 (by decide) (by decide))
      (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  obtain ⟨hl,hu,hb,hf⟩ := initial_rows h₀ he hp hl1
  have hlw : -c 6-(-θ) ≤ 8.35 := by
    have hv := (h₀.center he.2).2.2
    simp only [atCut,neg_neg] at hv
    linarith only [hv]
  have hrw : c 8-θ ≤ 8.35 := by
    have hv := (h₀.band post (by simp [bands]) (by
      norm_num [atCut,post]
      constructor <;> linarith only [he.1,he.2])).forward.2
    norm_num [atCut,post] at hv
    linarith only [hv]
  obtain ⟨u0,u1,u2,u3,h₁⟩ := left_means he hb hl hlw hl1 hl2 hl3 hl4
  obtain ⟨v0,v1,v2,v3,h₂,h₃⟩ := right_means he hf hu hrw hr1 hr2 hr3 hr4
  refine ⟨?_,h₁,h₂,h₃⟩
  intro i hi hj
  have heq : ∀ j : Fin 12, 2 ≤ j.val → j.val ≤ 9 →
      j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by decide +kernel
  rcases heq i hi hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u3
  · exact u2
  · exact u1
  · change TraceBand (-c 7) (-c 6) (-M (c 6) (c 7)) _
    rw [en]
    exact u0
  · change TraceBand (c 7) (c 8) (M (c 7) (c 8)) _
    rw [en]
    exact v0
  · exact v1
  · exact v2
  exact v3

theorem far_switch (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) : 34.5 < grid ht θ 12 := by
  let c := grid ht θ
  have hs := (moment_range ht ho hr).2.outgoing
  change c 11 ∈ Icc (27.55:ℝ) 32.47 at hs
  have hx : Next T (c 11) (c 12) := consecutive ht θ 11 (by decide) (by decide)
  have hl : Next T (c 10) (c 11) := consecutive ht θ 10 (by decide) (by decide)
  have hp : c 11 ∈ jumps T := grid_jump ht ho 11 (by decide) (by decide)
  have hq : c 12 ∈ jumps T := grid_jump ht ho 12 (by decide) (by decide)
  have h := hr T ht (c 10) (c 11) (c 12)
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    (grid_jump ht ho 10 (by decide) (by decide)) hp hq hl hx
  obtain ⟨h₁,_,_,h₂⟩ := h.bounds.long
    (show c 11 ∈ Icc (23.5:ℝ) 34.5 from ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
  have hc : 3.47 < Outer.intervalMean classical T (c 11) (c 12)-c 11 := h₁
  by_contra! hu
  change c 12 ≤ 34.5 at hu
  have hw : 5.6 < c 12-c 11 := h₂
  obtain ⟨hj,hn⟩ := rightN_spec ht (c 12)
  have h' := (hr T ht (c 11) (c 12) (rightN ht (c 12))
    ⟨by linarith only [hw,hs.1],hu⟩ hp hq hj hx hn).bounds
  obtain ⟨h₃,_,h₄,_,_,_,_,_⟩ := h'.s6 (show c 12 ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hw,hs.1],hu⟩)
  simp only [rankFifth,atCut] at h₃ h₄
  linarith only [hs.1,hc,h₃,h₄,hu]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
end

/- Source module: E17TabShore -/
@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP60Travel, CP60Shore that depend on `Retained`. -/
/-! ### from CP60Travel -/
open MeasureTheory ProbabilityTheory Set Filter Topology
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
variable {A : ℝ}
theorem uniform_grid (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) (g : Continuation) (i : Fin 12)
    (hi : 2 ≤ i.val) (hj : i.val ≤ 9) :
    Uniform T (grid ht θ i.castSucc.succ) (grid ht θ i.succ.succ)
      (Outer.Arc.value i (Outer.Arc.argument θ)) := by
  let c := grid ht θ
  let a := c i.castSucc.succ
  let b := c i.succ.succ
  obtain ⟨hf,hs⟩ := moment_range ht ho hr
  have hn : Next T a b := consecutive ht θ i.succ (by simp) (by simp; omega)
  have hu : a ∈ jumps T := grid_jump ht ho i.castSucc.succ (by simp) (by simp; omega)
  have hv : b ∈ jumps T := grid_jump ht ho i.succ.succ (by simp) (by simp; omega)
  have hx := hf i hi hj
  have hm : Monotone (fun k : Fin 12 => c k.succ.castSucc) :=
    Fin.monotone_iff_le_succ.mpr fun k =>
      (consecutive ht θ k.succ.castSucc (by simp) (by simp)).1.le
  by_cases hh : i.val < 6
  · have h₁ : c 3 ≤ a := hm (show (2:Fin 12) ≤ i from hi)
    have h₂ : a ≤ c 6 := hm (show i ≤ (5:Fin 12) from Nat.le_of_lt_succ hh)
    have h₃ : c 6 ≤ -θ := (neighbor_phase ht ho).1
    have h₄ : -c 3 ≤ 28.40 := hs.incoming.2
    have ha : -a ∈ Icc (0:ℝ) 41 :=
      ⟨by linarith only [h₂,h₃,ho.2.1],by linarith only [h₁,h₄]⟩
    simp only [RangeAt,decide_eq_true hh,if_true] at hx
    exact reversed ht g ha hu hv hn hx
  let j : Fin 12 := ⟨i.val+1,by omega⟩
  have h₁ : c 7 ≤ b := hm (show (6:Fin 12) ≤ j from by change 6 ≤ i.val+1;omega)
  have h₂ : b ≤ c 11 := hm (show j ≤ (10:Fin 12) from by change i.val+1 ≤ 10;omega)
  have h₃ : c 7 = θ := grid_anchor ht θ
  have h₄ : c 11 ≤ 32.47 := hs.outgoing.2
  have hb : b ∈ Icc (0:ℝ) 41 :=
    ⟨by linarith only [h₁,h₃,ho.2.1],by linarith only [h₂,h₄]⟩
  simp only [RangeAt,decide_eq_false hh,Bool.false_eq_true,if_false] at hx
  exact control ht g hb hu hv hn hx

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}
variable {s t A : ℝ}
theorem outray (ht : T ∈ classical.canonical) (g : Continuation) (hr : PhysicalRows)
    (hs : s ∈ Icc (23.5:ℝ) 32.47) (hp : p ∈ jumps T) (hj : s ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p s) (hn' : MatrixProof.Next T s q) : Outray T p s q := by
  have hc : s ∈ Icc (23.5:ℝ) 34.5 := ⟨hs.1,by linarith only [hs.2]⟩
  have hm := (hr T ht p s q ⟨by linarith only [hs.1],hc.2⟩ hp hj hq hn hn').bounds
  have hd := hm.long hc
  have hw := hm.short hs
  have hu := outgoing ht g ⟨hs.1,by linarith only [hs.2]⟩ hp hj hq hn hn'
  have hb := completed ht g ⟨by linarith only [hs.1],by linarith only [hs.2]⟩ hp hj hn
  refine ⟨hs,hn,hn',hw.1.le,hw.2.2,hb,hu.1,?_,?_⟩
  · rw [piece_mean,piece_mean,Outer.retainedLower]
    split_ifs with ha hb'
    · exact (hm.s4 ⟨by change 20 ≤ s;linarith only [hs.1],ha.le⟩).1.le
    · rw [show (7.50:ℝ)=7.5 by norm_num]
      exact (hm.s5 ⟨le_of_not_gt ha,hb'.le⟩).1.le
    exact (hm.s6 ⟨le_of_not_gt hb',hc.2⟩).1.le
  rw [piece_mean]
  exact ⟨hd.1.le,hd.2.1.le⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
/-! ### from CP60Shore -/
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}
variable {s t v m n θ : ℝ}
theorem fifth_broad (h : Usable p q m n) (hp : p ∈ Icc (29.25:ℝ) 34.5)
    (hm : 27.45 ≤ m) :
    p-m ∈ Icc (3.905:ℝ) 4.425 ∧ (33 ≤ p → 4.025 ≤ p-m) := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],hp.2⟩
  have hc : 30 ≤ p := by
    by_contra! hh
    obtain ⟨h₁,_,h₂,_⟩ := h₀.bounds.s5
      (show p ∈ Icc (25:ℝ) 30 from ⟨by linarith only [hp.1],hh.le⟩)
    simp only [atCut] at h₁ h₂
    linarith only [h₁,h₂,hm,hh]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h₀.bounds.s6 (show p ∈ Icc (30:ℝ) 34.5 from ⟨hc,hp.2⟩)
  simp only [atCut] at h₁ h₂ h₃ h₄
  refine ⟨⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩,?_⟩
  intro hl
  have he := h₀.extra tail33 (by simp [extra]) (by
    norm_num [Query.support,tail33,atCut]
    constructor <;> linarith only [hl,hp.2])
  norm_num [Fit,Outer.Ranking.read,tail33,atCut] at he
  linarith only [he.1,he.2.2.1]

theorem fifth_narrow (h : Usable p q m n) (hp : p ∈ Icc (31.1:ℝ) 32.8) :
    p-m ∈ Icc (3.969:ℝ) 4.3275 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra tail32 (by simp [extra]) (by
    norm_num [Query.support,tail32,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,tail32,atCut] at he
  exact ⟨by linarith only [he.1,he.2.2.1],by linarith only [he.2.1,he.2.2.2.1]⟩

theorem third_narrow (h : Usable p q m n) (hp : p ∈ Icc (16.49:ℝ) 17.13) :
    n-p ∈ Icc (3.38:ℝ) 3.504 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra third17 (by simp [extra]) (by
    norm_num [Query.support,third17,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,third17,atCut] at he
  exact ⟨by linarith only [he.2.2.2.2.1],by linarith only [he.2.2.2.2.2.1]⟩

theorem fourth_narrow (h : Usable p q m n) (hp : p ∈ Icc (23.65:ℝ) 24.65) :
    n-m ∈ Icc (7.43:ℝ) 7.605 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra fourth24 (by simp [extra]) (by
    norm_num [Query.support,fourth24,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,fourth24,atCut] at he
  exact ⟨by linarith only [he.1],by linarith only [he.2.1]⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem fifth_pre {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) (h5 : ∃ p6 m5, Usable p5 p6 m4 m5) :
    min (-Moving.Trial.short θ 1-0.67) 34.5 < p5 := by
  obtain ⟨w1,d1,g1⟩ := h1.read l1 (by simp [bands]) (by decide) (by
    norm_num [l1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [l1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read l2 (by simp [bands]) (by decide) (by
    norm_num [l2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [l2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read l3 (by simp [bands]) (by decide) (by
    norm_num [l3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [l3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [l4] at w4 d4 g4
  have hl : 31.46-1.197*θ ≤ m4 := by
    linarith only [ht.1,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1,g4.1]
  have hm : 27.45 ≤ m4 := by linarith only [ht.2,hl]
  have h₄ := (left_means ht h0 hx (by linarith only [hx.2,d1.2,h0.2,ht.1,ht.2]) h1 h2 h3 h4).2.2.2.2
  obtain ⟨a,h5⟩ := h5
  obtain ⟨_,h5⟩ := h5
  rcases lt_or_ge 34.5 p5 with hh|hh
  · exact lt_of_le_of_lt (min_le_right _ _) hh
  obtain ⟨a',ha'⟩ := h4 ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hw : 5.6 < p5-p4 := (ha'.bounds.short (show p4 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩)).2.1
  have h₅ := fifth_broad h5 ⟨by linarith only [hw,h₄.1],hh⟩ hm
  have hc := abs_le.mp (affine_cut 1 (-360818) 1251 140 ht (by decide +kernel))
  push_cast at hc
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rcases le_or_gt 33 p5 with h|h
  · linarith only [hl,h₅.2 h,ht.1,hc.1]
  linarith only [hl,h₅.1.1,h,hc.1]

theorem fifth_post {p3 p4 p5 p6 m2 m3 m4 m5 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (hθ : |θ-phase| ≤ 0.12)
    (h3 : Usable p3 p4 m2 m3) (h4 : Usable p4 p5 m3 m4) (h5 : Usable p5 p6 m4 m5)
    (h₄ : p4 ∈ Icc (23.65:ℝ) 28.40) (hw : p5-m4 ≤ 6.21)
    (ha : |-p3-Moving.Trial.short θ 3| ≤ 0.017) :
    |p5- -Moving.Trial.short θ 1| ≤ 0.43 := by
  have h₃ := abs_le.mp (affine_cut 3 (-204564) 1090 92 ht (by decide +kernel))
  have h₁ := abs_le.mp (affine_cut 1 (-360818) 1251 140 ht (by decide +kernel))
  push_cast at h₁ h₃
  have hlo : 3.1746 ≤ θ := by unfold phase at hθ;linarith only [(abs_le.mp hθ).1]
  rw [abs_le] at ha
  have hp : p3 ∈ Icc (16.78:ℝ) 17.04 := by
    constructor <;> linarith only [hlo,ht.2,ha.1,ha.2,h₃.1,h₃.2]
  have hm := third_narrow h3 ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  obtain ⟨_,hd,_⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [h₄.1,h₄.2])
  norm_num [l4] at hd
  have hv : p4 ∈ Icc (23.65:ℝ) 24.65 := ⟨h₄.1,by linarith only [hd.2,hm.2,hp.2]⟩
  have hg := fourth_narrow h4 hv
  obtain ⟨_,hv'⟩ := h4 ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hf : 5.6 < p5-p4 := (hv'.bounds.short (show p4 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩)).2.1
  have hb : p5 ∈ Icc (29.25:ℝ) 34.5 := ⟨by linarith only [hf,h₄.1],
    by linarith only [hw,hg.2,hm.2,hp.2]⟩
  have he := (fifth_broad h5 hb (by linarith only [hg.1,hm.1,hp.1])).1
  have hh := fifth_narrow h5 ⟨by linarith only [he.1,hg.1,hm.1,hp.1],
    by linarith only [he.2,hg.2,hm.2,hp.2]⟩
  rw [abs_le]
  constructor <;> linarith only [hlo,ht.2,ha.1,ha.2,h₃.1,h₃.2,h₁.1,h₁.2,
    hh.1,hh.2,hg.1,hg.2,hm.1,hm.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem fifth_actual (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) (g : Continuation) :
    min (-Moving.Trial.short θ 1-0.67) 34.5 < -grid ht θ 2 ∧
    (|θ-phase| ≤ 0.12 → |grid ht θ 4-Moving.Trial.short θ 3| ≤ 0.017 →
      |-grid ht θ 2- -Moving.Trial.short θ 1| ≤ 0.43) := by
  let c := grid ht θ
  let M := Outer.intervalMean classical T
  have en : c 7 = θ := grid_anchor ht θ
  have he : θ ∈ Icc (0:ℝ) 3.348 := ⟨ho.2.1,Read.nearest_phase ht ho hr⟩
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  have hp : 0 ≤ -c 6 := by
    have hx : c 6 ≤ -θ := (neighbor_phase ht ho).1
    linarith only [he.1,hx]
  have h₀ : Reads (atCut θ (-(-c 6)) (c 8) (-(-M (c 6) θ)) (M θ (c 8))) := by
    rw [neg_neg,neg_neg,←en]
    have hi : c 7 ∈ Icc (0:ℝ) 34.5 := by rw [en];exact ⟨he.1,he.2.trans (by norm_num)⟩
    exact hr T ht (c 6) (c 7) (c 8) hi (hj 6 (by decide) (by decide))
      (hj 7 (by decide) (by decide)) (hj 8 (by decide) (by decide))
      (hn 6 (by decide) (by decide)) (hn 7 (by decide) (by decide))
  have hl1 : Usable (-c 6) (-c 5) (-M (c 6) (θ)) (-M (c 5) (c 6)) := by
    rw [←en]
    exact backward ht hr (hj 5 (by decide) (by decide))
      (hj 6 (by decide) (by decide)) (hj 7 (by decide) (by decide))
      (hn 5 (by decide) (by decide)) (hn 6 (by decide) (by decide))
  have hl2 : Usable (-c 5) (-c 4) (-M (c 5) (c 6)) (-M (c 4) (c 5)) := by
    exact backward ht hr (hj 4 (by decide) (by decide))
      (hj 5 (by decide) (by decide)) (hj 6 (by decide) (by decide))
      (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
  have hl3 : Usable (-c 4) (-c 3) (-M (c 4) (c 5)) (-M (c 3) (c 4)) := by
    exact backward ht hr (hj 3 (by decide) (by decide))
      (hj 4 (by decide) (by decide)) (hj 5 (by decide) (by decide))
      (hn 3 (by decide) (by decide)) (hn 4 (by decide) (by decide))
  have hl4 : Usable (-c 3) (-c 2) (-M (c 3) (c 4)) (-M (c 2) (c 3)) := by
    exact backward ht hr (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hj 4 (by decide) (by decide))
      (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
  have hl5 : Usable (-c 2) (-c 1) (-M (c 2) (c 3)) (-M (c 1) (c 2)) :=
    backward ht hr (hj 1 (by decide) (by decide)) (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hn 1 (by decide) (by decide)) (hn 2 (by decide) (by decide))
  obtain ⟨hl,_,hb,_⟩ := initial_rows h₀ he hp hl1
  refine ⟨fifth_pre he hb hl hl1 hl2 hl3 hl4 ⟨_,_,hl5⟩,?_⟩
  intro hθ h₃
  have h₄ : -c 3 ∈ Icc (23.65:ℝ) 28.40 := (moment_range ht ho hr).2.incoming
  obtain ⟨hv,he'⟩ := side_valid ht false
  have hg (i : Fin 14) (hi : 0 < i.val) (hj' : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv he',neg_neg]
    exact hj i hi hj'
  have hu := (outgoing hv g ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
    (hg 4 (by decide) (by decide)) (hg 3 (by decide) (by decide)) (hg 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))).2.2.2
  rw [mean_flip ht] at hu
  refine fifth_post he hθ hl3 hl4 hl5 h₄ hu ?_
  rw [neg_neg]
  exact h₃

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ}
theorem shores (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) :
    ∃ u l, EastReady T (grid ht θ) θ u ∧ WestReady T (grid ht θ) θ l := by
  let c := grid ht θ
  have he := Read.nearest_phase ht ho hr
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  obtain ⟨hband,hside⟩ := moment_range ht ho hr
  have hw := hside.incoming
  have hy := hside.outgoing
  change -c 3 ∈ Icc (23.65:ℝ) 28.40 at hw
  change c 11 ∈ Icc (27.55:ℝ) 32.47 at hy
  obtain ⟨hv,hf⟩ := side_valid ht false
  have hj' (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hf,neg_neg]
    exact hj i h₁ h₂
  have hL := outray hv g hr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))
  have hR : Outray (sideLaw true T) (c 10) (c 11) (c 12) :=
    outray ht g hr ⟨by linarith only [hy.1],hy.2⟩
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hj 12 (by decide) (by decide)) (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  have hM : TraceBand (-c 4) (-c 3)
      (Outer.intervalMean classical (sideLaw false T) (-c 4) (-c 3)) (-coast θ 2) := by
    rw [mean_flip ht]
    exact hband 2 (by decide) (by decide)
  have hLL := uniform_by_branch hL.left hL.prior hM
  have hRR : Uniform (sideLaw true T) (c 10) (c 11) (coast θ 9) :=
    uniform_by_branch hR.left hR.prior (hband 9 (by decide) (by decide))
  have h₀ := short ht ho hr
  have hl : |-c 3- -Moving.Trial.short θ 2| ≤ 0.43 := by
    rw [neg_sub_neg,abs_sub_comm]
    exact (h₀ 0).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  have hu : |c 11-Moving.Trial.short θ 10| ≤ 0.43 :=
    (h₀ 7).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  have ht' := arc_interval ho.2.1 he
  obtain ⟨_,hE,_,_,hVL,hVR⟩ := arc_terminals ht'
  obtain ⟨hSL,hSR⟩ := spacing (arc_axis ht').1
  have hmin : min (Outer.Arc.location 11 (Outer.Arc.argument θ)-0.67) 34.5 = 34.5 :=
    min_eq_right (by linarith only [hE])
  obtain ⟨u,hu'⟩ := hR.filled ht hRR (by linarith only [hy.1]) hSR hu hVR (by
    rw [hmin]
    exact far_switch ht ho hr)
  obtain ⟨l,hl'⟩ := hL.filled ht hLL hw.1 hSL hl hVL (fifth_actual ht ho hr g).1
  rw [hmin] at hu'
  exact ⟨u,l,hu',hl'⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {w : ℝ}
theorem actual_strip (ht : T ∈ classical.canonical) (g : Continuation) (hr : PhysicalRows)
    (hw : w ∈ Icc (31.46:ℝ) 32.56) (hb : 31.46 ≤ b) (hd : |w-b| ≤ 0.43)
    (hs : s ∈ jumps (sideLaw false T)) (hj : w ∈ jumps (sideLaw false T))
    (hq : q ∈ jumps (sideLaw false T))
    (hn : Next (sideLaw false T) s w) (hn' : Next (sideLaw false T) w q)
    (ha : Outer.Branch (pieceAt (sideLaw false T) w) s w) (hl : 5.6 < w-s) :
    StripData T s w q b := by
  let V := sideLaw false T
  have hv := (side_valid ht false).1
  have hc : w ∈ Icc (30:ℝ) 34.5 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hm := (hr _ hv s w q ⟨by linarith only [hw.1],hc.2⟩ hs hj hq hn hn').bounds
  obtain ⟨h₁,h₂,_,_,_,h₃,h₄,h₅⟩ := hm.s6 hc
  simp only [rankFifth,atCut] at h₁ h₂ h₃ h₄ h₅
  obtain ⟨ho,ho',hrisk,_⟩ := outgoing hv g ⟨by linarith only [hw.1],hw.2⟩ hs hj hq hn hn'
  have hg : Outer.Branch (pieceAt V q) w q := ho.branch
  have hgap : 7.85 ≤ Outer.intervalMean classical (pieceAt V q) w q -
      Outer.intervalMean classical (pieceAt V w) s w := by
    rw [piece_mean,piece_mean]
    exact h₁.le
  have hoff : Outer.intervalMean classical (pieceAt V q) w q-w ≤ 4.15 := by
    rw [piece_mean]
    exact h₃.le
  have hp := (Outer.branch_incident hn.1 hn'.1 h₄.le ha hg hgap hoff).gap rfl (by
    linarith only [hw.1])
  have hlow : 7.35 ≤ pieceAt V q w-pieceAt V w w := by
    have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hw.1
    linarith only [hp.1,hx]
  have hhi : pieceAt V q w-pieceAt V w w ≤ 8.37 := by
    have hx := mean_le_end hn.1 ha
    have hy := mean_ge_start hn'.1 hg
    rw [piece_mean] at hx hy
    change Outer.intervalMean classical V w q-Outer.intervalMean classical V s w < 8.37 at h₂
    change Outer.intervalMean classical V s w ≤ pieceAt V w w at hx
    linarith only [hx,hy,h₂]
  have hw' : w+4.2 < q := by linarith only [h₅]
  have hs' : s < w-0.43 := by linarith only [hl]
  have hL : pieceAt V q w ∈ Icc (10:ℝ) 45 := by
    rw [piece_inner hn'.1]
    change V w-w ∈ Ico (1.9:ℝ) 5.85 at ho'
    constructor <;> linarith only [hw.1,hw.2,ho'.1,ho'.2]
  refine ⟨?_,h₄.le,hlow,hL⟩
  rw [show flipLaw (classical.fit T) = classical.fit V from (side_fit ht false).symm]
  have hpolicy : Remote.Policy classical (flipLaw T) (classical.fit V) := by
    rw [show classical.fit V = flipLaw (classical.fit T) from side_fit ht false]
    exact Remote.reflect_policy (Remote.canonical_policy ht)
  refine ⟨hpolicy,by norm_num [classical],hw,hb,hd,hhi,restricted ha hs'.le le_rfl,
    restricted hg le_rfl hw'.le,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (side_eq ht false (hn.2 x ⟨hs'.trans hx.1,hx.2⟩)).trans (piece_inner hx.2).symm
  · intro x hx
    have hxq := hx.2.trans hw'
    exact (side_eq ht false (hn'.2 x ⟨hx.1,hxq⟩)).trans (piece_inner hxq).symm
  · rw [piece_right]
    exact V13.Expansion.left_opt hv w
  · rw [piece_inner hn'.1]
    exact (Remote.canonical_policy hv).opt w
  · rw [piece_inner hn'.1]
    exact hrisk.le.trans (by norm_num)
  rw [piece_inner hn'.1]
  exact ⟨ho'.1,ho'.2.le⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {S : ℝ → ℝ} {u : ℝ}
theorem eligible_inner (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) (hm : Measurable S)
    (he : EqOn S T (Ioo (grid ht θ 3) (grid ht θ 11)))
    (hl : CompleteRay (leftward S) (-grid ht θ 4) (-grid ht θ 3) (west θ) (-coast θ 2) (-coast θ 0))
    (hu : CompleteRay S (grid ht θ 10) (grid ht θ 11) (east θ) (coast θ 9) (coast θ 11)) :
    Outer.Rows.Twelve.Eligible classical (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ) S := by
  let c := grid ht θ
  obtain ⟨w,hw⟩ := hl.data
  obtain ⟨v,hv⟩ := hu.data
  have h₀ : initialCuts θ c 0 = -44 := (Moving.Trial.short_ends θ).1
  have h₁ : initialCuts θ c 12 = 44 := (Moving.Trial.short_ends θ).2
  refine ⟨hm,?_,w,v,?_,?_⟩
  · intro i hi hj
    have ha : initialCuts θ c i.castSucc = c i.castSucc.succ := by
      exact if_pos (show 2 ≤ i.castSucc.val ∧ i.castSucc.val ≤ 10 by change 2 ≤ i.val ∧ i.val ≤ 10; omega)
    have hb : initialCuts θ c i.succ = c i.succ.succ := by
      exact if_pos (show 2 ≤ i.succ.val ∧ i.succ.val ≤ 10 by change 2 ≤ i.val+1 ∧ i.val+1 ≤ 10; omega)
    have hh : Monotone (fun k : Fin 12 => c k.succ.castSucc) :=
      Fin.monotone_iff_le_succ.mpr fun k =>
        (consecutive ht θ k.succ.castSucc (by simp) (by simp)).1.le
    let j : Fin 12 := ⟨i.val+1,by omega⟩
    have h₂ : c 3 ≤ c i.castSucc.succ := hh (show (2:Fin 12) ≤ i by change 2 ≤ i.val;omega)
    have h₃ : c i.succ.succ ≤ c 11 := hh (show j ≤ (10:Fin 12) by change i.val+1 ≤ 10;omega)
    rw [Outer.Rows.Twelve.laws,ha,hb]
    exact (uniform_grid ht ho hr g i (by omega) (by omega)).transfers
      (he.mono (Ioo_subset_Ioo h₂ h₃))
  · rw [h₀,neg_neg]
    exact hw
  rw [h₁]
  exact hv

theorem eligible_both (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u) (hL : WestReady T (grid ht θ) θ l) :
    Outer.Rows.Twelve.Eligible classical (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ)
      (firstTrial T θ u l) := by
  refine eligible_inner ht ho g hr (both_measurable ht.1.sig ..) ?_
    (hL.ray _ ?_) (hR.ray _ ?_)
  · intro x hx
    rw [firstTrial,both]
    split
    · have hz := hx.2.trans hR.start
      rw [half,if_pos (hz.le.trans hR.cutoff),keptValue,if_pos hz.le]
    have hz := (neg_lt_neg hx.1).trans hL.start
    rw [half,if_pos (hz.le.trans hL.cutoff),keptValue,if_pos hz.le,flipLaw,neg_neg,neg_neg]
  · intro x hx
    have hp : 0 < x := hx
    rw [leftward,firstTrial,both,if_neg (by linarith only [hp]),neg_neg,neg_neg]
  intro x hx
  rw [firstTrial,both,if_pos (show 0 < x from hx).le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ} {u : ℝ}
theorem first_fill (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u) (hL : WestReady T (grid ht θ) θ l) :
    FirstFill T (grid ht θ) θ u l := by
  obtain ⟨hl,hu,_,_,ha,hb⟩ := arc_terminals (arc_interval ho.2.1 (Read.nearest_phase ht ho hr))
  have hm := (moment_range ht ho hr).2
  have hr' : coast θ 11 < 44.74 := hb.2
  have hl' : -coast θ 0 < 44.74 := ha.2
  refine ⟨hR.prepare l _ _ hL.level.1 ⟨hL.level.2,by linarith only [hl']⟩ le_rfl,
    hL.prepare u _ _ hR.level.1 ⟨hR.level.2,by linarith only [hr']⟩ le_rfl,
    hR.bounds le_rfl hu.le hm.outgoing.1,
    hL.bounds ?_ hl.le hm.incoming.1,eligible_both ht ho g hr hR hL⟩
  change 31.22 ≤ min (-Outer.Arc.location 1 (Outer.Arc.argument θ)-0.67) 34.5
  exact le_min (by linarith only [hl]) (by norm_num)

theorem third_cost (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) {w : ℝ}
    (h : firstEnergy θ (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) false)
      (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) true) w < 1.064e-9) :
    |θ-phase| < 0.12 ∧ |grid ht θ 4-Moving.Trial.short θ 3| < 0.017 := by
  have he : θ ≤ 3.356 := (Read.nearest_phase ht ho hr).trans (by norm_num)
  have hθ := initial_phase ho.2.1 he h
  have hx : |Moving.Trial.short θ 3| ≤ 17.1 := by
    have hh := arc_weights hθ.le he 1
    rw [if_neg (by decide)] at hh
    exact hh.le
  let d := initialCuts θ (grid ht θ)
  have hn : 0 ≤ pen θ := by
    rw [pen_abs]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hm : Switches.energy (Fill.Align.portion classical θ d false)
      (Fill.Align.portion classical θ d true) w < 1.064e-9 := by
    exact lt_of_le_of_lt (le_add_of_nonneg_left hn) h
  exact ⟨hθ,displacement (Fill.Align.single12 classical θ d w 1) hm
    (by norm_num) (by norm_num) (dens171 rfl hx) (by norm_num)⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ}
theorem second_fill (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) {u : ℝ}
    (hR : EastReady T (grid ht θ) θ u)
    (hθ : |θ-phase| ≤ 0.12) (hclose : |-grid ht θ 2- -Moving.Trial.short θ 1| ≤ 0.43) :
    let c := grid ht θ
    StripData T (-c 3) (-c 2) (-c 1) (west θ) ∧
    Bounds u 34.5 (east θ) (c 11) (coast θ 11) 34.5 40.18 31.37 ∧
    Outer.Rows.Twelve.Eligible classical (initialCuts θ c) (Outer.Arc.argument θ)
      (extraTrial T θ c u) := by
  intro c
  have he := Read.nearest_phase ht ho hr
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  obtain ⟨hband,hside⟩ := moment_range ht ho hr
  have hw := hside.incoming
  change -c 3 ∈ Icc (23.65:ℝ) 28.40 at hw
  obtain ⟨hv,hf⟩ := side_valid ht false
  have hj' (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hf,neg_neg]
    exact hj i h₁ h₂
  have hL := outray hv g hr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))
  have hM : TraceBand (-c 4) (-c 3)
      (Outer.intervalMean classical (sideLaw false T) (-c 4) (-c 3)) (-coast θ 2) := by
    rw [mean_flip ht]
    exact hband 2 (by decide) (by decide)
  have hLL := control hv g
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩ (hj' 4 (by decide) (by decide))
    (hj' 3 (by decide) (by decide)) hL.left hM
  have hu : |c 11-Moving.Trial.short θ 10| ≤ 0.43 :=
    (short ht ho hr 7).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  obtain ⟨hw',hr',he',_⟩ := secondary_placement hθ he hclose hu
  have hb : 31.46 ≤ west θ := (le_trans (by norm_num) (arc_terminals (arc_interval ho.2.1 he)).1.le)
  have hm := (hr _ hv (-c 4) (-c 3) (-c 2) ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    hL.left hL.right).bounds
  have hg : 5.6 < -c 2- -c 3 := (hm.short (show -c 3 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩)).2.1
  have hd := actual_strip ht g hr hw' hb hclose
    (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide)) (hj' 1 (by decide) (by decide))
    hL.right (next_reflected ht (hn 1 (by decide) (by decide))) hL.next.branch hg
  refine ⟨hd,hR.bounds le_rfl he' hr',eligible_inner ht ho g hr (asym_meas ht.1.sig ..) ?_
    (ray_past ht hL hLL hd hw.2 ?_) (hR.ray _ ?_)⟩
  · intro x hx
    simp only [extraTrial,asym]
    split
    · have hz := hx.2.trans hR.start
      rw [half,if_pos (hz.le.trans hR.cutoff),keptValue,if_pos hz.le]
    have hwx : -x < -c 2 := (neg_lt_neg hx.1).trans hL.right.1
    have hbx : -x ≤ west θ := (neg_lt_neg hx.1).le.trans (hw.2.trans ((by norm_num : (28.40:ℝ) ≤ 31.46).trans hb))
    rw [past,if_pos hbx,keptValue,if_pos hwx.le,flipLaw,neg_neg,neg_neg]
  · intro x hx
    have hp : 0 < x := hx
    simp only [leftward,extraTrial,asym,if_neg (show ¬0 ≤ -x by linarith only [hp]),neg_neg]
  intro x hx
  simp only [extraTrial,asym,if_pos (show 0 < x from hx).le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {u w : ℝ}
theorem from_debit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u)
    (h : FirstFill T (grid ht θ) θ u l)
    (he : firstEnergy θ (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) false)
      (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) true) w < 1.064e-9) :
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) := by
  let c := grid ht θ
  let V := sideLaw false T
  let f := pieceAt V (-c 2)
  let g' := pieceAt V (-c 1)
  let L := g' (-c 2)
  refine ⟨⟨u,34.5,east θ,c 11,coast θ 11,l,u,west θ,-coast θ 0,l,stopWest θ,-c 3,
    h.right,h.left,h.boundsR,h.boundsL,h.eligible⟩,?_⟩
  intro hθ
  have hx := (third_cost ht ho hr he).2
  have hclose := (fifth_actual ht ho hr g).2 hθ.le hx.le
  obtain ⟨hd,hb,he'⟩ := second_fill ht ho g hr hR hθ.le hclose
  have hl : L ∈ Icc (10:ℝ) 45 := hd.last
  have hj : 7.35 ≤ g' (-c 2)-f (-c 2) := hd.jump
  exact ⟨u,34.5,east θ,c 11,coast θ 11,L,u,-c 2,west θ,f,g',
    hR.prepare L L 0 hl.1 ⟨le_rfl,hl.2⟩ (by norm_num),
    hd.strip,by linarith only [hj],le_rfl,hb,he'⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {n : Outer.Rows.Twelve.Panel}
/-- The first extension is already eligible at the coarse cut bounds.
Its debit localizes the third cut, after which the strip can be inserted. -/
theorem sides_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) := by
  obtain ⟨u,l,hR,hL⟩ := shores ht ho g hr
  have h := first_fill ht ho g hr hR hL
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  obtain ⟨_,hw⟩ := debit12 ho.2.1 ((Read.nearest_phase ht ho hr).trans (by norm_num))
    (initialMoved ht (short ht ho hr)) hi hfirst
  exact from_debit ht ho g hr hR h hw

theorem comparison_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Comparison12 θ (grid ht θ) :=
  comparison_initial ht (short ht ho hr) (sides_from_credit ht ho g hr hi) hi

theorem start_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Start classical T (classical.fit T) θ classical.optimum (initialCuts θ (grid ht θ)) n (price12 θ) :=
  Read.initial_start ht ho hr (short ht ho hr) (sides_from_credit ht ho g hr hi) hi

/-- All comparison policies and actual fitted-receiver expenditure bounds
are constructed here. The two remaining score tests concern the nominal
trials on the indicated physical cut vectors. -/
theorem setup_from_credit (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, credit12 θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : WideSetup θ (grid ht θ) := by
  refine Read.setup_of_initial h hcore he hr w ht ho ?_ h13
  intro hθ
  obtain ⟨_,hi⟩ := h12 hθ
  exact comparison_from_credit ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end

/- Source module: CP61Endcap_T -/
@[expose] public section

/-! The wide trial keeps the two fifth branches. They have the same
interior cuts as the physical grid, so the residual and the exit test
apply without knowing the location of either sixth cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ r a q : ℝ} {c : Fin 14 → ℝ}


def preserve13 (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :=
  ∃ S, Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
    Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
      classical.optimum + 2*Fill.wide classical ∧
    ∀ k, EqOn (orient k S) (orient k T) (Ioo (fourth k c) (previous k c))





end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
end

/- Source module: CP64TrialGrid_T -/
@[expose] public section

/-! Use the outward branch from E.16 to transport the shifted-trial
inequality to actual adjacent canonical cuts on each ray. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 50000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p c : ℝ}


/-- The only posterior upper estimate needed to use the shifted trial.
The mass ratio and outgoing gap may be used in proving this estimate. -/
def ShiftedRisk :=
  ∀ T ∈ classical.canonical, ∀ p c : ℝ, p ∈ Icc (31.59:ℝ) 32.36 →
    p ∈ jumps T → c ∈ jumps T → Next T p c → c-p ∈ Ioc (5.8:ℝ) 8.06 →
    3401*Outer.Q classical c ≤ Source.mass classical p c →
    7.28 ≤ T c-Outer.intervalMean classical T p c →
      R (classical.fit T) (Outer.intervalMean classical T p c+0.15) ≤ 0.13



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
end

/- Source module: CP63BandGrid -/
@[expose] public section

/-! A 300-interval upper sum for the middle part of the trial. The
denominators are bounded below with the integer exponential certificates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Gap Parameters
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 8500000
set_option Elab.async false

def bandBell (j : ℕ) : ℤ := Gap.Lift.e (100*(j:ℤ)^2)
def bandExp (j : ℕ) : ℤ := Gap.Lift.e (100*797^2+200*797*(14-(j:ℤ)))
def bandDen (j : ℕ) : ℤ := 29125*unit+2*bandExp j
def bandNum (j : ℕ) : ℤ := 20*bandDen j+814*29125*unit
def bandCoeff (j : ℕ) : ℤ := 10^9*(bandDen j)^2*bandBell j
def bandRaw (j : ℕ) : ℤ := 399*(bandNum j)^2*(unit:ℤ)^2
def bandAtom (j : ℕ) : ℤ := bandRaw j/bandCoeff j + 1
def bandTest (j : ℕ) : Prop :=
  0 < bandDen j ∧ 0 < bandBell j ∧ bandRaw j ≤ bandCoeff j*bandAtom j

theorem bandTests : ∀ i : Fin 300, bandTest (150+i.val) := by
  unfold bandTest
  decide +kernel

theorem bandSum_test :
    (∑ i ∈ Finset.range 300, bandAtom (150+i)) ≤ 99634000000000 := by decide +kernel

variable {z : ℝ} {j : ℕ}

theorem band_core_upper (hc : bandTest j) (hz : -tick (j+1) ≤ z) :
    trialCore z ≤ (bandNum j:ℝ)/(100*bandDen j) := by
  have hu := unit_pos
  have hd : 0 < (bandDen j:ℝ) := by exact_mod_cast hc.1
  have he : (bandExp j:ℝ)/unit ≤ Real.exp (-(7.97*(-z-0.15)-7.97^2/2)) := by
    refine le_trans (Gap.Lift.down (100*797^2+200*797*(14-(j:ℤ)))) ?_
    apply Real.exp_le_exp.mpr
    unfold tick at hz
    push_cast at hz ⊢
    linarith only [hz]
  have hm : trialOdds z*(bandExp j:ℝ) ≤ 12500*1.165*unit := by
    rw [Real.exp_neg,div_le_iff₀ hu,mul_comm _ (unit:ℝ),←div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)] at he
    unfold trialOdds
    linarith only [he]
  have hh := trialOdds_pos z
  have hw : trialOdds z/(1+trialOdds z) ≤ 29125*unit/(bandDen j:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd]
    unfold bandDen
    push_cast
    linarith only [hm]
  unfold trialCore bandNum
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ hd).mp hw]

theorem band_bell_upper (hc : bandTest j) (hz : z ≤ -tick j) :
    gaussianPDFReal 0 1 z ≤ 0.399*unit/(bandBell j:ℝ) := by
  have hu := unit_pos
  have hd : 0 < (bandBell j:ℝ) := by exact_mod_cast hc.2.1
  have he : (bandBell j:ℝ)/unit ≤ Real.exp (z^2/2) := by
    refine le_trans (Gap.Lift.down (100*(j:ℤ)^2)) ?_
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (tick_nonneg j) (by linarith only [hz] : tick j ≤ -z) 2
    unfold tick at hh
    push_cast
    linarith only [hh]
  have hn : unitFactor ≤ 0.399 := Gap.Lift.normal_high.le.trans (by norm_num)
  rw [normalize,W,zero_sub,neg_sq,neg_div,Real.exp_neg,←div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hd]
  linarith only [mul_le_mul_of_nonneg_right hn hd.le,(div_le_iff₀ hu).mp he]

theorem band_piece (hc : bandTest j) (hz : z ∈ Icc (-tick (j+1)) (-tick j)) :
    (trialCore z)^2*gaussianPDFReal 0 1 z ≤ 100*((bandAtom j:ℝ)/unit) := by
  have hu := unit_pos
  have hd : 0 < (bandDen j:ℝ) := by exact_mod_cast hc.1
  have hb : 0 < (bandBell j:ℝ) := by exact_mod_cast hc.2.1
  have hm := Int.cast_le (R:=ℝ) |>.mpr hc.2.2
  unfold bandRaw bandCoeff at hm
  push_cast at hm
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (trialCore_box z).1 (band_core_upper hc hz.1) 2)
    (band_bell_upper hc hz.2) (gaussianPDFReal_nonneg ..) (sq_nonneg _)) ?_
  rw [div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
  linarith only [hm]

def bandLine (z : ℝ) := trialCore z ^2*gaussianPDFReal 0 1 z

theorem bandLine_cont : Continuous bandLine := by
  have hc := trialCore_cont
  unfold bandLine gaussianPDFReal
  fun_prop

theorem band_one (hc : bandTest j) :
    (∫ z in -tick (j+1)..-tick j, bandLine z) ≤ (bandAtom j:ℝ)/unit := by
  have hw : -tick j - -tick (j+1) = 1/100 := by unfold tick;push_cast;ring
  refine le_trans (b:=∫ _ in -tick (j+1)..-tick j, 100*((bandAtom j:ℝ)/unit))
    (intervalIntegral.integral_mono_on (by linarith only [hw])
      (bandLine_cont.intervalIntegrable _ _) intervalIntegrable_const
      (fun _ hz => band_piece hc hz)) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,hw]
  exact le_of_eq (by ring)

theorem band_sum (n : ℕ) (hn : n ≤ 300) :
    (∫ z in -tick (150+n)..-tick 150, bandLine z) ≤
      ((∑ i ∈ Finset.range n, bandAtom (150+i) : ℤ):ℝ)/unit := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : bandTest (150+n) := bandTests ⟨n,by omega⟩
    rw [Finset.sum_range_succ,Nat.add_succ,←intervalIntegral.integral_add_adjacent_intervals
      (bandLine_cont.intervalIntegrable _ (-tick (150+n))) (bandLine_cont.intervalIntegrable _ _),
      Int.cast_add,add_div]
    rw [add_comm (∫ z in -tick (150+n+1)..-tick (150+n), bandLine z)]
    exact add_le_add (ih (by omega)) (band_one ht)

theorem band_total :
    (∫ z in Icc (-4.5:ℝ) (-1.5), trialCore z ^ 2 ∂noise) ≤ 0.099634 := by
  have he : (∫ z in Icc (-4.5:ℝ) (-1.5), trialCore z ^ 2 ∂noise) =
      ∫ z in -tick (150+300)..-tick 150, bandLine z := by
    rw [show -tick (150+300) = -4.5 by norm_num [tick],
      show -tick 150 = -1.5 by norm_num [tick],
      intervalIntegral.integral_of_le (by norm_num),Measure.restrict_congr_set (μ:=volume) Ioc_ae_eq_Icc,
      ←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
      noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator,smul_eq_mul,bandLine]
    split <;> ring
  rw [he]
  refine (band_sum 300 le_rfl).trans ?_
  refine (div_le_div_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr bandSum_test) unit_pos.le).trans ?_
  norm_num [unit]

theorem band_tail : TableBound.Q 4.5 ≤ 0.0000036 := by
  have hm := (mills_pair 4.5).1
  have he := exp_floor 20250000 24800000000000000000 (by decide +kernel)
  rw [show ((20250000:ℤ):ℝ)/2000000 = 4.5^2/2 by norm_num] at he
  push_cast at he
  have hh : TableBound.bell 4.5 ≤ 0.0000162 := by
    rw [show TableBound.bell 4.5 = unitFactor * W 4.5 0 from normalize 0 _,W,zero_sub,neg_sq,
      neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    unfold unitFactor
    linarith only [Gap.Lift.normal_high,he]
  linarith only [hm,hh]

theorem band_point (z : ℝ) :
    trialBand z ^ 2 ≤ 0.157^2 +
      (Icc (-4.5:ℝ) (-1.5)).indicator (fun z => trialCore z ^ 2) z +
      (Iic (-4.5:ℝ)).indicator (fun _ => (81:ℝ)) z +
      (Ici (4.5:ℝ)).indicator (fun _ => (81:ℝ)) z := by
  have hb := pow_le_pow_left₀ (trialBand_box z).1 (trialBand_box z).2 2
  have hm : 0 ≤ (Icc (-4.5:ℝ) (-1.5)).indicator (fun z => trialCore z ^ 2) z :=
    indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hl : 0 ≤ (Iic (-4.5:ℝ)).indicator (fun _ => (81:ℝ)) z :=
    indicator_nonneg (fun _ _ => by norm_num) z
  have hr : 0 ≤ (Ici (4.5:ℝ)).indicator (fun _ => (81:ℝ)) z :=
    indicator_nonneg (fun _ _ => by norm_num) z
  rcases le_or_gt z (-4.5) with h|h
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    linarith only [hb,hm,hr]
  rcases le_or_gt 4.5 z with h'|h'
  · rw [indicator_of_mem (mem_Ici.mpr h')]
    linarith only [hb,hm,hl]
  rw [trialBand,if_pos (show z ∈ Icc (-4.5:ℝ) 4.5 from ⟨h.le,h'.le⟩)]
  split
  next hz =>
    rw [indicator_of_mem (show z ∈ Icc (-4.5:ℝ) (-1.5) from ⟨h.le,hz⟩)]
    unfold trialCore
    linarith only [hl,hr]
  linarith only [hm,hl,hr]

theorem trialBand_upper : (∫ z, trialBand z ^ 2 ∂gaussianReal 0 1) ≤ 0.1264 := by
  have hi : Integrable (fun z => trialCore z ^2) noise := by
    exact (integrable_const (μ:=noise) ((8.34:ℝ)^2)).mono'
      ((trialCore_cont.pow 2).aestronglyMeasurable)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (trialCore_box z).1 (trialCore_box z).2 2)
  have hc := integrable_const (μ:=noise) ((0.157:ℝ)^2)
  have hm := hi.indicator (measurableSet_Icc (a:=(-4.5:ℝ)) (b:=-1.5))
  have hl := (integrable_const (μ:=noise) (81:ℝ)).indicator (measurableSet_Iic (a:=(-4.5:ℝ)))
  have hr := (integrable_const (μ:=noise) (81:ℝ)).indicator (measurableSet_Ici (a:=(4.5:ℝ)))
  have hp : Integrable (fun z => trialBand z ^2) noise := trialBand_integrable
  have he := integral_mono hp (((hc.add hm).add hl).add hr) band_point
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have hq : noise.real (Iic (-4.5)) = TableBound.Q 4.5 := by
    conv_lhs => rw [←hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-4.5) = Ici 4.5 by ext;simp]
    rfl
  erw [integral_add ((hc.add hm).add hl) hr,integral_add (hc.add hm) hl,integral_add hc hm] at he
  rw [
    integral_const,probReal_univ,smul_eq_mul,one_mul,
    integral_indicator measurableSet_Icc,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ici,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,hq,show noise.real (Ici 4.5) = TableBound.Q 4.5 from rfl] at he
  exact he.trans (by linarith only [band_tail,band_total])

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

/- Source module: CP63Shift_T -/
@[expose] public section

/-! At each physical successor, bound both far tails by an integrated
multiple of the posterior denominator. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h f g : ℝ → ℝ} {r a c μ : ℝ}

theorem charge_left (hv : Measurable T) (hm : 3e-11 ≤ Source.mass p a c)
    (hw : ∀ t < r, T t-μ ≤ -14.70) :
    Paid p T μ 0.15 (0.9994*Source.mass p a c) 0.0001 (Iic r) := by
  refine charge (a:=-7) (M:=1e-19) _ hv (by linarith only [hm]) (by norm_num) (by norm_num) ?_ ?_
  · have ht : (p.source.restrict (Iic r)).real univ ≤ 1 :=
      le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _))
        (show p.source.real univ ≤ 1 by simp)
    linarith only [hm,ht]
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with t ht htr
  exact trial_C (hw _ (lt_of_le_of_ne ht htr))

theorem charge_right (hv : Measurable T)
    (hm : 3401*Q p c ≤ Source.mass p a c)
    (hw : ∀ t > c, 6.9 ≤ T t-μ) :
    Paid p T μ 0.15 (0.9994*Source.mass p a c) 0.0035 (Ioi c) := by
  refine charge (a:=3.45) (M:=0.04) _ hv (by linarith only [hm,Q_pos p c]) (by norm_num)
    (by norm_num) ?_ ?_
  · rw [show (p.source.restrict (Ioi c)).real univ = Q p c by simp [Measure.real,Q]]
    linarith only [hm,Q_pos p c]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact trial_D (hw _ ht)

theorem PairData.query (hd : PairData p T f g r a c)
    (ht : Remote.Policy p T h)
    (hm : 3401*Q p c ≤ Source.mass p a c)
    (hl : ∀ t < r, T t-intervalMean p f a c ≤ -14.70)
    (hr : ∀ t > c, 6.9 ≤ T t-intervalMean p f a c) :
    R h (intervalMean p f a c+0.15) ≤ 0.13 := by
  have hm' := query_mass hd.sig hd.place hd.len.1.le
  have hc := charge_left hd.mt hm' hl
  have hp := charge_right hd.mt hm hr
  have hu := risk_from_shares ht (hd.prior.trans hd.next) (by linarith only [hm'] :
    0 < 0.9994*Source.mass p a c) hc hp trialBand_integrable hd.control
  refine hu.trans ?_
  have hv : (∫ z, trialBand z ^ 2 ∂noise) ≤ 0.1264 := trialBand_upper
  linarith only [hv]

end Wits.Gaussian.V14.Outer.Debit.Late
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

/- Source module: E17TabEnd_T -/
@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP61Endcap, CP63Physical, CP63Shift, CP64TrialGrid, CP64Terminal, CP65Trials, CP66SourceData that depend on `Retained`. -/
/-! ### from CP61Endcap -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ r a q : ℝ} {c : Fin 14 → ℝ}
theorem retained_exit (ht : T ∈ classical.canonical) (k : Bool)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hθ : |θ-phase| ≤ 0.00026)
    (h₁ : |r-Late.Fifth.nominal k θ| ≤ 0.00075)
    (h₂ : |a-Late.Fifth.stop k θ| ≤ 0.0615)
    (h₃ : Late.fifthError classical (orient k T) k r a θ ≤ (9.6e-7+2.8*6.14e-7)^2)
    (hj : r ∈ jumps (sideLaw k T)) (hk : a ∈ jumps (sideLaw k T))
    (hl : q ∈ jumps (sideLaw k T))
    (hn : Next (sideLaw k T) r a) (hm : Next (sideLaw k T) a q) : q < 40.81 := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hp : Remote.Policy classical (orient k T) (classical.fit V) := by
    rw [side_fit ht k]
    cases k
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  obtain ⟨h₄,h₅⟩ := Late.Fifth.displaced k hθ h₁ h₂
  have hx : a ∈ Icc (20:ℝ) 34.5 := ⟨by linarith only [h₅.1],by linarith only [h₅.2]⟩
  have hy : r ∈ Icc (20:ℝ) 34.5 := ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hprev := (outward_arc hv (h _ hv).1 (he _ hv) hy hj hk hn).1
  obtain ⟨hnext,hrisk,hcenter,hjump,_,_⟩ := outward_arc hv (h _ hv).1 (he _ hv) hx hk hl hm
  have hd := hr _ hv r a q ⟨by linarith only [hx.1],hx.2⟩ hj hk hl hn hm
  obtain ⟨hg,hg',hlow,hhigh,_⟩ := hd.bounds.pin
    (show a ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [h₅.1], h₅.2⟩)
  have hgap : Outer.intervalMean classical (pieceAt V q) a q -
      Outer.intervalMean classical (pieceAt V a) r a ∈ Icc (7.99:ℝ) 8.153 := by
    rw [piece_mean,piece_mean]
    exact ⟨hg.le,hg'.le⟩
  have hoff : Outer.intervalMean classical (pieceAt V q) a q - a ∈ Icc (3.819:ℝ) 4.029 := by
    rw [piece_mean]
    exact ⟨hlow.le,hhigh.le⟩
  have ho : classical.optimum ≤ 0.167 :=
    (Wits.Gaussian.V14.Red.classical_upper (p:=classical) (by norm_num [classical]) rfl).trans (by norm_num)
  refine Late.switch_lt hp rfl (by norm_num [classical]) ho k hθ h₁ h₂ h₃
    hnext hprev ?_ ?_ rfl hgap hoff hcenter ?_ ?_
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hm.2 _ hx)).trans (piece_inner hx.2).symm
  · intro x hx
    have hi := ordered classical.Kpos hx ((Remote.canonical_policy hv).opt q) (hp.opt x)
    rw [piece_right]
    exact (by norm_num : (4.2:ℝ) ≤ 4.6).trans (hjump.le.trans (sub_le_sub_right hi _))
  obtain ⟨y,hy,hf⟩ := Late.realizes classical hnext hm.1
  rw [←hf]
  exact (hrisk y hy).le.trans (by norm_num)

theorem exits_of_kept (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hθ : |θ-phase| ≤ 0.12)
    (hd : Fill.WideLift.sharedInterior c (grid ht θ)) (hc : Moved c (Fill.WideLift.refcut θ))
    (hi : credit13 θ c) (hs : preserve13 T θ c) :
    WideSetup θ (grid ht θ) ∧
    ∀ k, Outer.Debit.position k (grid ht θ) < 40.81 := by
  obtain ⟨S,hS,hh,hkeep⟩ := hs
  have hcost := wide_costs (p:=classical) (θ:=θ) rfl hθ hc hS hi hh
  refine ⟨⟨hθ,c,classical.optimum,_,S,hd,hc,le_rfl,le_rfl,hS,hcost⟩,?_⟩
  let w := Outer.Debit.norm classical 49.4 (Fill.WideLift.signal θ c) S
  have hprice := compare_wide (I:=classical.optimum) (θ:=θ) (c:=c) rfl hθ hc hS hcost
  have hed : 1e-7*(θ-phase)^2+Fill.WideLift.effort classical θ c w < 5.928e-15 := by
    change classical.optimum-classical.optimum+Fill.WideLift.effort classical θ c w ≤
      classical.optimum-(classical.optimum-4.324e-23+1e-7*(θ-phase)^2)+6e-20+
      2*Fill.wide classical at hprice
    linarith only [hprice,Fill.thirteen (p:=classical) rfl]
  obtain ⟨htight,hV,hw,hE⟩ := Fill.wide_phase hed
  have hcuts : Cuts c := (Outer.Wide13.family (Late.Fifth.arg htight.le)).cuts c hc
  obtain ⟨_,hadm,_⟩ := hcost.receiver
  intro k
  have hp : Remote.Policy classical (orient k T) (orient k (classical.fit T)) := by
    cases k
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  have h₄ : fourth k (grid ht θ) = fourth k c := by
    cases k
    · exact congrArg Neg.neg (hd 3 (by decide) (by decide))
    exact hd 10 (by decide) (by decide)
  have h₅ : previous k (grid ht θ) = previous k c := by
    cases k
    · exact congrArg Neg.neg (hd 2 (by decide) (by decide))
    exact hd 11 (by decide) (by decide)
  obtain ⟨h₁,h₂⟩ := Fill.WideLift.tight (p:=classical) rfl htight.le hE k
  obtain ⟨hu,hv⟩ := Late.Fifth.displaced k htight.le h₁ h₂
  have h₃ := Fill.WideLift.fifth_error (p:=classical) rfl htight.le hcuts hadm hp k
    (by linarith only [hu.1]) (by linarith only [hv.2]) (hkeep k) hV.le hw.le
  obtain ⟨hj,hk,hl⟩ := outward_jumps ht ho k
  obtain ⟨hn,hm⟩ := grid_out ht θ k
  rw [h₄] at hj hn
  rw [h₅] at hk hn hm
  exact retained_exit ht k h he hr htight.le h₁ h₂ h₃ hj hk hl hn hm

/-- Once the first wide comparison is available, its effort limits
the true fifth cuts. The tighter implication in the terminal test can
then be applied without hypotheses on the true sixth cuts. -/
theorem lower_of_setup (hr : actualReads) (w : TerminalFloor)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) (d : WideSetup θ (grid ht θ)) :
    ∀ k, 39.93 < Outer.Debit.position k (grid ht θ) := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hu,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hu hh
  intro k
  let p := previous k (grid ht θ)
  let q := Outer.Debit.position k (grid ht θ)
  have hp : p ∈ Icc (31.90:ℝ) 32.04 := Fill.WideLift.previous_price rfl hθ he hd k
  have hv := (side_valid ht k).1
  obtain ⟨h₁,h₂,h₃⟩ := outward_jumps ht ho k
  obtain ⟨hn,hm⟩ := grid_out ht θ k
  have hb := (hr _ hv _ p q ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    h₁ h₂ h₃ hn hm).bounds
  have hg : 5.8 < q-p := (hb.s6 (show p ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)).2.2.2.2.2.2.2
  exact (w _ hv p q ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ h₂ h₃ hm hg).2
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩

/-- Both orientations, with the real fifth cells in the same comparison
used for the center localization. No sixth-cut range or displacements
are among the inputs. -/
theorem actual_of_initial (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := Read.Comparison12.changed hr ht ho (h12 (nearest_phase ht ho hr))
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 hθ hm) ha
  exact Read.actual_of_wide ht ho (Read.physical_wide_rows hr ht ho d
    (fun k => ⟨lower_of_setup hr w ht ho d k,(hu k).le⟩))

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP63Physical -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {r a c k m n : ℝ}
theorem left_prior_gap (h : Reads (atCut r k a m n)) (hr : r ∈ Icc (23.55:ℝ) 32.36) :
    r-k ≤ 8.35 ∧ 7.19 ≤ n-m := by
  have hw := (h.bounds.short ⟨by change 23.5 ≤ r;linarith only [hr.1],
    by change r ≤ 32.47;linarith only [hr.2]⟩).1
  refine ⟨hw.le,?_⟩
  rcases le_or_gt r 25 with hx|hx
  · exact (h.bounds.s4 ⟨by change 20 ≤ r;linarith only [hr.1],hx⟩).1.le
  rcases le_or_gt r 30 with hy|hy
  · exact (by norm_num : (7.19:ℝ) ≤ 7.5).trans (h.bounds.s5 ⟨hx.le,hy⟩).1.le
  exact (by norm_num : (7.19:ℝ) ≤ 7.85).trans (h.bounds.s6
    ⟨hy.le,by change r ≤ 34.5;linarith only [hr.2]⟩).1.le

theorem prior_ceiling (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hr : r ∈ Icc (23.55:ℝ) 32.36)
    (hj : r ∈ jumps T) (ha : a ∈ jumps T) (hn : Next T r a) :
    leftSignal T r ≤ Outer.intervalMean classical T r a-6.77 := by
  obtain ⟨hk,hk'⟩ := leftN_spec ht r
  obtain ⟨hw,hg⟩ := left_prior_gap (hb _ ht _ r a
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ hk hj ha hk' hn) hr
  obtain ⟨_,_,b,_,v,_,_,hv,_,_,hen,hw',hi,⟨_,_,_,H,hc⟩,_⟩ := h
  have hl : 6.45 ≤ v := by linarith only [hv.start.1,hen.1.1]
  have hs := stable_late_branch ht H hi hl hc he _ r (by linarith only [hw'.2,hr.1])
    (by linarith only [hr.2]) hk hj hk'
  have hf := piece_branch ht hk' hs
  have hh := (abs_le.mp (Late.fluctuation_bound classical hk'.1 hf
    (by linarith only [hw]) (show r ∈ Icc (leftN ht r) r from ⟨hk'.1.le,le_rfl⟩))).2
  rw [Late.fluctuation,piece_right,piece_mean] at hh
  linarith only [hg,hh]

theorem actual_pair_data (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hl : a ∈ Icc (31.59:ℝ) 32.36)
    (ha : a ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T a c)
    (hw : c-a ∈ Ioc (5.8:ℝ) 8.06) :
    Late.PairData classical T (pieceAt T c) (pieceAt T a) (leftN ht a) a c ∧
    leftSignal T (leftN ht a)-Outer.intervalMean classical T a c ≤ -14.70 := by
  obtain ⟨hj,hm⟩ := leftN_spec ht a
  have hh : a ∈ Icc (0:ℝ) 34.5 := ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  obtain ⟨hu,hg⟩ := Reads.width_at (hb _ ht _ a c hh hj ha hc hm hn) hl
  have hr : leftN ht a ∈ Icc (23.55:ℝ) 32.36 :=
    ⟨by linarith only [hu,hl.1],hm.1.le.trans hl.2⟩
  have hf := (outward_arc ht h he ⟨by linarith only [hl.1],hh.2⟩ ha hc hn).1
  have hg' := (outward_arc ht h he
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ hj ha hm).1
  refine ⟨⟨rfl,(canonical_policy ht).adm.sig,hl,hw,hm.1,hu,hf,
    fun _ hx => (piece_inner hx.2).symm,hg',fun _ hx => (piece_inner hx.2).symm,?_⟩,?_⟩
  · rwa [piece_mean,piece_mean]
  linarith only [prior_ceiling ht h he hb hr hj ha hm,hg.1]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP63Shift -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a c : ℝ}
theorem shifted_bound (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hl : a ∈ Icc (31.59:ℝ) 32.36)
    (ha : a ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T a c)
    (hw : c-a ∈ Ioc (5.8:ℝ) 8.06)
    (hm : 3401*Outer.Q classical c ≤ Source.mass classical a c)
    (hu : 7.28 ≤ T c-Outer.intervalMean classical T a c) :
    R (classical.fit T) (Outer.intervalMean classical T a c+0.15) ≤ 0.13 := by
  obtain ⟨hd,hv⟩ := actual_pair_data ht h he hb hl ha hc hn hw
  rw [←piece_mean T a c]
  refine hd.query (canonical_policy ht) hm ?_ ?_
  · intro t ht'
    have hh : T t ≤ leftSignal T (leftN ht a) := le_csSup
      ((ordered_policy ht).map_bddAbove bddAbove_Iio) ⟨t,ht',rfl⟩
    rw [piece_mean]
    linarith only [hh,hv]
  intro t ht'
  rw [piece_mean]
  linarith only [hu,ordered_policy ht ht'.le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP64TrialGrid -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 50000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p c : ℝ}
theorem physical_trial (ht : T ∈ classical.canonical)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hl : p ∈ Icc (31.59:ℝ) 32.36)
    (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c)
    (hw : c-p ∈ Ioc (5.8:ℝ) 8.06) :
    Late.TrialData classical T (pieceAt T c) (classical.fit T) p c (T c)
      (T c-Outer.intervalMean classical T p c) := by
  obtain ⟨hj,hm⟩ := leftN_spec ht p
  have hd := (hr _ ht _ p c ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    hj hp hc hm hn).bounds.core hl
  obtain ⟨hg,_,_,hjump,hu,_⟩ := outward_arc ht (h _ ht).1 (he _ ht)
    ⟨by linarith only [hl.1],by linarith only [hl.2]⟩ hp hc hn
  refine ⟨canonical_policy ht,rfl,by norm_num [classical],hl,hw,hg,
    fun _ hx => (piece_inner hx.2).symm,?_,?_,?_,(canonical_policy ht).opt c,hu⟩
  · rw [piece_mean]
    exact hd.2.2.1.le
  · rw [piece_mean]
  obtain ⟨x,hx,hv⟩ := Late.realizes classical hg hn.1
  have hle := (hg.difference hx.1 le_rfl hx.2).1
  rw [hv,piece_mean,piece_right] at hle
  linarith only [hle,hjump]

theorem terminal_from_trial (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (htest : ShiftedRisk) : TerminalFloor := by
  intro T ht p c hl hp hc hn hw
  have hs : 8.06 < c-p := by
    by_contra! hh
    have hd := physical_trial ht h he hr hl hp hc hn ⟨hw,hh⟩
    have hu := htest _ ht p c hl hp hc hn ⟨hw,hh⟩ (hd.ratio0 hw.le) hd.separated
    have hf := hd.price
    rw [piece_mean] at hf
    exact (not_le_of_gt hf) hu
  exact ⟨by linarith only [hl.1,hs],fun hu => by linarith only [hu.1,hs]⟩

/-- The two implications in the terminal-cut theorem (rank, Theorem
terminal100), without any prior restriction on the intervening width. -/
theorem terminal_100 (hr : actualReads) (w : TerminalFloor)
    (ht : T ∈ classical.canonical) (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c) :
    (p ∈ Icc (31.59:ℝ) 32.36 → 39.65 < c) ∧
    (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) := by
  obtain ⟨hj,hm⟩ := leftN_spec ht p
  have aux (hl : p ∈ Icc (31.59:ℝ) 32.36) :
      39.65 < c ∧ (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) := by
    have hb := (hr _ ht _ p c ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
      hj hp hc hm hn).bounds
    have hg : 5.8 < c-p := (hb.s6 (show p ∈ Icc (30:ℝ) 34.5 from
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩)).2.2.2.2.2.2.2
    exact w _ ht p c hl hp hc hn hg
  exact ⟨fun hl => (aux hl).1,fun hl =>
    (aux ⟨by linarith only [hl.1],by linarith only [hl.2]⟩).2 hl⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP64Terminal -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
theorem shifted_risk (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) : ShiftedRisk :=
  fun _ ht => fun _ _ => shifted_bound ht (h _ ht).1 (he _ ht) hr

theorem terminal_of_rows (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) : TerminalFloor :=
  terminal_from_trial h he hr (shifted_risk h he hr)

variable {T : ℝ → ℝ} {θ p c : ℝ}
theorem terminal_100_of_rows (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical)
    (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c) :
    (p ∈ Icc (31.59:ℝ) 32.36 → 39.65 < c) ∧
    (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) :=
  terminal_100 hr (terminal_of_rows h he hr) ht hp hc hn

theorem actual_from_credit (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, credit12 θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_of_initial h hcore he hr (terminal_of_rows h he hr) ht ho ?_ h13
  intro hθ
  obtain ⟨_,hi⟩ := h12 hθ
  exact Travel.Read.comparison_from_credit ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP65Trials -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxHeartbeats 16000000
set_option maxRecDepth 46000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}
theorem changed_from_phase (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads)
    (hi : arc_credit θ (initialCuts θ (grid ht θ)) n) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  obtain ⟨u,l,hR,hL⟩ := Travel.Read.shores ht ho g hr
  have h := Travel.Read.first_fill ht ho g hr hR hL
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  have hmax : θ ≤ 3.356 := (nearest_phase ht ho hr).trans (by norm_num)
  have hm := initialMoved ht (Travel.Read.short ht ho hr)
  obtain ⟨_,hw⟩ := debit_phase ho.2.1 hmax hm hi hfirst
  have hh := Fill.initial_phase ho.2.1 hmax hw
  have he := Travel.Read.from_debit ht ho g hr hR h hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hh
  have hsecond : compare12 θ (initialCuts θ (grid ht θ)) 2.125e-11 :=
    ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩
  obtain ⟨w,hw'⟩ := debit_phase ho.2.1 hmax hm hi hsecond
  obtain ⟨_,hθ,hh'⟩ := Fill.next_phase hh.le hw'
  have hd := Fill.Align.centered12 (initialShared θ (grid ht θ)) (grid_anchor ht θ) classical w
  exact ⟨hθ,aligned ht ho hr hθ.le hmax hd hh'⟩

theorem actual_from_phase_bounds (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, arc_credit θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨_,hi⟩ := h12 (nearest_phase ht ho hr)
  obtain ⟨hθ,hm⟩ := changed_from_phase ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi
  have w := terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 hθ hm) ha
  exact Read.actual_of_wide ht ho (Read.physical_wide_rows hr ht ho d
    (fun k => ⟨lower_of_setup hr w ht ho d k,(hu k).le⟩))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem initial_paths (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ)
    (h12 : ∀ k : Fin 32, 3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcTests θ (initialCuts θ (grid ht θ)) k) :
    ∃ n, arc_credit θ (initialCuts θ (grid ht θ)) n := by
  have hv := Travel.Read.short ht ho hr
  have hl := nearest_phase ht ho hr
  obtain ⟨k,ha,hb,_⟩ := cover_twelve (p:=classical) rfl ho.2.1
    (hl.trans (by norm_num [phase]))
  exact ⟨k,arcTests_credit (initialMoved ht hv) hv k ha hb (h12 k ha hb)⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
/-! ### from CP66SourceData -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 11000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem actual_from_paths (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcTests θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wideTests θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) :=
  actual_from_phase_bounds h hcore he hr ht ho
    (fun hh => initial_paths hr ht ho (h12 hh))
    (fun hh hc => wide_paths hh hc (h13 hh hc))

theorem actual_from_observations (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arc_observations θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wide_observations θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_from_paths h hcore he hr ht ho ?_ ?_
  · intro hh k hl hu
    exact Moving.Matrix.arc_observed (p:=classical) rfl (Travel.Read.short ht ho hr) k hl hu (h12 hh k hl hu)
  intro hh hc k hl hu
  exact Moving.Matrix.wide_observed (p:=classical) rfl (hh.le.trans (by norm_num))
    (changed_speed hc hh.le) k (h13 hh hc k hl hu)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem actual_from_source_rows (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hi : Rule.Block.Half.InteriorArc) (ha : ArcData) (hw : WideData)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcRows θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wideRows θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_from_observations h hcore he hr ht ho ?_ ?_
  · intro hh k hl hu
    exact ha.observations (Travel.Read.short ht ho hr) k hl hu (h12 hh k hl hu)
  intro hh hc k hl hu
  exact hw.observations hi (changed_speed hc hh.le) (hh.le.trans (by norm_num)) k (h13 hh hc k hl hu)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
end
