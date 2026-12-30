/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14InlineTransferMills


public import WitsBenchmark.V14InlineTransferStripPrice

public import WitsBenchmark.V14InlineTransferZEnvSixth_M

public import WitsBenchmark.V14InlineTransferCutSpeed_M
public import Wits.BoxConclusions

public import WitsBenchmark.V14InlineTransferXLift
public import WitsBenchmark.V14OuterE22Interior

public import WitsBenchmark.V14OuterTangent

/- Source module: V14InlineTransferSeries -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open TableBound
def series4 (x : ℝ) := bell x/x - bell x/x^3 + 3*(bell x/x^5) -
  15*(bell x/x^7) + 105*(bell x/x^9)
def series6 (x : ℝ) := series4 x - 945*(bell x/x^11) + 10395*(bell x/x^13)
def series7 (x : ℝ) := series6 x - 135135*(bell x/x^15)

theorem mills4 {x : ℝ} (hx : 0 < x) : TableBound.Q x ≤ series4 x := by
  have h₀ := rem_step 0 hx
  have h₂ := rem_step 2 hx
  have h₄ := rem_step 4 hx
  have h₆ := rem_step 6 hx
  have h₈ := rem_step 8 hx
  norm_num [rem₀] at h₀ h₂ h₄ h₆ h₈
  unfold series4
  linarith only [h₀,h₂,h₄,h₆,h₈,rem_nn 10 hx]

theorem mills67 {x : ℝ} (hx : 0 < x) : TableBound.Q x ∈ Icc (series7 x) (series6 x) := by
  have h₀ := rem_step 0 hx
  have h₂ := rem_step 2 hx
  have h₄ := rem_step 4 hx
  have h₆ := rem_step 6 hx
  have h₈ := rem_step 8 hx
  have h₁₀ := rem_step 10 hx
  have h₁₂ := rem_step 12 hx
  have h₁₄ := rem_step 14 hx
  norm_num [rem₀] at h₀ h₂ h₄ h₆ h₈ h₁₀ h₁₂ h₁₄
  unfold series7 series6 series4
  constructor <;> linarith only
    [h₀,h₂,h₄,h₆,h₈,h₁₀,h₁₂,h₁₄,rem_nn 14 hx,rem_nn 16 hx]

theorem ray_mills {x : ℝ} (hx : 0 < x) :
    TableBound.Q x ≤ bell x*(1-x⁻¹^2+3*x⁻¹^4-15*x⁻¹^6+105*x⁻¹^8)/x := by
  refine (mills4 hx).trans_eq ?_
  unfold series4
  field_simp [hx.ne']

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferRayMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Central TableBound

theorem state_noise (x : ℝ) :
    classical.source.real (Ici x) = TableBound.Q (x/5) := by
  have he : (fun z => classical.σ*z) ⁻¹' Ici x = Ici (x/5) := by
    ext z
    change x ≤ 5*z ↔ x/5 ≤ z
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5),mul_comm]
  rw [←rescaled classical,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici,he]
  rfl

theorem state_bell (x : ℝ) : bell (x/5) = 5*dens classical x := by
  rw [bell_eq,Quad.shape,Local.Numbers.source_density (p:=classical) rfl x,
    show (x/5)^2/2=x^2/50 by ring,exp_neg]
  ring

theorem state_floors :
    1.0544e-10 ≤ dens classical 31.9722 ∧ 5.5403e-16 ≤ dens classical 40.3738 ∧
    5.55e-16 ≤ dens classical 40.37167 := by
  refine ⟨le_trans ?_ (strip_floor (n:=5111108) (m:=60293976649)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8150219) (m:=2886720336)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8149359) (m:=2889203987)
    (by norm_num) (by decide +kernel))⟩ <;> norm_num

theorem state_caps :
    dens classical 40.36 ≤ 5.67e-16 ∧ dens classical 49.4 ≤ 5.08e-23 := by
  exact ⟨strip_upper (n:=32578592) (m:=14083225854629477312199)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num),
    strip_upper (n:=48807200) (m:=157288488346168788226748883118)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩

theorem tail_floors :
    8.055e-11 ≤ classical.source.real (Ici 31.9722) ∧
    3.379e-16 ≤ classical.source.real (Ici 40.3738) := by
  rw [state_noise,state_noise]
  constructor
  · apply le_trans _ (mills67 (by norm_num : (0:ℝ) < 31.9722/5)).1
    unfold series7 series6 series4
    rw [state_bell]
    have h := state_floors.1
    norm_num at h ⊢
    linarith only [h]
  apply le_trans _ (mills67 (by norm_num : (0:ℝ) < 40.3738/5)).1
  unfold series7 series6 series4
  rw [state_bell]
  have h := state_floors.2.1
  norm_num at h ⊢
  linarith only [h]

theorem tail_caps :
    classical.source.real (Ici 40.36) < 3.5e-16 ∧
    classical.source.real (Ici 49.4) < 3e-23 := by
  rw [state_noise,state_noise]
  constructor
  · apply lt_of_le_of_lt (mills4 (by norm_num : (0:ℝ) < 40.36/5))
    unfold series4
    rw [state_bell]
    have h := state_caps.1
    norm_num at h ⊢
    linarith only [h]
  apply lt_of_le_of_lt (mills4 (by norm_num : (0:ℝ) < 49.4/5))
  unfold series4
  rw [state_bell]
  have h := state_caps.2
  norm_num at h ⊢
  linarith only [h]

theorem subtract_mass {a b : ℝ} (hab : a ≤ b) :
    classical.source.real (Ico a b) =
      classical.source.real (Ici a)-classical.source.real (Ici b) := by
  have h : Ici a = Ico a b ∪ Ici b := by
    ext x
    simp only [mem_union,mem_Ici,mem_Ico]
    constructor
    · intro hx
      rcases lt_or_ge x b with g|g
      · exact Or.inl ⟨hx,g⟩
      exact Or.inr g
    rintro (⟨hx,_⟩|hx)
    · exact hx
    exact hab.trans hx
  rw [h,measureReal_union (s₁:=Ico a b) (s₂:=Ici b) (Set.disjoint_left.mpr fun _ hx hy => not_le.mpr hx.2 hy)
    measurableSet_Ici,add_sub_cancel_right]

theorem two_cells {x y : ℝ} (hx : x ∈ Icc (31.9720:ℝ) 31.9722)
    (hy : y ∈ Icc (40.3696:ℝ) 40.3738) :
    8.05e-11 ≤ classical.source.real (Ico x y) ∧
    3.378e-16 ≤ classical.source.real (Ico y 49.4) := by
  have hh : Antitone (fun t => classical.source.real (Ici t)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  rw [subtract_mass (by linarith only [hx.2,hy.1] : x ≤ y),
    subtract_mass (by linarith only [hy.2] : y ≤ 49.4)]
  constructor
  · linarith only [tail_floors.1,hh hx.2,tail_caps.1,
      hh (show 40.36 ≤ y by linarith only [hy.1])]
  linarith only [tail_floors.2,hh hy.2,tail_caps.2]

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferNominal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Central Reference

theorem nominal_distance {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (i : Fin 6) (b : Bool) :
    |pinnedCut i b θ-signedCut i b| ≤ 5.1e-8 := by
  let J := Icc (phase-0.003) (phase+0.003)
  have hd (x) (hx : x ∈ J) : ‖deriv (pinnedCut i b) x‖ ≤ 1.34 := by
    rw [Real.norm_eq_abs]
    exact (cut_speed (θ:=x) (abs_le.mpr
      ⟨by unfold J phase at hx;linarith only [hx.1],
       by unfold J phase at hx;linarith only [hx.2]⟩) (cutIndex i b)).le
  have h₀ : phase ∈ J := ⟨by linarith,by linarith⟩
  have hθ : θ ∈ J := ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  have hw := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => pin_differentiable i b x) hd (convex_Icc _ _) h₀ hθ
  simp only [Real.norm_eq_abs] at hw
  have he : (deltaN i:ℝ)/10^15 ≤ 3e-9 := by fin_cases i <;> norm_num [deltaN]
  linarith only [abs_sub_le (pinnedCut i b θ) (pinnedCut i b phase) (signedCut i b),
    hw,he,h,anchor_gap i b]

theorem nominal_abs {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (i : Fin 6) (b : Bool) :
    |pinnedCut i b θ| ≤ anchorCut i+5.1e-8 := by
  linarith only [abs_sub_abs_le_abs_sub (pinnedCut i b θ) (signedCut i b),
    signed_abs i b, nominal_distance h i b]

theorem cut4 : cutNat 4 = 31972096890738547893227906874440850 := by decide +kernel
theorem cut5 : cutNat 5 = 40371663110923566403157801297064190 := by decide +kernel

theorem nominal_floors {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (b : Bool) :
    1.05e-10 < dens classical (pinnedCut 4 b θ) ∧
    5.55e-16 ≤ dens classical (pinnedCut 5 b θ) := by
  constructor
  · refine lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) state_floors.1) (strip_radial ?_)
    apply le_trans (nominal_abs h 4 b)
    rw [cut_eq]
    norm_num [cut4,cut5,abs_div]
  refine le_trans state_floors.2.2 (strip_radial ?_)
  apply le_trans (nominal_abs h 5 b)
  rw [cut_eq]
  norm_num [cut4,cut5,abs_div]

theorem start_intervals {θ x y : ℝ} (h : |θ-phase| ≤ 3.45e-8) (b : Bool)
    (hx : |x-pinnedCut 4 b θ| ≤ Fine.rad 0/sqrt 1.05e-10)
    (hy : |y-pinnedCut 5 b θ| ≤ Fine.rad 0/sqrt 5.55e-16) :
    |x| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |y| ∈ Icc (40.3696:ℝ) 40.3738 := by
  have hd (i : Fin 6) (z : ℝ) :
      |(|z| - anchorCut i)| ≤ |z-pinnedCut i b θ|+5.1e-8 := by
    rw [←signed_abs i b]
    exact (abs_abs_sub_abs_le _ _).trans
      ((abs_sub_le z (pinnedCut i b θ) (signedCut i b)).trans
        (add_le_add le_rfl (nominal_distance h i b)))
  have h₁ := hd 4 x
  have h₂ := hd 5 y
  rw [cut_eq,abs_le] at h₁ h₂
  norm_num [cut4,cut5,abs_div] at h₁ h₂
  exact ⟨⟨by linarith only [h₁.1,hx,start_bounds.1],by linarith only [h₁.2,hx,start_bounds.1]⟩,
    ⟨by linarith only [h₂.1,hy,start_bounds.2],by linarith only [h₂.2,hy,start_bounds.2]⟩⟩

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Local13 Debit Rows Rows.Thirteen Central
namespace LiftCost

def M (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 3.378e-16 else 8.05e-11
def region (c : Fin 14 → ℝ) (k : Fin 4) :=
  Ioc (c (row k).castSucc) (c (row k).succ)
def law (c : Fin 14 → ℝ) (k : Fin 4) := ProbabilityTheory.cond classical.source (region c k)
variable {c : Fin 14 → ℝ} {θ w b : ℝ}

theorem M_pos (k : Fin 4) : 0 < M k := by unfold M;split <;> norm_num

theorem free_floor (j : Fin 11) : 0 < dens classical (refcut θ (free j)) :=
  gaussianPDFReal_pos _ _ _ classical.Vpos

theorem starts (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ Fine.rad b) (hb : 0 ≤ b) (d : Bool) :
    |c (cutIndex 4 d)| ∈ Icc (31.9720:ℝ) 31.9722 ∧
    |c (cutIndex 5 d)| ∈ Icc (40.3696:ℝ) 40.3738 := by
  have hw : Fine.size (V classical θ c) w ≤ Fine.rad 0 := hr.trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (by norm_num;linarith only [hb])))
  have hh {i : Fin 6} {F : ℝ} (hF : 0 < F) (hd : F ≤ dens classical (pinnedCut i d θ))
      (he : ∃ j, cutIndex i d = free j) :
      |c (cutIndex i d)-pinnedCut i d θ| ≤ Fine.rad 0 / sqrt F := by
    obtain ⟨j,hj⟩ := he
    change F ≤ dens classical (refcut θ (cutIndex i d)) at hd
    change |c (cutIndex i d)-refcut θ (cutIndex i d)| ≤ _
    rw [hj] at hd ⊢
    exact cut_error (free_floor (θ:=θ)) hF j hd (Lift13.squared classical θ c).symm.le hw
  refine start_intervals hθ d (hh (by norm_num) (nominal_floors hθ d).1.le ?_)
    (hh (by norm_num) (nominal_floors hθ d).2 ?_) <;> cases d <;> decide +kernel

theorem reflect_mass (x y : ℝ) :
    classical.source.real (Ioc x y) = classical.source.real (Ico (-y) (-x)) := by
  rw [measureReal_def,measureReal_def]
  congr 1
  have hs := Measure.map_apply (μ:=classical.source) (f:=fun x : ℝ => -x) measurable_neg
    (measurableSet_Ico (a:=-y) (b:=-x))
  have he : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  rw [he] at hs
  rw [hs]
  congr 1
  ext t
  simp [mem_Ico,mem_Ioc,and_comm]

theorem swap_mass (x y : ℝ) :
    classical.source.real (Ioc x y) = classical.source.real (Ico x y) := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  exact measureReal_congr (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)

theorem lower_mass (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ Fine.rad b) (hb : 0 ≤ b) (k : Fin 4) :
    M k ≤ classical.source.real (region c k) := by
  have hl : |c 2| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |c 1| ∈ Icc (40.3696:ℝ) 40.3738 :=
    starts hθ hr hb false
  have hu : |c 11| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |c 12| ∈ Icc (40.3696:ℝ) 40.3738 :=
    starts hθ hr hb true
  have hp := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have h₁ : c 1 ≤ 0 := (hp 1).2.trans (by
    rw [show top 1 = -39760 by decide +kernel];norm_num [coord])
  have h₂ : c 2 ≤ 0 := (hp 2).2.trans (by
    rw [show top 2 = -31470 by decide +kernel];norm_num [coord])
  have h₃ : 0 ≤ c 11 := le_trans (by
    rw [show bottom 11 = 31470 by decide +kernel];norm_num [coord]) (hp 11).1
  have h₄ : 0 ≤ c 12 := le_trans (by
    rw [show bottom 12 = 39760 by decide +kernel];norm_num [coord]) (hp 12).1
  rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at hl
  rw [abs_of_nonneg h₃,abs_of_nonneg h₄] at hu
  fin_cases k
  · change 3.378e-16 ≤ classical.source.real (Ioc (c 0) (c 1))
    rw [reflect_mass,hc.1,neg_neg]
    exact (two_cells hl.1 hl.2).2
  · change 8.05e-11 ≤ classical.source.real (Ioc (c 1) (c 2))
    rw [reflect_mass]
    exact (two_cells hl.1 hl.2).1
  · change 8.05e-11 ≤ classical.source.real (Ioc (c 11) (c 12))
    rw [swap_mass]
    exact (two_cells hu.1 hu.2).1
  change 3.378e-16 ≤ classical.source.real (Ioc (c 12) (c 13))
  rw [swap_mass,hc.2.1]
  exact (two_cells hu.1 hu.2).2
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
end
end
