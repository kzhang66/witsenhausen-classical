/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathKMeasure_M



public import WitsBenchmark.V13EndPathWGaussian_M
public import WitsBenchmark.V13EndPathKSecond

/- Source module: V14PhaseEllipseSlice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
namespace Ellipse

variable {a b c x y : ℝ}

theorem cell_peak (hab : a ≤ b) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, |c| ≤ |x|) ∧
    ∀ x ∈ Icc (a-9.5) (b+9.5), |c| ≤ |x|+9.5 := by
  rcases le_or_gt 0 a with ha|ha
  · refine ⟨a,⟨le_rfl,hab⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonneg ha]
      exact hx.1.trans (le_abs_self _)
    intro x hx
    rw [abs_of_nonneg ha]
    linarith only [hx.1,le_abs_self x]
  rcases le_or_gt b 0 with hb|hb
  · refine ⟨b,⟨hab,le_rfl⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonpos hb]
      linarith only [hx.2,neg_le_abs x]
    intro x hx
    rw [abs_of_nonpos hb]
    linarith only [hx.2,neg_le_abs x]
  refine ⟨0,⟨ha.le,hb.le⟩,fun _ _ => by simp,fun x _ => ?_⟩
  rw [abs_zero]
  positivity

theorem peak_slice (hab : 0.1 ≤ b-a) (hc : c ∈ Icc a b) :
    ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), |x-c| ≤ 0.1 := by
  refine ⟨max a (c-0.1),le_max_left _ _,?_,?_⟩
  · exact add_le_of_le_sub_right (max_le (by linarith only [hab]) (sub_le_sub_right hc.2 _))
  intro x hx
  have hu : max a (c-0.1) ≤ c := max_le hc.1 (by linarith)
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hu,le_max_right a (c-0.1)]

theorem peak_max (h : |c| ≤ |x|) : sourcePdf x ≤ sourcePdf c := by
  have hh : c^2 ≤ x^2 := sq_le_sq.mpr h
  unfold sourcePdf sourceShape
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hh]))
    (div_nonneg norm_pos.le (by norm_num))

theorem peak_floor (hc : |c| ≤ 50) (hx : |x| ≤ 50) (hd : |x-c| ≤ 0.1) :
    0.8*sourcePdf c < sourcePdf x := by
  have hh : |(x-c)*(x+c)| ≤ 0.1*(50+50) := by
    rw [abs_mul]
    exact mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hx hc)) (abs_nonneg _) (by norm_num)
  have he : 0.8 < Real.exp (-(x^2/50)- -(c^2/50)) := by
    have h₁ : 0.8 < Real.exp (-0.2) := by
      linarith only [Real.add_one_lt_exp (by norm_num : (-0.2:ℝ) ≠ 0)]
    exact h₁.trans_le (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh).2]))
  have hb := mul_lt_mul_of_pos_right he (sourcePdf_pos c)
  have eq : Real.exp (-(x^2/50)- -(c^2/50)) * sourcePdf c = sourcePdf x := by
    unfold sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  exact hb.trans_eq eq

theorem slice (ha : -50 ≤ a) (hb : b ≤ 50) (hab : 0.1 ≤ b-a) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, sourcePdf x ≤ sourcePdf c) ∧
      (∀ x ∈ Icc (a-9.5) (b+9.5), |c| ≤ |x|+9.5) ∧
      ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), 0.8*sourcePdf c < sourcePdf x := by
  obtain ⟨c,hc,h₁,h₂⟩ := cell_peak (by linarith only [hab] : a ≤ b)
  obtain ⟨l,hl,hr,hd⟩ := peak_slice hab hc
  refine ⟨c,hc,fun x hx => peak_max (h₁ x hx),h₂,l,hl,hr,?_⟩
  intro x hx
  exact peak_floor (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans (hl.trans hx.1),hx.2.trans (hr.trans hb)⟩) (hd x hx)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseCompare_M -/
@[expose] public section

/-! ### V14PhaseEllipseCompare -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {a b c x y u : ℝ} {Z U : ℂ}

def sourceInflation : ℝ := 50*9.5/25+13.3^2/50
def likelihoodInflation : ℝ := (1.81+0.20)*29+(0.20^2+1.81^2)/2

def sourceEnvelope (Z : ℂ) := unitFactor/5 * Real.exp (-((Z.re^2-Z.im^2)/50))
def kernelEnvelope (y : ℝ) (U : ℂ) := gauss (y-U.re) * Real.exp (U.im^2/2)

theorem source_compare (hc : |c| ≤ 50) (hx : |c| ≤ |Z.re|+9.5) (hy : |Z.im| ≤ 13.3) :
    sourceEnvelope Z ≤ Real.exp sourceInflation * sourcePdf c := by
  have hd : c^2-Z.re^2 ≤ 2*50*9.5 := by
    rcases le_or_gt |c| |Z.re| with h|h
    · linarith only [sq_le_sq.mpr h]
    have hh := mul_le_mul (show |c|-|Z.re| ≤ 9.5 by linarith only [hx])
      (show |c|+|Z.re| ≤ 100 by linarith only [hc,h]) (by positivity) (by norm_num)
    rw [sub_mul, mul_add, mul_add] at hh
    nlinarith only [hh,sq_abs c,sq_abs Z.re]
  have hh : Z.im^2 ≤ 13.3^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 13.3)];exact hy)
  rw [sourceEnvelope,sourcePdf,sourceShape,mul_left_comm (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
  unfold sourceInflation
  linarith only [hd,hh]

theorem signal_compare (ha : |y-a| ≤ 29) (hu : |u-a| ≤ 0.20) (hz : ‖U-(a:ℂ)‖ ≤ 1.81) :
    kernelEnvelope y U ≤ Real.exp likelihoodInflation * gauss (y-u) := by
  have hr : |U.re-a| ≤ 1.81 := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans hz
  have hi : |U.im| ≤ 1.81 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm _).trans hz
  have hm : (U.re-u)*(y-a) ≤ (1.81+0.20)*29 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub_le U.re a u).trans
      (add_le_add hr (by rwa [abs_sub_comm]))) ha (abs_nonneg _) (by norm_num)
  have h₁ : U.im^2 ≤ 1.81^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.81)];exact hi)
  have h₂ : (u-a)^2 ≤ 0.20^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.20)];exact hu)
  rw [kernelEnvelope,gauss,gauss,mul_assoc,mul_left_comm (Real.exp likelihoodInflation),
    ←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) norm_pos.le
  unfold likelihoodInflation
  linarith only [hm,h₁,h₂,sq_nonneg (U.re-a)]

theorem combined_inflation :
    4.53 * Real.exp sourceInflation * Real.exp likelihoodInflation <
      0.04 * Real.exp 88 := by
  have he : 4.53 < 0.04*Real.exp 5 := by
    have hh : (2.7:ℝ)^5 ≤ Real.exp 5 := by
      rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
    linarith only [hh]
  rw [mul_assoc,←Real.exp_add]
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by norm_num [sourceInflation,likelihoodInflation])) (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseEndpoint -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def damp (y : ℝ) := Real.exp (0.002*(|y|+50))

variable {a b c x u t y : ℝ}

theorem damp_pos (y : ℝ) : 0 < damp y := Real.exp_pos _

theorem damp_mesh (hy : |y| ≤ 57) : damp y ≤ 2 := by
  unfold damp
  refine (Real.exp_le_exp.mpr
    (show 0.002*(|y|+50) ≤ 0.214 by linarith only [hy])).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem bell_ratio (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hd : |u-t| ≤ 0.001) (y : ℝ) :
    gauss (y-u) ≤ damp y * gauss (y-t) := by
  have hs : |y-(u+t)/2| ≤ |y|+45 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le u t,hu,ht]
  have he : (u-t)*(y-(u+t)/2) ≤ 0.001*(|y|+45) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [gauss,gauss,damp,mul_left_comm (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [he,abs_nonneg y])) norm_pos.le

theorem point_ratio (hc : |c| ≤ 50) (hx : |x| ≤ 50) (hcx : |x-c| ≤ 0.01)
    (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hd : |u-t| ≤ 0.001) (y : ℝ) :
    sourcePdf c * gauss (y-u) ≤ 1.25*damp y*(sourcePdf x*gauss (y-t)) := by
  have hp := peak_floor hc hx (hcx.trans (by norm_num))
  have h₁ : sourcePdf c ≤ 1.25*sourcePdf x := by linarith only [hp]
  have h₂ := bell_ratio hu ht hd y
  have h₃ : 0 < gauss (y-u) := mul_pos norm_pos (Real.exp_pos _)
  exact (mul_le_mul h₁ h₂ h₃.le (le_trans (sourcePdf_pos _).le h₁)).trans_eq (by ring)

theorem edge_slice (hl : 0.01 ≤ b-a) (hc : c=a ∨ c=b) :
    c ∈ Icc a b ∧ ∃ l, a ≤ l ∧ l+0.01 ≤ b ∧ ∀ x ∈ Icc l (l+0.01), |x-c| ≤ 0.01 := by
  have h : a ≤ b := by linarith only [hl]
  rcases hc with h'|h'
  · subst c
    refine ⟨⟨le_rfl,h⟩,_,le_rfl,by linarith only [hl],?_⟩
    intro x hx
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  subst c
  refine ⟨⟨h,le_rfl⟩,b-0.01,by linarith only [hl],by linarith,?_⟩
  intro x hx
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem continuous_ratio {p : ℝ → ℝ} (hp : Continuous p)
    (ha : -50 ≤ a) (hb : b ≤ 50) (hl : 0.01 ≤ b-a)
    (hc : c=a ∨ c=b) (hs : ∀ x ∈ Icc a b, |p x| ≤ 45)
    (hu : ∀ x ∈ Icc a b, |x-c| ≤ 0.01 → |p c-p x| ≤ 0.001) (y : ℝ) :
    sourcePdf c*gauss (y-p c) ≤
      125*damp y * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨hc',l,h₁,h₂,h₃⟩ := edge_slice hl hc
  let f := fun x => sourcePdf x*gauss (y-p x)
  have hf : Continuous f := by unfold f sourcePdf sourceShape gauss;fun_prop
  have hpos (x) : 0 ≤ f x := (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le
  have h₀ : l ≤ l+0.01 := by linarith
  have hr : ∀ x ∈ Icc l (l+0.01), f c ≤ 1.25*damp y*f x := by
    intro x hx
    have hh : x ∈ Icc a b := ⟨h₁.trans hx.1,hx.2.trans h₂⟩
    exact point_ratio (abs_le.mpr ⟨ha.trans hc'.1,hc'.2.trans hb⟩)
      (abs_le.mpr ⟨ha.trans hh.1,hh.2.trans hb⟩) (h₃ x hx)
      (hs c hc') (hs x hh) (hu x hh (h₃ x hx)) y
  have ht := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (f:=fun _ => f c) (g:=fun x => 1.25*damp y*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at ht
  have he := intervalIntegral.integral_mono_interval h₁ h₀ h₂
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hpos)
    (hf.intervalIntegrable _ _)
  change f c ≤ 125*damp y * ∫ x in a..b, f x
  linarith only [ht,mul_le_mul_of_nonneg_left he (damp_pos y).le]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
end

/- Source module: V14PhaseEllipseLikelihood -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {a b c x y u A J : ℝ} {Z U : ℂ}

theorem scaled_kernel (hJ : J ≤ 4.53) (hc : |c| ≤ 50)
    (hx : |c| ≤ |Z.re|+9.5) (hy : |Z.im| ≤ 13.3) (ha : |y-A| ≤ 29)
    (hu : |u-A| ≤ 0.20) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hs : 0.8*sourcePdf c < sourcePdf x) :
    J*sourceEnvelope Z*kernelEnvelope y U ≤
      0.05*Real.exp 88 * (sourcePdf x * gauss (y-u)) := by
  have hp (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have he : 0 < sourceEnvelope Z := mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)
  have hk : 0 < kernelEnvelope y U := mul_pos (hp _) (Real.exp_pos _)
  calc
    _ ≤ 4.53*(Real.exp sourceInflation*sourcePdf c)*
        (Real.exp likelihoodInflation*gauss (y-u)) := by
      exact mul_le_mul (mul_le_mul hJ (source_compare hc hx hy) he.le (by norm_num))
        (signal_compare ha hu hz) hk.le
        (mul_nonneg (by norm_num) (mul_pos (Real.exp_pos _) (sourcePdf_pos c)).le)
    _ = (4.53*Real.exp sourceInflation*Real.exp likelihoodInflation) *
        (sourcePdf c * gauss (y-u)) := by ring
    _ ≤ (0.04*Real.exp 88)*(sourcePdf c * gauss (y-u)) :=
      mul_le_mul_of_nonneg_right combined_inflation.le
        (mul_pos (sourcePdf_pos c) (hp _)).le
    _ = 0.05*Real.exp 88*((0.8*sourcePdf c)*gauss (y-u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs.le (hp _).le) (by positivity)

theorem from_slice {f : ℝ → ℝ} {l M : ℝ} (hM : 0 < M)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (ha : a ≤ l) (hb : l+0.1 ≤ b)
    (hs : ∀ x ∈ Icc l (l+0.1), M ≤ 0.05*Real.exp 88*f x) :
    M < Real.exp 88 * ∫ x in a..b, f x := by
  have hl : l ≤ l+0.1 := by linarith
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => M) (g:=fun x => 0.05*Real.exp 88*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hs
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval ha hl hb
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 88).le,hM]

theorem integrated_compare
    {p : ℝ → ℝ} (hp : Continuous p) (ha : -50 ≤ a) (hb : b ≤ 50)
    (hl : 0.1 ≤ b-a) (hJ : (b-a)/2 ≤ 4.53)
    (hr : Z.re ∈ Icc (a-9.5) (b+9.5)) (hi : |Z.im| ≤ 13.3)
    (hy : |y-A| ≤ 29) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hu : ∀ x ∈ Icc a b, |p x-A| ≤ 0.20) :
    (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U <
      Real.exp 88 * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨c,hc,_,hr',l,h₁,h₂,h₃⟩ := slice ha hb hl
  have hg (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have hj : 0 < (b-a)/2 := by linarith only [hl]
  have hm : 0 < (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U :=
    mul_pos (mul_pos hj (mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)))
      (mul_pos (hg _) (Real.exp_pos _))
  refine from_slice hm (f:=fun x => sourcePdf x*gauss (y-p x)) ?_
    (fun x => (mul_pos (sourcePdf_pos x) (hg _)).le) h₁ h₂ ?_
  · unfold sourcePdf sourceShape gauss
    fun_prop
  intro x hx
  exact scaled_kernel hJ (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (hr' _ hr) hi hy (hu _ ⟨h₁.trans hx.1,hx.2.trans h₂⟩) hz (h₃ _ hx)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripCost_M -/
@[expose] public section

/-! ### V14PhaseEllipseStripCost -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def widthY (x : ℝ) := |x|+50
def bulkMax (x : ℝ) := (1+252*widthY x)/0.22
def edgeMax (x : ℝ) := 252*500*damp x/0.22
def columnMax (x : ℝ) := 2*10^12*(1+widthY x)*damp x

theorem width_min (x : ℝ) : 50 ≤ widthY x := by
  unfold widthY
  linarith only [abs_nonneg x]

theorem column_cost (x : ℝ) :
    1.33*10^8 * bulkMax x + 6*10^7 * (edgeMax x + edgeMax x) ≤ columnMax x := by
  have hw := width_min x
  have he : 1 ≤ damp x := Real.one_le_exp (by positivity)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ widthY x by linarith only [hw])
  have hn := mul_le_mul_of_nonneg_right hw (damp_pos x).le
  have hb : 0.22 * bulkMax x = 1+252*widthY x := by
    rw [bulkMax,mul_div_cancel₀ _ (by norm_num)]
  have ha : 0.22 * edgeMax x = 252*500*damp x := by
    rw [edgeMax,mul_div_cancel₀ _ (by norm_num)]
  unfold columnMax
  linarith only [hw,he,hm,hn,ha,hb]

theorem width_shift {u : ℝ} (hu : |u| ≤ 46) (x : ℝ) :
    widthY x ≤ 96+|x-u| := by
  unfold widthY
  linarith only [hu,abs_sub_abs_le_abs_sub x u]

theorem width_shift_wide {u : ℝ} (hu : |u| ≤ 47) (x : ℝ) :
    widthY x ≤ 97+|x-u| := by
  unfold widthY
  linarith only [hu,abs_sub_abs_le_abs_sub x u]

theorem damp_shift {x u r : ℝ} (hu : |u| ≤ 47) (hr : |r| ≤ 0.002)
    (hs : 0.002*|x-u| = r*(x-u)) :
    damp x * gauss (x-u) ≤ 1.25*gauss (x-(u+r)) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hh
  have h₁ : Real.exp 0.195 ≤ 1.25 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁
    (mul_pos norm_pos (Real.exp_pos _)).le)
  unfold gauss damp
  rw [mul_left_comm,mul_left_comm (Real.exp 0.195),←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply Real.exp_le_exp.mpr
  have hw := width_shift_wide hu x
  unfold widthY at hw
  linarith only [hs,hh,hw]

theorem shifted_poly {d r : ℝ} (hr : |r| ≤ 0.002) :
    (1+|d|)*(98+|d|)*252*1.005*1.25 ≤
      2*(60000+(d-r)^2*20000) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₁
  nlinarith only [h₁,sq_abs d,sq_nonneg (|d|-1),sq_nonneg (d-2*r),sq_nonneg d]

theorem strip_product_cost {x u r : ℝ} (hu : |u| ≤ 47) (hr : |r| ≤ 0.002)
    (hs : 0.002*|x-u| = r*(x-u)) :
    252*(1+|x-u|)*(gauss (x-u)*1.005)*columnMax x ≤
    4*10^12*((60000+(x-(u+r))^2*20000)*gauss (x-(u+r))) := by
  have h₁ : 0 < gauss (x-u) := mul_pos norm_pos (Real.exp_pos _)
  have h₂ : 0 < gauss (x-(u+r)) := mul_pos norm_pos (Real.exp_pos _)
  have h₃ := damp_pos x
  have hw : 1+widthY x ≤ 98+|x-u| := by linarith only [width_shift_wide hu x]
  have hp := shifted_poly (d:=x-u) hr
  rw [sub_sub] at hp
  unfold columnMax
  calc
    _ ≤ 252*(1+|x-u|)*(gauss (x-u)*1.005)*(2*10^12*(98+|x-u|)*damp x) := by
      gcongr
    _ = 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005)*(damp x*gauss (x-u)) := by ring
    _ ≤ 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005)*(1.25*gauss (x-(u+r))) :=
      mul_le_mul_of_nonneg_left (damp_shift hu hr hs) (by positivity)
    _ = 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005*1.25)*gauss (x-(u+r)) := by ring
    _ ≤ 2*10^12*(2*(60000+(x-(u+r))^2*20000))*gauss (x-(u+r)) := by gcongr
    _ = _ := by ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseStripTail_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem exp_71 : Real.exp (-71) ≤ 2/10^31 := by
  rw [Real.exp_neg,show (71:ℝ)=(71:ℕ)*1 by norm_num,Real.exp_nat_mul]
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith only [Real.exp_one_gt_d9] : (2.71:ℝ) ≤ Real.exp 1) 71)).trans ?_
  norm_num

theorem tail_decay {x d : ℝ} (hx : 57 ≤ |x|) (hd : |x|-45.01 ≤ |d|)
    (hf : unitFactor ≤ 1) :
    (60000+d^2*20000)*gauss d ≤ (8/10^25)*Real.exp (-(11*(|x|-57))) := by
  have h₀ : 11.99 ≤ |d| := by linarith only [hd,hx]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11.99) h₀ 2
  rw [sq_abs] at h₁
  have h₂ : 60000+d^2*20000 ≤ 4000000*Real.exp ((d^2-11.99^2)/100) := by
    linarith only [h₁,Real.add_one_le_exp ((d^2-11.99^2)/100)]
  have h₃ : (d^2-11.99^2)/100 + -(d^2/2) ≤ -71 + -(11*(|x|-57)) := by
    nlinarith only [h₀,hd,sq_nonneg (|d|-11.99),sq_abs d]
  have h₄ : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hf
  refine (mul_le_mul h₂ h₄ (mul_pos norm_pos (Real.exp_pos _)).le (by positivity)).trans ?_
  rw [mul_assoc,←Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by norm_num)).trans ?_
  rw [Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [exp_71]) (Real.exp_pos _).le

theorem tail_base : Real.exp (-(11/125)) ≤ 0.92 := by
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (11/125))).trans (by norm_num)

def grid125 (k : ℤ) : ℝ := k/125
def retained125 := Finset.Icc (-7125:ℤ) 7125

theorem outside125 {k : ℤ} (hk : k ∉ retained125) : 57 < |grid125 k| := by
  by_contra! hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  unfold grid125 at hl hu
  exact hk (Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (-7125:ℝ) ≤ k by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ 7125 by linarith)⟩)

theorem inside125 {k : ℤ} (hk : k ∈ retained125) : |grid125 k| ≤ 57 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have h₁ : (-7125:ℝ) ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ 7125 := by exact_mod_cast hu
  unfold grid125
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
end

/- Source module: V14PhaseEllipseMeshSymmetry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def window (k : ℤ) := Ioc (grid125 k-0.004) (grid125 k+0.004)

theorem window_pairwise : PairwiseDisjoint (↑retained125 : Set ℤ) window := by
  intro i _ j _ hne
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  simp only [window,mem_Ioc,grid125] at hx hy
  have h : i < j+1 := by
    exact_mod_cast (show (i:ℝ) < j+1 by linarith only [hx.1,hy.2])
  have h' : j < i+1 := by
    exact_mod_cast (show (j:ℝ) < i+1 by linarith only [hx.2,hy.1])
  omega

theorem symmetric_mesh {g : ℝ → ℝ} {c y : ℝ} (hg : Continuous g)
    (hb : ∀ x : ℝ, |x-y| ≤ 0.004 → 2*c ≤ g x+g (2*y-x)) :
    c/125 ≤ ∫ x in Ioc (y-0.004) (y+0.004), g x := by
  have hl : y-0.004 ≤ y+0.004 := by linarith
  have hr : Continuous (fun x => g (2*y-x)) := by fun_prop
  have hh := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (μ:=volume) (c:=2*c))
    ((hg.add hr).intervalIntegrable _ _) (fun x hx => hb x
      (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
  change (∫ _ in y-0.004..y+0.004, 2*c) ≤
    ∫ x in y-0.004..y+0.004, g x+g (2*y-x) at hh
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add
    (hg.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,show 2*y-(y-0.004) = y+0.004 by ring,
    show 2*y-(y+0.004) = y-0.004 by ring,intervalIntegral.integral_of_le hl] at hh
  linarith only [hh]

theorem weighted_mesh {f g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    (hp : ∀ x, 0 ≤ g x)
    (hb : ∀ y x : ℝ, |x-y| ≤ 0.004 → 2*f y ≤ g x+g (2*y-x)) :
    (∑ k ∈ retained125, f (grid125 k))/125 ≤ ∫ x, g x := by
  have hh := integral_biUnion_finset retained125 (fun _ _ => measurableSet_Ioc)
    window_pairwise (fun _ _ => hi.integrableOn)
  rw [Finset.sum_div]
  refine le_trans ?_ (setIntegral_le_integral (s:=⋃ k ∈ retained125, window k)
    hi (.of_forall hp))
  unfold window
  rw [hh]
  exact Finset.sum_le_sum fun k _ => symmetric_mesh hg (hb (grid125 k))

theorem mirror_bell {r : ℝ} (hr : |r| ≤ 0.004) (d : ℝ) :
    2*gauss d ≤ 1.001*(gauss (d+r)+gauss (d-r)) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hs
  have he : Real.exp (r^2/2) ≤ 1.001 := by
    refine (Real.exp_le_exp.mpr (by linarith only [hs] : r^2/2 ≤ 0.00001)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₁ : 2 ≤ Real.exp (-(d*r))+Real.exp (d*r) := by
    linarith only [Real.add_one_le_exp (-(d*r)),Real.add_one_le_exp (d*r)]
  have hp (x) : 0 < gauss x := mul_pos norm_pos (Real.exp_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (add_pos (hp _) (hp _)).le)
  refine (mul_le_mul_of_nonneg_right h₁ (hp d).le).trans_eq ?_
  unfold gauss
  rw [add_mul,mul_add,mul_left_comm (Real.exp (-(d*r))),
    mul_left_comm (Real.exp (d*r)),mul_left_comm (Real.exp (r^2/2)),
    mul_left_comm (Real.exp (r^2/2)) unitFactor]
  simp only [←Real.exp_add]
  ring_nf

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripWeighted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {x : ℝ} {z h : ℂ} {u : ℝ}

def cColumn (Q : Fin 13 → ℝ) (B : Fin 13 → ℂ) (s : ℝ) (a b : ℂ) :=
  (∑ l, (Q l:ℂ)*B l) + (s:ℂ)*(a-b)

theorem cColumn_bound {Q : Fin 13 → ℝ} {B : Fin 13 → ℂ} {s : ℝ} {a b : ℂ}
    (hQ : ∀ l, |Q l| ≤ 1.33*10^8) (hB : ∑ l, ‖B l‖ ≤ bulkMax x)
    (hs : |s| ≤ 6*10^7) (ha : ‖a‖ ≤ edgeMax x) (hb : ‖b‖ ≤ edgeMax x) :
    ‖cColumn Q B s a b‖ ≤ columnMax x := by
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (column_cost x))
  · refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hB (by norm_num)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hQ l) (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hs ((norm_sub_le _ _).trans (add_le_add ha hb)) (norm_nonneg _) (by norm_num)

theorem shifted_d_bounds (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084)
    (hu : |u| ≤ 45) :
    ‖(u:ℂ)-h‖ ≤ 252 ∧ ‖z-u‖ ≤ |z.re-u|+0.084 ∧ ‖z-u‖ ≤ widthY z.re := by
  have hd : ‖z-u‖ ≤ |z.re-u|+0.084 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    linarith only [hz]
  refine ⟨(norm_sub_le _ _).trans ?_,hd,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  unfold widthY
  linarith only [hd,abs_sub z.re u,hu]

theorem d_bound (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084) (hu : |u| ≤ 45) :
    ‖1+((u:ℂ)-h)*(z-u)‖ ≤ 1+252*widthY z.re := by
  obtain ⟨he,_,hd⟩ := shifted_d_bounds hh hz hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul he hd (norm_nonneg _) (by norm_num))

theorem cBulk_bound {W : Fin 13 → Fin 48 → ℂ} {T : Fin 13 → Fin 48 → ℂ} {p : ℂ}
    (hW : 0.22*(∑ i, ∑ j, ‖W i j‖) < ‖p‖)
    (hT : ∀ i j, ‖T i j‖ ≤ 1+252*widthY x) :
    (∑ i, ‖(∑ j, W i j*T i j)/p‖) ≤ bulkMax x := by
  have hp := lt_of_le_of_lt (by positivity) hW
  have hw : 0 ≤ 1+252*widthY x := by linarith only [width_min x]
  simp_rw [norm_div]
  rw [←Finset.sum_div,div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW.le
    (div_nonneg hw (by norm_num) : 0 ≤ bulkMax x))
  rw [bulkMax,←mul_assoc,div_mul_cancel₀ _ (by norm_num),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hT i j) (norm_nonneg _)

theorem cEdge_bound {a e p : ℂ} {w : ℝ} (hw : 0 ≤ w) (hp : 0.22*w < ‖p‖)
    (ha : ‖a‖ ≤ 200*damp x*w) (he : ‖e‖ ≤ 252) :
    ‖a*e/p‖ ≤ edgeMax x := by
  have hd := damp_pos x
  have hs := mul_nonneg hd.le hw
  rw [norm_div,norm_mul,div_le_iff₀ (lt_of_le_of_lt (by positivity) hp)]
  refine (mul_le_mul ha he (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.le
    (show 0 ≤ edgeMax x by unfold edgeMax;positivity))
  rw [edgeMax,←mul_assoc,div_mul_cancel₀ _ (by norm_num)]
  linarith only [hs]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripKernel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def testFactor (q : Bool) (h z u : ℂ) := if q then 1+(u-h)*(z-u) else u-h
def endpointFactor (h z u : ℂ) := (u-h)*(1+(u-h)*(z-u)/2)

variable {h z : ℂ} {u : ℝ}

theorem columnMax_large (x : ℝ) : 1000 ≤ columnMax x := by
  have hd : 1 ≤ damp x := Real.one_le_exp (by positivity)
  unfold columnMax
  have hw := mul_le_mul (width_min x) hd (by norm_num) (by linarith only [width_min x])
  linarith only [hd,hw]

theorem testFactor_size (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084)
    (hu : |u| ≤ 45) (q : Bool) : ‖testFactor q h z u‖ ≤ 252*(1+|z.re-u|) := by
  obtain ⟨he,hd,_⟩ := shifted_d_bounds hh hz hu
  cases q
  · exact he.trans (by linarith only [abs_nonneg (z.re-u)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num)]

theorem endpointFactor_size (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084) (hu : |u| ≤ 45) :
    ‖endpointFactor h z u‖ ≤ 252*(1+|z.re-u|)*columnMax z.re := by
  obtain ⟨he,hd,_⟩ := shifted_d_bounds hh hz hu
  rw [endpointFactor,norm_mul]
  refine (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (columnMax_large _) (by positivity))
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

variable {H : ℂ → ℂ}

theorem analytic_testFactor (ha : AnalyticAt ℂ H z) (u : ℝ) (q : Bool) :
    AnalyticAt ℂ (fun p => testFactor q (H p) p u) z := by
  have he : AnalyticAt ℂ (fun p => (u:ℂ)-H p) z := analyticAt_const.sub ha
  have hd : AnalyticAt ℂ (fun p : ℂ => p-u) z := analyticAt_id.sub analyticAt_const
  cases q
  · exact he
  exact analyticAt_const.add (he.mul hd)

theorem analytic_endpointFactor (ha : AnalyticAt ℂ H z) (u : ℝ) :
    AnalyticAt ℂ (fun p => endpointFactor (H p) p u) z := by
  have he : AnalyticAt ℂ (fun p => (u:ℂ)-H p) z := analyticAt_const.sub ha
  have hd : AnalyticAt ℂ (fun p : ℂ => p-u) z := analyticAt_id.sub analyticAt_const
  exact he.mul (analyticAt_const.add ((he.mul hd).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)))

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseComplexRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {R y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

def testPrime (q : Bool) (e z : ℂ) :=
  if q then z-e+(1+e*z)*z else 1+e*z

def rowValue (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :=
  testFactor q (h y) y u * (complexPhi (y-u)*(H y:ℂ))

def rowDeriv (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :=
  testPrime q (u-h y) (y-u) * (complexPhi (y-u)*(H y:ℂ))

theorem row_prime (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :
    HasDerivAt (fun a => rowValue q h H a y) (rowDeriv q h H u y) u := by
  have he := (hasDerivAt_id' u).sub_const (h y:ℂ)
  have ht := (hasDerivAt_id' u).const_sub (y:ℂ)
  have hp : HasDerivAt (fun a => complexPhi (y-a)) ((y-u)*complexPhi (y-u)) u := by
    unfold complexPhi
    convert (((((ht.pow 2).div_const (2:ℂ)).neg).cexp).const_mul (unitFactor:ℂ)) using 1
    norm_num
    ring
  cases q
  · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_mul (hp.mul_const (H y:ℂ))) (Eq.symm ?_)
    simp only [rowDeriv,testPrime,Bool.false_eq_true,if_false]
    ring
  refine HasDerivAt.congr_deriv ((((he.fun_mul ht).const_add 1).fun_mul (hp.mul_const (H y:ℂ)))) (Eq.symm ?_)
  simp only [rowDeriv,testPrime,if_true]
  ring

def rowAlgebra (r t : ℝ) := r+1+r*t + (t+r+(1+r*t)*t)
def rowWeight (R y : ℝ) :=
  Real.exp (2*R^2+1) * (2*10^12*(1+widthY y))
def responseCap (R y : ℝ) := tail 0 y * (rowWeight R y * rowAlgebra (R+45) (|y|+R))

theorem response_integrable (R : ℝ) : Integrable (responseCap R) := by
  let r := Growth.con (R+45)
  let t := Growth.id.abs.add (Growth.con R)
  have h := ((r.add (Growth.con 1)).add (r.mul t)).add
    ((t.add r).add (((Growth.con 1).add (r.mul t)).mul t))
  have h₁ := (Growth.con (Real.exp (2*R^2+1))).mul
    ((Growth.con (2*10^12)).mul ((Growth.con 1).add (Growth.id.abs.add (Growth.con 50))))
  exact tail_times_growth 0 (h₁.mul h)

theorem row_weight_bound (hu : ‖u‖ ≤ R) (hH : |H y| ≤ columnMax y) :
    ‖complexPhi (y-u)*(H y:ℂ)‖ ≤ tail 0 y*rowWeight R y := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm u).trans hu) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm u).trans hu) 2
  rw [sq_abs] at h₁ h₂
  have he : -((y-u.re)^2/2)+u.im^2/2+0.002*(|y|+50) ≤ -(y^2)/4+(2*R^2+1) := by
    nlinarith only [h₁,h₂,sq_nonneg (y-4*u.re),sq_nonneg (|y|-0.008),sq_abs y]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hH (norm_nonneg _)).trans ?_
  rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_sq,columnMax,gauss,damp,tail,rowWeight,zero_pow (by decide : 2 ≠ 0),
    zero_div,Real.exp_zero,mul_one]
  have hw : 0 ≤ 1+widthY y := by linarith only [width_min y]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ unitFactor*(2*10^12*(1+widthY y)) by
      exact mul_nonneg norm_pos.le (by positivity))
  rw [Real.exp_add,Real.exp_add,Real.exp_add] at hh
  linarith only [hh]

theorem fac_prime_bounds {e t : ℂ} {r s : ℝ} (q : Bool)
    (he : ‖e‖ ≤ r) (ht : ‖t‖ ≤ s) :
    ‖if q then 1+e*t else e‖ ≤ rowAlgebra r s ∧ ‖testPrime q e t‖ ≤ rowAlgebra r s := by
  have hr := (norm_nonneg e).trans he
  have hs := (norm_nonneg t).trans ht
  have ha : ‖1+e*t‖ ≤ 1+r*s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul he ht (norm_nonneg _) hr)
  have hb := mul_le_mul ha ht (norm_nonneg _) (by positivity)
  have hc := mul_nonneg hr hs
  have hd := mul_nonneg (by linarith only [hc] : 0 ≤ 1+r*s) hs
  unfold rowAlgebra testPrime
  cases q
  · simp only [Bool.false_eq_true,if_false]
    constructor <;> linarith only [hr,hs,he,ha,hc,hd]
  simp only [if_true]
  refine ⟨by linarith only [hr,hs,ha,hd],(norm_add_le _ _).trans ?_⟩
  rw [norm_mul]
  linarith only [hr,hs,hc,hb,(norm_sub_le t e).trans (add_le_add ht he)]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseRowsAnalytic -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {R y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

theorem row_cap (q : Bool) (hu : ‖u‖ ≤ R) (hh : |h y| ≤ 45)
    (hH : |H y| ≤ columnMax y) :
    ‖rowValue q h H u y‖ ≤ responseCap R y ∧
    ‖rowDeriv q h H u y‖ ≤ responseCap R y := by
  have hh' : ‖(h y:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := (norm_sub_le _ _).trans (add_le_add hu hh')
  have ht : ‖(y:ℂ)-u‖ ≤ |y|+R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (le_refl _) hu
  obtain ⟨ha,hb⟩ := fac_prime_bounds q he ht
  have hw := row_weight_bound hu hH
  rw [rowValue,rowDeriv,norm_mul (testFactor _ _ _ _),norm_mul (testPrime _ _ _),
    responseCap,←mul_assoc (tail 0 y),mul_comm (tail 0 y*_)]
  exact ⟨mul_le_mul ha hw (norm_nonneg _) ((norm_nonneg _).trans ha),
    mul_le_mul hb hw (norm_nonneg _) ((norm_nonneg _).trans hb)⟩

theorem row_integrable (q : Bool) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) (u : ℂ) :
    Integrable (rowValue q h H u) := by
  refine (response_integrable ‖u‖).mono' ?_
    (ae_of_all _ fun y => (row_cap q (le_refl _) (hh y) (hH y)).1)
  apply Continuous.aestronglyMeasurable
  unfold rowValue
  cases q <;> simp only [testFactor,complexPhi,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem analytic_integral (q : Bool) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) :
    Differentiable ℂ (fun u => ∫ y, rowValue q h H u y) := by
  intro z
  let R := ‖z‖+1
  have he (a : ℂ) (ha : a ∈ Metric.ball z 1) : ‖a‖ ≤ R := by
    rw [Metric.mem_ball,dist_eq_norm] at ha
    have hw := norm_add_le (a-z) z
    rw [sub_add_cancel] at hw
    unfold R
    linarith
  have hm : AEStronglyMeasurable (rowDeriv q h H z) volume := by
    apply Continuous.aestronglyMeasurable
    unfold rowDeriv
    cases q <;> simp only [testPrime,complexPhi,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hi := row_integrable q hc hd hh hH
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=rowValue q h H) (F':=rowDeriv q h H) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun a => (hi a).aestronglyMeasurable) (hi z) hm
    (ae_of_all _ fun y a ha => (row_cap q (he a ha) (hh y) (hH y)).2)
    (response_integrable R) (ae_of_all _ fun y a _ => row_prime q h H a y)).2.differentiableAt

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
