/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol















/- Source module: V13EndLevelContour -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {D c : ℝ}

def side (F : ℂ → ℂ) (c s : ℝ) := ∫ y : ℝ in (0:ℝ)..c, F (s+y*I)

theorem side_limit (hh : ∀ x : ℝ, ∀ y ∈ [[0,c]],
    ‖F (x+y*I)‖ ≤ D * Real.exp (-(x^2/4))) (s : ℝ → ℝ) (hs : ∀ x, (s x)^2 = x^2) :
    Tendsto (fun x : ℝ => side F c (s x)) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^2/4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have ht := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul D).mul_const |c-0|
  rw [mul_zero,zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro x
  unfold side
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [hs,Function.comp_apply] using hh (s x) y (uIoc_subset_uIcc hy)

theorem rectangle (ha : ∀ z : ℂ, z.im ∈ [[0,c]] → AnalyticAt ℂ F z) (r : ℝ) :
    (∫ x : ℝ in -r..r, F x) - (∫ x : ℝ in -r..r, F (x+c*I)) +
      I * side F c r - I * side F c (-r) = 0 := by
  have hd : DifferentiableOn ℂ F ([[(-r:ℂ).re, ((r:ℂ)+c*I).re]] ×ℂ
      [[(-r:ℂ).im, ((r:ℂ)+c*I).im]]) := by
    intro z hz
    apply (ha z _).differentiableAt.differentiableWithinAt
    simpa using hz.2
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (-r) (r+c*I) hd
  simpa [side,smul_eq_mul] using he

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndLevelShift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {D c : ℝ}

theorem shift (ha : ∀ z : ℂ, z.im ∈ [[0,c]] → AnalyticAt ℂ F z)
    (hh : ∀ x : ℝ, ∀ y ∈ [[0,c]], ‖F (x+y*I)‖ ≤ D * Real.exp (-(x^2/4)))
    (hf : Integrable (fun x : ℝ => F x)) (hg : Integrable (fun x : ℝ => F (x+c*I))) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x+c*I) := by
  have h₁ := intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have h₃ := (side_limit hh id (fun _ => rfl)).const_mul I
  have h₄ := (side_limit hh (fun r => -r) (fun r => neg_sq r)).const_mul I
  have ht := ((h₁.sub h₂).add h₃).sub h₄
  rw [mul_zero,add_zero,sub_zero] at ht
  have he : Tendsto (fun _ : ℝ => (0:ℂ)) atTop
      (𝓝 ((∫ x : ℝ, F x) - ∫ x : ℝ, F (x+c*I))) :=
    ht.congr (fun r => rectangle ha r)
  exact sub_eq_zero.mp (tendsto_nhds_unique he tendsto_const_nhds)

def tilt (F : ℂ → ℂ) (w : ℝ) (z : ℂ) :=
  Complex.exp (-(w:ℂ) * I * z) * F z

theorem tilt_norm (F : ℂ → ℂ) (w x t : ℝ) :
    ‖tilt F w (x+t*I)‖ = Real.exp (w*t) * ‖F (x+t*I)‖ := by
  rw [tilt,norm_mul,Complex.norm_exp]
  simp

theorem tilt_analytic {z : ℂ} (ha : AnalyticAt ℂ F z) (w : ℝ) :
    AnalyticAt ℂ (tilt F w) z := by
  have hd : Differentiable ℂ (fun u : ℂ => Complex.exp (-(w:ℂ) * I * u)) := by fun_prop
  exact (hd.analyticAt z).mul ha

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndLevelBand -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

structure Band (F : ℂ → ℂ) (A B D : ℝ) : Prop where
  large : 1 ≤ A
  pos : 0 < B
  decay : 0 < D
  analytic : ∀ x t : ℝ, |t| ≤ 1/A → AnalyticAt ℂ F (x+t*I)
  tail : ∀ x t : ℝ, |t| ≤ 1/A → ‖F (x+t*I)‖ ≤ D * Real.exp (-(x^2/4))
  bound : ∀ t : ℝ, |t| ≤ 1/A → Integrable (fun x : ℝ => F (x+t*I)) ∧
    (∫ x : ℝ, ‖F (x+t*I)‖) ≤ B

theorem base_line (h : Band F A B D) : |(0:ℝ)| ≤ 1/A := by
  have ha := h.large
  rw [abs_zero]
  exact div_nonneg zero_le_one (by linarith)

theorem band_cont (h : Band F A B D) : Continuous (fun x : ℝ => F x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha : AnalyticAt ℂ F x := by simpa using h.analytic x 0 (base_line h)
  exact ha.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto

theorem integrable_tilt (h : Band F A B D) (w : ℝ) (hc : |c| ≤ 1/A) :
    Integrable (fun x : ℝ => tilt F w (x+c*I)) := by
  have hf : Continuous (fun x : ℝ => tilt F w (x+c*I)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (tilt_analytic (h.analytic x c hc) w).continuousAt.tendsto.comp
      (show ContinuousAt (fun x : ℝ => (x:ℂ)+c*I) x by fun_prop).tendsto
  exact ((h.bound c hc).1.norm.const_mul (Real.exp (w*c))).mono'
    hf.aestronglyMeasurable (.of_forall fun x => (tilt_norm F w x c).le)

theorem segment_bound (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) {y : ℝ} (hy : y ∈ [[0,c]]) :
    |y| ≤ 1/A ∧ w*y ≤ 0 := by
  have h₁ := abs_le.mp hc
  rw [mem_uIcc] at hy
  rcases hy with ⟨h₂,h₃⟩|⟨h₂,h₃⟩
  · refine ⟨by rw [abs_of_nonneg h₂];exact h₃.trans h₁.2,?_⟩
    rcases le_total w 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h h₂
    · exact (mul_le_mul_of_nonneg_left h₃ h).trans hw
  · refine ⟨by rw [abs_of_nonpos h₃];linarith [h₁.1],?_⟩
    rcases le_total w 0 with h|h
    · exact (mul_le_mul_of_nonpos_left h₂ h).trans hw
    · exact mul_nonpos_of_nonneg_of_nonpos h h₃

theorem slide (h : Band F A B D) (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) :
    (∫ x : ℝ, tilt F w x) = ∫ x : ℝ, tilt F w (x+c*I) := by
  apply shift (D:=D) _ _ _ (integrable_tilt h w hc)
  · intro z hz
    apply tilt_analytic
    simpa only [Complex.re_add_im] using h.analytic z.re z.im (segment_bound hc hw hz).1
  · intro x y hy
    obtain ⟨hs,ht⟩ := segment_bound hc hw hy
    rw [tilt_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ht)).trans
      (h.tail x y hs)
  · simpa using integrable_tilt h w (base_line h)

theorem damp (h : Band F A B D) (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) :
    ‖∫ x : ℝ, tilt F w x‖ ≤ B * Real.exp (w*c) := by
  rw [slide h hc hw]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [tilt_norm]
  rw [integral_const_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h.bound c hc).2 (Real.exp_pos _).le

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndLevelFrequency_M -/
@[expose] public section

/-! ### V13EndLevelFrequency -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def omega (M : ℝ) (n : ℤ) := 2*Real.pi*n*M
def dropRate := Real.exp (-(20*Real.pi))

theorem frequency_step (ha : 0 < A) (n : ℤ) :
    ∃ c : ℝ, |c| ≤ 1/A ∧ omega (10*A) n * c = (n.natAbs:ℝ)*(-(20*Real.pi)) := by
  have hp : 0 < 1/A := by positivity
  rw [Nat.cast_natAbs,Int.cast_abs]
  rcases le_total (0:ℝ) n with h|h
  · refine ⟨-(1/A),by rw [abs_neg,abs_of_pos hp],?_⟩
    rw [abs_of_nonneg h,omega]
    field_simp
    ring
  · refine ⟨1/A,by rw [abs_of_pos hp],?_⟩
    rw [abs_of_nonpos h,omega]
    field_simp
    ring

theorem frequency_bound (h : Band F A B D) (n : ℤ) :
    ‖∫ x : ℝ, tilt F (omega (10*A) n) x‖ ≤ B * dropRate ^ n.natAbs := by
  obtain ⟨c,hc,he⟩ := frequency_step (by linarith [h.large] : 0 < A) n
  have hs : omega (10*A) n * c ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))
  simpa only [he,Real.exp_nat_mul,dropRate] using damp h hc hs

theorem geometric_pair (B q : ℝ) (hq : 0 ≤ q) (ht : q < 1) :
    HasSum (fun n : ℤ => B*q^n.natAbs) (B*(1-q)⁻¹ + B*(1-q)⁻¹ - B) := by
  have hv := (hasSum_geometric_of_lt_one hq ht).mul_left B
  have hn : HasSum (fun n : ℕ => B*q^(n:ℤ).natAbs) (B*(1-q)⁻¹) := by simpa using hv
  have hm : HasSum (fun n : ℕ => B*q^(-(n:ℤ)).natAbs) (B*(1-q)⁻¹) := by simpa using hv
  simpa using HasSum.of_nat_of_neg (f:=fun n : ℤ => B*q^n.natAbs) hn hm

theorem paired_rate (B : ℝ) :
    HasSum (fun n : ℤ => B*dropRate^n.natAbs)
      (B + 2*B/(Real.exp (20*Real.pi)-1)) := by
  have hp : 1 < Real.exp (20*Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  have hq : dropRate < 1 := Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  convert geometric_pair B _ (Real.exp_pos _).le hq using 1
  · rfl
  rw [Real.exp_neg]
  have he : 0 < Real.exp (20*Real.pi)-1 := by linarith
  have hs := Real.exp_pos (20*Real.pi)
  have h₁ : 0 < 1-(Real.exp (20*Real.pi))⁻¹ := by
    rw [←Real.exp_neg];exact sub_pos.mpr hq
  field_simp
  ring

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V13EndLevelRescale -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def scale (F : ℂ → ℂ) (M x : ℝ) := (M:ℂ)⁻¹ * F ((x/M:ℝ):ℂ)

theorem scale_int (h : Band F A B D) {M : ℝ} (hm : 0 < M) : Integrable (scale F M) := by
  have hi : Integrable (fun x : ℝ => F x) := by simpa using (h.bound 0 (base_line h)).1
  exact (hi.comp_div hm.ne').const_mul _

theorem scale_cont (h : Band F A B D) (M : ℝ) : Continuous (scale F M) :=
  continuous_const.mul ((band_cont h).comp (continuous_id.div_const M))

theorem scale_norm (h : Band F A B D) {M : ℝ} (hm : 0 < M) (x : ℝ) :
    ‖scale F M x‖ ≤ (M⁻¹*D) * Real.exp (-((x/M)^2/4)) := by
  rw [scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using h.tail (x/M) 0 (base_line h)) (by positivity)

theorem translate_square {M L x : ℝ} (hm : 0 < M) (hx : |x| ≤ L) (n : ℤ) :
    -(((x+n)/M)^2/4) ≤ M^2+L+(n.natAbs:ℝ)*(-1) := by
  have ht : |(n:ℝ)| ≤ |x+n| + L := by
    simpa using (abs_sub (x+(n:ℝ)) x).trans (add_le_add_right hx _)
  have hz : |x+(n:ℝ)| ≤ ((x+n)/M)^2/4 + M^2 := by
    rw [←sub_le_iff_le_add,le_div_iff₀ (by norm_num : (0:ℝ)<4),div_pow,le_div_iff₀ (by positivity : 0 < M^2)]
    nlinarith [sq_nonneg (|x+(n:ℝ)|-2*M^2),sq_abs (x+(n:ℝ))]
  rw [Nat.cast_natAbs,Int.cast_abs]
  linarith

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V13EndLevelUnfold -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

theorem unfold_line {g : ℝ → ℂ} (hi : Integrable g) :
    (∫ x : ℝ in (0:ℝ)..1, ∑' n : ℤ, g (x+n)) = ∫ x : ℝ, g x := by
  have hn := hi.norm.hasSum_intervalIntegral_comp_add_int
  have hg := hi.hasSum_intervalIntegral_comp_add_int
  simp only [intervalIntegral.integral_of_le zero_le_one] at hn hg ⊢
  exact HasSum.unique (hasSum_integral_of_summable_integral_norm
    (F:=fun n : ℤ => fun x : ℝ => g (x+n))
    (fun n => (hi.comp_add_right (n:ℝ)).integrableOn) hn.summable) hg

def harmonic (n : ℤ) (x : ℝ) := fourier (-n) (x:UnitAddCircle)

theorem harm_norm (n : ℤ) (x : ℝ) : ‖harmonic n x‖ = 1 :=
  (AddCircle.toCircle (-n • x)).norm_coe

theorem harm_add (n j : ℤ) (x : ℝ) : harmonic n (x+j) = harmonic n x := by
  have hh : Function.Periodic (harmonic n) 1 :=
    Function.Periodic.comp (fun x => AddCircle.coe_add_period 1 x) (fourier (-n))
  simpa only [mul_one] using hh.int_mul j x

theorem times_harmonic {g : ℝ → ℂ} (hi : Integrable g) (n : ℤ) :
    Integrable (fun x => harmonic n x * g x) := by
  have hc : Continuous (harmonic n) := (fourier (-n)).continuous.comp continuous_quotient_mk'
  exact hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun x => by simp only [norm_mul,harm_norm,one_mul,le_refl])

theorem integrate_grid {g : ℝ → ℂ} (hi : Integrable g) (n : ℤ) :
    (∫ x : ℝ in (0:ℝ)..1, harmonic n x * (∑' j : ℤ, g (x+j))) =
    ∫ x : ℝ, harmonic n x * g x := by
  rw [←unfold_line (times_harmonic hi n)]
  simp_rw [harm_add,tsum_mul_left]

end Wits.Gaussian.V13.Discrete
end
end
end

/- Source module: V13EndLevelPeriod -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

variable {M L : ℝ}

def periodicSum (F : ℂ → ℂ) (M x : ℝ) := ∑' n : ℤ, scale F M (x+n)

theorem periodic_grid (F : ℂ → ℂ) (M : ℝ) : Function.Periodic (periodicSum F M) 1 := by
  intro x
  unfold periodicSum
  convert (Equiv.addRight (1:ℤ)).tsum_eq (fun n : ℤ => scale F M (x+n)) using 1
  simp only [Equiv.coe_addRight,Int.cast_add,Int.cast_one]
  exact tsum_congr fun n => by rw [show x+1+(n:ℝ) = x+(n+1:ℝ) by ring]

theorem grid_major (h : Band F A B D) (hm : 0 < M) {x : ℝ} (hx : |x| ≤ L) (n : ℤ) :
    ‖scale F M (x+n)‖ ≤
    (M⁻¹*D * Real.exp (M^2+L)) * Real.exp (-1)^n.natAbs := by
  refine (scale_norm h hm _).trans ?_
  rw [mul_assoc (M⁻¹*D),←Real.exp_nat_mul,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (translate_square hm hx n))
    (mul_nonneg (inv_nonneg.mpr hm.le) h.decay.le)

theorem grid_series (h : Band F A B D) (hm : 0 < M) (x : ℝ) :
    Summable (fun n : ℤ => scale F M (x+n)) := by
  exact .of_norm_bounded (geometric_pair _ _ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).summable (grid_major h hm le_rfl)

theorem grid_continuous (h : Band F A B D) (hm : 0 < M) : Continuous (periodicSum F M) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let L := |x|+1
  have hc : ContinuousOn (periodicSum F M) {u | |u| < L} :=
    continuousOn_tsum (f:=fun n : ℤ => fun u : ℝ => scale F M (u+n))
      (fun n => ((scale_cont h M).comp (continuous_id.add continuous_const)).continuousOn)
      (geometric_pair _ _ (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).summable
      (fun n u hu => grid_major h hm (le_of_lt hu) n)
  exact hc.continuousAt ((isOpen_lt continuous_abs continuous_const).mem_nhds (by
    change |x| < |x| + 1
    linarith))

def circleSum (h : Band F A B D) (hm : 0 < M) : C(UnitAddCircle,ℂ) :=
  ⟨(periodic_grid F M).lift,by
    apply (continuous_coinduced_dom (f:=fun x : ℝ => (x:UnitAddCircle))).mpr
    exact grid_continuous h hm⟩

theorem circle_coe (h : Band F A B D) (hm : 0 < M) (x : ℝ) :
    circleSum h hm (x:UnitAddCircle) = periodicSum F M x :=
  (periodic_grid F M).lift_coe x

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndLevelFourier -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

variable {M : ℝ}

theorem scale_harmonic (F : ℂ → ℂ) (hm : 0 < M) (n : ℤ) (x : ℝ) :
    harmonic n x * scale F M x =
      (M:ℂ)⁻¹ * tilt F (omega M n) ((x/M:ℝ):ℂ) := by
  have hmc : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : harmonic n x = Complex.exp (-(omega M n:ℂ)*I*((x/M:ℝ):ℂ)) := by
    rw [harmonic,fourier_coe_apply,omega]
    congr 1
    push_cast
    field_simp
  rw [he,scale,tilt]
  ring

theorem coefficient (h : Band F A B D) (hm : 0 < M) (n : ℤ) :
    fourierCoeff (circleSum h hm) n = ∫ x : ℝ, tilt F (omega M n) x := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0,div_one,one_smul,zero_add]
  simp_rw [circle_coe,periodicSum,smul_eq_mul]
  change (∫ x : ℝ in (0:ℝ)..1, harmonic n x * (∑' j : ℤ, scale F M (x+j))) = _
  rw [integrate_grid (scale_int h hm)]
  simp_rw [scale_harmonic F hm n]
  rw [integral_const_mul,Measure.integral_comp_div
    (fun x : ℝ => tilt F (omega M n) x) M,abs_of_pos hm,Complex.real_smul,
    inv_mul_cancel_left₀ (by exact_mod_cast hm.ne' : (M:ℂ) ≠ 0)]

theorem zero_coefficient (h : Band F A B D) (hm : 0 < M) :
    fourierCoeff (circleSum h hm) 0 = ∫ x : ℝ, F x := by
  simp [coefficient,omega,tilt]

theorem fourier_bound (h : Band F A B D) (hm : 0 < 10*A) (n : ℤ) :
    ‖fourierCoeff (circleSum h hm) n‖ ≤ B * dropRate^n.natAbs := by
  rw [coefficient]
  exact frequency_bound h n

theorem add_modes (h : Band F A B D) (hm : 0 < 10*A) :
    HasSum (fourierCoeff (circleSum h hm)) (periodicSum F (10*A) 0) := by
  have hs := Summable.of_norm_bounded (paired_rate B).summable (fourier_bound h hm)
  have he := has_pointwise_sum_fourier_series_of_summable (f:=circleSum h hm) hs
    ((0:ℝ):UnitAddCircle)
  simpa only [circle_coe,fourier_coe_apply,Complex.ofReal_zero,mul_zero,zero_div,
    Complex.exp_zero,smul_eq_mul,mul_one] using he

theorem grid_error (h : Band F A B D) :
    ‖periodicSum F (10*A) 0 - ∫ x : ℝ, F x‖ ≤ 2*B/(Real.exp (20*Real.pi)-1) := by
  have hm : 0 < 10*A := by linarith [h.large]
  rw [←zero_coefficient h hm]
  have hs := (add_modes h hm).sub (hasSum_ite_eq (0:ℤ) (fourierCoeff (circleSum h hm) 0))
  have hb := (paired_rate B).sub (hasSum_ite_eq (0:ℤ) B)
  rw [add_sub_cancel_left] at hb
  refine hs.norm_le_of_bounded hb fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using fourier_bound h hm n

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndLevelMesh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def mesh (M : ℝ) (f : ℝ → ℝ) := M⁻¹ * ∑' n : ℤ, f (n/M)

theorem translate_grid (h : Band F A B D) {f : ℝ → ℝ}
    (he : ∀ x : ℝ, F x = (f x:ℂ)) (hm : 0 < 10*A) :
    Summable (fun n : ℤ => f (n/(10*A))) ∧
    periodicSum F (10*A) 0 = (mesh (10*A) f : ℂ) := by
  have hs := grid_series h hm 0
  simp only [scale,zero_add,he] at hs
  have hc : ((10*A:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := hs.mul_left ((10*A:ℝ):ℂ)
  simp only [mul_inv_cancel_left₀ hc] at hh
  refine ⟨?_,?_⟩
  · apply Summable.of_norm
    simpa only [Complex.norm_real] using hh.norm
  · simp only [periodicSum,scale,zero_add,he,mesh,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_tsum,tsum_mul_left]

theorem mesh_bound (h : Band F A B D) {f : ℝ → ℝ} (he : ∀ x : ℝ, F x = (f x:ℂ)) :
    |mesh (10*A) f - ∫ x, f x| ≤ 2*B/(Real.exp (20*Real.pi)-1) := by
  have hm : 0 < 10*A := by linarith [h.large]
  have hh := grid_error h
  rw [(translate_grid h he hm).2] at hh
  simp_rw [he] at hh
  rw [integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: TblMesh_T_M -/
@[expose] public section

/-! ### TblMesh_T -/
section
/-! Trapezoidal mesh `1/M` with an analytic strip of width `1/A`, `M` and `A` independent. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MapTable
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option autoImplicit false
open Parameters V13.Text V13.Discrete Reference.Rule
open Complex (I)

section strip
variable {F : ℂ → ℂ} {A B D M : ℝ}

def leak (M A : ℝ) := Real.exp (2*Real.pi*M/A)-1

theorem leak_pos (ha : 0 < A) (hm : 0 < M) : 0 < leak M A :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity))

theorem free_step (ha : 0 < A) (n : ℤ) :
    ∃ c : ℝ, |c| ≤ 1/A ∧ omega M n * c = (n.natAbs:ℝ)*(-(2*Real.pi*M/A)) := by
  have hp : 0 < 1/A := by positivity
  rw [Nat.cast_natAbs,Int.cast_abs]
  rcases le_total (0:ℝ) n with h|h
  · refine ⟨-(1/A),by rw [abs_neg,abs_of_pos hp],?_⟩
    rw [abs_of_nonneg h,omega]
    ring
  · refine ⟨1/A,by rw [abs_of_pos hp],?_⟩
    rw [abs_of_nonpos h,omega]
    ring

theorem free_bound (h : Band F A B D) (hm : 0 < M) (n : ℤ) :
    ‖∫ x : ℝ, tilt F (omega M n) x‖ ≤ B * Real.exp (-(2*Real.pi*M/A)) ^ n.natAbs := by
  have ha : 0 < A := lt_of_lt_of_le one_pos h.large
  obtain ⟨c,hc,he⟩ := free_step (M:=M) ha n
  have hs : omega M n * c ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by have := Real.pi_pos; positivity))
  simpa only [he,Real.exp_nat_mul] using damp h hc hs

theorem free_pair (ha : 0 < A) (hm : 0 < M) (B : ℝ) :
    HasSum (fun n : ℤ => B*Real.exp (-(2*Real.pi*M/A))^n.natAbs) (B + 2*B/leak M A) := by
  have hl := leak_pos ha hm
  have hq : Real.exp (-(2*Real.pi*M/A)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by have := Real.pi_pos; positivity))
  convert geometric_pair B _ (Real.exp_pos _).le hq using 1
  unfold leak at hl ⊢
  rw [Real.exp_neg] at hq ⊢
  have hs := Real.exp_pos (2*Real.pi*M/A)
  have h₁ : 0 < 1-(Real.exp (2*Real.pi*M/A))⁻¹ := sub_pos.mpr hq
  field_simp
  ring

theorem free_error (h : Band F A B D) (hm : 0 < M) :
    ‖periodicSum F M 0 - ∫ x : ℝ, F x‖ ≤ 2*B/leak M A := by
  have ha : 0 < A := lt_of_lt_of_le one_pos h.large
  have hr (n : ℤ) : ‖fourierCoeff (circleSum h hm) n‖ ≤
      B * Real.exp (-(2*Real.pi*M/A))^n.natAbs := by
    rw [coefficient]; exact free_bound h hm n
  have hp := free_pair ha hm B
  have hc := Summable.of_norm_bounded hp.summable hr
  have ht := has_pointwise_sum_fourier_series_of_summable (f:=circleSum h hm) hc
    ((0:ℝ):UnitAddCircle)
  have ht' : HasSum (fourierCoeff (circleSum h hm)) (periodicSum F M 0) := by
    simpa only [circle_coe,fourier_coe_apply,Complex.ofReal_zero,mul_zero,zero_div,
      Complex.exp_zero,smul_eq_mul,mul_one] using ht
  rw [←zero_coefficient h hm]
  have hs := ht'.sub (hasSum_ite_eq (0:ℤ) (fourierCoeff (circleSum h hm) 0))
  have hb := hp.sub (hasSum_ite_eq (0:ℤ) B)
  rw [add_sub_cancel_left] at hb
  refine hs.norm_le_of_bounded hb fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using hr n

theorem free_mesh (h : Band F A B D) (hm : 0 < M) {f : ℝ → ℝ} (he : ∀ x : ℝ, F x = (f x:ℂ)) :
    Summable (fun n : ℤ => f (n/M)) ∧ |mesh M f - ∫ x, f x| ≤ 2*B/leak M A := by
  have hs := grid_series h hm 0
  simp only [V13.Discrete.scale,zero_add,he] at hs
  have hc : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := hs.mul_left (M:ℂ)
  simp only [mul_inv_cancel_left₀ hc] at hh
  have hg : periodicSum F M 0 = (mesh M f : ℂ) := by
    simp only [periodicSum,V13.Discrete.scale,zero_add,he,mesh,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_tsum,tsum_mul_left]
  refine ⟨?_,?_⟩
  · apply Summable.of_norm
    simpa only [Complex.norm_real] using hh.norm
  · have hb := free_error h hm
    rw [hg] at hb
    simp_rw [he] at hb
    rw [integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
    exact hb

end strip






end Wits.Gaussian.V14.MapTable
end
end

/-! ### V13EndNodeSeries -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def polynomial (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, (-x)^k / (k.factorial:ℝ)
def remainder (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (Real.exp (-x) - polynomial n x)

theorem term_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-y)^(k+1) / ((k+1).factorial:ℝ))
      (-((-x)^k / (k.factorial:ℝ))) x := by
  have hp : 0 < (k.factorial:ℝ) := by positivity
  refine HasDerivAt.congr_deriv (by simpa only [] using! ((hasDerivAt_id' x).fun_neg.fun_pow (k+1)).div_const ((k+1).factorial:ℝ)) (Eq.symm ?_)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

theorem polynomial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (polynomial (n+1)) (-polynomial n x) x := by
  have he : polynomial (n+1) = fun t => (∑ k ∈ Finset.range n,
      (-t)^(k+1)/((k+1).factorial:ℝ)) + 1 := by
    funext t
    rw [polynomial,Finset.sum_range_succ']
    simp
  rw [he,polynomial,←Finset.sum_neg_distrib]
  exact (HasDerivAt.fun_sum (u:=Finset.range n)
    (A:=fun k y => (-y)^(k+1)/((k+1).factorial:ℝ)) (fun k _ => term_deriv k x)).add_const 1

theorem remainder_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (remainder (n+1)) (remainder n x) x := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).fun_neg.exp).fun_sub (polynomial_deriv n x)).const_mul
    ((-1:ℝ)^(n+1))) (Eq.symm ?_)
  rw [remainder,pow_succ]
  ring

theorem remainder_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ remainder n x := by
  induction n generalizing x with
  | zero => simp [remainder,polynomial,(Real.exp_pos _).le]
  | succ n ih =>
    have hc : Continuous (remainder (n+1)) :=
      continuous_iff_continuousAt.mpr fun t => (remainder_deriv n t).continuousAt
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) hc.continuousOn
      (f':=remainder n) (fun t _ => (remainder_deriv n t).hasDerivWithinAt)
      (fun _ ht => ih (interior_subset ht))
    have he : remainder (n+1) 0 = 0 := by
      rw [remainder,polynomial,Finset.sum_range_succ']
      simp
    exact he.ge.trans (hm (self_mem_Ici) hx hx)

theorem odd_lower (n : ℕ) (hn : Even n) {x : ℝ} (hx : 0 ≤ x) :
    polynomial n x ≤ Real.exp (-x) := by
  have hh := remainder_nonneg n hx
  rw [remainder,hn.neg_pow,one_pow,one_mul] at hh
  exact sub_nonneg.mp hh

theorem even_upper (n : ℕ) (hn : Odd n) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ polynomial n x := by
  have hh := remainder_nonneg n hx
  rw [remainder,hn.neg_pow,one_pow,neg_one_mul] at hh
  exact sub_nonpos.mp (neg_nonneg.mp hh)

theorem printed_degrees {x : ℝ} (hx : 0 ≤ x) :
    polynomial 16 x ≤ Real.exp (-x) ∧ polynomial 1490 x ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ polynomial 1489 x :=
  ⟨odd_lower 16 (by decide) hx,odd_lower 1490 (by decide) hx,even_upper 1489 (by decide) hx⟩

end Wits.Gaussian.V13.Discrete
end
end
end
