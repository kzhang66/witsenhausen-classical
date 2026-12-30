/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Entire
public import Wits.I94
import WitsBenchmark.V14Names
public import WitsBenchmark.PracTilt





public import WitsBenchmark.PracHorner
public import WitsBenchmark.PracHeight


/- Source module: PracRuleLikelihood -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Low

def tiltC (z : ℂ) (y : ℝ) := Complex.exp (z*(y:ℂ)-z^2/2)
def lossC (h : ℝ → ℝ) (z : ℂ) (y : ℝ) := (z-(h y:ℂ))^2*tiltC z y
def slopeC (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  (2*(z-(h y:ℂ)) + (z-(h y:ℂ))^2*((y:ℂ)-z))*tiltC z y

theorem tilt_norm (z : ℂ) (y : ℝ) :
    ‖tiltC z y‖ = exp (z.im^2/2)*likelihood z.re y := by
  rw [tiltC,Complex.norm_exp,likelihood,← Real.exp_add]
  congr 1
  simp [pow_two,Complex.div_re]
  ring

theorem tilt_bound {z : ℂ} (ha : ‖z‖ ≤ a) (y : ℝ) :
    ‖tiltC z y‖ ≤ exp (a^2/2)*exp (a*|y|) := by
  have hl := (Complex.abs_im_le_norm z).trans ha
  have hh := (le_abs_self _).trans ((abs_mul z.re y).trans_le
    (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans ha) (abs_nonneg y)))
  rw [tilt_norm,likelihood,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hb := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hb
  nlinarith only [hb,hh,sq_nonneg z.re]

theorem abs_int (a : ℝ) : Integrable (fun y => exp (a*|y|)) noise := by
  refine (((tilt_total a).1.add (tilt_total (-a)).1).const_mul (exp (a^2/2))).mono'
    (by apply Continuous.aestronglyMeasurable;fun_prop) (.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,likelihood,mul_add,
    ← Real.exp_add]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h,show a^2/2 + (a*y-a^2/2)=a*y by ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h,show a^2/2 + (-a*y-(-a)^2/2)=a*(-y) by ring]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem derivative_loss (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun w => lossC h w y) (slopeC h z y) z := by
  have ht := (((hasDerivAt_id' z).mul_const (y:ℂ)).fun_sub
    (((hasDerivAt_id' z).fun_pow 2).div_const 2)).cexp
  unfold lossC slopeC tiltC
  convert (((hasDerivAt_id' z).sub_const (h y:ℂ)).fun_pow 2).fun_mul ht using 1
  ring

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {z : ℂ}

def influence (a y : ℝ) := ((2*(a+65)+(a+65)^2*(1+a))*exp (a^2/2))*exp ((a+1)*|y|)

theorem influence_int (a : ℝ) : Integrable (influence a) noise :=
  (abs_int _).const_mul _

theorem residual_bound (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ a) (y : ℝ) :
    ‖z-(f y:ℂ)‖ ≤ a+65 := by
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add hz (hf y)

theorem influence_bound (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ a) (y : ℝ) :
    ‖slopeC f z y‖ ≤ influence a y := by
  have ha := (norm_nonneg _).trans hz
  have he : 1 ≤ exp |y| := Real.one_le_exp (abs_nonneg _)
  have hy : ‖(y:ℂ)-z‖ ≤ (1+a)*exp |y| := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [hz,Real.add_one_le_exp |y|,mul_le_mul_of_nonneg_left he ha]
  have hh := residual_bound hf hz y
  rw [slopeC,norm_mul,influence,add_mul a 1,one_mul,Real.exp_add]
  refine (mul_le_mul (b:=(2*(a+65)+(a+65)^2*(1+a))*exp |y|)
    ((norm_add_le _ _).trans ?_) (tilt_bound hz y) (norm_nonneg _) (by positivity)).trans_eq ?_
  · rw [norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) he)) (by
       rw [mul_assoc];exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh 2) hy
          (norm_nonneg _) (by positivity))
  ring

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Low
def riskC (f : ℝ → ℝ) (z : ℂ) := ∫ y, lossC f z y ∂noise

theorem norm_major (hf : ∀ t, |f t| ≤ 65) (z : ℂ) (y : ℝ) :
    ‖lossC f z y‖ ≤ ((‖z‖+65)^2*exp (z.im^2/2))*likelihood z.re y := by
  rw [lossC,norm_mul,norm_pow,tilt_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (residual_bound hf le_rfl y) 2)
    (by unfold likelihood;positivity)

theorem measurable_loss (hm : Measurable f) (z : ℂ) :
    Measurable (lossC f z) := by
  have ht : Continuous (tiltC z) := by unfold tiltC;fun_prop
  unfold lossC
  fun_prop

theorem loss_int (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) (z : ℂ) :
    Integrable (lossC f z) noise :=
  ((tilt_total _).1.const_mul _).mono' (measurable_loss hm z).aestronglyMeasurable
    (.of_forall (norm_major hf z))

theorem risk_entire (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    Differentiable ℂ (riskC f) := by
  intro z
  have hs : Measurable (slopeC f z) := by
    have ht : Continuous (tiltC z) := by unfold tiltC;fun_prop
    unfold slopeC
    fun_prop
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=noise)
    (F:=lossC f) (F':=slopeC f) (Metric.ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))
    (.of_forall fun w => (measurable_loss hm w).aestronglyMeasurable) (loss_int hm hf z)
    hs.aestronglyMeasurable
    (.of_forall fun y w hw => influence_bound hf (z:=w)
       (a:=‖z‖+1) (by
         rw [Metric.mem_ball] at hw
         rw [dist_eq_norm] at hw
         linarith only [norm_sub_norm_le w z,hw]) y)
    (influence_int _) (.of_forall fun y w _ => derivative_loss f w y)
  exact hh.2.differentiableAt

theorem norm_risk (hf : ∀ t, |f t| ≤ 65) (z : ℂ) :
    ‖riskC f z‖ ≤ (‖z‖+65)^2*exp (z.im^2/2) := by
  have hh := norm_integral_le_of_norm_le ((tilt_total _).1.const_mul _)
    (.of_forall (norm_major hf z))
  rwa [integral_const_mul,(tilt_total _).2,mul_one] at hh

theorem risk_on_real (hm : Measurable f) (x : ℝ) : riskC f x = (R f x:ℂ) := by
  have he : lossC f x = fun y => (((x-f y)^2*likelihood x y:ℝ):ℂ) := by
    funext y
    unfold lossC likelihood tiltC
    push_cast
    rfl
  rw [riskC,he,integral_complex_ofReal]
  congr 1
  rw [(Resolution.unit_pdf _).2,translated _ hm]
  simp_rw [mul_assoc,tilt_pdf]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleGaussian -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem exp_est : exp 2 ≤ 8 ∧ exp 10.4 ≤ 34000 := by
  have hu : expUpper 2 1 ≤ 8*unit := by decide +kernel
  have hv : expUpper 52 5 ≤ 34000*unit := by decide +kernel
  have hb := exp_upper 2 1 (by norm_num) (by norm_num)
  have hc := exp_upper 52 5 (by norm_num) (by norm_num)
  rw [show (↑(2:ℕ):ℝ)/↑(1:ℕ) = 2 by norm_num] at hb
  rw [show (↑(52:ℕ):ℝ)/↑(5:ℕ) = 10.4 by norm_num] at hc
  constructor
  · apply hb.trans
    rw [amount,div_le_iff₀ unit_r]
    exact_mod_cast hu
  apply hc.trans
  rw [amount,div_le_iff₀ unit_r]
  exact_mod_cast hv

def sourceC (z : ℂ) := (unitFactor:ℂ)/5*Complex.exp (-z^2/50)
def channelC (f : ℝ → ℝ) (z w : ℂ) := 0.04*(w-z)^2+riskC f w

theorem gaussian_norm {z : ℂ} (hz : |z.im| ≤ 22.75) : ‖sourceC z‖ ≤ 2720 := by
  have hn := Local.Low.GridBound.unit_upper
  have hp : 0 ≤ unitFactor := by unfold unitFactor;positivity
  have h1 : (-z^2/50).re ≤ 10.4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hh
    simp [pow_two,Complex.div_re]
    nlinarith [sq_nonneg z.re]
  have h2 := (Real.exp_le_exp.mpr h1).trans exp_est.2
  rw [sourceC,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
    Complex.norm_exp,show ‖(5:ℂ)‖=(5:ℝ) by norm_num]
  exact (mul_le_mul (show unitFactor/5 ≤ (0.08:ℝ) by linarith) h2
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem channel_norm (hf : ∀ y, |f y| ≤ 65) {z w : ℂ}
    (hz : ‖z‖ ≤ 94) (hw : ‖w‖ ≤ 67) (hi : |w.im| ≤ 2) :
    ‖channelC f z w‖ ≤ 2*10^5 := by
  have ht : w.im^2/2 ≤ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hh
    linarith
  have h1 := (norm_risk hf w).trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add hw (le_refl (65:ℝ))) 2)
    ((Real.exp_le_exp.mpr ht).trans exp_est.1) (Real.exp_pos _).le (by norm_num))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le w z).trans (add_le_add hw hz)) 2
  rw [channelC]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,show ‖(0.04:ℂ)‖=(0.04:ℝ) by norm_num]
  linarith only [h1,h2]

end Wits.Gaussian.Reference.Rule
end
end
