/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform



/- Source module: PracRuleFit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

def mom (w u : ι → ℝ) (k : ℕ) := ∑ i, w i * (u i)^k
def fitValue (w u : ι → ℝ) := mom w u 1/mom w u 0
def fitCost (w u : ι → ℝ) := mom w u 2-(mom w u 1)^2/mom w u 0
def sumLoss (w u : ι → ℝ) (a : ℝ) := ∑ i, w i * (u i-a)^2

theorem zeroth (w u : ι → ℝ) : mom w u 0 = ∑ i, w i := by simp [mom]

theorem moment_one (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    |mom w u 1| ≤ 65*mom w u 0 := by
  rw [zeroth,mom,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,pow_one,abs_of_nonneg (hw i),mul_comm]
  exact mul_le_mul_of_nonneg_right (hu i) (hw i)

theorem zeroth_nn (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) :
    0 ≤ mom w u 0 := by rw [zeroth];exact Finset.sum_nonneg fun i _ => hw i

theorem fit_range (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    |fitValue w u| ≤ 65 := by
  rw [fitValue,abs_div,abs_of_nonneg (zeroth_nn hw _)]
  rcases (zeroth_nn hw u).eq_or_lt with h|h
  · rw [← h,div_zero];norm_num
  exact (div_le_iff₀ h).mpr (moment_one hw hu)

theorem loss_expand (w u : ι → ℝ) (a : ℝ) :
    sumLoss w u a = mom w u 2-2*a*mom w u 1+a^2*mom w u 0 := by
  simp only [sumLoss,mom,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fitted_identity (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) (a : ℝ) :
    sumLoss w u a = fitCost w u + mom w u 0*(a-fitValue w u)^2 := by
  rw [loss_expand,fitCost,fitValue]
  by_cases hn : mom w u 0 = 0
  · have hh := moment_one hw hu
    rw [hn,mul_zero,abs_nonpos_iff] at hh
    rw [hn,hh];ring
  field_simp
  ring

theorem best_fit (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    sumLoss w u (fitValue w u) = fitCost w u := by
  rw [fitted_identity hw hu,sub_self];ring

theorem compared_fit (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) (a : ℝ) :
    fitCost w u ≤ sumLoss w u a := by
  rw [fitted_identity hw hu]
  exact le_add_of_nonneg_right (mul_nonneg (zeroth_nn hw _) (sq_nonneg _))

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleSector -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (sin cos)

theorem cosine_phase (hx : |x| ≤ 1.5) : 1/32 ≤ cos x := by
  have hh : |x/4| ≤ 3/8 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hh) 2
  rw [sq_abs] at hs
  have he := Real.cos_two_mul' (x/4)
  rw [show (2:ℝ)*(x/4)=x/2 by ring] at he
  have hc : 23/32 ≤ cos (x/2) := by linarith only [hs,he,Real.sin_sq_add_cos_sq (x/4)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/32) hc 2
  rw [← show 2*(x/2)=x by ring,Real.cos_two_mul]
  linarith only [hb]

def phasor (u : ℝ) (z : ℂ) := -(u:ℂ)^2/2+(u:ℂ)*(z/1040)
def wave (m u : ℝ) (z : ℂ) := (m:ℂ)*Complex.exp (phasor u z)
def common (z : ℂ) := (unitFactor:ℂ)/1040*Complex.exp (-(z/1040)^2/2)

variable {z : ℂ} {m : ℝ}

theorem arg_phase (hu : |u| ≤ 65) (hz : |z.im| ≤ 24) :
    |(phasor u z).im| ≤ 1.5 := by
  have he : (phasor u z).im = u*z.im/1040 := by
    simp [phasor,pow_two,Complex.div_im]
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1040)]
  exact (div_le_div_of_nonneg_right (mul_le_mul hu hz (abs_nonneg _) (by norm_num))
    (by norm_num)).trans (by norm_num)

theorem positive_real (hm : 0 ≤ m) (hu : |u| ≤ 65) (hz : |z.im| ≤ 24) :
    ‖wave m u z‖/32 ≤ (wave m u z).re := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re]
  have hh := mul_le_mul_of_nonneg_left (cosine_phase (arg_phase hu hz))
    (mul_nonneg hm (Real.exp_pos (phasor u z).re).le)
  linarith only [hh]

end Wits.Gaussian.Reference.Rule
end
end
