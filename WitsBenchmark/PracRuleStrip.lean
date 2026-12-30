/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleDiag
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.JointSeries
public import Wits.Uniform

public import WitsBenchmark.PracVol


/- Source module: PracRuleCauchy -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {z : ℂ}

theorem cauchy_24 (hd : DifferentiableOn ℂ F (Metric.closedBall z 24))
    (hb : ∀ w ∈ Metric.closedBall z 24, ‖F w‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ (n.factorial:ℝ) * (B * (1/24)^n) := by
  let R : ℝ≥0 := ⟨24,by norm_num⟩
  have hs := hd.hasFPowerSeriesOnBall (R:=R)
    (show 0 < R by exact_mod_cast (show (0:ℝ)<(R:ℝ) by change (0:ℝ)<24;norm_num))
  have hr : 1 < (R:ENNReal) := by
    exact_mod_cast (show (1:ℝ)<(R:ℝ) by change (1:ℝ)<24;norm_num)
  rw [nth_identity hs hr,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := (cauchyPowerSeries F z 24 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hv
  apply hv.trans
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [abs_of_pos (by norm_num : (0:ℝ)<24),one_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc (θ : ℝ) (_ : θ ∈ uIoc 0 (2*Real.pi)) :
      ‖‖F (circleMap z 24 θ)‖‖ ≤ B := by
    rw [norm_norm]
    exact hb _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z (by norm_num) θ))
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const hc
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)] at ht
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi),mul_comm _ B]
  exact le_trans (le_abs_self _) ht

theorem analytic_nth (hd : AnalyticAt ℂ F z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n F) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hd
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleStrip -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def sample (F : ℂ → ℂ) (n : ℕ) (j : ℤ) (t : ℝ) :=
  (iteratedDeriv n F ((j:ℂ)+(t:ℂ))).re
def wrapped (F : ℂ → ℂ) (n : ℕ) (t : ℝ) := ∑' j : ℤ, sample F n j t

structure StripCap (F : ℂ → ℂ) (A : ℤ → ℝ) : Prop where
  diff : ∀ t : ℝ, DifferentiableOn ℂ F (Metric.closedBall (t:ℂ) 24)
  bound : ∀ (j : ℤ) (t : ℝ), |t| ≤ 2 →
    ∀ w ∈ Metric.closedBall ((j:ℂ)+(t:ℂ)) 24, ‖F w‖ ≤ A j
  summable : Summable A

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem shift_index (F : ℂ → ℂ) (n : ℕ) (j k : ℤ) (t : ℝ) :
    sample F n j (t+k) = sample F n (j+k) t := by
  simp only [sample,Complex.ofReal_add,Complex.ofReal_intCast,Int.cast_add]
  rw [show (j:ℂ)+(t+k:ℂ)=j+k+(t:ℂ) by ring]

theorem all_shifts (F : ℂ → ℂ) (n : ℕ) (k : ℤ) (t : ℝ) :
    wrapped F n (t+k) = wrapped F n t := by
  unfold wrapped
  simp_rw [shift_index]
  exact (Equiv.addRight k).tsum_eq (fun j => sample F n j t)

theorem sample_deriv (h : StripCap F A) (n : ℕ) (j : ℤ) (t : ℝ) :
    HasDerivAt (sample F n j) (sample F (n+1) j t) t := by
  have he := (analytic_nth ((h.diff (j+t)).analyticAt
    (Metric.closedBall_mem_nhds _ (by norm_num))) n).differentiableAt.hasDerivAt.real_of_complex
  have hd := he.comp t ((hasDerivAt_id' t).const_add (j:ℝ))
  simpa only [sample,Function.comp_def,Complex.ofReal_add,Complex.ofReal_intCast,iteratedDeriv_succ,
    mul_one] using! hd

def multiplier (n : ℕ) := (n.factorial:ℝ)*(1/24)^n

theorem sample_bound (h : StripCap F A) (n : ℕ) (j : ℤ) (ht : |t| ≤ 2) :
    ‖sample F n j t‖ ≤ multiplier n*A j := by
  rw [sample,Real.norm_eq_abs]
  have hd := h.diff (j+t)
  rw [Complex.ofReal_add,Complex.ofReal_intCast] at hd
  refine (Complex.abs_re_le_norm _).trans ((cauchy_24 hd (h.bound j t ht) n).trans_eq ?_)
  unfold multiplier;ring

theorem sample_sum (h : StripCap F A) (n : ℕ) (ht : |t| ≤ 2) :
    Summable (fun j => sample F n j t) :=
  Summable.of_norm_bounded (h.summable.mul_left (multiplier n)) fun j => sample_bound h n j ht

end Wits.Gaussian.Reference.Rule
end
end
