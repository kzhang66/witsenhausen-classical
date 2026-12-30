/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Entire
public import Wits.I94
import WitsBenchmark.V14Names
public import Wits.Entire
public import Wits.I94

public import Wits.Entire
public import Wits.I94


/- Source module: PracRuleBasis -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def chebT : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => z
  | n+2, z => 2*z*chebT (n+1) z - chebT n z

theorem diff_basis (n : ℕ) : Differentiable ℂ (chebT n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more n h1 h2 =>
    exact (((differentiable_const _).mul differentiable_id).mul h2).sub h1

theorem basis_size {z : ℂ} (hz : ‖z‖ ≤ 3.5) (n : ℕ) :
    ‖chebT n z‖ ≤ 7.2^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => rw [chebT,pow_one];linarith
  | more n h1 h2 =>
    rw [chebT]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    have h3 := mul_le_mul (show 2*‖z‖ ≤ 7 by linarith) h2 (norm_nonneg _) (by norm_num)
    apply (add_le_add h3 h1).trans
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [show (0:ℝ) ≤ 7.2^n by positivity]

theorem cos_rec (x : ℝ) (n : ℕ) :
    2*Real.cos x * Real.cos (((n+1:ℕ):ℝ)*x) - Real.cos ((n:ℝ)*x) =
      Real.cos (((n+2:ℕ):ℝ)*x) := by
  let a := (((n+1:ℕ):ℝ)*x)
  rw [show (n:ℝ)*x = a-x by unfold a;push_cast;ring,
    show ((n+2:ℕ):ℝ)*x=a+x by unfold a;push_cast;ring, Real.cos_add,Real.cos_sub]
  change 2*Real.cos x*Real.cos a - _ = _
  ring

theorem classical_basis (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    chebT n x = (Real.cos ((n:ℝ)*Real.arccos x):ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT,Real.cos_arccos hx.1 hx.2]
  | more n h1 h2 =>
    rw [chebT,h1,h2,← cos_rec,Real.cos_arccos hx.1 hx.2]
    push_cast
    rfl

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleComplex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def coeff (F : ℂ → ℂ) (n : ℕ) := (cauchyPowerSeries F 0 3.5 n (fun _ => 1)).re

variable {F : ℂ → ℂ}

theorem cauchy_major (h : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B) (n : ℕ) :
    |coeff F n| ≤ B * (2/7)^n := by
  have hp := Real.pi_pos
  have hc : (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, ‖F (circleMap 0 3.5 θ)‖) ≤ B := by
    have hb : ∀ θ ∈ uIoc 0 (2*Real.pi), ‖‖F (circleMap 0 3.5 θ)‖‖ ≤ B := by
      intro θ _
      rw [Real.norm_eq_abs,abs_norm]
      exact h _ (by norm_num [abs_div])
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)] at ht
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi),mul_comm _ B]
    exact le_trans (le_abs_self _) ht
  refine (Complex.abs_re_le_norm _).trans ?_
  have hv := (cauchyPowerSeries F 0 3.5 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hv
  apply hv.trans
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [show |(3.5:ℝ)|⁻¹ = 2/7 by norm_num [abs_div]]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem power_to_re (F : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    Complex.reCLM ((cauchyPowerSeries F 0 3.5 n) (fun _ => (x:ℂ))) = coeff F n * x^n := by
  let l := cauchyPowerSeries F 0 3.5 n
  have he := l.map_smul_univ (fun _ => (x:ℂ)) (fun _ => (1:ℂ))
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  change (l (fun _ => (x:ℂ))).re = (l (fun _ => (1:ℂ))).re * x^n
  rw [he,← Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem real_series (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hx : |x| ≤ 1) : HasSum (fun n => coeff F n * x^n) (F x).re := by
  let R : ℝ≥0 := ⟨3.5,by norm_num⟩
  have hg := hf.hasFPowerSeriesOnBall (R:=R) (show 0 < R by exact_mod_cast (show (0:ℝ) < (R:ℝ) by change (0:ℝ) < 3.5;norm_num))
  have hb : (x:ℂ) ∈ Metric.eball (0:ℂ) (R:ENNReal) := by
    rw [Metric.mem_eball,edist_dist]
    rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff (by change (0:ℝ)<3.5;norm_num),dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    change |x| < 3.5
    linarith
  have hh := Complex.reCLM.hasSum (hg.hasSum hb)
  rw [zero_add] at hh
  simp only [← power_to_re]
  exact hh

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleDiag -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {z : ℂ}
def tseries (F : ℂ → ℂ) (z : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => (n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n F z

theorem line_norm (P : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    ‖P n‖ ≤ ‖P n (fun _ => 1)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  have he := (P n).map_smul_univ m (fun _ => 1)
  simp only [smul_eq_mul,mul_one] at he
  rw [he,norm_mul,norm_prod,mul_comm]

theorem series_eq {P : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall F P z ρ) (hr : 1 < ρ) : P = tseries F z := by
  have hh : (1:ℂ) ∈ Metric.eball (0:ℂ) ρ := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_one,ENNReal.ofReal_one] using hr
  have ht : Summable fun n => ‖tseries F z n (fun _ => 1)‖ := by
    simpa only [tseries,ContinuousMultilinearMap.smul_apply] using
      (hp.hasSum_iteratedFDeriv hh).summable.norm
  have hl : (1:ENNReal) ≤ (tseries F z).radius := by
    have hh' := FormalMultilinearSeries.le_radius_of_summable_norm (tseries F z) (r:=1)
    rw [ENNReal.coe_one] at hh'
    apply hh'
    simp only [NNReal.coe_one,one_pow,mul_one]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (line_norm _) ht
  have he : HasFPowerSeriesOnBall F (tseries F z) z 1 := by
    refine ⟨hl,zero_lt_one,?_⟩
    intro y hy
    simpa only [tseries,ContinuousMultilinearMap.smul_apply] using
      (hp.hasSum_iteratedFDeriv (Metric.eball_subset_eball hr.le hy))
  exact hp.hasFPowerSeriesAt.eq_formalMultilinearSeries he.hasFPowerSeriesAt

theorem nth_identity {P : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall F P z ρ) (hr : 1 < ρ) (n : ℕ) :
    iteratedDeriv n F z = (n.factorial:ℂ) * P n (fun _ => 1) := by
  rw [series_eq hp hr,tseries,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv,mul_inv_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos n).ne' : (n.factorial:ℂ) ≠ 0)]

end Wits.Gaussian.Reference.Rule
end
end
