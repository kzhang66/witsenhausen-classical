/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZRule




/- Source module: V13EndPathWDifference -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def forceFactor (u y b : ℝ) := (u-b)*(1+(u-b)*(y-u)/2)
def lossFactor (u b : ℝ) := (u-b)^2

theorem factor_lipschitz (hu : |u| ≤ 45) (hy : |y| ≤ 60) (hb : |b| ≤ 45) (hc : |c| ≤ 45) :
    |forceFactor u y b-forceFactor u y c| ≤ 10^4*|b-c| ∧
    |lossFactor u b-lossFactor u c| ≤ 200*|b-c| := by
  have ha : |u-b+(u-c)| ≤ 180 := (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hu hb))
      ((abs_sub _ _).trans (add_le_add hu hc))).trans (by norm_num))
  have hd : |y-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hf : |1+(u-b+(u-c))*(y-u)/2| ≤ (10:ℝ)^4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul ha hd (abs_nonneg _) (by norm_num)]
  have he : forceFactor u y b-forceFactor u y c =
      (1+(u-b+(u-c))*(y-u)/2)*(c-b) := by unfold forceFactor;ring
  have hk : lossFactor u b-lossFactor u c =
      (u-b+(u-c))*(c-b) := by unfold lossFactor;ring
  rw [he,hk,abs_mul,abs_mul,abs_sub_comm c b]
  exact ⟨mul_le_mul_of_nonneg_right hf (abs_nonneg _),
    mul_le_mul_of_nonneg_right (ha.trans (by norm_num)) (abs_nonneg _)⟩

theorem refit_arithmetic :
    12*(4*(10:ℝ)^4)*2*200^2*120*(6/10^47) < 1/10^33 ∧
    2*(4:ℝ)*10^4*120*(6/10^47) < 1/10^31 := by norm_num

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZMoments -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


set_option maxRecDepth 75000
set_option maxHeartbeats 320000000
set_option Elab.async false

theorem moments_checked : ∀ k : Fin 96, passes k.val := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZRealRule -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def ruleNode (j : Fin 48) := (rootW j:ℝ)/meshScale
def ruleCoeff (j : Fin 48) := (weightW j:ℝ)/meshScale
def discreteW (f : ℝ → ℝ) := ∑ j, ruleCoeff j*f (ruleNode j)
def referenceW (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x

theorem ruleScale_pos : 0 < (meshScale:ℝ) := by norm_num [meshScale]

theorem nodes_checked (j : Fin 48) : 0.002 < ruleCoeff j ∧ |ruleNode j| < 1 := by
  have hw : 500*(weightW j:ℝ) > (meshScale:ℝ) ∧ |(rootW j:ℝ)| < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.2.1 j
  rw [ruleCoeff,ruleNode,abs_div,abs_of_pos ruleScale_pos,lt_div_iff₀ ruleScale_pos,
    div_lt_iff₀ ruleScale_pos]
  constructor <;> linarith

theorem rule_steps (j : Fin 47) :
    0 < ruleNode j.succ-ruleNode j.castSucc ∧ ruleNode j.succ-ruleNode j.castSucc < 1/13 := by
  have hw : 0 < (rootW j.succ:ℝ)-rootW j.castSucc ∧
      13*((rootW j.succ:ℝ)-rootW j.castSucc) < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.1 j
  rw [ruleNode,ruleNode,←sub_div,div_lt_iff₀ ruleScale_pos]
  exact ⟨div_pos hw.1 ruleScale_pos,by linarith⟩

theorem extreme_nodes : ruleNode 0-(-1) < 0.002 ∧ 1-ruleNode 47 < 0.002 := by
  have hw : 500*((rootW 0:ℝ)+meshScale) < (meshScale:ℝ) ∧
      500*((meshScale:ℝ)-rootW 47) < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.2.2
  rw [ruleNode,ruleNode,sub_lt_iff_lt_add,sub_lt_comm,div_lt_iff₀ ruleScale_pos,
    lt_div_iff₀ ruleScale_pos]
  constructor <;> linarith

theorem monomial_discrete (n : ℕ) :
    discreteW (fun x => x^n) = (weightedInteger n:ℝ)/(meshScale:ℝ)^(n+1) := by
  rw [weightedInteger,Int.cast_sum,Finset.sum_div]
  unfold discreteW
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [ruleCoeff,ruleNode,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm,pow_succ']

theorem monomial_exact (n : ℕ) :
    referenceW (fun x => x^n) = (targetMoment n:ℝ)/((n:ℝ)+1) := by
  rw [referenceW,integral_pow,one_pow,targetMoment]
  push_cast
  rfl

theorem rule_moments (n : ℕ) (hn : n < 96) :
    |discreteW (fun x => x^n)-referenceW (fun x => x^n)| < 1/(10:ℝ)^76 := by
  have he : |(weightedInteger n:ℝ)*(n+1:ℝ)-(targetMoment n:ℝ)*(meshScale:ℝ)^(n+1)| * 10^76 <
      (n+1:ℝ)*(meshScale:ℝ)^(n+1) := by
    have hw := moments_checked ⟨n,hn⟩
    unfold passes at hw
    exact_mod_cast hw
  have hp := ruleScale_pos
  have hd (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
      a/b-c/d = (a*d-c*b)/(b*d) := by field_simp
  rw [monomial_discrete,monomial_exact,hd _ _ _ _ (by positivity) (by positivity),
    abs_div,abs_of_pos (by positivity : 0 < (meshScale:ℝ)^(n+1)*((n:ℝ)+1)),
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm ((meshScale:ℝ)^(n+1))]
  exact he

end Wits.Gaussian.V13.FixedPath
end
end
