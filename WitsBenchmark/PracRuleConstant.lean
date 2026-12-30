/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleWeights



/- Source module: PracRuleAt5_M -/
@[expose] public section

/-! ### PracRuleAt5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 16000
set_option maxHeartbeats 34000000
theorem atan5 :
    197395559849880758370049765194790293447585103787852101517688940241033969978243/10^78 ≤ Real.arctan (1/5) ∧
    Real.arctan (1/5) ≤ 197395559849880758370049765194790293447585103787852101517688940241033969978244/10^78 := by
  constructor
  · apply le_trans _ (angle_low (by norm_num : (0:ℝ) ≤ 1/5))
    norm_num [angle]
  apply (angle_high (by norm_num : (0:ℝ) ≤ 1/5)).trans
  norm_num [angle]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleAt239 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 16000
set_option maxHeartbeats 34000000
theorem atan239 :
    4184076002074723864538214959285452741048065307631950827019612887181778341422/10^78 ≤ Real.arctan (1/239) ∧
    Real.arctan (1/239) ≤ 4184076002074723864538214959285452741048065307631950827019612887181778341423/10^78 := by
  constructor
  · apply le_trans _ (angle_low (by norm_num : (0:ℝ) ≤ 1/239))
    norm_num [angle]
  apply (angle_high (by norm_num : (0:ℝ) ≤ 1/239)).trans
  norm_num [angle]

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRuleConstant -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem normal_226 :
    (C:ℝ) ≤ S*unitFactor ∧ (S:ℝ)*unitFactor ≤ C+2 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    apply le_of_sq_le_sq _ positive.le
    rw [mul_pow,hs,four_angles]
    norm_num [S,C]
    linarith only [atan5.2,atan239.1]
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs,four_angles]
  norm_num [S,C]
  linarith only [atan5.1,atan239.2]

theorem precise_constant :
    0 ≤ (C:ℝ)/S ∧ (C:ℝ)/S ≤ unitFactor ∧ unitFactor ≤ (C:ℝ)/S+2*unitErr := by
  obtain ⟨h1,h2⟩ := normal_226
  refine ⟨div_nonneg (by positivity) positive.le,?_,?_⟩
  · rwa [div_le_iff₀ positive,mul_comm]
  rw [unitErr,← mul_div_assoc,mul_one,← add_div,le_div_iff₀ positive,mul_comm]
  exact h2

end Wits.Gaussian.Reference.Rule
end
end
