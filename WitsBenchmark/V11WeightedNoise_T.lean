/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.V11SwapAverage


/- Source module: V11CostTransfer_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
def psi (m n : Measure ℝ) (y : ℝ) := |post m y-post n y| * Real.sqrt (density m y)

theorem density_meas (m : Measure ℝ) [IsProbabilityMeasure m] : Measurable (density m) := by
  simpa only [Measure.map_id] using
    (show Measurable (density (m.map id)) by
      rw [funext (density_map m measurable_id)]
      exact mden m measurable_id)

theorem psi_meas (m n : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure n] :
    Measurable (psi m n) :=
  ((post_cont m).measurable.sub (post_cont n).measurable).abs.mul (density_meas _).sqrt



theorem scale_bound {F : ℝ → ℝ} (h : Bound volume F a) (c : ℝ) :
    Bound volume (fun y => c*F y) (c*a) := by
  refine ⟨measurable_const.mul h.meas,?_,?_⟩
  · simp only [mul_pow]
    exact h.int.const_mul _
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.sq (sq_nonneg _)


end Swap

end Wits.Gaussian.V11
end
end

/- Source module: V11WeightedNoise_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
def outside (r : ℝ) := {z : ℝ | r < |z|}
def high (r : ℝ) := (outside r).indicator (fun z => z^4)

theorem high_meas (r : ℝ) : Measurable (high r) :=
  (measurable_id.pow_const 4).indicator (measurableSet_lt measurable_const measurable_id.abs)

theorem high_nn (r z : ℝ) : 0 ≤ high r z :=
  indicator_nonneg (fun x _ => by positivity) _

theorem high_int (r : ℝ) : Integrable (high r) noise :=
  (Transfer.noise_int 4).indicator (measurableSet_lt measurable_const measurable_id.abs)

theorem high_split (r z : ℝ) : (z^2)^2 ≤ r^4 + high r z := by
  by_cases hz : r < |z|
  · rw [high,indicator_of_mem (show z ∈ outside r from hz)]
    linarith [show 0 ≤ r^4 by positivity]
  have he := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hz) 4
  rw [Even.pow_abs (by decide : Even 4)] at he
  linarith [high_nn r z]

end Swap

end Wits.Gaussian.V11
end
end
