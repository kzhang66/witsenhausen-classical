/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathYTight
public import WitsBenchmark.V13EndPathZConstants
public import WitsBenchmark.V13EndPathWGrid

public import WitsBenchmark.V13EndPathYSeamMap

/- Source module: V13EndPathYMatrix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def qLift (i : Fin 13) (k : Fin 11) :=
  (atIndex (liftRows i) k.val:ℝ)/liftScale
def unitLift (i : Fin 13) (k : Fin 11) := qLift i k/lam k

theorem lift_scale_pos : 0 < (liftScale:ℝ) := by norm_num [liftScale]
theorem lam_scale_pos : 0 < (lambdaUnit:ℝ) := by norm_num [lambdaUnit]
theorem q_scale_pos : 0 < (qScale:ℝ) := by norm_num [qScale]

theorem lam_num_pos (k : Fin 11) : 0 < lambdaN k := by
  by_contra! he
  have hh := lam_pos k
  rw [lam,Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div] at hh
  exact lt_irrefl _ hh

theorem q_abs (i : Fin 13) (k : Fin 11) : |qLift i k| = (qInt i k:ℝ)/liftScale := by
  rw [qLift,qInt,abs_div,abs_of_pos lift_scale_pos,Nat.cast_natAbs,Int.cast_abs]

theorem lift_difference (i j : Fin 13) (k : Fin 11) :
    |qLift i k-qLift j k|/lam k < 1.33*10^8 := by
  let b := atIndex (liftRows i) k.val-atIndex (liftRows j) k.val
  have hh : (b.natAbs:ℝ)*lambdaUnit < 133*10^6*(liftScale:ℝ)*lambdaN k := by
    exact_mod_cast check_differences i j k
  simp only [b,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at hh
  rw [div_lt_iff₀ (lam_pos k),qLift,qLift,←sub_div,abs_div,abs_of_pos lift_scale_pos,
    lam,←mul_div_assoc,div_lt_div_iff₀ lift_scale_pos lam_scale_pos]
  linarith only [hh]

theorem unit_abs (i : Fin 13) (k : Fin 11) :
    |unitLift i k| = (qInt i k:ℝ)*lambdaUnit/((liftScale:ℝ)*lambdaN k) := by
  rw [unitLift,abs_div,q_abs,abs_of_pos (lam_pos k),lam,div_div_eq_mul_div,div_mul_eq_mul_div,←div_mul_eq_div_div]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYEntry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem q_den (k : Fin 11) : 0 < 50*unitsH*liftScale^2*lambdaN k^2 :=
  Nat.mul_pos (by decide) (pow_pos (lam_num_pos k) _)

theorem mass_cap (i : Fin 13) {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m ≤ 4*(hiN i:ℝ)/(50*unitsH) := by
  refine hm.trans ?_
  rw [massUnit]
  have hh := density_limit
  norm_num [unitsH]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (hiN i))]

theorem entry_cap (i : Fin 13) (k : Fin 11) {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m*unitLift i k^2 ≤ (qEntryN i k:ℝ)/qScale := by
  have he := EqualMix.up_le (4*hiN i*qInt i k^2*lambdaUnit^2*qScale) (q_den k)
  change _ ≤ (qEntryN i k:ℝ) at he
  push_cast at he
  refine (mul_le_mul_of_nonneg_right (mass_cap i hm) (sq_nonneg _)).trans
    ((le_of_eq ?_).trans (div_le_div_of_nonneg_right he q_scale_pos.le))
  rw [←sq_abs,unit_abs,div_pow,mul_pow,mul_pow,div_mul_div_comm,←div_mul_eq_div_div]
  rw [mul_div_mul_right _ _ q_scale_pos.ne']
  congr 1 <;> ring

theorem q_total : (∑ i, (qRowN i:ℝ))/qScale < 6.24 := by
  have hh : (100:ℝ)*(∑ i, (qRowN i:ℝ)) < 624*qScale := by exact_mod_cast check_frob
  rw [div_lt_iff₀ q_scale_pos]
  linarith only [hh]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYFrobenius -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def colSquared (i : Fin 13) := ∑ k, unitLift i k ^ 2
def frobWeight (t : Fin 14 → ℝ) := ∑ i, cellMass t i*colSquared i

theorem q_row {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m*colSquared i ≤ (qRowN i:ℝ)/qScale := by
  rw [colSquared,qRowN,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => entry_cap i j hm

theorem frobenius_sq {t : Fin 14 → ℝ} (ht : nearCuts t) :
    frobWeight t < 6.24 := by
  refine lt_of_le_of_lt ?_ q_total
  rw [frobWeight,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => q_row (true_bounds ht j).2

theorem lift_decompose (v : Fin 14 → ℝ) (i : Fin 13) :
    lifted v i = ∑ k, unitLift i k * scaledVel v k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unitLift,scaledVel,←mul_assoc,div_mul_cancel₀ _ (lam_pos k).ne']
  rfl

theorem lift_cauchy (v : Fin 14 → ℝ) (i : Fin 13) :
    lifted v i^2 ≤ colSquared i * speedZero v^2 := by
  rw [lift_decompose,←speed_square]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem lift_squares {t : Fin 14 → ℝ} (ht : nearCuts t) (v : Fin 14 → ℝ) :
    (∑ i, cellMass t i * lifted v i ^ 2) ≤ 6.24*speedZero v^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (frobenius_sq ht).le (sq_nonneg _))
  rw [frobWeight,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 ≤ cellMass t i :=
    le_trans (mul_nonneg massUnit_pos.le (Nat.cast_nonneg _)) (true_bounds ht i).1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (lift_cauchy v i) hp

end Wits.Gaussian.V13.FixedPath
end
end
