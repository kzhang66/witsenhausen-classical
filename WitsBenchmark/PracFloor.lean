/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.CentralDensity
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.TraceRisk
import WitsBenchmark.V14Names
public import WitsBenchmark.CP85TallyTrialBins_M


public import WitsBenchmark.PracTaylor

/- Source module: PracCubes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem cubed_lower (m u : ℕ) (hm : 0 < (m:ℝ)) :
    (cubed m u:ℝ)/(6*(m:ℝ)^3) ≤ exp ((u:ℝ)/m) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) 4)
  unfold cubed cubeNum cubeOdd
  norm_num [Finset.sum_range_succ,Nat.factorial]
  apply le_of_eq;field_simp [hm.ne'];ring

theorem rev_lower (m u : ℕ) (hm : 0 < (m:ℝ)) :
    (rev m u:ℝ)/(6*(m:ℝ)^3) ≤ exp (-((u:ℝ)/m)) := by
  by_cases h : cubeNum m u ≤ cubeOdd m u
  · rw [rev,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div];exact (Real.exp_pos _).le
  apply le_trans _ (Central.cubic_floor (by positivity))
  rw [rev,Nat.cast_sub (le_of_not_ge h)]
  unfold cubeNum cubeOdd
  push_cast
  apply le_of_eq;field_simp [hm.ne'];ring

theorem over_upper (m u : ℕ) (hm : 0 < (m:ℝ)) (hu : u ≤ m) :
    exp ((u:ℝ)/m) ≤ ((2*m*cubed m u+u^4:ℕ):ℝ)/(12*(m:ℝ)^4) := by
  have h := Real.exp_bound' (x:=(u:ℝ)/m) (by positivity)
    (by rw [div_le_one hm];exact_mod_cast hu) (by decide : 0<4)
  have ht : 0 ≤ ((u:ℝ)/m)^4 := by positivity
  apply h.trans
  unfold cubed cubeNum cubeOdd
  norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : ((2:ℝ)*m*(6*(m:ℝ)^3+3*m*(u:ℝ)^2+(6*(m:ℝ)^2*u+(u:ℝ)^3))+(u:ℝ)^4)/(12*(m:ℝ)^4) =
      1+(u:ℝ)/m+((u:ℝ)/m)^2/2+((u:ℝ)/m)^3/6+((u:ℝ)/m)^4/12 := by
    field_simp [hm.ne'];ring
  linarith only [he,ht]

theorem low_pow (u : ℕ) :
    (below u:ℝ) ≤ (unit:ℝ)*exp ((u:ℝ)/base) := by
  have h := pow_le_pow_left₀ (by positivity) (cubed_lower arg u (by norm_num [arg,base,mesh])) 8
  rw [div_pow,← Real.exp_nat_mul,div_le_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [below,unit,Nat.cast_pow, mul_comm]
  push_cast
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

theorem before_pow (u : ℕ) :
    (before u:ℝ) ≤ (unit:ℝ)*exp (-((u:ℝ)/base)) := by
  have h := pow_le_pow_left₀ (by positivity) (rev_lower arg u (by norm_num [arg,base,mesh])) 8
  rw [div_pow,← Real.exp_nat_mul,div_le_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [before,unit,Nat.cast_pow,mul_comm]
  push_cast
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

theorem high_pow (u : ℕ) (hu : u ≤ arg) :
    (overUnit:ℝ)*exp ((u:ℝ)/base) ≤ (over u:ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (over_upper arg u (by norm_num [arg,base,mesh]) hu) 8
  rw [div_pow,← Real.exp_nat_mul,le_div_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [over,overUnit,Nat.cast_pow,mul_comm]
  push_cast at h ⊢
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracFloor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem base_pos : 0 < (base:ℝ) := by norm_num [base,mesh]
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem mesh_pos : 0 < (mesh:ℝ) := by norm_num [mesh]
theorem twice_pos : 0 < (twice:ℝ) := by norm_num [twice,mesh]
theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit,arg,base,mesh]
theorem over_pos : 0 < (overUnit:ℝ) := by norm_num [overUnit,arg,base,mesh]

theorem round_up (m n : ℕ) (hn : 0 < (n:ℝ)) :
    (m:ℝ) ≤ (n:ℝ)*((m/n+1:ℕ):ℝ) := by
  have hn' : 0 < n := by exact_mod_cast hn
  exact_mod_cast (Nat.lt_mul_div_succ m hn').le

theorem round_down (m n : ℕ) :
    (n:ℝ)*((m/n:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.mul_div_le m n

theorem trim_up (m n : ℕ) :
    (m:ℝ)-(n:ℝ) ≤ ((m-n:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show m ≤ m-n+n by omega)

theorem trim_down {m n : ℕ} (hx : 0 ≤ x) (hu : (m:ℝ)-(n:ℝ) ≤ x) :
    ((m-n:ℕ):ℝ) ≤ x := by
  rcases le_total n m with h|h
  · rwa [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero];exact hx

theorem first_upper {u : ℕ} (hu : 0 < (u:ℝ)) (hv : u ≤ arg) :
    F ((u:ℝ)/base) ≤ (((over u-overUnit)*base*scale/(overUnit*u)+1:ℕ):ℝ)/scale := by
  have hb := base_pos
  have hs := scale_pos
  have ho := over_pos
  have hr := round_up ((over u-overUnit)*base*scale) (overUnit*u)
    (by rw [Nat.cast_mul];positivity)
  have ht := trim_up (over u) overUnit
  have he := F_eq ((u:ℝ)/base)
  rw [div_mul_eq_mul_div,div_eq_iff hb.ne'] at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hr
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho hu)
  linarith only [hr,mul_le_mul_of_nonneg_right ((sub_le_sub_right (high_pow u hv) _).trans ht)
      (mul_pos hb hs).le,congrArg (fun x : ℝ => x*overUnit*scale) he]

theorem first_lower {u : ℕ} (hu : 0 < (u:ℝ)) :
    F (-((u:ℝ)/base)) ≤ (((unit-before u)*base*scale/(unit*u)+1:ℕ):ℝ)/scale := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_up ((unit-before u)*base*scale) (unit*u)
    (by rw [Nat.cast_mul];positivity)
  have ht := trim_up unit (before u)
  have he := F_eq (-((u:ℝ)/base))
  rw [← neg_div,div_mul_eq_mul_div,div_eq_iff hb.ne',neg_div] at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hr
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho hu)
  linarith only [hr,mul_le_mul_of_nonneg_right ((sub_le_sub_left (before_pow u) _).trans ht)
      (mul_pos hb hs).le,congrArg (fun x : ℝ => x*unit*scale) he]

end Wits.Gaussian.Local.Low.GridBound
end
end
