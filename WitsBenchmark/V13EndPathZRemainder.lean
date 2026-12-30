/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZWeights



/- Source module: V13EndPathZCertDisk_M -/
@[expose] public section

/-! ### V13EndPathZCertDisk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


set_option maxHeartbeats 260000000
set_option maxRecDepth 40000
set_option Elab.async false

def indexCut (j : Fin 14) := atIndex (arcColumns (initial j))
def intervalRow (i : Fin 13) (k : ℕ) := indexCut i.succ k - indexCut i.castSucc k
def indexU (i : Fin 13) (k : Fin 11) := atIndex (coeffRow i k)

def scaleVal (G : ℕ → ℕ) (a : ℕ → ℤ) :=
  ∑ j ∈ Finset.range 21, (a j).natAbs*G j
def scaleU (G H : ℕ → ℕ) (i : Fin 13) :=
  ∑ k : Fin 11, scaleVal G (indexU i k)*H k.val

def tph := majT 1
def dph (k : ℕ) := majD 1 k*250
def sph (k : ℕ) := majS 1 k*250*250
def bandT (k : ℕ) := if k = 0 then 0 else majT 4 k
def oneT (_ : ℕ) := 1

theorem cut_disk_check : ∀ j, 100*scaleVal dph (indexCut j) < 134*arcScale ∧
    100*scaleVal sph (indexCut j) < 2*arcScale := by decide +kernel

theorem interval_disk_check : ∀ i, 100*scaleVal dph (intervalRow i) < 134*arcScale ∧
    100*scaleVal sph (intervalRow i) < 2*arcScale := by decide +kernel

theorem profile_disk_check : ∀ i, 100*scaleU dph oneT i < 139*arcScale ∧
    100*scaleU sph oneT i < 2*arcScale ∧
    100*scaleU tph bandT i < 180*arcScale ∧
    100*scaleU dph (majT 4) i < 200*arcScale ∧
    100*scaleU tph (majD 4) i < 50*arcScale ∧
    100*scaleU dph (majD 4) i < 30*arcScale ∧
    100*scaleU tph (majS 4) i < 4*arcScale := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZDerivativeWeights -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def Udisk : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 1
  | k+2,z => 2*z*Udisk (k+1) z-Udisk k z

theorem U_step (k : ℕ) (z : ℂ) :
    Udisk (k+2) z = 2*z*Udisk (k+1) z-Udisk k z := by rw [Udisk]

theorem T_step (k : ℕ) (z : ℂ) :
    Tdisk (k+2) z = 2*z*Tdisk (k+1) z-Tdisk k z := by rw [Tdisk]

theorem U_T (k : ℕ) (z : ℂ) : Udisk (k+2) z = 2*Tdisk (k+1) z+Udisk k z := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Udisk,Tdisk]
  | one => simp [Udisk,Tdisk];ring
  | more n ha hb =>
    rw [U_step (n+2),T_step (n+1),hb]
    linear_combination -(U_step n z) - ha

theorem D_U (k : ℕ) (z : ℂ) : Ddisk k z = (k:ℂ)*Udisk k z := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Udisk,Ddisk]
  | one => simp [Udisk,Ddisk]
  | more n ha hb =>
    rw [Ddisk,hb,ha]
    push_cast
    linear_combination -((n:ℂ)+1)*U_step n z - U_T n z

theorem U_limit (hz : ‖z‖ ≤ 3.5) (k : ℕ) : ‖Udisk k z‖ ≤ (7.2:ℝ)^(k-1) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Udisk]
  | one => norm_num [Udisk]
  | more n ha hb =>
    rw [U_step]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    cases n with
    | zero =>
      norm_num [Udisk]
      linarith
    | succ k =>
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at ha hb ⊢
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)) hb
        (norm_nonneg _) (by norm_num)
      refine (add_le_add hh ha).trans ?_
      rw [show k+1+2-1 = k+1+1 by omega,pow_succ _ (k+1),pow_succ _ k]
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 7.2) k]

theorem derivative_weights (hz : ‖z‖ ≤ 3.5) (k : ℕ) :
    ‖deriv (Tdisk k) z‖ ≤ (k:ℝ)^2*7.2^(k-1) := by
  rw [(first_T _ _).deriv,D_U,norm_mul,Complex.norm_natCast]
  exact mul_le_mul (by exact_mod_cast (show k ≤ k^2 by nlinarith))
    (U_limit hz k) (norm_nonneg _) (by positivity)

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathZRemainder -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {f : ℝ → ℝ} {B r : ℝ} {F : ℂ → ℂ}

def truncW (F : ℂ → ℂ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, x^k*tcoeff F k

theorem positive_B (h : DiskBound f F B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 (by norm_num))

theorem series_tail (h : DiskBound f F B) (hx : |x| ≤ r) (hr : r ≤ 1.001) (n : ℕ) :
    |f x-truncW F n x| ≤ B*(r/3.5)^n*(1-r/3.5)⁻¹ := by
  have hr₀ := (abs_nonneg _).trans hx
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ r/3.5 by positivity)
    (by rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3.5)];linarith)
  have hh := (hasSum_nat_add_iff' n).mpr (h.sum_series (hx.trans hr))
  rw [← Real.norm_eq_abs]
  refine hh.norm_le_of_bounded (hg.mul_left (B*(r/3.5)^n)) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx (k+n)) (h.coefficient _)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [←mul_assoc, mul_comm (r^(k+n)),mul_assoc,←mul_pow,←div_eq_mul_inv, pow_add]
  exact le_of_eq (by ring)

theorem error45 (h : DiskBound f F 1000000) (hx : |x| ≤ 1.00061) :
    |f x-truncW F 46 x| < 1.4/10^19 :=
  (series_tail h hx (by norm_num) 46).trans_lt (by norm_num)

theorem error95 (h : DiskBound f F B) (hx : |x| ≤ 1) :
    |f x-truncW F 96 x| ≤ B*((3.5:ℝ)⁻¹)^96*1.4 := by
  have he := series_tail h hx (by norm_num) 96
  rw [one_div,show (1-(3.5:ℝ)⁻¹)⁻¹ = 1.4 by norm_num] at he
  exact he

end Wits.Gaussian.V13.FixedPath
end
end
