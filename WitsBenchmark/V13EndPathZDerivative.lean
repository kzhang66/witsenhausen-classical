/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathKMeasure_M







/- Source module: V13EndPathKMeasurable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def permitted (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (L : Fin 13 → ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict (switchSet θ v i),
    |T x-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T x)

theorem real_continuous (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    Continuous (raised θ v i) := by
  have hz : Continuous (localZ θ i) := by unfold localZ;fun_prop
  unfold raised realSignal cellSeries
  apply Continuous.add _ continuous_const
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((cheb_cont k.val).comp hz)

theorem start_continuous (θ : ℝ) (v : Fin 14 → ℝ) : Continuous (realStart θ v) :=
  continuous_prod_of_discrete_left.mpr (real_continuous θ v)

theorem direction_measurable (θ : ℝ) (v : Fin 14 → ℝ) (hm : Measurable T) :
    Measurable (direction θ v T) :=
  (hm.comp measurable_snd).sub (start_continuous θ v).measurable

theorem label_values (hm : Measurable T) (ha : permitted θ v T L) (i : Fin 13) :
    ∀ᵐ p ∂indexed θ v i, p.1 = i ∧ p.2 ∈ switchSet θ v i ∧
      |T p.2-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T p.2) := by
  unfold indexed
  refine (ae_map_iff (show Measurable (fun x : ℝ => (i,x)) by fun_prop).aemeasurable ?_).mpr ?_
  · change MeasurableSet {p : Label | p.1 = i ∧ p.2 ∈ switchSet θ v i ∧
      |T p.2-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T p.2)}
    unfold allowed switchSet
    simp only [imp_iff_not_or,mem_Ioc,setOf_and,setOf_or]
    refine MeasurableSet.inter (measurable_fst (measurableSet_singleton i)) ?_
    refine MeasurableSet.inter (.inter (measurableSet_lt measurable_const measurable_snd)
      (measurableSet_le measurable_snd measurable_const)) ?_
    exact MeasurableSet.inter (measurableSet_le ((hm.comp measurable_snd).sub measurable_const).abs
      measurable_const) (.inter (.union (.const _) (measurableSet_le measurable_const
      (hm.comp measurable_snd))) (.union (.const _) (measurableSet_le (hm.comp measurable_snd)
        measurable_const)))
  · apply (withDensity_absolutelyContinuous (volume.restrict (switchSet θ v i))
      (fun x => ENNReal.ofReal (sourcePdf x))).ae_le
    filter_upwards [ae_restrict_mem (μ:=volume)
      (show MeasurableSet (switchSet θ v i) from measurableSet_Ioc),ha i] with x hx ht
    exact ⟨rfl,hx,ht⟩

theorem indexed_pos (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) : indexed θ v i ≠ 0 := by
  have he := true_bounds (t:=displaced θ v)
    (fun j => (cut_displacement ht hv j).trans (by norm_num)) i
  rw [←mass_from_labels ht hv] at he
  have hp := (mul_pos massUnit_pos (loN_pos i)).trans_le he.1
  intro h
  simp [weights,h] at hp

theorem combined_pos (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    combined θ v ≠ 0 := by
  intro h
  rw [combined,←Measure.sum_fintype,Measure.sum_eq_zero] at h
  exact indexed_pos ht hv 0 (h 0)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathXCoefficients -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


set_option maxRecDepth 60000
set_option maxHeartbeats 170000000
set_option Elab.async false

def absLeg (k j : ℕ) : ℕ :=
  if j ≤ k then (k+j).factorial / (j.factorial^2*(k-j).factorial) else 0
def legZ (k j : ℕ) : ℤ := (-1:ℤ)^j*(absLeg k j:ℤ)
def legBase : ℕ := Nat.factorial 91
def momentZ (k m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), legZ k j*(↑(legBase/(j+m+1)):ℤ)

theorem leg_data : ∀ k : Fin 46, legZ k.val 0 = 1 ∧
    (∀ j : Fin (k.val+1), absLeg k.val j.val*j.val.factorial ≤
      (k.val*(k.val+1))^j.val) ∧
    (∀ j : Fin 46, (legBase/(k.val+j.val+1))*(k.val+j.val+1) = legBase) := by
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZComplexT_M -/
@[expose] public section

/-! ### V13EndPathZComplexT -/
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

def Tdisk : ℕ → ℂ → ℂ
  | 0,_ => 1
  | 1,z => z
  | n+2,z => 2*z*Tdisk (n+1) z-Tdisk n z
def Ddisk : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,z => 2*Tdisk (n+1) z+2*z*Ddisk (n+1) z-Ddisk n z
def Sdisk : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 0
  | n+2,z => 4*Ddisk (n+1) z+2*z*Sdisk (n+1) z-Sdisk n z

theorem first_T (n : ℕ) (z : ℂ) : HasDerivAt (Tdisk n) (Ddisk n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 1
  | one => exact hasDerivAt_id' z
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' z).const_mul 2).mul hb).sub ha)) (Eq.symm ?_)
    rw [Ddisk,mul_one]

theorem second_T (n : ℕ) (z : ℂ) : HasDerivAt (Ddisk n) (Sdisk n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 0
  | one => exact hasDerivAt_const z 1
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((first_T (n+1) z).const_mul 2).add
      (((hasDerivAt_id' z).const_mul 2).mul hb)).sub ha)) (Eq.symm ?_)
    rw [Sdisk];ring

theorem Treal (n : ℕ) (x : ℝ) : Tdisk n x = (cheb n x:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,Tdisk]
  | one => simp [cheb,Tdisk]
  | more n ha hb => rw [Tdisk,recur,ha,hb];push_cast;rfl

theorem Tweight {R : ℝ} (hr : 1 ≤ R) (hz : 2*‖z‖*R+1 ≤ R^2) (n : ℕ) :
    ‖Tdisk n z‖ ≤ R^n := by
  have hp : 0 < R := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [Tdisk]
  | one =>
    rw [Tdisk,pow_one]
    nlinarith [norm_nonneg z]
  | more n ha hb =>
    rw [Tdisk]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) ha).trans ?_
    convert mul_le_mul_of_nonneg_right hz (show 0 ≤ R^n by positivity) using 1 <;>
      ring

theorem phase_weight (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖Tdisk n z‖ ≤ (5:ℝ)^n :=
  Tweight (by norm_num) (by linarith) n

theorem cell_weight (hz : ‖z‖ ≤ 3.5) (n : ℕ) : ‖Tdisk n z‖ ≤ (7.2:ℝ)^n :=
  Tweight (by norm_num) (by linarith) n

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZDisk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 1000
set_option maxHeartbeats 400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


variable {f : ℝ → ℝ} {B : ℝ} {F : ℂ → ℂ}

structure DiskBound (f : ℝ → ℝ) (F : ℂ → ℂ) (B : ℝ) : Prop where
  diff : DifferentiableOn ℂ F (Metric.closedBall 0 3.5)
  bound : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B
  agrees : ∀ x : ℝ, |x| ≤ 1.001 → (F x).re = f x

def tcoeff (F : ℂ → ℂ) (n : ℕ) := ((cauchyPowerSeries F 0 3.5).coeff n).re

theorem DiskBound.coefficient (h : DiskBound f F B) (n : ℕ) :
    |tcoeff F n| ≤ B*(3.5:ℝ)⁻¹^n := by
  have hI : (∫ θ : ℝ in (0)..2*Real.pi, ‖F (circleMap 0 3.5 θ)‖) ≤ B*(2*Real.pi) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
      (C := B) (f := fun θ => ‖F (circleMap 0 3.5 θ)‖) (by
        intro θ _
        rw [norm_norm]
        apply h.bound
        simp only [norm_circleMap_zero,abs_of_pos (by norm_num : (0:ℝ)<3.5), le_refl])
    rw [sub_zero,abs_of_pos Real.two_pi_pos,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hm := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm,inv_mul_cancel₀ Real.two_pi_pos.ne',mul_one] at hm
  let p := cauchyPowerSeries F 0 3.5
  refine le_trans (Complex.abs_re_le_norm (p.coeff n)) ?_
  have hh : ‖p.coeff n‖ ≤ ‖p n‖ := by
    have h₀ := (p n).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one,Finset.prod_const_one,mul_one] at h₀
    exact h₀
  refine hh.trans ((norm_cauchyPowerSeries_le F 0 3.5 n).trans ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<3.5)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)


end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathZDerivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def auxT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, z => 2*z*auxT (n+1) z-auxT n z

theorem aux_step (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*z*auxT (n+1) z-auxT n z := by rw [auxT]

theorem aux_link (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*cheb (n+1) z+auxT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT,cheb]
  | one => simp [auxT,cheb];ring
  | more n ih ik =>
    rw [aux_step (n+2),recur (n+1),ik,ih]
    linarith only [aux_step n z,ih]

theorem derivative_cheb (n : ℕ) (z : ℝ) :
    HasDerivAt (cheb n) ((n:ℝ)*auxT n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [auxT] using (show HasDerivAt (cheb 0) 0 z from hasDerivAt_const z 1)
  | one => simpa [auxT] using (show HasDerivAt (cheb 1) 1 z from hasDerivAt_id' z)
  | more n ih ik =>
    convert ((((hasDerivAt_id' z).const_mul 2).mul ik).sub ih) using 1
    · rfl
    push_cast
    linear_combination ((n:ℝ)+1)*aux_step n z + aux_link n z

theorem aux_bound (n : ℕ) {z R : ℝ} (hr : 1 ≤ R)
    (hb : ∀ k, k ≤ n → |cheb k z| ≤ R) :
    |auxT n z| ≤ (n:ℝ)*R := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT]
  | one => simpa [auxT] using hr
  | more n ih _ =>
    rw [aux_link]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith only [ih (fun k hk => hb k (by omega)),hb (n+1) (by omega)]

end Wits.Gaussian.V13.FixedPath
end
end
