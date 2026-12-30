/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathYWeighted



public import WitsBenchmark.V13EndPathYSeamMap

public import WitsBenchmark.V13EndPathXFamily
public import WitsBenchmark.V13EndPathZWeights
public import WitsBenchmark.V13EndPathKSwitch

public import WitsBenchmark.V13EndPathYFrobenius
public import WitsBenchmark.V13EndPathABBand

/- Source module: V13EndPathYVerify -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
set_option Elab.async false

abbrev IMat := Fin 11 → Fin 11 → ℤ
abbrev RM := Fin 11 → Fin 11 → ℝ
def get11 (d : Fin 11 → List ℤ) (i j : Fin 11) := atIndex (d i) j.val
def boundN (i j : Fin 11) := max (get11 outerN i j) (get11 outerN j i)
def boundZ : IMat := get11 outerZ
def valueMat (A : IMat) (i j : Fin 11) := (A i j:ℝ)/matrixUnit
def rightCheck (A : IMat) (b : Fin 11 → ℤ) (i : Fin 11) := ∑ j, A i j*b j

theorem signs_checked : ∀ i j : Fin 11, 0 ≤ boundN i j ∧ boundZ i j = boundZ j i ∧
    (i ≠ j → boundZ i j ≤ 0) := by decide +kernel

theorem rows_checked : ∀ i : Fin 11, 0 < rightD i ∧ 0 < rightW i ∧
    10^9*rightCheck boundN rightD i < 428919*(matrixUnit:ℤ)*rightD i ∧
    535761*(matrixUnit:ℤ)*rightW i < 10^7*rightCheck boundZ rightW i := by decide +kernel

theorem comparisons_checked : ∀ i j : Fin 11,
    2*boundZ i j ≤ get11 crossLo i j + get11 crossLo j i ∧
    (i ≠ j → get11 crossHi i j + get11 crossHi j i ≤ -(2*boundZ i j)) ∧
    get11 crossLo i j ≤ get11 crossHi i j := by decide +kernel

theorem matrix_unit_pos : (0:ℝ) < matrixUnit := by norm_num [matrixUnit]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYDisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {A : Fin 11 → Fin 11 → ℝ} {b : Fin 11 → ℝ} {r : ℝ}

theorem upward_disk (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, matvec11 A b i ≤ r*b i) (u : Fin 11 → ℝ) :
    quad11 A u ≤ r*∑ i, u i^2 := by
  let e := fun i j => A i j*b j*(u i^2/b i)
  have he (i j : Fin 11) : 2*(A i j*(u i*u j)) ≤ e i j + e j i := by
    unfold e
    by_cases hh : i = j
    · subst j
      rw [mul_assoc (A i i),mul_div_cancel₀ _ (hb i).ne']
      exact le_of_eq (by ring)
    rw [hs j i]
    have h₀ := mul_le_mul_of_nonneg_left (two_entry (u:=u i) (v:=u j) (hb i) (hb j)) (ha i j hh)
    linarith only [h₀]
  have ht : 2*quad11 A u ≤ (∑ i, ∑ j, e i j) + ∑ i, ∑ j, e j i := by
    rw [quad11,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => he i j)
  have hx : (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j := Finset.sum_comm
  have hu : (∑ i, ∑ j, e i j) ≤ r*∑ i, u i^2 := row_square A b u r hb hr
  linarith only [ht,hx,hu]

theorem downward_disk (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, i ≠ j → A i j ≤ 0)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, r*b i ≤ matvec11 A b i) (u : Fin 11 → ℝ) :
    r*∑ i, u i^2 ≤ quad11 A u := by
  have he := upward_disk (A:=fun i j => -A i j) (r:=-r)
    (fun i j => congrArg Neg.neg (hs i j)) (fun i j h => neg_nonneg.mpr (ha i j h)) hb
    (by
      intro i
      simpa only [matvec11,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using
        (show -(matvec11 A b i) ≤ -(r*b i) from neg_le_neg (hr i))) u
  simpa only [quad11,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYNodeCap_T_M -/
@[expose] public section

/-! ### V13EndPathYNodeCap_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def barMass (i : Fin 13) (j : Fin 48) :=
  (((upperMass i).getD j.val 0:ℕ):ℝ)/massUnit160




end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYRows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem cast_right (C : IMat) (d : Fin 11 → ℤ) (k : Fin 11) :
    matvec11 (valueMat C) (fun j => (d j:ℝ)) k = (rightCheck C d k:ℝ)/matrixUnit := by
  rw [matvec11,rightCheck,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valueMat,div_mul_eq_mul_div,Int.cast_mul]

theorem positive_D (k : Fin 11) : 0 < (rightD k:ℝ) := by exact_mod_cast (rows_checked k).1
theorem positive_W (k : Fin 11) : 0 < (rightW k:ℝ) := by exact_mod_cast (rows_checked k).2.1

theorem upper_row (k : Fin 11) :
    matvec11 (valueMat boundN) (fun j => (rightD j:ℝ)) k < 0.000428919*(rightD k:ℝ) := by
  have hh : 10^9*(rightCheck boundN rightD k:ℝ) <
      428919*(matrixUnit:ℝ)*rightD k := by exact_mod_cast (rows_checked k).2.2.1
  rw [cast_right,div_lt_iff₀ matrix_unit_pos]
  linarith only [hh]

theorem lower_row (k : Fin 11) :
    0.0535761*(rightW k:ℝ) < matvec11 (valueMat boundZ) (fun j => (rightW j:ℝ)) k := by
  have hh : 535761*(matrixUnit:ℝ)*rightW k <
      10^7*(rightCheck boundZ rightW k:ℝ) := by exact_mod_cast (rows_checked k).2.2.2
  rw [cast_right,lt_div_iff₀ matrix_unit_pos]
  linarith only [hh]

theorem printed_rows (k : Fin 11) :
    matvec11 (valueMat boundN) (fun j => (rightD j:ℝ)) k / (rightD k:ℝ) < 0.00042892 ∧
    0.053576 < matvec11 (valueMat boundZ) (fun j => (rightW j:ℝ)) k / (rightW k:ℝ) := by
  rw [div_lt_iff₀ (positive_D _),lt_div_iff₀ (positive_W _)]
  constructor <;> linarith only [upper_row k,lower_row k,positive_D k,positive_W k]

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathYDiagonal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem n_nonneg (k l : Fin 11) : 0 ≤ valueMat boundN k l :=
  div_nonneg (Int.cast_nonneg (signs_checked k l).1) matrix_unit_pos.le

theorem n_symmetric (k l : Fin 11) : valueMat boundN k l = valueMat boundN l k := by
  rw [valueMat,valueMat,boundN,boundN,max_comm]

theorem z_nonpos (k l : Fin 11) (hne : k ≠ l) : valueMat boundZ k l ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr ((signs_checked k l).2.2 hne)) matrix_unit_pos.le

theorem z_symmetric (k l : Fin 11) : valueMat boundZ k l = valueMat boundZ l k := by
  rw [valueMat,valueMat,(signs_checked k l).2.1]

theorem finite_disk_bounds (u : Fin 11 → ℝ) :
    quad11 (valueMat boundN) u ≤ 0.000428919*∑ i, u i^2 ∧
    0.0535761*(∑ i, u i^2) ≤ quad11 (valueMat boundZ) u :=
  ⟨upward_disk n_symmetric (fun i j _ => n_nonneg i j) positive_D
    (fun k => (upper_row k).le) u,
   downward_disk z_symmetric z_nonpos positive_W (fun k => (lower_row k).le) u⟩

theorem raw_upper (k l : Fin 11) :
    valueMat (get11 outerN) k l ≤ valueMat boundN k l :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) matrix_unit_pos.le

theorem finite_gram (u : Fin 11 → ℝ) :
    quad11 (valueMat (get11 outerN)) (fun k => |u k|) ≤ 0.000428919*∑ k, u k^2 := by
  have h := (finite_disk_bounds (fun k => |u k|)).1
  simp only [sq_abs] at h
  refine le_trans ?_ h
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (raw_upper _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYCross -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def crossAdmits (C : RM) :=
  ∀ i j, valueMat (get11 crossLo) i j ≤ C i j ∧ C i j ≤ valueMat (get11 crossHi) i j
def symCross (C : RM) (i j : Fin 11) := (C i j + C j i)/2

theorem cross_possible : crossAdmits (valueMat (get11 crossLo)) := by
  intro i j
  exact ⟨le_rfl,div_le_div_of_nonneg_right
    (Int.cast_le.mpr (comparisons_checked i j).2.2) matrix_unit_pos.le⟩

theorem cross_symmetric {C : RM} (h : crossAdmits C) (i j : Fin 11) :
    valueMat boundZ i j ≤ symCross C i j ∧
    (i ≠ j → symCross C i j ≤ -valueMat boundZ i j) := by
  have hp := matrix_unit_pos
  have hl : 2*(boundZ i j:ℝ) ≤ (get11 crossLo i j:ℝ)+get11 crossLo j i := by
    exact_mod_cast (comparisons_checked i j).1
  obtain ⟨hi,hi'⟩ := h i j
  obtain ⟨hj,hj'⟩ := h j i
  unfold valueMat symCross at *
  constructor
  · have he := div_le_div_of_nonneg_right hl hp.le
    rw [add_div,mul_div_assoc] at he
    linarith only [he,hi,hj]
  · intro hne
    have hu : (get11 crossHi i j:ℝ)+get11 crossHi j i ≤ -(2*(boundZ i j:ℝ)) := by
      exact_mod_cast (comparisons_checked i j).2.1 hne
    have he := div_le_div_of_nonneg_right hu hp.le
    rw [add_div,neg_div,mul_div_assoc] at he
    linarith only [he,hi',hj']

theorem cross_entry {C : RM} (h : crossAdmits C) (u : Fin 11 → ℝ) (i j : Fin 11) :
    valueMat boundZ i j * (|u i| * |u j|) ≤ symCross C i j*(u i*u j) := by
  obtain ⟨hl,hu⟩ := cross_symmetric h i j
  rw [←abs_mul]
  by_cases he : 0 ≤ u i*u j
  · rw [abs_of_nonneg he];exact mul_le_mul_of_nonneg_right hl he
  · have hn : i ≠ j := fun hij => he (by rw [hij];exact mul_self_nonneg _)
    rw [abs_of_neg (lt_of_not_ge he),mul_neg,←neg_mul]
    exact mul_le_mul_of_nonpos_right (hu hn) (le_of_not_ge he)

theorem symmetric_quad (C : RM) (u : Fin 11 → ℝ) : quad11 (symCross C) u = quad11 C u := by
  have he : (∑ i, ∑ j, C j i*(u i*u j)) = quad11 C u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (u j)]
  have hh : 2*quad11 (symCross C) u = quad11 C u + ∑ i, ∑ j, C j i*(u i*u j) := by
    rw [quad11,quad11,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold symCross
    ring
  linarith only [he,hh]

theorem finite_cross {C : RM} (h : crossAdmits C) (u : Fin 11 → ℝ) :
    0.0535761*(∑ i, u i^2) ≤ quad11 C u := by
  have hh := (finite_disk_bounds (fun j => |u j|)).2
  simp only [sq_abs] at hh
  rw [←symmetric_quad]
  exact hh.trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => cross_entry h u i j)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYAllowance_M -/
@[expose] public section

/-! ### V13EndPathYAllowance -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def matrixPad : ℝ := 1/10^24

theorem absolute_energy (u : Fin 11 → ℝ) :
    (∑ i, |u i|)^2 ≤ 11*∑ i, u i^2 := by
  have ha := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 11 => (1:ℝ)) (fun i => |u i|)
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_ofNat,sq_abs] using ha

theorem error_allowance {A B : RM} (h : ∀ i j, |A i j - B i j| ≤ matrixPad)
    (u : Fin 11 → ℝ) : |quad11 A u-quad11 B u| ≤ (11*matrixPad)*∑ i, u i^2 := by
  have ht : |quad11 A u-quad11 B u| ≤ matrixPad*(∑ i, |u i|)^2 := by
    rw [quad11,quad11,←Finset.sum_sub_distrib,sq,Finset.sum_mul,Finset.mul_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => (∑ j, A i j*(u i*u j)) - ∑ j, B i j*(u i*u j))) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => A i j*(u i*u j)-B i j*(u i*u j))) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [←sub_mul,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
  refine ht.trans ((mul_le_mul_of_nonneg_left (absolute_energy u)
    (by norm_num [matrixPad])).trans_eq ?_)
  ring

theorem room_above {A B : RM} (he : ∀ i j, |A i j-B i j| ≤ matrixPad)
    (u : Fin 11 → ℝ)
    (hb : quad11 B u ≤ quad11 (valueMat (get11 outerN)) (fun i => |u i|)) :
    quad11 A u ≤ 0.000430*∑ i, u i^2 := by
  have hh := (abs_le.mp (error_allowance he u)).2
  unfold matrixPad at hh
  have hp : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [hp,hh,hb,finite_gram u]

theorem room_below {A B : RM} (he : ∀ i j, |A i j-B i j| ≤ matrixPad)
    (h : crossAdmits B) (u : Fin 11 → ℝ) :
    0.0535*(∑ i, u i^2) ≤ quad11 A u := by
  have hh := (abs_le.mp (error_allowance he u)).1
  unfold matrixPad at hh
  have hp : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [hp,hh,finite_cross h u]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYQuadratic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def nodeForm (w : Fin 13 → Fin 48 → ℝ) (g : Fin 13 → Fin 48 → Fin 11 → ℝ)
    (k l : Fin 11) := ∑ i, ∑ j, w i j*(g i j k*g i j l)

theorem gram_node (w : Fin 13 → Fin 48 → ℝ) (g : Fin 13 → Fin 48 → Fin 11 → ℝ)
    (u : Fin 11 → ℝ) :
    (∑ i, ∑ j, w i j * (∑ k, g i j k*u k)^2) = quad11 (nodeForm w g) u := by
  have he (i : Fin 13) (j : Fin 48) :
      w i j * (∑ k, g i j k*u k)^2 =
      ∑ k, ∑ l, w i j*(g i j k*g i j l)*(u k*u l) := by
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  calc
    _ = ∑ k, ∑ i, ∑ j, ∑ l, w i j*(g i j k*g i j l)*(u k*u l) := by
      rw [Finset.sum_comm (f:=fun k i => ∑ j, ∑ l, w i j*(g i j k*g i j l)*(u k*u l))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      unfold quad11 nodeForm
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm (f:=fun l i => ∑ j, w i j*(g i j k*g i j l)*(u k*u l))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gram_absolute {w W : Fin 13 → Fin 48 → ℝ}
    {g b : Fin 13 → Fin 48 → Fin 11 → ℝ}
    (hp : ∀ i j, 0 ≤ w i j) (hw : ∀ i j, w i j ≤ W i j)
    (hg : ∀ i j k, |g i j k| ≤ b i j k) (u : Fin 11 → ℝ) :
    (∑ i, ∑ j, w i j * (∑ k, g i j k*u k)^2) ≤
    quad11 (nodeForm W b) (fun k => |u k|) := by
  rw [←gram_node]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul (hw i j) ?_ (sq_nonneg _) ((hp i j).trans (hw i j))
  rw [←sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k => g i j k*u k)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg i j k) (abs_nonneg _)

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathYEnclosures -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def responseEnergy (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) :=
  pairing (n:=12) (trialCells θ v) sourcePdf x
    (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a)
    (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a)

def crossEnergy (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) :=
  gram (n:=12) (trialCells θ v) sourcePdf 0.04 x a

structure NodeInclusion (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) where
  wt : Fin 13 → Fin 48 → ℝ
  g : Fin 13 → Fin 48 → Fin 11 → ℝ
  γ : Fin 13 → Fin 48 → Fin 11 → ℝ
  trueGram : RM
  trueCross : RM
  sampled : RM
  weights_lo : ∀ i j, 0 ≤ wt i j
  weights_hi : ∀ i j, wt i j ≤ barMass i j
  node_upper : ∀ i j k, |g i j k| ≤ γ i j k
  sum_upper : ∀ i j, nodeForm barMass γ i j ≤ valueMat (get11 outerN) i j
  cross_interval : crossAdmits sampled
  energy : responseEnergy θ v x a = quad11 trueGram (scaledVel v)
  cross : crossEnergy θ v x a = quad11 trueCross (scaledVel v)
  errorGram : ∀ i j, |trueGram i j-nodeForm wt g i j| ≤ matrixPad
  errorCross : ∀ i j, |trueCross i j-sampled i j| ≤ matrixPad

variable {x a : ℝ}

theorem response_upper (h : NodeInclusion θ v x a) :
    responseEnergy θ v x a ≤ 0.000430*speedZero v^2 := by
  rw [h.energy,←speed_square]
  refine room_above h.errorGram (scaledVel v) ?_
  rw [←gram_node]
  refine (gram_absolute h.weights_lo h.weights_hi h.node_upper _).trans ?_
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (h.sum_upper k l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem cross_lower (h : NodeInclusion θ v x a) :
    0.0535*speedZero v^2 ≤ crossEnergy θ v x a := by
  rw [h.cross,←speed_square]
  exact room_below h.errorCross h.cross_interval _

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathXLink -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
def actualV (θ : ℝ) (v : Fin 14 → ℝ) := Real.sqrt (velSq (trialCells θ v)
    (switchWeight (n:=12) (trialCells θ v) sourcePdf 0))
def actualW (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) := Real.sqrt (travelSq θ v T)
def actualL (θ : ℝ) (v : Fin 14 → ℝ) := fitted (trialCells θ v) sourcePdf 0.04

theorem actualV_square (θ : ℝ) (v : Fin 14 → ℝ) :
    velSq (trialCells θ v) (switchWeight (n:=12) (trialCells θ v) sourcePdf 0) =
    actualV θ v^2 := by
  rw [actualV,Real.sq_sqrt]
  · unfold velSq
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sourcePdf_pos _).le (sq_nonneg _)

theorem actual_split (θ : ℝ) (v : Fin 14 → ℝ) :
    combined θ v = joinedMeasure (n:=12) (trialCells θ v) sourcePdf 1 := by
  unfold combined joinedMeasure
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indexed,localSource,switchSet,displaced,labelled,left,right,cut,trialCells,one_mul]

theorem actual_profile (θ : ℝ) (v : Fin 14 → ℝ) :
    signalAt (n:=12) (trialCells θ v) 1 = realStart θ v := by
  funext p
  simp only [signalAt,val,trialCells,realStart,raised,one_mul]

theorem physical_direction (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    -2*actualW θ v T * fieldNorm (n:=12) (trialCells θ v) sourcePdf 1
        (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 1) ≤
      deriv (physicalF θ v T) 0 := by
  letI : IsFiniteMeasure (α:=Fin (12+1) × ℝ) (combined θ v) := combinedFinite θ v
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have he := at_fixed_cut sourcePdf_cont sourcePdf_pos
    (trial_width ht hv 1 (right_mem_Icc.mpr zero_le_one)) (actual_split θ v)
    (V:=direction θ v T) (M:=commonBound θ v L) (N:=commonBound θ v L)
    (by rw [actual_profile];exact h) (by rw [actual_profile];exact h')
    0.04 (W:=actualW θ v T) (Real.sqrt_nonneg _) (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)))
  rw [actual_profile] at he
  rw [←cost_formula ht hv hm ha]
  exact he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYQNorm -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem q_integral (θ x : ℝ) (v : Fin 14 → ℝ) :
    pairing (n:=12) (trialCells θ v) sourcePdf x (fieldQ (n:=12) (trialCells θ v))
        (fieldQ (n:=12) (trialCells θ v)) =
      ∑ i, cellMass (displaced θ (fun j => x*v j)) i * lifted v i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fieldQ]
  rw [intervalIntegral.integral_const_mul,mul_comm,sq]
  rfl

theorem cut_box (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    nearCuts (displaced θ (fun j => x*v j)) :=
  fun i => (cut_displacement ht (v:=fun j => x*v j) (small_part hv hx) i).trans (by norm_num)

theorem q_norm_sq (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf x
        (fieldQ (n:=12) (trialCells θ v)) ^ 2 ≤ 6.24*speedZero v^2 := by
  rw [fieldNorm,Real.sq_sqrt (nonnegative_pair sourcePdf_pos (trial_width ht hv x hx) _),
    q_integral]
  exact lift_squares (cut_box ht hv x hx) v

theorem q_norm (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf x
      (fieldQ (n:=12) (trialCells θ v)) ≤ 2.6*speedZero v := by
  have hh : 0 ≤ speedZero v := Real.sqrt_nonneg _
  nlinarith only [hh,sq_nonneg (speedZero v),q_norm_sq ht hv x hx]

theorem speed_bounds (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0) :
    0.99*speedZero v^2 ≤ actualV θ v^2 ∧ actualV θ v^2 ≤ 1.01*speedZero v^2 := by
  have hh := real_density_ratio ht hv h₇ 0 (left_mem_Icc.mpr zero_le_one)
  rw [←speed_insert θ,←actualV_square]
  constructor
  · rw [velSq,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (trialCells θ v k.succ).vl = 0
    · simp [he]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh k he).1 (sq_nonneg _)
  · exact vel_compare _ fun k hk => (hh k hk).2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathXLimits -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem row_goal (ht : |θ-pinned| ≤ 0.000000035)
    (h : totalBody true true θ+1/10^33 ≤ 1.767/10^30) (v : Fin 14 → ℝ) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf 0
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ rowLimit := by
  have hh := trial_square ht v
  have ha := (abs_lt.mp (residual_errors ht).1).2
  unfold rowLimit
  nlinarith only [hh,ha,h]

theorem seam_goal (ht : |θ-pinned| ≤ 0.000000035) (h₇ : v 7 = 0)
    (h : totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32) :
    (∑ k : Fin 12, if (trialCells θ v k.succ).vl = 0 then (0:ℝ) else
      switchWeight (trialCells θ v) sourcePdf 0 k*jump (trialCells θ v) sourcePdf 0.04 0 k ^ 2)
    ≤ seamLimit^2 := by
  have ha := (abs_lt.mp (residual_errors ht).2.1).2
  apply (trial_seams ht h₇).trans
  unfold seamLimit
  linarith only [ha,h]

theorem two_residuals (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (h₇ : v 7 = 0)
    (h : totalBody true true θ+1/10^33 ≤ 1.767/10^30)
    (h' : totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32) :
    (∀ x ∈ Icc (0:ℝ) 1, fieldNorm (n:=12) (trialCells θ v) sourcePdf x
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ 2.5*rowLimit) ∧
    ((∑ k : Fin 12, if (trialCells θ v k.succ).vl = 0 then (0:ℝ) else
      switchWeight (trialCells θ v) sourcePdf 0 k*jump (trialCells θ v) sourcePdf 0.04 0 k ^ 2)
    ≤ seamLimit^2) :=
  ⟨trial_ordinary ht hv (row_goal ht h v),seam_goal ht h₇ h'⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYComparison_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
  (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)

def phaseResiduals (θ : ℝ) :=
    totalBody true true θ+1/10^33 ≤ 1.767/10^30 ∧
    totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32

def allInclusions (θ : ℝ) (v : Fin 14 → ℝ) :=
    ∀ x ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) x, Nonempty (NodeInclusion θ v x a)

theorem energy_limits (hi : allInclusions θ v) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) x) :
    responseEnergy θ v x a ≤ 0.000430*speedZero v^2 ∧
    0.0535*speedZero v^2 ≤ crossEnergy θ v x a := by
  obtain ⟨h⟩ := hi x hx a ha
  exact ⟨response_upper h,cross_lower h⟩

theorem response_norm (hi : allInclusions θ v) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf 1
      (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a) ≤
      Real.sqrt (0.000430*speedZero v^2) :=
  Real.sqrt_le_sqrt (energy_limits hi 1 (right_mem_Icc.mpr zero_le_one) a ha).1

include ht hv h₇ in
theorem comparison_of_inputs (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    InnerBounds (trialCells θ v) sourcePdf 0.04 weights12 (speedZero v) rowLimit seamLimit := by
  obtain ⟨hrow,hseam⟩ := two_residuals ht hv h₇ hr.1 hr.2
  refine ⟨Real.sqrt_nonneg _,by norm_num [rowLimit],by norm_num [seamLimit],speed_insert θ v,
    real_density_ratio ht hv h₇,hseam,hrow,q_norm ht hv,?_,?_⟩
  · intro a ha
    have hh : 0 ≤ speedZero v := Real.sqrt_nonneg _
    refine (response_norm hi a ha).trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_nonneg (speedZero v)]⟩
  · intro x hx a ha
    exact le_trans (by linarith only [sq_nonneg (speedZero v)]) (energy_limits hi x hx a ha).2


end Wits.Gaussian.V13.FixedPath
end
end
