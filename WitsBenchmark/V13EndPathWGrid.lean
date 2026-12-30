/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathYTight
public import WitsBenchmark.V13EndPathZWeights

public import WitsBenchmark.V13EndPathZRealRule

/- Source module: V13EndPathZMotion -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def spanW (t : Fin 14 → ℝ) (i : Fin 13) := t i.succ - t i.castSucc
def pointW (t : Fin 14 → ℝ) (i : Fin 13) (z : ℝ) :=
  spanW t i / 2*z+(t i.succ+t i.castSucc)/2

theorem point_combo (t : Fin 14 → ℝ) (i : Fin 13) (z : ℝ) :
    pointW t i z = t i.succ*((1+z)/2)+t i.castSucc*((1-z)/2) := by
  unfold pointW spanW
  ring

theorem combo_abs {a b z r : ℝ} (hz : |z| ≤ 1) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |a*((1+z)/2)+b*((1-z)/2)| ≤ r := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : 0 ≤ (1+z)/2 := by linarith
  have h₂ : 0 ≤ (1-z)/2 := by linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  refine (add_le_add (mul_le_mul_of_nonneg_right ha h₁) (mul_le_mul_of_nonneg_right hb h₂)).trans ?_
  exact le_of_eq (by ring)

theorem point_radius {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) : |pointW cutRef i z| ≤ 49.4 := by
  rw [point_combo]
  exact combo_abs hz (cut_radius _) (cut_radius _)

theorem lifted_motion (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    |pointW (displaced θ v) i z-pointW cutRef i z| ≤ 0.00200011 ∧
    |spanW (displaced θ v) i-spanW cutRef i| ≤ 2*0.00200011 := by
  have h₁ := cut_displacement ht hv i.succ
  have h₂ := cut_displacement ht hv i.castSucc
  constructor
  · rw [point_combo,point_combo,add_sub_add_comm,←sub_mul,←sub_mul]
    exact combo_abs hz h₁ h₂
  · unfold spanW
    rw [sub_sub_sub_comm,two_mul]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem mass_floor {t : Fin 14 → ℝ} (ht : nearCuts t) (i : Fin 13) :
    3/(10:ℝ)^16 < cellMass t i := by
  have h₁ : ∀ k, 400000000000000 ≤ loN k := by decide +kernel
  have h₂ : (400000000000000:ℝ) ≤ (loN i:ℝ) := by exact_mod_cast h₁ i
  refine lt_of_lt_of_le ?_ (true_bounds ht i).1
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h₂ massUnit_pos.le)
  have hu := Discrete.normal_units.1
  norm_num [Discrete.cMin, Discrete.units] at hu
  norm_num [massUnit,unitsH]
  linarith

theorem nominal_floor (i : Fin 13) : 3/(10:ℝ)^16 < cellMass cutRef i :=
  mass_floor (fun _ => by rw [sub_self,abs_zero];norm_num) i

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWGrid -/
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


def nodePoint (θ : ℝ) (i : Fin 13) (j : Fin 48) := pointW (phaseCut θ) i (ruleNode j)
def nodeSignal (θ : ℝ) (i : Fin 13) (j : Fin 48) := realSignal θ i (nodePoint θ i j)
def nodeWeight (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  ruleCoeff j*(phaseLength θ i/2)*sourcePdf (nodePoint θ i j)
def singleDensity (θ y : ℝ) (i : Fin 13) (j : Fin 48) :=
  nodeWeight θ i j * gauss (y-nodeSignal θ i j)
def gridDensity (θ y : ℝ) := ∑ i, ∑ j, singleDensity θ y i j
def gridFit (θ y : ℝ) :=
  (∑ i, ∑ j, singleDensity θ y i j*nodeSignal θ i j)/gridDensity θ y

def phaseCell (θ : ℝ) (i : Fin 13) := Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)

theorem width_pos (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1

theorem point_identity (θ : ℝ) (i : Fin 13) (z : ℝ) :
    pointW (phaseCut θ) i z-phaseCut θ i.castSucc = phaseLength θ i/2*(z+1) ∧
    phaseCut θ i.succ-pointW (phaseCut θ) i z = phaseLength θ i/2*(1-z) := by
  unfold pointW phaseLength spanW
  constructor <;> ring

theorem phase_point (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    {z : ℝ} (hz : |z| ≤ 1) : pointW (phaseCut θ) i z ∈ phaseCell θ i := by
  have hp := width_pos ht i
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold phaseCell
  rw [mem_Icc,←sub_nonneg,←sub_nonneg (a:=phaseCut θ i.succ),
    (point_identity θ i z).1,(point_identity θ i z).2]
  exact ⟨mul_nonneg (by positivity) (by linarith),mul_nonneg (by positivity) (by linarith)⟩

theorem from_cell (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (z : ℝ) :
    realSignal θ i (pointW (phaseCut θ) i z) = cellSeries θ i z := by
  have hp := width_pos ht i
  rw [realSignal,localZ,(point_identity θ i z).1]
  congr 1
  field_simp; ring

theorem grid_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0.00658 < ruleCoeff j*(phaseLength θ i/2) := by
  have hn := (nodes_checked j).1
  have hw := (lengths ht i).1
  nlinarith only [hn,hw]

theorem single_pos (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    0 < singleDensity θ y i j :=
  mul_pos (mul_pos (lt_trans (by norm_num) (grid_weight ht i j)) (sourcePdf_pos _))
    (mul_pos norm_pos (Real.exp_pos _))

end Wits.Gaussian.V13.FixedPath
end
end
