/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathAEValues_T
public import WitsBenchmark.V13EndPathABScale
public import WitsBenchmark.CP56WideFields

public import WitsBenchmark.V14PhasePackLink

public import WitsBenchmark.V13EndPathYComparison_T
public import WitsBenchmark.V13EndPathABBand

/- Source module: V13EndPathAETrace_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


structure ArchiveTrace : Prop where
  bodyM : ∀ i j, weight430 pinned i j = lineMass (phaseLine i j)
  edgeM : ∀ k, source430 (seam pinned k) = lineMass (phaseEdge k)
  lastM : source430 (phaseCut pinned 13) = lineMass endRow
  G : ∀ i j n, g430 (sweep (sample7 n)) i j = lineValues (phaseLine i j) n
  D : ∀ k n, jump430 (sweep (sample7 n)) k = lineValues (phaseEdge k) n
  F : ∀ n, force430 (sweep (sample7 n)) = lineValues endRow n

theorem tabulate_phase (g : ℝ → ℤ) :
    phaseSamples g = (fun n => val430 (g (sweep (sample7 n)))) := rfl





end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V14PhaseMassChecked -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

theorem seamM : ∀ k, source430 (seam pinned k) = lineMass (phaseEdge k) := by
  simp only [seam, edge_eq]
  decide +kernel

theorem tailM : source430 (phaseCut pinned 13) = lineMass endRow := by
  rw [edge_eq]
  decide +kernel

private theorem massRow0 : ∀ j, weightZ 0 j = lineMass (phaseLine 0 j) := by decide +kernel
private theorem massRow1 : ∀ j, weightZ 1 j = lineMass (phaseLine 1 j) := by decide +kernel
private theorem massRow2 : ∀ j, weightZ 2 j = lineMass (phaseLine 2 j) := by decide +kernel
private theorem massRow3 : ∀ j, weightZ 3 j = lineMass (phaseLine 3 j) := by decide +kernel
private theorem massRow4 : ∀ j, weightZ 4 j = lineMass (phaseLine 4 j) := by decide +kernel
private theorem massRow5 : ∀ j, weightZ 5 j = lineMass (phaseLine 5 j) := by decide +kernel
private theorem massRow6 : ∀ j, weightZ 6 j = lineMass (phaseLine 6 j) := by decide +kernel
private theorem massRow7 : ∀ j, weightZ 7 j = lineMass (phaseLine 7 j) := by decide +kernel
private theorem massRow8 : ∀ j, weightZ 8 j = lineMass (phaseLine 8 j) := by decide +kernel
private theorem massRow9 : ∀ j, weightZ 9 j = lineMass (phaseLine 9 j) := by decide +kernel
private theorem massRow10 : ∀ j, weightZ 10 j = lineMass (phaseLine 10 j) := by decide +kernel
private theorem massRow11 : ∀ j, weightZ 11 j = lineMass (phaseLine 11 j) := by decide +kernel
private theorem massRow12 : ∀ j, weightZ 12 j = lineMass (phaseLine 12 j) := by decide +kernel
theorem panelM : ∀ i j, weight430 pinned i j = lineMass (phaseLine i j) := by
  simp only [weight_eq]
  intro i
  fin_cases i
  · exact massRow0
  · exact massRow1
  · exact massRow2
  · exact massRow3
  · exact massRow4
  · exact massRow5
  · exact massRow6
  · exact massRow7
  · exact massRow8
  · exact massRow9
  · exact massRow10
  · exact massRow11
  · exact massRow12

structure PhaseSamplesMatch : Prop where
  G : ∀ i j n, g430 (sweep (sample7 n)) i j = lineValues (phaseLine i j) n
  D : ∀ k n, jump430 (sweep (sample7 n)) k = lineValues (phaseEdge k) n
  F : ∀ n, force430 (sweep (sample7 n)) = lineValues endRow n

theorem match_iff : ArchiveTrace ↔ PhaseSamplesMatch :=
  ⟨fun h => ⟨h.G,h.D,h.F⟩,fun h => ⟨panelM,seamM,tailM,h.G,h.D,h.F⟩⟩

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseNodeCap_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11

variable {θ z : ℝ} {v : Fin 14 → ℝ}

theorem sharper_ratio (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z| ≤ 1) (i : Fin 13) :
    sourceW (displaced θ v) i z/sourceW cutRef i z < 1.00465 := by
  obtain ⟨hx,hl⟩ := lifted_motion ht hv hz i
  have hd := exponent_motion (point_radius hz i) hx
  have hu : spanW (displaced θ v) i/spanW cutRef i ≤ 1+2*0.00200011/6.58 := by
    rw [div_le_iff₀ (nominal_width i)]
    have hc : 6.581 ≤ spanW cutRef i := (width_center i).1
    linarith only [(abs_le.mp hl).2,hc]
  have hy : Real.exp (-(pointW (displaced θ v) i z^2/50)- -(pointW cutRef i z^2/50)) ≤
      1/(1-50*0.00200011/25) :=
    (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  rw [exact_factor]
  exact lt_of_le_of_lt (mul_le_mul hu hy (Real.exp_pos _).le (by norm_num)) (by norm_num)

set_option maxHeartbeats 16000000 in
private theorem archived_node_cap : ∀ (i : Fin 13) (j : Fin 48),
    100465 * (lineMass (phaseLine i j) + 10261) * (massUnit160:ℤ) ≤
      100000 * (((upperMass i).getD j.val 0:ℕ):ℤ) * d430 := by
  decide +kernel

/-- At each of the 624 nodes the archived integer mass and its error
allowance fit inside the stored upper endpoint after displacement. -/
theorem nominal_node_cap (i : Fin 13) (j : Fin 48) :
    1.00465 * nodeWeight pinned i j ≤ barMass i j := by
  have he := (abs_le.mp (node_weight_error (θ:=pinned) (by norm_num) i j)).1
  rw [panelM,val430,eps430] at he
  have hh : 100465 * ((lineMass (phaseLine i j):ℝ) + 10261) * massUnit160 ≤
      100000 * (((upperMass i).getD j.val 0:ℕ):ℝ) * d430 := by
    exact_mod_cast archived_node_cap i j
  have hw : nodeWeight pinned i j ≤ ((lineMass (phaseLine i j):ℝ)+10261)/d430 := by
    rw [add_div]
    rw [← mul_div_assoc,mul_one] at he
    linarith only [he]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 1.00465)).trans ?_
  rw [barMass,←mul_div_assoc,div_le_div_iff₀ d430_pos (by norm_num [massUnit160])]
  linarith only [hh]

theorem moved_node_cap (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) :
    0 < moveM θ v (i,j) ∧ moveM θ v (i,j) ≤ barMass i j := by
  refine ⟨(moved_strip ht hv).positive (i,j), le_trans ?_ (nominal_node_cap i j)⟩
  have hp : 0 < sourceW cutRef i (ruleNode j) := by
    have := nominal_width i
    have := norm_pos
    unfold sourceW sourceShape
    positivity
  have hu := (div_lt_iff₀ hp).mp (sharper_ratio ht hv (nodes_checked j).2.le i)
  have hi : nodeWeight pinned i j = ruleCoeff j * sourceW cutRef i (ruleNode j) := by
    have hs : phaseCut pinned = cutRef := funext switch_zero
    simp only [nodeWeight,sourceW,sourcePdf,nodePoint,phaseLength,spanW,hs,mul_assoc]
  rw [hi,mul_left_comm (1.00465:ℝ)]
  exact mul_le_mul_of_nonneg_left hu.le ((by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le)


end Wits.Gaussian.V14.Phase
end
end
