/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathWGaussian_M



/- Source module: V13EndPathWBoundary -/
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


theorem boundary_ratio (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x * gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y := by
  obtain ⟨hx,_⟩ := near_node ht i he
  obtain ⟨k,hk,hs,hm⟩ := cut_to_grid ht i he
  have hn : nodePoint θ i k ∈ phaseCell θ i := phase_point ht i (nodes_checked k).2.le
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht hx).2.1.1.le.trans (by norm_num)
  let a := nodeSignal θ i k
  let u := realSignal θ i x
  let c := nodePoint θ i k
  let d := (c^2-x^2)/50+((y-a)^2-(y-u)^2)/2
  have hd : d ≤ 0.1 :=
    factor_exponents (cell_radius ht hx).le (cell_radius ht hn).le hk hu
      (grid_amplitude ht i k).le hs.le hy rfl
  have hr : Real.exp d ≤ 200*(ruleCoeff k*(phaseLength θ i/2)) :=
    ((Real.exp_le_exp.mpr hd).trans (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num))).trans (by linarith)
  have hrel : sourcePdf x*gauss (y-u) =
      Real.exp d*(sourcePdf c*gauss (y-a)) := by
    unfold gauss sourcePdf sourceShape
    rw [show d = -(x^2/50)-((y-u)^2/2)- (-(c^2/50)-((y-a)^2/2)) by unfold d;ring,
      Real.exp_sub]
    simp only [sub_eq_add_neg,Real.exp_add]
    field_simp
  have hp := mul_nonneg (sourcePdf_pos c).le (show 0 ≤ gauss (y-a) from
    (mul_pos norm_pos (Real.exp_pos _)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (retain_one ht y i k) (by norm_num : (0:ℝ)≤200))
  change sourcePdf x*gauss (y-u) ≤ 200*(ruleCoeff k*(phaseLength θ i/2)*sourcePdf c*gauss (y-a))
  rw [hrel]
  exact (mul_le_mul_of_nonneg_right hr hp).trans_eq (by ring)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWResponse -/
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

variable {z τ : ℂ} {r : ℕ}

def rowMass (θ y : ℝ) (i : Fin 13) (t : ℝ) :=
  sourceW (phaseCut θ) i t*gauss (y-cellSeries θ i t)
def density0 (θ y : ℝ) := ∑ i, referenceW (rowMass θ y i)
def moment0 (θ y : ℝ) :=
  ∑ i, referenceW (fun t => rowMass θ y i t*cellSeries θ i t)
def fitted0 (θ y : ℝ) := moment0 θ y/density0 θ y
def momentDiff (θ y b : ℝ) (i : Fin 13) (t : ℝ) :=
  rowMass θ y i t*(cellSeries θ i t-b)
def complexDiff (θ y b : ℝ) (i : Fin 13) (z : ℂ) :=
  complexSource (phaseCut θ) i z*complexPhi (y-signalDisk i θ z)*(signalDisk i θ z-b)

theorem disk_receiver (ht : |θ-pinned| ≤ 0.000000035) (hz : ‖z‖ ≤ 3.5) (hb : |b| ≤ 45)
    (i : Fin 13) (y : ℝ) :
    ‖signalDisk i θ z-(b:ℂ)‖ ≤ 92 ∧
      ‖complexPhi (y-signalDisk i θ z)‖ < 2.1 := by
  have hh := disk_signal ht hz i
  have hk : ‖(b:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hh.1 hk).trans (by norm_num)),(phi_bound ?_).2⟩
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hh.2

theorem real_source (t : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    complexSource t i x = ((sourceW t i x:ℝ):ℂ) := by
  have he : complexNode t i x = ((pointW t i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [complexSource,he,sourceW,sourceShape,←mul_assoc]
  push_cast
  rfl

theorem real_phi (x : ℝ) : complexPhi x = ((gauss x:ℝ):ℂ) := by
  rw [complexPhi,gauss];push_cast;rfl

theorem difference_disk (ht : |θ-pinned| ≤ 0.000000035) (hb : |b| ≤ 45) (y : ℝ) (i : Fin 13) :
    DiskBound (momentDiff θ y b i) (complexDiff θ y b i) 11600 where
  diff := by
    have hh : Differentiable ℂ (signalDisk i θ) :=
      fun z => (signal_calculus i θ z).2.2.1.differentiableAt
    unfold complexDiff complexSource complexNode complexPhi
    fun_prop
  bound := by
    intro z hz
    have ha : ‖complexSource (phaseCut θ) i z‖ ≤ 60 :=
      (physical_disk (ht.trans (by norm_num)) i).bound z hz
    obtain ⟨he,hp⟩ := disk_receiver ht hz hb i y
    rw [complexDiff,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul ha hp.le (norm_nonneg _) (by norm_num))
      he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    rw [complexDiff,real_source,profile_extension,←Complex.ofReal_sub,real_phi,
      ←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl

end Wits.Gaussian.V13.FixedPath
end
end
