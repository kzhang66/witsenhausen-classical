/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathACTrunc_M




public import WitsBenchmark.V13EndPathWTotals
public import WitsBenchmark.V13EndPathYComparison_T
public import WitsBenchmark.V13EndPathWBody
public import WitsBenchmark.V13EndPathWImplementation
public import WitsBenchmark.V13EndPathXFamily

/- Source module: V13EndPathWRelative -/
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


def changeRate (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  velL θ i/phaseLength θ i - velX θ i x*pointW (phaseCut θ) i x/25 +
    velU θ i x*(y-cellSeries θ i x)
def scoreBound (y : ℝ) := 4+1.39*(|y|+45)

theorem source_derivative (x : ℝ) : HasDerivAt sourcePdf (-x/25*sourcePdf x) x := by
  unfold sourcePdf sourceShape
  convert (((((hasDerivAt_id' x).pow 2).div_const 50).neg).exp).const_mul (unitFactor/5) using 1
  norm_num
  ring

theorem change_limit (ht : |θ-pinned| ≤ 0.000000035) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |changeRate θ y i x| < scoreBound y := by
  obtain ⟨h₁,h₂,h₃⟩ := velocity_limits ht hx i
  have hp := width_pos ht i
  have ha : |velL θ i| /phaseLength θ i < 1 := by
    rw [div_lt_iff₀ hp];linarith [(lengths ht i).1]
  have hb := mul_le_mul h₁.le (cell_radius ht (phase_point ht i hx)).le (abs_nonneg _)
    (by norm_num)
  have hc := mul_le_mul h₃.le ((abs_sub _ _).trans (add_le_add (le_refl |y|) (series_range ht i hx)))
    (abs_nonneg _) (by norm_num)
  rw [changeRate,scoreBound]
  refine (abs_add_le _ _).trans_lt ((add_le_add (abs_sub _ _) (le_refl _)).trans_lt ?_)
  rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<25),abs_mul,abs_mul]
  linarith

theorem continuous_change (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (x y : ℝ) :
    HasDerivAt (fun t => rowMass t y i x) (rowMass θ y i x*changeRate θ y i x) θ := by
  have hl := dl_phase θ i
  have hx := dx_phase θ i x
  have hu := du_phase θ i x
  have hf := (source_derivative _).comp θ hx
  have hg := (gauss_deriv _).comp θ (hu.const_sub y)
  have hh := ((hl.div_const 2).mul hf).mul hg
  have hp := width_pos ht i
  convert hh using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  simp only [Function.comp_apply,rowMass,sourceW,changeRate]
  change (phaseLength θ i/2*sourcePdf (pointW (phaseCut θ) i x)*gauss (y-cellSeries θ i x))*
     (velL θ i/phaseLength θ i-velX θ i x*pointW (phaseCut θ) i x/25+
      velU θ i x*(y-cellSeries θ i x)) = _
  field_simp
  ring

theorem sample_change (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) (y : ℝ) :
    HasDerivAt (fun t => singleDensity t y i j)
      (singleDensity θ y i j*changeRate θ y i (ruleNode j)) θ := by
  have hh := (continuous_change ht i (ruleNode j) y).const_mul (ruleCoeff j)
  have he {t : ℝ} (hp : 0 < phaseLength t i) :
      singleDensity t y i j = ruleCoeff j*rowMass t y i (ruleNode j) := by
    have hb : nodeSignal t i j = cellSeries t i (ruleNode j) := by
      rw [nodeSignal,nodePoint,realSignal,localZ,(point_identity t i _).1]
      congr 1;field_simp; ring
    rw [singleDensity,hb,nodeWeight,rowMass,sourceW]
    unfold nodePoint sourcePdf spanW phaseLength
    ring
  rw [he (width_pos ht i),mul_assoc]
  refine hh.congr_of_eventuallyEq ?_
  have hi : ∀ᶠ t in 𝓝 θ, 0 < phaseLength t i :=
    (dl_phase θ i).continuousAt.eventually (lt_mem_nhds (width_pos ht i))
  filter_upwards [hi] with t hp
  exact he hp

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADPhysical_M -/
@[expose] public section

/-! ### V13EndPathADPhysical -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem ell_physical (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    argE θ i x = deriv (fun s => cellSeries s i x) θ -
      deriv (fun s => argX s i x) θ * deriv (realSignal θ i) (argX θ i x) := by
  have hp := (by norm_num : (0:ℝ)<6.58).trans (length_full ht i).1
  have h₀ : localZ θ i (argX θ i x) = x := by
    rw [localZ,argX,(point_identity θ i x).1]
    field_simp; ring
  rw [ell_formula,(argU_diff θ i x).deriv,(argX_diff θ i x).deriv,(physical_slope _ _ _).deriv,
    h₀,(argZ_diff θ i x).unique (slope_derivative θ i x)]
  ring

theorem argB_ends (θ : ℝ) : argB θ 0 = 0 ∧ argB θ 13 = 0 ∧ argB θ 7 = 1 := by
  refine ⟨(argB_diff θ 0).unique ?_,(argB_diff θ 13).unique ?_,(argB_diff θ 7).unique ?_⟩
  · simp only [fun t => (anchored_switches t).1]
    exact hasDerivAt_const _ _
  · simp only [fun t => (anchored_switches t).2.1]
    exact hasDerivAt_const _ _
  simp only [fun t => (anchored_switches t).2.2]
  exact hasDerivAt_id' _

theorem argV_ends (θ : ℝ) (i : Fin 13) :
    argV θ i 1 = argB θ i.succ ∧ argV θ i (-1) = argB θ i.castSucc := by
  constructor
  · apply (argX_diff θ i 1).unique
    simp only [argX,fun t => (phase_endpoints t i).1]
    exact argB_diff _ _
  apply (argX_diff θ i (-1)).unique
  simp only [argX,fun t => (phase_endpoints t i).2]
  exact argB_diff _ _

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADWeight -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def rateW (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argL θ i/2*sourcePdf (argX θ i x) + phaseLength θ i/2*
    ((-argX θ i x/25*sourcePdf (argX θ i x))*argV θ i x)

theorem argW_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argW θ i x = phaseLength θ i/2*sourcePdf (argX θ i x) := rfl

theorem argW_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun s => argW s i x) (rateW θ i x) θ :=
  ((argL_diff θ i).div_const _).mul ((source_derivative _).comp θ (argX_diff θ i x))

theorem rateW_divergence (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun z => argV θ i z*sourcePdf (argX θ i z)) (rateW θ i x) x := by
  refine HasDerivAt.congr_deriv (by simpa only [] using! (argV_space θ i x).mul ((source_derivative _).comp x (argX_space θ i x))) (Eq.symm ?_)
  unfold rateW
  simp only [Function.comp_apply]
  ring

def rateP (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x * gauss (y-cellSeries θ i x) +
    rowMass θ y i x*((y-cellSeries θ i x)*argD θ i x)

theorem argP_diff (θ y : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun s => rowMass s y i x) (rateP θ y i x) θ := by
  refine HasDerivAt.congr_deriv (by simpa only [] using! (argW_diff θ i x).mul ((gauss_deriv _).comp θ
    ((argU_diff θ i x).const_sub y))) (Eq.symm ?_)
  unfold rateP rowMass argW
  simp only [Function.comp_apply]
  ring

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathADSizes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_sizes (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |argX θ i x| ≤ 50 ∧ |argV θ i x| ≤ 1.34 ∧ |argL θ i| ≤ 1.34 ∧
    |cellSeries θ i x| ≤ 45 ∧ |argD θ i x| ≤ 1.39 ∧ |argE θ i x| ≤ 4 := by
  have ⟨hn,_,hu,_⟩ := phase_node_bounds (disk_real ht) hx i
  rw [diskNode_real,Complex.norm_real,Real.norm_eq_abs] at hn
  rw [profile_extension,Complex.norm_real,Real.norm_eq_abs] at hu
  have ⟨hv,hl,hd,_⟩ := phase_disk_geometry (disk_real ht) hx i
  rw [(disk_derivatives i θ x).2.2.1.deriv] at hv
  rw [(disk_derivatives i θ x).1.deriv] at hl
  rw [(signal_calculus i θ x).1.deriv] at hd
  exact ⟨hn,(Complex.abs_re_le_norm _).trans hv.le,(Complex.abs_re_le_norm _).trans hl.le,hu,
    (Complex.abs_re_le_norm _).trans hd.le,(Complex.abs_re_le_norm _).trans
      (phase_ell_bound (disk_real ht) hx i).le⟩

theorem wide_len (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) : 0 < phaseLength θ i :=
  lt_trans (by norm_num) (length_full ht i).1

theorem wide_mass (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    0 < argW θ i x ∧ argW θ i x ≤ 0.37 := by
  rw [argW_eq]
  exact ⟨mul_pos (half_pos (wide_len ht i)) (sourcePdf_pos _),
    (mul_le_mul (div_le_div_of_nonneg_right (length_full ht i).2.le (by norm_num))
      (source_upper _) (sourcePdf_pos _).le (by norm_num)).trans (by norm_num)⟩

theorem wide_pos (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (x : ℝ) :
    0 < rowMass θ y i x := mul_pos (wide_mass ht i x).1 (bell_positive _)

theorem wide_den (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : 0 < density0 θ y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (mass_cont θ y i).continuousOn
    (fun x _ => (wide_pos ht y i x).le) ⟨0,by norm_num,wide_pos ht y i 0⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADRelative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def phaseMult (y : ℝ) := 4+1.39*(|y|+45)
def phaseFitCap (y : ℝ) := 1.39+90*phaseMult y

theorem rateW_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |rateW θ i x| ≤ 4*argW θ i x := by
  have hl := wide_len ht i
  have ⟨hn,hv,hd,_⟩ := phase_sizes ht hx i
  have hr : |argL θ i/phaseLength θ i| ≤ 1 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
    linarith only [hd,(length_full ht i).1]
  have he : rateW θ i x =
      (argL θ i/phaseLength θ i-argX θ i x/25*argV θ i x)*argW θ i x := by
    rw [rateW,argW_eq]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (wide_mass ht i x).1]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (wide_mass ht i x).1.le
  rw [abs_mul,abs_div (argX θ i x) 25,abs_of_pos (by norm_num : (0:ℝ)<25)]
  exact (add_le_add hr (mul_le_mul (div_le_div_of_nonneg_right hn (by norm_num))
    hv (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem rateP_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |rateP θ y i x| ≤ phaseMult y * rowMass θ y i x := by
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  have hp := wide_pos ht y i x
  have h₁ := mul_le_mul_of_nonneg_right (rateW_relative ht hx i)
    (bell_positive (y-cellSeries θ i x)).le
  rw [mul_assoc] at h₁
  change _ ≤ 4*rowMass θ y i x at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul ((abs_sub y _).trans (add_le_add (le_refl _) hu)) hd
      (abs_nonneg _) (by positivity)) hp.le
  rw [rateP]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (bell_positive _),phaseMult]
  linarith only [h₁,h₂]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADVelocity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def dotV (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeOp i (phaseS θ) x).re
def dotD (θ : ℝ) (i : Fin 13) (x : ℝ) := (accelerationDisk i θ x).re
def dotZ (θ : ℝ) (i : Fin 13) (x : ℝ) := (mixedDisk i θ x).re
def dotB (θ : ℝ) (j : Fin 14) := (phaseOp (indexCut j) (phaseS θ)).re
def dotE (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  dotD θ i x - (((dotV θ i x*argZ θ i x + argV θ i x*dotZ θ i x)*2*phaseLength θ i-
    argV θ i x*argZ θ i x*2*argL θ i)/(phaseLength θ i)^2)

theorem rateB_diff (θ : ℝ) (j : Fin 14) : HasDerivAt (fun t => argB t j) (dotB θ j) θ :=
  (phaseOp_diff (g:=phaseD) (indexCut j) (ph_second θ)).real_of_complex

theorem rateV_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argV t i x) (dotV θ i x) θ :=
  (disk_derivatives i θ x).2.2.2.real_of_complex

theorem rateD_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argD t i x) (dotD θ i x) θ :=
  (signal_calculus i θ x).2.1.real_of_complex

theorem rateZ_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argZ t i x) (dotZ θ i x) θ :=
  (signal_calculus i θ x).2.2.2.2.real_of_complex

theorem rateE_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argE t i x) (dotE θ i x) θ := by
  simp_rw [ell_formula]
  exact (rateD_diff θ i x).sub ((((rateV_diff θ i x).mul (rateZ_diff θ i x)).mul_const _).div
    (argL_diff θ i) (wide_len ht i).ne')

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADContinuity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

variable {A : Type} [TopologicalSpace A] {T X Y : A → ℝ}

theorem argX_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argX (T p) i (X p)) := by
  have hu := Complex.continuous_re.comp
    (joint_node (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)
  simpa only [Function.comp_def,diskNode_real,Complex.ofReal_re,argX] using hu

theorem argU_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => cellSeries (T p) i (X p)) := by
  have hu := Complex.continuous_re.comp
    (joint_signal (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)
  simpa only [Function.comp_def,profile_extension,Complex.ofReal_re] using hu

theorem argD_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argD (T p) i (X p)) :=
  Complex.continuous_re.comp
    (joint_velocity (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)

theorem argV_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argV (T p) i (X p)) :=
  Complex.continuous_re.comp
    (joint_nodeRate (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)

theorem argLen_cont (ht : Continuous T) (i : Fin 13) :
    Continuous (fun p => phaseLength (T p) i) :=
  (continuous_iff_continuousAt.mpr fun θ => (argL_diff θ i).continuousAt).comp ht

theorem argL_cont (ht : Continuous T) (i : Fin 13) :
    Continuous (fun p => argL (T p) i) :=
  Complex.continuous_re.comp (joint_rate (Complex.continuous_ofReal.comp ht) (intervalRow i))

theorem argW_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argW (T p) i (X p)) :=
  ((argLen_cont ht i).div_const _).mul (sourcePdf_cont.comp (argX_cont ht hx i))

theorem rateW_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateW (T p) i (X p)) := by
  have hl := argLen_cont ht i
  have ha := argL_cont ht i
  have hv := argV_cont ht hx i
  have hn := argX_cont ht hx i
  have hp : Continuous (fun p => sourcePdf (argX (T p) i (X p))) := sourcePdf_cont.comp hn
  unfold rateW
  fun_prop

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADLikelihood -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}
variable {A : Type} [TopologicalSpace A] {T X Y : A → ℝ}

theorem argP_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rowMass (T p) (Y p) i (X p)) :=
  (argW_cont ht hx i).mul
    ((continuous_iff_continuousAt.mpr fun z => (gauss_deriv z).continuousAt).comp
      (hy.sub (argU_cont ht hx i)))

theorem rateP_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateP (T p) (Y p) i (X p)) := by
  have hu := argU_cont ht hx i
  have hv := argD_cont ht hx i
  have hp := argP_cont ht hy hx i
  have hw := rateW_cont ht hx i
  unfold rateP gauss
  fun_prop

def rateN (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  rateP θ y i x*cellSeries θ i x + rowMass θ y i x*argD θ i x
def denPrime (θ y : ℝ) := ∑ i, referenceW (rateP θ y i)
def momPrime (θ y : ℝ) := ∑ i, referenceW (rateN θ y i)
def fitPrime (θ y : ℝ) := (momPrime θ y-denPrime θ y*fitted0 θ y)/density0 θ y

theorem rateN_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateN (T p) (Y p) i (X p)) :=
  ((rateP_cont ht hy hx i).mul (argU_cont ht hx i)).add
    ((argP_cont ht hy hx i).mul (argD_cont ht hx i))

theorem den_phase_deriv (θ y : ℝ) : HasDerivAt (fun s => density0 s y) (denPrime θ y) θ := by
  exact HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (rowMass t y i))
    fun i _ => fixed_interval (F:=fun t => rowMass t y i) (G:=fun t => rateP t y i)
      (argP_cont continuous_fst continuous_const continuous_snd i)
      (rateP_cont continuous_fst continuous_const continuous_snd i)
      (fun t x => argP_diff t y i x) θ (-1) 1

theorem mom_phase_deriv (θ y : ℝ) : HasDerivAt (fun s => moment0 s y) (momPrime θ y) θ := by
  exact HasDerivAt.sum (u:=Finset.univ) (A:=fun i t =>
    referenceW (fun x => rowMass t y i x*cellSeries t i x))
    fun i _ => fixed_interval (F:=fun t x => rowMass t y i x*cellSeries t i x)
      (G:=fun t => rateN t y i)
      ((argP_cont continuous_fst continuous_const continuous_snd i).mul
        (argU_cont continuous_fst continuous_snd i))
      (rateN_cont continuous_fst continuous_const continuous_snd i)
      (fun t x => (argP_diff t y i x).mul (argU_diff t i x)) θ (-1) 1

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem fit_phase_deriv (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    HasDerivAt (fun t => fitted0 t y) (fitPrime θ y) θ := by
  have h := (wide_den ht y).ne'
  refine HasDerivAt.congr_deriv (by simpa only [] using! (mom_phase_deriv θ y).fun_div (den_phase_deriv θ y) h) (Eq.symm ?_)
  unfold fitPrime fitted0
  field_simp

theorem relative_phase_bound {g : Fin 13 → ℝ → ℝ} {B : ℝ} (hc : ∀ i, Continuous (g i))
    (hb : ∀ i x, |x| ≤ 1 → |g i x| ≤ B*rowMass θ y i x) :
    |∑ i, referenceW (g i)| ≤ B*density0 θ y := by
  rw [density0,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num) ((hc i).abs.intervalIntegrable _ _)
      ((continuous_const.mul (mass_cont θ y i)).intervalIntegrable _ _)
        (fun x hx => hb i x (abs_le.mpr hx)))

theorem wide_fit (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : |fitted0 θ y| ≤ 45 := by
  rw [fitted0,abs_div,abs_of_pos (wide_den ht y),div_le_iff₀ (wide_den ht y)]
  refine relative_phase_bound (g:=fun i x => rowMass θ y i x*cellSeries θ i x)
    (fun i => (mass_cont θ y i).mul (series_cont θ i)) (fun i x hx => ?_)
  rw [abs_mul,abs_of_pos (wide_pos ht y i x),mul_comm]
  exact mul_le_mul_of_nonneg_right (phase_sizes ht hx i).2.2.2.1 (wide_pos ht y i x).le

theorem phase_receiver_cont (ht : |θ-pinned| ≤ 0.004) : Continuous (fitted0 θ) := by
  have hd : Continuous (density0 θ) := by
    unfold density0 referenceW
    refine continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rowMass θ y i)
        (argP_cont continuous_const continuous_fst continuous_snd i) _ _
  have hm : Continuous (moment0 θ) := by
    unfold moment0 referenceW
    refine continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y x => rowMass θ y i x * cellSeries θ i x)
        ((argP_cont continuous_const continuous_fst continuous_snd i).mul
          ((series_cont θ i).comp continuous_snd)) _ _
  exact hm.div hd fun y => (wide_den ht y).ne'

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADPoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def partF (q : Bool) (e z : ℝ) := if q then e*(1+e*z/2) else e^2
def partD (q : Bool) (e z c d : ℝ) :=
  if q then c*(1+e*z)-e^2*d/2 else 2*e*c
def obsVal (q : Bool) (y u b : ℝ) := partF q (u-b) (y-u)*gauss (y-u)
def obsDot (q : Bool) (y u b d w : ℝ) :=
  (partD q (u-b) (y-u) (d-w) d+partF q (u-b) (y-u)*((y-u)*d))*gauss (y-u)
def activeObs (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  obsVal q y (cellSeries θ i x) (fitted0 θ y)
def activeDot (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  obsDot q y (cellSeries θ i x) (fitted0 θ y) (argD θ i x) (fitPrime θ y)

theorem active_is_row (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :
    activeObs q θ i x y = rowPart q (fitted0 θ) (cellSeries θ i x) y := by cases q <;> rfl

theorem obs_derivative {g h : ℝ → ℝ} {d w : ℝ}
    (hg : HasDerivAt g d θ) (hh : HasDerivAt h w θ) (q : Bool) (y : ℝ) :
    HasDerivAt (fun t => obsVal q y (g t) (h t)) (obsDot q y (g θ) (h θ) d w) θ := by
  have he := hg.sub hh
  have hz := hg.const_sub y
  have ha := (gauss_deriv _).comp θ hz
  cases q
  · refine HasDerivAt.congr_deriv (f:=fun t => obsVal false y (g t) (h t)) ((he.pow 2).mul ha) ?_
    change _ = obsDot false y (g θ) (h θ) d w
    simp [obsDot,partD,partF]
    try ring
  refine HasDerivAt.congr_deriv (f:=fun t => obsVal true y (g t) (h t)) ((he.mul (((he.mul hz).div_const 2).const_add 1)).mul ha) ?_
  simp [obsDot,partD,partF]
  try ring

theorem active_diff (ht : |θ-pinned| ≤ 0.004) (q : Bool) (i : Fin 13) (x y : ℝ) :
    HasDerivAt (fun t => activeObs q t i x y) (activeDot q θ i x y) θ :=
  obs_derivative (argU_diff θ i x) (fit_phase_deriv ht y) q y

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADFitRate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem rateN_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |rateN θ y i x| ≤ (45*phaseMult y+1.39)*rowMass θ y i x := by
  have hh : 0 ≤ phaseMult y := by unfold phaseMult;positivity
  have hp := (wide_pos ht y i x).le
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  rw [rateN]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (wide_pos ht y i x)]
  linarith only [mul_le_mul (rateP_relative ht hx i y) hu (abs_nonneg _) (mul_nonneg hh hp),
    mul_le_mul_of_nonneg_left hd hp]

theorem fitted_key_rate (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    |fitPrime θ y| ≤ phaseFitCap y := by
  have hd : |denPrime θ y| ≤ phaseMult y*density0 θ y := by
    refine relative_phase_bound (g:=rateP θ y)
      (fun i => rateP_cont continuous_const continuous_const continuous_id i)
      fun i x hx => rateP_relative ht hx i y
  have hm : |momPrime θ y| ≤ (45*phaseMult y+1.39)*density0 θ y := by
    exact relative_phase_bound (g:=rateN θ y)
      (fun i => rateN_cont continuous_const continuous_const continuous_id i)
      fun i x hx => rateN_relative ht hx i y
  rw [fitPrime,abs_div,abs_of_pos (wide_den ht y),div_le_iff₀ (wide_den ht y)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,phaseFitCap]
  linarith only [hm,mul_le_mul hd (wide_fit ht y) (abs_nonneg _) ((abs_nonneg _).trans hd)]

theorem phase_posterior_derivative (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    |deriv (fun t => fitted0 t y) θ| ≤ 1.39+90*(4+1.39*(|y|+45)) := by
  rw [(fit_phase_deriv ht y).deriv]
  exact fitted_key_rate ht y

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADActiveContinuity_M -/
@[expose] public section

/-! ### V13EndPathADActiveContinuity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem fitPrime_cont (ht : |θ-pinned| ≤ 0.004) : Continuous (fitPrime θ) := by
  have hd : Continuous (density0 θ) := by
    unfold density0 referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rowMass θ y i) (argP_cont continuous_const continuous_fst continuous_snd i) _ _
  have hm : Continuous (momPrime θ) := by
    unfold momPrime referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rateN θ y i) (rateN_cont continuous_const continuous_fst continuous_snd i) _ _
  have hp : Continuous (denPrime θ) := by
    unfold denPrime referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rateP θ y i) (rateP_cont continuous_const continuous_fst continuous_snd i) _ _
  exact (hm.sub (hp.mul (phase_receiver_cont ht))).div hd fun y => (wide_den ht y).ne'

theorem phase_rows_cont (ht : |θ-pinned| ≤ 0.004) (q : Bool) (i : Fin 13) :
    Continuous (Function.uncurry (activeObs q θ i)) ∧
    Continuous (Function.uncurry (activeDot q θ i)) := by
  have hh := phase_receiver_cont ht
  have hb := fitPrime_cont ht
  have hu := series_cont θ i
  have hv : Continuous (argD θ i) := argD_cont continuous_const continuous_id i
  unfold Function.uncurry
  cases q <;> constructor <;> simp only [activeObs,activeDot,obsVal,obsDot,
    partF,partD,gauss,Bool.false_eq_true,if_false,if_true] <;> fun_prop

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADFactor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}
variable {c d e w B : ℝ}

theorem obs_factor_cap (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B) :
    |partF q e z| ≤ 8200*B := by
  cases q
  · rw [partF,if_neg (by decide),abs_pow]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) he 2,hB]
  rw [partF,if_pos rfl,abs_mul]
  refine (mul_le_mul he (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul he hz (abs_nonneg _) (by norm_num),hB]

theorem obs_factor_rate_cap (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B)
    (hc : |c| ≤ 136*B) (hd : |d| ≤ 2) : |partD q e z c d| ≤ 25000*B^2 := by
  have hp : 0 ≤ B := by linarith only [hB]
  have hh : 1 ≤ B^2 := one_le_pow₀ hB
  cases q
  · rw [partD,if_neg (by decide),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul he hc (abs_nonneg _) (by norm_num)
    nlinarith only [h,hB,hh,sq_nonneg (B-1)]
  rw [partD,if_pos rfl]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := (abs_add_le (1:ℝ) (e*z))
  rw [abs_one,abs_mul] at h₁
  have h₂ : |1+e*z| ≤ 91*B := by
    linarith only [h₁,mul_le_mul he hz (abs_nonneg _) (by norm_num),hB]
  linarith only [mul_le_mul hc h₂ (abs_nonneg _) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2) hd (abs_nonneg _) (by norm_num),hh]

theorem obs_total_rate (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B)
    (hc : |c| ≤ 136*B) (hd : |d| ≤ 2) :
    |partD q e z c d+partF q e z*(z*d)| ≤ 45000*B^2 := by
  have hp : 0 ≤ B := by linarith only [hB]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [obs_factor_rate_cap q hB he hz hc hd,sq_nonneg B,
    mul_le_mul (obs_factor_cap q hB he hz) (mul_le_mul hz hd (abs_nonneg _) hp)
      (by positivity) (by positivity)]

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathADActive_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def broad (y u : ℝ) := 45000*(61+|y|)^2*gauss (y-u)

theorem active_caps (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1)
    (q : Bool) (i : Fin 13) (y : ℝ) :
    |activeObs q θ i x y| ≤ broad y (cellSeries θ i x) ∧
    |activeDot q θ i x y| ≤ broad y (cellSeries θ i x) := by
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  have he := (abs_sub _ _).trans ((add_le_add hu (wide_fit ht y)).trans (by norm_num : (45:ℝ)+45 ≤ 90))
  have hB : (1:ℝ) ≤ 61+|y| := by linarith only [abs_nonneg y]
  have hz : |y-cellSeries θ i x| ≤ 61+|y| := by linarith only [abs_sub y (cellSeries θ i x),hu]
  have hh := fitted_key_rate ht y
  unfold phaseFitCap phaseMult at hh
  have hc : |argD θ i x-fitPrime θ y| ≤ 136*(61+|y|) :=
    (abs_sub _ _).trans (by linarith only [hh,hd,abs_nonneg y])
  have hf := obs_factor_cap q hB he hz
  have hr := obs_total_rate q hB he hz hc (hd.trans (by norm_num))
  simp only [activeObs,activeDot,obsVal,obsDot,abs_mul,abs_of_pos (bell_positive _),broad]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hf,hB,sq_nonneg ((61+|y|)-1)]) (bell_positive _).le
  exact mul_le_mul_of_nonneg_right hr (bell_positive _).le

theorem broad_far (hy : 60 ≤ |y|) (hu : |u| ≤ 45) :
    broad y u ≤ 1/10^39*twoSided60 y := by
  have hh : 61+|y| ≤ 121*Real.exp (|y|-60) := by
    linarith only [Real.add_one_le_exp (|y|-60),hy]
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,← Real.exp_nat_mul] at ht
  push_cast at ht
  have hp := (Real.exp_le_exp.mpr (by linarith only [hy] :
    2*(|y|-60) ≤ 3*(|y|-60)))
  have hl := mul_le_mul_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))) (bell_positive (y-u)).le
  unfold broad
  linarith only [hl,decay15 hy hu,decay_positive y]


end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADEnclose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def commonCap (y : ℝ) :=
  (Icc (-60:ℝ) 60).indicator (fun _ => (10:ℝ)^9) y+1/10^39*twoSided60 y

theorem commonCap_nn (y : ℝ) : 0 ≤ commonCap y :=
  add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
    (mul_nonneg (by norm_num) (decay_positive _))

theorem commonCap_int : Integrable commonCap := by
  have hi : IntegrableOn (fun _ : ℝ => (10:ℝ)^9) (Icc (-60:ℝ) 60) :=
    continuousOn_const.integrableOn_Icc
  exact (hi.integrable_indicator measurableSet_Icc).add (both_tails.1.const_mul _)

theorem broad_cap (hu : |u| ≤ 45) (y : ℝ) : broad y u ≤ commonCap y := by
  by_cases hy : |y| ≤ 60
  · rw [commonCap,indicator_of_mem (show y ∈ Icc (-60:ℝ) 60 from abs_le.mp hy)]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (decay_positive _)))
    have hg : gauss (y-u) ≤ 1 := by
      have hh := bell_mono (t:=y-u) (s:=0) (by simp)
      rw [show gauss 0 = unitFactor by simp [gauss]] at hh
      exact hh.trans (density_limit.trans (by norm_num))
    have hh := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (61:ℝ)) hy) 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
      hg (bell_positive _).le (by norm_num)).trans (by norm_num)
  exact (broad_far (le_of_not_ge hy) hu).trans (le_add_of_nonneg_left
    (indicator_nonneg (fun _ _ => by positivity) _))

theorem active_common (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) (y : ℝ) :
    |activeObs q θ i x y| ≤ commonCap y ∧ |activeDot q θ i x y| ≤ commonCap y := by
  have hh := broad_cap (phase_sizes ht hx i).2.2.2.1 y
  have hb := active_caps ht hx q i y
  exact ⟨hb.1.trans hh,hb.2.trans hh⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADMeasure -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def obsMu (cutoff : Bool) : Measure ℝ :=
  if cutoff then volume.restrict (Ioc (-60:ℝ) 60) else volume

def obsInt (d q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  ∫ y, activeObs q t i x y ∂obsMu d
def obsRate (d q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  ∫ y, activeDot q t i x y ∂obsMu d

theorem cap_mu (d : Bool) : Integrable commonCap (obsMu d) := by
  cases d
  · exact commonCap_int
  exact commonCap_int.integrableOn

theorem wide_nearby (ht : |θ-pinned| < 0.004) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball θ r, |t-pinned| ≤ 0.004 := by
  refine ⟨0.004-|θ-pinned|,sub_pos.mpr ht,fun t h => ?_⟩
  rw [Metric.mem_ball,Real.dist_eq] at h
  linarith only [h,abs_sub_le t θ pinned]

theorem obs_integrability (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    Integrable (activeObs q θ i x) (obsMu d) ∧ Integrable (activeDot q θ i x) (obsMu d) := by
  obtain ⟨ho,hd⟩ := phase_rows_cont ht q i
  exact ⟨(cap_mu d).mono' (continuous_slice ho x).aestronglyMeasurable
    (.of_forall fun y => (Real.norm_eq_abs _).le.trans (active_common ht hx q i y).1),
    (cap_mu d).mono' (continuous_slice hd x).aestronglyMeasurable
    (.of_forall fun y => (Real.norm_eq_abs _).le.trans (active_common ht hx q i y).2)⟩

theorem obs_integral_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    HasDerivAt (fun t => obsInt d q t i x) (obsRate d q θ i x) θ := by
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  obtain ⟨ho,hd⟩ := obs_integrability ht.le hx d q i
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=obsMu d)
    (F:=fun t => activeObs q t i x) (F':=fun t => activeDot q t i x) (Metric.ball_mem_nhds _ hr) ?_ ho
    hd.aestronglyMeasurable ?_ (cap_mu d) ?_).2
  · filter_upwards [Metric.ball_mem_nhds θ hr] with t ht'
    exact (obs_integrability (hh t ht') hx d q i).1.aestronglyMeasurable
  · exact .of_forall fun y t ht' => (Real.norm_eq_abs _).le.trans
      (active_common (hh t ht') hx q i y).2
  exact .of_forall fun y t ht' => active_diff (hh t ht') q i x y

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADCommutation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem obs_rate_truncation (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    |obsRate false q θ i x - obsRate true q θ i x| ≤ 1/10^39 := by
  have h : Integrable (activeDot q θ i x) := (obs_integrability ht hx false q i).2
  simp only [obsRate,obsMu,if_true,Bool.false_eq_true,if_false,
    ←intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  rw [←Real.norm_eq_abs]
  refine (truncation (A:=1/10^39) (by norm_num) h ?_).trans (by norm_num)
  exact fun y hy => (Real.norm_eq_abs _).le.trans ((active_caps ht hx q i y).2.trans
    (broad_far hy (phase_sizes ht hx i).2.2.2.1))

theorem obs_truncation (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    |obsInt false q θ i x - obsInt true q θ i x| ≤ 1/10^42 := by
  have he (d : Bool) : obsInt d q θ i x =
      ∫ y, rowPart q (fitted0 θ) (cellSeries θ i x) y ∂obsMu d := by
    simp only [obsInt,active_is_row]
  have hr := (real_trunc (measurable_fit θ) (wide_fit ht) (phase_sizes ht hx i).2.2.2.1 q 0).le
  rw [real_row,shortRow,add_sub_add_left_eq_sub,
      intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)] at hr
  rw [he,he]
  exact hr

theorem obs_continuousOn (ht : |θ-pinned| ≤ 0.004) (d q : Bool) (i : Fin 13) :
    ContinuousOn (obsInt d q θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (obsRate d q θ i) (Icc (-1:ℝ) 1) := by
  have ⟨ho,hd⟩ := phase_rows_cont ht q i
  constructor
  · exact continuousOn_of_dominated
      (fun x hx => (obs_integrability ht (abs_le.mpr hx) d q i).1.aestronglyMeasurable)
      (fun x hx => .of_forall fun y => (Real.norm_eq_abs _).le.trans
        (active_common ht (abs_le.mpr hx) q i y).1) (cap_mu d) (.of_forall fun y =>
          (ho.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn)
  exact continuousOn_of_dominated
    (fun x hx => (obs_integrability ht (abs_le.mpr hx) d q i).2.aestronglyMeasurable)
    (fun x hx => .of_forall fun y => (Real.norm_eq_abs _).le.trans
      (active_common ht (abs_le.mpr hx) q i y).2) (cap_mu d) (.of_forall fun y =>
        (hd.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACIdentity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem body60_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) : Continuous (body60 θ i) :=
  (Complex.continuous_re.comp (cBodyRow_continuous (disk_real ht) i)).congr
    (fun x => cBodyRow_real ht i x)

theorem truncForce_identity (ht : |θ-pinned| ≤ 0.004) :
    truncForce θ = (∑ i, referenceW (body60 θ i)) + ∑ k, seam60 θ k := by
  have hi (i : Fin 13) : (cBody i θ).re = referenceW (body60 θ i) := by
    simp only [cBody,phase_re (cBodyRow_continuous (disk_real ht) i),cBodyRow_real ht,referenceW]
  simp only [truncForce,cForce,Complex.add_re,Complex.re_sum,hi,cSeam_real ht]

theorem costEnd_cut (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |costEnd false θ i x-cutRow60 θ i x| ≤ 1/10^42 := by
  have hu := (original_geometry ht (near_node ht i he).1).2.1.1
  exact (real_trunc (measurable_fit θ) (fitted_range ht) (hu.le.trans (by norm_num)) false x).le

theorem seam_cut_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    |costTerm false false θ k-seam60 θ k| ≤ 1/10^42 := by
  have hc : |costJump false θ k-jump60 θ k| ≤ 2/10^42 := by
    rw [costJump,jump60,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add
      (costEnd_cut ht k.castSucc (x:=seam θ k) (Or.inr rfl))
      (costEnd_cut ht k.succ (x:=seam θ k) (Or.inl rfl))).trans (by norm_num))
  simp only [costTerm,seam60,Bool.false_eq_true,if_false,←mul_sub,abs_mul,
    abs_of_pos (sourcePdf_pos _)]
  exact (mul_le_mul (source_upper _) (mul_le_mul (seam_speed ht k).2.le hc
    (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem body_cut_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (hx : |x| ≤ 1) :
    |sourceTest false (fitted0 θ) θ i x-body60 θ i x| ≤ 3/10^42 := by
  have hr : |θ-pinned| ≤ 0.004 := ht.trans (by norm_num)
  have hp := phase_source_bound (disk_real hr) hx i
  rw [real_phase_source,Complex.norm_real,Real.norm_eq_abs] at hp
  have hb := (Complex.abs_re_le_norm _).trans (phase_ell_bound (disk_real hr) hx i).le
  have hu := (original_geometry ht (phase_point ht i hx)).2.1.1
  rw [from_cell ht] at hu
  have hg : |rowG (fitted0 θ) θ i x-shortRow true (fitted0 θ)
      (pointW (phaseCut θ) i x) (cellSeries θ i x)| ≤ 1/10^42 :=
    (real_trunc (measurable_fit θ) (fitted_range ht) (hu.le.trans (by norm_num)) true _).le
  simp only [sourceTest,body60,Bool.false_eq_true,if_false,←mul_sub,←sub_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul hp (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
    hb (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans (by norm_num)

theorem cell_cut_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |referenceW (sourceTest false (fitted0 θ) θ i)-referenceW (body60 θ i)| ≤ 6/10^42 := by
  have hi := disk_integrable (source_disk_test ht (measurable_fit θ) (fitted_range ht) false i)
  have hj := (body60_cont (ht.trans (by norm_num)) i).intervalIntegrable (μ:=volume) (-1) 1
  rw [referenceW,referenceW,←intervalIntegral.integral_sub hi hj,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=3/10^42) ?_).trans (by norm_num)
  intro x hx
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  rw [Real.norm_eq_abs]
  exact body_cut_error ht i (abs_le.mpr ⟨hx.1.le,hx.2⟩)

theorem truncForce_error (ht : |θ-pinned| ≤ 0.000000035) :
    |force0 θ-truncForce θ| ≤ 9/10^41 := by
  simp only [force0,exactBody,totalCostTerm,seamSet,Bool.false_eq_true,if_false,
    truncForce_identity (ht.trans (by norm_num)),add_sub_add_comm,←Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun i _ => cell_cut_error ht i)
    (Finset.sum_le_sum fun k _ => seam_cut_error ht k)).trans ?_
  norm_num

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYIdentity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def phaseCost (θ : ℝ) := actualL θ 0 0

theorem phase_zero (θ : ℝ) (v : Fin 14 → ℝ) : actualL θ v 0 = phaseCost θ := by
  have he (v : Fin 14 → ℝ) (y : ℝ) :
      receiver (trialCells θ v) sourcePdf y 0 0 = nominalReceiver θ y :=
    congrFun (trial_post θ v) y
  simp only [phaseCost,actualL,fitted,payment,estimation,best,he,square,slab,
    effort,Flow.loss,Flow.density,zed,left,right,cut,val,trialCells,mul_zero,zero_mul,add_zero]

theorem receiver_at_one (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (y : ℝ) :
    receiver (trialCells θ v) sourcePdf y 0 1 = weightedReceiver θ v T 0 y := by
  simp only [receiver,weightedReceiver,whole,linear,total,slab,onPath,inside,Flow.density,
    zed,val,left,right,cut,trialCells,raised,displaced,one_mul,zero_mul,mul_zero,sub_zero,add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    ring
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    exact mul_comm _ _

theorem join_cost (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :
    physicalF θ v T 0 = actualL θ v 1 := by
  unfold physicalF actualL fitted payment estimation best
  simp only [receiver_at_one θ v T,whole,square,slab,onPath,effort,Flow.loss,Flow.density,
    zed,val,left,right,cut,trialCells,raised,displaced,one_mul,zero_mul,mul_zero,sub_zero,add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    exact mul_comm _ _
  · apply integral_congr_ae
    filter_upwards with y
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADSecond -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem second_sizes (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |dotV θ i x| ≤ 0.02 ∧ |dotD θ i x| ≤ 0.02 ∧ |argZ θ i x| ≤ 0.5 ∧ |dotZ θ i x| ≤ 0.3 := by
  have hz : ‖(x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  have hd := disk_real ht
  obtain ⟨_,_,hs,hm,_⟩ := analytic_cell hd hz i
  have hn := node_real_bound (g:=phaseS θ) (fun j => (switch_control hd j).2) hx i
  exact ⟨(Complex.abs_re_le_norm _).trans hn.le,
    (Complex.abs_re_le_norm _).trans (analytic_velocity hd hx i).2.le,
    (Complex.abs_re_le_norm _).trans hs.le,(Complex.abs_re_le_norm _).trans hm.le⟩

theorem rateE_bound (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |dotE θ i x| < 10 := by
  obtain ⟨hn,hd,hz,hm⟩ := second_sizes ht hx i
  obtain ⟨_,hv,hl,_⟩ := phase_sizes ht hx i
  have hL := wide_len ht i
  have hh := (length_full ht i).2.le
  have hs := pow_le_pow_left₀ (by norm_num) (length_full ht i).1.le 2
  have ha := (abs_add_le (dotV θ i x*argZ θ i x) (argV θ i x*dotZ θ i x))
  rw [abs_mul,abs_mul] at ha
  have h₁ := ha.trans (add_le_add (mul_le_mul hn hz (abs_nonneg _) (by norm_num))
    (mul_le_mul hv hm (abs_nonneg _) (by norm_num)))
  rw [dotE]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_div,abs_pow,abs_of_pos hL,←lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  refine (abs_sub _ _).trans_lt ?_
  simp only [abs_mul,abs_of_pos hL,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine lt_of_le_of_lt (b:=((0.02*0.5+1.34*0.3)*2*9.04+1.34*0.5*2*1.34:ℝ)) ?_ ?_
  · gcongr
  exact lt_of_lt_of_le (by norm_num : _ < (10-0.02)*(6.58:ℝ)^2)
    (mul_le_mul (by linarith only [hd]) hs (by norm_num) (by linarith only [hd]))

theorem phase_ell_derivative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |deriv (fun t : ℝ => (ell i t x).re) θ| < 10 := by
  change |deriv (fun t => argE t i x) θ| < 10
  rw [(rateE_diff ht i x).deriv]
  exact rateE_bound ht hx i

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem argE_cont (θ : ℝ) (i : Fin 13) : Continuous (argE θ i) :=
  Complex.continuous_re.comp ((ell_analytic θ i).continuous.comp Complex.continuous_ofReal)

theorem dotE_cont (θ : ℝ) (i : Fin 13) : Continuous (dotE θ i) := by
  have hd : Differentiable ℂ (accelerationDisk i θ) := fun z =>
    (row_diff (h:=rowT) (phaseS θ) (dh:=rowD z) (fun k => first_T k z) i).differentiableAt
  have hz : Differentiable ℂ (mixedDisk i θ) := fun z =>
    (row_diff (h:=rowD) (phaseD θ) (dh:=rowS z) (fun k => second_T k z) i).differentiableAt
  have ha : Continuous (dotD θ i) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  have hb : Continuous (dotZ θ i) :=
    Complex.continuous_re.comp (hz.continuous.comp Complex.continuous_ofReal)
  have hc : Continuous (dotV θ i) := by unfold dotV nodeOp;fun_prop
  have hs : Continuous (argZ θ i) :=
    Complex.continuous_re.comp ((slope_analytic θ i).continuous.comp Complex.continuous_ofReal)
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  unfold dotE
  fun_prop

def ampBody (θ : ℝ) (i : Fin 13) (x : ℝ) := argW θ i x*2*argE θ i x
def dotBody (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*2*argE θ i x + argW θ i x*2*dotE θ i x

theorem ampBody_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => ampBody t i x) (dotBody θ i x) θ :=
  ((argW_diff θ i x).mul_const _).mul (rateE_diff ht i x)

theorem ampBody_cont (θ : ℝ) (i : Fin 13) :
    Continuous (ampBody θ i) ∧ Continuous (dotBody θ i) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hd : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  exact ⟨(hw.mul continuous_const).mul (argE_cont θ i),
    ((hd.mul continuous_const).mul (argE_cont θ i)).add
      ((hw.mul continuous_const).mul (dotE_cont θ i))⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADWeightCaps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem ampBody_bounds (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |ampBody θ i x| ≤ 3 ∧ |dotBody θ i x| ≤ 20 := by
  have hw := wide_mass ht i x
  have hp : |argW θ i x| ≤ 0.37 := by rw [abs_of_pos hw.1];exact hw.2
  have hd : |rateW θ i x| ≤ 1.48 := by
    linarith only [rateW_relative ht hx i,hw.2]
  have he := (phase_sizes ht hx i).2.2.2.2.2
  have hh := (rateE_bound ht hx i).le
  constructor
  · simp only [ampBody,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=(0.37:ℝ)*2*4) ?_ (by norm_num)
    gcongr
  rw [dotBody]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans (b:=(1.48:ℝ)*2*4+0.37*2*10) ?_ (by norm_num)
  gcongr

def ampSeam (θ : ℝ) (k : Fin 12) := sourcePdf (seam θ k)*cutSpeed θ k
def dotSeam (θ : ℝ) (k : Fin 12) :=
  (-seam θ k/25*sourcePdf (seam θ k)*cutSpeed θ k)*cutSpeed θ k+
    sourcePdf (seam θ k)*dotB θ k.succ.castSucc

theorem ampSeam_diff (θ : ℝ) (k : Fin 12) :
    HasDerivAt (fun t => ampSeam t k) (dotSeam θ k) θ :=
  ((source_derivative _).comp θ (argB_diff θ k.succ.castSucc)).mul
    (rateB_diff θ k.succ.castSucc)

theorem ampSeam_bounds (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    |ampSeam θ k| ≤ 1 ∧ |dotSeam θ k| ≤ 1 := by
  have hb := switch_control (disk_real ht) k.succ.castSucc
  have hv : |cutSpeed θ k| ≤ 1.34 := (Complex.abs_re_le_norm _).trans hb.1.le
  have ha : |dotB θ k.succ.castSucc| ≤ 0.02 := (Complex.abs_re_le_norm _).trans hb.2.le
  have hx : |seam θ k| ≤ 50 := by
    have he := (phase_sizes ht (by norm_num : |(1:ℝ)| ≤ 1) k.castSucc).1
    rwa [argX,(phase_endpoints θ k.castSucc).1] at he
  have hp := source_upper (seam θ k)
  have hh := sourcePdf_pos (seam θ k)
  constructor
  · rw [ampSeam,abs_mul,abs_of_pos hh]
    exact (mul_le_mul hp hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [dotSeam]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_div,abs_neg,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<25)]
  refine le_trans (b:=(50:ℝ)/25*0.08*1.34*1.34+0.08*0.02) ?_ (by norm_num)
  gcongr

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADGap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def gap60 (q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  obsInt false q t i x - obsInt true q t i x
def rate60 (q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  obsRate false q t i x - obsRate true q t i x
def bodyGap (t : ℝ) (i : Fin 13) (x : ℝ) := ampBody t i x*gap60 true t i x
def bodyGapRate (t : ℝ) (i : Fin 13) (x : ℝ) :=
  dotBody t i x*gap60 true t i x+ampBody t i x*rate60 true t i x
def seamGap (t : ℝ) (k : Fin 12) :=
  ampSeam t k*(gap60 false t k.castSucc 1-gap60 false t k.succ (-1))
def seamGapRate (t : ℝ) (k : Fin 12) :=
  dotSeam t k*(gap60 false t k.castSucc 1-gap60 false t k.succ (-1))+
  ampSeam t k*(rate60 false t k.castSucc 1-rate60 false t k.succ (-1))

theorem gap60_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    HasDerivAt (fun t => gap60 q t i x) (rate60 q θ i x) θ :=
  (obs_integral_diff ht hx false q i).sub (obs_integral_diff ht hx true q i)

theorem bodyGap_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => bodyGap t i x) (bodyGapRate θ i x) θ :=
  (ampBody_diff ht.le i x).mul (gap60_diff ht hx true i)

theorem seamGap_diff (ht : |θ-pinned| < 0.004) (k : Fin 12) :
    HasDerivAt (fun t => seamGap t k) (seamGapRate θ k) θ :=
  (ampSeam_diff θ k).mul
    ((gap60_diff ht (by norm_num) false k.castSucc).sub (gap60_diff ht (by norm_num) false k.succ))

theorem bodyGap_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (bodyGap θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (bodyGapRate θ i) (Icc (-1:ℝ) 1) := by
  have ⟨ho,hd⟩ := obs_continuousOn ht false true i
  have ⟨ho',hd'⟩ := obs_continuousOn ht true true i
  have ⟨ha,hb⟩ := ampBody_cont θ i
  exact ⟨ha.continuousOn.mul (ho.sub ho'),(hb.continuousOn.mul (ho.sub ho')).add
    (ha.continuousOn.mul (hd.sub hd'))⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADGapLimits -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem bodyGap_limit (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |bodyGapRate θ i x| ≤ 4/10^39 := by
  have ha := ampBody_bounds ht hx i
  rw [bodyGapRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul ha.2 (obs_truncation ht hx true i) (abs_nonneg _) (by norm_num))
    (mul_le_mul ha.1 (obs_rate_truncation ht hx true i) (abs_nonneg _) (by norm_num))).trans
    (by norm_num)

theorem seamGap_limit (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    |seamGapRate θ k| ≤ 3/10^39 := by
  have ha := ampSeam_bounds ht k
  have h₁ : |gap60 false θ k.castSucc 1-gap60 false θ k.succ (-1)| ≤ 2/10^42 :=
    (abs_sub _ _).trans ((add_le_add
      (obs_truncation ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (obs_truncation ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  have h₂ : |rate60 false θ k.castSucc 1-rate60 false θ k.succ (-1)| ≤ 2/10^39 :=
    (abs_sub _ _).trans ((add_le_add
      (obs_rate_truncation ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (obs_rate_truncation ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  rw [seamGapRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul ha.2 h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul ha.1 h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

def dTail (t : ℝ) := (∑ i, referenceW (bodyGapRate t i)) + ∑ k, seamGapRate t k

theorem dTail_bound (ht : |θ-pinned| ≤ 0.004) : |dTail θ| ≤ 14/10^38 := by
  have hi (i : Fin 13) : |referenceW (bodyGapRate θ i)| ≤ 8/10^39 := by
    rw [referenceW,←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4/10^39) ?_).trans (by norm_num)
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    exact (Real.norm_eq_abs _).le.trans (bodyGap_limit ht (abs_le.mpr ⟨hx.1.le,hx.2⟩) i)
  rw [dTail]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun i _ => hi i)
    (Finset.sum_le_sum fun k _ => seamGap_limit ht k)).trans ?_
  norm_num

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADConvert_M -/
@[expose] public section

/-! ### V13EndPathADConvert -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem nominal_xy (ht : |θ-pinned| ≤ 0.004) (g : ℝ → ℝ → ℝ) (i : Fin 13) :
    (∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, sourcePdf x * g x (realSignal θ i x)) =
    referenceW (fun t => argW θ i t*g (argX θ i t) (cellSeries θ i t)) := by
  let a := phaseLength θ i/2
  let b := (phaseCut θ i.succ+phaseCut θ i.castSucc)/2
  let f := fun x => sourcePdf x*g x (realSignal θ i x)
  have hp := wide_len ht i
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = phaseCut θ i.castSucc := by unfold a b phaseLength;ring
  have h₂ : a*1+b = phaseCut θ i.succ := by unfold a b phaseLength;ring
  have he : (∫ t in (-1:ℝ)..1, a*f (a*t+b)) =
      ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, f x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf (argX θ i t)*g (argX θ i t) (realSignal θ i (argX θ i t))) =
    (a*sourcePdf (argX θ i t))*g (argX θ i t) (cellSeries θ i t)
  rw [argX,phase_cell_value ht,mul_assoc]

theorem wide_fit_physical (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    nominalReceiver θ y = fitted0 θ y := by
  unfold nominalReceiver fitted0 density0 moment0
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [nominal_xy ht (fun _ u => u*gauss (y-u))]
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only [rowMass,argW]
    ring
  · exact Finset.sum_congr rfl fun i _ => nominal_xy ht (fun _ u => gauss (y-u)) i

theorem wide_vanish (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    ∑ i, referenceW (momentDiff θ y (fitted0 θ y) i) = 0 := by
  have hp := (wide_den ht y).ne'
  have he : moment0 θ y-density0 θ y*fitted0 θ y = 0 := by
    rw [fitted0,mul_div_cancel₀ _ hp,sub_self]
  rw [←he,moment0,density0,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold referenceW momentDiff
  have hc := mass_cont θ y i
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub
    ((hc.fun_mul (series_cont θ i)).intervalIntegrable _ _)
    ((hc.fun_mul continuous_const).intervalIntegrable _ _)]
  simp only [mul_sub]


end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADFubini -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_product {G : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hc : Continuous (Function.uncurry G)) (hi : Integrable B)
    (hb : ∀ x, |x| ≤ 1 → ∀ y, |G x y| ≤ B y) :
    Integrable (Function.uncurry G) ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) := by
  have hh : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc (-1:ℝ) 1)) := integrable_const _
  apply (hh.mul_prod hi).mono' hc.aestronglyMeasurable
  have hm : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc (-1:ℝ) 1)).prod volume,
      p.1 ∈ Ioc (-1:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (-1:ℝ) 1))
      (ν:=(volume:Measure ℝ))).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with p hp
  rw [one_mul,Real.norm_eq_abs]
  exact hb _ (abs_le.mpr ⟨hp.1.le,hp.2⟩) _

theorem phase_exchange {G : Fin 13 → ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hc : ∀ i, Continuous (Function.uncurry (G i))) (hi : Integrable B)
    (hb : ∀ i x, |x| ≤ 1 → ∀ y, |G i x y| ≤ B y) :
    (∑ i, referenceW (fun x => ∫ y, G i x y)) = ∫ y, ∑ i, referenceW (fun x => G i x y) := by
  have h (i : Fin 13) := phase_product (hc i) hi (hb i)
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have hm (i : Fin 13) (_ : i ∈ Finset.univ) :
      Integrable (fun y => ∫ x in Ioc (-1:ℝ) 1, G i x y) := (h i).integral_prod_right
  rw [integral_finsetSum _ hm]
  exact Finset.sum_congr rfl fun i _ => integral_integral_swap (f:=G i) (h i)

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathADAvg -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_average_diff {f g : ℝ → ℝ → ℝ} {B : ℝ}
    (ht : |θ-pinned| < 0.004)
    (hc : ∀ t, |t-pinned| < 0.004 → ContinuousOn (f t) (Icc (-1:ℝ) 1) ∧
      ContinuousOn (g t) (Icc (-1:ℝ) 1))
    (hd : ∀ t, |t-pinned| < 0.004 → ∀ x, |x| ≤ 1 → HasDerivAt (fun s => f s x) (g t x) t)
    (hb : ∀ t, |t-pinned| < 0.004 → ∀ x, |x| ≤ 1 → |g t x| ≤ B) :
    HasDerivAt (fun t => referenceW (f t)) (referenceW (g θ)) θ := by
  have hr : 0 < 0.004-|θ-pinned| := sub_pos.mpr ht
  have hh (t : ℝ) (hp : t ∈ Metric.ball θ (0.004-|θ-pinned|)) : |t-pinned| < 0.004 := by
    rw [Metric.mem_ball,Real.dist_eq] at hp
    linarith only [hp,abs_sub_le t θ pinned]
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc (-1:ℝ) 1))
    (F:=f) (F':=g) (bound:=fun _ => B) (Metric.ball_mem_nhds _ hr) ?_
    ((hc θ ht).1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hc θ ht).2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ?_ (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
    exact ((hc t (hh t hp)).1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx t hp
    exact (Real.norm_eq_abs _).le.trans (hb t (hh t hp) x (abs_le.mpr ⟨hx.1.le,hx.2⟩))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx t hp
  exact hd t (hh t hp) x (abs_le.mpr ⟨hx.1.le,hx.2⟩)

def tailSum (θ : ℝ) := (∑ i, referenceW (bodyGap θ i)) + ∑ k, seamGap θ k

theorem tailSum_diff (ht : |θ-pinned| < 0.004) : HasDerivAt tailSum (dTail θ) θ :=
  (HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (bodyGap t i))
    (fun i _ => phase_average_diff (f:=fun t => bodyGap t i) (g:=fun t => bodyGapRate t i)
      ht (fun _ h => bodyGap_cont h.le i) (fun _ h _ hx => bodyGap_diff h hx i)
        (fun _ h _ hx => bodyGap_limit h.le hx i))).add
    (HasDerivAt.sum (u:=Finset.univ) (A:=fun k t => seamGap t k) fun k _ => seamGap_diff ht k)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADZero -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def postOffset (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  argW θ i x*(activeDot false θ i x y-2*argD θ i x*activeObs true θ i x y)

theorem offset_identity (θ : ℝ) (i : Fin 13) (x y : ℝ) :
    postOffset θ i x y = -2*fitPrime θ y*momentDiff θ y (fitted0 θ y) i x := by
  simp only [postOffset,activeDot,activeObs,obsVal,obsDot,partD,partF,if_true,Bool.false_eq_true,
    if_false,momentDiff,rowMass,argW]
  ring

theorem offset_bound (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |postOffset θ i x y| ≤ 2*commonCap y := by
  have hm := wide_mass ht i x
  have hp := commonCap_nn y
  rw [postOffset,abs_mul,abs_of_pos hm.1]
  refine (mul_le_mul hm.2 (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (phase_sizes ht hx i).2.2.2.2.1
    (by norm_num : (0:ℝ) ≤ 2)) (active_common ht hx true i y).1 (abs_nonneg _) (by norm_num)
  linarith only [hp,h,(active_common ht hx false i y).2]

theorem offset_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    Continuous (Function.uncurry (postOffset θ i)) := by
  have ho := (phase_rows_cont ht true i).1
  have hd := (phase_rows_cont ht false i).2
  have hv := argD_cont (continuous_const (y:=θ)) (continuous_fst (Y:=ℝ)) i
  have hw := argW_cont (continuous_const (y:=θ)) (continuous_fst (Y:=ℝ)) i
  exact hw.mul (hd.sub ((continuous_const.mul hv).mul ho))

theorem summed_offset_zero (ht : |θ-pinned| ≤ 0.004) :
    (∑ i, referenceW (fun x => ∫ y, postOffset θ i x y)) = 0 := by
  rw [phase_exchange (offset_cont ht) (commonCap_int.const_mul 2) (fun i x hx => offset_bound ht hx i)]
  have he (y : ℝ) : (∑ i, referenceW (fun x => postOffset θ i x y)) = 0 := by
    simp only [offset_identity,referenceW,intervalIntegral.integral_const_mul,←Finset.mul_sum]
    rw [show (∑ i, ∫ x in (-1:ℝ)..1, momentDiff θ y (fitted0 θ y) i x) = 0 from wide_vanish ht y,
      mul_zero]
  simp only [he,integral_zero]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADGapFormula -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem gap60_eq (θ : ℝ) (q : Bool) (i : Fin 13) (x a : ℝ) :
    gap60 q θ i x = row0 q (fitted0 θ) a (cellSeries θ i x) -
      shortRow q (fitted0 θ) a (cellSeries θ i x) := by
  simp only [gap60,obsInt,active_is_row,obsMu,Bool.false_eq_true,if_true,if_false,
    real_row,shortRow,add_sub_add_left_eq_sub,intervalIntegral.integral_of_le
      (by norm_num : (-60:ℝ) ≤ 60)]

theorem source_test_split (θ : ℝ) (i : Fin 13) (x : ℝ) :
    sourceTest false (fitted0 θ) θ i x = body60 θ i x + bodyGap θ i x := by
  rw [bodyGap,gap60_eq θ true i x (argX θ i x)]
  simp only [sourceTest,Bool.false_eq_true,if_false,ampBody,rowG,body60,argW,argX,argE,
    row0,if_true]
  ring

theorem cost_term_split (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    costTerm false false θ k = seam60 θ k + seamGap θ k := by
  rw [seamGap,gap60_eq θ false k.castSucc 1 (seam θ k),
    gap60_eq θ false k.succ (-1) (seam θ k),←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2]
  simp only [costTerm,seam60,ampSeam,costJump,jump60,cutRow60,costEnd,Bool.false_eq_true,
    if_false,seam,show k.castSucc.succ = k.succ.castSucc by rfl]
  ring

theorem force0_split (ht : |θ-pinned| ≤ 0.004) :
    force0 θ = truncForce θ+tailSum θ := by
  have he (i : Fin 13) : referenceW (sourceTest false (fitted0 θ) θ i) =
      referenceW (body60 θ i) + referenceW (bodyGap θ i) := by
    have h := (bodyGap_cont ht i).1
    rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
    simp only [referenceW,source_test_split,intervalIntegral.integral_add
      ((body60_cont ht i).intervalIntegrable _ _) h.intervalIntegrable]
  simp only [force0,exactBody,totalCostTerm,seamSet,Bool.false_eq_true,if_false,he,
    cost_term_split ht,truncForce_identity ht,tailSum,Finset.sum_add_distrib]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADEvaluation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def payCell (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argW θ i x*(0.04*(cellSeries θ i x-argX θ i x)^2)
def payObs (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  argW θ i x*activeObs false θ i x y

theorem phase_payment (ht : |θ-pinned| ≤ 0.004) :
    payment (trialCells θ 0) sourcePdf 0.04 0 = ∑ i, referenceW (payCell θ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (nominal_xy ht (fun x u => 0.04*(u-x)^2) i)
  simp only [slab,effort,Flow.val,left,right,cut,trialCells,zero_mul,add_zero]
  refine intervalIntegral.integral_congr ?_
  intro x _
  ring

theorem phase_square (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    best (trialCells θ 0) sourcePdf 0 y = ∑ i, referenceW (fun x => payObs θ i x y) := by
  have hr : receiver (trialCells θ 0) sourcePdf y 0 0 = fitted0 θ y :=
    (congrFun (trial_post θ 0) y).trans (wide_fit_physical ht y)
  rw [best,hr,square]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (nominal_xy ht (fun _ u => (u-fitted0 θ y)^2*gauss (y-u)) i)
  simp only [slab,Flow.loss,Flow.density,zed,Flow.val,left,right,cut,trialCells,zero_mul,add_zero]
  refine intervalIntegral.integral_congr ?_
  intro x _
  ring

theorem phase_estimation (ht : |θ-pinned| ≤ 0.004) :
    estimation (trialCells θ 0) sourcePdf 0 =
    ∑ i, referenceW (fun x => argW θ i x*obsInt false false θ i x) := by
  have hc (i : Fin 13) : Continuous (Function.uncurry (payObs θ i)) :=
    (argW_cont continuous_const continuous_fst i).mul (phase_rows_cont ht false i).1
  have hb (i : Fin 13) (x : ℝ) (hx : |x| ≤ 1) (y : ℝ) :
      |payObs θ i x y| ≤ commonCap y := by
    rw [payObs,abs_mul,abs_of_pos (wide_mass ht i x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((wide_mass ht i x).2.trans (by norm_num))).trans
      (active_common ht hx false i y).1
  simp only [estimation,phase_square ht]
  rw [←phase_exchange hc commonCap_int hb]
  simp only [payObs,integral_const_mul,obsInt,obsMu,Bool.false_eq_true,if_false]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def nominalPrice (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rowPrice 0.04 (fitted0 θ) (argX θ i x) (cellSeries θ i x)
def payable (θ : ℝ) (i : Fin 13) (x : ℝ) := argW θ i x*nominalPrice θ i x
def priceRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*0.04*(cellSeries θ i x-argX θ i x)*(argD θ i x-argV θ i x)+obsRate false false θ i x
def paidRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*nominalPrice θ i x + argW θ i x*priceRate θ i x

theorem nominal_price_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    nominalPrice θ i x = 0.04*(cellSeries θ i x-argX θ i x)^2 + obsInt false false θ i x := rfl

theorem nominal_slope_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    rowG (fitted0 θ) θ i x = 0.04*(cellSeries θ i x-argX θ i x) + obsInt false true θ i x := rfl

theorem phaseCost_formula (ht : |θ-pinned| ≤ 0.004) :
    phaseCost θ = ∑ i, referenceW (payable θ i) := by
  rw [phaseCost,actualL,fitted,phase_payment ht,phase_estimation ht,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hc : Continuous (payCell θ i) := hw.fun_mul (continuous_const.fun_mul
    (((series_cont θ i).sub hx).pow 2))
  have hh := hw.continuousOn.fun_mul (obs_continuousOn ht false false i).1
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
  simp only [referenceW,payable,nominal_price_eq,mul_add,←show ∀ x,
    payCell θ i x = argW θ i x*(0.04*(cellSeries θ i x-argX θ i x)^2) from fun _ => rfl,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) hh.intervalIntegrable]

theorem priceRate_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => nominalPrice t i x) (priceRate θ i x) θ := by
  have he := ((((argU_diff θ i x).sub (argX_diff θ i x)).pow 2).const_mul (0.04:ℝ)).add
    (obs_integral_diff ht hx false false i)
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold priceRate
  ring

theorem paidRate_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => payable t i x) (paidRate θ i x) θ :=
  (argW_diff θ i x).mul (priceRate_diff ht hx i)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADPriceControl -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem price_regular (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (nominalPrice θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (rowG (fitted0 θ) θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (priceRate θ i) (Icc (-1:ℝ) 1) := by
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  have hd : Continuous (argD θ i) := argD_cont continuous_const continuous_id i
  have h := (series_cont θ i).sub hx
  have hh := obs_continuousOn ht false false i
  rw [funext (nominal_price_eq θ i),funext (nominal_slope_eq θ i)]
  exact ⟨(continuous_const.mul (h.pow 2)).continuousOn.add hh.1,
    (continuous_const.mul h).continuousOn.add (obs_continuousOn ht false true i).1,
    ((continuous_const.mul h).mul (hd.sub hv)).continuousOn.add hh.2⟩

theorem pay_regular (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (payable θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (paidRate θ i) (Icc (-1:ℝ) 1) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hd : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  have hh := price_regular ht i
  exact ⟨hw.continuousOn.mul hh.1,(hd.continuousOn.mul hh.1).add (hw.continuousOn.mul hh.2.2)⟩

theorem pay_uniform (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |paidRate θ i x| ≤ 20000+(∫ y, commonCap y) := by
  obtain ⟨hn,hv,_,hu,hd,_⟩ := phase_sizes ht hx i
  have hp : |nominalPrice θ i x| ≤ 9700 := real_row_range (wide_fit ht) hu hn false
  have hw := wide_mass ht i x
  have hr : |obsRate false false θ i x| ≤ ∫ y, commonCap y := by
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le commonCap_int (.of_forall fun y =>
      (Real.norm_eq_abs _).le.trans (active_common ht hx false i y).2)
  have hh : |priceRate θ i x| ≤ 100+∫ y, commonCap y := by
    rw [priceRate]
    refine (abs_add_le _ _).trans (add_le_add ?_ hr)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*0.04)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hn))
      (by norm_num)) ((abs_sub _ _).trans (add_le_add hd hv)) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [paidRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hw.1]
  have h₁ := mul_le_mul (rateW_relative ht hx i) hp (abs_nonneg _) (by linarith only [hw.1])
  linarith only [h₁,hh,hw.2,mul_le_of_le_one_left (abs_nonneg (priceRate θ i x))
    (hw.2.trans (by norm_num))]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADChain -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_raw_diff (ht : |θ-pinned| < 0.004) :
    HasDerivAt phaseCost (∑ i, referenceW (paidRate θ i)) θ := by
  have ha := HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (payable t i))
    (fun i _ => phase_average_diff (f:=fun t => payable t i) (g:=fun t => paidRate t i)
      ht (fun _ h => pay_regular h.le i) (fun _ h _ hx => paidRate_diff h hx i)
      (fun _ h _ hx => pay_uniform h.le hx i))
  apply ha.congr_of_eventuallyEq
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
  exact phaseCost_formula (hh t hp)

def spaceRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*rowG (fitted0 θ) θ i x*argZ θ i x -
    2*0.04*(cellSeries θ i x-argX θ i x)*(phaseLength θ i/2)
def fluxPhase (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argV θ i x * sourcePdf (argX θ i x) * nominalPrice θ i x
def fluxSlope (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*nominalPrice θ i x + argV θ i x*sourcePdf (argX θ i x)*spaceRate θ i x

theorem space_price_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (nominalPrice θ i) (spaceRate θ i x) x := by
  have hd := row_deriv (phase_receiver_cont ht) (by norm_num : (0:ℝ) ≤ 45)
    (fun y => (wide_fit ht y).trans (le_add_of_nonneg_left (by positivity)))
    0.04 (argX θ i x) (cellSeries θ i x)
  have hu := argZ_diff θ i x
  have hx := argX_space θ i x
  have he := ((hd.comp x hu).fun_sub (((hu.sub_const (argX θ i x)).fun_pow 2).const_mul (0.04:ℝ))).fun_add
    (((hu.fun_sub hx).fun_pow 2).const_mul (0.04:ℝ))
  convert he using 1
  · funext z
    simp only [Function.comp_apply,nominalPrice,rowPrice]
    ring
  unfold spaceRate rowG argX
  ring

theorem flux_phase_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fluxPhase θ i) (fluxSlope θ i x) x :=
  (rateW_divergence θ i x).mul (space_price_diff ht i x)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADGapChecked -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem truncForce_diff (ht : |θ-pinned| ≤ 0.004) :
    DifferentiableAt ℝ truncForce θ :=
  (cForce_diff (disk_real ht)).hasDerivAt.real_of_complex.differentiableAt

theorem tail_exact (ht : |θ-pinned| < 0.004) :
    HasDerivAt (fun t => force0 t-truncForce t) (dTail θ) θ := by
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  apply (tailSum_diff ht).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
  rw [force0_split (hh t hp),add_sub_cancel_left]

theorem full_force_diff (ht : |θ-pinned| < 0.004) :
    HasDerivAt force0 (deriv truncForce θ+dTail θ) θ := by
  have h := (truncForce_diff ht.le).hasDerivAt.fun_add (tail_exact ht)
  simp only [add_sub_cancel] at h
  exact h

theorem tail_rate_error (ht : |θ-pinned| < 0.004) :
    |deriv force0 θ-deriv truncForce θ| ≤ 14/10^38 ∧
    |deriv (fun t => force0 t-truncForce t) θ| < 1/10^31 := by
  rw [(full_force_diff ht).deriv,add_sub_cancel_left,(tail_exact ht).deriv]
  exact ⟨dTail_bound ht.le,(dTail_bound ht.le).trans_lt (by norm_num)⟩

theorem force_rescaled (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (fun x => truncForce (sweep x)) (unscale θ)-
      deriv force0 θ*0.000000035| ≤ 1/10^30 := by
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  have hs : HasDerivAt sweep 0.000000035 (unscale θ) := by
    simpa only [sweep,mul_one] using!
      (((hasDerivAt_id' (unscale θ)).const_mul 0.000000035).const_add pinned)
  have he := (sweep_back ht).2
  have hd := truncForce_diff (θ:=sweep (unscale θ)) (by rw [he];exact hh.le)
  have ha := hd.hasDerivAt.comp (unscale θ) hs
  rw [he] at ha
  change |deriv (truncForce ∘ sweep) (unscale θ)-deriv force0 θ*0.000000035| ≤ _
  rw [ha.deriv,←sub_mul,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.000000035)]
  exact (mul_le_mul_of_nonneg_right (tail_rate_error hh).1 (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADFlux -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem flux_continuity (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (fluxSlope θ i) (Icc (-1:ℝ) 1) := by
  have h := price_regular ht i
  have hm : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  have hz : Continuous (argZ θ i) :=
    Complex.continuous_re.comp ((slope_analytic θ i).continuous.comp Complex.continuous_ofReal)
  have hs : ContinuousOn (spaceRate θ i) (Icc (-1:ℝ) 1) :=
    ((continuousOn_const.mul h.2.1).mul hz.continuousOn).sub
      ((continuous_const.mul ((series_cont θ i).sub hx)).mul continuous_const).continuousOn
  exact (hm.continuousOn.mul h.1).add ((hv.mul (sourcePdf_cont.comp hx)).continuousOn.mul hs)

theorem edge_flux (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    referenceW (fluxSlope θ i) =
      argB θ i.succ*(sourcePdf (phaseCut θ i.succ)*costEnd false θ i (phaseCut θ i.succ)) -
      argB θ i.castSucc*(sourcePdf (phaseCut θ i.castSucc)*costEnd false θ i
        (phaseCut θ i.castSucc)) := by
  have h := flux_continuity ht i
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  rw [referenceW,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => flux_phase_diff ht i x) h.intervalIntegrable]
  simp only [fluxPhase,nominalPrice,←phase_cell_value ht,argX,(phase_endpoints θ i).1,
    (phase_endpoints θ i).2,(argV_ends θ i).1,(argV_ends θ i).2,costEnd,
    Bool.false_eq_true,if_false,row0,mul_assoc]

theorem all_flux (ht : |θ-pinned| ≤ 0.004) :
    ∑ i, referenceW (fluxSlope θ i) = totalCostTerm false false θ := by
  let P (i : Fin 13) (x : ℝ) := sourcePdf x*costEnd false θ i x
  have hh := join_sum (trial_joined (argB_ends θ).1 (argB_ends θ).2.1 θ) P 0
  simp only [left,right,cut,trialCells,zero_mul,add_zero] at hh
  simp only [edge_flux ht,totalCostTerm,seamSet,Bool.false_eq_true,if_false]
  refine hh.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [P,costTerm,costJump,seam,cutSpeed,argB,Bool.false_eq_true,if_false]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADDecompose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem offset_value (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (hx : |x| ≤ 1) :
    (∫ y, postOffset θ i x y) = argW θ i x *
      (obsRate false false θ i x-2*argD θ i x*obsInt false true θ i x) := by
  have hd : Integrable (activeDot false θ i x) := (obs_integrability ht hx false false i).2
  have hg : Integrable (activeObs true θ i x) := (obs_integrability ht hx false true i).1
  rw [show postOffset θ i x = (fun y => argW θ i x*
      (activeDot false θ i x y-2*argD θ i x*activeObs true θ i x y)) by rfl,
    integral_const_mul,integral_sub hd (hg.const_mul _),integral_const_mul]
  rfl

theorem point_rate_split (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (hx : |x| ≤ 1) :
    paidRate θ i x = sourceTest false (fitted0 θ) θ i x +
      fluxSlope θ i x + ∫ y, postOffset θ i x y := by
  have hl := wide_len ht i
  rw [offset_value ht i hx,paidRate,priceRate,fluxSlope,spaceRate]
  change _ = argW θ i x*(2*rowG (fitted0 θ) θ i x*argE θ i x) + _ + _
  rw [ell_formula,nominal_slope_eq,argW_eq]
  field_simp
  ring

theorem source_rate_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (sourceTest false (fitted0 θ) θ i) (Icc (-1:ℝ) 1) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  exact hw.continuousOn.mul ((continuousOn_const.mul (price_regular ht i).2.1).mul
    (argE_cont θ i).continuousOn)

theorem offset_integrable (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    IntervalIntegrable (fun x => ∫ y, postOffset θ i x y) volume (-1:ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact (phase_product (offset_cont ht i) (commonCap_int.const_mul 2)
    (fun x hx => offset_bound ht hx i)).integral_prod_left

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADDerivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem reference_rate_split (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    referenceW (paidRate θ i) = referenceW (sourceTest false (fitted0 θ) θ i) +
      referenceW (fluxSlope θ i) + referenceW (fun x => ∫ y, postOffset θ i x y) := by
  have hf := flux_continuity ht i
  have hs := source_rate_cont ht i
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hf hs
  have hh := hs.intervalIntegrable (μ:=volume)
  have hj := hf.intervalIntegrable (μ:=volume)
  unfold referenceW
  rw [←intervalIntegral.integral_add hh hj,
    ←intervalIntegral.integral_add (hh.add hj) (offset_integrable ht i)]
  exact intervalIntegral.integral_congr fun x hx => point_rate_split ht i (within_unit hx)

theorem phase_first_variation (ht : |θ-pinned| < 0.004) :
    HasDerivAt phaseCost (force0 θ) θ := by
  have h := phase_raw_diff ht
  simp only [reference_rate_split ht.le,Finset.sum_add_distrib,all_flux ht.le,
    summed_offset_zero ht.le,add_zero] at h
  exact h

theorem phase_second_variation (ht : |θ-pinned| < 0.004) :
    HasDerivAt (deriv phaseCost) (deriv force0 θ) θ := by
  apply (full_force_diff ht).differentiableAt.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds θ (sub_pos.mpr ht)] with t h
  rw [Metric.mem_ball,Real.dist_eq] at h
  exact (phase_first_variation (by linarith only [h,abs_sub_le t θ pinned] :
    |t-pinned| < 0.004)).deriv

theorem phase_tail_full (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (deriv phaseCost) θ - deriv truncForce θ| < 1/10^31 ∧
    |deriv (fun x => truncForce (sweep x)) (unscale θ) -
      deriv (deriv phaseCost) θ*0.000000035| ≤ 1/10^30 := by
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  rw [(phase_second_variation hh).deriv]
  exact ⟨(tail_rate_error hh).1.trans_lt (by norm_num),force_rescaled ht⟩

end Wits.Gaussian.V13.FixedPath
end
end
