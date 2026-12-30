/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathYSeamMap
public import Wits.Central
public import WitsBenchmark.V13EndPathYComparison_T
public import WitsBenchmark.V13EndPathADDerivative

public import WitsBenchmark.V13EndPathWTotals
public import WitsBenchmark.V13EndPathWImplementation
public import WitsBenchmark.CP56WideFields
public import WitsBenchmark.V13EndPathABBand
public import WitsBenchmark.V14PhaseMovedNodes
public import WitsBenchmark.V13EndPathAASample_T
public import WitsBenchmark.V13EndPathABScale


/- Source module: V13EndPathYCutTight -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {n : ℕ} {f : ℝ → ℝ}

theorem tight_weight (C : Fin (n+1) → Cell) (hp : ∀ x, 0 < f x)
    (K θ : ℝ) (w : Fin n → ℝ) {V₀ ζ : ℝ} (hv : 0 ≤ V₀) (hz : 0 ≤ ζ)
    (hv₀ : velSq C w = V₀^2)
    (hl : ∀ k, (C k.succ).vl ≠ 0 →
      0.9958*w k ≤ switchWeight C f 0 k)
    (hu : ∀ k, (C k.succ).vl ≠ 0 →
      switchWeight C f θ k ≤ 1.0042*w k)
    (hj : (∑ k : Fin n, if (C k.succ).vl = 0 then (0:ℝ) else
      switchWeight C f 0 k*jump C f K 0 k^2) ≤ ζ^2) :
    -(1.01*ζ*V₀) ≤ ∑ k : Fin n, atCut C f θ k * jump C f K 0 k := by
  let U := fun k : Fin n => atCut C f θ k/Real.sqrt (switchWeight C f 0 k)
  let J := fun k : Fin n => Real.sqrt (switchWeight C f 0 k)*jump C f K 0 k
  let T := fun k : Fin n => if (C k.succ).vl = 0 then (0:ℝ) else J k
  have h₀ (k : Fin n) : 0 < switchWeight C f 0 k := hp _
  have hi : (∑ k, T k^2) ≤ ζ^2 := by
    refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) hj
    by_cases he : (C k.succ).vl = 0
    · simp [T,he]
    · simp only [T,if_neg he,J,mul_pow,Real.sq_sqrt (h₀ k).le,le_refl]
  have hw : (∑ k, U k^2) ≤ 1.01^2*V₀^2 := by
    rw [←hv₀,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (C k.succ).vl = 0
    · simp [U,atCut,he]
    have hk := h₀ k
    have hr : 0 < switchWeight C f θ k := hp _
    have h₁ : switchWeight C f θ k ^2 ≤ (1.0042*w k)^2 :=
      pow_le_pow_left₀ hr.le (hu k he) 2
    have h₂ : 0 < w k := by linarith [hu k he]
    have h₃ : switchWeight C f θ k ^2/switchWeight C f 0 k ≤ 1.01^2*w k := by
      rw [div_le_iff₀ hk]
      linarith only [h₁,mul_le_mul_of_nonneg_right (hl k he) h₂.le,sq_nonneg (w k)]
    unfold U atCut
    rw [div_pow,Real.sq_sqrt hk.le,mul_pow,mul_div_right_comm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  have he : (∑ k, U k*T k) = ∑ k, atCut C f θ k * jump C f K 0 k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : (C k.succ).vl = 0
    · simp [T,h,atCut]
    · simp only [T,if_neg h,U,J,←mul_assoc,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (h₀ k)).ne']
  have hb := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U T).trans
    (mul_le_mul hw hi (by positivity) (by positivity))
  rw [he] at hb
  exact (abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];linarith only [hb])
    (by positivity : 0 ≤ 1.01*ζ*V₀))).1


theorem tight_ratio (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (k : Fin 12) (hk : (trialCells θ v k.succ).vl ≠ 0) :
    0.9958*weights12 k ≤ switchWeight (trialCells θ v) sourcePdf x k ∧
    switchWeight (trialCells θ v) sourcePdf x k ≤ 1.0042*weights12 k := by
  have he : k ≠ 6 := by
    intro h
    subst k
    exact hk h₇
  have hh := lam_moved ht (v:=fun j => x*v j) (small_part hv hx) (keyFree k)
  rw [free_keys k he] at hh
  rw [weights12,if_neg he]
  change 0.9958*_ ≤ sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ∧
    sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ≤ 1.0042*_
  exact hh

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYTighter -/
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

def sharpQ (v : Fin 14 → ℝ) := Real.sqrt (6.24*speedZero v^2)
def sharpG (v : Fin 14 → ℝ) := Real.sqrt (0.000430*speedZero v^2)

include ht hv h₀ h₇ h₁ in
theorem sharp_switch (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    0.0535*speedZero v^2-5*rowLimit*sharpQ v-seamLimit*(1.01*speedZero v) ≤
        actualL θ v 1-actualL θ v 0 := by
  have h := comparison_of_inputs ht hv h₇ hr hi
  have he := gram_lift (trial_joined h₀ h₁ θ) sourcePdf_cont sourcePdf_pos
    (trial_width ht hv) (profile_smooth θ) 0.04 (B:=0.0535*speedZero v^2)
    (e:=2*sharpQ v*(2.5*rowLimit)+1.01*seamLimit*speedZero v)
    (fun x hx a ha => (energy_limits hi x hx a ha).2)
  unfold actualL
  rw [show 0.0535*speedZero v^2-5*rowLimit*sharpQ v-seamLimit*(1.01*speedZero v) =
    0.0535*speedZero v^2-(2*sharpQ v*(2.5*rowLimit)+1.01*seamLimit*speedZero v) by ring]
  apply he
  intro x hx
  have hx₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hz := tight_weight (trialCells θ v) sourcePdf_pos 0.04 x weights12 h.v0 h.zeta h.size
    (fun k hk => (tight_ratio ht hv h₇ 0 hx₀ k hk).1)
    (fun k hk => (tight_ratio ht hv h₇ x hx k hk).2) h.residual
  apply initial_bound sourcePdf_cont sourcePdf_pos (trial_width ht hv x hx)
    (trial_width ht hv 0 hx₀) 0.04 (h.ordinary x hx) _ hz
  have hh := q_norm_sq ht hv x hx
  exact Real.le_sqrt_of_sq_le hh

include ht hv h₀ h₇ h₁ in
theorem sharp_direction (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    -(5*rowLimit+2*sharpG v)*actualW θ v T ≤ deriv (physicalF θ v T) 0 := by
  have h := comparison_of_inputs ht hv h₇ hr hi
  have he := terminal_norm (trial_joined h₀ h₁ θ) sourcePdf_cont sourcePdf_pos (trial_width ht hv)
    (profile_smooth θ) 0.04 (h.ordinary 1 (right_mem_Icc.mpr zero_le_one)) (d:=sharpG v)
    (response_norm hi)
  have hw : 0 ≤ actualW θ v T := Real.sqrt_nonneg _
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right he hw]) (physical_direction ht hv hm ha)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYDebit -/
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

def phaseCurvature : Prop :=
  ∀ s, |s-pinned| ≤ 0.000000035 →
    DifferentiableAt ℝ phaseCost s ∧ DifferentiableAt ℝ (deriv phaseCost) s ∧
    2.09e-7 ≤ deriv (deriv phaseCost) s

include ht in
theorem inside_phase (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |pinned+x*(θ-pinned)-pinned| ≤ 0.000000035 := by
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ht

include ht hv in
theorem actual_curvature (hm : Measurable T) (ha : permitted θ v T L) :
    Variation.Curvature (physicalF θ v T) (0.08*actualW θ v T^2) := by
  intro x hx
  rw [←cost_formula ht hv hm ha,actualW,
    Real.sq_sqrt (show 0 ≤ travelSq θ v T from integral_nonneg (fun _ => sq_nonneg _))]
  obtain ⟨h₁,h₂⟩ := fixed_second_exists ht hv hm ha x
  exact ⟨h₁,h₂,all_profile_curvature ht hv hm ha x hx⟩

include ht hv h₀ h₇ h₁ in
theorem inner_sharp (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned + Fine.sharp |θ-pinned| (actualV θ v) (actualW θ v T) ≤
      physicalF θ v T 1 := by
  obtain ⟨hl,hu⟩ := speed_bounds ht hv h₇
  have hL := sharp_switch ht hv h₀ h₇ h₁ hr hi
  have hF := sharp_direction ht hv h₀ h₇ h₁ hm ha hr hi
  rw [show rowLimit = Fine.η by norm_num [rowLimit,Fine.η],
    show seamLimit = Fine.ζ by norm_num [seamLimit,Fine.ζ]] at hL
  rw [show rowLimit = Fine.η by norm_num [rowLimit,Fine.η]] at hF
  refine Fine.from_tighter_variations (j:=phaseCost) (d:=pinned) (s:=θ)
    (fun x hx => hs _ (inside_phase ht x hx)) he (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hu hl ?_ ?_ ?_ hL hF (actual_curvature ht hv hm ha)
    (phase_zero θ v) (join_cost θ v T)
  · exact (Real.sq_sqrt (by positivity)).le
  · exact (Real.sq_sqrt (by positivity)).le
  · rw [mul_pow]

include ht hv h₀ h₇ h₁ in
theorem inner_debit (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned-2.782e-27 ≤ physicalF θ v T 1 :=
  Fine.cor_S13_2 (inner_sharp ht hv h₀ h₇ h₁ hm ha hr hi hs he)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWCostCheck -/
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


theorem displayed_boundary (ht : |θ-pinned| ≤ 0.000000035) :
    |totalCostTerm true false θ-totalCostTerm true true θ| ≤
       12*(4*10^4)*2*200^2*120*(6/10^47) := by
  exact (sum_switch_errors ht true).trans (by norm_num)

theorem full_refit_statement (ht : |θ-pinned| ≤ 0.000000035) :
    ((∀ y, gridDensity θ y*|gridFit θ y-nominalReceiver θ y| < 6/10^47) ∧
      (∀ i : Fin 13, ∀ x, (x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) →
       ∀ y, |y| ≤ 60 → sourcePdf x*gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y)) ∧
    |exactBody true θ-totalBody true true θ| < 1/10^33 ∧
    |totalCostTerm true false θ-totalCostTerm true true θ| < 1/10^33 ∧
    |force0 θ-sampledForce θ| < 1/10^31 :=
  ⟨⟨physical_refit ht,fun i _ he _ hy => boundary_ratio ht i he hy⟩,residual_errors ht⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAForceBudget -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem body430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |reducedBody θ i j-bodyTerm false true θ i j| ≤
      2*10^10*eps430+nodeWeight θ i j*(8/10^24) := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  have hb : |meshG θ i j| ≤ 20000 :=
    (short_range (measurable_grid θ) (grid_fit_range ht) (grid_amplitude ht i j).le hx true).le.trans
    (by norm_num)
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| ≤ 4 := (Complex.abs_re_le_norm _).trans
    (ell_limit (ht.trans (by norm_num)) hz i).le
  have hh := weighted_product (node_positive ht i j).le (node_bounded ht i j) hl hb
    ((g430_short ht ho i j).trans (by norm_num)) (node_weight_error ht i j)
  rw [reducedBody,show bodyTerm false true θ i j =
      2*(meshG θ i j*nodeWeight θ i j*nodeEll θ i j) by simp [bodyTerm,evalG];ring,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh]

theorem seam430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |reducedSeam θ k-costTerm false true θ k| ≤ 5/10^24 := by
  have hx := (at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)).1
  have hl := (seam_speed ht k).2.le.trans (by norm_num : (1.34:ℝ) ≤ 4)
  have hw := (phase_source hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1026:ℝ) ≤ 10261) eps430_pos.le)
  have hu := (source_upper (seam θ k)).trans (by norm_num : (0.08:ℝ) ≤ 1)
  have hh := weighted_product (sourcePdf_pos _).le hu hl (delta_bound ht k true)
    (jump430_short ht ho k).le hw
  rw [reducedSeam,show costTerm false true θ k =
      costJump true θ k*sourcePdf (seam θ k)*cutSpeed θ k by simp [costTerm];ring]
  linarith only [hh,hu,eps430_tiny]

theorem body430_total (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |(∑ i, ∑ j, reducedBody θ i j)-totalBody false true θ| ≤ 8/10^23 := by
  rw [totalBody,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 13) :
      |(∑ j, reducedBody θ i j)-∑ j, bodyTerm false true θ i j| ≤
      ∑ j, (2*10^10*eps430+nodeWeight θ i j*(8/10^24)) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => body430_bound ht ho i j)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [phase_total ht,eps430_tiny]

theorem force430_budget (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |val430 (force430 θ)-force0 θ| < 1/10^21 := by
  have h1 : |(∑ k, reducedSeam θ k)-totalCostTerm false true θ| ≤ 12*(5/10^24) := by
    simp only [totalCostTerm,seamSet,Bool.false_eq_true,if_false,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      seam430_bound ht ho k).trans (by norm_num))
  have h2 : |reducedForce θ-sampledForce θ| ≤ 8/10^23+12*(5/10^24) := by
    rw [reducedForce,sampledForce,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (body430_total ht ho) h1)
  rw [force_exact]
  refine (abs_sub_le _ (reducedForce θ) _).trans_lt ((add_le_add (phase_width _) ((abs_sub_le _
    (sampledForce θ) _).trans (add_le_add h2 le_rfl))).trans_lt ?_)
  rw [abs_sub_comm (sampledForce θ)]
  linarith only [(full_refit_statement ht).2.2.2,eps430_tiny]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABChecked -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem moved_receiver_strip (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) :
    (0.22*(∑ j, ‖cWeight (moveM θ v) (moveU θ v) z j‖) <
      ‖cDensity (moveM θ v) (moveU θ v) z‖) ∧
    (cDensity (moveM θ v) (moveU θ v) z ≠ 0) ∧
    AnalyticAt ℂ (cReceiver (moveM θ v) (moveU θ v)) z ∧
    ‖cReceiver (moveM θ v) (moveU θ v) z‖ < 206 :=
  ⟨strip_modulus (moved_strip ht hv) hz,strip_nonzero (moved_strip ht hv) hz,
    strip_analytic (moved_strip ht hv) hz,receiver_modulus (moved_strip ht hv) hz⟩

theorem grid135_verified (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (q : Bool) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 3.1/10^26 := by
  obtain ⟨F,D,h,hf⟩ := nominal_strip ht q u hu
  exact grid135_integral ht hu h hf

theorem phase_samples_verified (ht : |θ-pinned| ≤ 0.000000035) :
    (∀ i j, |val430 (g430 θ i j)-meshG θ i j| < 1/10^24) ∧
    (∀ k, |val430 (jump430 θ k)-costJump true θ k| < 1/10^24) ∧
    |val430 (force430 θ)-force0 θ| < 1/10^21 := by
  have ho := phase_grid_exact ht
  exact ⟨fun i j => (g430_short ht ho i j).trans_lt (by norm_num),
    jump430_short ht ho,force430_budget ht ho⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABFineSource -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

theorem fine_pdf {c y : ℝ} (hc : |c| ≤ 49.4) (hy : |y-c| ≤ 1.34*0.000000035) :
    sourcePdf y ≤ 1.000001*sourcePdf c := by
  have hz : |y+c| ≤ 100 := by
    rw [show y+c = (y-c)+(c+c) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hy ((abs_add_le _ _).trans (add_le_add hc hc))).trans
      (by norm_num))
  let d := -(y^2/50)- -(c^2/50)
  have hh : d ≤ 0.0000001 := by
    refine (le_abs_self _).trans ?_
    rw [show d = -((y-c)*(y+c))/50 by unfold d;ring,abs_div,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<50)]
    linarith only [mul_le_mul hy hz (abs_nonneg _) (by norm_num)]
  have he : sourcePdf y = Real.exp d * sourcePdf c := by
    unfold d sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hh).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))
    (sourcePdf_pos _).le

theorem fine_length (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    phaseLength θ i ≤ 1.000001 * phaseLength pinned i := by
  have hall := (lengths (θ:=pinned) (by norm_num) i).1
  obtain ⟨hl,_⟩ := abs_le.mp (phase_switch_motion ht i.castSucc)
  obtain ⟨_,hu⟩ := abs_le.mp (phase_switch_motion ht i.succ)
  unfold phaseLength at hall ⊢
  linarith only [hall,hl,hu]

theorem fine_node (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |nodePoint θ i j-nodePoint pinned i j| ≤ 1.34*0.000000035 := by
  rw [nodePoint,nodePoint,point_combo,point_combo]
  convert combo_abs (nodes_checked j).2.le (phase_switch_motion ht i.succ)
    (phase_switch_motion ht i.castSucc) using 2
  ring

theorem fine_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1.00001*nodeWeight pinned i j := by
  have hc : |nodePoint pinned i j| ≤ 49.4 := by
    rw [nodePoint,funext switch_zero]
    exact point_radius (nodes_checked j).2.le i
  have hd := fine_pdf hc (fine_node ht i j)
  have hw := mul_le_mul (fine_length ht i) hd (sourcePdf_pos _).le
    (mul_nonneg (by norm_num) (width_pos (θ:=pinned) (by norm_num) i).le)
  have hn : 0 ≤ ruleCoeff j/2 := div_nonneg
    (lt_trans (by norm_num) (nodes_checked j).1).le (by norm_num)
  have he := mul_le_mul_of_nonneg_left hw hn
  have hp := node_positive (θ:=pinned) (by norm_num) i j
  unfold nodeWeight at hp ⊢
  linarith only [hp,he]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABCap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def Gb (i : Fin 13) (j : Fin 48) := phaseCap (fun θ => g430 θ i j)
def Db (k : Fin 12) := phaseCap (fun θ => jump430 θ k)
def paddedWeight (i : Fin 13) (j : Fin 48) :=
  val430 (weight430 pinned i j)+1/10^110
def paddedCut (k : Fin 12) := val430 (source430 (seam pinned k))+1/10^110
def sumG7 := 1.00001*(∑ i, ∑ j, paddedWeight i j*Gb i j^2)+1/10^33
def sumD7 := 1.00001*(∑ k ∈ seamSet true, paddedCut k*Db k^2)+1/10^33

theorem weight7 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1.00001*paddedWeight i j := by
  have hh := (abs_le.mp (node_weight_error (θ:=pinned) (by norm_num) i j)).1
  refine (fine_weight ht i j).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [paddedWeight]
  linarith only [hh,eps430_tiny]

theorem cut7 (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    sourcePdf (seam θ k) ≤ 1.00001*paddedCut k := by
  have hc : |seam pinned k| ≤ 49.4 := by rw [seam,switch_zero];exact cut_radius _
  have hh := (abs_le.mp (phase_source (hc.trans (by norm_num)))).1
  have hd := fine_pdf hc (phase_switch_motion ht k.succ.castSucc)
  rw [paddedCut]
  unfold seam at *
  linarith only [hh,hd,eps430_tiny,sourcePdf_pos (phaseCut pinned k.succ.castSucc)]

theorem Gbound7 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48)
    (ha : PhaseDisk (fun t => meshG t i j)) :
    bodyTerm true true θ i j ≤ 1.00001*(paddedWeight i j*Gb i j^2) := by
  have hg : |meshG θ i j| ≤ Gb i j :=
    cap_valid (θ:=θ) (g:=fun t => meshG t i j) ha (w:=fun t => g430 t i j) (fun _ h => (phase_samples_verified h).1 i j) ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  have hp := (node_positive ht i j).le.trans (weight7 ht i j)
  rw [←mul_assoc]
  exact mul_le_mul (weight7 ht i j) hh (sq_nonneg _) hp

theorem Dbound7 (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12)
    (ha : PhaseDisk (fun t => costJump true t k)) :
    costTerm true true θ k ≤ 1.00001*(paddedCut k*Db k^2) := by
  have hg : |costJump true θ k| ≤ Db k :=
    cap_valid (θ:=θ) (g:=fun t => costJump true t k) ha (w:=fun t => jump430 t k) (fun _ h => (phase_samples_verified h).2.1 k) ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  have hp := (sourcePdf_pos _).le.trans (cut7 ht k)
  rw [←mul_assoc]
  exact mul_le_mul (cut7 ht k) hh (sq_nonneg _) hp

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABResiduals -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def force7 := solve7 (phaseSamples force430)
def paddedEndpoint := val430 (source430 (phaseCut pinned 13))+1/10^110
def codeSumD7 := 1.00001*((∑ k ∈ seamSet true, paddedCut k*Db k^2)+
  paddedEndpoint*amplitude7 force7^2)+1/10^33

theorem extra_square : sumD7 ≤ codeSumD7 := by
  have hc : |phaseCut pinned 13| ≤ 50 := by rw [switch_zero];exact (cut_radius _).trans (by norm_num)
  have hh := (abs_le.mp (phase_source hc)).1
  have hp : 0 ≤ paddedEndpoint := by
    rw [paddedEndpoint]
    linarith only [hh,eps430_tiny,sourcePdf_pos (phaseCut pinned 13)]
  unfold sumD7 codeSumD7
  linarith only [mul_nonneg hp (sq_nonneg (amplitude7 force7))]

theorem residuals_from_samples (ht : |θ-pinned| ≤ 0.000000035)
    (hG : ∀ i j, PhaseDisk (fun t => meshG t i j))
    (hD : ∀ k, PhaseDisk (fun t => costJump true t k))
    (hg : sumG7 < 1.767/10^30) (hd : codeSumD7 < 2.66/10^32) : phaseResiduals θ := by
  constructor
  · refine le_trans ?_ hg.le
    unfold totalBody sumG7
    simp only [Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => Gbound7 ht i j (hG i j)) le_rfl
  refine le_trans ?_ (extra_square.trans hd.le)
  unfold totalCostTerm sumD7
  rw [Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun k _ => Dbound7 ht k (hD k)) le_rfl

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def higher7 (p : Fin 7 → ℝ) := ∑ j : Fin 5, ((j.succ.succ.val:ℝ)*|p j.succ.succ|)
def testedRate := (force7 1-higher7 force7-1/10^16)/0.000000035

theorem first7 (p : Fin 7 → ℝ) : poly7 p 0 = p 0 := by
  rw [poly7,Fin.sum_univ_succ]
  simp

theorem second7 (p : Fin 7 → ℝ) (r : ℝ) :
    dpoly7 p r = p 1 + ∑ j : Fin 5, p j.succ.succ*((j.succ.succ.val:ℝ)*r^(j.succ.succ.val-1)) := by
  rw [dpoly7,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp

theorem slope7_bound (p : Fin 7 → ℝ) (hr : |r| ≤ 1) :
    p 1-higher7 p ≤ dpoly7 p r := by
  rw [second7]
  have hh : |∑ j : Fin 5, p j.succ.succ*((j.succ.succ.val:ℝ)*r^(j.succ.succ.val-1))| ≤ higher7 p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j.succ.succ.val),
      mul_comm _ |p j.succ.succ|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)) (abs_nonneg _)
  linarith only [(abs_le.mp hh).1]

theorem center_value (ha : |force7 0| < 1/10^22) : |force0 pinned| ≤ 2/10^21 := by
  have hh := exact_interpolation (phaseSamples force430) 3
  rw [show sample7 3 = 0 by norm_num [sample7,show (3:Fin 7).val=3 by rfl],first7] at hh
  change force7 0 = val430 (force430 (sweep (sample7 3))) at hh
  rw [show sweep (sample7 3) = pinned by norm_num [sweep,sample7,show (3:Fin 7).val=3 by rfl]] at hh
  rw [hh] at ha
  have hb := (phase_samples_verified (θ:=pinned) (by norm_num)).2.2
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,abs_sub_abs_le_abs_sub (force0 pinned) (val430 (force430 pinned))]

theorem force_slope (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (hr : |r| ≤ 1) :
    |deriv (fun x => f (sweep x)) r-dpoly7 force7 r| ≤ 2/10^17 := by
  obtain ⟨F,hh⟩ := hd
  have hy : sampleError7 (centerRow f) (phaseSamples force430) (2/10^21) := by
    intro j
    simp only [phaseSamples,sweep_center]
    have ht := sweep_range (sample_radius j)
    exact (abs_sub_le _ (force0 (sweep (sample7 j))) _).trans
      ((add_le_add (phase_samples_verified ht).2.2.le (he _ ht)).trans (by norm_num))
  have hs := derivative_control (solved_coeff hh hy) hr
  rw [abs_sub_comm] at hs
  have ht := fine_deriv_tail hh hr
  rw [sweep_center] at ht
  exact (abs_sub_le _ (dpoly7 (coef7 F) r) _).trans ((add_le_add ht.le hs).trans (by norm_num))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABCertificates -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def forceTest : Prop := |force7 0| < 1/10^22 ∧ 2.09e-7 < testedRate
def residualTest : Prop := sumG7 < 1.767/10^30 ∧ codeSumD7 < 2.66/10^32

theorem rate_comparison (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (ht : |θ-pinned| ≤ 0.000000035) (hs : 2.09e-7 < testedRate)
    (hv : |deriv (fun x => f (sweep x)) (unscale θ)-
      (deriv (deriv phaseCost) θ)*0.000000035| ≤ 1/10^30) :
    2.09e-7 ≤ deriv (deriv phaseCost) θ := by
  have hr := (sweep_back ht).1
  have hf := force_slope hd he hr
  have hl := slope7_bound force7 hr
  rw [testedRate,lt_div_iff₀ (by norm_num : (0:ℝ)<0.000000035)] at hs
  linarith only [(abs_le.mp hv).2,(abs_le.mp hf).1,hl,hs]

theorem curvature_from_samples (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (hm : ∀ θ, |θ-pinned| ≤ 0.000000035 →
      DifferentiableAt ℝ phaseCost θ ∧ DifferentiableAt ℝ (deriv phaseCost) θ ∧
      |deriv (fun x => f (sweep x)) (unscale θ)-
      (deriv (deriv phaseCost) θ)*0.000000035| ≤ 1/10^30)
    (hj : deriv phaseCost pinned = force0 pinned) (hs : forceTest) :
    phaseCurvature ∧ |deriv phaseCost pinned| ≤ 2e-21 := by
  refine ⟨?_,?_⟩
  · intro θ ht
    obtain ⟨h₁,h₂,hv⟩ := hm θ ht
    exact ⟨h₁,h₂,rate_comparison hd he ht hs.2 hv⟩
  rw [hj]
  exact (center_value hs.1).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end
