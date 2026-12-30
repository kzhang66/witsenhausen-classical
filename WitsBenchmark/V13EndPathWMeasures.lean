/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathWResponse

public import WitsBenchmark.V13EndPathWEnvelope
public import WitsBenchmark.V13EndPathKSecond




/- Source module: V13EndPathWFit -/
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


theorem series_cont (θ : ℝ) (i : Fin 13) : Continuous (cellSeries θ i) :=
  continuous_iff_continuousAt.mpr (fun z => (slope_derivative θ i z).continuousAt)

theorem mass_cont (θ y : ℝ) (i : Fin 13) : Continuous (rowMass θ y i) := by
  have hh := series_cont θ i
  unfold rowMass gauss sourceW sourceShape pointW
  fun_prop

theorem row_positive (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) (i : Fin 13) (t : ℝ) :
    0 < rowMass θ y i t := by
  have hp : 0 < spanW (phaseCut θ) i := width_pos ht i
  have hc := norm_pos
  unfold rowMass gauss sourceW sourceShape
  positivity

theorem density_positive (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    0 < density0 θ y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (mass_cont θ y i).continuousOn
    (fun x _ => (row_positive ht y i x).le) ⟨0,by norm_num,row_positive ht y i 0⟩

theorem series_range (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (hx : |x| ≤ 1) :
    |cellSeries θ i x| ≤ 45 := by
  rw [←from_cell ht]
  exact (original_geometry ht (phase_point ht i hx)).2.1.1.le.trans (by norm_num)

theorem fitted_range (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) : |fitted0 θ y| ≤ 45 := by
  rw [fitted0,abs_div,abs_of_pos (density_positive ht y),div_le_iff₀ (density_positive ht y),
    moment0,density0,Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => referenceW (fun t => rowMass θ y i t*cellSeries θ i t))) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := mass_cont θ y i
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num)
      ((hc.mul (series_cont θ i)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_)
  intro t ht'
  rw [abs_mul,abs_of_pos (row_positive ht y i t),mul_comm]
  exact mul_le_mul_of_nonneg_right (series_range ht i (abs_le.mpr ht')) (row_positive ht y i t).le

theorem moment_vanish (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    ∑ i, referenceW (momentDiff θ y (fitted0 θ y) i) = 0 := by
  have hp := (density_positive ht y).ne'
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

/- Source module: V13EndPathWHolomorphic -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def primeFactor (force : Bool) (e t : ℂ) :=
  if force then 1+e*t-e^2/2 else 2*e
def primeIntegrand (force : Bool) (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  (primeFactor force (z-h y) (y-z)+integrandFactor force (z-h y) (y-z)*(y-z))*complexPhi (y-z)

theorem prime_identity (force : Bool) (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun a => integrandC force h a y) (primeIntegrand force h z y) z := by
  have he := (hasDerivAt_id' z).sub_const (h y:ℂ)
  have ht := (hasDerivAt_id' z).const_sub (y:ℂ)
  have hp : HasDerivAt (fun a => complexPhi (y-a)) ((y-z)*complexPhi (y-z)) z := by
    unfold complexPhi
    convert (((((ht.pow 2).div_const (2:ℂ)).neg).cexp).const_mul (unitFactor:ℂ)) using 1
    norm_num
    ring
  have hf : HasDerivAt (fun a => integrandFactor force (a-h y) (y-a))
      (primeFactor force (z-h y) (y-z)) z := by
    cases force
    · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_pow 2) (Eq.symm ?_)
      simp [primeFactor]
    · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_mul ((((he.fun_mul ht).div_const 2).const_add 1))) (Eq.symm ?_)
      simp [primeFactor]
      ring
  refine HasDerivAt.congr_deriv (hf.mul hp) (Eq.symm ?_)
  rw [primeIntegrand]
  ring

def algCap (r s : ℝ) := r*(1+r*s/2)+r^2
def totalCap (r s : ℝ) := algCap r s+(1+r*s+r^2/2+2*r)+algCap r s*s
def circleCap (R y : ℝ) :=
  tail R y*(Real.exp (R^2/2)*totalCap (R+45) (|y|+R))

theorem circleCap_int (R : ℝ) : Integrable (circleCap R) := by
  let a := Growth.con (R+45)
  let b := Growth.id.abs.add (Growth.con R)
  have hc := (a.mul ((Growth.con 1).add ((a.mul b).mul (Growth.con (1/2))))).add a.sq
  have hh := (((Growth.con 1).add (a.mul b)).add (a.sq.mul (Growth.con (1/2)))).add
    ((Growth.con 2).mul a)
  have hp := (Growth.con (Real.exp (R^2/2))).mul ((hc.add hh).add (hc.mul b))
  simpa only [circleCap,totalCap,algCap,div_eq_mul_inv,one_mul] using! tail_times_growth R hp

theorem bound_prime {e t : ℂ} {r s : ℝ} (force : Bool) (he : ‖e‖ ≤ r) (ht : ‖t‖ ≤ s) :
    ‖primeFactor force e t‖ ≤ 1+r*s+r^2/2+2*r := by
  have hr := (norm_nonneg e).trans he
  have hs := (norm_nonneg t).trans ht
  cases force
  · rw [primeFactor,if_neg (by decide),norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [primeFactor,if_pos rfl]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
    rw [norm_one,norm_mul,norm_div,norm_pow,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    linarith [mul_le_mul he ht (norm_nonneg _) hr,pow_le_pow_left₀ (norm_nonneg _) he 2]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWDominate -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem local_cap (force : Bool) (hh : |h y| ≤ 45) (hz : ‖z‖ ≤ R) :
    ‖integrandC force h z y‖ ≤ circleCap R y ∧
    ‖primeIntegrand force h z y‖ ≤ circleCap R y := by
  have hr := (norm_nonneg z).trans hz
  have hh' : ‖(h y:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := (norm_sub_le _ _).trans (add_le_add hz hh')
  have ht : ‖(y:ℂ)-z‖ ≤ |y|+R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (le_refl _) hz
  have ha : ‖integrandFactor force (z-h y) (y-z)‖ ≤ algCap (R+45) (|y|+R) :=
    factor_estimate force he ht
  have hb := bound_prime force he ht
  have hd : 0 ≤ algCap (R+45) (|y|+R) := (norm_nonneg _).trans ha
  have hm := mul_le_mul ha ht (norm_nonneg _) hd
  have hp : ‖complexPhi (y-z)‖ ≤ tail R y*Real.exp (R^2/2) := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    have hw := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2
    rw [sq_abs] at hw
    have hs := tail_le ((Complex.abs_re_le_norm z).trans hz) y
    exact mul_le_mul hs (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le ((bell_positive _).le.trans hs)
  have hu : 0 ≤ totalCap (R+45) (|y|+R) := by unfold totalCap;positivity
  rw [integrandC,primeIntegrand,norm_mul,norm_mul,circleCap,←mul_assoc,mul_comm (tail R y*_)]
  constructor
  · refine mul_le_mul (ha.trans ?_) hp (norm_nonneg _) hu
    unfold totalCap
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply mul_le_mul _ hp (norm_nonneg _) hu
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    unfold totalCap
    linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWComplexRows -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem sharp_factor {e t : ℂ} (force : Bool) (he : ‖e‖ ≤ 92)
    (ht : ‖t‖ ≤ |x|+1.8) :
    ‖integrandFactor force e t‖*5.2 ≤ 60000+x^2*20000 := by
  have hw : |x| ≤ (1+x^2)/2 := by
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  cases force
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg e) he 2,sq_nonneg x]
  · rw [integrandFactor,if_pos rfl,norm_mul]
    have ha := mul_le_mul he (norm_add_le (1:ℂ) (e*t/2)) (norm_nonneg _) (by norm_num)
    rw [norm_one,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at ha
    linarith [mul_le_mul he ht (norm_nonneg _) (by norm_num),sq_nonneg x]

theorem sharp_integrand (force : Bool) (hh : |h y| ≤ 45)
    (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.8) :
    ‖integrandC force h z y‖ ≤ polyMajor z.re y := by
  have he : ‖z-(h y:ℂ)‖ ≤ 92 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  have ht := (displacement_complex (z:=z) y).trans (add_le_add (le_refl _) hi)
  have hb := sharp_factor force he ht
  have hp : 0 < gauss (y-z.re) := bell_positive _
  have hc : ‖complexPhi (y-z)‖ ≤ gauss (y-z.re)*5.2 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (envelope_scale hi).le hp.le
  rw [integrandC,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  exact (show _ ≤ _ from by
    unfold polyMajor
    linarith only [mul_le_mul_of_nonneg_left hb hp.le])

theorem response_range (force : Bool) (hh : ∀ y, |h y| ≤ 45)
    (hw : ‖w‖ ≤ 66) (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.8) :
    ‖responseC force h w z‖ < 10^5 := by
  have ha := (norm_integral_le_of_norm_le (major_integral z.re).1
    (.of_forall fun y => sharp_integrand force (hh y) hz hi)).trans_eq (major_integral z.re).2
  have hd : ‖z-w‖ ≤ 113 := (norm_sub_le _ _).trans ((add_le_add hz hw).trans (by norm_num))
  have hu : ‖if force then z-w else (z-w)^2‖ ≤ 113^2 := by
    split
    · exact hd.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hd _
  rw [responseC]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith

theorem complex_coordinate (ht : |θ-pinned| ≤ 0.000000035)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) : ‖complexNode (phaseCut θ) i z‖ ≤ 66 := by
  have hc (k) : |phaseCut θ k| ≤ 50 := by
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (cutRef k)).trans (cut_drift ht k),cut_radius k]
  have hp : 0 < spanW (phaseCut θ) i := width_pos ht i
  have hl : spanW (phaseCut θ) i < 9.04 := (lengths ht i).2
  rw [complexNode]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < spanW (phaseCut θ) i/2),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right hl.le (by norm_num : (0:ℝ)≤2))
    hz (norm_nonneg _) (by norm_num)
  linarith [(abs_add_le _ _).trans (add_le_add (hc i.succ) (hc i.castSucc))]

theorem complex_row_limit (ht : |θ-pinned| ≤ 0.000000035) (hh : ∀ y, |h y| ≤ 45)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) (force : Bool) :
    ‖responseC force h (complexNode (phaseCut θ) i z) (signalDisk i θ z)‖ < 10^5 :=
  response_range force hh (complex_coordinate ht hz i) (disk_signal ht hz i).1 (disk_signal ht hz i).2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWDifferentiable -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem analytic_response (force : Bool) (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45) :
    Differentiable ℂ (fun w => ∫ y, integrandC force h w y) := by
  intro z
  let R := ‖z‖+1
  have hi (a : ℂ) : AEStronglyMeasurable (integrandC force h a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold integrandC
    cases force <;> simp only [integrandFactor,complexPhi,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  have hd (a : ℂ) : AEStronglyMeasurable (primeIntegrand force h a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold primeIntegrand
    cases force <;> simp only [integrandFactor,primeFactor,complexPhi,
      Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hz : ‖z‖ ≤ R := by unfold R;linarith
  have he (v : ℂ) (hv : v ∈ Metric.ball z 1) : ‖v‖ ≤ R := by
    rw [Metric.mem_ball,dist_eq_norm] at hv
    have hw := norm_add_le (v-z) z
    rw [sub_add_cancel] at hw
    unfold R;linarith
  have hc := circleCap_int R
  have ha := hc.mono' (hi z) (ae_of_all _ fun y => (local_cap force (hh y) hz).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=integrandC force h) (F':=primeIntegrand force h) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall hi) ha (hd z)
    (ae_of_all _ fun y v hv => (local_cap force (hh y) (he v hv)).2) hc
    (ae_of_all _ fun y v _ => prime_identity force h v y)).2.differentiableAt

def functionRow (force : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (z : ℂ) :=
  responseC force h (complexNode (phaseCut θ) i z) (signalDisk i θ z)

theorem function_row_diff (force : Bool) (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (θ : ℝ) (i : Fin 13) :
    Differentiable ℂ (functionRow force h θ i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  have hn : Differentiable ℂ (complexNode (phaseCut θ) i) := by
    unfold complexNode;fun_prop
  unfold functionRow responseC
  apply Differentiable.add
  · cases force <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  · exact (analytic_response force hm hh).comp hs

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWMeasures -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem measurable_reference {g : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) :
    Measurable (fun y => referenceW (g y)) := by
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact hc.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_fit (θ : ℝ) : Measurable (fitted0 θ) := by
  have hr (i : Fin 13) : Continuous (Function.uncurry (fun y => rowMass θ y i)) := by
    have hc := series_cont θ i
    unfold Function.uncurry rowMass sourceW pointW sourceShape gauss
    fun_prop
  unfold fitted0 density0 moment0
  apply Measurable.div
  · refine Finset.measurable_sum _ fun i _ => measurable_reference ?_
    exact (hr i).mul ((series_cont θ i).comp continuous_snd)
  · exact Finset.measurable_sum _ fun i _ => measurable_reference (hr i)

theorem measurable_grid (θ : ℝ) : Measurable (gridFit θ) := by
  unfold gridFit gridDensity singleDensity gauss
  fun_prop

theorem response_real (h : ℝ → ℝ) (x u : ℝ) :
    responseC true h x u = ((rowSlope 0.04 h x u:ℝ):ℂ) ∧
    responseC false h x u = ((rowPrice 0.04 h x u:ℝ):ℂ) := by
  have he (y : ℝ) : integrandC true h u y =
      (((u-h y)*(1+(u-h y)*(y-u)/2)*gauss (y-u):ℝ):ℂ) := by
    rw [integrandC,integrandFactor,if_pos rfl,←Complex.ofReal_sub y u,real_phi]
    push_cast;rfl
  have hp (y : ℝ) : integrandC false h u y = (((u-h y)^2*gauss (y-u):ℝ):ℂ) := by
    rw [integrandC,integrandFactor,if_neg (by decide),←Complex.ofReal_sub y u,real_phi]
    push_cast;rfl
  have him (g : ℝ → ℝ) : (∫ y, (g y:ℂ)) = ((∫ y, g y : ℝ):ℂ) := integral_ofReal
  unfold responseC
  simp only [he,hp,him,rowSlope,rowPrice,Bool.false_eq_true,if_false,if_true]
  norm_num

def rowG (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rowSlope 0.04 h (pointW (phaseCut θ) i x) (cellSeries θ i x)

theorem real_G (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :
    functionRow true h θ i x = ((rowG h θ i x:ℝ):ℂ) := by
  have he : complexNode (phaseCut θ) i x = ((pointW (phaseCut θ) i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [functionRow,profile_extension,he]
  exact (response_real h _ _).1

end Wits.Gaussian.V13.FixedPath
end
end
