/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathKOutside_M
public import WitsBenchmark.V14PhaseEllipseTail
public import WitsBenchmark.V13EndPathWGrid
public import WitsBenchmark.V13EndPathZEntireWidth
public import WitsBenchmark.V13EndPathZProfileBounds
public import WitsBenchmark.V13EndPathZQuadrature
public import WitsBenchmark.V14PhaseEllipseRowsAnalytic
public import WitsBenchmark.V13EndPathWGaussian_M
public import WitsBenchmark.V13EndPathZDerivative

public import WitsBenchmark.V13EndPathABBand


public import WitsBenchmark.V14PhaseMovedNodes
public import WitsBenchmark.V13EndPathYSeamMap




public import WitsBenchmark.V13EndPathWEnvelope


public import WitsBenchmark.V13EndPathKSecond
public import WitsBenchmark.V13EndPathZRealRule



public import WitsBenchmark.V13EndPathYWeighted

public import WitsBenchmark.V13EndPathABCertificates

public import WitsBenchmark.V13EndPathWResponse

public import WitsBenchmark.V13EndPathXFamily
public import WitsBenchmark.V13EndPathYFrobenius

public import WitsBenchmark.V13EndPathYComparison_T


/- Source module: V14PhaseEllipseRule -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def discrepancy (x w : Fin 48 → ℝ) (f : ℝ → ℝ) :=
  (∑ j, w j*f (x j)) - ∫ z in (-1:ℝ)..1, f z

structure Rule (x w : Fin 48 → ℝ) : Prop where
  positions : ∀ j, |x j| ≤ 1
  total : ∑ j, |w j| ≤ 2.01
  moments : ∀ k : ℕ, k < 96 → |discrepancy x w (fun z => z^k)| < 1/10^76

variable {x w : Fin 48 → ℝ}

theorem linear_comb (a : ℕ → ℝ) (N : ℕ)
    {f : ℕ → ℝ → ℝ} (hc : ∀ k, Continuous (f k)) :
    discrepancy x w (fun z => ∑ k ∈ Finset.range N, a k * f k z) =
      ∑ k ∈ Finset.range N, a k * discrepancy x w (f k) := by
  have hi (k) (_ : k ∈ Finset.range N) :
      IntervalIntegrable (fun z => a k*f k z) volume (-1:ℝ) 1 :=
    (continuous_const.mul (hc k)).intervalIntegrable _ _
  unfold discrepancy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,intervalIntegral.integral_finsetSum hi,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub,intervalIntegral.integral_const_mul,Finset.mul_sum]
  simp only [mul_left_comm _ (a k)]

theorem basis_error (h : Rule x w) {n : ℕ} (hn : n < 96) :
    |discrepancy x w (cheb n)| ≤ growth^n*(1/10^76) := by
  obtain ⟨a,ha,hb⟩ := monomials n
  rw [funext ha,linear_comb a (n+1) (f:=fun k z => z^k) (fun k => by fun_prop)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.moments k (by
    have := Finset.mem_range.mp hk
    omega)).le (abs_nonneg _)

theorem discrepancy_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    (hg : IntervalIntegrable g volume (-1:ℝ) 1) :
    discrepancy x w (fun z => f z - g z) = discrepancy x w f - discrepancy x w g := by
  unfold discrepancy
  simp only [mul_sub,Finset.sum_sub_distrib,intervalIntegral.integral_sub hf hg]
  ring

theorem discrepancy_abs (h : Rule x w) {f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ z, |z| ≤ 1 → |f z| ≤ b) :
    |discrepancy x w f| ≤ 4.01*b := by
  have hb := (abs_nonneg (f 0)).trans (hf 0 (by norm_num))
  have hi : |∫ z in (-1:ℝ)..1, f z| ≤ b*2 := by
    rw [←Real.norm_eq_abs,show (2:ℝ) = |(1:ℝ) - -1| by norm_num]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro z hz
    rw [Real.norm_eq_abs]
    refine hf z ?_
    rw [abs_le,←Set.mem_Icc,←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact uIoc_subset_uIcc hz
  have hs : |∑ j, w j*f (x j)| ≤ 2.01*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total hb)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (h.positions j)) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [hi,hs])

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseError -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {x w : Fin 48 → ℝ} {F : ℂ → ℂ} {B : ℝ}

def realPolynomial (F : ℂ → ℂ) (N : ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range N, (coef F k).re * cheb k z

theorem poly_re (F : ℂ → ℂ) (N : ℕ) (z : ℝ) :
    (approx F N z).re = realPolynomial F N z := by
  simp only [approx,realPolynomial,Complex.re_sum,realT,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem polynomial_error (h : Rule x w) (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B)
    (hB : 0 < B) : |discrepancy x w (realPolynomial F 96)| ≤ 4*B/10^76 := by
  have he : discrepancy x w (realPolynomial F 96) =
      ∑ k ∈ Finset.range 96, (coef F k).re * discrepancy x w (cheb k) :=
    linear_comb _ _ cheb_cont
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hg : 0 < growth := lt_of_lt_of_le zero_lt_one growth_bounds.1
  have hr : growth*(6:ℝ)⁻¹ < 1 := by linarith only [growth_bounds.2]
  have hs : ∑ k ∈ Finset.range 96, (growth*(6:ℝ)⁻¹)^k ≤ 2 := by
    refine (geometric_sum (by positivity) hr 96).trans ?_
    rw [←one_div,div_le_iff₀ (by linarith only [hr] : 0 < 1-growth*(6:ℝ)⁻¹)]
    linarith only [growth_bounds.2]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*B/10^76 by positivity)).trans (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  refine (mul_le_mul ((Complex.abs_re_le_norm _).trans (coef_bound hb k))
    (basis_error h (Finset.mem_range.mp hk)) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem rule_error (h : Rule x w)
    (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B) :
    |discrepancy x w (fun z => (F z).re)| < B/10^73 := by
  let f := fun z : ℝ => (F z).re
  let p := realPolynomial F 96
  have hi : IntervalIntegrable f volume (-1:ℝ) 1 := by
    have hc := hf.continuousOn.comp (Complex.continuous_ofReal.continuousOn
      (s:=uIcc (-1:ℝ) 1)) (by
        intro y hy
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
        rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
        exact (abs_le.mpr hy).trans (by norm_num))
    exact (Complex.continuous_re.comp_continuousOn hc).intervalIntegrable
  have hp : IntervalIntegrable p volume (-1:ℝ) 1 := by
    have hc : Continuous p := continuous_finsetSum _ fun k _ =>
      continuous_const.mul (cheb_cont k)
    exact hc.intervalIntegrable _ _
  have he (z : ℝ) (hz : |z| ≤ 1) : |f z - p z| ≤ 9*B*((6:ℝ)⁻¹)^96 := by
    unfold f p
    rw [←poly_re,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (ellipse_tail hf hb hB hz _)
  have hr := discrepancy_abs (f:=fun z => f z-p z) h he
  rw [discrepancy_sub hi hp] at hr
  have hm : |discrepancy x w p| ≤ 4*B/10^76 := polynomial_error h hb hB
  change |discrepancy x w f| < B/10^73
  have ht : |discrepancy x w f| ≤ |discrepancy x w f-discrepancy x w p| +
      |discrepancy x w p| := by
    simpa only [sub_add_cancel] using
      abs_add_le (discrepancy x w f-discrepancy x w p) (discrepancy x w p)
  linarith only [ht,hr,hm,hB]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseMoved -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
namespace Ellipse

theorem rule_checked : Rule ruleNode ruleCoeff :=
  ⟨fun j => (nodes_checked j).2.le,weights_norm,rule_moments⟩

/-- V14, line 7192. Source integrands are analytic through the ellipse.
Only the boundary of the parameter-six ellipse needs a size bound. -/
theorem moved_quadrature {F : ℂ → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B) :
    |discreteW (fun z => (F z).re) - referenceW (fun z => (F z).re)| < B/10^73 :=
  rule_error rule_checked hf hb hB

def localCoordinate (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  back (phaseCut θ i.castSucc) (phaseCut θ i.succ) (complexNode (displaced θ v) i z)

def signal (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  signalDisk i θ (localCoordinate θ v i z) + (lifted v i:ℂ)

variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem real_signal (i : Fin 13) (x : ℝ) :
    signal θ v i x = (raised θ v i (pointW (displaced θ v) i x):ℂ) := by
  have h : localCoordinate θ v i x =
      (localZ θ i (pointW (displaced θ v) i x):ℂ) := by
    unfold localCoordinate back localZ phaseLength complexNode pointW
    push_cast
    rfl
  rw [signal,h,profile_extension,raised,realSignal,Complex.ofReal_add]

theorem mapped_span (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) : spanW (displaced θ v) i < 9.044 := by
  have hl := (lengths ht i).2
  unfold phaseLength at hl
  unfold spanW displaced
  linarith only [hl,(abs_le.mp (hv i.castSucc)).1,(abs_le.mp (hv i.succ)).2]

theorem mapped_geometry (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (t : ℝ) :
    ‖localCoordinate θ v i (jouk (circle6 t))‖ < 3.10 ∧
    ‖signal θ v i (jouk (circle6 t))-(phaseCenter θ i:ℂ)‖ < 1.81 ∧
    |(complexNode (displaced θ v) i (jouk (circle6 t))).im| < 13.3 ∧
    displaced θ v i.castSucc - 9.5 <
      (complexNode (displaced θ v) i (jouk (circle6 t))).re ∧
    (complexNode (displaced θ v) i (jouk (circle6 t))).re <
      displaced θ v i.succ + 9.5 := by
  have hz : ‖localCoordinate θ v i (jouk (circle6 t))‖ < 3.10 :=
    back_radius (a:=phaseCut θ i.castSucc) (b:=phaseCut θ i.succ) (lengths ht i).1
      (hv i.castSucc) (hv i.succ) t
  refine ⟨hz,?_,affine_bounds (proper_interval ht hv i) (mapped_span ht hv i) t⟩
  have hh := (analytic_cell (disk_real (ht.trans (by norm_num))) (hz.le.trans (by norm_num)) i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ (localCoordinate θ v i (jouk (circle6 t)))-(phaseCenter θ i:ℂ)‖ < 1.8 at hh
  rw [signal,add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hh,lift_size hv i]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def sourceIntegral (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (f : ℝ → ℝ) :=
  ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, sourcePdf x * f (raised θ v i x)

def sourceDensity (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) :=
  sourceIntegral θ v i (fun u => gauss (y-u))

def complexLikelihood (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (z : ℂ) :=
  complexSource (displaced θ v) i z * complexPhi ((y:ℂ)-signal θ v i z)

theorem cut_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (k : Fin 14) : |displaced θ v k| ≤ 50 := by
  have hh := (abs_add_le (displaced θ v k-cutRef k) (cutRef k)).trans
    (add_le_add (cut_displacement ht hv k) (cut_radius k))
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num)

theorem moved_width (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) : 6.57 < spanW (displaced θ v) i := by
  have hh := (lengths ht i).1
  unfold phaseLength at hh
  unfold spanW displaced
  linarith only [hh,(abs_le.mp (hv i.castSucc)).2,(abs_le.mp (hv i.succ)).1]

theorem signal_diff (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    Differentiable ℂ (signal θ v i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  unfold signal localCoordinate back complexNode
  fun_prop

theorem likelihood_diff (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) :
    Differentiable ℂ (complexLikelihood θ v i y) := by
  have hs := signal_diff θ v i
  unfold complexLikelihood complexSource complexNode complexPhi
  fun_prop

theorem source_modulus (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (z : ℂ) :
    ‖complexSource (displaced θ v) i z‖ =
    spanW (displaced θ v) i/2 * sourceEnvelope (complexNode (displaced θ v) i z) := by
  have hp : 0 < spanW (displaced θ v) i := lt_trans (by norm_num) (moved_width ht hv i)
  have := norm_pos
  rw [complexSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp,sourceEnvelope,mul_assoc]
  rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two,Complex.mul_re]
  simp only [pow_two]

theorem kernel_modulus (y : ℝ) (U : ℂ) :
    ‖complexPhi ((y:ℂ)-U)‖ = kernelEnvelope y U := by
  simp only [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_sub,neg_sq,kernelEnvelope]

/-- V14, lines 7194–7197. The likelihood and moved source Jacobian are
compared with the density of the same individual cell. -/
theorem relative_likelihood (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hy : |y-phaseCenter θ i| ≤ 29) (t : ℝ) :
    ‖complexLikelihood θ v i y (jouk (circle6 t))‖ <
      Real.exp 88 * sourceDensity θ v i y := by
  obtain ⟨_,hu,hi,h₁,h₂⟩ := mapped_geometry ht hv i t
  have h₃ := moved_width ht hv i
  have h₄ := mapped_span ht hv i
  unfold spanW at h₃ h₄
  rw [complexLikelihood,norm_mul,source_modulus ht hv,kernel_modulus]
  exact integrated_compare (real_continuous θ v i)
    (abs_le.mp (cut_bound ht hv i.castSucc)).1 (abs_le.mp (cut_bound ht hv i.succ)).2
    (by linarith only [h₃]) (by linarith only [h₄]) ⟨h₁.le,h₂.le⟩ hi.le hy hu.le
    (fun _ hx => (raised_band ht hv hx).2.le)

theorem moved_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (f : ℝ → ℝ) :
    sourceIntegral θ v i f = referenceW (fun t =>
      sourceW (displaced θ v) i t * f (raised θ v i (pointW (displaced θ v) i t))) := by
  let a := spanW (displaced θ v) i / 2
  let b := (displaced θ v i.succ+displaced θ v i.castSucc)/2
  let g := fun x => sourcePdf x*f (raised θ v i x)
  have hp : 0 < spanW (displaced θ v) i := lt_trans (by norm_num) (moved_width ht hv i)
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = displaced θ v i.castSucc := by unfold a b spanW;ring
  have h₂ : a*1+b = displaced θ v i.succ := by unfold a b spanW;ring
  have he : (∫ t in (-1:ℝ)..1, a*g (a*t+b)) =
      ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, g x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add g hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf _ * f _) = (a*sourcePdf _)*f _
  rw [mul_assoc]
  rfl

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseEstimate_M -/
@[expose] public section

/-! ### V14PhaseEllipseEstimate -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def filtered (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (g : ℝ → ℝ) :=
  sourceIntegral θ v i (fun u => gauss (y-u)*g u)

def meshFiltered (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (g : ℝ → ℝ) :=
  ∑ j, moveM θ v (i,j)*(gauss (y-moveU θ v (i,j))*g (moveU θ v (i,j)))

theorem real_source (w : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    complexSource w i x = (sourceW w i x:ℂ) := by
  have hh : complexNode w i x = ((pointW w i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [complexSource,hh,sourceW,sourceShape,←mul_assoc]
  push_cast
  rfl

theorem exact_real_likelihood {G : ℂ → ℂ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, G x = (g x:ℂ)) (x : ℝ) :
    (complexLikelihood θ v i y x*G (signal θ v i x)).re =
      sourceW (displaced θ v) i x *
        (gauss (y-raised θ v i (pointW (displaced θ v) i x)) *
        g (raised θ v i (pointW (displaced θ v) i x))) := by
  rw [complexLikelihood,real_signal,real_source,hg,←Complex.ofReal_sub,real_phi,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]

theorem relative_size :
    Real.exp 88 / 10^73 < 2/10^35 := by
  have he : Real.exp 88 ≤ (2.719:ℝ)^88 := by
    rw [show (88:ℝ) = (88:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) 88
  exact (div_le_div_of_nonneg_right he (by norm_num)).trans_lt (by norm_num)

theorem close_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y-phaseCenter θ i| ≤ 29) {G : ℂ → ℂ} {g : ℝ → ℝ}
    (hG : Differentiable ℂ G) (hg : ∀ x : ℝ, G x = (g x:ℂ))
    (hL : 0 < L) (hb : ∀ t, ‖G (signal θ v i (jouk (circle6 t)))‖ ≤ L) :
    |meshFiltered θ v i y g - filtered θ v i y g| <
      (2/10^35)*L*sourceDensity θ v i y := by
  let F := fun z => complexLikelihood θ v i y z * G (signal θ v i z)
  have hF : Differentiable ℂ F :=
    (likelihood_diff _ _ _ _).mul (hG.comp (signal_diff _ _ _))
  have hq (t : ℝ) : ‖F (jouk (circle6 t))‖ ≤
      Real.exp 88 * sourceDensity θ v i y * L := by
    have hh := relative_likelihood ht hv hy t
    unfold F
    rw [norm_mul]
    exact mul_le_mul hh.le (hb t) (norm_nonneg _) ((norm_nonneg _).trans hh.le)
  have hp : 0 < Real.exp 88 * sourceDensity θ v i y :=
    lt_of_le_of_lt (norm_nonneg _) (relative_likelihood ht hv hy 0)
  have hd : 0 < sourceDensity θ v i y :=
    pos_of_mul_pos_right hp (Real.exp_pos _).le
  have hh := moved_quadrature hF.differentiableOn hq (mul_pos hp hL)
  simp only [F,exact_real_likelihood hg] at hh
  rw [filtered,moved_change ht hv]
  have he : meshFiltered θ v i y g = discreteW (fun x =>
      sourceW (displaced θ v) i x *
        (gauss (y-raised θ v i (pointW (displaced θ v) i x)) *
        g (raised θ v i (pointW (displaced θ v) i x)))) := by
    simp only [meshFiltered,discreteW,moveM,moveU,moveX,mul_assoc]
  rw [he]
  refine hh.trans ?_
  have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right relative_size hL) hd
  linarith only [hm]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseFloor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ x y u : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem witness_cell (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    ∃ i : Fin 13, ∀ x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ),
      |y-raised θ v i x| ≤ 13 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hu⟩ := moved_resolution ht hv hc
    have h₁ := (original_geometry ht (still_inside ht hv i j)).2.2.2.1
    have h₂ : |moveU θ v (i,j)-phaseCenter θ i| < 0.20 := by
      change |realSignal θ i (moveX θ v i j)+lifted v i-phaseCenter θ i| < 0.20
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans_lt (by linarith only [h₁,lift_size hv i])
    refine ⟨i,fun x hx => ?_⟩
    have h₃ := (raised_band ht hv hx).2
    rw [abs_sub_comm] at h₃
    refine (abs_sub_le _ (phaseCenter θ i) _).trans ?_
    linarith only [hu,h₂,h₃,abs_sub_le y (moveU θ v (i,j)) (phaseCenter θ i)]
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  rcases lt_abs.mp hc with ha|ha
  · refine ⟨12,fun x hx => ?_⟩
    have hb := (displaced_geometry ht hv hx).2
    rw [abs_le]
    constructor <;> linarith only [ha,hr,hb.2.2 rfl,(abs_lt.mp hb.1).2]
  refine ⟨0,fun x hx => ?_⟩
  have hb := (displaced_geometry ht hv hx).2
  rw [abs_le]
  constructor <;> linarith only [ha,hl,hb.2.1 rfl,(abs_lt.mp hb.1).1]

theorem point_floor (hx : |x| ≤ 50) (hu : |y-u| ≤ 13) :
    10*Real.exp (-181) < sourcePdf x*gauss (y-u) := by
  have h₁ : -(50:ℝ) ≤ -(x^2/50) := by
    nlinarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have h₂ : -(85:ℝ) ≤ -((y-u)^2/2) := by
    nlinarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have he : 10 < unitFactor/5*unitFactor*Real.exp 46 := by
    have hg : (2.718:ℝ)^46 ≤ Real.exp 46 := by simpa using exp_lower_nat 46
    have hh : 0.03 ≤ unitFactor/5 * unitFactor := by nlinarith only [normal_hull.1]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul hh hg (by positivity)
      (by linarith only [hh]))
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [sourcePdf,sourceShape,gauss,mul_assoc (_ / 5 * _),←Real.exp_add,mul_mul_mul_comm
    (unitFactor/5) (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h₁,h₂])) (by have := norm_pos; positivity)

def density (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) := ∑ i, sourceDensity θ v i y

theorem density_nonneg (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) : 0 ≤ sourceDensity θ v i y := by
  exact intervalIntegral.integral_nonneg (proper_interval ht hv i).le fun x _ =>
    (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le

theorem continuous_floor (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) : Real.exp (-182) < density θ v y := by
  obtain ⟨i,hi⟩ := witness_cell ht hv hy
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun i => sourceDensity θ v i y)
    (fun j _ => density_nonneg ht hv _ j) (Finset.mem_univ i))
  let a := displaced θ v i.castSucc
  let b := displaced θ v i.succ
  let f := fun x => sourcePdf x*gauss (y-raised θ v i x)
  have hf : Continuous f := by
    have := real_continuous θ v i
    unfold f sourcePdf sourceShape gauss
    fun_prop
  have hp (x) : 0 ≤ f x := (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le
  have hr : a+0.1 ≤ b := by
    have hl : 6.57 < b-a := moved_width ht hv i
    linarith only [hl]
  have hl : a ≤ a+0.1 := by linarith
  have hh : ∀ x ∈ Icc a (a+0.1), 10*Real.exp (-181) ≤ f x := by
    intro x hx
    exact (point_floor
      (abs_le.mpr ⟨(abs_le.mp (cut_bound ht hv i.castSucc)).1.trans hx.1,
        (hx.2.trans hr).trans (abs_le.mp (cut_bound ht hv i.succ)).2⟩)
      (hi x ⟨hx.1,hx.2.trans hr⟩)).le
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => 10*Real.exp (-181)) (g:=f)
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval (le_refl a) hl hr
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  change Real.exp (-182) < ∫ x in a..b, f x
  linarith only [h₁,h₂,Real.exp_lt_exp.mpr (show (-182:ℝ)< -181 by norm_num)]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
end

/- Source module: V14PhaseEllipseFar -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y u A L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem gauss_pos (x : ℝ) : 0 < gauss x := mul_pos norm_pos (Real.exp_pos _)

theorem gaussian_far (ha : 29 < |y-A|) (hu : |u-A| ≤ 0.20) :
    gauss (y-u) ≤ gauss 28.8 := by
  have hh : 28.8 ≤ |y-u| := by linarith only [ha,hu,abs_sub_le y u A]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28.8) hh 2
  rw [sq_abs] at he
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) norm_pos.le

theorem gaussian_far_size : gauss 28.8 < Real.exp (-182)/10^100 := by
  have hh : (10:ℝ)^100 < Real.exp 232 := by
    have hg : (2.718:ℝ)^232 ≤ Real.exp 232 := by simpa using exp_lower_nat 232
    exact lt_of_lt_of_le (by norm_num) hg
  rw [gauss,lt_div_iff₀ (by norm_num : 0 < (10:ℝ)^100),mul_assoc]
  refine (mul_le_of_le_one_left (by positivity)
    (show unitFactor ≤ 1 by linarith only [normal_hull.2])).trans_lt ?_
  refine (mul_lt_mul_of_pos_left hh (Real.exp_pos _)).trans_le ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  norm_num

theorem density_cap (x : ℝ) : sourcePdf x ≤ 0.08 := by
  have he : sourceShape x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
    (by linarith only [normal_hull.2])

theorem moved_node_weight_sum (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) :
    (∑ j, moveM θ v (i,j)) ≤ 1 := by
  have hu := mapped_span ht hv i
  have h₁ (j) : moveM θ v (i,j) ≤ |ruleCoeff j| *0.4 := by
    rw [move_identity,mul_assoc]
    have hj := (nodes_checked j).1
    have h₂ : 0 < ruleCoeff j := by linarith only [hj]
    rw [abs_of_pos h₂]
    refine mul_le_mul_of_nonneg_left ?_ h₂.le
    exact (mul_le_mul (show spanW (displaced θ v) i/2 ≤ 4.53 by linarith only [hu])
      (density_cap _) (sourcePdf_pos _).le (by norm_num)).trans (by norm_num)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [←Finset.sum_mul]
  linarith only [weights_norm]

theorem far_piece (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (ha : 29 < |y-phaseCenter θ i|) {g : ℝ → ℝ}
    (hg : ∀ u, |u| ≤ 45 → |g u| ≤ L) (hL : 0 < L) :
    |meshFiltered θ v i y g| < 2*gauss 28.8*L ∧
    |filtered θ v i y g| < 2*gauss 28.8*L := by
  have hb : 0 < gauss 28.8*L := mul_pos (gauss_pos _) hL
  constructor
  · refine lt_of_le_of_lt ?_ (show gauss 28.8*L < 2*gauss 28.8*L by linarith only [hb])
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_of_le_one_left hb.le (moved_node_weight_sum ht hv i))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₁ := (original_geometry ht (still_inside ht hv i j)).2.2.2.1
    have h₂ : |moveU θ v (i,j)-phaseCenter θ i| ≤ 0.20 := by
      change |realSignal θ i (moveX θ v i j)+lifted v i-phaseCenter θ i| ≤ 0.20
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith only [h₁,lift_size hv i])
    have h₃ := (moved_strip ht hv).positive (i,j)
    rw [abs_mul,abs_mul,abs_of_pos h₃,abs_of_pos (gauss_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (gaussian_far ha h₂)
      (hg _ (moved_limits ht hv i j).2.1) (abs_nonneg _) (gauss_pos _).le) h₃.le
  have hu := mapped_span ht hv i
  unfold spanW at hu
  have h₁ := proper_interval ht hv i
  unfold filtered sourceIntegral
  rw [←Real.norm_eq_abs]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=0.08*(gauss 28.8*L)) ?_) ?_
  swap
  · rw [abs_of_pos (sub_pos.mpr h₁)]
    linarith only [mul_lt_mul_of_pos_right hu hb,hb]
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  rw [uIcc_of_le h₁.le] at hx'
  have hh := (raised_band ht hv hx').2
  have ha' := (displaced_geometry ht hv hx').2.1
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (sourcePdf_pos _),abs_of_pos (gauss_pos _)]
  exact mul_le_mul (density_cap x)
    (mul_le_mul (gaussian_far ha hh.le) (hg _ (ha'.le.trans (by norm_num)))
      (abs_nonneg _) (gauss_pos _).le)
    (mul_nonneg (gauss_pos _).le (abs_nonneg _)) (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseTotal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def conditions (θ : ℝ) (v : Fin 14 → ℝ) (g : ℝ → ℝ) (L : ℝ) :=
  (∀ u, |u| ≤ 45 → |g u| ≤ L) ∧
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x : ℝ, G x = (g x:ℂ)) ∧
    ∀ i t, ‖G (signal θ v i (jouk (circle6 t)))‖ ≤ L

theorem per_cell (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} (hg : conditions θ v g L) (hL : 0 < L) (i : Fin 13) (y : ℝ) :
    |meshFiltered θ v i y g - filtered θ v i y g| ≤
      (2/10^35)*L*sourceDensity θ v i y + 4*gauss 28.8*L := by
  obtain ⟨hr,G,hG,he,hb⟩ := hg
  rcases le_or_gt |y-phaseCenter θ i| 29 with ha|ha
  · exact (close_error ht hv ha hG he hL (hb i)).le.trans
      (le_add_of_nonneg_right (by have := gauss_pos 28.8;positivity))
  obtain ⟨h₁,h₂⟩ := far_piece ht hv ha hr hL
  refine (abs_sub _ _).trans ?_
  have hp := density_nonneg ht hv y i
  exact (show _ ≤ 4*gauss 28.8*L by linarith only [h₁,h₂]).trans
    (le_add_of_nonneg_left (by positivity))

theorem filtered_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) {g : ℝ → ℝ} (hg : conditions θ v g L) (hL : 0 < L) :
    |(∑ i, meshFiltered θ v i y g) - ∑ i, filtered θ v i y g| <
      (1/10^34)*L*density θ v y := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum (fun i _ => per_cell ht hv hg hL i y)).trans_lt ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←density]
  have htiny := gaussian_far_size.trans (div_lt_div_of_pos_right
    (continuous_floor ht hv hy) (by norm_num))
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  linarith only [mul_lt_mul_of_pos_right htiny hL,mul_pos hL hp]

theorem mass_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    |rDensity (moveM θ v) (moveU θ v) y-density θ v y| < density θ v y / 10^34 := by
  have hc : conditions θ v (fun _ => 1) 1 :=
    ⟨fun _ _ => by norm_num,fun _ => 1,differentiable_const _,fun _ => by simp,
      fun _ _ => by simp⟩
  have he := filtered_bound ht hv hy hc (by norm_num)
  simpa only [meshFiltered,filtered,mul_one,rDensity,rWeight,Fintype.sum_prod_type,
    density,sourceDensity,one_mul,div_eq_mul_inv,mul_comm (_⁻¹:ℝ)] using he

theorem signal_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (t : ℝ) :
    ‖signal θ v i (jouk (circle6 t))‖ ≤ 47 := by
  have hh := (mapped_geometry ht hv i t).2.1
  have ha := center_drift ht i
  rw [←center_zero] at ha
  have h₁ : |phaseCenter θ i| ≤ 45 := by
    linarith only [(abs_sub_abs_le_abs_sub (phaseCenter θ i) (phaseCenter pinned i)).trans ha,
      (amplitude_start i).1]
  have hd := norm_add_le (signal θ v i (jouk (circle6 t))-(phaseCenter θ i:ℂ)) (phaseCenter θ i:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
  linarith only [hd,hh,h₁]

theorem signal_conditions (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    conditions θ v id 47 :=
  ⟨fun _ h => h.trans (by norm_num),id,differentiable_id,fun _ => rfl,signal_size ht hv⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseBulk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y h h' L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def drow (y h u : ℝ) := 1+(u-h)*(y-u)

theorem drow_identity (y h u : ℝ) : gauss (y-u)*drow y h u = V13.Flow.D h y u := by
  rw [V13.Flow.D,drow,mul_comm]

theorem drow_conditions (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (hh : |h| ≤ 45) : conditions θ v (drow y h) (10^4) := by
  refine ⟨?_,fun u : ℂ => 1+(u-h)*(y-u),by fun_prop,?_,?_⟩
  · intro u hu
    rw [drow]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    have h₁ := (abs_sub u h).trans (add_le_add hu hh)
    have h₂ := (abs_sub y u).trans (add_le_add hy hu)
    linarith only [mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)]
  · intro x
    simp only [drow,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  intro j t
  have hu := signal_size ht hv j t
  have h₁ := (norm_sub_le _ (h:ℂ)).trans (add_le_add hu
    (show ‖(h:ℂ)‖ ≤ 45 by rwa [Complex.norm_real,Real.norm_eq_abs]))
  have h₂ := (norm_sub_le (y:ℂ) _).trans
    (add_le_add (show ‖(y:ℂ)‖ ≤ 57 by rwa [Complex.norm_real,Real.norm_eq_abs]) hu)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)]

theorem mesh_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} (hg : ∀ u, |u| ≤ 45 → |g u| ≤ L) (hL : 0 ≤ L) (y : ℝ) (i : Fin 13) :
    |meshFiltered θ v i y g| ≤ L*rDensity (moveM θ v) (moveU θ v) y := by
  have hs := moved_strip ht hv
  have hw (j k) := (V13.FixedPath.weight_pos hs y (j,k)).le
  rw [rDensity,Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun j => ∑ k, rWeight (moveM θ v) (moveU θ v) y (j,k))
      (fun j _ => Finset.sum_nonneg (fun k _ => hw j k)) (Finset.mem_univ i)) hL)
  rw [meshFiltered,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [←mul_assoc,abs_mul]
  change |rWeight (moveM θ v) (moveU θ v) y (i,j)| * _ ≤ _
  rw [abs_of_nonneg (hw i j),mul_comm]
  exact mul_le_mul_of_nonneg_right (hg _ (hs.limits (i,j))) (hw i j)

theorem density_le (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) : sourceDensity θ v i y ≤ density θ v y :=
  Finset.single_le_sum (f:=fun k => sourceDensity θ v k y)
    (fun k _ => density_nonneg ht hv y k) (Finset.mem_univ i)

theorem drow_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |filtered θ v i y (drow y h)-filtered θ v i y (drow y h')| ≤
    102*|h-h'| * density θ v y := by
  let f := fun x => sourcePdf x*gauss (y-raised θ v i x)
  let b := fun c x => sourcePdf x*(gauss (y-raised θ v i x)*drow y c (raised θ v i x))
  have hc := real_continuous θ v i
  have hb (c) : Continuous (b c) := by unfold b sourcePdf sourceShape gauss drow; fun_prop
  have hf : Continuous f := by unfold f sourcePdf sourceShape gauss;fun_prop
  have h₁ := (proper_interval ht hv i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_le ht hv y i) (by positivity))
  change |(∫ x in _.._, b h x)-(∫ x in _.._, b h' x)| ≤
      102*|h-h'| * ∫ x in _.._, f x
  rw [←intervalIntegral.integral_sub ((hb h).intervalIntegrable _ _) ((hb h').intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h₁).trans ?_
  refine intervalIntegral.integral_mono_on h₁
    (((hb h).sub (hb h')).abs.intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) ?_
  intro x hx
  have hu := (displaced_geometry ht hv hx).2.1
  have hh : |y-raised θ v i x| ≤ 102 :=
    (abs_sub _ _).trans (by linarith only [hy,hu])
  have he : b h x-b h' x = (y-raised θ v i x)*(h'-h)*f x := by unfold b drow f;ring
  have hp : 0 < f x := mul_pos (sourcePdf_pos _) (gauss_pos _)
  rw [he,abs_mul,abs_mul,abs_of_pos hp,abs_sub_comm h' h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) hp.le

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipsePosterior_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y : ℝ} {v : Fin 14 → ℝ}

def moment (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  ∑ i, filtered θ v i y id
def meshMoment (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  ∑ i, meshFiltered θ v i y id
def fitted (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  moment θ v y / density θ v y
def meshFitted (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  meshMoment θ v y / rDensity (moveM θ v) (moveU θ v) y

theorem mesh_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : |meshFitted θ v y| ≤ 45 := by
  have h := moved_strip ht hv
  have hp := real_weight_pos h y
  have he : meshMoment θ v y = ∑ p, rWeight (moveM θ v) (moveU θ v) y p*moveU θ v p := by
    simp only [meshMoment,meshFiltered,Fintype.sum_prod_type,rWeight,id_eq,mul_assoc]
  rw [meshFitted,abs_div,abs_of_pos hp,div_le_iff₀ hp,he,rDensity,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_pos (V13.FixedPath.weight_pos h y p),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.limits p) (V13.FixedPath.weight_pos h y p).le

theorem posterior_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    |meshFitted θ v y - fitted θ v y| < 1/10^31 := by
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hg := real_weight_pos (moved_strip ht hv) y
  have he := mass_error ht hv hy
  have hm : |meshMoment θ v y-moment θ v y| < (1/10^34)*47*density θ v y :=
    filtered_bound ht hv hy (signal_conditions ht hv) (by norm_num)
  have hi : (meshFitted θ v y - fitted θ v y)*density θ v y =
      meshMoment θ v y-moment θ v y -
      meshFitted θ v y*(rDensity (moveM θ v) (moveU θ v) y-density θ v y) := by
    rw [sub_mul,fitted,div_mul_cancel₀ _ hp.ne',mul_sub,meshFitted,div_mul_cancel₀ _ hg.ne']
    ring
  refine lt_of_mul_lt_mul_right ?_ hp.le
  rw [←abs_of_pos hp] -- preserve the magnitude in the product
  rw [←abs_mul,hi,abs_of_pos hp]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  have hq := mul_le_mul (mesh_bound ht hv y) he.le (abs_nonneg _) (by norm_num)
  linarith only [hm,hq,hp]


end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseEdge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def movedCell (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :=
  Icc (displaced θ v i.castSucc) (displaced θ v i.succ)

def edgeOf (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (c : ℝ) :=
  c = displaced θ v i.castSucc ∨ c = displaced θ v i.succ

theorem edge_closeness (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hc : c ∈ movedCell θ v i) (hx : x ∈ movedCell θ v i) (hd : |x-c| ≤ 0.01) :
    |raised θ v i c-raised θ v i x| ≤ 0.001 := by
  have hh (a) (ha : a ∈ movedCell θ v i) : ‖deriv (realSignal θ i) a‖ ≤ 0.065 := by
    rw [Real.norm_eq_abs]
    exact (extension_slope ht hv ha).le
  have h₁ : |realSignal θ i x-realSignal θ i c| ≤ 0.065*|x-c| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun a _ => (physical_slope θ i a).differentiableAt) hh (convex_Icc _ _) hc hx
  rw [raised,raised,add_sub_add_right_eq_sub,abs_sub_comm]
  linarith only [hd,h₁]

theorem edge_node (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) :
    c ∈ movedCell θ v i ∧ ∃ j,
      moveX θ v i j ∈ movedCell θ v i ∧ |moveX θ v i j-c| ≤ 0.01 := by
  let l := displaced θ v i.castSucc
  let r := displaced θ v i.succ
  have hl : 6.57 < r-l := moved_width ht hv i
  have hu : r-l < 9.044 := mapped_span ht hv i
  have hp : 0 < r-l := by linarith only [hl]
  have hj (j : Fin 48) : moveX θ v i j = (r-l)/2 * ruleNode j + (r+l)/2 := rfl
  have hx (j : Fin 48) : moveX θ v i j ∈ movedCell θ v i := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (nodes_checked j).2
    change moveX θ v i j ∈ Icc l r
    exact ⟨by linarith only [hj j,mul_lt_mul_of_pos_left h₁ hp],
      by linarith only [hj j,mul_lt_mul_of_pos_left h₂ hp]⟩
  change c=l ∨ c=r at he
  change c ∈ Icc l r ∧ _
  rcases he with h|h
  · refine ⟨⟨h.ge,by linarith only [h,hl]⟩,0,hx 0,?_⟩
    have hm : l ≤ moveX θ v i 0 := (hx 0).1
    rw [abs_le]
    constructor <;> linarith only [h,hm,hu,hj 0,mul_lt_mul_of_pos_left extreme_nodes.1 hp]
  refine ⟨⟨by linarith only [h,hl],h.le⟩,47,hx 47,?_⟩
  have hm : moveX θ v i 47 ≤ r := (hx 47).2
  rw [abs_le]
  constructor <;> linarith only [h,hm,hu,hj 47,mul_lt_mul_of_pos_left extreme_nodes.2 hp]

theorem edge_ratios (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (y : ℝ) :
    sourcePdf c*gauss (y-raised θ v i c) ≤ 125*damp y*density θ v y ∧
    sourcePdf c*gauss (y-raised θ v i c) ≤ 200*damp y*rDensity (moveM θ v) (moveU θ v) y := by
  obtain ⟨hc,j,hx,hd⟩ := edge_node ht hv he
  have ha := (abs_le.mp (cut_bound ht hv i.castSucc)).1
  have hb := (abs_le.mp (cut_bound ht hv i.succ)).2
  have h₀ (t) (hh : t ∈ movedCell θ v i) : |raised θ v i t| ≤ 45 :=
    (displaced_geometry ht hv hh).2.1.le.trans (by norm_num)
  have hp := damp_pos y
  constructor
  · have hw := moved_width ht hv i
    unfold spanW at hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_le ht hv y i) (by positivity))
    exact continuous_ratio (real_continuous θ v i) ha hb (by linarith only [hw]) he h₀
      (fun _ hx => edge_closeness ht hv hc hx) y
  have hh := point_ratio (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans hx.1,hx.2.trans hb⟩) hd (h₀ _ hc) (h₀ _ hx)
    (edge_closeness ht hv hc hx hd) y
  have hs := moved_strip ht hv
  have hi : rWeight (moveM θ v) (moveU θ v) y (i,j) ≤ rDensity (moveM θ v) (moveU θ v) y :=
    Finset.single_le_sum (f:=rWeight (moveM θ v) (moveU θ v) y)
      (fun p _ => (V13.FixedPath.weight_pos hs y p).le) (Finset.mem_univ (i,j))
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity)))
  rw [rWeight,move_identity]
  change _ ≤ 200*damp y * (ruleCoeff j*(spanW (displaced θ v) i/2)*sourcePdf (moveX θ v i j)*
    gauss (y-raised θ v i (moveX θ v i j)))
  have hpos := mul_pos hp (mul_pos (sourcePdf_pos (moveX θ v i j))
    (gauss_pos (y-raised θ v i (moveX θ v i j))))
  linarith only [mul_lt_mul_of_pos_right (move_lower ht hv i j) hpos,hpos]

theorem edge_mesh (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (hy : |y| ≤ 57) :
    sourcePdf c*gauss (y-raised θ v i c) ≤ 500*density θ v y ∧
    sourcePdf c*gauss (y-raised θ v i c) ≤ 500*rDensity (moveM θ v) (moveU θ v) y := by
  obtain ⟨h₁,h₂⟩ := edge_ratios ht hv he y
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hq := real_weight_pos (moved_strip ht hv) y
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [damp_mesh hy]) hp.le),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [damp_mesh hy]) hq.le)⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseEdgeError -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem weighted_edge_bound {a p q u h t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (h₁ : a ≤ 500*p) (h₂ : a ≤ 500*q)
    (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hh : |t-h| < 1/10^31)
    (hd : |q-p| < p/10^34) :
    |a*(u-t)/q-a*(u-h)/p| < 1/10^27 := by
  have h₃ : |a/p| ≤ 500 := by
    rw [abs_of_nonneg (div_nonneg ha hp.le),div_le_iff₀ hp]
    exact h₁
  have h₄ : |a*(u-t)/q| ≤ 45000 := by
    rw [abs_div,abs_mul,abs_of_pos hq,abs_of_nonneg ha,div_le_iff₀ hq]
    have hm := mul_le_mul h₂ ((abs_sub _ _).trans (add_le_add hu ht))
      (abs_nonneg _) (by positivity)
    linarith only [hm]
  have h₅ : |(q-p)/p| ≤ 1/10^34 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hd]
  have he : a*(u-t)/q-a*(u-h)/p =
      a/p*(h-t)-(a*(u-t)/q)*((q-p)/p) := by field_simp;ring
  rw [he]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_sub_comm h t]
  exact (add_le_add (mul_le_mul h₃ hh.le (abs_nonneg _) (by norm_num))
    (mul_le_mul h₄ h₅ (abs_nonneg _) (by norm_num))).trans_lt (by norm_num)

def exactEdge (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :=
  sourcePdf c*V13.Flow.E (fitted θ v y) y (raised θ v i c)/density θ v y
def meshEdge (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :=
  sourcePdf c*V13.Flow.E (meshFitted θ v y) y (raised θ v i c)/
    rDensity (moveM θ v) (moveU θ v) y

theorem edge_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (hy : |y| ≤ 57) :
    |meshEdge θ v y c i - exactEdge θ v y c i| < 1/10^27 := by
  obtain ⟨h₁,h₂⟩ := edge_mesh ht hv he hy
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hq := real_weight_pos (moved_strip ht hv) y
  have hu := (displaced_geometry ht hv (edge_node ht hv he).1).2.1
  have hh := weighted_edge_bound hp hq (mul_pos (sourcePdf_pos c) (gauss_pos _)).le
    h₁ h₂ (hu.le.trans (by norm_num)) (mesh_bound ht hv y) (posterior_error ht hv hy)
    (mass_error ht hv hy)
  unfold meshEdge exactEdge V13.Flow.E
  rw [mul_comm (_ - meshFitted _ _ _) (gauss _),mul_comm (_ - fitted _ _ _) (gauss _),
    ←mul_assoc,←mul_assoc]
  exact hh

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseBulkError -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y : ℝ} {v : Fin 14 → ℝ}

theorem scaled_difference {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : |a| ≤ 10^4*q) (hab : |a-b| < p/10^27) (hd : |q-p| < p/10^34) :
    |a/q-b/p| < 1/10^25 := by
  have he : a/q-b/p = ((a-b)-(a/q)*(q-p))/p := by field_simp;ring
  have hh : |a/q| ≤ 10^4 := by rw [abs_div,abs_of_pos hq,div_le_iff₀ hq];exact ha
  rw [he,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  linarith only [hab,mul_le_mul hh hd.le (abs_nonneg _) (by norm_num),hp]

theorem unscaled_bulk (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |meshFiltered θ v i y (drow y (meshFitted θ v y))-
      filtered θ v i y (drow y (fitted θ v y))| < density θ v y/10^27 := by
  have hg := drow_conditions ht hv hy (mesh_bound ht hv y)
  have he := per_cell ht hv hg (by norm_num) i y
  have hr := drow_change (h:=meshFitted θ v y) (h':=fitted θ v y) ht hv hy i
  have hd := continuous_floor ht hv hy
  have hp := (Real.exp_pos _).trans hd
  have hm := mul_lt_mul_of_pos_right (posterior_error ht hv hy) hp
  have hq := gaussian_far_size.trans (div_lt_div_of_pos_right hd (by norm_num))
  refine (abs_sub_le _ (filtered θ v i y (drow y (meshFitted θ v y))) _).trans_lt ?_
  linarith only [he,hr,hq,hm,hp,density_le ht hv y i]

theorem normalized_bulk (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |meshFiltered θ v i y (drow y (meshFitted θ v y)) /
        rDensity (moveM θ v) (moveU θ v) y -
      filtered θ v i y (drow y (fitted θ v y)) / density θ v y| < 1/10^25 :=
  scaled_difference ((Real.exp_pos _).trans (continuous_floor ht hv hy))
    (real_weight_pos (moved_strip ht hv) _)
    (mesh_size ht hv (drow_conditions ht hv hy (mesh_bound ht hv y)).1 (by norm_num) y i)
    (unscaled_bulk ht hv hy i) (mass_error ht hv hy)

/-- V14, line 7197. This compares the individual bulk terms after
normalization by their own posterior densities, including the refit. -/
theorem bulk_kernel_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |(∑ j, moveM θ v (i,j)*V13.Flow.D (meshFitted θ v y) y (moveU θ v (i,j))) /
        rDensity (moveM θ v) (moveU θ v) y -
      (∫ x in displaced θ v i.castSucc..displaced θ v i.succ,
        sourcePdf x*V13.Flow.D (fitted θ v y) y (raised θ v i x)) / density θ v y| < 1/10^25 := by
  simpa only [meshFiltered,filtered,sourceIntegral,drow_identity]
    using normalized_bulk ht hv hy i

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y : ℝ} {v : Fin 14 → ℝ}

def exactBulk (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :=
  filtered θ v i y (drow y (fitted θ v y)) / density θ v y

def meshBulk (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :=
  meshFiltered θ v i y (drow y (meshFitted θ v y)) / rDensity (moveM θ v) (moveU θ v) y

def adjacent (k : Fin 11) := (6:Fin 12).succAbove k

def column (θ : ℝ) (v : Fin 14 → ℝ) (b : Fin 13 → ℝ) (e : ℝ → Fin 13 → ℝ)
    (i : Fin 13) (k : Fin 11) :=
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  (∑ l, (qLift l k-qLift i k)/lam k*b l) + (lam k)⁻¹*(e c j.castSucc-e c j.succ)

def trueH (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  column θ v (exactBulk θ v y) (exactEdge θ v y)
def meshH (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  column θ v (meshBulk θ v y) (meshEdge θ v y)

theorem incident_pair (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 11) :
    edgeOf θ v (adjacent k).castSucc (displaced θ v (freeIndex k)) ∧
    edgeOf θ v (adjacent k).succ (displaced θ v (freeIndex k)) := by
  rw [← (free_cover k).2.2]
  exact ⟨Or.inr rfl,Or.inl rfl⟩

theorem bulk_sum_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) (k : Fin 11) :
    |(∑ l, (qLift l k-qLift i k)/lam k*meshBulk θ v y l) -
      ∑ l, (qLift l k-qLift i k)/lam k*exactBulk θ v y l| ≤
      13*(1.33*10^8*(1/10^25)) := by
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (l) :
      |(qLift l k-qLift i k)/lam k*meshBulk θ v y l -
        (qLift l k-qLift i k)/lam k*exactBulk θ v y l| ≤ 1.33*10^8*(1/10^25) := by
    rw [←mul_sub,abs_mul,abs_div,abs_of_pos (lam_pos k)]
    exact mul_le_mul (lift_difference l i k).le (normalized_bulk ht hv hy l).le
      (abs_nonneg _) (by norm_num)
  exact (Finset.sum_le_sum (fun l _ => hh l)).trans
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num)

theorem edge_sum_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (k : Fin 11) :
    let j := adjacent k
    let c := displaced θ v (freeIndex k)
    |(lam k)⁻¹*(meshEdge θ v y c j.castSucc-meshEdge θ v y c j.succ) -
      (lam k)⁻¹*(exactEdge θ v y c j.castSucc-exactEdge θ v y c j.succ)| ≤
      6*10^7*(2/10^27) := by
  obtain ⟨he,hf⟩ := incident_pair θ v k
  dsimp only
  rw [←mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (inv_pos.mpr (lam_pos k))]
  refine mul_le_mul (moved_cut_box ht hv k).2.1.le ?_ (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans (by linarith only [edge_error ht hv he hy,edge_error ht hv hf hy])

/-- V14, line 7197. The source approximation is uniform over all 143
scaled columns and all retained observation coordinates. -/
theorem column_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) (k : Fin 11) :
    |meshH θ v y i k - trueH θ v y i k| < 1/10^13 := by
  unfold meshH trueH column
  dsimp only
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (bulk_sum_error ht hv hy i k)
    (edge_sum_error ht hv hy k)).trans_lt (by norm_num))

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseContinuous -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem positive_density (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : 0 < density θ v y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have h := proper_interval ht hv i
  have hc := real_continuous θ v i
  have hp (x : ℝ) : 0 < sourcePdf x*gauss (y-raised θ v i x) :=
    mul_pos (sourcePdf_pos x) (gauss_pos _)
  unfold sourceDensity sourceIntegral
  refine intervalIntegral.integral_pos h ?_ (fun x _ => (hp x).le)
    ⟨_,left_mem_Icc.mpr h.le,hp _⟩
  unfold sourcePdf sourceShape gauss
  fun_prop

theorem filtered_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} {L : ℝ} (hg : Continuous g) (h : ∀ u, |u| ≤ 45 → |g u| ≤ L)
    (i : Fin 13) (y : ℝ) :
    |filtered θ v i y g| ≤ L*sourceDensity θ v i y := by
  have hr := real_continuous θ v i
  have h₁ := (proper_interval ht hv i).le
  have hp : Continuous (fun x => sourcePdf x*gauss (y-raised θ v i x)) := by
    unfold sourcePdf sourceShape gauss
    fun_prop
  have hq : Continuous (fun x => sourcePdf x*(gauss (y-raised θ v i x)*g (raised θ v i x))) := by
    unfold sourcePdf sourceShape gauss
    fun_prop
  unfold filtered sourceIntegral sourceDensity
  rw [sourceIntegral,←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h₁).trans ?_
  refine intervalIntegral.integral_mono_on h₁ (hq.abs.intervalIntegrable _ _)
    ((continuous_const.mul hp).intervalIntegrable _ _) ?_
  intro x hx
  have hu : |raised θ v i x| ≤ 45 :=
    (displaced_geometry ht hv hx).2.1.le.trans (by norm_num)
  have hy := mul_pos (sourcePdf_pos x) (gauss_pos (y-raised θ v i x))
  rw [←mul_assoc,abs_mul,abs_of_pos hy,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hu) hy.le

theorem true_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : |fitted θ v y| ≤ 45 := by
  have hp := positive_density ht hv y
  rw [fitted,abs_div,abs_of_pos hp,div_le_iff₀ hp,moment,density,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => filtered_size ht hv continuous_id (fun _ h => h) i y)

theorem source_continuous (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    Continuous (fun y => sourceIntegral θ v i (g y)) := by
  have hr := real_continuous θ v i
  unfold sourceIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h : Continuous (fun p : ℝ × ℝ => g p.1 (raised θ v i p.2)) :=
    hg.comp (continuous_fst.prodMk (hr.comp continuous_snd))
  unfold sourcePdf sourceShape
  fun_prop

theorem density_continuous (θ : ℝ) (v : Fin 14 → ℝ) : Continuous (density θ v) := by
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact source_continuous θ v i (g:=fun y u => gauss (y-u)) (by unfold gauss;fun_prop)

theorem fitted_continuous (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    Continuous (fitted θ v) := by
  refine Continuous.div₀ ?_ (density_continuous θ v) fun y => (positive_density ht hv y).ne'
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact source_continuous θ v i (g:=fun y u => gauss (y-u)*u) (by unfold gauss;fun_prop)

theorem trueH_continuous (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) : Continuous (fun y => trueH θ v y i k) := by
  have hf := fitted_continuous ht hv
  have hd := density_continuous θ v
  have hp (y) := (positive_density ht hv y).ne'
  have hb (l : Fin 13) : Continuous (fun y => exactBulk θ v y l) := by
    refine Continuous.div₀ ?_ hd hp
    exact source_continuous θ v l (g:=fun y u => gauss (y-u)*drow y (fitted θ v y) u)
      (by unfold gauss drow;fun_prop)
  have he (c : ℝ) (l : Fin 13) : Continuous (fun y => exactEdge θ v y c l) := by
    refine Continuous.div₀ ?_ hd hp
    unfold V13.Flow.E gauss
    fun_prop
  simp only [trueH,column]
  exact Continuous.add (continuous_finsetSum Finset.univ fun l _ =>
    continuous_const.mul (hb l)) (continuous_const.mul ((he _ _).sub (he _ _)))

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseContinuousSize -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem real_bulk_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : ∑ i, |exactBulk θ v y i| ≤ bulkMax y := by
  have hp := positive_density ht hv y
  have hh : ∀ u, |u| ≤ 45 → |drow y (fitted θ v y) u| ≤ 1+252*widthY y := by
    intro u hu
    have he := d_bound (h:=fitted θ v y) (z:=y) (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith only [true_bound ht hv y]) (by norm_num) hu
    rw [←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_one,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at he
    exact he
  simp_rw [exactBulk,abs_div,abs_of_pos hp]
  rw [←Finset.sum_div,div_le_iff₀ hp]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    filtered_size ht hv (g:=drow y (fitted θ v y)) (by unfold drow;fun_prop) hh i y) ?_
  rw [←Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [bulkMax,le_div_iff₀ (by norm_num : (0:ℝ) < 0.22)]
  linarith only [width_min y]

theorem real_edge_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (y : ℝ) :
    |exactEdge θ v y c i| ≤ edgeMax y := by
  have hu : |raised θ v i c| ≤ 45 :=
    (displaced_geometry ht hv (edge_node ht hv he).1).2.1.le.trans (by norm_num)
  have hh := (abs_sub _ _).trans (add_le_add hu (true_bound ht hv y))
  have hp := positive_density ht hv y
  have hd := damp_pos y
  rw [exactEdge,V13.Flow.E,mul_comm (_ - fitted _ _ _) (gauss _),←mul_assoc,abs_div,abs_of_pos hp,
    abs_mul,abs_of_pos (mul_pos (sourcePdf_pos _) (gauss_pos _)),div_le_iff₀ hp]
  refine (mul_le_mul (edge_ratios ht hv he y).1 hh (abs_nonneg _) (by positivity)).trans ?_
  rw [edgeMax,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<0.22)]
  linarith only [mul_pos hd hp]

theorem trueH_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) (k : Fin 11) : |trueH θ v y i k| ≤ columnMax y := by
  obtain ⟨ha,hb⟩ := incident_pair θ v k
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  have h : (trueH θ v y i k:ℂ) = cColumn (fun l => (qLift l k-qLift i k)/lam k)
      (fun l => exactBulk θ v y l) (lam k)⁻¹ (exactEdge θ v y c j.castSucc)
      (exactEdge θ v y c j.succ) := by
    simp only [trueH,column,cColumn,j,c,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_sub]
  rw [h]
  refine cColumn_bound ?_ ?_ ?_ ?_ ?_
  · intro l
    rw [abs_div,abs_of_pos (lam_pos k)]
    exact (lift_difference _ _ _).le
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_bulk_size ht hv y
  · rw [abs_of_pos (inv_pos.mpr (lam_pos k))]
    exact (moved_cut_box ht hv k).2.1.le
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_edge_size ht hv ha y
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_edge_size ht hv hb y

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseShifts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def shifts (u x : ℝ) :=
  4*10^12*(polyMajor (u+0.002) x + polyMajor (u-0.002) x)

def decayMax (u : ℝ) :=
  4*10^12*(600000*Real.exp ((u+0.002)^2)+600000*Real.exp ((u-0.002)^2))

variable {u x : ℝ}

theorem poly_eq (u x : ℝ) :
    polyMajor u x = (60000+(x-u)^2*20000)*gauss (x-u) := by
  unfold polyMajor
  ring

theorem poly_nonneg (u x : ℝ) : 0 ≤ polyMajor u x := by
  rw [poly_eq]
  exact mul_nonneg (by positivity) (bell_positive _).le

theorem shifts_bound (hu : |u| ≤ 47) (x : ℝ) :
    252*(1+|x-u|)*(gauss (x-u)*1.005)*columnMax x ≤ shifts u x := by
  rcases le_total 0 (x-u) with hd|hd
  · have h := strip_product_cost (x:=x) hu (r:=0.002)
      (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]) (by rw [abs_of_nonneg hd])
    rw [←poly_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (poly_nonneg _ _)) (by norm_num))
  have h := strip_product_cost (x:=x) hu (r:=-0.002)
    (by rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<0.002)]) (by rw [abs_of_nonpos hd];ring)
  rw [←poly_eq,←sub_eq_add_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (poly_nonneg _ _)) (by norm_num))

theorem shifts_integral (u : ℝ) : Integrable (shifts u) ∧ (∫ x, shifts u x) ≤ 10^18 := by
  obtain ⟨hp,h₁⟩ := major_integral (u+0.002)
  obtain ⟨hm,h₂⟩ := major_integral (u-0.002)
  refine ⟨(hp.add hm).const_mul _,?_⟩
  unfold shifts
  rw [integral_const_mul,integral_add hp hm,h₁,h₂]
  norm_num

theorem shifts_tail (hu : |u| ≤ 45) (hx : 57 ≤ |x|) :
    shifts u x ≤ (1/10^11)*Real.exp (-(11*(|x|-57))) := by
  have h₁ (t : ℝ) (ht : |t| ≤ 45.01) :
      polyMajor t x ≤ (8/10^25)*Real.exp (-(11*(|x|-57))) := by
    rw [poly_eq]
    exact tail_decay hx (by linarith only [ht,abs_sub_abs_le_abs_sub x t])
      (by linarith only [density_limit])
  have hp := h₁ (u+0.002) ((abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]; linarith only [hu]))
  have hm := h₁ (u-0.002) ((abs_sub _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]; linarith only [hu]))
  unfold shifts
  linarith only [hp,hm,Real.exp_pos (-(11*(|x|-57)))]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseMeshMoments -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem mirror_window {x y : ℝ} (hx : |x-y| ≤ 0.004) (u : ℝ) :
    2*gauss (y-u) ≤ 1.001*(gauss (x-u)+gauss (2*y-x-u)) := by
  have h := mirror_bell hx (y-u)
  rwa [show y-u+(x-y) = x-u by ring,show y-u-(x-y) = 2*y-x-u by ring] at h

def absCover (u x : ℝ) := 1.001*(gauss (x-u)*0.504+gauss (x-u)*(x-u)^2*0.5)

theorem window_cover {x y : ℝ} (hx : |x-y| ≤ 0.004) (u : ℝ) :
    1.001*(gauss (x-u)*|y-u|) ≤ absCover u x := by
  have h₁ : |y-u| ≤ |x-u|+0.004 := by
    linarith only [hx,abs_sub_le y x u,abs_sub_comm y x]
  have h₂ : |y-u| ≤ 0.504+(x-u)^2*0.5 := by
    nlinarith only [h₁,sq_nonneg (|x-u|-1),sq_abs (x-u)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (bell_positive _).le) (by norm_num : (0:ℝ) ≤ 1.001)).trans_eq ?_
  unfold absCover
  ring

theorem mesh_moments (u : ℝ) :
    (∑ k ∈ retained125, gauss (grid125 k-u))/125 < 1.02 ∧
    (∑ k ∈ retained125, gauss (grid125 k-u)*|grid125 k-u|)/125 < 1.02 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  constructor
  · refine (weighted_mesh (f:=fun x => gauss (x-u)) (g:=fun x => 1.001*gauss (x-u))
      (by unfold gauss;fun_prop) (hp.const_mul _) (fun x => mul_nonneg
        (by norm_num) (bell_positive _).le) ?_).trans_lt ?_
    · intro y x hx
      simpa only [mul_add] using mirror_window hx u
    rw [integral_const_mul,h₁]
    norm_num
  have hi : Integrable (absCover u) := ((hp.mul_const _).add (hm.mul_const _)).const_mul _
  refine (weighted_mesh (f:=fun x => gauss (x-u)*|x-u|) (g:=absCover u)
    (by unfold absCover gauss;fun_prop) hi ?_ ?_).trans_lt ?_
  · intro x
    have hx := bell_positive (x-u)
    unfold absCover
    positivity
  · intro y x hx
    have hh : |2*y-x-y| ≤ 0.004 := by rwa [show 2*y-x-y = -(x-y) by ring,abs_neg]
    refine le_trans ?_ (add_le_add (window_cover hx u) (window_cover hh u))
    linarith only [mul_le_mul_of_nonneg_right (mirror_window hx u) (abs_nonneg (y-u))]
  unfold absCover
  rw [integral_const_mul,integral_add (hp.mul_const _) (hm.mul_const _),
    integral_mul_const,integral_mul_const,h₁,h₂]
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseInterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y h b H B : ℝ}

def kernelReal (q : Bool) (h y u : ℝ) := if q then V13.Flow.D h y u else V13.Flow.E h y u
def scaleInterior (u y : ℝ) := gauss (y-u)*(1+|y-u|)

theorem kernelReal_abs (hu : |u| ≤ 45) (hh : |h| ≤ 45) (y : ℝ) (q : Bool) :
    |kernelReal q h y u| ≤ 91*scaleInterior u y := by
  have h₁ := (abs_sub _ _).trans (add_le_add hu hh)
  have hp := bell_positive (y-u)
  cases q
  · rw [kernelReal,if_neg (by decide),V13.Flow.E,abs_mul,abs_of_pos hp,scaleInterior]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,hp,mul_nonneg hp.le (abs_nonneg (y-u))]
  rw [kernelReal,if_pos rfl,V13.Flow.D,abs_mul,abs_of_pos hp,scaleInterior]
  have he : |1+(u-h)*(y-u)| ≤ 91*(1+|y-u|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (y-u)),abs_nonneg (y-u)]
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by ring)

theorem kernelReal_change (h b u y : ℝ) (q : Bool) :
    |kernelReal q b y u-kernelReal q h y u| ≤ |b-h| * scaleInterior u y := by
  have hp := bell_positive (y-u)
  cases q
  · rw [kernelReal,kernelReal,if_neg (by decide),if_neg (by decide),V13.Flow.E,V13.Flow.E,←sub_mul,
      sub_sub_sub_cancel_left,abs_mul,abs_sub_comm h b,abs_of_pos hp,scaleInterior]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le
      (le_add_of_nonneg_right (abs_nonneg _))) (abs_nonneg _)
  rw [kernelReal,kernelReal,if_pos rfl,if_pos rfl,V13.Flow.D,V13.Flow.D,←sub_mul,add_sub_add_left_eq_sub,
    ←sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_mul,abs_sub_comm h b,abs_of_pos hp,scaleInterior]
  linarith only [mul_nonneg (abs_nonneg (b-h)) hp.le]

theorem mesh_columnMax (hy : |y| ≤ 57) : columnMax y ≤ 5*10^14 := by
  have hh : 1+widthY y ≤ 108 := by unfold widthY;linarith only [hy]
  rw [columnMax,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh (damp_mesh hy)
    (damp_pos y).le (by norm_num)) (by norm_num : (0:ℝ) ≤ 2*10^12)).trans (by norm_num)

theorem test_change (hu : |u| ≤ 45) (hy : |y| ≤ 57) (hh : |h| ≤ 45)
    (hb : |b-h| < 1/10^31) (hd : |B-H| < 1/10^13) (hB : |B| ≤ columnMax y) (q : Bool) :
    |kernelReal q b y u*B-kernelReal q h y u*H| ≤ (1/10^11)*scaleInterior u y := by
  have hs : 0 ≤ scaleInterior u y := mul_nonneg (bell_positive _).le (by positivity)
  have h₁ := mul_le_mul (kernelReal_abs hu hh y q) hd.le (abs_nonneg _) (by positivity)
  have h₂ := (kernelReal_change h b u y q).trans (mul_le_mul_of_nonneg_right hb.le hs)
  have h₃ := mul_le_mul h₂ (hB.trans (mesh_columnMax hy)) (abs_nonneg _) (by positivity)
  rw [show kernelReal q b y u*B-kernelReal q h y u*H =
    (kernelReal q b y u-kernelReal q h y u)*B+kernelReal q h y u*(B-H) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₃,hs]

theorem end_change (hu : |u| ≤ 45) (hy : |y| ≤ 57) (hh : |h| ≤ 45)
    (hb : |b| ≤ 45) (hd : |b-h| < 1/10^31) :
    |forceFactor u y b*gauss (y-u)-forceFactor u y h*gauss (y-u)| ≤
      (1/10^11)*scaleInterior u y := by
  have hp := bell_positive (y-u)
  have he := (factor_lipschitz hu (hy.trans (by norm_num)) hb hh).1
  have hi : |forceFactor u y b-forceFactor u y h| ≤ 1/10^11 := by linarith only [hd,he]
  rw [←sub_mul,abs_mul,abs_of_pos hp,scaleInterior]
  exact mul_le_mul hi (le_mul_of_one_le_right hp.le
    (le_add_of_nonneg_right (abs_nonneg _))) hp.le (by norm_num)

theorem observed_change {f g : ℝ → ℝ}
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |(∑ k ∈ retained125, f (grid125 k))/125 - (∑ k ∈ retained125, g (grid125 k))/125| <
      1/10^9 := by
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<125)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
      hb _ (inside125 hk))) (by norm_num)) ?_
  rw [←Finset.mul_sum]
  simp only [scaleInterior,mul_add,mul_one,Finset.sum_add_distrib]
  obtain ⟨h₁,h₂⟩ := mesh_moments u
  linarith only [h₁,h₂]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseTesting -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y : ℝ} {f g : ℝ → ℝ}

def outside (y : ℝ) := (Ici (0:ℝ)).indicator (fun t => Real.exp (-(11*t))) (y-57)
def both (y : ℝ) := outside y+outside (-y)

theorem tail_integral : Integrable outside ∧ (∫ y, outside y) = 1/11 := by
  have he : (∫ y, outside y) = 1/11 := by
    unfold outside
    rw [integral_sub_right_eq_self _ 57,integral_indicator measurableSet_Ici,
      ←Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<(↑(0:ℕ)+1) by norm_num)
      (show (0:ℝ)<11 by norm_num)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hh
    norm_num [Nat.factorial] at hh
    simpa only [neg_mul] using hh
  refine ⟨?_,he⟩
  by_contra h
  linarith [integral_undef h]

theorem both_integral : Integrable both ∧ (∫ y, both y) = 2/11 := by
  obtain ⟨hi,he⟩ := tail_integral
  refine ⟨hi.add hi.comp_neg,?_⟩
  unfold both
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he]
  norm_num

theorem outside_nn (y : ℝ) : 0 ≤ outside y :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem both_tail (hy : 57 ≤ |y|) :
    Real.exp (-(11*(|y|-57))) ≤ both y := by
  have he : outside |y| = Real.exp (-(11*(|y|-57))) :=
    indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr hy)) _
  rw [←he,both]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (outside_nn _)
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (outside_nn _)

theorem beta_interior (u y : ℝ) :
    (1/10^11)*scaleInterior u y ≤ (1/10^15)*polyMajor u y := by
  have hh : (1/10^11)*(1+|y-u|) ≤ (1/10^15)*(60000+(y-u)^2*20000) := by
    nlinarith only [sq_nonneg (|y-u|-1),sq_abs (y-u),sq_nonneg (y-u)]
  rw [poly_eq,scaleInterior]
  linarith only [mul_le_mul_of_nonneg_right hh (bell_positive (y-u)).le]

theorem test_integrable (hc : Continuous f) (hb : ∀ y, |f y| ≤ shifts u y) :
    Integrable f := by
  refine (shifts_integral u).1.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact hb y

theorem integral_transfer (hu : |u| ≤ 45) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ y, |f y| ≤ shifts u y) (hG : ∀ y, |g y| ≤ shifts u y)
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |(∫ y, f y) - ∫ y, g y| < 1/10^10 := by
  obtain ⟨hm,hm'⟩ := major_integral u
  obtain ⟨ht,ht'⟩ := both_integral
  have hi := hm.const_mul (1/10^15:ℝ)
  have hj := ht.const_mul (2/10^11:ℝ)
  rw [←integral_sub (test_integrable hf hF) (test_integrable hg hG),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.add hj) (ae_of_all _ fun y => ?_)).trans_lt ?_
  · rw [Real.norm_eq_abs]
    change _ ≤ (1/10^15)*polyMajor u y+(2/10^11)*both y
    rcases le_total |y| 57 with h|h
    · exact ((hb y h).trans (beta_interior u y)).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (add_nonneg (outside_nn _) (outside_nn _))))
    have hh := (shifts_tail hu h).trans (mul_le_mul_of_nonneg_left (both_tail h) (by norm_num))
    linarith only [poly_nonneg u y,hh,hF y,hG y,abs_sub (f y) (g y)]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,hm',ht']
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripBand -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow V13.Discrete
namespace Ellipse

variable {u : ℝ} {F : ℂ → ℂ}

theorem shifts_decay (u x : ℝ) : shifts u x ≤ decayMax u * Real.exp (-(x^2/4)) := by
  rw [shifts,decayMax,mul_assoc (4*10^12) _ (Real.exp _),add_mul]
  have h (t) : polyMajor t x ≤ (600000*Real.exp (t^2))*Real.exp (-(x^2/4)) :=
    le_trans (by linarith only [poly_nonneg t x]) (poly_decay t x)
  exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (by norm_num)

structure StripBound (F : ℂ → ℂ) (u : ℝ) : Prop where
  analytic : ∀ z : ℂ, |z.im| ≤ 0.084 → AnalyticAt ℂ F z
  major : ∀ z : ℂ, |z.im| ≤ 0.084 → ‖F z‖ ≤ shifts u z.re

theorem StripBound.band (h : StripBound F u) :
    Band F (1/0.084) (10^18) (decayMax u) where
  large := by norm_num
  pos := by norm_num
  decay := by unfold decayMax;positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.analytic (yStrip x t) (by rwa [(yStrip_values _ _).2])
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    have he := h.major (yStrip x t) (by rwa [(yStrip_values _ _).2])
    rw [(yStrip_values _ _).1] at he
    exact he.trans (shifts_decay u x)
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    have hc : Continuous (fun x : ℝ => F (yStrip x t)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hx : ContinuousAt (fun s : ℝ => yStrip s t) x := by unfold yStrip;fun_prop
      exact ContinuousAt.comp (f:=fun s : ℝ => yStrip s t) (g:=F)
        (h.analytic _ (by rwa [(yStrip_values _ _).2])).continuousAt hx
    have he : ∀ᵐ x ∂volume, ‖F (yStrip x t)‖ ≤ shifts u x := by
      refine ae_of_all _ fun x => ?_
      simpa only [(yStrip_values x t).1] using
        h.major (yStrip x t) (by rwa [(yStrip_values _ _).2])
    have hi := (shifts_integral u).1
    have hh := hi.mono' hc.aestronglyMeasurable he
    exact ⟨hh,(integral_mono_ae hh.norm hi he).trans (shifts_integral u).2⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripQuadrature -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow V13.Discrete
namespace Ellipse

variable {F : ℂ → ℂ} {u A B C : ℝ}

def lattice125 (k : ℤ) := geometric135 (-7125) k + geometric135 7125 k
def realLine125 (F : ℂ → ℂ) (k : ℤ) := (125:ℂ)⁻¹ * F (grid125 k)
def observe (f : ℝ → ℝ) := (∑ k ∈ retained125, f (grid125 k))/125

theorem lattice125_sum : HasSum lattice125 48 := by
  simpa only [show (24:ℝ)+24=48 by norm_num] using!
    (geometric135_sum (-7125)).add (geometric135_sum 7125)

theorem lattice125_tail {k : ℤ} (hk : k ∉ retained125) :
    Real.exp (-(11*(|grid125 k|-57))) ≤ lattice125 k := by
  have hh (n : ℤ) (hn : 57 ≤ grid125 n) :
      Real.exp (-(11*(grid125 n-57))) ≤ geometric135 (-7125) n := by
    unfold grid125 at hn
    have hv : (0:ℝ) ≤ n+(-7125:ℤ) := by push_cast;linarith only [hn]
    have he : -(11*(grid125 n-57)) = ((n+(-7125:ℤ)).natAbs:ℝ)*(-(11/125)) := by
      rw [grid125,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,abs_of_nonneg hv]
      push_cast
      ring
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le tail_base _
  have h₁ := (outside125 hk).le
  unfold lattice125
  rcases le_total 0 (grid125 k) with hs|hs
  · rw [abs_of_nonneg hs] at h₁ ⊢
    exact (hh _ h₁).trans (le_add_of_nonneg_right (geometric135_nonneg _ _))
  rw [abs_of_nonpos hs,←show grid125 (-k) = -grid125 k by simp [grid125,neg_div]] at h₁ ⊢
  have h₂ := hh _ h₁
  rw [geometric135,show -k+ -7125 = -(k+7125) by omega,Int.natAbs_neg] at h₂
  exact h₂.trans (le_add_of_nonneg_left (geometric135_nonneg _ _))

theorem line_sum125 (h : Band F A B C) :
    HasSum (realLine125 F) (periodicSum F 125 0) := by
  have hs := (grid_series h (by norm_num : (0:ℝ)<125) 0).hasSum
  unfold periodicSum
  simpa only [zero_add,V13.Discrete.scale,Complex.ofReal_ofNat,realLine125,grid125] using! hs

theorem finite_sum125 (f : ℤ → ℂ) :
    HasSum (fun k => if k ∈ retained125 then f k else 0) (∑ k ∈ retained125, f k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s:=retained125)
    (f:=fun k => if k ∈ retained125 then f k else (0:ℂ)) (fun _ hk => if_neg hk)
  rwa [Finset.sum_congr (s₂:=retained125) (g:=f) rfl (fun k hk => if_pos hk)] at h

theorem finite_real125 (f : ℝ → ℝ) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    ∑ k ∈ retained125, realLine125 F k = (observe f:ℂ) := by
  rw [observe,Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realLine125,hf,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

theorem StripBound.omitted (h : StripBound F u) (hu : |u| ≤ 45) :
    ‖periodicSum F 125 0-(∑ k ∈ retained125, realLine125 F k)‖ < 1/10^11 := by
  have hh := (line_sum125 h.band).sub (finite_sum125 (realLine125 F))
  have he := lattice125_sum.mul_left ((1/10^11)/125)
  refine lt_of_le_of_lt (hh.norm_le_of_bounded he ?_) (by norm_num)
  intro k
  by_cases hk : k ∈ retained125
  · rw [if_pos hk,sub_self,norm_zero]
    exact mul_nonneg (by norm_num)
      (add_nonneg (geometric135_nonneg _ _) (geometric135_nonneg _ _))
  rw [if_neg hk,sub_zero,realLine125,norm_mul,norm_inv,Complex.norm_ofNat]
  have h₁ := h.major (grid125 k) (by norm_num)
  rw [Complex.ofReal_re] at h₁
  have ht := h₁.trans ((shifts_tail hu (outside125 hk).le).trans
    (mul_le_mul_of_nonneg_left (lattice125_tail hk) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (125:ℝ)⁻¹)).trans
    (le_of_eq (by ring))

theorem StripBound.mesh (h : StripBound F u) :
    ‖periodicSum F 125 0 - ∫ y : ℝ, F y‖ < 1/10^10 :=
  (trapezoid h.band (by norm_num : (0:ℝ)<125) (by norm_num : (0:ℝ)<0.084)
    (by norm_num)).trans_lt mesh_125

theorem StripBound.integral (h : StripBound F u) (hu : |u| ≤ 45)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observe f - ∫ y, f y| < 1.1/10^10 := by
  have he := h.mesh
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := h.omitted hu
  rw [norm_sub_rev,finite_real125 _ hf] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 125 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripFormula -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ c : ℝ} {v : Fin 14 → ℝ} {z : ℂ} {i : Fin 13}

def stripBulk (θ : ℝ) (v : Fin 14 → ℝ) (z : ℂ) (i : Fin 13) : ℂ :=
  (∑ j, cWeight (moveM θ v) (moveU θ v) z (i,j)*
    testFactor true (cReceiver (moveM θ v) (moveU θ v) z) z (moveU θ v (i,j))) /
    cDensity (moveM θ v) (moveU θ v) z

def stripEdge (θ : ℝ) (v : Fin 14 → ℝ) (z : ℂ) (c : ℝ) (i : Fin 13) : ℂ :=
  ((sourcePdf c:ℂ)*complexPhi (z-raised θ v i c))*
    ((raised θ v i c:ℂ)-cReceiver (moveM θ v) (moveU θ v) z) /
    cDensity (moveM θ v) (moveU θ v) z

def stripH (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (z : ℂ) : ℂ :=
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  cColumn (fun l => (qLift l k-qLift i k)/lam k) (stripBulk θ v z)
    (lam k)⁻¹ (stripEdge θ v z c j.castSucc) (stripEdge θ v z c j.succ)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ c : ℝ} {v : Fin 14 → ℝ} {z : ℂ} {i : Fin 13}

theorem stripBulk_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) : ∑ i, ‖stripBulk θ v z i‖ ≤ bulkMax z.re := by
  obtain ⟨hp,_,_,hh⟩ := moved_receiver_strip ht hv hz
  rw [Fintype.sum_prod_type] at hp
  unfold stripBulk
  exact cBulk_bound (W:=fun i j => cWeight (moveM θ v) (moveU θ v) z (i,j))
    (T:=fun i j => testFactor true (cReceiver (moveM θ v) (moveU θ v) z) z (moveU θ v (i,j)))
    hp (fun i j => d_bound hh.le hz ((moved_strip ht hv).limits (i,j)))

theorem stripEdge_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (he : edgeOf θ v i c) :
    ‖stripEdge θ v z c i‖ ≤ edgeMax z.re := by
  obtain ⟨hp,_,_,hh⟩ := moved_receiver_strip ht hv hz
  have hu : |raised θ v i c| ≤ 45 :=
    (displaced_geometry ht hv (edge_node ht hv he).1).2.1.le.trans (by norm_num)
  unfold stripEdge
  refine cEdge_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp ?_ (shifted_d_bounds hh.le hz hu).1
  simp_rw [cWeight_norm (moved_strip ht hv) z]
  rw [←Finset.sum_mul,norm_mul,Complex.norm_of_nonneg (sourcePdf_pos _).le,exact_envelope,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (edge_ratios ht hv he z.re).2 (Real.exp_pos _).le

theorem stripH_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) (k : Fin 11) :
    ‖stripH θ v i k z‖ ≤ columnMax z.re := by
  obtain ⟨ha,hb⟩ := incident_pair θ v k
  refine cColumn_bound ?_ (stripBulk_size ht hv hz) ?_ (stripEdge_size ht hv hz ha)
    (stripEdge_size ht hv hz hb)
  · intro l
    rw [abs_div,abs_of_pos (lam_pos k)]
    exact (lift_difference _ _ _).le
  rw [abs_of_pos (inv_pos.mpr (lam_pos k))]
  exact (moved_cut_box ht hv k).2.1.le

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseTestBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y h H : ℝ} {f g : ℝ → ℝ} {F : ℂ → ℂ}

theorem StripBound.real_size (h : StripBound F u) (hf : ∀ y : ℝ, F y = (f y:ℂ))
    (y : ℝ) : |f y| ≤ shifts u y := by
  have hh := h.major y (by norm_num)
  rwa [hf,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at hh

theorem StripBound.real_cont (h : StripBound F u) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    Continuous f := by
  have hc : Continuous (fun x : ℝ => F x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (g:=F) (f:=Complex.ofReal) (h.analytic _ (by norm_num)).continuousAt
      Complex.continuous_ofReal.continuousAt
  have hh : Continuous (fun x : ℝ => (F x).re) := Complex.continuous_re.comp hc
  simpa only [hf,Complex.ofReal_re] using hh

theorem real_test_bound (hu : |u| ≤ 45) (hh : |h| ≤ 45) (hH : |H| ≤ columnMax y)
    (q : Bool) : |kernelReal q h y u * H| ≤ shifts u y := by
  have h₁ : 91*scaleInterior u y ≤ 252*(1+|y-u|)*(gauss (y-u)*1.005) := by
    have hp := bell_positive (y-u)
    unfold scaleInterior
    linarith only [hp,mul_nonneg hp.le (abs_nonneg (y-u))]
  rw [abs_mul]
  exact (mul_le_mul ((kernelReal_abs hu hh y q).trans h₁) hH (abs_nonneg _)
    (le_trans (abs_nonneg _) ((kernelReal_abs hu hh y q).trans h₁))).trans
      (shifts_bound (hu.trans (by norm_num)) y)

theorem real_end_bound (hu : |u| ≤ 45) (hh : |h| ≤ 45) (y : ℝ) :
    |forceFactor u y h*gauss (y-u)| ≤ shifts u y := by
  have he := endpointFactor_size (h:=h) (z:=y)
    (by rw [Complex.norm_real,Real.norm_eq_abs];linarith only [hh]) (by norm_num) hu
  have h₁ : |forceFactor u y h| ≤ 252*(1+|y-u|)*columnMax y := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,forceFactor]
    push_cast
    rw [Complex.ofReal_re] at he
    exact he
  rw [abs_mul,abs_of_pos (bell_positive _)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (bell_positive (y-u)).le
  have h₃ := mul_nonneg ((abs_nonneg _).trans h₁) (bell_positive (y-u)).le
  refine h₂.trans (le_trans ?_ (shifts_bound (hu.trans (by norm_num)) y))
  linarith only [h₃]

theorem complete_observation (hu : |u| ≤ 45) (hs : StripBound F u)
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) (hg : Continuous g) (hG : ∀ y, |g y| ≤ shifts u y)
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |observe f - observe g| < 1/10^9 ∧
    |observe f - ∫ y, g y| < 1/10^9 := by
  refine ⟨observed_change hb,(abs_sub_le _ (∫ y, f y) _).trans_lt ?_⟩
  have hh := integral_transfer hu (hs.real_cont hf) hg (hs.real_size hf) hG hb
  exact (add_lt_add (hs.integral hu hf) hh).trans_le (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseStripAnalytic_M -/
@[expose] public section

/-! ### V14PhaseEllipseStripAnalytic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {v : Fin 14 → ℝ} {z : ℂ}

theorem analytic_phi (u : ℝ) : AnalyticAt ℂ (fun p : ℂ => complexPhi (p-u)) z := by
  apply Differentiable.analyticAt
  unfold complexPhi
  fun_prop

theorem analytic_denominator (θ : ℝ) (v : Fin 14 → ℝ) :
    AnalyticAt ℂ (cDensity (moveM θ v) (moveU θ v)) z := by
  apply Differentiable.analyticAt
  unfold cDensity cWeight complexPhi
  fun_prop

theorem stripBulk_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) :
    AnalyticAt ℂ (fun p => stripBulk θ v p i) z := by
  obtain ⟨_,hp,hh,_⟩ := moved_receiver_strip ht hv hz
  unfold stripBulk
  refine AnalyticAt.div ?_ (analytic_denominator θ v) hp
  refine Finset.analyticAt_fun_sum _ ?_
  intro j _
  exact (analyticAt_const.mul (analytic_phi _)).mul (analytic_testFactor hh _ true)

theorem stripEdge_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (c : ℝ) (i : Fin 13) :
    AnalyticAt ℂ (fun p => stripEdge θ v p c i) z := by
  obtain ⟨_,hp,hh,_⟩ := moved_receiver_strip ht hv hz
  unfold stripEdge
  exact ((analyticAt_const.mul (analytic_phi _)).mul
    (analyticAt_const.sub hh)).div (analytic_denominator θ v) hp

theorem stripH_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) (k : Fin 11) :
    AnalyticAt ℂ (stripH θ v i k) z := by
  unfold stripH cColumn
  dsimp only
  refine AnalyticAt.add ?_ (analyticAt_const.mul
    ((stripEdge_analytic ht hv hz _ _).sub (stripEdge_analytic ht hv hz _ _)))
  refine Finset.analyticAt_fun_sum _ ?_
  intro l _
  exact analyticAt_const.mul (stripBulk_analytic ht hv hz l)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseStripReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem density_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :
    cDensity (moveM θ v) (moveU θ v) y = (rDensity (moveM θ v) (moveU θ v) y:ℂ) := by
  simp only [cDensity,cWeight,rDensity,rWeight,Complex.ofReal_sum,Complex.ofReal_mul,
    ←Complex.ofReal_sub,real_phi]

theorem receiver_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :
    cReceiver (moveM θ v) (moveU θ v) y = (meshFitted θ v y:ℂ) := by
  rw [cReceiver,cMoment,density_cast,meshFitted,Complex.ofReal_div]
  simp only [Fintype.sum_prod_type,cWeight,meshMoment,meshFiltered,id_eq,
    Complex.ofReal_sum,Complex.ofReal_mul,←Complex.ofReal_sub,real_phi,mul_assoc]

/-- Stated for free numbers: the kernel then does not unfold the reals. -/
theorem factor_cast (m y u : ℝ) : testFactor true (m:ℂ) (y:ℂ) (u:ℂ) = ((drow y m u:ℝ):ℂ) := by
  simp only [testFactor,if_true,drow,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_sub]
theorem bulk_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :
    stripBulk θ v y i = (meshBulk θ v y i:ℂ) := by
  rw [stripBulk,density_cast,meshBulk,Complex.ofReal_div]
  simp only [cWeight,receiver_cast,factor_cast,meshFiltered,Complex.ofReal_sum,
    Complex.ofReal_mul,←Complex.ofReal_sub,real_phi,mul_assoc]

theorem edge_cast (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :
    stripEdge θ v y c i = (meshEdge θ v y c i:ℂ) := by
  rw [stripEdge,density_cast,receiver_cast,←Complex.ofReal_sub,real_phi,meshEdge,V13.Flow.E,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem column_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) (k : Fin 11) :
    stripH θ v i k y = (meshH θ v y i k:ℂ) := by
  simp only [stripH,cColumn,bulk_cast,edge_cast,meshH,column,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_inv]

theorem meshH_size {θ y : ℝ} {v : Fin 14 → ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (k : Fin 11) :
    |meshH θ v y i k| ≤ columnMax y := by
  have h := stripH_size ht hv (z:=y) (by norm_num) i k
  rwa [column_cast,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at h

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
end

/- Source module: V14PhaseEllipseStripIntegration -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ u : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {k : Fin 11} {q : Bool}

def complexTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (z : ℂ) :=
  testFactor q (cReceiver (moveM θ v) (moveU θ v) z) z u * complexPhi (z-u) * stripH θ v i k z
def complexEndpoint (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (z : ℂ) :=
  endpointFactor (cReceiver (moveM θ v) (moveU θ v) z) z u * complexPhi (z-u)

def meshTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (y : ℝ) := kernelReal q (meshFitted θ v y) y u * meshH θ v y i k
def actualTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (y : ℝ) := kernelReal q (fitted θ v y) y u * trueH θ v y i k

theorem complex_test_cast (θ : ℝ) (v : Fin 14 → ℝ) (u y : ℝ) (i : Fin 13)
    (k : Fin 11) (q : Bool) :
    complexTest θ v u i k q y = (meshTest θ v u i k q y:ℂ) := by
  rw [complexTest,receiver_cast,column_cast,←Complex.ofReal_sub,real_phi]
  cases q <;> simp [meshTest,kernelReal,testFactor,V13.Flow.D,V13.Flow.E]

theorem complex_end_cast (θ : ℝ) (v : Fin 14 → ℝ) (u y : ℝ) :
    complexEndpoint θ v u y = (rowPart true (meshFitted θ v) u y:ℂ) := by
  rw [complexEndpoint,receiver_cast,part_cast]
  rfl

theorem stripPhi_bound {z : ℂ} (hz : |z.im| ≤ 0.084) (u : ℝ) :
    ‖complexPhi (z-u)‖ ≤ gauss (z.re-u)*1.005 := by
  rw [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  exact mul_le_mul_of_nonneg_left (gaussian_scale hz) (bell_positive _).le

theorem complex_test_bound (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    StripBound (complexTest θ v u i k q) u where
  analytic z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.1
    exact ((analytic_testFactor hh u q).mul (analytic_phi u)).mul (stripH_analytic ht hv hz i k)
  major z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.2.le
    rw [complexTest,norm_mul,norm_mul]
    refine le_trans ?_ (shifts_bound (hu.trans (by norm_num)) z.re)
    have hp := bell_positive (z.re-u)
    exact mul_le_mul (mul_le_mul (testFactor_size hh hz hu q) (stripPhi_bound hz u)
      (norm_nonneg _) (by positivity)) (stripH_size ht hv hz i k) (norm_nonneg _) (by positivity)

theorem complex_end_bound (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) :
    StripBound (complexEndpoint θ v u) u where
  analytic z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.1
    exact (analytic_endpointFactor hh u).mul (analytic_phi u)
  major z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.2.le
    rw [complexEndpoint,norm_mul]
    refine le_trans ?_ (shifts_bound (hu.trans (by norm_num)) z.re)
    have hi := endpointFactor_size hh hz hu
    exact (mul_le_mul hi (stripPhi_bound hz u) (norm_nonneg _)
      ((norm_nonneg _).trans hi)).trans_eq (by ring)

theorem strip_observation (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    |observe (meshTest θ v u i k q) - ∫ y, meshTest θ v u i k q y| < 1.1/10^10 ∧
    |observe (rowPart true (meshFitted θ v) u) -
      ∫ y, rowPart true (meshFitted θ v) u y| < 1.1/10^10 :=
  ⟨(complex_test_bound ht hv hu i k q).integral hu (fun y => complex_test_cast θ v u y i k q),
   (complex_end_bound ht hv hu).integral hu (fun y => complex_end_cast θ v u y)⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseObservation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ u : ℝ} {v : Fin 14 → ℝ}

theorem continuous_test (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (u : ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) : Continuous (actualTest θ v u i k q) := by
  have hc := fitted_continuous ht hv
  have hd := trueH_continuous ht hv i k
  unfold actualTest
  cases q <;> simp only [kernelReal,V13.Flow.D,V13.Flow.E,gauss,
    Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem test_integrable_real (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) : Integrable (actualTest θ v u i k q) :=
  test_integrable (continuous_test ht hv u i k q)
    (fun y => real_test_bound hu (true_bound ht hv y) (trueH_size ht hv y i k) q)

theorem complete_column (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    |observe (meshTest θ v u i k q) - observe (actualTest θ v u i k q)| < 1/10^9 ∧
    |observe (meshTest θ v u i k q) - ∫ y, actualTest θ v u i k q y| < 1/10^9 := by
  refine complete_observation hu (complex_test_bound ht hv hu i k q)
    (fun y => complex_test_cast θ v u y i k q) (continuous_test ht hv u i k q)
    (fun y => real_test_bound hu (true_bound ht hv y) (trueH_size ht hv y i k) q) ?_
  intro y hy
  exact test_change hu hy (true_bound ht hv y) (posterior_error ht hv hy)
    (column_error ht hv hy i k) (meshH_size ht hv i k) q

/-- Stated for a free function: the kernel then does not unfold the reals. -/
theorem part_form (f : ℝ → ℝ) (u y : ℝ) : rowPart true f u y = forceFactor u y (f y)*gauss (y-u) := rfl
theorem complete_endpoint (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) :
    |observe (rowPart true (meshFitted θ v) u) - observe (rowPart true (fitted θ v) u)| < 1/10^9 ∧
    |observe (rowPart true (meshFitted θ v) u) -
      ∫ y, rowPart true (fitted θ v) u y| < 1/10^9 := by
  have hc := fitted_continuous ht hv
  refine complete_observation hu (complex_end_bound ht hv hu)
    (fun y => complex_end_cast θ v u y) ?_
    (fun y => by rw [part_form]; exact real_end_bound hu (true_bound ht hv y) y) ?_
  · unfold rowPart
    simp only [if_true,forceFactor,gauss]
    fun_prop
  intro y hy
  rw [part_form,part_form]
  exact end_change hu hy (true_bound ht hv y) (mesh_bound ht hv y) (posterior_error ht hv hy)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseMixed -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {w v : Fin 14 → ℝ}

def mixedSignal (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  signalDisk i θ (localCoordinate θ v i z) + (lifted w i:ℂ)

theorem mixed_real (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    mixedSignal θ v w i x = (raised θ w i (pointW (displaced θ v) i x):ℂ) := by
  have hh := real_signal (θ:=θ) (v:=v) i x
  rw [signal,raised,Complex.ofReal_add,add_left_inj] at hh
  rw [mixedSignal,hh,raised,Complex.ofReal_add]

theorem mixed_diff (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) :
    Differentiable ℂ (mixedSignal θ v w i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  unfold mixedSignal localCoordinate back complexNode
  fun_prop

theorem mixed_limit (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (t : ℝ) :
    ‖mixedSignal θ v w i (jouk (circle6 t)) - (phaseCenter θ i:ℂ)‖ < 1.81 ∧
    ‖mixedSignal θ v w i (jouk (circle6 t))‖ ≤ 47 ∧
    |(mixedSignal θ v w i (jouk (circle6 t))).im| ≤ 1.81 := by
  let U := mixedSignal θ v w i (jouk (circle6 t))
  let a := phaseCenter θ i
  have hz := (mapped_geometry ht hv i t).1
  have hh := (analytic_cell (disk_real (ht.trans (by norm_num))) (hz.le.trans (by norm_num)) i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ (localCoordinate θ v i (jouk (circle6 t)))-(a:ℂ)‖ < 1.8 at hh
  have he : ‖U-(a:ℂ)‖ < 1.81 := by
    unfold U mixedSignal
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hh,lift_size hw i]
  have ha := center_drift ht i
  rw [←center_zero] at ha
  have h₁ : |a| ≤ 45 := by
    unfold a
    linarith only [(abs_sub_abs_le_abs_sub (phaseCenter θ i) (phaseCenter pinned i)).trans ha,
      (amplitude_start i).1]
  have hd := norm_add_le (U-(a:ℂ)) (a:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
  have hi := (Complex.abs_im_le_norm _).trans he.le
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact ⟨he,hd.trans (by linarith only [he,h₁]),hi⟩

theorem source_cap (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (t : ℝ) :
    ‖complexSource (displaced θ v) i (jouk (circle6 t))‖ < 10^4 := by
  let x := complexNode (displaced θ v) i (jouk (circle6 t))
  have hi : |x.im| < 13.3 := (mapped_geometry ht hv i t).2.2.1
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hi.le 2
  rw [sq_abs] at h₁
  have he : Real.exp (-((x.re^2-x.im^2)/50)) ≤ 81 := by
    refine (Real.exp_le_exp.mpr (by linarith only [h₁,sq_nonneg x.re] :
      -((x.re^2-x.im^2)/50) ≤ 4)).trans ?_
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 4).trans (by norm_num)
  have hp := norm_pos
  have hm := mul_le_mul (show unitFactor/5 ≤ 0.08 by linarith only [density_limit]) he
    (Real.exp_pos _).le (by norm_num)
  rw [source_modulus ht hv,sourceEnvelope]
  exact (mul_le_mul (show spanW (displaced θ v) i/2 ≤ 4.53 by
    linarith only [mapped_span ht hv i]) hm (by positivity) (by norm_num)).trans_lt (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseFinalRule -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {w v : Fin 14 → ℝ}

def mixedIntegral (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :=
  ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, g (raised θ w i x)*sourcePdf x

def mixedMesh (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :=
  ∑ j, ruleCoeff j*sourceW (displaced θ v) i (ruleNode j)*
    g (raised θ w i (pointW (displaced θ v) i (ruleNode j)))

theorem mixed_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :
    mixedIntegral θ v w i g = referenceW (fun t =>
      sourceW (displaced θ v) i t*g (raised θ w i (pointW (displaced θ v) i t))) := by
  let f := fun x => g (x-lifted v i+lifted w i)
  have hh (x) : f (raised θ v i x) = g (raised θ w i x) := by
    simp only [f,raised,add_sub_cancel_right]
  refine Eq.trans ?_ ((moved_change ht hv i f).trans ?_)
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hh,mul_comm]
  simp only [hh]

structure AnalyticColumn (g : ℝ → ℝ) : Prop where
  extension : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x : ℝ, G x = (g x:ℂ)) ∧
    ∀ z : ℂ, ‖z‖ ≤ 47 → |z.im| ≤ 1.81 → ‖G z‖ ≤ 10^20

theorem AnalyticColumn.continuous {g : ℝ → ℝ} (hg : AnalyticColumn g) : Continuous g := by
  obtain ⟨G,hG,hr,_⟩ := hg.extension
  have hh : Continuous (fun x : ℝ => (G x).re) :=
    Complex.continuous_re.comp (hG.continuous.comp Complex.continuous_ofReal)
  simpa only [hr,Complex.ofReal_re] using hh

theorem product_source_rule (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) {f g : ℝ → ℝ}
    (hf : AnalyticColumn f) (hg : AnalyticColumn g) :
    |mixedMesh θ v w i (fun x => f x*g x) - mixedIntegral θ v w i (fun x => f x*g x)| <
    1/10^29 := by
  obtain ⟨F,hF,hf',hBF⟩ := hf.extension
  obtain ⟨G,hG,hg',hBG⟩ := hg.extension
  let U := mixedSignal θ v w i
  let P : ℂ → ℂ := fun z => complexSource (displaced θ v) i z*(F (U z)*G (U z))
  have hU : Differentiable ℂ U := mixed_diff _ _ _ _
  have hP : Differentiable ℂ P := by
    refine Differentiable.mul ?_ ((hF.comp hU).mul (hG.comp hU))
    unfold complexSource complexNode
    fun_prop
  have hb (t) : ‖P (jouk (circle6 t))‖ ≤ 10^44 := by
    obtain ⟨_,h₁,h₂⟩ := mixed_limit ht hv hw i t
    unfold P U
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (source_cap ht hv i t).le
      (mul_le_mul (hBF _ h₁ h₂) (hBG _ h₁ h₂) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans (by norm_num)
  have hh := moved_quadrature hP.differentiableOn hb (by positivity)
  have he (t : ℝ) : (P t).re =
      sourceW (displaced θ v) i t*(f (raised θ w i (pointW (displaced θ v) i t))*
      g (raised θ w i (pointW (displaced θ v) i t))) := by
    unfold P U
    rw [real_source,mixed_real,hf',hg',←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [he] at hh
  rw [mixed_change ht hv]
  simpa only [mixedMesh,discreteW,mul_assoc,show (10:ℝ)^44/10^73=1/10^29 by norm_num] using hh

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseRowsSize -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

theorem source_test_factor (hu : ‖u‖ ≤ 47) (hi : |u.im| ≤ 1.81) (hh : |h y| ≤ 45)
    (q : Bool) :
    ‖testFactor q (h y) y u‖ ≤ 1+100*(|y-u.re|+1.81) := by
  have ht := (displacement_complex (z:=u) y).trans (add_le_add (le_refl _) hi)
  have he : ‖u-(h y:ℂ)‖ ≤ 100 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  cases q
  · exact he.trans (by linarith only [abs_nonneg (y-u.re)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul he ht (norm_nonneg _) (by norm_num))

theorem source_test_phi (hi : |u.im| ≤ 1.81) (y : ℝ) :
    ‖complexPhi (y-u)‖ ≤ gauss (y-u.re)*9 := by
  rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_sq]
  refine mul_le_mul_of_nonneg_left ?_ (bell_positive _).le
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  refine (Real.exp_le_exp.mpr (by linarith only [hh] : u.im^2/2 ≤ 2)).trans ?_
  rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2).trans (by norm_num)

theorem source_test_bound (hu : ‖u‖ ≤ 47) (hi : |u.im| ≤ 1.81)
    (hh : |h y| ≤ 45) (hH : |H y| ≤ columnMax y) (q : Bool) :
    ‖rowValue q h H u y‖ ≤ 10*shifts u.re y := by
  have hx : |u.re| ≤ 47 := (Complex.abs_re_le_norm u).trans hu
  have ha : ‖testFactor q (h y) y u‖ ≤ 252*(1+|y-u.re|) :=
    (source_test_factor hu hi hh q).trans (by linarith only [abs_nonneg (y-u.re)])
  have hb : ‖complexPhi (y-u)‖ ≤ 10*(gauss (y-u.re)*1.005) :=
    (source_test_phi hi y).trans (by linarith only [bell_positive (y-u.re)])
  rw [rowValue,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul ha (mul_le_mul hb hH (abs_nonneg _) ((norm_nonneg _).trans hb))
    (by positivity) (by positivity)).trans ?_
  linarith only [shifts_bound hx y]

def realG (q : ℝ) (h H : ℝ → ℝ) (u : ℝ) :=
  0.04*q - ∫ y, V13.Flow.D (h y) y u * H y

theorem analytic_g {q : ℝ} (hq : |q| ≤ 10^8) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) :
    AnalyticColumn (realG q h H) := by
  let G := fun z => ((0.04*q:ℝ):ℂ) - ∫ y, rowValue true h H z y
  refine ⟨G, differentiable_const _ |>.sub (analytic_integral true hc hd hh hH),?_,?_⟩
  · intro x
    have he (y : ℝ) : rowValue true h H x y = (V13.Flow.D (h y) y x * H y:ℝ) := by
      rw [rowValue,testFactor,if_pos rfl,←Complex.ofReal_sub y x,real_phi,V13.Flow.D]
      push_cast
      ring
    simp only [G,realG,he,integral_complex_ofReal,Complex.ofReal_sub]
  intro z hu hi
  have hb := norm_integral_le_of_norm_le ((shifts_integral z.re).1.const_mul (10:ℝ))
    (.of_forall fun y => source_test_bound hu hi (hh y) (hH y) true)
  rw [integral_const_mul] at hb
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [hq,hb,(shifts_integral z.re).2]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseVelocity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def along (v : Fin 14 → ℝ) (t : ℝ) := fun k => t*v k

theorem scaled_lift (v : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) :
    lifted (along v t) i = t*lifted v i := by
  simp only [lifted,along,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trial_value (θ : ℝ) (v : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (x : ℝ) :
    val (trialCells θ v i) t x = raised θ (along v t) i x := by
  rw [raised,scaled_lift]
  rfl

theorem trial_density (θ : ℝ) (v : Fin 14 → ℝ) (t y : ℝ) :
    total (trialCells θ v) sourcePdf y 0 t = density θ (along v t) y := by
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
  intro x _
  simp only [V13.Flow.density,zed,trial_value,mul_zero,add_zero]
  exact mul_comm _ _

theorem trial_receiver (θ : ℝ) (v : Fin 14 → ℝ) (t y : ℝ) :
    postAt (trialCells θ v) sourcePdf t y = fitted θ (along v t) y := by
  rw [postAt,receiver,trial_density,fitted]
  congr 1
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
  intro x _
  simp only [inside,V13.Flow.density,zed,trial_value,mul_zero,add_zero,sub_zero,id_eq]
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseIdentity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem bulk_linear (v : Fin 14 → ℝ) (i : Fin 13) (b : Fin 13 → ℝ) :
    (∑ k, scaledVel v k * ∑ l, (qLift l k-qLift i k)/lam k*b l) =
    ∑ l, (lifted v l-lifted v i)*b l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lift_decompose,lift_decompose,←Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unitLift,unitLift,sub_div]
  ring

theorem edge_linear (v : Fin 14 → ℝ) (h₇ : v 7 = 0) (b : Fin 12 → ℝ) :
    (∑ k, scaledVel v k * ((lam k)⁻¹*b (adjacent k))) =
    ∑ j, v j.succ.castSucc*b j := by
  rw [Fin.sum_univ_succAbove (fun j : Fin 12 => v j.succ.castSucc * b j) (6:Fin 12)]
  have hh : v (6:Fin 12).succ.castSucc = 0 := h₇
  rw [hh,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(free_cover k).2.2,scaledVel,adjacent]
  have hp := (lam_pos k).ne'
  field_simp

theorem column_linear (θ : ℝ) (v w : Fin 14 → ℝ) (h₇ : v 7 = 0)
    (b : Fin 13 → ℝ) (e : ℝ → Fin 13 → ℝ) (i : Fin 13) :
    (∑ k, scaledVel v k * column θ w b e i k) =
    (∑ l, (lifted v l-lifted v i)*b l) +
      ∑ j : Fin 12, v j.succ.castSucc *
       (e (displaced θ w j.succ.castSucc) j.castSucc -
        e (displaced θ w j.succ.castSucc) j.succ) := by
  let f (j : Fin 12) := e (displaced θ w j.succ.castSucc) j.castSucc -
        e (displaced θ w j.succ.castSucc) j.succ
  simp only [column,mul_add,Finset.sum_add_distrib,bulk_linear]
  congr 1
  refine Eq.trans ?_ (edge_linear v h₇ f)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f,adjacent,(free_cover k).2.2]

/-- The continuous quantities to which the mesh rows are compared
are the columns of the actual receiver derivative. -/
theorem Hrow_columns (θ : ℝ) (v : Fin 14 → ℝ) (h₇ : v 7 = 0)
    (y t : ℝ) (i : Fin 13) :
    Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t =
      ∑ k, scaledVel v k * trueH θ (along v t) y i k := by
  unfold trueH
  rw [column_linear θ v _ h₇,Hrow]
  have hl (l : Fin 13) : left (trialCells θ v l) t = displaced θ (along v t) l.castSucc := rfl
  have hr (l : Fin 13) : right (trialCells θ v l) t = displaced θ (along v t) l.succ := rfl
  have hq (l : Fin 13) : (trialCells θ v l).q = lifted v l := rfl
  have hv (l : Fin 13) : (trialCells θ v l).vl = v l.castSucc := rfl
  rw [trial_receiver θ v t y,trial_density θ v t y]
  simp only [jumpE,hl,hr,hq,hv,trial_value,add_div,Finset.sum_div]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [exactBulk,filtered,sourceIntegral,drow_identity,←mul_div_assoc]
    refine congrArg (fun a => (lifted v l-lifted v i)*a/density θ (along v t) y)
      (intervalIntegral.integral_congr ?_)
    intro x _
    exact mul_comm _ _
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold exactEdge
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseFinalColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {w v : Fin 14 → ℝ}

def gColumn (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) :=
  realG (unitLift i k) (fitted θ w) (fun y => trueH θ w y i k)

def bulkColumn (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) :=
  if q then gColumn θ w i k else fun _ : ℝ => unitLift i k

theorem unitLift_limit (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) : |unitLift i k| ≤ 10^8 := by
  have hl : (liftBound i:ℝ)*10 ≤ 11*liftScale := by exact_mod_cast (row_file i).2.2
  have hj : qInt i k ≤ liftBound i :=
    Finset.single_le_sum (f:=fun j : Fin 11 => (atIndex (liftRows i) j.val).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hj' : (qInt i k:ℝ) ≤ liftBound i := by exact_mod_cast hj
  have hq : |qLift i k| ≤ 1.1 := by
    rw [q_abs,div_le_iff₀ lift_scale_pos]
    linarith only [hl,hj']
  rw [unitLift,abs_div,abs_of_pos (lam_pos k),div_eq_mul_inv]
  exact (mul_le_mul hq (moved_cut_box ht hv k).2.1.le
    (inv_pos.mpr (lam_pos k)).le (by norm_num)).trans (by norm_num)

theorem bulk_analytic (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) (q : Bool) : AnalyticColumn (bulkColumn θ w i k q) := by
  have hq := unitLift_limit ht hw i k
  cases q
  · refine ⟨fun _ => (unitLift i k:ℂ),differentiable_const _,fun _ => rfl,?_⟩
    intro _ _ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hq.trans (by norm_num)
  exact analytic_g hq (fitted_continuous ht hw) (trueH_continuous ht hw i k)
    (true_bound ht hw) (fun y => trueH_size ht hw y i k)

def profileProduct (θ : ℝ) (w : Fin 14 → ℝ) (q : Bool) (k l : Fin 11) (i : Fin 13) (u : ℝ) :=
  bulkColumn θ w i k q u * gColumn θ w i l u

/-- The test cells and the receiver may move independently. Both matrices are
integrated as analytic products, before taking any node-wise absolute values. -/
theorem final_matrix_pad (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (q : Bool) (k l : Fin 11) :
    |(∑ i, mixedIntegral θ v w i (profileProduct θ w q k l i)) -
      ∑ i, mixedMesh θ v w i (profileProduct θ w q k l i)| < 1/10^24 := by
  rw [abs_sub_comm,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hh (i : Fin 13) :=
    product_source_rule ht hv hw i (bulk_analytic ht hw i k q) (bulk_analytic ht hw i l true)
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => (hh i).le)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseFlow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ t : ℝ} {v : Fin 14 → ℝ}

theorem along_small (hv : ∀ j, |v j| ≤ 0.002) (ht : t ∈ Icc (0:ℝ) 1) (j : Fin 14) :
    |along v t j| ≤ 0.002 := by
  rw [along,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hv j)

theorem real_integrable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (u : ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) :
    Integrable (actualTest θ v u i k q) := by
  have hr := row_integrable q (fitted_continuous ht hv) (trueH_continuous ht hv i k)
    (true_bound ht hv) (fun y => trueH_size ht hv y i k) u
  refine hr.norm.mono' (continuous_test ht hv u i k q).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have he : rowValue q (fitted θ v) (fun s => trueH θ v s i k) u y =
      (actualTest θ v u i k q y:ℂ) := by
    rw [rowValue,←Complex.ofReal_sub y u,real_phi]
    cases q <;> simp [testFactor,actualTest,kernelReal,V13.Flow.D,V13.Flow.E,mul_assoc]
  rw [he,Complex.norm_real]

theorem test_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (q : Bool) (u : ℝ) :
    (∫ y, kernelReal q (postAt (trialCells θ v) sourcePdf t y) y u *
      Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) =
    ∑ k, (∫ y, actualTest θ (along v t) u i k q y)*scaledVel v k := by
  have hi (k : Fin 11) (_ : k ∈ Finset.univ) :
      Integrable (fun y => actualTest θ (along v t) u i k q y*scaledVel v k) :=
    (real_integrable ht (along_small hv ha) u i k q).mul_const _
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [trial_receiver θ v t y,Hrow_columns θ v h₇,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold actualTest
  ring

def bColumn (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (x u : ℝ) :=
  0.04*(u-x)*unitLift i k - ∫ y, actualTest θ v u i k false y

theorem gfield_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (x : ℝ) :
    gfield (n:=12) (trialCells θ v) sourcePdf 0.04 t i x =
    ∑ k, gColumn θ (along v t) i k (raised θ (along v t) i x)*scaledVel v k := by
  let u := raised θ (along v t) i x
  have hh := test_linear ht hv h₇ ha i true u
  change 0.04*lifted v i - (∫ y, V13.Flow.D (postAt (trialCells θ v) sourcePdf t y) y
    (val (trialCells θ v i) t x)*Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) = _
  rw [trial_value]
  simp only [gColumn,realG,sub_mul,Finset.sum_sub_distrib,←mul_assoc]
  refine congrArg₂ (· - ·) ?_ hh
  rw [lift_decompose,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bRow_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (x : ℝ) :
    bRow (n:=12) (trialCells θ v) sourcePdf 0.04 t x (realSignal θ i x) (lifted v i) =
    ∑ k, bColumn θ (along v t) i k x (raised θ (along v t) i x)*scaledVel v k := by
  let u := raised θ (along v t) i x
  have hh := test_linear ht hv h₇ ha i false u
  change 0.04*(val (trialCells θ v i) t x-x)*lifted v i -
    (∫ y, V13.Flow.E (postAt (trialCells θ v) sourcePdf t y) y (val (trialCells θ v i) t x)*
    Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) = _
  rw [trial_value]
  simp only [bColumn,sub_mul,Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ hh
  rw [lift_decompose,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseSeams -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ t : ℝ} {v : Fin 14 → ℝ}

def seamPoint (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  displaced θ w j.succ.castSucc

def seamB (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) (l : Fin 11) :=
  let x := seamPoint θ w j
  bColumn θ w j.castSucc l x (raised θ w j.castSucc x) -
  bColumn θ w j.succ l x (raised θ w j.succ x)

def seamDelta (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  let x := seamPoint θ w j
  let u := raised θ w j.castSucc x
  let U := raised θ w j.succ x
  0.04*(U-u) + (rowSlope 0.04 (fitted θ w) x u*deriv (realSignal θ j.castSucc) x -
    rowSlope 0.04 (fitted θ w) x U*deriv (realSignal θ j.succ) x)

def seamColumn (θ : ℝ) (w : Fin 14 → ℝ) (k l : Fin 11) :=
  seamB θ w (adjacent k) l + if l=k then seamDelta θ w (adjacent k)/lam k else 0

def seamMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :=
  sourcePdf (seamPoint θ v (adjacent k))/lam k*seamColumn θ w k l

theorem seam_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (j : Fin 12) :
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j =
    (∑ l, seamB θ (along v t) j l*scaledVel v l) +
      seamDelta θ (along v t) j*v j.succ.castSucc := by
  let x := seamPoint θ (along v t) j
  unfold bCut
  dsimp only
  rw [trial_value,trial_value]
  have hr : postAt (trialCells θ v) sourcePdf t = fitted θ (along v t) :=
    funext fun y => trial_receiver θ v t y
  rw [hr]
  have he (i : Fin 13) :
      bRow (n:=12) (trialCells θ v) sourcePdf 0.04 t (left (trialCells θ v j.succ) t)
        ((trialCells θ v i).u (left (trialCells θ v j.succ) t)) (trialCells θ v i).q =
      ∑ l, bColumn θ (along v t) i l x (raised θ (along v t) i x)*scaledVel v l :=
    bRow_linear ht hv h₇ ha i x
  rw [he j.castSucc,he j.succ]
  simp only [seamB,seamDelta,sub_mul,Finset.sum_sub_distrib]
  change 0.04*(_ - _)*v j.succ.castSucc + _ - _ + v j.succ.castSucc*(_ - _) = _
  simp only [x,seamPoint,trialCells,left,V13.Flow.cut,displaced,along]
  ring

theorem seam_cover (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (k : Fin 11) :
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t (adjacent k) =
      ∑ l, seamColumn θ (along v t) k l*scaledVel v l := by
  rw [seam_linear ht hv h₇ ha]
  simp only [seamColumn,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [adjacent,(free_cover k).2.2,scaledVel,←mul_assoc,div_mul_cancel₀ _ (lam_pos k).ne']

theorem seam_sum (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    (∑ j, atCut (n:=12) (trialCells θ v) sourcePdf s j*
        bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j) =
      quad11 (seamMatrix θ (along v s) (along v t)) (scaledVel v) := by
  let b := fun j => sourcePdf (seamPoint θ (along v s) j)*
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j
  refine Eq.trans ?_ ((edge_linear v h₇ b).symm.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold b atCut
    rw [mul_comm (sourcePdf _) _,mul_assoc]
    rfl
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold b
  rw [seam_cover ht hv h₇ ha]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold seamMatrix
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseFinite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

abbrev Columns := Fin 13 → Fin 11 → ℝ → ℝ

def pairMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (A B : Columns) (k l : Fin 11) :=
  ∑ i, mixedIntegral θ v w i (fun u => A i k u*B i l u)

theorem weighted_cell (a b : ℝ) (A B : Fin 11 → ℝ → ℝ) (hA : ∀ k, Continuous (A k))
    (hB : ∀ k, Continuous (B k)) (z : Fin 11 → ℝ) :
    (∫ x in a..b, (∑ k, A k x*z k)*(∑ l, B l x*z l)*sourcePdf x) =
    ∑ k, ∑ l, (∫ x in a..b, A k x*B l x*sourcePdf x)*(z k*z l) := by
  let P := fun (k l : Fin 11) (x : ℝ) => A k x*B l x*sourcePdf x*(z k*z l)
  have hc (k l) : Continuous (P k l) := by
    have ha := hA k
    have hb := hB l
    unfold P sourcePdf sourceShape
    fun_prop
  have hi (k) : Continuous (fun x => ∑ l, P k l x) :=
    continuous_finsetSum _ fun l _ => hc k l
  have he (x : ℝ) : (∑ k, A k x*z k)*(∑ l, B l x*z l)*sourcePdf x = ∑ k, ∑ l, P k l x := by
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by unfold P;ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hi k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hc k l).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [←intervalIntegral.integral_mul_const]

theorem finite_pair (θ : ℝ) (v w : Fin 14 → ℝ) (A B : Columns)
    (hA : ∀ i k, Continuous (A i k)) (hB : ∀ i k, Continuous (B i k))
    (z : Fin 11 → ℝ) :
    (∑ i, ∫ x in displaced θ v i.castSucc..displaced θ v i.succ,
      (∑ k, A i k (raised θ w i x)*z k)*(∑ l, B i l (raised θ w i x)*z l)*sourcePdf x) =
    quad11 (pairMatrix θ v w A B) z := by
  have hc (i) := real_continuous θ w i
  have he (i) := weighted_cell (displaced θ v (Fin.castSucc i)) (displaced θ v i.succ)
    (fun k x => A i k (raised θ w i x)) (fun k x => B i k (raised θ w i x))
    (fun k => (hA i k).comp (hc i)) (fun k => (hB i k).comp (hc i)) z
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairMatrix,Finset.sum_mul]
  rfl

theorem quad_add (A B : Fin 11 → Fin 11 → ℝ) (z : Fin 11 → ℝ) :
    quad11 (fun i j => A i j + B i j) z = quad11 A z + quad11 B z := by
  simp only [quad11,add_mul,Finset.sum_add_distrib]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseEnergy -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ a : ℝ} {v w : Fin 14 → ℝ}

def bodyMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (q : Bool) :=
  pairMatrix θ v w (fun i k => bulkColumn θ w i k q) (gColumn θ w)

def sampleMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (q : Bool) (k l : Fin 11) :=
  ∑ i, mixedMesh θ v w i (profileProduct θ w q k l i)

theorem contribution_pad (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (q : Bool) (k l : Fin 11) :
    |bodyMatrix θ v w q k l - sampleMatrix θ v w q k l| ≤ matrixPad :=
  (final_matrix_pad ht hv hw q k l).le

theorem response_identity (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    responseEnergy θ v x a =
    quad11 (bodyMatrix θ (along v x) (along v a) true) (scaledVel v) := by
  refine Eq.trans ?_ (finite_pair θ (along v x) (along v a) _ _
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous)
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous) (scaledVel v))
  unfold responseEnergy pairing
  simp_rw [gfield_linear ht hv h₇ ha]
  rfl

theorem cross_identity (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    crossEnergy θ v x a =
    quad11 (fun k l => bodyMatrix θ (along v x) (along v a) false k l +
      seamMatrix θ (along v x) (along v a) k l) (scaledVel v) := by
  rw [crossEnergy,gram,quad_add,seam_sum ht hv h₇ ha]
  congr 1
  refine Eq.trans ?_ (finite_pair θ (along v x) (along v a) _ _
    (fun i k => (bulk_analytic ht (along_small hv ha) i k false).continuous)
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous) (scaledVel v))
  unfold pairing
  simp_rw [gfield_linear ht hv h₇ ha]
  have he (i : Fin 13) (y : ℝ) : fieldQ (n:=12) (trialCells θ v) i y =
      ∑ k, unitLift i k*scaledVel v k := lift_decompose _ _
  simp_rw [he]
  rfl

def exactNodes (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  gColumn θ w i k (raised θ w i (moveX θ v i j))

def weights (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) :=
  moveM θ v (i,j)

theorem samples_eq (θ : ℝ) (v w : Fin 14 → ℝ) :
    sampleMatrix θ v w true = nodeForm (weights θ v) (exactNodes θ v w) := rfl

theorem samples_cross (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :
    sampleMatrix θ v w false k l =
    ∑ i, ∑ j, weights θ v i j*(unitLift i k*exactNodes θ v w i j l) := rfl

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipsePadding -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ x u : ℝ} {v w : Fin 14 → ℝ} {i : Fin 13}

def errorPad : ℝ := 1/10^9

theorem errorPad_le : errorPad ≤ (1:ℝ)/10^7 := by norm_num [errorPad]

def rawG (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (u : ℝ) :=
  0.04*unitLift i k - observe (meshTest θ w u i k true)

def rawB (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (x u : ℝ) :=
  0.04*(u-x)*unitLift i k - observe (meshTest θ w u i k false)

def rawSlope (θ : ℝ) (w : Fin 14 → ℝ) (x u : ℝ) :=
  0.04*(u-x) + observe (rowPart true (meshFitted θ w) u)

def rawNodes (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  rawG θ w i k (raised θ w i (moveX θ v i j))

def rawUpper (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  |rawNodes θ v w i j k| + errorPad

theorem grid_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (x : ℝ) :
    |gColumn θ w i k u-rawG θ w i k u| ≤ errorPad ∧
    |bColumn θ w i k x u-rawB θ w i k x u| ≤ errorPad ∧
    |rowSlope 0.04 (fitted θ w) x u-rawSlope θ w x u| ≤ errorPad := by
  have h₁ := (complete_column ht hw hu i k true).2
  have h₂ := (complete_column ht hw hu i k false).2
  have h₃ := (complete_endpoint ht hw hu).2
  have h₀ : (1:ℝ)/10^9 ≤ errorPad := by norm_num [errorPad]
  refine ⟨?_,?_,?_⟩
  · rw [gColumn,realG,rawG,sub_sub_sub_cancel_left]
    exact h₁.le.trans h₀
  · rw [bColumn,rawB,sub_sub_sub_cancel_left]
    exact h₂.le.trans h₀
  change |row0 true (fitted θ w) x u - _| ≤ _
  rw [real_row,if_pos rfl,rawSlope,add_sub_add_left_eq_sub,abs_sub_comm]
  exact h₃.le.trans h₀

theorem raw_node_padding (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    |exactNodes θ v w i j k-rawNodes θ v w i j k| ≤ errorPad := by
  have hu : |raised θ w i (moveX θ v i j)| ≤ 45 := by
    rw [raised]
    exact (abs_add_le _ _).trans (by linarith only [lift_size hw i,
      (original_geometry ht (still_inside ht hv i j)).2.1.1])
  exact (grid_padding ht hw hu i k 0).1

theorem raw_node_upper (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    |exactNodes θ v w i j k| ≤ rawUpper θ v w i j k := by
  unfold rawUpper
  linarith only [abs_sub_abs_le_abs_sub (exactNodes θ v w i j k) (rawNodes θ v w i j k),
    raw_node_padding ht hv hw i j k]

theorem endpoint_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (he : edgeOf θ w i x) (k : Fin 11) :
    let t := raised θ w i x
    |bColumn θ w i k x t-rawB θ w i k x t| ≤ errorPad ∧
    |rowSlope 0.04 (fitted θ w) x t-rawSlope θ w x t| ≤ errorPad ∧
    |deriv (realSignal θ i) x| ≤ 0.065 := by
  have hx := (edge_node ht hw he).1
  have hu := (displaced_geometry ht hw hx).2.1.le.trans (by norm_num : (44.99:ℝ) ≤ 45)
  have hh := (grid_padding ht hw hu i k x).2
  exact ⟨hh.1,hh.2,(extension_slope ht hw hx).le⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipsePaddedSeams -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {v w : Fin 14 → ℝ}

def rawSeamB (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) (l : Fin 11) :=
  let x := seamPoint θ w j
  rawB θ w j.castSucc l x (raised θ w j.castSucc x) -
  rawB θ w j.succ l x (raised θ w j.succ x)

def rawSeamDelta (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  let x := seamPoint θ w j
  let u := raised θ w j.castSucc x
  let U := raised θ w j.succ x
  0.04*(U-u) + (rawSlope θ w x u*deriv (realSignal θ j.castSucc) x -
    rawSlope θ w x U*deriv (realSignal θ j.succ) x)

def rawSeamColumn (θ : ℝ) (w : Fin 14 → ℝ) (k l : Fin 11) :=
  rawSeamB θ w (adjacent k) l + if l=k then rawSeamDelta θ w (adjacent k)/lam k else 0

def seamPad (k l : Fin 11) :=
  2*errorPad + if l=k then 0.13*errorPad / lam k else 0

theorem seam_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (k l : Fin 11) :
    |seamColumn θ w k l - rawSeamColumn θ w k l| ≤ seamPad k l := by
  let j := adjacent k
  let x := seamPoint θ w j
  have hm : edgeOf θ w j.castSucc x := Or.inr rfl
  have hp : edgeOf θ w j.succ x := Or.inl rfl
  obtain ⟨h₁,h₂,h₃⟩ := endpoint_padding ht hw hm l
  obtain ⟨h₄,h₅,h₆⟩ := endpoint_padding ht hw hp l
  have hB : |seamB θ w j l-rawSeamB θ w j l| ≤ 2*errorPad := by
    simp only [seamB,rawSeamB]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₄).trans_eq (by ring))
  have hD : |seamDelta θ w j-rawSeamDelta θ w j| ≤ 0.13*errorPad := by
    simp only [seamDelta,rawSeamDelta]
    rw [add_sub_add_left_eq_sub,sub_sub_sub_comm,←sub_mul,←sub_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have he : 0 ≤ errorPad := by norm_num [errorPad]
    exact (add_le_add (mul_le_mul h₂ h₃ (abs_nonneg _) he)
      (mul_le_mul h₅ h₆ (abs_nonneg _) he)).trans_eq (by ring)
  rw [seamColumn,rawSeamColumn,seamPad,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add hB ?_)
  by_cases hl : l=k
  · rw [if_pos hl,if_pos hl,if_pos hl,←sub_div,abs_div,abs_of_pos (lam_pos k)]
    exact div_le_div_of_nonneg_right hD (lam_pos k).le
  rw [if_neg hl,if_neg hl,if_neg hl,sub_self,abs_zero]

def rawCross (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :=
  (∑ i, ∑ j, weights θ v i j*(unitLift i k*rawNodes θ v w i j l)) +
  sourcePdf (seamPoint θ v (adjacent k))/lam k*rawSeamColumn θ w k l

def crossPad (θ : ℝ) (v : Fin 14 → ℝ) (k l : Fin 11) :=
  (∑ i, ∑ j, weights θ v i j*(|unitLift i k| * errorPad)) +
  sourcePdf (seamPoint θ v (adjacent k))/lam k*seamPad k l

theorem cross_padding (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (k l : Fin 11) :
    |sampleMatrix θ v w false k l + seamMatrix θ v w k l - rawCross θ v w k l| ≤
    crossPad θ v k l := by
  rw [samples_cross,seamMatrix,rawCross,crossPad,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hp : 0 < weights θ v i j := (moved_strip ht hv).positive (i,j)
    rw [←mul_sub,←mul_sub,abs_mul,abs_of_pos hp,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (raw_node_padding ht hv hw i j l) (abs_nonneg _)) hp.le
  have hp := div_pos (sourcePdf_pos (seamPoint θ v (adjacent k))) (lam_pos k)
  rw [←mul_sub,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (seam_padding ht hw k l) hp.le

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
