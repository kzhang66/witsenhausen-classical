/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.BoxConclusions
public import Wits.Bridge
public import Wits.SharpContact
public import Wits.V13FiniteLog
import WitsBenchmark.V14Names
public import WitsBenchmark.CP103Essential
public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.P94Bare
public import WitsBenchmark.V14CP98SlabSound


public import WitsBenchmark.Main82Mean

public import WitsBenchmark.Main85Cover


/- Source module: Main83Density -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77.Width
open Parameters Reference
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {a b : ℝ} {f g : ℝ → ℝ}

def ρ (t : ℝ) : ℝ := Central.dens classical t

theorem rho_eq (t : ℝ) :
    ρ t = (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  norm_num [ρ,Central.dens,hc_,classical]

theorem rho_cont : Continuous ρ := by
  simp_rw [show ρ = fun t => (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) from funext rho_eq]
  fun_prop

theorem rho_pos (t : ℝ) : 0 < ρ t := by rw [rho_eq]; positivity

theorem rho_deriv (t : ℝ) : HasDerivAt ρ (-(t/25)*ρ t) t := by
  rw [show ρ = fun t => (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) from funext rho_eq]
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' t).fun_pow 2).fun_neg.div_const 50).exp.const_mul
    ((Real.sqrt (2*Real.pi*25))⁻¹))) (Eq.symm ?_)
  ring

def Q (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in a..b, ρ t * f t

theorem qsub (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Q a b (fun t => f t - g t) = Q a b f - Q a b g := by
  unfold Q
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub ((rho_cont.mul hf).intervalIntegrable _ _)
    ((rho_cont.mul hg).intervalIntegrable _ _)

theorem qadd (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Q a b (fun t => f t + g t) = Q a b f + Q a b g := by
  unfold Q
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((rho_cont.mul hf).intervalIntegrable _ _)
    ((rho_cont.mul hg).intervalIntegrable _ _)

theorem qmul (a b k : ℝ) (f : ℝ → ℝ) :
    Q a b (fun t => k * f t) = k * Q a b f := by
  unfold Q
  simp_rw [mul_left_comm (ρ _) k]
  rw [intervalIntegral.integral_const_mul]

theorem qconst (a b k : ℝ) : Q a b (fun _ => k) = k * Q a b (fun _ => 1) := by
  simpa only [mul_one] using qmul a b k (fun _ => 1)

theorem qnonneg (hab : a ≤ b) (hf : ∀ z ∈ Icc a b, 0 ≤ f z) : 0 ≤ Q a b f :=
  intervalIntegral.integral_nonneg hab (fun z hz => mul_nonneg (rho_pos z).le (hf z hz))

set_option backward.isDefEq.respectTransparency false in
theorem q_raw (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ z in Ioo a b, f z ∂classical.source) = Q a b f := by
  rw [source,gaussianReal_of_var_ne_zero _ classical.Vpos,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Q,intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul]
  rfl

theorem q_mass (hab : a < b) :
    Q a b (fun _ => 1) = classical.source.real (Ioo a b) ∧
    0 < Q a b (fun _ => 1) := by
  have hp : classical.source (Ioo a b) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact (not_le.mpr (sub_pos.mpr hab)) h'
  rw [← q_raw hab.le,setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨rfl,ENNReal.toReal_pos hp (measure_ne_top _ _)⟩

theorem normalized (hab : a < b) (f : ℝ → ℝ) :
    (∫ z, f z ∂ProbabilityTheory.cond classical.source (Ioo a b)) =
    Q a b f / Q a b (fun _ => 1) := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      q_raw hab.le,(q_mass hab).1,measureReal_def,div_eq_inv_mul]

theorem first_sign (hab : a < b) (m : ℝ) (hm : Q a b id = m * Q a b (fun _ => 1)) :
    0 ≤ m * (a+b) := by
  have h : Q a b id = 25 * (ρ a - ρ b) := by
    have he : ∀ t : ℝ, HasDerivAt (fun z => -25 * ρ z) (ρ t * id t) t := by
      intro t
      convert (rho_deriv t).const_mul (-25) using 1
      simp only [id_eq];ring
    unfold Q
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((rho_cont.mul continuous_id).intervalIntegrable _ _)]
    ring
  rw [h] at hm
  have hd := (q_mass hab).2
  rcases le_total 0 (a+b) with h₁|h₁
  · have hr : ρ b ≤ ρ a := by
      rw [rho_eq,rho_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h₁])) (by positivity)
    exact mul_nonneg (nonneg_of_mul_nonneg_left (by rw [← hm]; linarith) hd) h₁
  have hr : ρ a ≤ ρ b := by
    rw [rho_eq,rho_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) h₁])) (by positivity)
  exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonpos_left (by rw [← hm];linarith) hd) h₁

end Wits.Gaussian.V14.Staircase.Central77.Width
end
end

/- Source module: Main83Bilateral_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77.Width
open Parameters Reference
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option Elab.async false
variable {a b : ℝ}

theorem q_reflected (a b : ℝ) (f : ℝ → ℝ) :
    Q (-b) (-a) f = Q a b (fun t => f (-t)) := by
  unfold Q
  rw [← intervalIntegral.integral_comp_neg (a:=a) (b:=b)]
  simp_rw [show ∀ t, ρ (-t) = ρ t by intro t;rw [rho_eq,rho_eq,neg_sq]]

theorem mean_reflected (hab : a < b) :
    arcMean classical id (-b) (-a) = -arcMean classical id a b := by
  unfold arcMean
  rw [normalized (neg_lt_neg hab),normalized hab,q_reflected,q_reflected,
      show (fun t : ℝ => id (-t)) = (fun t => (-1:ℝ)*id t) by funext t;simp,
      qmul,neg_one_mul,neg_div]




end Wits.Gaussian.V14.Staircase.Central77.Width
end
end

/- Source module: Main85Reflect -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x a y b z : ℝ}

theorem trace_enclosure (ht : T ∈ p.canonical) (w : AtSwitch p S T x a y b z) :
    T y-leftSignal T y ∈ Ioo (5.932:ℝ) 7.222 := by
  have hj := w.junction
  have f := inverse_fixed ht hj.pair.1 (hj.lower a ⟨le_rfl,hj.cut.1⟩)
  have g := inverse_fixed ht hj.pair.2.1 (hj.higher b ⟨hj.cut.2,le_rfl⟩)
  have l := w.leftArc.growth a y w.leftArc.order.1.le w.leftArc.order.2 le_rfl
  have r := w.rightArc.growth y b le_rfl w.rightArc.order.1 w.rightArc.order.2.le
  rw [w.leftArc.endpoints.2,w.rightArc.endpoints.1]
  rw [f] at l
  rw [g] at r
  exact ⟨by linarith only [hj.close.2.2.1,l.2,r.2],by linarith only [hj.close.2.2.2,l.1,r.1]⟩

theorem flip_mean (S : ℝ → ℝ) (hxy : x < y) :
    arcMean classical (Remote.flipLaw S) x y = -arcMean classical S (-y) (-x) := by
  unfold arcMean
  rw [Width.normalized hxy,Width.normalized (neg_lt_neg hxy),Width.q_reflected,
    Width.q_reflected (f:=fun _ => 1),
    show Remote.flipLaw S = fun t => (-1:ℝ)*S (-t) by funext t;simp [Remote.flipLaw],
    Width.qmul,neg_one_mul,neg_div]

theorem flip_box {m n : ℝ} (h : MeanBox y m n) : MeanBox (-y) (-n) (-m) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [neg_sub_neg]; exact h.gap
  · rw [show -y-(-n + -m)/2 = -(y-(m+n)/2) by ring,abs_neg]
    exact h.offset
  · rw [neg_sub_neg]; exact h.right
  rw [neg_sub_neg]; exact h.left

/-- Consecutive jumps are defined using all modifications on null sets. -/
structure Neighbors85 (S : ℝ → ℝ) (x y z : ℝ) : Prop where
  left : y-x ∈ Ioo (4.85:ℝ) 8.15
  right : z-y ∈ Ioo (4.85:ℝ) 8.15
  prev : Irremovable classical S x
  jump : Irremovable classical S y
  nextCut : Irremovable classical S z
  leftClear : ∀ t ∈ Ioo x y, ¬ Irremovable classical S t
  rightClear : ∀ t ∈ Ioo y z, ¬ Irremovable classical S t

theorem reflected_neighbors (w : Neighbors85 (Remote.flipLaw S) x y z) :
    Neighbors85 S (-z) (-y) (-x) := by
  have aux {t : ℝ} (h : Irremovable classical (Remote.flipLaw S) t) :
      Irremovable classical S (-t) := by
    have h' := reverse_irremovable h
    rwa [show Remote.flipLaw (Remote.flipLaw S) = S by funext t;simp [Remote.flipLaw]] at h'
  refine ⟨by rw [neg_sub_neg];exact w.right,by rw [neg_sub_neg];exact w.left,
    aux w.nextCut,aux w.jump,aux w.prev,?_,?_⟩
  · intro t h hi
    exact w.rightClear (-t) ⟨by linarith only [h.2],by linarith only [h.1]⟩ (reverse_irremovable hi)
  intro t h hi
  exact w.leftClear (-t) ⟨by linarith only [h.2],by linarith only [h.1]⟩ (reverse_irremovable hi)

end Wits.Gaussian.V14.Staircase.Central77
end
end
