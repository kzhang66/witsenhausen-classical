/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP66SourceData_T
public import WitsBenchmark.CP51CellE
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import WitsBenchmark.V14PhasePackLink
public import WitsBenchmark.CP52Digits
public import WitsBenchmark.CP56WideFields

public import WitsBenchmark.CP54Pure_T

/- Source module: CP73Static -/
@[expose] public section

/-! Transfer E.18 full nominal jump and extended-cell hypotheses to the
strictly smaller moving set of E.19. No numerical threshold is inferred
from a bound on a subset. All indices of interior cuts are zero based. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters V13.FixedPath
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false

variable {p : Parameters} {m n : ℕ} {sel : Fin n → Fin m} {c : Fin n → ℝ}
    {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {t L η ζ : ℝ}
    {pin : Fin m} {tracked : Fin (m+1) → Prop}

structure FullRows (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (pin : Fin m)
    (tracked : Fin (m+1) → Prop) (η ζ : ℝ) : Prop where
  gradient : TrialCost.score p L (basic a P t) < η
  jumps : (∑ i : Fin m, if i = pin then 0 else
    dens p (a i.succ.castSucc) * staticJump p L a P t i ^ 2) < ζ ^ 2
  strip : ∀ i, tracked i → ∀ x ∈ Icc (a i.castSucc-0.45) (a i.succ+0.45),
    |staticSlope p L a P t i x| < 5e-11

theorem FullRows.select (h : FullRows p L a P t pin tracked η ζ)
    (hi : Function.Injective sel) (hp : ∀ j, sel j ≠ pin)
    (hc : ∀ j, c j = a (idx sel j)) (ht : ∀ i, mobile sel i → tracked i) :
    StaticChecks p L a P t sel c η ζ := by
  refine ⟨h.gradient.le,?_,fun i hm x hx => (h.strip i (ht i hm) x hx).le⟩
  let f (i : Fin m) := if i = pin then 0 else
    dens p (a i.succ.castSucc) * staticJump p L a P t i ^ 2
  have hh : (∑ i ∈ Finset.univ.image sel, f i) ≤ ∑ i, f i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    unfold f
    split
    · exact le_rfl
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  rw [Finset.sum_image hi.injOn] at hh
  refine le_trans ?_ (hh.trans h.jumps.le)
  apply Finset.sum_le_sum
  intro j _
  unfold f
  rw [if_neg (hp j),hc j]
  exact le_rfl

theorem short_mobile :
    ∀ i : Fin 12, mobile shortSel i ↔ i ≠ 0 ∧ i ≠ 11 := by
  unfold mobile
  decide +kernel

theorem wide_mobile : ∀ i : Fin 13, mobile longSel i := by
  unfold mobile
  decide +kernel

theorem short_full (θ : ℝ)
    (h : FullRows p 44 (short θ) Arc.cells (Arc.argument θ) 5
      (fun i => i ≠ 0 ∧ i ≠ 11) η ζ) :
    StaticChecks p 44 (short θ) Arc.cells (Arc.argument θ) shortSel (shortCuts θ) η ζ := by
  have hi : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
  have hj : ∀ i, Rows.Twelve.free i = idx shortSel i := by decide +kernel
  exact h.select (sel:=shortSel) (fun i j => hi i j) (by decide +kernel)
    (fun i => congrArg (short θ) (hj i)) (fun i => (short_mobile i).mp)

theorem wide_full (θ : ℝ)
    (h : FullRows p 49.4 (wide θ) Wide13.cells (Wide13.argument θ) 6
      (fun _ => True) η ζ) :
    StaticChecks p 49.4 (wide θ) Wide13.cells (Wide13.argument θ) longSel (wideCuts θ) η ζ :=
  h.select (sel:=longSel) long_inj (by decide +kernel)
    (fun i => congrArg (wide θ) (long_indices i)) (by intros;trivial)

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Outer.Debit Moving Moving.Trial
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false

def full12 (t η ζ : ℝ) :=
  FullRows classical 44 (Moving.Trial.short t) Outer.Arc.cells (Outer.Arc.argument t) 5
    (fun i => i ≠ 0 ∧ i ≠ 11) η ζ

def full13 (t : ℝ) :=
  FullRows classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t) 6
    (fun _ => True) 3e-12 3e-12

theorem full_to_arc
    (first : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (next : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (phase+0.070)) :
    StaticChecks classical 44 (Moving.Trial.short t) Outer.Arc.cells (Outer.Arc.argument t)
      shortSel (shortCuts t) (arcEta t) (arcZeta t) := by
  apply short_full
  rcases le_or_gt t phase with h|h
  · rw [arcEta,arcZeta,if_pos h,if_pos h]
    exact first t ⟨ht.1,h⟩
  rw [arcEta,arcZeta,if_neg (not_le.mpr h),if_neg (not_le.mpr h)]
  exact next t ⟨h.le,ht.2⟩

theorem full_to_wide (rows : ∀ t, |t-phase| ≤ 0.12 → full13 t)
    (t : ℝ) (ht : |t-phase| ≤ 0.12) :
    StaticChecks classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t)
      longSel (wideCuts t) 3e-12 3e-12 :=
  wide_full t (rows t ht)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

/- Source module: CP76ArcAnchor -/
@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.ArcEdge
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {x d : ℝ}

def edge (x : ℝ) := (1+|x|)*Real.exp (0.001*x^2)*gauss x
def comparable (x : ℝ) := (1.003/40000)*polyMajor 0 (0.9988*x)

theorem edge_positive (x : ℝ) : 0 < edge x := by
  exact mul_pos (by positivity) (bell_positive _)

theorem edge_bound (x : ℝ) : edge x ≤ comparable x := by
  have he : Real.exp (0.001*x^2)*gauss x ≤ gauss (0.9988*x) := by
    rw [gauss,gauss,mul_left_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [sq_nonneg x])) norm_pos.le
  rw [edge,comparable,poly_eq,sub_zero,mul_assoc,←mul_assoc (1.003/40000)]
  refine mul_le_mul ?_ he (by exact mul_nonneg (Real.exp_pos _).le (bell_positive _).le)
    (by positivity)
  have h := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at h
  linarith only [h,sq_nonneg x]

theorem integral : Integrable edge ∧ (∫ x, edge x) ≤ 2.01 := by
  have h : (∫ x, comparable x) = (1.003/40000)*(|((0.9988:ℝ)⁻¹)| * 80000) := by
    unfold comparable
    rw [integral_const_mul,Measure.integral_comp_mul_left (polyMajor 0) (0.9988:ℝ),
      (major_integral 0).2,smul_eq_mul]
  have hn : Integrable comparable := by
    by_contra he
    rw [integral_undef he] at h
    norm_num at h
  have he : Continuous edge := by unfold edge gauss;fun_prop
  have hh : Integrable edge := hn.mono' he.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (edge_positive _)]
    exact edge_bound x)
  exact ⟨hh,(integral_mono hh hn (fun x => edge_bound x)).trans (by rw [h,abs_of_pos (by positivity)];norm_num)⟩

end Wits.Gaussian.V14.Phase.Ellipse.Motion.ArcEdge
end

end
section
-- WarmHead.lean
section
/-! Endpoint of the twelve-cell phase family. Chebyshev values and rates
at +1 are integer expressions before scaling. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Debit
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000
set_option Elab.async false
set_option autoImplicit false

def power (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::C => ((k:ℤ)^2)*c + power (k+1) C

def size (f : List ℤ → ℤ) : Polynomial → ℕ
  | [] => 0
  | c::C => (f c).natAbs + size f C

theorem sources : ∀ i : Fin 12,
    size List.sum (cells i) ≤ 45*scale ∧
    100*size (power 0) (cells i)*200000000000000000 ≤
      139*scale*329462462351828166 := by decide +kernel

def sumSeven (f : List ℤ → ℤ) (k : ℕ) : Polynomial → ℕ
  | [] => 0
  | c::C => 7^k*(f c).natAbs + sumSeven f (k+1) C

theorem disks : ∀ i : Fin 12,
    sumSeven List.sum 0 (cells i) ≤ 47*scale ∧
    100*sumSeven List.sum 1 (cells i).tail ≤ 181*scale ∧
    sumSeven (power 0) 0 (cells i)*200000000000000000 ≤
      3*scale*329462462351828166 ∧
    10*((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ 122*(scale:ℤ) := by decide +kernel

theorem arg_end : argument phase = 1 := by norm_num [argument,phase]

theorem zero_eval (C : List ℤ) (k : ℕ) :
    evaluate 1 ordinate k C = ordinate C.sum := by
  induction C generalizing k with
  | nil => simp [evaluate,ordinate]
  | cons c C ih =>
    rw [evaluate,List.sum_cons,ih,cheb_one]
    unfold ordinate
    push_cast
    ring

theorem aux_end (k : ℕ) : aux k 1 = k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [aux]
  | one => norm_num [aux]
  | more k hl hr =>
    rw [aux,hl,hr]
    push_cast
    ring

theorem slope_end (C : List ℤ) (k : ℕ) : slope k C 1 = ordinate (power k C) := by
  induction C generalizing k with
  | nil => simp [power,ordinate,slope]
  | cons c C ih =>
    rw [power,slope,ih,aux_end]
    unfold ordinate
    push_cast
    ring

def ds (j : Fin 13) := ordinate (power 0 (cuts j))*factor
def dz (i : Fin 12) (z : ℝ) :=
  evaluate z (fun c => ordinate (power 0 c)) 0 (cells i)*factor
def xs (j : Fin 13) := ordinate (cuts j).sum
def ys (i : Fin 12) (z : ℝ) :=
  evaluate z (fun c : List ℤ => ordinate c.sum) 0 (cells i)

theorem center (i : Fin 12) (z : ℝ) : trial (cells i) (argument phase) z = ys i z := by
  rw [trial,arg_end,show evaluate 1 ordinate 0 = (fun c : List ℤ => ordinate c.sum) from
    funext (fun C => zero_eval C 0)]
  rfl

theorem edge (j : Fin 13) : location j (argument phase) = xs j := by
  rw [location,curve,arg_end,zero_eval]
  rfl

theorem rate_end (C : List ℤ) :
    HasDerivAt (fun θ => curve C (argument θ)) (ordinate (power 0 C)*factor) phase := by
  have h := (evaluate_derivative 0 C (argument phase)).comp phase (rate phase)
  rw [arg_end,slope_end] at h
  exact h

theorem velocity_end (C : Polynomial) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun θ => evaluate z (evaluate (argument θ) ordinate 0) k C)
      (evaluate z (fun c => ordinate (power 0 c)) k C*factor) phase := by
  induction C generalizing k with
  | nil => simp only [evaluate,zero_mul];exact hasDerivAt_const _ _
  | cons c C ih =>
    simp only [evaluate,add_mul,mul_assoc]
    exact ((rate_end c).const_mul (cheb k z)).add (ih (k+1))

theorem size_bound (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |evaluate z (fun c => ordinate (f c)) k C| ≤ ((size f C:ℕ):ℝ)/(scale:ℝ) := by
  induction C generalizing k with
  | nil => simp [size,evaluate]
  | cons c C ih =>
    rw [size,Nat.cast_add,add_div,evaluate]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (k+1))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cheb_bounded k hz)).trans (ordinate_le _)

theorem signal_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |ys i z| ≤ 45 := by
  apply (size_bound List.sum (cells i) 0 hz).trans
  rw [div_le_iff₀ (by norm_num [scale])]
  exact_mod_cast (sources i).1

theorem speed_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |dz i z| ≤ 1.39 := by
  rw [dz,abs_mul,abs_of_pos (show 0 < factor by norm_num [factor])]
  apply (mul_le_mul_of_nonneg_right (size_bound (power 0) (cells i) 0 hz)
    (show 0 ≤ factor by norm_num [factor])).trans
  have h := (Nat.cast_le (α:=ℝ)).mpr (sources i).2
  unfold scale at h
  push_cast at h
  norm_num [scale,factor]
  linarith only [h]

theorem cut_bound (j : Fin 13) : |ds j| < 1.34 := by
  have h := cut_speed (θ:=phase) (by norm_num [phase]) j
  have he : deriv (fun θ => location j (argument θ)) phase = ds j := (rate_end (cuts j)).deriv
  rwa [he] at h

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmContour.lean
section
/-! Complex bounds for the twelve endpoint polynomials. Only the circle
used by the source quadrature estimate is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Debit
set_option maxRecDepth 29000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false

def basisC : ℕ → ℂ → ℂ
 | 0,_ => 1
 | 1,z => z
 | k+2,z => 2*z*basisC (k+1) z - basisC k z

theorem smooth_basis (k : ℕ) : Differentiable ℂ (basisC k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more k h₁ h₂ =>
    rw [show basisC (k+2) = fun z => 2*z*basisC (k+1) z - basisC k z from funext fun _ => by rw [basisC]]
    exact (((differentiable_const _).mul differentiable_id).mul h₂).sub h₁

theorem real_basis (k : ℕ) (x : ℝ) : basisC k x = (cheb k x:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basisC,cheb]
  | one => simp [basisC,cheb]
  | more k h₁ h₂ =>
    rw [basisC,recur,h₁,h₂]
    push_cast
    rfl

theorem seven (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3.1) : ‖basisC k z‖ ≤ 7^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basisC]
  | one => rw [basisC,pow_one];exact hz.trans (by norm_num)
  | more k h₁ h₂ =>
    rw [basisC]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) h₂
      (norm_nonneg _) (by norm_num)) h₁).trans ?_
    rw [pow_succ _ (k+1),pow_succ]
    linarith only [show 0 ≤ (7:ℝ)^k by positivity]

def contour (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) (z : ℂ) :=
  match C with
  | [] => 0
  | c::D => basisC k z * (ordinate (f c):ℂ) + contour f D (k+1) z

theorem contour_diff (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) :
    Differentiable ℂ (contour f C k) := by
  induction C generalizing k with
  | nil => exact differentiable_const _
  | cons c C ih => exact ((smooth_basis k).mul (differentiable_const _)).add (ih (k+1))

theorem contour_real (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) (x : ℝ) :
    contour f C k x = (evaluate x (fun c => ordinate (f c)) k C:ℂ) := by
  induction C generalizing k with
  | nil => simp [contour,evaluate]
  | cons c C ih =>
    rw [contour,evaluate,real_basis,ih]
    push_cast
    rfl

theorem contour_size (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖contour f C k z‖ ≤ ((sumSeven f k C:ℕ):ℝ)/(scale:ℝ) := by
  induction C generalizing k with
  | nil => simp [contour,sumSeven]
  | cons c C ih =>
    rw [contour,sumSeven,Nat.cast_add,add_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (ih (k+1))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_div_assoc]
    exact mul_le_mul (seven k hz) (ordinate_le _) (abs_nonneg _) (by positivity)

theorem imaginary (f : List ℤ → ℤ) (C : Polynomial) (z : ℂ) :
    (contour f C 0 z).im = (contour f C.tail 1 z).im := by
  cases C <;> simp [contour,basisC]

def Uc (i : Fin 12) (z : ℂ) := contour List.sum (cells i) 0 z
def Vc (i : Fin 12) (z : ℂ) := contour (power 0) (cells i) 0 z * (factor:ℂ)

theorem complex_values (i : Fin 12) (x : ℝ) :
    Uc i x = (ys i x:ℂ) ∧ Vc i x = (dz i x:ℂ) := by
  rw [Uc,Vc,ys,dz,contour_real,contour_real,Complex.ofReal_mul]
  exact ⟨rfl,rfl⟩

theorem complex_disc (i : Fin 12) {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖Uc i z‖ ≤ 47 ∧ |(Uc i z).im| ≤ 1.81 ∧ ‖Vc i z‖ ≤ 3 := by
  obtain ⟨ha,hb,hc,_⟩ := disks i
  refine ⟨(contour_size List.sum (cells i) 0 hz).trans ?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num [scale])]
    exact_mod_cast ha
  · rw [Uc,imaginary]
    apply (Complex.abs_im_le_norm _).trans
    apply (contour_size List.sum (cells i).tail 1 hz).trans
    rw [div_le_iff₀ (by norm_num [scale])]
    have h := (Nat.cast_le (α:=ℝ)).mpr hb
    push_cast at h
    linarith only [h]
  rw [Vc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < factor by norm_num [factor])]
  apply (mul_le_mul_of_nonneg_right (contour_size (power 0) (cells i) 0 hz)
    (show 0 ≤ factor by norm_num [factor])).trans
  have h := (Nat.cast_le (α:=ℝ)).mpr hc
  unfold scale at h
  push_cast at h
  norm_num [factor,scale]
  linarith only [h]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
section
-- WarmTwelvePhase.lean
section
/-! A frozen decoder at any admissible phase. Comparison against this
decoder gives the first derivative of the actual refitted price. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a θ : ℝ}
def receiver (a : ℝ) := V13.Flow.postAt (C a) (dens classical) 0

theorem fitted_signal (ha : Allowed a) :
    Gaussian.post ((mu classical 44).map (U a)) = receiver a := by
  have hsig : Measurable (U a) := meas _ (fun i => (smooth _ _ _ i).continuous)
  have hh := posterior (by norm_num : (0:ℝ)<44) (valid ha) (blocks a)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at hh
  refine Eq.trans ?_ hh
  funext y
  rw [conditional_expectation hsig]
  simp only [V13.FixedPath.post,V13.FixedPath.mass,V13.FixedPath.avg,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,sub_zero]

theorem ordered_at (ha : Allowed a) (i : Fin 12) :
    V13.Flow.left (C a i) 0 < V13.Flow.right (C a i) 0 :=
  (valid ha).ordered 0 (by norm_num) i

theorem receiver_cont (ha : Allowed a) : Continuous (receiver a) :=
  V13.Flow.posterior_continuous (continuous_dens rfl) positive (ordered_at ha)

theorem receiver_bound (ha : Allowed a) : ∃ B, 0 ≤ B ∧ ∀ y, |receiver a y| ≤ B := by
  obtain ⟨B,_,hd,hh⟩ := V13.Flow.nearby (C a) (continuous_dens (p:=classical) rfl) (ordered_at ha)
  have h := hh _ (Metric.mem_ball_self hd)
  exact ⟨B,zero_le_one.trans h.large,V13.Flow.receiver_bound (continuous_dens rfl) positive h⟩

theorem risk_cont (ha : Allowed a) : ContDiff ℝ 1 (R (receiver a)) := by
  have he : R (receiver a) = V13.Flow.rowPrice 0 (receiver a) 0 := by
    funext v
    rw [translated _ (receiver_cont ha).measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hd := V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha) 0 0
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun v => (hd v).differentiableAt,?_⟩
  rw [show deriv (V13.Flow.rowPrice 0 (receiver a) 0) =
    fun v => 2*V13.Flow.rowSlope 0 (receiver a) 0 v from funext (fun v => (hd v).deriv)]
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr (fun v => ?_)
  have h := V13.Flow.continuous_slope (continuous_dens rfl) positive (ordered_at ha) 0 0 v
  exact h.comp (f:=fun w : ℝ => ((0:ℝ),w)) (by fun_prop)

def density (a : ℝ) (i : Fin 12) (θ z : ℝ) :=
  span i θ * (row 0.04 (R (receiver a)) (X i θ z) (V i θ z) * dens classical (X i θ z))
def slopeDensity (a : ℝ) (i : Fin 12) (θ z : ℝ) :=
  fderiv ℝ (Function.uncurry (density a i)) (θ,z) ((1:ℝ),(0:ℝ))
def price (a θ : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, density a i θ z
def speedPrice (a : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity a i a z

theorem density_smooth (ha : Allowed a) (i : Fin 12) :
    ContDiff ℝ 1 (Function.uncurry (density a i)) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hl := (short_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (short_cont i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => span i p.1) := by
    simp only [span,div_eq_mul_inv]
    exact (hr.sub hl).mul contDiff_const
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => mid i p.1) := by
    simp only [mid,div_eq_mul_inv]
    exact (hr.add hl).mul contDiff_const
  have hx : ContDiff ℝ 1 (Function.uncurry (X i)) := (hs.mul contDiff_snd).add hm
  have hv := V_smooth i
  exact hs.mul (((contDiff_const.mul ((hv.sub hx).pow 2)).add
    ((risk_cont ha).comp hv)).mul (hf.comp hx))

theorem density_derivative (ha : Allowed a) (i : Fin 12) (θ z : ℝ) :
    HasDerivAt (fun t => density a i t z) (slopeDensity a i θ z) θ := by
  have h := ((density_smooth ha i).differentiable one_ne_zero (θ,z)).hasFDerivAt
  exact h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ z))

theorem branch_derivative (ha : Allowed a) (i : Fin 12) :
    HasDerivAt (fun θ => ∫ z in (-1:ℝ)..1, density a i θ z)
      (∫ z in (-1:ℝ)..1, slopeDensity a i a z) a := by
  have hd : Continuous (Function.uncurry (slopeDensity a i)) :=
    ((density_smooth ha i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (density_smooth ha i).continuous hd (density_derivative ha i) a (-1) 1

theorem price_rate (ha : Allowed a) : HasDerivAt (price a) (speedPrice a) a :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun i θ => ∫ z in (-1:ℝ)..1, density a i θ z)
    (fun i _ => branch_derivative ha i)

theorem valid_fit (ha : Allowed a) (θ : ℝ) : Admissible (mu classical 44) (U θ) (receiver a) := by
  obtain ⟨M,h⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C θ)
    (fun _ => short θ) 0
  rw [initial] at h
  have hx : ∀ᵐ x ∂mu classical 44, |x| ≤ 44 := by
    filter_upwards [ae_restrict_mem (μ:=classical.source)
      (measurableSet_Icc (a:=(-44:ℝ)) (b:=44))] with x hw
    exact abs_le.mpr hw
  obtain ⟨B,_,hB⟩ := receiver_bound ha
  have hm := (receiver_cont ha).measurable
  refine ⟨h.first,hm,?_,finite_estimation (B:=max M B)
    h.first hm (h.bounds.mono fun _ hh => hh.1.trans (le_max_left _ _))
    (fun y => (hB y).trans (le_max_right _ _))⟩
  exact V13.FixedPath.average_integrable (effort_data h (by norm_num) hx)
    (F:=fun w => w.1^2) (by fun_prop)

theorem frozen_cost (ha : Allowed a) (hθ : Allowed θ) :
    J (mu classical 44) 0.04 (U θ) (receiver a) = price a θ := by
  have hs := valid_fit ha θ
  rw [finite_J_row hs]
  exact price_law hθ (row 0.04 (R (receiver a)))
    ((hs.effort.const_mul 0.04).add hs.est.integral_prod_left)

theorem actual_cost (ha : Allowed a) : price12 classical a = price a a := by
  rw [←frozen_cost ha ha,←fitted_signal ha]
  rfl

theorem actual_rate (ha : Allowed a) (hd : DifferentiableAt ℝ (price12 classical) a) :
    deriv (price12 classical) a = speedPrice a := by
  have hn : ∀ᶠ θ in 𝓝 a, Allowed θ := by
    unfold Allowed
    rw [eventually_all]
    exact fun i => (isOpen_lt continuous_const
      ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous)).mem_nhds (ha i)
  have hm : IsLocalMax (fun t => price12 classical t - price a t) a := by
    change ∀ᶠ t in 𝓝 a, price12 classical t - price a t ≤ price12 classical a - price a a
    rw [actual_cost ha,sub_self]
    filter_upwards [hn] with t ht
    rw [sub_nonpos,←frozen_cost ha ht]
    exact finite_refit (restricted classical (by norm_num : (0:ℝ)<44)) (valid_fit ha t) _
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub (price_rate ha)))

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmLiteral.lean
section
/-! Literal integrals for the independent price comparison at d. The
normalised coordinate is fixed in the derivative. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem pin_ok : Allowed phase := short_width (by norm_num [phase]) (by norm_num [phase])
def h := receiver phase
def widthRate (i : Fin 12) := (ds i.succ-ds i.castSucc)/2
def midRate (i : Fin 12) := (ds i.succ+ds i.castSucc)/2
def xRate (i : Fin 12) (z : ℝ) := widthRate i*z + midRate i
def q (i : Fin 12) (z : ℝ) :=
  widthRate i/span i phase - X i phase z * xRate i z / 25
def costAt (u : ℝ) := ∫ y, (u-h y)^2 * V13.Flow.gauss (y-u)
def changeAt (u v r : ℝ) :=
  ∫ y, V13.Flow.gauss (y-u) * ((r+(y-u)*v)*(u-h y)^2+2*v*(u-h y))
def costCell (i : Fin 12) (z : ℝ) :=
  let x := X i phase z
  let u := ys i z
  span i phase * ((0.04*(u-x)^2 + costAt u) * dens classical x)
def rateCell (i : Fin 12) (z : ℝ) :=
  let x := X i phase z
  let u := ys i z
  span i phase * ((0.04 * (q i z * (u-x)^2 + 2*(u-x)*(dz i z-xRate i z)) +
    changeAt u (dz i z) (q i z)) * dens classical x)

theorem growth : ∃ B, 0 ≤ B ∧ ∀ y, |h y| ≤ 2*|y|+B := by
  obtain ⟨B,hb,hh⟩ := receiver_bound pin_ok
  exact ⟨B,hb,fun y => (hh y).trans (le_add_of_nonneg_left (by positivity))⟩

theorem loss_eq (u : ℝ) : costAt u = R h u := by
  have hh : Continuous h := receiver_cont pin_ok
  rw [translated _ hh.measurable,costAt]
  simp only [V13.Flow.gauss_eq]

theorem loss_rate (u v r : ℝ) :
    changeAt u v r = r*R h u + v*(unitFactor*∫ y, riskD h u y) := by
  obtain ⟨B,hb,hg⟩ := growth
  have hh : Continuous h := receiver_cont pin_ok
  have hv : Integrable (riskD h u) := by
    refine (riskMaj_int B u).mono' ?_ (.of_forall fun y => riskD_bound hb hg (by norm_num))
    apply Continuous.aestronglyMeasurable
    unfold riskD W
    fun_prop
  have hc : Integrable (fun y => (u-h y)^2 * V13.Flow.gauss (y-u)) := by
    simp only [V13.Flow.gauss_eq]
    exact translated_int _ hh.measurable (R_integrable hh hb hg u)
  rw [←loss_eq,costAt,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (hc.const_mul r) ((hv.const_mul unitFactor).const_mul v),changeAt]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [V13.Flow.gauss,riskD,W,neg_div]
  ring

theorem pdf_rate (x : ℝ) : HasDerivAt (dens classical) (-x/25 * dens classical x) x := by
  rw [show dens classical = fun t => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(t^2)/50)
    from funext (dens_eq rfl)]
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 50).exp).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹/5)) (Eq.symm ?_)
  ring

theorem width_rate (i : Fin 12) : HasDerivAt (span i) (widthRate i) phase :=
  ((rate_end (cuts i.succ)).sub (rate_end (cuts i.castSucc))).div_const 2

theorem physical_rate (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => X i θ z) (xRate i z) phase := by
  have hm : HasDerivAt (mid i) (midRate i) phase :=
    ((rate_end (cuts i.succ)).add (rate_end (cuts i.castSucc))).div_const 2
  exact ((width_rate i).mul_const z).add hm

theorem profile_rate (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => V i θ z) (dz i z) phase := velocity_end (cells i) 0 z

theorem signal_eq (i : Fin 12) (z : ℝ) : V i phase z = ys i z := center i z

theorem costCell_eq (i : Fin 12) (z : ℝ) : density phase i phase z = costCell i z := by
  simp only [density,signal_eq,costCell,loss_eq,row,h]

theorem rateCell_eq (i : Fin 12) (z : ℝ) : slopeDensity phase i phase z = rateCell i z := by
  have hx := physical_rate i z
  have hv := profile_rate i z
  have hf := (pdf_rate (X i phase z)).comp phase hx
  obtain ⟨B,hb,hg⟩ := growth
  have hr := (risk_derivative (show Continuous h from receiver_cont pin_ok) hb hg
    (V i phase z)).comp phase hv
  have hc := (((hv.fun_sub hx).fun_pow 2).const_mul 0.04).fun_add hr
  have he := (density_derivative pin_ok i phase z).unique ((width_rate i).fun_mul (hc.fun_mul hf))
  rw [he]
  have hw : span i phase ≠ 0 := by unfold span; linarith only [pin_ok i]
  simp only [Function.comp_def,signal_eq,rateCell,loss_rate,q,row,h,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  field_simp
  ring

def priceTrial := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, costCell i z
def rateTrial := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, rateCell i z

theorem price_literal : price12 classical phase = priceTrial := by
  rw [actual_cost pin_ok]
  simp only [price,priceTrial,costCell_eq]

theorem rate_literal (hd : DifferentiableAt ℝ (price12 classical) phase) :
    deriv (price12 classical) phase = rateTrial := by
  rw [actual_rate pin_ok hd]
  simp only [speedPrice,rateTrial,rateCell_eq]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmBounds.lean
section
/-! Real node bounds at the endpoint, including the logarithmic
derivative of the source density times the interval Jacobian. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem blend {u v A z : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (hz : |z| ≤ 1) :
    |(u-v)/2*z+(u+v)/2| ≤ A := by
  have hl : 0 ≤ 1-z := sub_nonneg.mpr (abs_le.mp hz).2
  have hr : 0 ≤ 1+z := by linarith only [(abs_le.mp hz).1]
  rw [show (u-v)/2*z+(u+v)/2 = (1+z)*(u/2)+(1-z)*(v/2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hl,abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hu hr,mul_le_mul_of_nonneg_left hv hl]

theorem center_bound (j : Fin 13) : |short phase j| ≤ 44 := by
  have hm : Monotone (short phase) :=
    Fin.monotone_iff_le_succ.mpr fun i => by linarith only [pin_ok i]
  have hl := hm (Fin.zero_le j)
  have hr : short phase j ≤ short phase 12 := hm (Fin.le_last _)
  rw [(short_ends phase).1] at hl
  rw [(short_ends phase).2] at hr
  exact abs_le.mpr ⟨hl,hr⟩

theorem physical_bounds (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) :
    |X i phase z| ≤ 44 ∧ |xRate i z| ≤ 1.34 ∧ |widthRate i| ≤ 1.34 := by
  have hr := (cut_bound i.succ).le
  have hl := (cut_bound i.castSucc).le
  refine ⟨blend (center_bound i.succ) (center_bound i.castSucc) hz,blend hr hl hz,?_⟩
  rw [widthRate,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (ds i.succ) (ds i.castSucc),hl,hr]

theorem q_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |q i z| < 6 := by
  obtain ⟨hx,hv,hw⟩ := physical_bounds i hz
  have hp : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
  have hs : 0 < span i phase := by linarith only [hp]
  have hh : |widthRate i / span i phase| ≤ 2.68 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [hp,hw]
  apply (abs_sub _ _).trans_lt
  rw [abs_div (X i phase z * xRate i z),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25)]
  linarith only [hh,mul_le_mul hx hv (abs_nonneg _) (by norm_num)]

theorem real_nodes (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) :
    |X i phase z| ≤ 44 ∧ |xRate i z| < 9 ∧ |ys i z| ≤ 45 ∧ |dz i z| < 3 ∧ |q i z| < 6 := by
  obtain ⟨hx,hv,_⟩ := physical_bounds i hz
  exact ⟨hx,hv.trans_lt (by norm_num),signal_bound i hz,
    (speed_bound i hz).trans_lt (by norm_num),q_bound i hz⟩

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmRiskContour.lean
section
/-! Two Gaussian row transforms provide holomorphic extensions for the
price and its derivative at the decoder fitted to the true source. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem bounded_signal (x : ℝ) : |U phase x| ≤ 45 := by
  by_cases hc : ∃ i : Fin 12, x ∈ Ioc (short phase i.castSucc) (short phase i.succ)
  · obtain ⟨i,hi⟩ := hc
    rw [U,one_cell (valid pin_ok) (blocks phase) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hi]
    rw [u,center]
    apply signal_bound
    have hp : 0 < short phase i.succ - short phase i.castSucc := by linarith only [pin_ok i]
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hi.1,hi.2]
  push_neg at hc
  simp only [U,assemble,indicator_of_notMem (hc _),Finset.sum_const_zero,abs_zero]
  norm_num

theorem h_cont : Continuous h := receiver_cont pin_ok

theorem h_bound (y : ℝ) : |h y| ≤ 45 := by
  have hm : Measurable (U phase) := meas _ (fun i => (smooth _ _ _ i).continuous)
  let ν := (mu classical 44).map (U phase)
  have he : ∀ᵐ t ∂ν, |t| ≤ 45 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
      (.of_forall bounded_signal)
  have hi : Integrable (W y) ν := by
    apply (integrable_const (1:ℝ)).mono' (Wcont y).aestronglyMeasurable
    exact .of_forall fun u => by rw [Real.norm_eq_abs,abs_of_pos (Wpos y u)];exact Wle y u
  have hz : 0 ≤ Z ν y := integral_nonneg fun u => (Wpos y u).le
  rw [h,receiver,←show Gaussian.post ν = V13.Flow.postAt (C phase) (dens classical) 0 from
    fitted_signal pin_ok,Gaussian.post]
  by_cases hp : Z ν y = 0
  · rw [hp,div_zero,abs_zero];norm_num
  rw [abs_div,abs_of_pos (lt_of_le_of_ne hz (Ne.symm hp)),div_le_iff₀ (lt_of_le_of_ne hz (Ne.symm hp)),
    ←Real.norm_eq_abs,Z,←integral_const_mul,M]
  refine norm_integral_le_of_norm_le (hi.const_mul 45) ?_
  filter_upwards [he] with u hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos y u)]
  exact mul_le_mul_of_nonneg_right hu (Wpos y u).le

open Phase.Ellipse
def column (s : Bool) (y : ℝ) := if s then h y else 1
def Jc (d s : Bool) (z : ℂ) := ∫ y, Phase.Ellipse.rowValue d h (column s) z y
def Ic (d : Bool) (z : ℂ) := z * Jc d false z - Jc d true z
def priceC (z : ℂ) := Ic false z
def derivC (z : ℂ) := Ic true z + Jc false false z

theorem column_cont (s : Bool) : Continuous (column s) := by
  cases s
  · exact continuous_const
  exact h_cont

theorem column_cap (s : Bool) (y : ℝ) : |column s y| ≤ columnMax y := by
  apply le_trans _ (columnMax_large y)
  cases s
  · norm_num [column]
  exact (h_bound y).trans (by norm_num)

theorem row_int (d s : Bool) (z : ℂ) : Integrable (Phase.Ellipse.rowValue d h (column s) z) :=
  row_integrable d h_cont (column_cont s) h_bound (column_cap s) z

theorem Jc_diff (d s : Bool) : Differentiable ℂ (Jc d s) :=
  analytic_integral d h_cont (column_cont s) h_bound (column_cap s)

theorem Ic_diff (d : Bool) : Differentiable ℂ (Ic d) :=
  (differentiable_id.mul (Jc_diff d false)).sub (Jc_diff d true)

theorem cost_diff : Differentiable ℂ priceC := Ic_diff false

theorem rate_diff : Differentiable ℂ derivC := (Ic_diff true).add (Jc_diff false false)

theorem Jc_bound (d s : Bool) {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖Jc d s z‖ ≤ 1e19 := by
  have hb := norm_integral_le_of_norm_le ((shifts_integral z.re).1.const_mul (10:ℝ))
    (.of_forall fun y => source_test_bound hz hi (h_bound y) (column_cap s y) d)
  rw [integral_const_mul] at hb
  exact hb.trans (by linarith only [(shifts_integral z.re).2])

theorem Ic_bound (d : Bool) {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖Ic d z‖ ≤ 4.8e20 := by
  unfold Ic
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul hz (Jc_bound d false hz hi) (norm_nonneg _) (by norm_num))
    (Jc_bound d true hz hi)).trans (by norm_num)

theorem cost_bound {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖priceC z‖ ≤ 4.8e20 := Ic_bound false hz hi

theorem rate_bound {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖derivC z‖ ≤ 5e20 :=
  (norm_add_le _ _).trans ((add_le_add (Ic_bound true hz hi)
    (Jc_bound false false hz hi)).trans (by norm_num))

theorem cost_real (r : ℝ) : priceC r = (costAt r:ℂ) := by
  rw [priceC,Ic,Jc,Jc,←integral_const_mul,
    ←integral_sub ((row_int false false r).const_mul (r:ℂ)) (row_int false true r),
    costAt,←integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Phase.Ellipse.rowValue,column,testFactor,Bool.false_eq_true,if_false,if_true,←Complex.ofReal_sub,
    V13.FixedPath.real_phi]
  push_cast
  ring

theorem rate_real (r : ℝ) : derivC r = ((unitFactor * ∫ y, riskD h r y:ℝ):ℂ) := by
  have hi : Integrable (fun y => (r:ℂ)*Phase.Ellipse.rowValue true h (column false) r y -
      Phase.Ellipse.rowValue true h (column true) r y) :=
    ((row_int true false r).const_mul (r:ℂ)).sub (row_int true true r)
  rw [derivC,Ic,Jc,Jc,Jc,←integral_const_mul,
    ←integral_sub ((row_int true false r).const_mul (r:ℂ)) (row_int true true r),
    ←integral_add hi
      (row_int false false r),←integral_const_mul,←integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Phase.Ellipse.rowValue,column,testFactor,Bool.false_eq_true,if_false,if_true,←Complex.ofReal_sub,
    V13.FixedPath.real_phi,V13.Flow.gauss,riskD,W,neg_div]
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmComplexCosts.lean
section
/-! Analytic continuation of the true fitted price and its phase rate
in the source coordinate, with an explicit circle bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion
def left (i : Fin 12) := short phase i.castSucc
def right (i : Fin 12) := short phase i.succ
def Xc (i : Fin 12) (z : ℂ) := affine (left i) (right i) z
def Yc (i : Fin 12) (z : ℂ) := (widthRate i:ℂ)*z + (midRate i:ℂ)
def Qc (i : Fin 12) (z : ℂ) :=
  ((widthRate i/span i phase:ℝ):ℂ) - Xc i z * Yc i z / 25
def Pc (i : Fin 12) (z : ℂ) := Moving.Matrix.jac (left i) (right i) z *
  (((0.04:ℝ):ℂ)*(Uc i z - Xc i z)^2 + priceC (Uc i z))
def Dc (i : Fin 12) (z : ℂ) := Moving.Matrix.jac (left i) (right i) z *
  (((0.04:ℝ):ℂ)*(Qc i z * (Uc i z-Xc i z)^2 +
    2*(Uc i z-Xc i z)*(Vc i z-Yc i z)) +
      (Qc i z * priceC (Uc i z) + Vc i z * derivC (Uc i z)))

theorem Xc_real (i : Fin 12) (z : ℝ) : Xc i z = (X i phase z:ℂ) := by
  simp only [Xc,affine,left,right,X,span,mid,Complex.ofReal_add,Complex.ofReal_mul]

theorem Yc_real (i : Fin 12) (z : ℝ) : Yc i z = (xRate i z:ℂ) := by
  simp only [Yc,xRate,Complex.ofReal_add,Complex.ofReal_mul]

theorem Qc_real (i : Fin 12) (z : ℝ) : Qc i z = (q i z:ℂ) := by
  rw [Qc,Xc_real,Yc_real,q]
  push_cast
  rfl

theorem jac_real (i : Fin 12) (z : ℝ) :
    Moving.Matrix.jac (left i) (right i) z =
      ((span i phase * dens classical (X i phase z):ℝ):ℂ) := by
  rw [Moving.Matrix.jac_real (p:=classical) rfl,Moving.Matrix.mapped,add_comm (left i) (right i)]
  rfl

theorem Pc_real (i : Fin 12) (z : ℝ) : Pc i z = (costCell i z:ℂ) := by
  rw [Pc,jac_real,(complex_values i z).1,Xc_real,cost_real,costCell]
  push_cast
  ring

theorem Dc_real (i : Fin 12) (z : ℝ) : Dc i z = (rateCell i z:ℂ) := by
  simp only [Dc,jac_real,Qc_real,Yc_real,Xc_real,(complex_values i z).1,(complex_values i z).2,
    cost_real,rate_real,rateCell,loss_rate,loss_eq]
  push_cast
  ring

theorem Uc_diff (i : Fin 12) : Differentiable ℂ (Uc i) := contour_diff _ _ _

theorem Vc_diff (i : Fin 12) : Differentiable ℂ (Vc i) :=
  (contour_diff _ _ _).mul (differentiable_const _)

theorem Xc_diff (i : Fin 12) : Differentiable ℂ (Xc i) := by unfold Xc affine;fun_prop

theorem Yc_diff (i : Fin 12) : Differentiable ℂ (Yc i) := by unfold Yc;fun_prop

theorem Qc_diff (i : Fin 12) : Differentiable ℂ (Qc i) :=
  (differentiable_const _).sub (((Xc_diff i).mul (Yc_diff i)).div_const _)

theorem Pc_diff (i : Fin 12) : Differentiable ℂ (Pc i) := by
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  exact ((differentiable_const _).mul (((Uc_diff i).sub (Xc_diff i)).pow 2)).add
    (cost_diff.comp (Uc_diff i))

theorem Dc_diff (i : Fin 12) : Differentiable ℂ (Dc i) := by
  have he := (Uc_diff i).sub (Xc_diff i)
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  exact ((differentiable_const _).mul
    (((Qc_diff i).mul (he.pow 2)).add (((differentiable_const _).mul he).mul
      ((Vc_diff i).sub (Yc_diff i))))).add
        (((Qc_diff i).mul (cost_diff.comp (Uc_diff i))).add
          ((Vc_diff i).mul (rate_diff.comp (Uc_diff i))))

theorem lengths (i : Fin 12) : left i < right i ∧ right i - left i < 13.1 := by
  constructor
  · unfold left right;linarith only [pin_ok i]
  change location i.succ (argument phase) - location i.castSucc (argument phase) < _
  rw [edge,edge,xs,xs,ordinate,ordinate]
  have he := (Int.cast_le (R:=ℝ)).mpr (disks i).2.2.2
  unfold scale at he ⊢
  push_cast at he ⊢
  linarith only [he]

theorem physical_circle (i : Fin 12) {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖Xc i z‖ ≤ 70 ∧ ‖Yc i z‖ ≤ 6 ∧ ‖Qc i z‖ ≤ 25 := by
  have hspan : |span i phase| ≤ 6.55 := by
    have ha := lengths i
    unfold left right at ha
    rw [span,abs_le]
    constructor <;> linarith only [ha.1,ha.2]
  have hmid : |mid i phase| ≤ 44 := by
    have h₁ := abs_le.mp (center_bound i.succ)
    have h₂ := abs_le.mp (center_bound i.castSucc)
    rw [mid,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hx : ‖Xc i z‖ ≤ 70 := by
    change ‖(span i phase:ℂ)*z + (mid i phase:ℂ)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul hspan hz (norm_nonneg _) (by norm_num)) hmid).trans (by norm_num)
  obtain ⟨_,hv,hw⟩ := physical_bounds i (z:=0) (by norm_num)
  rw [xRate,mul_zero,zero_add] at hv
  have hy : ‖Yc i z‖ ≤ 6 := by
    unfold Yc
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul hw hz (norm_nonneg _) (by norm_num)) hv).trans (by norm_num)
  refine ⟨hx,hy,?_⟩
  have hh : |widthRate i/span i phase| ≤ 3 := by
    have hp : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
    have hs : 0 < span i phase := by linarith only [hp]
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [hp,hw]
  unfold Qc
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_mul,Complex.norm_ofNat]
  linarith only [hh,mul_le_mul hx hy (norm_nonneg _) (by norm_num)]

theorem circle_costs (i : Fin 12) (t : ℝ) :
    ‖Pc i (jouk (circle56 t))‖ ≤ 1e28 ∧ ‖Dc i (jouk (circle56 t))‖ ≤ 1e28 := by
  let z := jouk (circle56 t)
  have hz : ‖z‖ ≤ 3.1 := circle_radius t
  obtain ⟨hu,hi,hv⟩ := complex_disc i hz
  obtain ⟨hx,hy,hq⟩ := physical_circle i hz
  have hj : ‖Moving.Matrix.jac (left i) (right i) z‖ ≤ 1e4 :=
    (Moving.Matrix.jac_bound (lengths i).1 (lengths i).2 t).le
  have he : ‖Uc i z - Xc i z‖ ≤ 117 :=
    (norm_sub_le _ _).trans ((add_le_add hu hx).trans (by norm_num))
  have hf : ‖Vc i z - Yc i z‖ ≤ 9 :=
    (norm_sub_le _ _).trans ((add_le_add hv hy).trans (by norm_num))
  have he₂ := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hk : ‖((0.04:ℝ):ℂ)‖ ≤ 0.04 := by norm_num
  constructor
  · rw [Pc,norm_mul]
    apply le_trans (b:=1e4*(0.04*117^2+4.8e20))
    · refine mul_le_mul hj ((norm_add_le _ _).trans (add_le_add ?_ (cost_bound hu hi)))
        (norm_nonneg _) (by norm_num)
      rw [norm_mul,norm_pow]
      exact mul_le_mul hk he₂ (sq_nonneg _) (by norm_num)
    norm_num
  rw [Dc,norm_mul]
  apply le_trans (b:=1e4*(0.04*(25*117^2+2*117*9)+(25*4.8e20+3*5e20)))
  · refine mul_le_mul hj ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
    · rw [norm_mul]
      refine mul_le_mul hk ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
      · rw [norm_mul,norm_pow]
        exact mul_le_mul hq he₂ (sq_nonneg _) (by norm_num)
      rw [norm_mul,norm_mul,Complex.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hf (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hq (cost_bound hu hi) (norm_nonneg _) (by norm_num))
      (mul_le_mul hv (rate_bound hu hi) (norm_nonneg _) (by norm_num))
  norm_num

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmSourceTotals.lean
section
/-! The actual price and rate differ from the sums over the 576 source
nodes by at most 4e-42 each. The receiver in both sums is still the true
fitted receiver. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion

def sourceSum (f : Fin 12 → ℝ → ℝ) :=
  ∑ i : Fin 12, ∑ j : Fin 48, V13.FixedPath.ruleCoeff j * f i (V13.FixedPath.ruleNode j)
def sourceCost := sourceSum costCell
def sourceRate := sourceSum rateCell

theorem summed_error {F : Fin 12 → ℂ → ℂ} {f : Fin 12 → ℝ → ℝ}
    (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ i t, ‖F i (jouk (circle56 t))‖ ≤ 1e28)
    (he : ∀ i x, F i (x:ℝ) = (f i x:ℂ)) :
    |sourceSum f - ∑ i, ∫ z in (-1:ℝ)..1, f i z| ≤ 4e-42 := by
  have hs (i : Fin 12) : |discrepancy V13.FixedPath.ruleNode V13.FixedPath.ruleCoeff (f i)| ≤
      3e-43 := by
    have h := error56 ((hd i).differentiableOn) (hb i) (by norm_num)
    have hk := h.1.trans_lt h.2
    simp only [he,Complex.ofReal_re] at hk
    exact hk.le.trans (by norm_num)
  rw [sourceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)).trans ?_
  norm_num

theorem cost_nodes : |sourceCost - price12 classical phase| ≤ 4e-42 := by
  rw [price_literal]
  exact summed_error Pc_diff (fun i t => (circle_costs i t).1) Pc_real

theorem rate_nodes (hd : DifferentiableAt ℝ (price12 classical) phase) :
    |sourceRate - deriv (price12 classical) phase| ≤ 4e-42 := by
  rw [rate_literal hd]
  exact summed_error Dc_diff (fun i t => (circle_costs i t).2) Dc_real

theorem cost_needed (hc : 0.16692231009554076480961826810 ≤ sourceCost) :
    1.17127e-16 ≤ price12 classical phase - benchmark := by
  linarith only [hc,Reference.Rule.Block.Half.full_scaled.2,(abs_le.mp cost_nodes).2]

theorem rate_needed (hd : DifferentiableAt ℝ (price12 classical) phase)
    (hr : sourceRate ∈ Icc (2.60e-16:ℝ) 2.601999999999e-16) :
    deriv (price12 classical) phase ∈ Icc (0:ℝ) 2.602e-16 := by
  obtain ⟨hh,hl⟩ := abs_le.mp (rate_nodes hd)
  constructor <;> linarith only [hh,hl,hr.1,hr.2]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
section
-- WarmEnvelope.lean
section
/-! A single integrable envelope for the two normal moments. Unlike a
uniform error in y, this bound survives integration of the derivative
over the whole real line. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def bell (y : ℝ) := V13.Flow.gauss ((1/100)*y)
def majorant (y : ℝ) := (1+|y|)*bell y

theorem gauss_pos (z : ℝ) : 0 < V13.Flow.gauss z := mul_pos norm_pos (Real.exp_pos _)
theorem bell_pos (y : ℝ) : 0 < bell y := gauss_pos _

theorem gauss_envelope (y u : ℝ) (hu : |u| ≤ 47) :
    V13.Flow.gauss (y-u) ≤ 3*bell y := by
  have h1 : ((1/100:ℝ)*y)^2 ≤ 2+(y-u)^2 := by
    have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hq
    linarith only [hq,sq_nonneg (y-2*u),sq_nonneg (y-u)]
  have hh : Real.exp (-((y-u)^2/2)) ≤
      3*Real.exp (-(((1/100:ℝ)*y)^2/2)) := by
    apply le_trans (b:=Real.exp 1*Real.exp (-(((1/100:ℝ)*y)^2/2)))
    · rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [h1]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  rw [bell,V13.Flow.gauss,V13.Flow.gauss,mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left hh norm_pos.le

theorem majorant_bound : Integrable majorant ∧ (∫ y, majorant y) ≤ 40000 := by
  let U := Phase.Ellipse.Motion.ArcEdge.edge
  have hv : Integrable (fun y : ℝ => U ((1/100:ℝ)*y)) :=
    (integrable_comp_mul_left_iff U (by norm_num : (1/100:ℝ) ≠ 0)).mpr
      Phase.Ellipse.Motion.ArcEdge.integral.1
  have hh (y : ℝ) : |majorant y| ≤ 100*U ((1/100:ℝ)*y) := by
    have hs : 1+|y| ≤ 100*(1+|(1/100:ℝ)*y|) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/100)]
      linarith only []
    have he := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : (0:ℝ) ≤ 0.001*((1/100:ℝ)*y)^2))
      (by positivity : (0:ℝ) ≤ 100*(1+|(1/100:ℝ)*y|))
    rw [mul_one] at he
    rw [majorant,abs_of_pos (mul_pos (by positivity) (bell_pos _))]
    exact (mul_le_mul_of_nonneg_right (hs.trans he) (bell_pos _).le).trans_eq
      (by unfold U Phase.Ellipse.Motion.ArcEdge.edge bell;ring)
  have hi : Integrable majorant := by
    apply (hv.const_mul (100:ℝ)).mono' _ (.of_forall fun y => by
      rw [Real.norm_eq_abs];exact hh y)
    apply Continuous.aestronglyMeasurable
    unfold majorant bell V13.Flow.gauss
    fun_prop
  refine ⟨hi,(integral_mono hi (hv.const_mul (100:ℝ))
    (fun y => (le_abs_self _).trans (hh y))).trans ?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left U,smul_eq_mul]
  have hu : (∫ u, U u) ≤ 2.01 := Phase.Ellipse.Motion.ArcEdge.integral.2
  norm_num
  linarith only [hu]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmRefit.lean
section
/-! Compare the continuous posterior with the 48-point posterior. The
integrand is centered at the continuous fit, so its true mass is zero.
The estimate is absolute and holds at every real observation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion
def projected (y u : ℝ) := (u-h y)*V13.Flow.gauss (y-u)
def projectedRow (y : ℝ) (i : Fin 12) (z : ℝ) :=
  span i phase * (projected y (ys i z) * dens classical (X i phase z))
def projectedC (y : ℝ) (i : Fin 12) (z : ℂ) :=
  Moving.Matrix.jac (left i) (right i) z * ((Uc i z - (h y:ℂ))*
    V13.FixedPath.complexPhi ((y:ℂ)-Uc i z))

theorem smooth_projected (y : ℝ) (i : Fin 12) :
    Differentiable ℂ (projectedC y i) := by
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  apply ((Uc_diff i).sub (differentiable_const _)).mul
  have hs := Uc_diff i
  unfold V13.FixedPath.complexPhi
  fun_prop

theorem projected_bound (y t : ℝ) (i : Fin 12) :
    ‖projectedC y i (jouk (circle56 t))‖ ≤ 3e7*bell y := by
  obtain ⟨hu,hi,_⟩ := complex_disc i (Phase.Ellipse.Motion.circle_radius t)
  have hx := (Complex.abs_re_le_norm _).trans hu
  have hg := (source_test_phi hi y).trans
    (mul_le_mul_of_nonneg_right (gauss_envelope y _ hx) (by norm_num))
  have he : ‖Uc i (jouk (circle56 t)) - (h y:ℂ)‖ ≤ 92 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,h_bound y]
  have hj := (Moving.Matrix.jac_bound (lengths i).1 (lengths i).2 t).le
  rw [projectedC,norm_mul,norm_mul]
  exact (mul_le_mul hj (mul_le_mul he hg (norm_nonneg _) (by norm_num))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans
    (by linarith only [bell_pos y])

theorem projected_real (y : ℝ) (i : Fin 12) (z : ℝ) :
    projectedC y i z = (projectedRow y i z:ℂ) := by
  rw [projectedC,jac_real,(complex_values i z).1,←Complex.ofReal_sub y,
    V13.FixedPath.real_phi,projectedRow,projected]
  push_cast
  ring

theorem projected_zero (y : ℝ) :
    (∑ i : Fin 12, ∫ z in (-1:ℝ)..1, projectedRow y i z) = 0 := by
  obtain ⟨_,hu⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C phase)
    (fun _ => short phase) 0
  rw [initial] at hu
  have hi (F : ℝ → ℝ) (hc : Continuous F) :
      Integrable (fun x => F (U phase x)) (mu classical 44) :=
    V13.FixedPath.average_integrable hu (F:=fun w => F w.1) (hc.comp continuous_fst)
  have hc : Continuous (fun u => V13.Flow.gauss (y-u)) := by unfold V13.Flow.gauss;fun_prop
  have hm := hi _ hc
  have hz : 0 < ∫ x, V13.Flow.gauss (y-U phase x) ∂mu classical 44 := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (gauss_pos _).le) hm).mpr
    rw [show Function.support (fun x => V13.Flow.gauss (y-U phase x)) = univ from
      Set.eq_univ_of_forall (fun x => (gauss_pos _).ne')]
    rw [mu,Measure.restrict_apply_univ]
    exact bot_lt_iff_ne_bot.mpr (restricted classical (by norm_num : (0:ℝ)<44))
  have hfit : h y = (∫ x, U phase x * V13.Flow.gauss (y-U phase x) ∂mu classical 44) /
      (∫ x, V13.Flow.gauss (y-U phase x) ∂mu classical 44) := by
    change receiver phase y = _
    rw [←fitted_signal pin_ok,conditional_expectation hu.first]
  have hs := price_law pin_ok (fun _ => projected y)
    (hi (projected y) (by unfold projected; exact (continuous_id.sub continuous_const).mul hc))
  simp only [signal_eq] at hs
  refine hs.symm.trans ?_
  simp only [projected,sub_mul]
  have hv : Integrable (fun x => U phase x * V13.Flow.gauss (y-U phase x)) (mu classical 44) :=
    hi _ (continuous_id.mul hc)
  rw [integral_sub hv (hm.const_mul (h y)),
    integral_const_mul,hfit,div_mul_cancel₀ _ hz.ne',sub_self]

theorem projected_sum (y : ℝ) : |sourceSum (projectedRow y)| ≤ 2e-62*bell y := by
  have hs (i : Fin 12) :
      |discrepancy V13.FixedPath.ruleNode V13.FixedPath.ruleCoeff (projectedRow y i)| ≤
        1e-63*bell y := by
    have hv := error56 (smooth_projected y i).differentiableOn
      (fun t => projected_bound y t i) (mul_pos (by norm_num) (bell_pos y))
    have hk := hv.1.trans_lt hv.2
    simp only [projected_real,Complex.ofReal_re] at hk
    exact hk.le.trans (by linarith only [bell_pos y])
  rw [←sub_zero (sourceSum _),←projected_zero y,sourceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [bell_pos y]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmPosterior.lean
section
/-! The finite posterior uses 576 source samples and remains uniformly
bounded. The density factor is kept on the receiver difference. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse.Motion
abbrev Site := Fin 12 × Fin 48

def z (k : Site) := V13.FixedPath.ruleNode k.2
def value (k : Site) := ys k.1 (z k)
def mass (k : Site) :=
  V13.FixedPath.ruleCoeff k.2 * (span k.1 phase * dens classical (X k.1 phase (z k)))
def joint (k : Site) (y : ℝ) := mass k * V13.Flow.gauss (y-value k)
def prob (y : ℝ) := ∑ k, joint k y
def first (y : ℝ) := ∑ k, value k * joint k y
def g (y : ℝ) := first y / prob y

theorem z_size (k : Site) : |z k| ≤ 1 := (nodes k.2).2.le

theorem value_size (k : Site) : |value k| ≤ 45 := signal_bound k.1 (z_size k)

theorem mass_pos (k : Site) : 0 < mass k := by
  have hs : 0 < span k.1 phase := by unfold span;linarith only [pin_ok k.1]
  exact mul_pos (lt_trans (by norm_num) (nodes k.2).1) (mul_pos hs (positive _))

theorem joint_pos (k : Site) (y : ℝ) : 0 < joint k y := mul_pos (mass_pos _) (gauss_pos _)

theorem prob_pos (y : ℝ) : 0 < prob y :=
  Finset.sum_pos (fun k _ => joint_pos k y) Finset.univ_nonempty

theorem g_cont : Continuous g := by
  have hj (k : Site) : Continuous (joint k) := by unfold joint V13.Flow.gauss;fun_prop
  have hp : Continuous prob := continuous_finsetSum _ (fun k _ => hj k)
  have hh : Continuous first :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (hj k))
  exact hh.div hp (fun y => (prob_pos y).ne')

theorem g_bound (y : ℝ) : |g y| ≤ 45 := by
  rw [g,abs_div,abs_of_pos (prob_pos y),div_le_iff₀ (prob_pos y),prob,Finset.mul_sum,first]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_pos (joint_pos k y)]
  exact mul_le_mul_of_nonneg_right (value_size k) (joint_pos _ _).le

theorem centered (y : ℝ) :
    sourceSum (projectedRow y) = (g y - h y) * prob y := by
  rw [g,sub_mul,div_mul_cancel₀ _ (prob_pos y).ne',first,prob,Finset.mul_sum,
    ←Finset.sum_sub_distrib,Fintype.sum_prod_type]
  unfold sourceSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [projectedRow,projected,joint,mass,value,z]
  ring

theorem weighted (y : ℝ) :
    |g y - h y| * prob y ≤ 2e-62*bell y := by
  have hh := projected_sum y
  rwa [centered,abs_mul,abs_of_pos (prob_pos y)] at hh

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmPerturb.lean
section
/-! Integrate the weighted posterior error. One estimate handles both
the price and the phase derivative, over all observations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def phaseV (k : Site) := dz k.1 (z k)
def phaseQ (k : Site) := q k.1 (z k)
def factorY (k : Site) (y : ℝ) := phaseQ k + (y-value k)*phaseV k

def chargeY (d : Bool) (k : Site) (a y : ℝ) :=
  if d then factorY k y * (value k-a)^2 + 2*phaseV k*(value k-a) else (value k-a)^2

def observation (d : Bool) (f : ℝ → ℝ) (y : ℝ) :=
  ∑ k, joint k y * chargeY d k (f y) y

theorem phaseV_size (k : Site) : |phaseV k| ≤ 3 :=
  (speed_bound k.1 (z_size k)).trans (by norm_num)

theorem phaseQ_size (k : Site) : |phaseQ k| ≤ 6 := (q_bound k.1 (z_size k)).le

theorem factorY_size (k : Site) (y : ℝ) : |factorY k y| ≤ 150*(1+|y|) := by
  have he : |y-value k| ≤ |y|+45 :=
    (abs_sub _ _).trans (add_le_add le_rfl (value_size k))
  unfold factorY
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (phaseQ_size k) (mul_le_mul he (phaseV_size k)
    (abs_nonneg _) (by positivity))).trans (by linarith only [abs_nonneg y])

theorem chargeY_size (d : Bool) (k : Site) {a : ℝ} (ha : |a| ≤ 45) (y : ℝ) :
    |chargeY d k a y| ≤ 2e6*(1+|y|) := by
  have he : |value k-a| ≤ 90 :=
    (abs_sub _ _).trans ((add_le_add (value_size k) ha).trans (by norm_num))
  have hsq : |(value k-a)^2| ≤ 90^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  unfold chargeY
  split
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (2*phaseV k),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul (factorY_size k y) hsq (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))
        he (abs_nonneg _) (by norm_num))).trans (by linarith only [abs_nonneg y])
  linarith only [hsq,abs_nonneg y]

theorem closeY (d : Bool) (k : Site) (y : ℝ) :
    |chargeY d k (g y) y-chargeY d k (h y) y| ≤
      30000*(1+|y|)*|g y-h y| := by
  let S := g y+h y-2*value k
  have hs : |S| ≤ 180 := by
    rw [abs_le]
    unfold S
    constructor <;> linarith only [(abs_le.mp (g_bound y)).1,(abs_le.mp (g_bound y)).2,
      (abs_le.mp (h_bound y)).1,(abs_le.mp (h_bound y)).2,(abs_le.mp (value_size k)).1,
      (abs_le.mp (value_size k)).2]
  have he : chargeY d k (g y) y-chargeY d k (h y) y =
      (if d then factorY k y*S-2*phaseV k else S)*(g y-h y) := by
    unfold chargeY S
    split <;> ring
  rw [he,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul (factorY_size k y) hs (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))).trans
        (by linarith only [abs_nonneg y])
  linarith only [hs,abs_nonneg y]

theorem row_integrable (d : Bool) (k : Site) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ y, |f y| ≤ 45) :
    Integrable (fun y => joint k y * chargeY d k (f y) y) := by
  apply (majorant_bound.1.const_mul (mass k*6e6)).mono'
  · apply Continuous.aestronglyMeasurable
    cases d <;> simp only [joint,chargeY,if_true,Bool.false_eq_true,if_false,factorY,V13.Flow.gauss] <;>
      fun_prop
  exact .of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (joint_pos k y)]
    have hh := mul_le_mul_of_nonneg_left (gauss_envelope y _ ((value_size k).trans (by norm_num)))
      (mass_pos k).le
    exact (mul_le_mul hh (chargeY_size d k (hb y) y) (abs_nonneg _)
      (mul_nonneg (mass_pos k).le (mul_nonneg (by norm_num) (bell_pos _).le))).trans_eq
        (by unfold majorant;ring)

theorem observation_int (d : Bool) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 45) :
    Integrable (observation d f) :=
  integrable_finsetSum _ fun k _ => row_integrable d k hf hb

theorem observation_delta (d : Bool) (y : ℝ) :
    |observation d g y-observation d h y| ≤ 6e-58*majorant y := by
  rw [observation,observation,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he : (∑ k, joint k y * (30000*(1+|y|)*|g y-h y|)) ≤ 6e-58*majorant y := by
    rw [←Finset.sum_mul,←prob,show prob y*(30000*(1+|y|)*|g y-h y|) =
      30000*(1+|y|)*(|g y-h y| * prob y) by ring]
    exact (mul_le_mul_of_nonneg_left (weighted y) (by positivity)).trans_eq
      (by unfold majorant; ring)
  apply le_trans _ he
  exact Finset.sum_le_sum fun k _ => by
    rw [←mul_sub,abs_mul,abs_of_pos (joint_pos k y)]
    exact mul_le_mul_of_nonneg_left (closeY d k y) (joint_pos _ _).le

theorem refit_cost (d : Bool) :
    |(∫ y, observation d g y) - (∫ y, observation d h y)| ≤ 3e-53 := by
  rw [←integral_sub (observation_int d g_cont g_bound) (observation_int d h_cont h_bound),
    ←Real.norm_eq_abs]
  have hi : ‖∫ y, observation d g y - observation d h y‖ ≤ ∫ y, 6e-58*majorant y :=
    norm_integral_le_of_norm_le (majorant_bound.1.const_mul (6e-58:ℝ))
      (.of_forall fun y => by rw [Real.norm_eq_abs];exact observation_delta d y)
  rw [integral_const_mul] at hi
  exact hi.trans (by linarith only [majorant_bound.2])

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmMidpoint.lean
section
/-! Transfer both real quantities to a finite mixture. The sum uses
the same positive source-node masses for the two computations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def x0 (k : Site) := X k.1 phase (z k)
def tx (k : Site) := xRate k.1 (z k)
def fee (d : Bool) (k : Site) :=
  if d then 0.04 * (phaseQ k*(value k-x0 k)^2 + 2*(value k-x0 k)*(phaseV k-tx k))
  else 0.04*(value k-x0 k)^2
def totalFee (d : Bool) := ∑ k, mass k * fee d k
def finite (d : Bool) := totalFee d + ∫ y, observation d g y
def sampled (d : Bool) := if d then sourceRate else sourceCost

theorem integrated_row (d : Bool) (k : Site) :
    (∫ y, joint k y * chargeY d k (h y) y) =
      mass k * (if d then changeAt (value k) (phaseV k) (phaseQ k) else costAt (value k)) := by
  cases d
  · simp only [Bool.false_eq_true,if_false,costAt,←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y => by simp only [joint,chargeY,Bool.false_eq_true,if_false];ring
  simp only [if_true,changeAt,←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by simp only [joint,chargeY,if_true,factorY];ring

theorem sampled_eq (d : Bool) : sampled d = totalFee d + ∫ y, observation d h y := by
  unfold observation
  rw [integral_finsetSum _ (fun k _ => row_integrable d k h_cont h_bound),
    totalFee,←Finset.sum_add_distrib,Fintype.sum_prod_type]
  simp only [integrated_row]
  cases d <;> simp only [sampled,if_true,Bool.false_eq_true,if_false,sourceRate,sourceCost,sourceSum] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  · simp only [costCell,mass,fee,x0,value,z,Bool.false_eq_true,if_false]
    ring
  simp only [rateCell,mass,fee,x0,value,z,phaseV,phaseQ,tx,if_true]
  ring

theorem finite_error (d : Bool) : |finite d-sampled d| ≤ 3e-53 := by
  rw [sampled_eq,finite,add_sub_add_left_eq_sub]
  exact refit_cost d

theorem finite_price : |finite false-price12 classical phase| ≤ 5e-42 := by
  have h := abs_sub_le (finite false) sourceCost (price12 classical phase)
  exact h.trans ((add_le_add (finite_error false) cost_nodes).trans (by norm_num))

theorem finite_deriv (hd : DifferentiableAt ℝ (price12 classical) phase) :
    |finite true-deriv (price12 classical) phase| ≤ 5e-42 := by
  have h := abs_sub_le (finite true) sourceRate (deriv (price12 classical) phase)
  exact h.trans ((add_le_add (finite_error true) (rate_nodes hd)).trans (by norm_num))

theorem evaluated {a b : ℝ}
    (ha : |a - finite false| ≤ 1e-30)
    (hb : |b - finite true| ≤ 1e-30)
    (hp : 0.16692231009554076480961826811 ≤ a)
    (hv : b ∈ Icc (2.600000000001e-16:ℝ) 2.601999999998e-16) :
    0.16692231009554076480961826810 ≤ sourceCost ∧
      sourceRate ∈ Icc (2.60e-16:ℝ) 2.601999999999e-16 := by
  have h₁ : |finite false-sourceCost| ≤ 3e-53 := finite_error false
  have h₂ : |finite true-sourceRate| ≤ 3e-53 := finite_error true
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,(abs_le.mp ha).2,(abs_le.mp h₁).2]
  · linarith only [hv.1,(abs_le.mp hb).2,(abs_le.mp h₂).2]
  linarith only [hv.2,(abs_le.mp hb).1,(abs_le.mp h₂).1]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
open Reference.Rule.Block.Half
set_option maxHeartbeats 19000000
set_option maxRecDepth 52000
set_option Elab.async false
set_option autoImplicit false

def end12 (d : Bool) := Outer.Arc.Endpoint.Right.finite d

theorem end12_price : |end12 false-arcCost phase| ≤ 5e-42 := finite_price

theorem end12_rate (hd : DifferentiableAt ℝ arcCost phase) :
    |end12 true-deriv arcCost phase| ≤ 5e-42 := finite_deriv hd

theorem end12_strict {a b : ℝ} (hd : DifferentiableAt ℝ arcCost phase)
    (h₁ : |a-end12 false| ≤ 1e-24) (h₂ : |b-end12 true| ≤ 1e-24)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    1.17127e-16 < arcCost phase-benchmark ∧
      deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16 := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp (end12_rate hd)
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp end12_price).2,full_scaled.2]
  · linarith only [hv.1,(abs_le.mp h₂).2,h₄]
  · linarith only [hv.2,(abs_le.mp h₂).1,h₃]

theorem arc_from_end12
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {a b : ℝ} (h₁ : |a-end12 false| ≤ 1e-24) (h₂ : |b-end12 true| ≤ 1e-24)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData := by
  have hd := (first phase ⟨by norm_num [phase],le_rfl⟩).1
  have h := end12_strict hd h₁ h₂ hp hv
  exact ⟨first,next,h.1,h.2,full_to_arc s r⟩
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

/- Source module: CP83Envelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.First
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option Elab.async false
set_option autoImplicit false

variable {J : ℝ → ℝ} {F D : ℝ → ℝ → ℝ} {s : Set ℝ} {x y : ℝ}

/-- A fixed decoder taken from either endpoint gives a secant bound. -/
theorem two_tangents (hxy : x<y) (hx : x ∈ s) (hy : y ∈ s)
    (hd : ∀ a ∈ s, ∀ t, HasDerivAt (F a) (D a t) t)
    (he : ∀ a ∈ s, J a = F a a)
    (hu : ∀ a ∈ s, ∀ t ∈ s, J t ≤ F a t) :
    ∃ b ∈ Ioo x y, ∃ c ∈ Ioo x y, D y b ≤ _root_.slope J x y ∧ _root_.slope J x y ≤ D x c := by
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (F y) (D y) hxy
    (fun t _ => (hd y hy t).continuousAt.continuousWithinAt) (fun t _ => hd y hy t)
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope (F x) (D x) hxy
    (fun t _ => (hd x hx t).continuousAt.continuousWithinAt) (fun t _ => hd x hx t)
  refine ⟨b,hb,c,hc,?_⟩
  rw [eb,ec,slope_def_field]
  constructor
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (he y hy).ge (hu y hy _ hx)) (sub_nonneg.mpr hxy.le)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (hu x hx _ hy) (he x hx).ge) (sub_nonneg.mpr hxy.le)

/-- The differentiability of the minimized price follows from joint
continuity of the derivative of the price with the decoder frozen. -/
theorem envelope (hs : s ∈ 𝓝 x)
    (hd : ∀ a ∈ s, ∀ t, HasDerivAt (F a) (D a t) t)
    (he : ∀ a ∈ s, J a = F a a)
    (hu : ∀ a ∈ s, ∀ t ∈ s, J t ≤ F a t)
    (hc : ContinuousAt (Function.uncurry D) (x,x)) :
    HasDerivAt J (D x x) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := Metric.continuousAt_iff.mp hc ε hε
  have close (a t : ℝ) (ha : dist a x < δ) (ht : dist t x < δ) :
      |D a t-D x x| < ε := by
    have hh := @hl (a,t) (by rw [Prod.dist_eq];exact max_lt ha ht)
    rw [Real.dist_eq] at hh
    exact hh
  have step {u v : ℝ} (h : u<v) (h₁ : u ∈ s) (h₂ : v ∈ s)
      (hu' : dist u x < δ) (hv' : dist v x < δ) :
      dist (_root_.slope J u v) (D x x) < ε := by
    obtain ⟨b,hb,c,hc',hb',hc''⟩ := two_tangents h h₁ h₂ hd he hu
    have near (t : ℝ) (ht : t ∈ Ioo u v) : dist t x < δ := by
      rw [Real.dist_eq,abs_lt] at hu' hv' ⊢
      exact ⟨by linarith only [hu'.1,ht.1],by linarith only [hv'.2,ht.2]⟩
    have ha := abs_lt.mp (close _ _ hv' (near _ hb))
    have ht := abs_lt.mp (close _ _ hu' (near _ hc'))
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [ha.1,hb'],by linarith only [ht.2,hc'']⟩
  have hx := mem_of_mem_nhds hs
  have ex : dist x x < δ := by simpa using hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hne hy hy'
  change y ≠ x at hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [slope_comm]
    exact step h hy hx hy' ex
  exact step h hx hy ex hy'
end Wits.Gaussian.V14.Outer.Arc.First
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a θ y : ℝ}

def insidePhase := {a : ℝ | Allowed a ∧ |argument a| < 1.05}

theorem inside_open : IsOpen insidePhase := by
  have hc : Continuous argument := by unfold argument; fun_prop
  have hf : IsOpen {t : ℝ | Allowed t} := by
    unfold Allowed
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous)
  exact hf.inter (isOpen_lt hc.abs continuous_const)

theorem arc_interior (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) : θ ∈ insidePhase := by
  have h : |argument θ| < 1.045 := by
    rw [argument,abs_lt]
    unfold phase at ht
    obtain ⟨h₁,h₂⟩ := ht
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by norm_num)]
      linarith only [h₁]
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by norm_num)]
    linarith only [h₂]
  refine ⟨fun i => ?_,h.trans (by norm_num)⟩
  have hh := (Interpolation.Bernstein.Tables.real_target h.le).length i
  have hw : 352 ≤ Interpolation.Bernstein.Tables.target12 i := by
    unfold Interpolation.Bernstein.Tables.target12
    split <;> decide
  have hv : (1:ℝ) < (Interpolation.Bernstein.Tables.target12 i:ℝ)/100 := by
    have hw' := (Nat.cast_le (α:=ℝ)).mpr hw
    push_cast at hw'
    linarith only [hw']
  exact hv.trans hh.1

theorem phase_value (ha : a ∈ insidePhase) (i : Fin 12) (z : ℝ) (hz : |z| ≤ 1) :
    |V i a z| ≤ 50 := by
  have h := (Interpolation.Bernstein.Tables.arc_controls ha.2.le i).signal z hz
  have hs : |(1+argument a)*Interpolation.pin/2| ≤ 3.4 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp ha.2
    rw [Interpolation.pin,abs_le]
    constructor <;> linarith only [hl,hr]
  exact (abs_le.mpr (show -(50:ℝ) ≤ V i a z ∧ V i a z ≤ 50 by
    unfold V
    constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2,
      (abs_le.mp hs).1,(abs_le.mp hs).2]))

theorem decoder_coordinates (ha : Allowed a) (i : Fin 12) (g : ℝ → ℝ) :
    (∫ x in (V13.Flow.left (C a i) 0)..(V13.Flow.right (C a i) 0),
      g (V13.Flow.val (C a i) 0 x) * dens classical x) =
    ∫ z in (-1:ℝ)..1, span i a * (g (V i a z) * dens classical (X i a z)) := by
  let F := fun x => g (V13.Flow.val (C a i) 0 x) * dens classical x
  have hn : span i a ≠ 0 := by unfold span; linarith only [ha i]
  have hl : span i a*(-1)+mid i a = short a i.castSucc := by unfold span mid; ring
  have hr : span i a*1+mid i a = short a i.succ := by unfold span mid; ring
  have he : (∫ z in (-1:ℝ)..1, span i a * F (span i a*z+mid i a)) =
      ∫ x in short a i.castSucc..short a i.succ, F x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add F hn,hl,hr,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [←(blocks a).left,←(blocks a).right]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro z _
  have he' : 2*(X i a z-short a i.castSucc)/(short a i.succ-short a i.castSucc)-1 = z := by
    have hp : short a i.succ-short a i.castSucc ≠ 0 := by linarith only [ha i]
    rw [sub_eq_iff_eq_add,div_eq_iff hp]
    unfold X span mid
    ring
  simp only [F,C,fixedState,state,V13.Flow.val,zero_mul,add_zero]
  change span i a * (g (u (short a) cells (argument a) i (X i a z)) *
    dens classical (X i a z)) = _
  rw [u,he']
  rfl

def integrateSite (g : ℝ → ℝ) (p : ℝ × ℝ) (i : Fin 12) :=
  ∫ z in (-1:ℝ)..1, span i p.1 * (g (V i p.1 z) *
    V13.Flow.gauss (p.2 - V i p.1 z) * dens classical (X i p.1 z))

theorem site_continuous {g : ℝ → ℝ} (hg : Continuous g) (i : Fin 12) :
    Continuous (fun p => integrateSite g p i) := by
  have hx : Continuous (Function.uncurry (X i)) := by
    have hl := (short_cont i.castSucc).continuous
    have hr := (short_cont i.succ).continuous
    have hl' := hl.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    have hr' := hr.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    exact (((hr'.sub hl').div_const 2).mul continuous_snd).add ((hr'.add hl').div_const 2)
  have hw : Continuous (span i) :=
    ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous).div_const _
  have hV := (V_smooth i).continuous
  have hd : Continuous (dens classical) := continuous_dens rfl
  have hq : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss; fun_prop
  unfold integrateSite
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hproj : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have hv := hV.comp hproj
  exact (hw.comp (continuous_fst.fst)).mul (((hg.comp hv).mul
    (hq.comp (continuous_fst.snd.sub hv))).mul (hd.comp (hx.comp hproj)))

theorem decode_total (ha : Allowed a) (y : ℝ) :
    V13.Flow.total (C a) (dens classical) y 0 0 =
    ∑ i : Fin 12, integrateSite (fun _ => 1) (a,y) i := by
  unfold V13.Flow.total
  apply Finset.sum_congr rfl
  intro i _
  simpa only [V13.Flow.slab,V13.Flow.density,V13.Flow.zed,zero_mul,add_zero,
    integrateSite,one_mul] using decoder_coordinates ha i (fun v => V13.Flow.gauss (y-v))

theorem decode_linear (ha : Allowed a) (y : ℝ) :
    V13.Flow.linear (C a) (dens classical) y 0 0 0 =
    ∑ i : Fin 12, integrateSite id (a,y) i := by
  unfold V13.Flow.linear
  apply Finset.sum_congr rfl
  intro i _
  simpa only [V13.Flow.slab,V13.Flow.inside,V13.Flow.density,V13.Flow.zed,zero_mul,
    add_zero,sub_zero,integrateSite,id_eq,mul_assoc] using
    decoder_coordinates ha i (fun v => v*V13.Flow.gauss (y-v))

theorem joint_receiver (ha : a ∈ insidePhase) (y : ℝ) :
    ContinuousAt (Function.uncurry receiver) (a,y) := by
  have hn := V13.Flow.strictly_positive (C a) (continuous_dens rfl) positive y 0 0 (ordered_at ha.1)
  rw [decode_total ha.1] at hn
  have h₁ : Continuous (fun p => ∑ i : Fin 12, integrateSite id p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_id i)
  have h₂ : Continuous (fun p => ∑ i : Fin 12, integrateSite (fun _ => 1) p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_const i)
  apply (h₁.continuousAt.div h₂.continuousAt hn.ne').congr
  filter_upwards [continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)] with p hp
  simp only [Function.uncurry,receiver,V13.Flow.postAt,V13.Flow.receiver,
    decode_linear hp.1,decode_total hp.1]
  rfl

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {a v θ : ℝ}

theorem decoder_cap (ha : a ∈ insidePhase) (y : ℝ) : |receiver a y| ≤ 50 := by
  have hn := V13.Flow.strictly_positive (C a) (continuous_dens rfl) positive y 0 0 (ordered_at ha.1)
  rw [receiver,V13.Flow.postAt,V13.Flow.receiver,abs_div,abs_of_pos hn,div_le_iff₀ hn,
      decode_linear ha.1,decode_total ha.1,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let v := V i a
  let w := fun z => span i a * (V13.Flow.gauss (y-v z) * dens classical (X i a z))
  have hv : Continuous v := (V_smooth i).continuous.comp (continuous_const.prodMk continuous_id)
  have hx : Continuous (X i a) := by unfold X; fun_prop
  have hg : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss;fun_prop
  have hw : Continuous w := continuous_const.mul ((hg.comp (continuous_const.sub hv)).mul
    ((continuous_dens rfl).comp hx))
  have he : integrateSite id (a,y) i = ∫ z in (-1:ℝ)..1, v z*w z := by
    refine intervalIntegral.integral_congr ?_
    intro z _
    simp only [id_eq,w,v]
    ring
  have hd : integrateSite (fun _ => 1) (a,y) i = ∫ z in (-1:ℝ)..1, w z := by
    simp only [integrateSite,one_mul,w,v]
  rw [he,hd,←intervalIntegral.integral_const_mul]
  have hu : (∫ z in (-1:ℝ)..1, ‖v z*w z‖) ≤ ∫ z in (-1:ℝ)..1, 50*w z := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hv.mul hw).norm.intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _)
    intro z hz
    have hh : 0 < w z := by
      unfold w
      have hp : 0 < span i a := by unfold span;linarith only [ha.1 i]
      rw [V13.Flow.gauss_eq]
      exact mul_pos hp (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (positive _))
    erw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (phase_value ha i z (abs_le.mpr hz)) hh.le
  refine le_trans ?_ hu
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem cap_growth (ha : a ∈ insidePhase) (y : ℝ) : |receiver a y| ≤ 2*|y|+50 := by
  linarith only [decoder_cap ha y,abs_nonneg y]

theorem moving_gap (ha : a ∈ insidePhase) (v z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => p.2-receiver p.1 (p.2+z)) (a,v) :=
  continuous_snd.continuousAt.sub
    (ContinuousAt.comp (g:=Function.uncurry receiver) (f:=fun p : ℝ × ℝ => (p.1,p.2+z))
      (joint_receiver ha (v+z)) (by fun_prop))

theorem moving_grid (ha : a ∈ insidePhase) (v : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,v), p.1 ∈ insidePhase ∧ |p.2-v|<1 := by
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,v), p.1 ∈ insidePhase :=
    continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)
  exact he.and ((isOpen_lt (continuous_snd.sub continuous_const).abs
    continuous_const).mem_nhds (by simp))

theorem joint_risk (ha : a ∈ insidePhase) (v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => R (receiver p.1) p.2) (a,v) := by
  refine continuousAt_of_dominated (μ:=gaussianReal 0 1)
    (F:=fun p : ℝ × ℝ => fun z => (p.2-receiver p.1 (p.2+z))^2)
    ?_ ?_ (major_integrable (3*(|v|+1)+50)) (.of_forall fun z => (moving_gap ha v z).pow 2)
  · filter_upwards [moving_grid ha v] with p hp
    exact (R_integrable (receiver_cont hp.1.1) (by norm_num) (cap_growth hp.1) _).aestronglyMeasurable
  filter_upwards [moving_grid ha v] with p hp
  exact .of_forall fun z => risk_envelope (by norm_num) (cap_growth hp.1) _ _ z hp.2

theorem joint_force (ha : a ∈ insidePhase) (v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => V13.Flow.rowSlope 0 (receiver p.1) 0 p.2) (a,v) := by
  let A := |v|+1+50
  have hp : 1 ≤ A := by unfold A;linarith only [abs_nonneg v]
  have hg (p : ℝ × ℝ) :
      V13.Flow.rowSlope 0 (receiver p.1) 0 p.2 =
        ∫ z, V13.Flow.rowI (C p.1) (dens classical) p.2 0 0 z := by
    simpa only [receiver,zero_mul,add_zero,zero_add] using
      V13.Flow.row_shift (C p.1) (dens classical) p.2 0 0 0 0
  simp_rw [hg]
  refine continuousAt_of_dominated
    (F:=fun p : ℝ × ℝ => V13.Flow.rowI (C p.1) (dens classical) p.2 0 0)
    ?_ ?_ (V13.Flow.abs_int A) ?_
  · filter_upwards [moving_grid ha v] with p h
    exact (V13.Flow.column_cont (continuous_dens rfl) positive (ordered_at h.1.1) p.2 0).1.aestronglyMeasurable
  · filter_upwards [moving_grid ha v] with p h
    apply Eventually.of_forall
    intro z
    have he : |V13.Flow.gap (C p.1) (dens classical) p.2 0 0 z| ≤ A := by
      simp only [V13.Flow.gap,mul_zero,add_zero,zero_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ (decoder_cap h.1 _))
      have h₁ := abs_add_le (p.2-v) v
      rw [sub_add_cancel] at h₁
      linarith only [h₁,h.2]
    exact (V13.Flow.gaussian_bounds (z:=z) (H:=0) hp he
      (by rw [abs_zero];exact mul_nonneg (by linarith) (by positivity))).1
  apply Eventually.of_forall
  intro z
  have he : ContinuousAt (fun p : ℝ × ℝ => V13.Flow.gap (C p.1) (dens classical) p.2 0 0 z)
      (a,v) := by
    simp only [V13.Flow.gap,add_zero,mul_zero,zero_mul]
    exact moving_gap ha v z
  exact (he.mul (continuousAt_const.add
    ((he.mul continuousAt_const).div_const _))).mul continuousAt_const

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {a v θ : ℝ}

def kernelWeight (i : Fin 12) (p : ℝ × ℝ) := span i p.1 * dens classical (X i p.1 p.2)
def kernelEffort (i : Fin 12) (p : ℝ × ℝ) :=
  kernelWeight i p * (0.04*(V i p.1 p.2-X i p.1 p.2)^2)
def velocityPart (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ g p ((1:ℝ),(0:ℝ))

theorem kernel_smooth (i : Fin 12) :
    ContDiff ℝ 1 (kernelWeight i) ∧ ContDiff ℝ 1 (kernelEffort i) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hl := (short_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (short_cont i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => span i p.1) := by
    simp only [span,div_eq_mul_inv]
    exact (hr.sub hl).mul contDiff_const
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => mid i p.1) := by
    simp only [mid,div_eq_mul_inv]
    exact (hr.add hl).mul contDiff_const
  have hx : ContDiff ℝ 1 (Function.uncurry (X i)) := (hs.mul contDiff_snd).add hm
  have hw : ContDiff ℝ 1 (kernelWeight i) := hs.mul (hf.comp hx)
  exact ⟨hw,hw.mul (contDiff_const.mul (((V_smooth i).sub hx).pow 2))⟩

theorem velocity_cont {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (velocityPart g) :=
  (hg.continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const

theorem velocity_at {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t z : ℝ) :
    HasDerivAt (fun s => g (s,z)) (velocityPart g (t,z)) t :=
  ((hg.differentiable (by simpa using le_rfl) (t,z)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

def firstKernel (i : Fin 12) (a : ℝ) (p : ℝ × ℝ) :=
  velocityPart (kernelEffort i) p +
  (velocityPart (kernelWeight i) p * R (receiver a) (V i p.1 p.2) +
    kernelWeight i p * (2 * V13.Flow.rowSlope 0 (receiver a) 0 (V i p.1 p.2) *
      velocityPart (Function.uncurry (V i)) p))

theorem first_kernel_eq (ha : Allowed a) (i : Fin 12) (t z : ℝ) :
    firstKernel i a (t,z) = slopeDensity a i t z := by
  have he : R (receiver a) = V13.Flow.rowPrice 0 (receiver a) 0 := by
    funext v
    rw [translated _ (receiver_cont ha).measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hr : HasDerivAt (R (receiver a)) (2*V13.Flow.rowSlope 0 (receiver a) 0 (V i t z))
      (V i t z) := by
    rw [he]
    exact V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha) _ _ _
  refine HasDerivAt.unique ?_ (density_derivative ha i t z)
  have h : (fun s => density a i s z) =
      (fun s => kernelEffort i (s,z) + kernelWeight i (s,z) * R (receiver a) (V i s z)) := by
    funext s
    simp only [kernelEffort,kernelWeight,density,row]
    ring
  rw [h]
  have hc : HasDerivAt (fun s => R (receiver a) (V i s z))
      (2*V13.Flow.rowSlope 0 (receiver a) 0 (V i t z) *
        velocityPart (Function.uncurry (V i)) (t,z)) t :=
    HasDerivAt.comp (h₂:=R (receiver a)) (h:=fun s => V i s z) t hr
      (velocity_at (V_smooth i) t z)
  exact (velocity_at (kernel_smooth i).2 t z).add
    ((velocity_at (kernel_smooth i).1 t z).mul hc)

theorem rate_density_continuous (i : Fin 12) (p : (ℝ × ℝ) × ℝ) (hp : p.1.1 ∈ insidePhase) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ => slopeDensity q.1.1 i q.1.2 q.2) p := by
  let f := fun q : (ℝ × ℝ) × ℝ => (q.1.2,q.2)
  let g := fun q : (ℝ × ℝ) × ℝ => (q.1.1,V i q.1.2 q.2)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := (continuous_fst.fst).prodMk ((V_smooth i).continuous.comp hf)
  have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => firstKernel i q.1.1 (f q)) p := by
    have hr := (joint_risk hp (g p).2).comp (f:=g) hg.continuousAt
    have hs := (joint_force hp (g p).2).comp (f:=g) hg.continuousAt
    exact ((velocity_cont (kernel_smooth i).2).comp hf).continuousAt.add
      ((((velocity_cont (kernel_smooth i).1).comp hf).continuousAt.mul hr).add
        ((((kernel_smooth i).1.continuous.comp hf).continuousAt).mul
          ((continuousAt_const.mul hs).mul
            ((velocity_cont (V_smooth i)).comp hf).continuousAt)))
  apply hc.congr
  have h : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 p, q.1.1 ∈ insidePhase :=
    continuous_fst.fst.continuousAt.eventually (inside_open.mem_nhds hp)
  exact h.mono fun q hq => first_kernel_eq hq.1 i q.1.2 q.2

def varyingRate (a t : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity a i t z

theorem rate_continuous (ha : a ∈ insidePhase) (θ : ℝ) :
    ContinuousAt (Function.uncurry varyingRate) (a,θ) := by
  let S := {p : ℝ × ℝ | p.1 ∈ insidePhase}
  have hs : S ∈ 𝓝 (a,θ) := continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)
  have hc : ContinuousOn (Function.uncurry varyingRate) S := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun p : S => ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity p.val.1 i p.val.2 z)
    apply continuous_finsetSum
    intro i _
    let g := fun p : S => fun z => slopeDensity p.val.1 i p.val.2 z
    have h : Continuous (Function.uncurry g) := by
      rw [continuous_iff_continuousAt]
      intro p
      let f := fun q : S × ℝ => (q.1.val,q.2)
      exact (rate_density_continuous i (f p) p.1.property).comp (f:=f) (by unfold f;fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  exact hc.continuousAt hs

theorem rate_at (ha : Allowed a) (t : ℝ) :
    HasDerivAt (price a) (varyingRate a t) t := by
  refine HasDerivAt.sum (u:=Finset.univ) (A:=fun i θ => ∫ z in (-1:ℝ)..1, density a i θ z)
    (fun i _ => ?_)
  have hd : Continuous (Function.uncurry (slopeDensity a i)) :=
    ((density_smooth ha i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (density_smooth ha i).continuous hd (density_derivative ha i) t (-1) 1

theorem exact_price_derivative (ha : a ∈ insidePhase) :
    HasDerivAt (price12 classical) (speedPrice a) a := by
  refine First.envelope (inside_open.mem_nhds ha)
    (F:=price) (D:=varyingRate) (fun _ hs t => rate_at hs.1 t)
    (fun _ hs => actual_cost hs.1) ?_ (rate_continuous ha a)
  intro s hs t ht
  rw [←frozen_cost hs.1 ht.1]
  exact finite_refit (restricted classical (by norm_num : (0:ℝ)<44)) (valid_fit hs.1 t) _

theorem arc_regular (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) :
    DifferentiableAt ℝ InnerPaper.Near.TrialGrid.arcCost θ :=
  (exact_price_derivative (arc_interior ht)).differentiableAt

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
end

/- Source module: V14PhasePackCap -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A fixed-point product of two factors in [0,1] stays in [0,1]. -/
theorem product_cap7 {x y d : ℤ} (hd : 0 < d) (hx : 0 ≤ x ∧ x ≤ d)
    (hy : 0 ≤ y ∧ y ≤ d) : 0 ≤ x*y/d ∧ x*y/d ≤ d :=
  ⟨Int.ediv_nonneg (mul_nonneg hx.1 hy.1) hd.le,
   Int.ediv_le_of_le_mul hd (mul_le_mul hx.2 hy.2 hy.1 hd.le)⟩

theorem signed_cap7 {x d b : ℤ} (hb : 0 < b) (hx : 0 ≤ x) (hl : x ≤ d*b) :
    -d ≤ -x/b ∧ -x/b ≤ 0 :=
  ⟨(Int.le_ediv_iff_mul_le hb).mpr (by rw [neg_mul]; exact neg_le_neg hl),
   Int.ediv_le_of_le_mul hb (by rw [zero_mul]; exact neg_nonpos.mpr hx)⟩

theorem gap_cap7 (u : ℤ) {d : ℤ} (hd : 0 < d) (r : Bool) :
    let z := if r then d-(u-u/d*d) else u-u/d*d
    0 ≤ z ∧ z ≤ d := by
  have h₀ := Int.ediv_mul_le u hd.ne'
  have h₁ := Int.lt_ediv_add_one_mul_self u hd
  rw [add_mul,one_mul] at h₁
  cases r <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem input_cap7 {z d : ℤ} (hd : 0 < d) (hz : 0 ≤ z ∧ z ≤ d) :
    (-d ≤ -(z^2)/(2*1024*135^2*d) ∧ -(z^2)/(2*1024*135^2*d) ≤ 0) ∧
    (-d ≤ -(2*z+d)/(2*1024*135^2) ∧ -(2*z+d)/(2*1024*135^2) ≤ 0) := by
  refine ⟨signed_cap7 (by positivity) (sq_nonneg _) ?_,signed_cap7 (by norm_num) ?_ ?_⟩
  · nlinarith [hz.1,hz.2]
  · omega
  · omega

theorem horner_cap7 {a d : ℤ} (hd : 0 < d) (ha : -d ≤ a ∧ a ≤ 0)
    (v : ℕ → ℤ) (h₀ : v 0 = d)
    (hs : ∀ j, v (j+1) = d + a*v j/(((82-j:ℕ):ℤ)*d))
    (j : ℕ) (hj : j ≤ 82) : 0 ≤ v j ∧ v j ≤ d := by
  induction j with
  | zero =>
    rw [h₀]
    exact ⟨hd.le,le_rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hp : d ≤ ((82-j:ℕ):ℤ)*d := le_mul_of_one_le_left hd.le (by omega)
    have hc : -a*v j ≤ d*(((82-j:ℕ):ℤ)*d) :=
      mul_le_mul (by omega) (h₂.trans hp) h₁ hd.le
    have hb := signed_cap7 (hd.trans_le hp) (mul_nonneg (neg_nonneg.mpr ha.2) h₁) hc
    rw [neg_mul,neg_neg] at hb
    rw [hs]
    omega

theorem squaring_cap7 {d : ℤ} (hd : 0 < d) (v : ℕ → ℤ)
    (h₀ : 0 ≤ v 0 ∧ v 0 ≤ d)
    (hs : ∀ j, v (j+1) = v j*v j/d) (n : ℕ) : 0 ≤ v n ∧ v n ≤ d := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [hs]
    exact product_cap7 hd ih ih

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhasePackBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

theorem scale430_strict : (0:ℤ) < d430 := by decide +kernel

theorem e7_bounded {a : ℤ} (ha : -(d430:ℤ) ≤ a ∧ a ≤ 0) :
    0 ≤ e7 a ∧ e7 a ≤ d430 := by
  have hh := horner_cap7 scale430_strict ha (phaseStage a) rfl (fun _ => rfl) 82 le_rfl
  exact squaring_cap7 scale430_strict (phaseSquare (phaseStage a 82)) hh
    (fun _ => rfl) 10

theorem initial_bounded (u : ℤ) (r : Bool) :
    (0 ≤ start7 (gap7 u r) ∧ start7 (gap7 u r) ≤ d430) ∧
    (0 ≤ ratio7 (gap7 u r) ∧ ratio7 (gap7 u r) ≤ d430) := by
  have hg : 0 ≤ gap7 u r ∧ gap7 u r ≤ d430 :=
    gap_cap7 (u*135) scale430_strict r
  obtain ⟨hs,hr⟩ := input_cap7 scale430_strict hg
  have hc : 0 ≤ (c430:ℤ) ∧ (c430:ℤ) ≤ d430 := by decide +kernel
  exact ⟨product_cap7 scale430_strict hc (e7_bounded hs),e7_bounded hr⟩

/-- Bounds for both integer factors at every likelihood step, even past
the finite window used in the computation. -/
theorem walk7_bounded (u : ℤ) (r : Bool) (j : ℕ) :
    (0 ≤ (walk7 u r j).1 ∧ (walk7 u r j).1 ≤ d430) ∧
    (0 ≤ (walk7 u r j).2 ∧ (walk7 u r j).2 ≤ d430) := by
  induction j with
  | zero => exact initial_bounded u r
  | succ j ih =>
    have hc : 0 ≤ attenuation ∧ attenuation ≤ d430 :=
      e7_bounded (by decide +kernel)
    exact ⟨product_cap7 scale430_strict ih.1 ih.2,
      product_cap7 scale430_strict ih.2 hc⟩

theorem weights7_bound (u : ℤ) (p : Directions) : coeffs7 u p ≤ full7 := by
  apply Int.ofNat_le.mp
  rw [coeffs7,A7_eq]
  exact (walk7_bounded u p.1 p.2.val).1.2

end Wits.Gaussian.V14.Phase
end
end

/- Source module: CP52Packing_T -/
@[expose] public section

-- V14PhasePackArrays
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 2400
set_option maxHeartbeats 200000
set_option exponentiation.threshold 3200


def symbol7 (r : Bool) (k i d : ℕ) :=
  receiverSymbol (if r then k+i else 1) (receiverNode (read7 d i))

def array7 (r : Bool) (k n d : ℕ) :=
  ∑ i ∈ Finset.range n, symbol7 r k i d * R7^(n-1-i)

theorem array7_one (r : Bool) (k d : ℕ) :
    array7 r k 1 d = receiverSymbol (if r then k else 1) (decode7 d).1 := by
  simp [array7,symbol7,decode7,cell7_eq]

theorem array7_add (r : Bool) (k n d l : ℕ) (hl : l ≤ n) :
    array7 r k n d = array7 r (k+l) (n-l) (drop7 d l) +
      slide7 (array7 r k l (take7 d l)) (n-l) := by
  rw [array7,show Finset.range n=Finset.range (l+(n-l)) from
    congrArg Finset.range (Nat.add_sub_of_le hl).symm,Finset.sum_range_add,
    array7,array7,slide7_eq,Finset.sum_mul,add_comm]
  apply congrArg₂ Nat.add
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [symbol7,symbol7,read7_drop,add_assoc k,show n-1-(l+i) = n-l-1-i by omega]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [symbol7,symbol7,read7_take _ _ _ hi',mul_assoc,← pow_add,
      show l-1-i+(n-l)=n-1-i by omega]

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackReadback
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def scanValid7 (d n : ℕ) :=
  ∀ i < n, 0 < denRead7 (read7 d i) ∧ receiverNode (read7 d i) ≤ hlimit

theorem check7_spec {b k n d : ℕ} (ht : (check7 b k n d).2.2 = true) :
    (check7 b k n d).1 = array7 false k n d ∧
    (check7 b k n d).2.1 = array7 true k n d ∧ scanValid7 d n := by
  induction b generalizing k n d with
  | zero => simp [check7] at ht
  | succ b ih =>
    by_cases hn : n = 1
    · subst n
      simp only [check7,if_true,beq_self_eq_true] at ht ⊢
      rw [array7_one,array7_one]
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      rw [show i = 0 from by omega,← cell7_eq]
      exact of_decide_eq_true ht
    · simp only [check7,if_neg (by simpa using hn : ¬(n == 1) = true),Bool.and_eq_true] at ht ⊢
      let l := n >>> 1
      have hl : l ≤ n := by rw [show l = n/2 by rw [← Nat.shiftRight_one]]; omega
      obtain ⟨ha,hb,hc⟩ := ih ht.1
      obtain ⟨he,hf,hg⟩ := ih ht.2
      rw [array7_add false k n d l hl,array7_add true k n d l hl,ha,hb,he,hf]
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      by_cases hj : i < l
      · rw [← read7_take d l i hj]
        exact hc _ hj
      · have hi' : i-l < n-l := by omega
        have gx := hg _ hi'
        rw [read7_drop,show n >>> 1 + (i-l) = i by change l+(i-l) = i;omega] at gx
        exact gx

def recovered7 (d : ℕ) (k : ℤ) :=
  if k ∈ window7 then receiverNode (read7 d (k+10104).toNat) else 0

theorem symbol7_eq (z h : ℕ) : receiverSymbol z h = encode7 z h := by
  unfold receiverSymbol
  rw [encode7,mix7,Nat.shiftLeft_eq,Nat.shiftLeft_eq,quota,quota1]
  ring

theorem read7_window (d i : ℕ) (hi : i < 16201) :
    read7 (scanD7 d) i = read7 d (2004+i) := by
  rw [scanD7,read7_take _ _ _ hi,read7_drop]

theorem recovered7_ok {d : ℕ} (hc : scanValid7 (scanD7 d) 16201) :
    (∀ k, recovered7 d k ≤ hlimit) ∧
    (∀ k ∈ window7, 0 < denRead7 (read7 d (k+10104).toNat)) := by
  have hv (k : ℤ) (hk : k ∈ window7) :
      0 < denRead7 (read7 d (k+10104).toNat) ∧
      receiverNode (read7 d (k+10104).toNat) ≤ hlimit := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    have hi : (k+8100).toNat < 16201 := by omega
    have he := hc _ hi
    rw [read7_window _ _ hi,show 2004+(k+8100).toNat=(k+10104).toNat by omega] at he
    exact he
  refine ⟨fun k => ?_,fun k hk => (hv k hk).1⟩
  rw [recovered7]
  split
  · exact (hv k ‹_›).2
  · exact Nat.zero_le _

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackHits
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def offsetSlot7 (k : ℤ) := (k+10104).toNat

theorem index_slot7 (p : RayRow) (hp : inDomain7 p = true)
    (k : ℤ) (hk : k ∈ window7) (j : Directions) :
    anchor7 p + place j = offsetSlot7 k ↔ locate p.u j = k := by
  have hk₀ := (Finset.mem_Icc.mp hk).1
  have hm : -7000 ≤ left135 p.u := (domain7 hp).1
  rw [← locate7_eq,anchor7,offsetSlot7,label7,show leftIndex p = left135 p.u from rfl]
  omega

theorem hit_eq7 (p : RayRow) (hp : inDomain7 p = true)
    (k : ℤ) (hk : k ∈ window7) :
    (hits7 (coeffs7 p.u) (anchor7 p) (offsetSlot7 k):ℤ) = mesh7 p.u k := by
  rw [hits7,Nat.cast_sum]
  simp only [index_slot7 p hp k hk,Nat.cast_ite,Nat.cast_zero]
  by_cases he : distance135 p.u k < 3105
  · let j : Directions := (decide (left135 p.u < k),⟨distance135 p.u k,he⟩)
    have hi : locate p.u j = k := index_at p.u k
    rw [Finset.sum_eq_single j,if_pos hi,coeffs7,A7_eq,mesh7,if_pos he]
    · intro i _ hn
      exact if_neg (fun he => hn (locate_inj p.u (he.trans hi.symm)))
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [mesh7,if_neg he]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro hi
    rw [← hi] at he
    exact he ((distance_at p.u i.1 i.2.val).1.symm ▸ i.2.isLt)

theorem mesh_le7 (u k : ℤ) (ha : ∀ j, coeffs7 u j ≤ full7) :
    mesh7 u k ≤ full7 := by
  rw [mesh7]
  split
  · rename_i h
    have hb := ha (decide (left135 u < k),⟨distance135 u k,h⟩)
    exact (A7_eq u _ _).symm.trans_le (Int.ofNat_le.mpr hb)
  · exact Int.natCast_nonneg _

def rowMesh7 (k : ℤ) (p : RayRow) := mesh7 p.u k

theorem reads_eq7 {rows : List RayRow} {H K d : ℕ} (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hseed : ∀ p ∈ rows, isSeed7 p)
    (ha : ∀ u j, coeffs7 u j ≤ full7) {k : ℤ} (hk : k ∈ window7) :
    let v := read7 d (offsetSlot7 k)
    (denRead7 v:ℤ) = (rows.map (measured7 (rowMesh7 k))).sum ∧
    (momRead7 v:ℤ) = (rows.map (weightedS7 (rowMesh7 k))).sum +
      64*unit430*(rows.map (measured7 (rowMesh7 k))).sum := by
  have hp : ∀ p ∈ rows, inDomain7 p = true := fun p h => (hc.2 p h).1
  have hd := density_read rows (fun p => coeffs7 p.u) hs (fun p _ => ha p.u) hp
    (fun p h => pulse_formula p (hseed p h)) hc.1 (offsetSlot7 k)
  exact cast7_pair hd hs (fun p h => Int.ofNat_le.mp
    ((hit_eq7 p (hp p h) k hk).trans_le (mesh_le7 p.u k (ha p.u)))) hp
    (fun p h => hit_eq7 p (hp p h) k hk)

end Wits.Gaussian.V14.Phase

end
end

-- V14PhasePackDecode
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


theorem map_window7 (f : ℕ → ℕ) (g : ℤ → ℕ)
    (h : ∀ i ∈ Finset.range 16201, f i = g (i-8100:ℤ)) :
    ∑ i ∈ Finset.range 16201, f i = ∑ k ∈ window7, g k := by
  refine Finset.sum_bij (fun i _ => (i-8100:ℤ)) ?_ ?_ ?_ h
  · intro i hi
    have he := Finset.mem_range.mp hi
    change (i-8100:ℤ) ∈ window7
    exact Finset.mem_Icc.mpr (by constructor <;> omega)
  · intro i _ j _ h
    change (i-8100:ℤ) = j-8100 at h
    omega
  · intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨(k+8100).toNat,Finset.mem_range.mpr (by omega),by change ((k+8100).toNat:ℤ)-8100=k;omega⟩

theorem array7_decode (d : ℕ) (r : Bool) :
    array7 r 0 16201 (scanD7 d) = wordH7 r (recovered7 d) := by
  apply map_window7 _ (fun k => encode7 (modifier7 r k) (recovered7 d k) * R7^reverse7 k)
  intro i hi
  have he := Finset.mem_range.mp hi
  have hw : (i-8100:ℤ) ∈ window7 := Finset.mem_Icc.mpr (by constructor <;> omega)
  rw [symbol7,read7_window _ _ he,symbol7_eq,modifier7,if_pos hw,recovered7,if_pos hw,
    Nat.zero_add,reverse7,show ((i-8100:ℤ)+8100).toNat = i by omega,
    show ((i-8100:ℤ)+10104).toNat = 2004+i by omega,
    show (8100-(i-8100:ℤ)).toNat = 16201-1-i by omega]

theorem receiver7_ok {d H K : ℕ} (he : receiverCheck7 d = (H,K,true)) :
    H = wordH7 false (recovered7 d) ∧ K = wordH7 true (recovered7 d) ∧
    (∀ k, recovered7 d k ≤ hlimit) ∧
    (∀ k ∈ window7, 0 < denRead7 (read7 d (k+10104).toNat)) := by
  rw [receiverCheck7] at he
  have hs := check7_spec (b:=16) (k:=0) (n:=16201) (d:=scanD7 d)
    (by rw [he])
  rw [he,array7_decode,array7_decode] at hs
  exact ⟨hs.1,hs.2.1,recovered7_ok hs.2.2⟩

theorem receiver7_ineq {d : ℕ} {k : ℤ} {d₀ m₀ : ℤ}
    (hp : 0 < denRead7 (read7 d (k+10104).toNat)) (hk : k ∈ window7)
    (hd : (denRead7 (read7 d (k+10104).toNat):ℤ) = d₀)
    (hm : (momRead7 (read7 d (k+10104).toNat):ℤ) = m₀ + 64*unit430*d₀) :
    0 < d₀ ∧ restored7 (recovered7 d) k * d₀ ≤ m₀ ∧
      m₀ < restored7 (recovered7 d) k * d₀ + d₀ := by
  have hpos : 0 < d₀ := hd ▸ Int.natCast_pos.mpr hp
  have hv : recovered7 d k = momRead7 (read7 d (k+10104).toNat) /
      denRead7 (read7 d (k+10104).toNat) := by
    rw [recovered7,if_pos hk]
    rfl
  have he : (m₀ + 64*unit430*d₀) / d₀ = (recovered7 d k:ℤ) := by
    rw [hv,Int.natCast_ediv,hm,hd]
  have hr := (Int.ediv_eq_iff_of_pos hpos).mp he
  rw [restored7,sub_mul]
  exact ⟨hpos,by omega,by omega⟩

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackBridge
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

set_option exponentiation.threshold 3200

theorem board7_density {rows : List RayRow} {n : Fin 7} {v : Fin 12 → ℤ}
    (he : rows.map fields7 = board7 n v) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum = density7 n k ∧
    (rows.map (weightedS7 (rowMesh7 k))).sum = moment7 n k := by
  let f (p : Fields7) := mesh7 p.u k * p.m
  let g (p : Fields7) := f p * p.u
  have hf := board7_map n v f (fun p h => by simp [f,h])
  have hg := board7_map n v g (fun p h => by simp [f,g,h])
  rw [← he,List.map_map] at hf hg
  exact ⟨hf,hg⟩

theorem board7_charge {rows : List RayRow} {n : Fin 7} {v : Fin 12 → ℤ}
    (he : rows.map fields7 = board7 n v) {h : ℤ → ℤ}
    (hc : ∀ p ∈ rows, row7 p.q h p.x p.u = p.target) (p : Fields7) (hp : p ∈ board7 n v) :
    row7 p.q h p.x p.u = p.target := by
  rw [← he] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact hc _ hr

end Wits.Gaussian.V14.Phase

end
end

-- CP52WidePacked
section
/-! Integer geometry for each of the eight outer sample phases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V14.Phase V14.Inward.Reach.Joint Wide
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

theorem outer_board7_density {rows : List RayRow} {n : Fin 8} {v : Targets}
    (he : rows.map fields7 = outer_board7 n v) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum = outer_density7 n k ∧
    (rows.map (weightedS7 (rowMesh7 k))).sum = outer_moment7 n k := by
  let f (p : Fields7) := mesh7 p.u k * p.m
  let g (p : Fields7) := f p * p.u
  have hf := outer_board7_map n v f (fun p h => by simp [f,h])
  have hg := outer_board7_map n v g (fun p h => by simp [f,g,h])
  rw [← he,List.map_map] at hf hg
  exact ⟨hf,hg⟩

theorem outer_board7_charge {rows : List RayRow} {n : Fin 8} {v : Targets}
    (he : rows.map fields7 = outer_board7 n v) {h : ℤ → ℤ}
    (hc : ∀ p ∈ rows, row7 p.q h p.x p.u = p.target) (p : Fields7) (hp : p ∈ outer_board7 n v) :
    row7 p.q h p.x p.u = p.target := by
  rw [← he] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact hc _ hr

theorem outer_board7_matches {rows : List RayRow} {n : Fin 8} {v : Targets} {d H K : ℕ}
    (hi : outer_rightInputs7 n v rows)
    (hc : ledger7 attenuation.toNat H K rows d)
    (ha : ∀ u j, coeffs7 u j ≤ full7)
    (hr : receiverCheck7 d = (H,K,true)) :
    Matches7 n v (restored7 (recovered7 d)) := by
  obtain ⟨hH,hK,hh,hp⟩ := receiver7_ok hr
  obtain ⟨he,hs,hl⟩ := hi
  have hall : ∀ p ∈ rows, isSeed7 p :=
    fun p h => by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hs p h)
  have ht (p : RayRow) (h : p ∈ rows) :
      row7 p.q (restored7 (recovered7 d)) p.x p.u = p.target := by
    have hv := domain7 (hc.2 p h).1
    have hh₀ := (hc.2 p h).2
    rw [hH,hK] at hh₀
    exact (charge_row p (hall p h) (ha _) hh hv.1 hv.2.1).symm.trans hh₀
  have hx := outer_board7_charge he ht
  constructor
  · intro k hk
    obtain ⟨hd,hm⟩ := reads_eq7 hl hc hall ha hk
    obtain ⟨h₀,h₁⟩ := outer_board7_density he k
    rw [h₀] at hd
    rw [h₀,h₁] at hm
    exact receiver7_ineq (hp k hk) hk hd hm
  · intro i j
    exact hx _ (outer_core7_mem n v i j)
  · intro k
    obtain ⟨hl,hr⟩ := outer_ends7_mem n v k
    have hv := congrArg₂ (fun a b : ℤ => a-b) (hx _ hl) (hx _ hr)
    exact hv.trans (sub_sub_cancel _ _)

theorem outer_evaluated_board {rows : List RayRow} {n : Fin 8} {v : Targets} {d H K : ℕ}
    (hi : outer_rightInputs7 n v rows)
    (hc : ledger7 attenuation.toNat H K rows d)
    (hr : receiverCheck7 d = (H,K,true))
    (hb : outer_aggregateBody n v = candidateBody n)
    (hs : outer_aggregateSeam n v = candidateSeam n) :
    force430 (observation n) = candidateForce n := by
  rw [outer_forces_of_targets (outer_board7_matches hi hc weights7_bound hr),hb,hs]
  exact (arithmetic_candidates n).1

end Wits.Gaussian.V13.FixedPath.WideSample

end
end
end

/- Source module: CP57Short -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {τ : ℂ} {θ x M ε : ℝ}

def phasePoint (s : ℝ) := phase + 0.00026 * Real.cos s
theorem phase_coordinate (hθ : |θ-phase| ≤ 0.00026) :
    ∃ s ∈ Icc (0:ℝ) Real.pi, θ = phasePoint s := by
  have b : |(θ-phase)/0.00026| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.00026),div_le_iff₀ (by norm_num : (0:ℝ)<0.00026)]
    linarith only [hθ]
  obtain ⟨l,u⟩ := abs_le.mp b
  refine ⟨Real.arccos ((θ-phase)/0.00026),⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [phasePoint,Real.cos_arccos l u]
  ring

def PhaseApprox (a : ℝ → ℝ) (M ε : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Interpolation.Ellipse M 80 F ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, |a (phasePoint t)-(F (Real.cos t)).re| ≤ ε

def diskChart (z : ℂ) := (pinned:ℂ) + 0.00026*z

theorem phase_ellipse (z : ℂ) (hz : ‖z‖ ∈ Icc 1 80) : phaseLarge (diskChart (jouk z)) := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 80.1 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.2]
  have hb : ‖jouk z‖ ≤ 40.05 := by
    rw [jouk,norm_div]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    norm_num
    linarith only [hs,h]
  rw [phaseLarge,diskChart,add_sub_cancel_left,norm_mul,show ‖(0.00026:ℂ)‖ = (0.00026:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00026)).trans (by norm_num)

theorem physical_ellipse {a : ℝ → ℝ} {F : ℂ → ℂ}
    (hd : ∀ τ, phaseLarge τ → DifferentiableAt ℂ F τ)
    (hm : ∀ τ, phaseLarge τ → ‖F τ‖ ≤ M)
    (ha : ∀ θ : ℝ, |θ-phase| ≤ 0.004 → |a θ-(F θ).re| ≤ ε) :
    PhaseApprox a M ε := by
  refine ⟨fun z => F (diskChart z),⟨by norm_num,?_,?_⟩,?_⟩
  · intro z hz
    exact (hd _ (phase_ellipse z hz)).comp (jouk z)
      (show DifferentiableAt ℂ diskChart (jouk z) by unfold diskChart;fun_prop)
  · intro z hz
    exact hm _ (phase_ellipse z ⟨by rw [hz];norm_num,hz.le⟩)
  intro t _
  have he : diskChart (Real.cos t) = ((phasePoint t:ℝ):ℂ) := by
    unfold diskChart phasePoint
    push_cast
    norm_num
    rfl
  dsimp only
  rw [he]
  apply ha
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (Real.abs_cos_le_one _)).trans (by norm_num)
theorem true_strips (i : Cell) (z : ℝ) :
    PhaseApprox (fun u => onCell classical i u z) 1e5 1e-30 := by
  let x := 1.15*Real.cos z
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  refine physical_ellipse (F:=fun t => cRow false true i t x)
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num)) ?_
  intro θ ht
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  try dsimp only
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht,phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ t u v : ℝ}

theorem norm10 (ht : t ∈ Icc (0:ℝ) Real.pi) : lebesgue 10 t < 2.6 := by
  refine norm_bound (by decide) ht (by norm_num) ?_
  apply Interpolation.numerical (m:=2928977)
  · decide +kernel
  all_goals norm_num

def lob10 (t : ℝ) (j : ℕ) := |Interpolation.cardinal 10 j t|

theorem lob10_sum (ht : t ∈ Icc (0:ℝ) Real.pi) :
    ∑ j ∈ Finset.range 11, lob10 t j ≤ 2.6 := by
  simp only [lob10,magnitude]
  exact (norm10 ht).le

theorem interp10_sq (ht : t ∈ Icc (0:ℝ) Real.pi) (f : ℝ → ℝ) :
    interp 10 f t ^ 2 ≤
      2.6*∑ j ∈ Finset.range 11, lob10 t j * f (node 10 j)^2 := by
  let a (j : ℕ) := Real.sqrt (lob10 t j)
  have ha (j : ℕ) : a j ^ 2 = lob10 t j := Real.sq_sqrt (abs_nonneg _)
  have hx := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 11) a
    (fun j => a j*|f (node 10 j)|)
  have hs : ∑ j ∈ Finset.range 11, a j*(a j*|f (node 10 j)|) =
      ∑ j ∈ Finset.range 11, lob10 t j*|f (node 10 j)| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,←sq,ha]
  rw [hs] at hx
  simp only [mul_pow,ha,sq_abs] at hx
  have he : |interp 10 f t| ≤ ∑ j ∈ Finset.range 11, lob10 t j*|f (node 10 j)| := by
    unfold interp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le
  rw [←sq_abs (interp 10 f t)]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (hx.trans
    (mul_le_mul_of_nonneg_right (lob10_sum ht)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))

theorem expand10 {a : ℝ → ℝ} (hp : PhaseApprox a 2e5 0)
    (ht : t ∈ Icc (0:ℝ) Real.pi) :
    |a (phasePoint t) - interp 10 (fun x => a (phasePoint x)) t| ≤ 1e-15 := by
  obtain ⟨F,hf,h⟩ := hp
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) Real.pi) :
      a (phasePoint x) = (F (Real.cos x)).re :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (h x hx))
  have h₀ : Expansion 2e5 80 (fun x => a (phasePoint x)) := by
    obtain ⟨g,hg,hs⟩ := hf.expands
    refine ⟨g,hg,fun x hx => ?_⟩
    dsimp only
    rw [he x hx]
    exact hs x hx
  refine (error_from_modes (by decide) ht (by norm_num) (by norm_num) h₀).trans ?_
  rw [value_eq (by norm_num : (1:ℝ)<80)]
  norm_num

theorem smooth10 (h : |u-v| ≤ 1e-15) : u^2 ≤ 1.5*v^2+3e-30 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg (2*(u-v)-v)]

def sample10 (j : ℕ) := phasePoint (node 10 j)

theorem range10 (s : ℝ) : |phasePoint s-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (Real.abs_cos_le_one _)).trans (by norm_num)

theorem row10 {w f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : PhaseApprox f 2e5 0)
    (hw : 0 ≤ w (phasePoint t))
    (hr : ∀ j, w (phasePoint t) ≤ 2*w (sample10 j)) :
    w (phasePoint t) * f (phasePoint t)^2 ≤
      7.8 * ∑ j ∈ Finset.range 11, lob10 t j*(w (sample10 j)*f (sample10 j)^2) + w (phasePoint t)*3e-30 := by
  let F (s : ℝ) := f (phasePoint s)
  have hh := (smooth10 (expand10 hp ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (interp10_sq ht F) (by norm_num : (0:ℝ) ≤ 1.5)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (hr j)
    (mul_nonneg (show 0 ≤ 3.9*lob10 t j from mul_nonneg (by norm_num) (abs_nonneg _))
      (sq_nonneg (f (sample10 j))))
  unfold sample10 at h ⊢
  unfold F
  linarith only [h]

theorem energy10 {ι : Type} [Fintype ι] 
    {w f : ℝ → ι → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : ∀ i, PhaseApprox (fun x => f x i) 2e5 0)
    (hw : ∀ i, 0 ≤ w (phasePoint t) i)
    (hu : ∑ i, w (phasePoint t) i ≤ 11)
    (hr : ∀ i j, w (phasePoint t) i ≤ 2*w (sample10 j) i)
    (hs : ∀ j : ℕ, j ≤ 10 → ∑ i, w (sample10 j) i * f (sample10 j) i ^ 2 ≤ 3.01e-30) :
    ∑ i, w (phasePoint t) i * f (phasePoint t) i ^ 2 ≤ 9.5e-29 := by
  refine (Finset.sum_le_sum fun i _ => row10 (w:=fun x => w x i) ht (hp i) (hw i) (hr i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
  have he : ∑ i, w (phasePoint t) i * 3e-30 ≤ 11 * 3e-30 := by
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hu (by norm_num)
  apply le_trans _ (show (7.8:ℝ)*(2.6*3.01e-30)+11*3e-30 ≤ 9.5e-29 by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) he
  apply le_trans _ (mul_le_mul_of_nonneg_right (lob10_sum ht) (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ ϕ t : ℝ}

theorem slope10 (i : Cell) (j : Fin 48) :
    PhaseApprox (fun s => truncatedSlope s i j) 2e5 0 := by
  refine physical_ellipse (F:=fun z => cRow false true i z (ruleNode j))
    (fun _ ht => cRow_diff (large_regular ht) true i _)
    (fun _ ht => (large_row_bound ht ((nodes_checked j).2.le.trans (by norm_num)) true i).le.trans
      (by norm_num)) ?_
  intro s hs
  try dsimp only
  rw [phase_real_row hs,Complex.ofReal_re,truncatedSlope,nodeSignal,nodePoint,wide_from_cell hs,
    show fitted0 s = phaseFit false s from rfl,sub_self,abs_zero]

theorem edge10 (k : Fin 11) :
    PhaseApprox (fun s => edgeGap cutRow60 s k) 2e5 0 := by
  refine physical_ellipse (F:=complexEdge k)
    (fun _ ht => (cRow_diff (large_regular ht) false _ 1).sub
      (cRow_diff (large_regular ht) false _ (-1))) ?_ ?_
  · intro z hz
    unfold complexEdge
    exact (norm_sub_le _ _).trans ((add_le_add (large_row_bound hz (by norm_num) false _).le
      (large_row_bound hz (by norm_num) false _).le).trans (by norm_num))
  intro s hs
  rw [edge_real hs,Complex.ofReal_re,sub_self,abs_zero]

structure Sample10 (j : ℕ) : Prop where
  energy : originalEnergy classical (sample10 j) ≤ 3e-30
  jumps : jumpEnergy classical (sample10 j) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → |onCell classical i (sample10 j) (node 24 k)| ≤ 1.2e-12

def Samples10 := ∀ j : ℕ, j ≤ 10 → Sample10 j

theorem bounded_mass (ht : |θ-phase| ≤ 0.004) :
    ∑ a : Cell × Fin 48, nodeWeight θ a.1 a.2 ≤ 11 := by
  have hb : phaseLarge θ := (disk_real ht).trans (by norm_num)
  have hi (i : Cell) (j : Fin 48) : nodeWeight θ i j ≤ |ruleCoeff j| * 0.4 := by
    have h := large_source hb (nodes_checked j).2.le i
    rw [real_phase_source,Complex.norm_real,Real.norm_eq_abs] at h
    have hw : ruleCoeff j * sourceW (phaseCut θ) i (ruleNode j) = nodeWeight θ i j := by
      rw [sourceW,nodeWeight,mul_assoc]
      rfl
    rw [←hw]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  rw [Fintype.sum_prod_type]
  refine le_trans (b:=∑ _ : Cell,(2.01*0.4:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hi i j).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right weights_norm (by norm_num)

theorem bounded_jumps (s : ℝ) : ∑ k, sourcePdf (phaseCut s (free k)) ≤ 11 := by
  refine le_trans (b:=∑ _ : Fin 11,(1:ℝ)) ?_ (by norm_num)
  exact Finset.sum_le_sum fun _ _ => (source_upper _).trans (by norm_num)

theorem original10 (h : Samples10) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    originalEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (a : Cell × Fin 48) := nodeWeight s a.1 a.2
  let f (s : ℝ) (a : Cell × Fin 48) := truncatedSlope s a.1 a.2
  have he (s : ℝ) (hs : |s-phase| ≤ 0.004) :
      (complexEnergy s).re = ∑ i, w s i * f s i ^ 2 := by
    rw [value_energy hs,Fintype.sum_prod_type]
  have hh : (complexEnergy (phasePoint t)).re ≤ 9.5e-29 := by
    rw [he _ (range10 _)]
    refine energy10 (w:=w) (f:=f) ht (fun a => slope10 a.1 a.2)
      (fun a => (wide_small_weight (range10 _) _ _).1.le)
      (bounded_mass (range10 _))
      (fun a j => weight35 (range10 _) (range10 _) a.1 a.2) ?_
    intro j hj
    have hj' : |sample10 j-phase| ≤ 0.004 := range10 _
    rw [←he _ hj']
    linarith only [(abs_le.mp (error_energy hj')).1,(h j hj).energy]
  linarith only [(abs_le.mp (error_energy (range10 t))).2,hh]

theorem jumps10 (h : Samples10) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    jumpEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (k : Fin 11) := sourcePdf (phaseCut s (free k))
  have hh : (complexJumps (phasePoint t)).re ≤ 9.5e-29 := by
    rw [value_jumps (range10 _)]
    refine energy10 (w:=w) (f:=edgeGap cutRow60) ht edge10
      (fun _ => (sourcePdf_pos _).le) (bounded_jumps _)
      (fun k j => seam35 (range10 _) (range10 _) k) ?_
    intro j hj
    have hj' : |sample10 j-phase| ≤ 0.004 := range10 _
    unfold w
    rw [←value_jumps hj']
    linarith only [(abs_le.mp (error_jumps hj')).1,(h j hj).jumps]
  linarith only [(abs_le.mp (error_jumps (range10 t))).2,hh]

theorem strip10 (h : Samples10) (ht : |θ-phase| ≤ 0.00026)
    (i : Cell) (k : ℕ) (hk : k ≤ 24) :
    |onCell classical i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := true_strips i (node 24 k)
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 10) : |f (node 10 j)| ≤ 1.2e-12 + 1e-30 := by
    have hu : |onCell classical i (sample10 j) (node 24 k)-f (node 10 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hu
    exact (abs_le.mpr (by
      obtain ⟨l,r⟩ := abs_le.mp ((h j hj).strips i k hk)
      obtain ⟨a,b⟩ := abs_le.mp hu
      constructor <;> linarith only [a,b,l,r]))
  have hv : valueTail 1e5 80 10 ≤ 1e-13 := by rw [value_eq (by norm_num : (1:ℝ)<80)];norm_num
  have hv' := transfer (norm10 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<10) hπ (by norm_num) (by norm_num) hF.expands).trans hv)
    (he t hπ)
  exact hv'.trans (by norm_num)

theorem nominal10 (h : Samples10) (ht : |θ-phase| ≤ 0.00026) : NominalTests classical θ := by
  obtain ⟨t,hπ,he⟩ := phase_coordinate ht
  refine ⟨he.symm ▸ original10 h hπ,?_,?_⟩
  · change jumpEnergy classical θ < _
    rw [he]
    exact jumps10 h hπ
  intro i x hx
  obtain ⟨z,hz,rfl⟩ := cell_coordinate (ht.trans (by norm_num)) (q:=1.15) (by norm_num) i x hx
  have hc := full_cell_error classical (ht.trans (by norm_num))
  exact (transfer (f:=onCell classical i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (strip10 h ht i) (hc i z hz)
    (show |onCell classical i θ z - onCell classical i θ z| ≤ 0 by simp)).trans_lt (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
end

/- Source module: CP57Round_T_M -/
@[expose] public section

/-! ### CP57Round_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Metric
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {θ ϕ x y : ℝ} {F : ℂ → ℂ}

def roundedPhase (j : ℕ) := phase+0.00026*roundedCos 10 j
theorem rounded_phase (j : ℕ) : |roundedPhase j-phase| ≤ 0.004 := by
  rw [roundedPhase,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (rounded_bound _ _)).trans (by norm_num)

theorem phase_difference {j : ℕ} (hj : j ≤ 10) :
    |phasePoint (node 10 j)-roundedPhase j| ≤ 8e-58 := by
  rw [phasePoint,roundedPhase,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hj) (by norm_num)).trans (by norm_num)

theorem rounded_phase_lip {j : ℕ} (hj : j ≤ 10)
    (hd : ∀ z, phaseLarge z → DifferentiableAt ℂ F z)
    (hb : ∀ z, phaseLarge z → ‖F z‖ ≤ 1e15) :
    |(F (phasePoint (node 10 j))).re-(F (roundedPhase j)).re| ≤ 2e-40 := by
  have hs (z : ℂ) (hz : z ∈ closedBall (pinned:ℂ) (0.004+0.005)) : phaseLarge z := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hz.trans (by norm_num)
  have he := disk_lip (F:=F) (r:=0.004) (c:=(pinned:ℂ)) (M:=1e15)
    (x:=phasePoint (node 10 j)) (y:=roundedPhase j)
    (fun z hz => hd z (hs z hz)) (fun z hz => hb z (hs z hz))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (range10 (node 10 j)))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (rounded_phase j))
  exact he.trans ((mul_le_mul_of_nonneg_left (phase_difference hj)
    (by norm_num : (0:ℝ) ≤ 1e15*0.005⁻¹)).trans (by norm_num))

theorem rounded_energy_diff {j : ℕ} (hj : j ≤ 10) :
    |originalEnergy classical (phasePoint (node 10 j))-meshEnergy (roundedPhase j)| ≤ 3.1e-33 := by
  have hh := rounded_phase_lip (F:=complexEnergy) hj (fun _ => complex_energy_diff)
    (fun _ => complex_energy_bound)
  have hs := abs_sub_le (originalEnergy classical (phasePoint (node 10 j)))
    (complexEnergy (phasePoint (node 10 j))).re (complexEnergy (roundedPhase j)).re
  have ht := error_energy (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_energy_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_energy (range10 (node 10 j))) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_jump_diff {j : ℕ} (hj : j ≤ 10) :
    |jumpEnergy classical (phasePoint (node 10 j))-meshJump (roundedPhase j)| ≤ 2.3e-33 := by
  have hh := rounded_phase_lip (F:=complexJumps) hj (fun _ => complex_jumps_diff)
    (fun _ => complex_jumps_bound)
  have hs := abs_sub_le (jumpEnergy classical (phasePoint (node 10 j)))
    (complexJumps (phasePoint (node 10 j))).re (complexJumps (roundedPhase j)).re
  have ht := error_jumps (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_jump_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_jumps (range10 (node 10 j))) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_slope_phase {j : ℕ} (hj : j ≤ 10) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 (phasePoint (node 10 j))) (phasePoint (node 10 j)) i x -
      rowG (fitted0 (roundedPhase j)) (roundedPhase j) i x| ≤ 3e-40 := by
  have hh := rounded_phase_lip (F:=fun z => cRow false true i z x) hj
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num))
  have ht := slope_approx (rounded_phase j) i hx
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add (slope_approx (range10 (node 10 j)) i hx)
    ((abs_sub_le _ _ _).trans (add_le_add hh ht))).trans (by norm_num))

theorem rounded_strip_diff {j k : ℕ} (hj : j ≤ 10) (hk : k ≤ 24) (i : Cell) :
    |onCell classical i (phasePoint (node 10 j)) (node 24 k) -
      val430 (strip430 (roundedPhase j) i (roundedCell k))| ≤ 5.1e-14 := by
  let x := 1.15*Real.cos (node 24 k)
  let θ := phasePoint (node 10 j)
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hi : inCell i 1.15 θ (node 24 k) = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  have h₀ := rounded_slope_phase hj i hx
  have h₁ := rounded_slope_cell (rounded_phase j) hk i
  have h₂ := strip_error (rounded_phase j) i (rounded_cell k)
  have h₃ := strip430_error (rounded_phase j) i (rounded_cell k)
  rw [abs_sub_comm] at h₃
  change |onCell classical i θ _ - _| ≤ _
  rw [onCell,hi,physical_source_row classical (range10 (node 10 j)),actual_fitted (range10 (node 10 j))]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ ((abs_sub_le _ _ _).trans
    (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))))).trans (by norm_num))

structure RationalSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 10 → 10^32*weightedEnergy (roundedPhase j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 10 → 10^33*weightedJumps (roundedPhase j) ≤ 147*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 10 →
    10^14*|strip430 (roundedPhase j) i (roundedCell k)| ≤ 114*(d430:ℤ)

theorem RationalSamples.physical (h : RationalSamples) : Samples10 := by
  intro j hj
  refine ⟨?_,?_,?_⟩
  · unfold sample10
    let θ := roundedPhase j
    have hu : 10^32*(weightedEnergy θ:ℝ) ≤ 299*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (weightedEnergy θ:ℝ)/(d430:ℝ)^3 ≤ 2.99e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := energy_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_energy_diff hj)).2,he,hh]
  · unfold sample10
    let θ := roundedPhase j
    have hu : 10^33*(weightedJumps θ:ℝ) ≤ 147*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (weightedJumps θ:ℝ)/(d430:ℝ)^3 ≤ 1.47e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := jumps_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_jump_diff hj)).2,he,hh]
  · intro i k hk
    unfold sample10
    let θ := roundedPhase j
    let z := roundedCell k
    have hu : 10^14*|(strip430 θ i z:ℝ)| ≤ 114*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.14e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    linarith only [he,(abs_sub_abs_le_abs_sub _ _).trans (rounded_strip_diff hj hk i)]


theorem nominal_from_rational (h : RationalSamples) (ht : |θ-phase| ≤ 0.00026) :
    NominalTests classical θ := nominal10 h.physical ht

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end
end

/-! ### CP70SharpPin_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.PinAccuracy
open Parameters V11 Flow
open Wits.Gaussian.V13.Discrete
open Complex (I)
open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ}
variable {F : ℂ → ℂ} {A B D M W : ℝ} {q : Bool}
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 3200
set_option autoImplicit false
set_option Elab.async false
section
variable {z : ℂ}

def nearPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 14 then rWeight m U x j else 0
def farPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 14 then 0 else rWeight m U x j
def farTotal (m U : ι → ℝ) (a x : ℝ) := ∑ j, farPart m U a x j

theorem clip_order (x : ℝ) (hu : |u| ≤ 45) (hf : ¬ |u-clipped44 x| ≤ 14)
    (hn : |w-clipped44 x| ≤ 14) :
    (x-clipped44 x)*(u-w) ≤ 0 := by
  have ho := lt_abs.mp (lt_of_not_ge hf)
  obtain ⟨hl,hr⟩ := abs_le.mp hn
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  rcases le_or_gt x (-44) with h|h
  · have he : clipped44 x = -44 := max_eq_left ((min_le_right _ _).trans h)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [he,h])
      (by rcases ho with h'|h' <;> linarith only [h1,hr,he,h'])
  rcases le_or_gt x 44 with h'|h'
  · rw [show clipped44 x=x by rw [clipped44,min_eq_right h',max_eq_right h.le],sub_self,zero_mul]
  have he : clipped44 x = 44 := by rw [clipped44,min_eq_left h'.le,max_eq_right (by norm_num)]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [he,h'])
    (by rcases ho with h''|h'' <;> linarith only [h2,hl,he,h''])


theorem density_split (m U : ι → ℝ) (a x : ℝ) :
    rDensity m U x = farTotal m U a x + ∑ j, nearPart m U a x j := by
  rw [rDensity,farTotal,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [farPart,nearPart]
  split <;> simp

theorem tilt_compare (h : StripData m U) (x : ℝ) (i j : ι) :
    farPart m U (clipped44 x) x i * nearPart m U (clipped44 x) (clipped44 x) j ≤
      farPart m U (clipped44 x) (clipped44 x) i * nearPart m U (clipped44 x) x j := by
  unfold farPart nearPart
  by_cases hi : |U i-clipped44 x| ≤ 14
  · simp [hi]
  by_cases hj : |U j-clipped44 x| ≤ 14
  · simp only [if_neg hi,if_pos hj,rWeight]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (m i) (gauss (clipped44 x-U i))]
    exact mul_le_mul_of_nonneg_left (gaussian_tilt (clip_order x (h.limits i) hi hj))
      (mul_pos (h.positive _) (h.positive _)).le
  simp [hj]

theorem fraction_shrinks (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x * rDensity m U (clipped44 x) ≤
    farTotal m U (clipped44 x) (clipped44 x)*rDensity m U x := by
  rw [density_split m U (clipped44 x) (clipped44 x),density_split m U (clipped44 x) x,
    mul_add,mul_add,mul_comm (farTotal m U (clipped44 x) (clipped44 x))
      (farTotal m U (clipped44 x) x),add_le_add_iff_left]
  rw [farTotal,farTotal,Finset.sum_mul_sum,Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tilt_compare h x i j


theorem posterior_fraction (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x / rDensity m U x ≤
    farTotal m U (clipped44 x) (clipped44 x)/rDensity m U (clipped44 x) :=
  (div_le_div_iff₀ (real_weight_pos h _) (real_weight_pos h _)).mpr (fraction_shrinks h x)


theorem turn_cos (ht : |t| ≤ 0.096) (hu : |u-a| ≤ 14) :
    0.224 < Real.cos ((u-a)*t) := by
  have he : |(u-a)*t| ≤ 14*0.096 := by
    rw [abs_mul]
    exact mul_le_mul hu ht (abs_nonneg _) (by norm_num)
  rw [←Real.cos_abs]
  have ha : 0.224 < Real.cos (14*0.096) := by rw [show (14:ℝ)*0.096=16*84e-3 by norm_num];exact cos_1344
  exact ha.trans_le
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_d4]) he)

theorem slim_tail : 2*Real.exp (-98) < 0.001*Real.exp (-80) := by
  rw [show (-98:ℝ) = -18+ -80 by norm_num,Real.exp_add,←mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
    (show (2.718:ℝ)^18 ≤ Real.exp 18 by simpa using exp_lower_nat 18))
    (by norm_num : (0:ℝ)≤2)).trans_lt ?_
  norm_num


theorem small_weight_tail (h : StripData m U) (a : ℝ) :
    farTotal m U a a < 2*Real.exp (-98) := by
  have hc : unitFactor < 0.4 := normal_hull.2.trans (by norm_num)
  have he : (∑ i, m i)*(unitFactor*Real.exp (-98)) < 2*Real.exp (-98) := by
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right h.total norm_pos.le).trans_lt
      (by linarith only [hc])) (Real.exp_pos _)
  rw [Finset.sum_mul] at he
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) he
  rw [farPart]
  split
  · exact (mul_pos (h.positive _) (mul_pos norm_pos (Real.exp_pos _))).le
  next hj =>
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) (lt_of_not_ge hj).le 2
    rw [abs_sub_comm,sq_abs] at hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hs])) norm_pos.le) (h.positive _).le


theorem relative_far (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x < 0.001*rDensity m U x := by
  have hl := (small_weight_tail h (clipped44 x)).trans
    (slim_tail.trans (mul_lt_mul_of_pos_left (real_floor h (clip_bounds x)) (by norm_num)))
  exact (div_lt_iff₀ (real_weight_pos h x)).mp ((posterior_fraction h x).trans_lt
    ((div_lt_iff₀ (real_weight_pos h _)).mpr hl))

theorem rotate_weight (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.096) (j : ι) :
    0.224*rWeight m U x j-1.224*farPart m U (clipped44 x) x j ≤
      rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have hp := weight_pos h x j
  rw [farPart]
  split
  next hj => linarith only [mul_le_mul_of_nonneg_left (turn_cos ht hj).le hp.le]
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((U j-clipped44 x)*t)) hp.le]


theorem strip_projection (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.096) :
    0.22*rDensity m U x <
      ∑ j, rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => rotate_weight h x ht j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←rDensity,←farTotal] at he
  linarith only [he,relative_far h x,real_weight_pos h x]

theorem strip_modulus (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    0.22*(∑ j, ‖cWeight m U z j‖) < ‖cDensity m U z‖ := by
  have hh := mul_lt_mul_of_pos_right (strip_projection h z.re hz) (Real.exp_pos (z.im^2/2))
  rw [←rotated_mass,mul_assoc] at hh
  have ht := hh.trans_le (Complex.re_le_norm _)
  rw [norm_mul,tiltRotation,Complex.norm_exp_ofReal_mul_I,one_mul] at ht
  simp only [cWeight_norm h,←Finset.sum_mul]
  exact ht

theorem strip_nonzero (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    cDensity m U z ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (strip_modulus h hz))

theorem receiver_modulus (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    ‖cReceiver m U z‖ < 206 := by
  have hp := norm_pos_iff.mpr (strip_nonzero h hz)
  rw [cReceiver,norm_div,div_lt_iff₀ hp,cMoment]
  have hb : ‖∑ j, cWeight m U z j * (U j:ℂ)‖ ≤ 45*(∑ j, ‖cWeight m U z j‖) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.limits j) (norm_nonneg _)
  linarith only [hp,hb,strip_modulus h hz]

theorem strip_analytic (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    AnalyticAt ℂ (cReceiver m U) z := by
  have hd : Differentiable ℂ (cDensity m U) := by unfold cDensity cWeight complexPhi;fun_prop
  have hn : Differentiable ℂ (cMoment m U) := by unfold cMoment cWeight complexPhi;fun_prop
  exact (hn.analyticAt z).div (hd.analyticAt z) (strip_nonzero h hz)


theorem gaussian_scale (ht : |t| ≤ 0.096) :
    Real.exp (t^2/2) ≤ 1.005 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  refine (Real.exp_le_exp.mpr (by linarith only [hh] : t^2/2 ≤ 0.0047)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem weighted_factor (q : Bool) {e z : ℂ} {d : ℝ} (he : ‖e‖ ≤ 252) (hz : ‖z‖ ≤ |d|+0.096) :
    ‖integrandFactor q e z‖*1.005 ≤ 75000+d^2*25000 := by
  cases q
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg d]
  rw [integrandFactor,if_pos rfl,norm_mul]
  have hh := mul_le_mul he (norm_add_le (1:ℂ) (e*z/2)) (norm_nonneg _) (by norm_num)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat] at hh
  have hl : 2*|d| ≤ 1+d^2 := by nlinarith only [sq_nonneg (|d|-1),sq_abs d]
  linarith only [hh,hl,mul_le_mul he hz (norm_nonneg _) (by norm_num),sq_nonneg d]

theorem strip_dominance (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.096)
    (q : Bool) (x : ℝ) :
    ‖stripRow q m U u (yStrip x t)‖ ≤ 1.25*polyMajor u x := by
  have he : ‖(u:ℂ)-cReceiver m U (yStrip x t)‖ ≤ 252 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,receiver_modulus h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2])]
  have hz : ‖yStrip x t-u‖ ≤ |x-u|+0.096 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,(yStrip_values _ _).2,
      Complex.ofReal_im,Complex.ofReal_re,sub_zero]
    linarith only [ht]
  rw [stripRow,norm_mul,exact_envelope,Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,
    (yStrip_values _ _).2,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    mul_left_comm,←mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (gaussian_scale ht) (norm_nonneg _)).trans
      (weighted_factor q he hz)) (bell_positive _).le).trans ?_
  unfold polyMajor
  exact le_of_eq (by ring)


theorem stripRow_analytic (h : StripData m U) (hz : |z.im| ≤ 0.096) (u : ℝ) (q : Bool) :
    AnalyticAt ℂ (stripRow q m U u) z := by
  have hc := strip_analytic h hz
  have hu : AnalyticAt ℂ (fun z : ℂ => z-u) z := analyticAt_id.sub analyticAt_const
  have he : AnalyticAt ℂ (fun z : ℂ => (u:ℂ)-cReceiver m U z) z :=
    analyticAt_const.sub hc
  have hp : AnalyticAt ℂ (fun z : ℂ => complexPhi (z-u)) z := by
    apply Differentiable.analyticAt
    unfold complexPhi
    fun_prop
  unfold stripRow
  apply AnalyticAt.mul _ hp
  cases q
  · exact he.pow 2
  exact he.mul (analyticAt_const.add ((he.mul hu).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)))

theorem stripRow_integral (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.096) (q : Bool) :
    Integrable (fun x : ℝ => stripRow q m U u (yStrip x t)) ∧
    (∫ x : ℝ, ‖stripRow q m U u (yStrip x t)‖) ≤ 10^5 := by
  have hc : Continuous (fun x : ℝ => stripRow q m U u (yStrip x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h' : |(yStrip x t).im| ≤ 0.096 := by rwa [(yStrip_values _ _).2]
    have hx : ContinuousAt (fun s : ℝ => yStrip s t) x := by unfold yStrip;fun_prop
    change ContinuousAt (stripRow q m U u ∘ (fun s : ℝ => yStrip s t)) x
    exact ContinuousAt.comp (f:=fun s : ℝ => yStrip s t) (g:=stripRow q m U u)
      (stripRow_analytic h h' u q).continuousAt hx
  have hi := (major_integral u).1.const_mul (1.25:ℝ)
  have he := ae_of_all volume (strip_dominance h hu ht q)
  have hh := hi.mono' hc.aestronglyMeasurable he
  refine ⟨hh,(integral_mono_ae hh.norm hi he).trans ?_⟩
  rw [integral_const_mul,(major_integral u).2]
  norm_num


theorem mesh_135 : 2*10^5/(Real.exp (2*Real.pi*135*0.096)-1) < 2/10^30 := by
  have he := (exp_lower_nat 81).trans (Real.exp_le_exp.mpr
    (show (81:ℕ) ≤ 2*Real.pi*135*0.096 by norm_num;linarith [Real.pi_gt_d2]))
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ)<Real.exp (2*Real.pi*135*0.096)-1)]
  linarith only [he]


def Observed135 (θ : ℝ) : Prop :=
  ∀ (q : Bool) (x u : ℝ), |x| ≤ 50 → |u| ≤ 45 →
    |mesh135 q θ x u-shortRow q (gridFit θ) x u| ≤ 1/10^29


def StripRows (θ : ℝ) : Prop := ∀ q : Bool, ∀ u : ℝ, |u| ≤ 45 →
    ∃ (F : ℂ → ℂ) (D : ℝ), Band F (1/0.096) (10^5) D ∧
      ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)


theorem grid135_integral (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (h : Band F (1/0.096) (10^5) D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 2.1/10^30 := by
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.096)
    (by norm_num)).trans_lt mesh_135
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := grid135_tail ht hu h hf
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem observed135_of_strip (ht : |θ-pinned| ≤ 0.000000035) (hs : StripRows θ) :
    Observed135 θ := by
  intro q x u _ hu
  obtain ⟨F,D,h,hf⟩ := hs q u hu
  refine (abs_sub_le _ (row0 q (gridFit θ) x u) _).trans ?_
  have hr := real_trunc (measurable_grid θ) (grid_fit_range ht) hu q x
  refine (add_le_add le_rfl hr.le).trans ?_
  rw [mesh135,real_row,add_sub_add_left_eq_sub]
  exact (add_le_add (grid135_integral ht hu h hf).le le_rfl).trans (by norm_num)


theorem strip_band (h : StripData m U) (hu : |u| ≤ 45) (q : Bool) :
    Band (stripRow q m U u) (1/0.096) (10^5) (600000*Real.exp (u^2)) where
  large := by norm_num
  pos := by norm_num
  decay := by positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact stripRow_analytic h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2]) u q
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact (strip_dominance h hu ht q x).trans (poly_decay u x)
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    exact stripRow_integral h hu ht q

theorem nominal_strip (ht : |θ-pinned| ≤ 0.000000035) : StripRows θ := by
  intro q u hu
  refine ⟨_,_,strip_band (actual_nominal ht) hu q,?_⟩
  intro y
  rw [stripRow,receiver_real_line,part_cast,integrandC]

theorem phase_grid_exact (ht : |θ-pinned| ≤ 0.000000035) : Observed135 θ :=
  observed135_of_strip ht (nominal_strip ht)



end
section
variable {z : ℝ}
theorem mesh_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 58) :
    ∃ i j, |y-nodeSignal θ i j| ≤ 13.5 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hh⟩ := central_grid ht hc
    exact ⟨i,j,hh.le.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h := terminal_band ht 0
  rcases lt_abs.mp hc with ha|ha
  · obtain ⟨_,hv⟩ := abs_lt.mp (grid_amplitude ht 12 0)
    refine ⟨12,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hu,h.2,hv,ha]
  obtain ⟨hv,_⟩ := abs_lt.mp (grid_amplitude ht 0 0)
  refine ⟨0,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,h.1,hv,ha]


theorem phase_density (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 58) :
    Real.exp (-151) < gridDensity θ y := by
  obtain ⟨i,j,h⟩ := mesh_witness ht hy
  refine lt_of_lt_of_le ?_ (retain_one ht y i j)
  rw [show (-151:ℝ) = -(59+92) by norm_num]
  exact signal_contribution ht y 92 (by nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2])


theorem exp151 : 2/10^66 < Real.exp (-151) := by
  rw [Real.exp_neg,←one_div,lt_div_iff₀ (Real.exp_pos _)]
  have h : Real.exp 151 ≤ (2.72:ℝ)^151 := by
    rw [show (151:ℝ)=(151:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2/10^66)).trans_lt ?_
  norm_num



theorem central_lower (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    1/10^66 < approxMass θ k := by
  have hl : |grid135 k| ≤ 60 := hk.trans (by norm_num)
  linarith only [exp151,phase_density ht hk,(abs_le.mp (mass430_error ht hl)).1]
theorem mean430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    |approxMean θ k/approxMass θ k-gridFit θ (grid135 k)| ≤ 2/10^40 := by
  have hm := central_lower ht hk
  have hp : 0 < approxMass θ k := lt_trans (by norm_num) hm
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := norm624 (centered_mean ht (hk.trans (by norm_num)))
  simp only [Finset.sum_sub_distrib] at hh
  rw [phase_orthogonal ht _,sub_zero] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  exact hh.trans (by linarith only [hm])


theorem tightened_fit (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| ≤ 2/10^40+eps430 := by
  have hp := central_lower ht hk
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  exact (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans
    ((add_le_add (phase_width _) (mean430_error ht hk)).trans (le_of_eq (add_comm _ _)))


theorem rowAtom_gap (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105)
    (he : |b-a| ≤ 2/10^40+2*eps430) (hz : |z-t| ≤ eps430) :
    |rowAtom q b z-rowAtom q a t| ≤ 3/10^36 := by
  have hh : |b| ≤ 91 := by
    linarith only [abs_sub_abs_le_abs_sub b a,ha,he,eps430_tiny]
  have hw : |b+a| ≤ 181 := (abs_add_le _ _).trans (by linarith only [hh,ha])
  have hd : |b^2-a^2| ≤ (2/10^40+2*eps430)*181 := by
    rw [show b^2-a^2 = (b-a)*(b+a) by ring,abs_mul]
    exact mul_le_mul he hw (abs_nonneg _) (by linarith only [eps430_pos])
  cases q
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    linarith only [hd,eps430_tiny]
  rw [rowAtom,rowAtom,if_pos rfl,if_pos rfl,
    show b*(1+b*z/2)-a*(1+a*t/2) =
      (b-a)+((b^2-a^2)*t+b^2*(z-t))/2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := mul_le_mul hd ht (abs_nonneg _) (by linarith only [eps430_pos])
  have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh 2) hz (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le ((b^2-a^2)*t) (b^2*(z-t))
  rw [abs_mul,abs_mul,abs_pow] at h3
  linarith only [h3,h1,h2,eps430_tiny,he]


/- For large observations the posterior is allowed the original bound,
   retaining the Gaussian factor in the error estimate. -/
theorem tail_kernel (ht : |u| ≤ 45) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (hh : ¬ |grid135 k| ≤ 58) : val430 (mesh430 (sf430 u) k) ≤ 1/10^6 := by
  have ha : 13 < |grid135 k - u| := by
    have hx := abs_add_le (grid135 k - u) u
    rw [sub_add_cancel] at hx
    linarith only [ht,hh,hx]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) ha.le 2
  rw [sq_abs] at hs
  have he : Real.exp (-((grid135 k-u)^2/2)) ≤ 1/10^7 := by
    refine (Real.exp_le_exp.mpr (show -((grid135 k-u)^2/2) ≤ -20 by linarith only [hs])).trans ?_
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num)
      (show (2.718:ℝ)^20 ≤ Real.exp 20 by simpa using exp_lower_nat 20)).trans (by norm_num)
  have hg : gauss (grid135 k-u) ≤ 1/10^7 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (normal_hull.2.le.trans (by norm_num))).trans he
  linarith only [hg,(abs_le.mp (likelihood_budget hk ht)).2]

theorem mesh_atom_error (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hu : |u| ≤ 45) {k : ℤ} (hk : k ∈ retained135) :
    |meshAtom q θ u k-rowPart q (gridFit θ) u (grid135 k)| ≤ 3.1/10^32 := by
  have hy := mesh135_range hk
  have he : |u-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add hu (grid_fit_range ht _)).trans (by norm_num))
  have hz : |grid135 k-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hd : |grid135 k-val430 (sf430 u)-(grid135 k-u)| ≤ eps430 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact phase_width _
  rw [meshAtom,row_part_real]
  refine (abs_sub_le _
    (rowAtom q (u-gridFit θ (grid135 k)) (grid135 k-u)*val430 (mesh430 (sf430 u) k)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (kernel430_unit _ _).1]
  refine (add_le_add (b:=3/10^32) ?_
    (mul_le_mul (rowAtom_bound q he hz) (likelihood_budget hy hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)
  by_cases h : |grid135 k| ≤ 58
  · have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
        2/10^40+2*eps430 := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add (phase_width _) (tightened_fit ht h)).trans
        (by linarith))
    exact (mul_le_of_le_one_right (abs_nonneg _) (kernel430_unit _ _).2).trans
      ((rowAtom_gap q he hz hg hd).trans (by norm_num))
  have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
      2/10^31+2*eps430 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (Wits.Gaussian.V13.FixedPath.tightened_fit ht hy)).trans
      (by linarith))
  exact (mul_le_mul (Wits.Gaussian.V13.FixedPath.rowAtom_gap q he hz hg hd)
    (tail_kernel hu hy h) (kernel430_unit _ _).1 (by norm_num)).trans (by norm_num)
end
theorem noise_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool) (hu : |u| ≤ 45) :
    |val430 (noise430 q θ u)-
      (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135| ≤
      eps430+16201*(3.1/10^32)/135 := by
  rw [noise_exact]
  refine (abs_sub_le _ ((∑ k ∈ retained135, meshAtom q θ u k)/135) _).trans
    (add_le_add (phase_width _) ?_)
  rw [←sub_div,←Finset.sum_sub_distrib]
  exact mesh135_sum fun _ hk => mesh_atom_error ht q hu hk


theorem row_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (row430 q θ x u)-mesh135 q θ x u| < 3.73/10^30 := by
  rw [row430,phase_add,mesh135,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (effort_budget q hx hu)
    (noise_budget ht q hu)).trans_lt (by linarith only [eps430_tiny]))


theorem g430_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)| < 3.73/10^30 :=
  row_budget ht _ (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
    (grid_amplitude ht i j).le


theorem jump430_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    |val430 (jump430 θ k)-meshJump θ k| < 7.46/10^30 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [jump430,phase_sub,meshJump,sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (row_budget ht false hl.1 hl.2)
    (row_budget ht false hr.1 hr.2)).trans_le (by norm_num))

theorem g430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-meshG θ i j| ≤ 2/10^29 := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  exact (abs_sub_le _ (mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)) _).trans
    ((add_le_add (g430_error ht i j).le (ho true _ _ hx (grid_amplitude ht i j).le)).trans
      (by norm_num))

theorem jump430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |val430 (jump430 θ k)-costJump true θ k| < 1/10^28 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  refine (abs_sub_le _ (meshJump θ k) _).trans_lt ((add_le_add (jump430_error ht k).le le_rfl).trans_lt ?_)
  rw [costJump,meshJump,costEnd,costEnd,if_pos rfl,if_pos rfl,sub_sub_sub_comm]
  have h := (abs_sub _ _).trans (add_le_add (ho false _ _ hl.1 hl.2) (ho false _ _ hr.1 hr.2))
  linarith only [h]


theorem weighted_product {g w l : ℝ} {m : ℤ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : |l| ≤ 4)
    (hg : |g| ≤ 20000) (ha : |a-g| ≤ 1/10^28)
    (hm : |val430 m-w| ≤ 10261*eps430) :
    |a*val430 m*val430 (sf430 l)-g*w*l| ≤ 10^10*eps430+w*(4/10^28) := by
  have ha' : |a| ≤ 20001 := by linarith only [abs_sub_abs_le_abs_sub a g,ha,hg]
  have hm' : |val430 m| ≤ 2 := by
    have hh := abs_sub_abs_le_abs_sub (val430 m) w
    rw [abs_of_nonneg hw] at hh
    linarith only [hh,hm,hw',eps430_tiny]
  have h1 : |a*val430 m*val430 (sf430 l)-a*val430 m*l| ≤ 20001*2*eps430 := by
    rw [←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm' (abs_nonneg _) (by norm_num)) (phase_width _)
      (abs_nonneg _) (by norm_num)
  have h2 : |a*val430 m*l-a*w*l| ≤ 20001*(10261*eps430)*4 := by
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm (abs_nonneg _) (by norm_num)) hl
      (abs_nonneg _) (by have := eps430_pos;positivity)
  have h3 : |a*w*l-g*w*l| ≤ w*(4/10^28) := by
    rw [←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right ha hw) hl
      (abs_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
  refine (abs_sub_le _ (a*val430 m*l) _).trans ((add_le_add h1 ((abs_sub_le _ (a*w*l) _).trans
    (add_le_add h2 h3))).trans ?_)
  linarith only [eps430_pos]


theorem body430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |reducedBody θ i j-bodyTerm false true θ i j| ≤
      2*10^10*eps430+nodeWeight θ i j*(8/10^28) := by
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
    |reducedSeam θ k-costTerm false true θ k| ≤ 5/10^28 := by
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
    |(∑ i, ∑ j, reducedBody θ i j)-totalBody false true θ| ≤ 8/10^27 := by
  rw [totalBody,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 13) :
      |(∑ j, reducedBody θ i j)-∑ j, bodyTerm false true θ i j| ≤
      ∑ j, (2*10^10*eps430+nodeWeight θ i j*(8/10^28)) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => body430_bound ht ho i j)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [phase_total ht,eps430_tiny]


theorem force430_refined (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |val430 (force430 θ)-force0 θ| < 141/10^28 := by
  have h1 : |(∑ k, reducedSeam θ k)-totalCostTerm false true θ| ≤ 12*(5/10^28) := by
    simp only [totalCostTerm,seamSet,Bool.false_eq_true,if_false,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      seam430_bound ht ho k).trans (by norm_num))
  have h2 : |reducedForce θ-sampledForce θ| ≤ 8/10^27+12*(5/10^28) := by
    rw [reducedForce,sampledForce,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (body430_total ht ho) h1)
  rw [force_exact]
  refine (abs_sub_le _ (reducedForce θ) _).trans_lt ((add_le_add (phase_width _) ((abs_sub_le _
    (sampledForce θ) _).trans (add_le_add h2 le_rfl))).trans_lt ?_)
  rw [abs_sub_comm (sampledForce θ)]
  linarith only [(full_refit_statement ht).2.2.2,eps430_tiny]




open Wits.Gaussian.V14 Wits.Gaussian.V14.Phase


end Wits.Gaussian.V13.FixedPath.PinAccuracy
end
end
end

/- Source module: CP80ArcBridge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200

def siteCap : Fin 12 → ℕ := ![25,16,15,14,27,27,27,14,15,16,17,8]
def siteCode : Fin 12 → ℤ := ![-36,-28,-20,-13,-7,0,7,13,20,28,36,44]

theorem bound_coeff : ∑ j, ruleCoeff j ≤ (2.01:ℝ) := by
  have hc : 100 * (∑ j, weightW j) ≤ 201 * meshScale := by decide +kernel
  have h := (Int.cast_le (R:=ℝ)).mpr hc
  push_cast at h
  unfold ruleCoeff
  rw [←Finset.sum_div,div_le_iff₀ ruleScale_pos]
  linarith only [h]

theorem cap_check (i : Fin 12) :
    4 * ((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ (siteCap i:ℤ)*scale ∨
    (2 * ((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ (siteCap i:ℤ)*scale ∧
      ((cuts i.succ).sum ≤ -9*(scale:ℤ) ∨ 9*(scale:ℤ) ≤ (cuts i.castSucc).sum)) := by
  revert i
  decide +kernel

theorem cap_real (i : Fin 12) :
    8*span i phase ≤ (siteCap i:ℝ) ∨
    (4*span i phase ≤ (siteCap i:ℝ) ∧
      (short phase i.succ ≤ -9 ∨ 9 ≤ short phase i.castSucc)) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  unfold span short
  rw [edge,edge]
  unfold xs ordinate
  rcases cap_check i with h|⟨h,hr⟩
  · left
    have hh := (Int.cast_le (R:=ℝ)).mpr h
    push_cast at hh ⊢
    rw [←sub_div,div_div,←mul_div_assoc,div_le_iff₀ (mul_pos hs (by norm_num))]
    linarith only [hh]
  right
  constructor
  · have hh := (Int.cast_le (R:=ℝ)).mpr h
    push_cast at hh ⊢
    rw [←sub_div,div_div,←mul_div_assoc,div_le_iff₀ (mul_pos hs (by norm_num))]
    linarith only [hh]
  rcases hr with h|h
  · left
    rw [div_le_iff₀ hs]
    exact_mod_cast h
  right
  rw [le_div_iff₀ hs]
  exact_mod_cast h

theorem price_pdf (x : ℝ) :
    dens classical x ≤ 0.08 ∧ (9 ≤ |x| → dens classical x ≤ 0.04) := by
  rw [dens_eq rfl]
  change unitFactor/5 * Real.exp _ ≤ _ ∧ (_ → unitFactor/5 * Real.exp _ ≤ _)
  constructor
  · have he := Real.exp_le_one_iff.mpr (show -(x^2)/50 ≤ 0 by linarith only [sq_nonneg x])
    exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
      (by linarith only [normal_hull.2])
  intro hx
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) hx 2
  rw [sq_abs] at hh
  have ht : Real.exp (-(x^2)/50) ≤ 1/2 := by
    rw [neg_div, Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hh,Real.add_one_le_exp (x^2/50)])
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg norm_pos.le (by norm_num))).trans
    (by linarith only [normal_hull.2])

theorem cap_row (i : Fin 12) (j : Fin 48) :
    mass (i,j) ≤ ruleCoeff j * ((siteCap i:ℝ)/100) := by
  have hz := z_size (i,j)
  have hs : 0 < span i phase := by unfold span;linarith only [pin_ok i]
  let x := X i phase (z (i,j))
  have h := price_pdf x
  refine mul_le_mul_of_nonneg_left ?_ (le_trans (by norm_num) (nodes_checked j).1.le)
  change span i phase * dens classical x ≤ _
  rcases cap_real i with h1|⟨h1,h2⟩
  · linarith only [h1,mul_le_mul_of_nonneg_left h.1 hs.le]
  have hv : 9 ≤ |x| := by
    have hw : |span i phase*z (i,j)| ≤ span i phase := by
      rw [abs_mul,abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le hz
    have he : x = span i phase*z (i,j)+(short phase i.succ+short phase i.castSucc)/2 := rfl
    have hh : span i phase = (short phase i.succ-short phase i.castSucc)/2 := rfl
    rcases h2 with h2|h2
    · linarith only [he,hh,h2,(abs_le.mp hw).2,neg_le_abs x]
    · linarith only [he,hh,h2,(abs_le.mp hw).1,le_abs_self x]
  linarith only [h1,mul_le_mul_of_nonneg_left (h.2 hv) hs.le]

theorem site_total : ∑ k, mass k ≤ 5 := by
  rw [Fintype.sum_prod_type]
  apply le_trans (b:=∑ i : Fin 12, 2.01 * ((siteCap i:ℝ)/100))
  · apply Finset.sum_le_sum
    intro i _
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cap_row i j)).trans
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right bound_coeff (by positivity)
  rw [←Finset.mul_sum,←Finset.sum_div,←Nat.cast_sum]
  rw [show (∑ i, siteCap i) = 221 by decide +kernel]
  norm_num

theorem site_near (i : Fin 12) (j : Fin 48) :
    |value (i,j)-(siteCode i:ℝ)| ≤ 1 := by
  have hn : ∀ i, |((cells i).headD []).sum-siteCode i*(scale:ℤ)|+
      (size List.sum (cells i).tail:ℤ) ≤ (scale:ℤ) := by decide +kernel
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  have h := (Int.cast_le (R:=ℝ)).mpr (hn i)
  push_cast at h
  have hbase (B : Polynomial) :
      evaluate (z (i,j)) (fun c : List ℤ => ordinate c.sum) 0 B =
      ordinate (B.headD []).sum + evaluate (z (i,j)) (fun c : List ℤ => ordinate c.sum) 1 B.tail := by
    cases B <;> simp [evaluate,ordinate,cheb]
  change |ys i (z (i,j)) - _| ≤ _
  rw [ys,hbase,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add le_rfl (size_bound List.sum _ 1 (z_size (i,j)))).trans
  rw [ordinate,div_sub' hp.ne',abs_div,abs_of_pos hp,←add_div,div_le_iff₀ hp,one_mul]
  rw [mul_comm (scale:ℝ)]
  push_cast
  exact h

theorem site_cover {x : ℝ} (hx : |x| ≤ 44) :
    ∃ i : Fin 12, |x-value (i,47)| ≤ 5 ∨ (i = 0 ∧ |x-value (i,47)| ≤ 9) := by
  rcases le_or_gt x (-36) with h|h
  · have hw := abs_le.mp (site_near 0 47)
    rw [show siteCode 0 = -36 by decide] at hw
    push_cast at hw
    exact ⟨0,.inr ⟨rfl,abs_le.mpr ⟨by linarith only [hw.2,(abs_le.mp hx).1],
      by linarith only [hw.1,h]⟩⟩⟩
  have hr : ∀ i : Fin 11, siteCode i.succ-siteCode i.castSucc ≤ 8 := by decide +kernel
  obtain ⟨i,hl,hu⟩ := cross_nodes (n:=10) (x:=x) (fun i : Fin 12 => (siteCode i:ℝ))
    (by change ((-36:ℤ):ℝ) ≤ x;exact_mod_cast h.le)
    (by change ((44:ℤ):ℝ) ≥ x;exact_mod_cast (abs_le.mp hx).2)
  have hh := (Int.cast_le (R:=ℝ)).mpr (hr i)
  push_cast at hh
  rcases le_or_gt (x-siteCode i.castSucc) 4 with h1|h1
  · have hw := abs_le.mp (site_near i.castSucc 47)
    exact ⟨i.castSucc,.inl (abs_le.mpr ⟨by linarith only [hl,hw.2],by linarith only [h1,hw.1]⟩)⟩
  have hw := abs_le.mp (site_near i.succ 47)
  exact ⟨i.succ,.inl (abs_le.mpr ⟨by linarith only [h1,hw.2,hh],by linarith only [hu,hw.1]⟩)⟩


theorem first_source : |x0 (0,47)| ≤ 35 := by
  have h : -33 ≤ short phase 1 ∧ short phase 1 ≤ 0 := by
    unfold short
    rw [edge,xs,ordinate]
    have hs : 0 < (scale:ℝ) := by norm_num [scale]
    have hr : (-33:ℤ)*scale ≤ (cuts 1).sum ∧ (cuts 1).sum ≤ 0 := by decide +kernel
    rw [le_div_iff₀ hs,div_le_iff₀ hs,zero_mul]
    exact_mod_cast hr
  have hs : 0 ≤ span 0 phase := by unfold span;linarith only [pin_ok 0]
  have ht : span 0 phase ≤ 44 := by
    unfold span
    linarith only [(abs_le.mp (center_bound (0:Fin 12).succ)).2,
      (abs_le.mp (center_bound (0:Fin 12).castSucc)).1]
  have he : x0 (0,47) = short phase 1 - span 0 phase * (1-ruleNode 47) := by
    change span 0 phase * ruleNode 47 + (short phase 1+short phase 0)/2 = _
    change (short phase 1-short phase 0)/2*ruleNode 47 + _ =
      short phase 1 - (short phase 1-short phase 0)/2 * _
    ring
  have hu : 0 ≤ 1-ruleNode 47 := sub_nonneg.mpr (abs_le.mp (nodes_checked 47).2.le).2
  rw [he,abs_le]
  constructor
  · linarith only [h.1,mul_le_mul ht extreme_nodes.2.le hu (by norm_num)]
  · linarith only [h.2,mul_nonneg hs hu]

theorem covered_site {x : ℝ} (hx : |x| ≤ 44) :
    ∃ k : Site, Real.exp (-80) < mass k * V13.Flow.gauss (x-value k) := by
  obtain ⟨i,h⟩ := site_cover hx
  let k : Site := (i,47)
  refine ⟨k,?_⟩
  have hs : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
  have he : Real.exp (-11) < 0.001*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^11 ≤ Real.exp 11 := by simpa using exp_lower_nat 11
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have hw : 0.001 ≤ ruleCoeff 47*span i phase := by
    exact le_trans (by norm_num) (mul_le_mul (nodes_checked 47).1.le hs.le
      (by norm_num) (le_trans (by norm_num) (nodes_checked 47).1.le))
  have h1 := he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  have hd : -80 ≤ -11+(-(x0 k)^2/50 - (x-value k)^2/2) := by
    rcases h with h|⟨hi,h⟩
    · have ha : |x0 k| ≤ 44 := (physical_bounds i (z_size k)).1
      have hh : |x-value k| ≤ 5 := h
      nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
    · have ha : |x0 k| ≤ 35 := by unfold k;rw [hi];exact first_source
      have hh : |x-value k| ≤ 9 := h
      nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  refine (Real.exp_le_exp.mpr hd).trans_lt ?_
  rw [Real.exp_add,Real.exp_sub]
  refine (mul_lt_mul_of_pos_right h1 (by positivity)).trans_eq ?_
  rw [mass,dens_eq rfl,V13.Flow.gauss,Real.exp_neg]
  change _ = ruleCoeff 47 * (span i phase *
    (unitFactor/5 * Real.exp (-(x0 k)^2/50))) * _
  ring

theorem arc_strip : StripData mass value :=
  ⟨mass_pos,site_total,value_size,fun _ h => covered_site h⟩

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 21000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false

theorem receiver_line (y : ℝ) : cReceiver mass value y = (g y:ℂ) := by
  have hc (k : Site) : cWeight mass value y k = (joint k y:ℂ) := by
    rw [cWeight,←Complex.ofReal_sub,real_phi,joint,Complex.ofReal_mul]
  rw [cReceiver,cMoment,cDensity,g,first,prob,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_sum]
  simp only [hc,Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def meshPart (d : Bool) (k : Site) :=
  (∑ j ∈ retained135, rowPart d g (value k) (grid135 j))/135

theorem site_mesh (d : Bool) (k : Site) :
    |meshPart d k - ∫ y, rowPart d g (value k) y| ≤ 2.1e-30 := by
  let F := stripRow d mass value (value k)
  have h := PinAccuracy.strip_band arc_strip (value_size k) d
  have hf (y : ℝ) : F y = (rowPart d g (value k) y:ℂ) := by
    rw [show F y = stripRow d mass value (value k) y by rfl,stripRow,
      receiver_line,part_cast,integrandC]
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.096)
    (by norm_num)).trans_lt PinAccuracy.mesh_135
  change ‖periodicSum F 135 0 - ∫ y : ℝ, F y‖ < _ at he
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd : ‖periodicSum F 135 0 - (meshPart d k:ℂ)‖ < 1/10^42 := by
    rw [meshPart,←finite_real135 _ hf]
    refine omitted135 h (fun j hj => ?_)
    rw [hf,part_cast]
    exact row_decay (outside135 hj) (value_size k) (g_bound _) d
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans
    ((add_lt_add hd he).le.trans (by norm_num))

def combined (d : Bool) (k : Site) (a b : ℝ) :=
  if d then phaseQ k * a + 2 * phaseV k * b else a

theorem combined_row (d : Bool) (k : Site) (y : ℝ) :
    joint k y * chargeY d k (g y) y = mass k *
      combined d k (rowPart false g (value k) y) (rowPart true g (value k) y) := by
  cases d <;> simp only [joint,chargeY,factorY,combined,rowPart,forceFactor,
    lossFactor,Bool.false_eq_true,if_false,if_true] <;> ring

theorem combined_integral (d : Bool) (k : Site) :
    (∫ y, joint k y * chargeY d k (g y) y) = mass k *
      combined d k (∫ y, rowPart false g (value k) y)
        (∫ y, rowPart true g (value k) y) := by
  have hi (s : Bool) := V13.FixedPath.row_integrable g_cont.measurable g_bound (value_size k) s
  simp_rw [combined_row]
  rw [integral_const_mul]
  cases d
  · rfl
  simp only [combined,if_true]
  rw [integral_add ((hi false).const_mul _) ((hi true).const_mul _),
    integral_const_mul,integral_const_mul]

private theorem combined_no (k : Site) (a b : ℝ) : combined false k a b = a := rfl

theorem combined_error (d : Bool) (k : Site) :
    |combined d k (meshPart false k) (meshPart true k) -
      combined d k (∫ y, rowPart false g (value k) y)
        (∫ y, rowPart true g (value k) y)| ≤ 3e-29 := by
  cases d
  · rw [combined_no,combined_no]
    exact (site_mesh false k).trans (by norm_num)
  simp only [combined,if_true]
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := mul_le_mul (phaseQ_size k) (site_mesh false k) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))
    (site_mesh true k) (abs_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans (by norm_num)

def endMesh (d : Bool) :=
  totalFee d + ∑ k, mass k * combined d k (meshPart false k) (meshPart true k)

theorem endMesh_error (d : Bool) : |endMesh d-finite d| ≤ 1.5e-28 := by
  rw [endMesh,finite,add_sub_add_left_eq_sub]
  unfold observation
  rw [integral_finsetSum _ (fun k _ => row_integrable d k g_cont g_bound)]
  simp only [combined_integral]
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ k, mass k * 3e-29)
  · apply Finset.sum_le_sum
    intro k _
    rw [←mul_sub,abs_mul,abs_of_pos (mass_pos k)]
    exact mul_le_mul_of_nonneg_left (combined_error d k) (mass_pos k).le
  rw [←Finset.sum_mul]
  linarith only [site_total]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false

theorem mesh_distance (d : Bool) {a : ℝ} (h : |a-endMesh d| ≤ 9e-25) :
    |a-end12 d| ≤ 1e-24 :=
  (abs_sub_le a (endMesh d) (end12 d)).trans
    ((add_le_add h (endMesh_error d)).trans (by norm_num))

theorem arc_from_mesh
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {a b : ℝ} (h₁ : |a-endMesh false| ≤ 9e-25) (h₂ : |b-endMesh true| ≤ 9e-25)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData :=
  arc_from_end12 first next s r (mesh_distance false h₁) (mesh_distance true h₂) hp hv
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
/-! The leftmost observation densities may be very small. The weighted
error below uses the normal equation for the posterior at each mesh point.
It does not require a lower bound for those densities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 21000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {i : Site} {k : ℤ} {f : ℤ → ℤ}

def roundedMass (i : Site) :=
  sf430 (ruleCoeff i.2 * span i.1 phase * val430 (source430 (x0 i)))
def roundedJoint (i : Site) (k : ℤ) :=
  val430 (roundedMass i) * val430 (mesh430 (sf430 (value i)) k)
def roundedSignal (i : Site) := val430 (sf430 (value i))

theorem rounded_mass_bound (i : Site) : |val430 (roundedMass i)-mass i| ≤ 1e-120 := by
  have hu : |x0 i| ≤ 44 := (physical_bounds i.1 (z_size i)).1
  have hp := phase_source (hu.trans (by norm_num : (44:ℝ) ≤ 50))
  have he : dens classical (x0 i) = sourcePdf (x0 i) := by
    rw [dens_eq rfl,sourcePdf,sourceShape,neg_div]
    rfl
  have hm : mass i = ruleCoeff i.2 * span i.1 phase * sourcePdf (x0 i) := by
    rw [←he,mul_assoc]
    rfl
  have hw : |ruleCoeff i.2| ≤ 2.01 :=
    (Finset.single_le_sum (f:=fun j => |ruleCoeff j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i.2)).trans weights_norm
  have hs : |span i.1 phase| ≤ 44 := by
    rw [span,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (short phase i.1.succ) (short phase i.1.castSucc),
      center_bound i.1.succ, center_bound i.1.castSucc]
  rw [roundedMass,hm]
  refine (abs_sub_le _ (ruleCoeff i.2 * span i.1 phase * val430 (source430 (x0 i))) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_mul]
  have hh := mul_le_mul (mul_le_mul hw hs (abs_nonneg _) (by norm_num))
    hp (abs_nonneg _) (by norm_num)
  linarith only [hh,eps430_tiny]

theorem xi_approx (i : Site) (hk : k ∈ retained135) :
    |val430 (mesh430 (sf430 (value i)) k) - V13.Flow.gauss (grid135 k - value i)| ≤ 1e-114 := by
  by_cases hn : distance135 (sf430 (value i)) k < 23*135
  · linarith only [kept_gaussian (mesh135_range hk) (value_size i) hn,eps430_tiny]
  rw [mesh430,if_neg hn,show val430 0 = 0 by simp [val430],zero_sub,
    abs_neg,abs_of_pos (gauss_pos _)]
  exact (removed_gaussian hn).le.trans (by norm_num)

theorem mass_upper (i : Site) : mass i ≤ 5 :=
  (Finset.single_le_sum (f:=mass) (fun k _ => (mass_pos k).le)
    (Finset.mem_univ i)).trans site_total

theorem rounded_joint_bound (i : Site) (hk : k ∈ retained135) :
    |roundedJoint i k-joint i (grid135 k)| ≤ 1e-113 := by
  let a := val430 (mesh430 (sf430 (value i)) k)
  rw [roundedJoint,joint]
  refine (abs_sub_le _ (mass i * a) _).trans ?_
  change |val430 (roundedMass i)*a-mass i*a|+|mass i*a-mass i*_| ≤ _
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (mass_pos i),abs_of_nonneg
    (show 0 ≤ a from (kernel430_unit _ _).1)]
  have h₁ := mul_le_of_le_one_right (abs_nonneg (val430 (roundedMass i)-mass i)) (show a ≤ 1 from (kernel430_unit _ _).2)
  have h₂ := mul_le_mul (mass_upper i) (xi_approx i hk) (abs_nonneg _) (by norm_num)
  exact (add_le_add (h₁.trans (rounded_mass_bound i)) h₂).trans (by norm_num)

def siteResidual (f : ℤ → ℤ) (k : ℤ) : ℤ := ∑ i : Site,
  roundedMass i * mesh430 (sf430 (value i)) k * (sf430 (value i)-f k)

structure FitResidual (f : ℤ → ℤ) : Prop where
  size : ∀ k ∈ retained135, |val430 (f k)| ≤ 64
  moment : ∀ k ∈ retained135, |siteResidual f k| ≤ 5000*(d430:ℤ)^2

theorem residual_scaled (h : FitResidual f) (hk : k ∈ retained135) :
    |∑ i, roundedJoint i k * (roundedSignal i-val430 (f k))| ≤ 1e-120 := by
  have hh := (Int.cast_le (R:=ℝ)).mpr (h.moment k hk)
  have hp := d430_pos
  have he : ∑ i, roundedJoint i k * (roundedSignal i-val430 (f k)) =
      (siteResidual f k:ℝ)/(d430:ℝ)^3 := by
    rw [siteResidual,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold roundedJoint roundedSignal val430
    push_cast
    rw [←sub_div,div_mul_div_comm,div_mul_div_comm]
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (d430:ℝ)^3),
    div_le_iff₀ (by positivity : 0 < (d430:ℝ)^3)]
  push_cast at hh
  exact hh.trans (by norm_num [d430])

theorem fit_delta_atom (h : FitResidual f) (hk : k ∈ retained135) (i : Site) :
    |joint i (grid135 k) * (value i-val430 (f k)) -
      roundedJoint i k * (roundedSignal i-val430 (f k))| ≤ 1e-110 := by
  let y := grid135 k
  let H := val430 (f k)
  have hu : |roundedSignal i-value i| ≤ 1e-120 :=
    (phase_width _).trans (eps430_tiny.le.trans (by norm_num))
  have hb : |roundedSignal i-H| ≤ 110 := by
    have ha : |roundedSignal i| ≤ 46 := by
      linarith only [hu,value_size i,abs_sub_abs_le_abs_sub (roundedSignal i) (value i)]
    exact (abs_sub _ _).trans ((add_le_add ha (h.size k hk)).trans (by norm_num))
  have hp : joint i y ≤ 6 := by
    have hw := rounded_joint_bound i hk
    have hr : val430 (roundedMass i) ≤ 5.1 := by
      linarith only [(abs_le.mp (rounded_mass_bound i)).2,mass_upper i]
    have he : roundedJoint i k ≤ 5.1 := by
      apply le_trans (mul_le_mul_of_nonneg_right hr (kernel430_unit _ _).1)
      exact mul_le_of_le_one_right (by norm_num) (kernel430_unit _ _).2
    unfold y
    linarith only [(abs_le.mp hw).1,he]
  refine (abs_sub_le _ (joint i y * (roundedSignal i-H)) _).trans ?_
  change |joint i y * (value i-H) - joint i y * (roundedSignal i-H)|+
    |joint i y * (roundedSignal i-H) - roundedJoint i k * (roundedSignal i-H)| ≤ _
  rw [←mul_sub,sub_sub_sub_cancel_right,←sub_mul,abs_mul,abs_mul,
    abs_of_pos (joint_pos i y),abs_sub_comm (value i),abs_sub_comm (joint i y)]
  exact (add_le_add (mul_le_mul hp hu (abs_nonneg _) (by norm_num))
    (mul_le_mul (rounded_joint_bound i hk) hb (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem weighted_fit (h : FitResidual f) (hk : k ∈ retained135) :
    prob (grid135 k) * |g (grid135 k)-val430 (f k)| ≤ 1e-106 := by
  let y := grid135 k
  let H := val430 (f k)
  have he : prob y * (g y-H) = ∑ i, joint i y*(value i-H) := by
    rw [g,mul_sub,mul_div_cancel₀ _ (prob_pos y).ne',prob,first,Finset.sum_mul,
      ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [←abs_of_pos (prob_pos y),←abs_mul,he]
  have hh (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  refine (hh _ (∑ i, roundedJoint i k * (roundedSignal i-H))).trans ?_
  rw [←Finset.sum_sub_distrib]
  apply (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fit_delta_atom h hk i)))
    (residual_scaled h hk)).trans
  norm_num [Site]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 19000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {k : ℤ} {f : ℤ → ℤ}

theorem atom_stability (s : Bool) {a b x y r : ℝ}
    (ha : |a| ≤ 110) (hb : |b| ≤ 90) (hx : |x| ≤ 106)
    (he : |a-b| ≤ r) (ht : |x-y| ≤ r) :
    |rowAtom s a x| ≤ 1e6 ∧ |rowAtom s a x-rowAtom s b y| ≤ 30000*r := by
  have hr := (abs_nonneg _).trans he
  have hq : |a^2-b^2| ≤ 200*r := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add ha hb).trans (by norm_num)))
      he (abs_nonneg _) (by norm_num)
  have hA : |a^2| ≤ 12100 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
  cases s
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    constructor <;> linarith only [hA,hr,hq]
  have hB : |b^2| ≤ 8100 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
  have hrw (d z : ℝ) : rowAtom true d z = d + d^2*z/2 := by rw [rowAtom,if_pos rfl];ring
  rw [hrw,hrw]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    linarith only [ha,mul_le_mul hA hx (abs_nonneg _) (by norm_num)]
  have hw : |a^2*x-b^2*y| ≤ 29300*r := by
    refine (abs_sub_le _ (b^2*x) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    linarith only [mul_le_mul hq hx (abs_nonneg _) (by positivity),
      mul_le_mul hB ht (abs_nonneg _) (by norm_num)]
  rw [add_sub_add_comm,←sub_div]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [he,hw,hr]

def roundedAtom (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :=
  rowAtom s (roundedSignal i-val430 (f k)) (grid135 k-roundedSignal i) *
    val430 (mesh430 (sf430 (value i)) k)

def siteError (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :=
  val430 (roundedMass i) * roundedAtom s f i k -
    mass i * rowPart s g (value i) (grid135 k)

theorem atom_error (h : FitResidual f) (hk : k ∈ retained135) (s : Bool) (i : Site) :
    |siteError s f i k| ≤ 1e-107 + joint i (grid135 k) *
      (30000 * (|g (grid135 k)-val430 (f k)|+1e-120)) := by
  let u := value i
  let v := roundedSignal i
  let y := grid135 k
  let H := val430 (f k)
  have hu : |u| ≤ 45 := value_size i
  have hv : |v-u| ≤ 1e-120 := (phase_width _).trans
    (eps430_tiny.le.trans (by norm_num))
  have ha : |v| ≤ 46 := by
    linarith only [hu,hv,abs_sub_abs_le_abs_sub v u]
  have hb : |v-H| ≤ 110 := (abs_sub _ _).trans ((add_le_add ha (h.size k hk)).trans (by norm_num))
  have hc : |u-g y| ≤ 90 := (abs_sub _ _).trans ((add_le_add hu (g_bound y)).trans (by norm_num))
  have hx : |y-v| ≤ 106 := (abs_sub _ _).trans ((add_le_add (mesh135_range hk) ha).trans (by norm_num))
  have hd : |v-H-(u-g y)| ≤ |g y-H|+1e-120 := by
    rw [show v-H-(u-g y) = g y-H+(v-u) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hv)
  have ht : |y-v-(y-u)| ≤ |g y-H|+1e-120 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hv.trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨he,hg⟩ := atom_stability s hb hc hx hd ht
  let a := rowAtom s (v-H) (y-v)
  let b := rowAtom s (u-g y) (y-u)
  have hh : siteError s f i k = roundedJoint i k*a - joint i y*b := by
    have hr : rowPart s g u y = b * V13.Flow.gauss (y-u) := by
      cases s <;> rfl
    unfold siteError roundedJoint roundedAtom joint
    change _ - mass i * rowPart s g u y = _
    rw [hr]
    unfold a H y v u
    ring
  rw [hh]
  refine (abs_sub_le _ (joint i y*a) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (joint_pos i y)]
  exact add_le_add ((mul_le_mul (rounded_joint_bound i hk) he (abs_nonneg _)
    (by norm_num)).trans (by norm_num)) (mul_le_mul_of_nonneg_left hg (joint_pos i y).le)

theorem total_atom_error (h : FitResidual f) (hk : k ∈ retained135) (s : Bool) :
    ∑ i, |siteError s f i k| ≤ 1e-100 := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => atom_error h hk s i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_mul,nsmul_eq_mul]
  have hu : prob (grid135 k) ≤ 4000 := by
    unfold prob
    apply le_trans (b:=∑ _ : Site,(5:ℝ))
    · apply Finset.sum_le_sum
      intro i _
      have hh : V13.Flow.gauss (grid135 k-value i) ≤ 1 :=
        (mul_le_of_le_one_right norm_pos.le
          (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg (grid135 k-value i)]))).trans
          (by linarith only [normal_hull.2])
      exact (mul_le_of_le_one_right (mass_pos _).le hh).trans (mass_upper i)
    norm_num [Site]
  rw [show (Finset.univ : Finset Site).card = 576 by norm_num [Site]]
  change (↑(576:ℕ) : ℝ)*1e-107 + prob (grid135 k) * _ ≤ _
  push_cast
  linarith only [hu,weighted_fit h hk]

def meshApprox (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  (∑ k ∈ retained135, roundedAtom s f i k)/135

theorem mesh_collected (h : FitResidual f) (s : Bool) :
    ∑ i, |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤ 1e-97 := by
  have he (i : Site) :
      |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤
      (∑ k ∈ retained135, |siteError s f i k|)/135 := by
    rw [meshApprox,meshPart,←mul_div_assoc,←mul_div_assoc,←sub_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<135),Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans
  rw [←Finset.sum_div,Finset.sum_comm]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=retained135)
    (fun _ hk => total_atom_error h hk s)) (by norm_num : (0:ℝ) ≤ 135)).trans
  rw [Finset.sum_const,mesh135_size,nsmul_eq_mul]
  norm_num
end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
open Reference.Rule (floor_divided)
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {f : ℤ → ℤ}

def roundedRow (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  row7 s f (sf430 (x0 i)) (sf430 (value i))
def chargeBase (s : Bool) (i : Site) :=
  0.04 * (if s then value i-x0 i else (value i-x0 i)^2)
def weightedRow (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  val430 (roundedMass i) * val430 (roundedRow s f i)
def meshRow (s : Bool) (i : Site) :=
  mass i * (chargeBase s i + meshPart s i)

theorem ray_tally (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :
    ((mesh430 (sf430 (value i)) k * rowCoeff7 s f (sf430 (value i)) k : ℤ):ℝ)/
      (divisor430 s:ℝ) = roundedAtom s f i k / 135 * d430 := by
  have hp := d430_pos
  cases s <;> simp only [rowCoeff7,divisor430,roundedAtom,roundedSignal,rowAtom,grid135,
    val430,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> field_simp <;> ring

theorem row_integer (s : Bool) (f : ℤ → ℤ) (i : Site) :
    roundedRow s f i =
      effort430 s (x0 i) (value i) + sf430 (meshApprox s f i) := by
  have hr : sf430 (meshApprox s f i) = ⌊meshApprox s f i * d430⌋ := rfl
  rw [roundedRow,row7,double7_eq,←floor_divided (divisor_pos s),hr,meshApprox,Int.cast_sum,
    Finset.sum_div,Finset.sum_div,Finset.sum_mul]
  simp only [ray_tally,effort430]

theorem row_integer_error (s : Bool) (f : ℤ → ℤ) (i : Site) :
    |val430 (roundedRow s f i) - (chargeBase s i + meshApprox s f i)| ≤ 1e-125 := by
  have hx : |x0 i| ≤ 50 := (physical_bounds i.1 (z_size i)).1.trans (by norm_num)
  rw [row_integer,phase_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (effort_budget s hx (value_size i))
    (phase_width _)).trans (by linarith only [eps430_tiny]))

theorem exact_difference (i : Site) : |value i-x0 i| ≤ 89 :=
  (abs_sub _ _).trans ((add_le_add (value_size i) (physical_bounds i.1 (z_size i)).1).trans
    (by norm_num))

theorem weighted_integer_error (h : FitResidual f) (s : Bool) (i : Site) :
    |weightedRow s f i-meshRow s i| ≤ 1e-96 := by
  have hc : |chargeBase s i| ≤ 400 := by
    cases s <;> simp only [chargeBase,Bool.false_eq_true,if_false,if_true,
      abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
    · linarith only [pow_le_pow_left₀ (abs_nonneg _) (exact_difference i) 2]
    · linarith only [exact_difference i]
  have hm : |val430 (roundedMass i)| ≤ 6 := by
    have hp := abs_sub_abs_le_abs_sub (val430 (roundedMass i)) (mass i)
    rw [abs_of_pos (mass_pos i)] at hp
    linarith only [hp,rounded_mass_bound i,mass_upper i]
  have hi : |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤ 1e-97 :=
    (Finset.single_le_sum
      (f:=fun j => |val430 (roundedMass j)*meshApprox s f j - mass j*meshPart s j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (mesh_collected h s)
  rw [weightedRow,meshRow]
  refine (abs_sub_le _ (val430 (roundedMass i) * (chargeBase s i+meshApprox s f i)) _).trans ?_
  rw [←mul_sub,abs_mul,mul_add (val430 (roundedMass i)) (chargeBase s i),
    mul_add (mass i), add_sub_add_comm,←sub_mul]
  refine (add_le_add (mul_le_mul hm (row_integer_error s f i) (abs_nonneg _) (by norm_num))
    ((abs_add_le _ _).trans (add_le_add ?_ hi))).trans (by norm_num :
      (6:ℝ)*1e-125+(1e-120*400+1e-97) ≤ 1e-96)
  rw [abs_mul]
  exact mul_le_mul (rounded_mass_bound i) hc (abs_nonneg _) (by norm_num)

def endRationalRow (f : ℤ → ℤ) (d : Bool) (i : Site) :=
  if d then phaseQ i * weightedRow false f i + 2*phaseV i * weightedRow true f i -
    0.08*tx i*(value i-x0 i)*val430 (roundedMass i)
  else weightedRow false f i
def endRational (f : ℤ → ℤ) (d : Bool) := ∑ i, endRationalRow f d i

theorem rational_row_error (h : FitResidual f) (d : Bool) (i : Site) :
    |endRationalRow f d i - (mass i * fee d i + mass i *
      combined d i (meshPart false i) (meshPart true i))| ≤ 1e-94 := by
  cases d
  · have he : mass i * fee false i + mass i *
        combined false i (meshPart false i) (meshPart true i) = meshRow false i := by
      simp only [meshRow,chargeBase,fee,combined,Bool.false_eq_true,if_false,mul_add]
    rw [he]
    exact (weighted_integer_error h false i).trans (by norm_num)
  have he : endRationalRow f true i - (mass i * fee true i + mass i *
      combined true i (meshPart false i) (meshPart true i)) =
      phaseQ i * (weightedRow false f i-meshRow false i) +
      2*phaseV i * (weightedRow true f i-meshRow true i) -
      0.08*tx i*(value i-x0 i)*(val430 (roundedMass i)-mass i) := by
    simp only [endRationalRow,fee,combined,meshRow,chargeBase,Bool.false_eq_true,if_false,if_true]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<0.08)]
  have hc := mul_le_mul (phaseQ_size i) (weighted_integer_error h false i)
    (abs_nonneg _) (by norm_num)
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size i) (by norm_num : (0:ℝ) ≤ 2))
    (weighted_integer_error h true i) (abs_nonneg _) (by norm_num)
  have hx : |tx i| ≤ 1.34 := (physical_bounds i.1 (z_size i)).2.1
  have hd := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.08))
    (exact_difference i) (abs_nonneg _) (by norm_num))
    (rounded_mass_bound i) (abs_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add hc hv) hd).trans (by norm_num)

theorem rational_error (h : FitResidual f) (d : Bool) :
    |endRational f d - endMesh d| ≤ 1e-90 := by
  rw [endRational,endMesh,totalFee,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rational_row_error h d i)).trans
    (by norm_num [Site])

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false

theorem arc_from_rational
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {f : ℤ → ℤ} (h : FitResidual f)
    (hp : 0.166922310095540764809620 ≤ endRational f false)
    (hv : endRational f true ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData :=
  arc_from_mesh first next s r ((rational_error h false).trans (by norm_num))
    ((rational_error h true).trans (by norm_num)) hp hv

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
/-! The additional left row has one unit of mass at precision 2^430.
Only the receiver check uses it. Its entire contribution to the fitted
normal equation is included in the residual estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3000

abbrev EndTargets := Bool → Site → ℤ
def headRow (a : ℤ) : Fields7 := ⟨0,-45*(d430:ℤ),1,false,a⟩
def siteRow (s : Bool) (v : EndTargets) (i : Site) : Fields7 :=
  ⟨sf430 (x0 i),sf430 (value i),if s then roundedMass i else 0,s,v s i⟩
def siteBoard (s : Bool) (v : EndTargets) :=
  (List.ofFn (fun i => List.ofFn (fun j => siteRow s v (i,j)))).flatten

theorem site_mem (s : Bool) (v : EndTargets) (i : Site) : siteRow s v i ∈ siteBoard s v :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i.1,rfl⟩,List.mem_ofFn.mpr ⟨i.2,rfl⟩⟩

theorem board_total (v : EndTargets) (a : ℤ) (F : Fields7 → ℤ) :
    ((headRow a :: siteBoard true v).map F).sum =
      F (headRow a) + ∑ i, F (siteRow true v i) := by
  simp only [siteBoard,List.map_cons,List.sum_cons,List.map_flatten,List.sum_flatten,
    List.map_map,List.map_ofFn,Fintype.sum_prod_type,List.sum_ofFn,Function.comp_def]

variable {rows : List RayRow} {v : EndTargets} {a : ℤ} {d H K : ℕ}

theorem sums_residual (hh : rows.map fields7 = headRow a :: siteBoard true v)
    (f : ℤ → ℤ) (k : ℤ) :
    (rows.map (weightedS7 (rowMesh7 k))).sum -
      f k * (rows.map (measured7 (rowMesh7 k))).sum =
    mesh7 (-45*(d430:ℤ)) k * (-45*d430-f k) + siteResidual f k := by
  let G (p : Fields7) := mesh7 p.u k * p.m
  let T (p : Fields7) := G p * p.u
  have h₁ := board_total v a G
  have h₂ := board_total v a T
  rw [←hh,List.map_map] at h₁ h₂
  change (rows.map (measured7 (rowMesh7 k))).sum = _ at h₁
  change (rows.map (weightedS7 (rowMesh7 k))).sum = _ at h₂
  rw [h₁,h₂,mul_add,add_sub_add_comm,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · simp only [G,T,headRow];ring
  unfold siteResidual
  apply Finset.sum_congr rfl
  intro i _
  simp only [T,G,siteRow,if_true,mesh7_eq]
  ring

theorem sum_ceiling (f : RayRow → ℤ) (b : ℤ) (hf : ∀ p ∈ rows, f p ≤ b) :
    (rows.map f).sum ≤ rows.length*b := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih (fun q h => hf q (List.mem_cons_of_mem _ h))) (hf p (by simp))

theorem sum_density_cap (hc : ledger7 attenuation.toNat H K rows d)
    (hs : rows.length ≤ 648) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum ≤ 648*(d430:ℤ)^2 := by
  apply (sum_ceiling _ ((d430:ℤ)^2) ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  intro p hp
  have h := (domain7 (hc.2 p hp).1).2.2.2.2
  rw [measured7,rowMesh7,pow_two]
  exact mul_le_mul_of_nonneg_right (mesh_le7 p.u k (weights7_bound _)) (Int.natCast_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg _))

theorem abs_restored (hr : receiverCheck7 d = (H,K,true)) (k : ℤ) :
    |restored7 (recovered7 d) k| ≤ 64*(d430:ℤ) := by
  have hk := (receiver7_ok hr).2.2.1 k
  have h : (recovered7 d k:ℤ) ≤ 128*(d430:ℤ) := Int.ofNat_le.mpr hk
  rw [restored7,abs_le]
  change -(64*(d430:ℤ)) ≤ _-64*d430 ∧ _-64*d430 ≤ 64*(d430:ℤ)
  constructor <;> linarith only [h,Int.natCast_nonneg (recovered7 d k)]

theorem dummy_cap (hr : receiverCheck7 d = (H,K,true)) (k : ℤ) :
    |mesh7 (-45*(d430:ℤ)) k * (-45*d430-restored7 (recovered7 d) k)| ≤
      109*(d430:ℤ)^2 := by
  have hp : 0 ≤ (d430:ℤ) := Int.natCast_nonneg _
  have hm : 0 ≤ mesh7 (-45*(d430:ℤ)) k := by
    have hw := (kernel430_unit (-45*(d430:ℤ)) k).1
    rw [mesh7_eq,val430,le_div_iff₀ d430_pos,zero_mul] at hw
    exact_mod_cast hw
  rw [abs_mul,abs_of_nonneg hm]
  have hs := abs_le.mp (abs_restored hr k)
  have he : |-45*d430-restored7 (recovered7 d) k| ≤ 109*(d430:ℤ) := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,hp]
  exact (mul_le_mul (mesh_le7 _ _ (weights7_bound _)) he (abs_nonneg _) hp).trans_eq (by
    change (d430:ℤ) * _ = _
    ring)

theorem packed_fit (hi : checkedList7 rows (headRow a :: siteBoard true v))
    (hs : rows.length ≤ 648) (hc : ledger7 attenuation.toNat H K rows d)
    (hr : receiverCheck7 d = (H,K,true)) :
    FitResidual (restored7 (recovered7 d)) := by
  constructor
  · intro k _
    rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
    exact_mod_cast abs_restored hr k
  intro k hk
  have hseed : ∀ p ∈ rows, isSeed7 p :=
    fun p h => by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hi.2 p h)
  obtain ⟨hd,hm⟩ := reads_eq7 hs hc hseed weights7_bound hk
  obtain ⟨_,hl,hu⟩ := receiver7_ineq ((receiver7_ok hr).2.2.2 k hk) hk hd hm
  have he := sums_residual hi.1 (restored7 (recovered7 d)) k
  have hw := abs_le.mp (dummy_cap hr k)
  have hj := sum_density_cap hc hs k
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he,hw.1,hw.2,hj,sq_nonneg (d430:ℤ)]

theorem restored_rows {b : List Fields7} {s : Bool} (hi : checkedList7 rows b)
    (hs : ∀ i, siteRow s v i ∈ b) (hc : ∀ p ∈ rows, passes7 attenuation.toNat H K p)
    (hr : receiverCheck7 d = (H,K,true)) (i : Site) :
    roundedRow s (restored7 (recovered7 d)) i = v s i := by
  have hh := hs i
  rw [←hi.1] at hh
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hh
  obtain ⟨hH,hK,hsize,_⟩ := receiver7_ok hr
  have hseed : isSeed7 p := by
    unfold isSeed7
    exact of_decide_eq_true (List.all_eq_true.mp hi.2 p hp)
  have hv := domain7 (hc p hp).1
  have ha := (hc p hp).2
  rw [hH,hK] at ha
  have hex := (charge_row p hseed (weights7_bound _) hsize hv.1 hv.2.1).symm.trans ha
  change row7 (fields7 p).q (restored7 (recovered7 d)) (fields7 p).x (fields7 p).u =
    (fields7 p).target at hex
  rw [he] at hex
  exact hex

theorem restored_estimator {cost : List RayRow}
    (hi : checkedList7 rows (headRow a :: siteBoard true v)) (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hr : receiverCheck7 d = (H,K,true))
    (hi' : checkedList7 cost (siteBoard false v))
    (hc' : ∀ p ∈ cost, passes7 attenuation.toNat H K p) :
    ∃ f, FitResidual f ∧ ∀ s i, roundedRow s f i = v s i := by
  refine ⟨_,packed_fit hi hs hc hr,?_⟩
  intro s
  cases s
  · exact restored_rows hi' (site_mem false v) hc' hr
  exact restored_rows hi (fun i => List.mem_cons_of_mem _ (site_mem true v i)) hc.2 hr

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
/-! The twelve-cell values and velocities at d are exact rationals. Use
the same root and weight integers as the other phase packets. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3600

def widthN (i : Fin 12) := (cuts i.succ).sum - (cuts i.castSucc).sum
def rateD : ℤ := 329462462351828166
def rateN : ℤ := 200000000000000000
def slopeN (i : Fin 12) := ((power 0 (cuts i.succ))-(power 0 (cuts i.castSucc))) * rateN
def sourceD : ℤ := 2*scale*meshScale
def signalD : ℤ := scale * meshScale^10
def sourceN (k : Site) :=
  widthN k.1 * rootW k.2 + ((cuts k.1.succ).sum+(cuts k.1.castSucc).sum)*meshScale
def sourceSlopeN (k : Site) :=
  slopeN k.1 * rootW k.2 +
    (power 0 (cuts k.1.succ)+power 0 (cuts k.1.castSucc))*rateN*meshScale

def termN (f : List ℤ → ℤ) (x : ℤ) (n : ℕ) : Polynomial → ℤ
  | [] => 0
  | c::cs => f c * ct x meshScale n * meshScale^(10-n) + termN f x (n+1) cs

def signalN (k : Site) := termN List.sum (rootW k.2) 0 (cells k.1)
def signalSlopeN (k : Site) := termN (power 0) (rootW k.2) 0 (cells k.1)*rateN
def massN (k : Site) :=
  rawSource (sourceN k) sourceD * widthN k.1 * weightW k.2 / sourceD

theorem widthN_pos : ∀ i, 0 < widthN i := by decide +kernel
theorem rateD_pos : 0 < rateD := by decide
theorem sourceD_pos : 0 < sourceD := by decide +kernel
theorem signalD_pos : 0 < signalD := by decide +kernel
theorem cell_size : ∀ i, (cells i).length ≤ 11 := by decide +kernel

theorem matchT (n : ℕ) (x : ℝ) : V13.FixedPath.cheb n x = Outer.cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [V13.FixedPath.cheb,Outer.cheb,h₀,h₁]

theorem termN_real (f : List ℤ → ℤ) (x : ℤ) (n : ℕ) (B : Polynomial)
    (hn : B.length+n ≤ 11) :
    (termN f x n B:ℝ) = evaluate (x/(meshScale:ℝ)) (fun c => ordinate (f c)) n B * signalD := by
  induction B generalizing n with
  | nil => simp [termN,evaluate]
  | cons c B ih =>
    simp only [List.length_cons] at hn
    rw [termN,Int.cast_add,evaluate,add_mul,ih _ (by omega)]
    congr 1
    have h : (meshScale:ℝ)^10 = (meshScale:ℝ)^n * (meshScale:ℝ)^(10-n) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,ct_eq _ _ mesh_pos,matchT,ordinate,
      signalD,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]
    have hs : 0 < (scale:ℝ) := by norm_num [scale]
    field_simp

theorem sourceN_real (k : Site) : x0 k = (sourceN k:ℝ)/sourceD := by
  unfold x0 X mid span short
  rw [edge,edge,z,ruleNode,xs,xs,ordinate,ordinate,
    sourceN,widthN,sourceD]
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  push_cast
  field_simp

theorem signalN_real (k : Site) : value k = (signalN k:ℝ)/signalD := by
  rw [signalN,termN_real _ _ _ _ (cell_size _),mul_div_cancel_right₀ _
    (show (signalD:ℝ) ≠ 0 by exact_mod_cast signalD_pos.ne')]
  rfl

theorem sourceSlopeN_real (k : Site) : tx k = (sourceSlopeN k:ℝ)/(sourceD*rateD:ℤ) := by
  rw [tx,xRate,widthRate,midRate,ds,ds,ordinate,ordinate,z,ruleNode,
    sourceSlopeN,slopeN,sourceD]
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  rw [show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  push_cast
  field_simp

theorem signalSlopeN_real (k : Site) :
    phaseV k = (signalSlopeN k:ℝ)/(signalD*rateD:ℤ) := by
  have hs : 0 < (signalD:ℝ) := by exact_mod_cast signalD_pos
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  rw [signalSlopeN,Int.cast_mul,termN_real _ _ _ _ (cell_size _),Int.cast_mul,
    phaseV,dz,z,ruleNode,show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  field_simp

theorem widthN_real (i : Fin 12) : span i phase = (widthN i:ℝ)/(2*(scale:ℝ)) := by
  unfold span short
  rw [edge,edge,xs,xs,ordinate,ordinate,widthN,Int.cast_sub]
  ring

theorem massN_real (k : Site) : roundedMass k = massN k := by
  rw [roundedMass,sf430,sourceN_real,raw_source _ _ sourceD_pos,massN,
    ←Reference.Rule.floor_divided sourceD_pos]
  congr 1
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  have hd := d430_pos
  rw [ruleCoeff,widthN_real,val430]
  simp only [Int.cast_mul,show (sourceD:ℝ) = 2*(scale:ℝ)*meshScale by simp [sourceD]]
  field_simp

def exactRow (s : Bool) (v : EndTargets) (k : Site) : Fields7 :=
  ⟨sourceN k * d430 / sourceD, signalN k * d430 / signalD,
    if s then massN k else 0,s,v s k⟩
def exactBoard (s : Bool) (v : EndTargets) :=
  (List.ofFn (fun i => List.ofFn (fun j => exactRow s v (i,j)))).flatten

theorem exact_row_eq (s : Bool) (v : EndTargets) (k : Site) :
    siteRow s v k = exactRow s v k := by
  rw [siteRow,exactRow,sourceN_real,signalN_real,scaled _ _ sourceD_pos,scaled _ _ signalD_pos,
    massN_real]

theorem exact_board_eq (s : Bool) (v : EndTargets) :
    siteBoard s v = exactBoard s v := by
  simp only [siteBoard,exactBoard,exact_row_eq]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
open Phase
set_option maxHeartbeats 42000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 5000

def quotientN (k : Site) :=
  slopeN k.1 * 25 * sourceD^2 - sourceN k * sourceSlopeN k * widthN k.1
def quotientD (k : Site) :=
  25 * sourceD^2 * rateD * widthN k.1

theorem quotientD_pos (k : Site) : 0 < quotientD k := by
  unfold quotientD
  have := sourceD_pos
  have := rateD_pos
  have := widthN_pos k.1
  positivity

theorem quotient_real (k : Site) : phaseQ k = (quotientN k:ℝ)/quotientD k := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hw : 0 < (widthN k.1:ℝ) := by exact_mod_cast widthN_pos k.1
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  have hx : 0 < (sourceD:ℝ) := by exact_mod_cast sourceD_pos
  change widthRate k.1/span k.1 phase-x0 k*tx k/25=_
  rw [sourceN_real,sourceSlopeN_real,widthN_real,widthRate,ds,ds,ordinate,ordinate,
    quotientN,quotientD,slopeN,show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  push_cast
  field_simp

def sumTop (v : EndTargets) (k : Site) :=
  quotientN k * v false k * (signalD * rateD) +
    2 * signalSlopeN k * v true k * quotientD k
def sumBase (k : Site) := quotientD k * (signalD * rateD) * d430
def addTop (k : Site) :=
  2 * sourceSlopeN k * (signalN k * sourceD - sourceN k * signalD)
def addBase : ℤ := 25 * (sourceD * rateD) * signalD * sourceD

def billed (v : EndTargets) (d : Bool) (k : Site) :=
  if d then massN k * (sumTop v k * addBase - addTop k * sumBase k) /
    (sumBase k * addBase)
  else massN k * v false k / d430

def billedSum (v : EndTargets) (d : Bool) :=
  (List.ofFn fun i => (List.ofFn fun j => billed v d (i,j)).sum).sum

theorem billed_floor {f : ℤ → ℤ} {v : EndTargets} (hv : ∀ s i, roundedRow s f i = v s i)
    (d : Bool) (k : Site) : billed v d k = sf430 (endRationalRow f d k) := by
  have hD : 0 < (d430:ℤ) := by decide +kernel
  have hP := quotientD_pos k
  have hS := sourceD_pos
  have hR := rateD_pos
  have hT := signalD_pos
  have he : 0 < sumBase k * addBase := by unfold sumBase addBase;positivity
  have hs : 0 < (sourceD:ℝ) := by exact_mod_cast hS
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast hR
  have ht : 0 < (signalD:ℝ) := by exact_mod_cast hT
  have hp : 0 < (quotientD k:ℝ) := by exact_mod_cast hP
  have hd := d430_pos
  cases d
  · rw [billed,if_neg (by decide),←Reference.Rule.floor_divided hD,sf430]
    congr 1
    rw [endRationalRow,if_neg (by decide),weightedRow,hv,massN_real,val430,val430]
    push_cast
    field_simp
  rw [billed,if_pos rfl,←Reference.Rule.floor_divided he,sf430]
  congr 1
  rw [endRationalRow,if_pos rfl,weightedRow,weightedRow,hv,hv,massN_real,quotient_real,
    sourceN_real,signalN_real,sourceSlopeN_real,signalSlopeN_real]
  unfold val430 sumTop sumBase addTop addBase
  push_cast
  field_simp
  ring

theorem billed_sum_error {f : ℤ → ℤ} {v : EndTargets} (hv : ∀ s i, roundedRow s f i = v s i)
    (d : Bool) : |val430 (billedSum v d)-endRational f d| ≤ 1e-120 := by
  have he : billedSum v d = ∑ i, billed v d i := by
    simp only [billedSum,List.sum_ofFn,Fintype.sum_prod_type]
  rw [he,val430,Int.cast_sum,Finset.sum_div,endRational,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ : Site,eps430)
  · apply Finset.sum_le_sum
    intro i _
    rw [billed_floor hv]
    exact phase_width _
  rw [Finset.sum_const,nsmul_eq_mul]
  norm_num [Site]
  linarith only [eps430_tiny]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
open Phase V13.FixedPath
set_option maxHeartbeats 22000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3000

theorem arc_from_boards
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {rows cost : List RayRow} {v : EndTargets} {a : ℤ} {d H K : ℕ}
    (hi : checkedList7 rows (headRow a :: exactBoard true v)) (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hr : receiverCheck7 d = (H,K,true))
    (hi' : checkedList7 cost (exactBoard false v))
    (hc' : ∀ p ∈ cost, passes7 attenuation.toNat H K p)
    (hp : 166922310095540764809621*d430 ≤ 10^24*billedSum v false)
    (hv : 2600002*d430 ≤ 10^22*billedSum v true ∧ 10^22*billedSum v true ≤ 2601998*d430) :
    ArcData := by
  rw [←exact_board_eq] at hi hi'
  obtain ⟨f,hf,hex⟩ := restored_estimator hi hs hc hr hi' hc'
  have h₁ : 0.166922310095540764809621 ≤ val430 (billedSum v false) := by
    have h := (Int.cast_le (R:=ℝ)).mpr hp
    rw [val430,le_div_iff₀ d430_pos]
    push_cast at h
    linarith only [h]
  have h₂ : val430 (billedSum v true) ∈ Icc (2.600002e-16:ℝ) 2.601998e-16 := by
    have hl := (Int.cast_le (R:=ℝ)).mpr hv.1
    have hu := (Int.cast_le (R:=ℝ)).mpr hv.2
    rw [mem_Icc,val430,le_div_iff₀ d430_pos,div_le_iff₀ d430_pos]
    push_cast at hl hu
    constructor <;> linarith only [hl,hu]
  refine arc_from_rational first next s r hf ?_ ⟨?_,?_⟩
  · linarith only [h₁,(abs_le.mp (billed_sum_error hex false)).2]
  · linarith only [h₂.1,(abs_le.mp (billed_sum_error hex true)).2]
  · linarith only [h₂.2,(abs_le.mp (billed_sum_error hex true)).1]
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end
