/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Integral.Prod
import WitsBenchmark.V14Names
public import WitsBenchmark.E18Tail

public import WitsBenchmark.E18Holo
public import WitsBenchmark.CP64Ledger
public import WitsBenchmark.CP60Switch
public import WitsBenchmark.CP51CellE

public import WitsBenchmark.E18Grid
public import WitsBenchmark.CP66SourceData_T
public import WitsBenchmark.E18Vary

/- Source module: E18Rows -/
@[expose] public section

/-! Claim E.18. At a real phase the observation integral can be exchanged with the
cell integrals, so that the force is the usual sum over cells and cuts. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem dom_integrable {B : ℝ} (h0 : 0 ≤ B) : Integrable (fun y : ℝ => Real.exp (B-|y|)) := by
  rw [←integrableOn_univ,←union_compl_self (remote B),Shape.remote_compl h0]
  exact (remote_exp h0).1.union (Continuous.continuousOn (by fun_prop)).integrableOn_Icc

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ} {I : Set ℝ}

/-- The gradient row and the cost row with all observations. -/
def rowC (S : Shape m) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  0.04*S.gapC i x z+∫ y : ℝ, slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def costC (S : Shape m) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  0.04*S.gapC i x z^2+∫ y : ℝ, S.cutRow i x y z

theorem Good.Inner.bell_dom {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ) :
    ∃ β : ℝ, 0 ≤ β ∧ (|y|+47)*β ≤ 43*Real.exp (B-|y|) ∧
      ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖bell (y-S.signal i x z)‖ ≤ β := by
  have hU := hi.mem hx
  rcases le_or_gt |y| B with hy|hy
  · refine ⟨0.401,by norm_num,?_,fun i z hz => h.bell_flat i y hU hz⟩
    have h₁ : 1 ≤ Real.exp (B-|y|) := Real.one_le_exp (by linarith only [hy])
    linarith only [h₁,hy,h.high]
  refine ⟨0.401*Real.exp (-((|y|-B+14.4)^2/2)),by positivity,?_,fun i z hz => ?_⟩
  · have hf := far_point hy h.low h.high
    have hP : 0 ≤ (|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
    have he := Real.exp_pos (B-|y|)
    have hw := hi.wide
    generalize (0.401*Real.exp (-((|y|-B+14.4)^2/2))) = u at hf hP ⊢
    have h₂ : 1*((|y|+47)*u) ≤ 4*(|y|+46)*7e6*((|y|+47)*u) :=
      mul_le_mul_of_nonneg_right (by linarith only [hw,hy]) hP
    linarith only [hf,h₂,he]
  -- same computation as for the full line
  have h₁ : (S.signal i x z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i x hU z hz)
  have h₂ : |y|-B+14.4 ≤ |y-(S.signal i x z).re| := by
    have := abs_sub_abs_le_abs_sub y (S.signal i x z).re
    linarith only [this,hi.edge i x hU z hz]
  have h₃ : (|y|-B+14.4)^2 ≤ (y-(S.signal i x z).re)^2 := by
    rw [←sq_abs (y-_)]
    exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₄ : Real.exp (-((y-(S.signal i x z).re)^2/2)+(S.signal i x z).im^2/2) ≤
      1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
    rw [add_comm,Real.exp_add]
    exact mul_le_mul (small_exp (by linarith only [h₁])) (Real.exp_le_exp.mpr (by linarith only [h₃]))
      (Real.exp_pos _).le (by norm_num)
  have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
  refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₅]

theorem Good.Inner.cell_dom {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)‖ ≤ 1e6*Real.exp (B-|y|) ∧
    ‖S.cutRow i x y z‖ ≤ 1e6*Real.exp (B-|y|) ∧
    ‖S.cellRow i x y z‖ ≤ 1.02e7*Real.exp (B-|y|) := by
  have hU := hi.mem hx
  obtain ⟨β,h0,hd,hβ⟩ := hi.bell_dom hx y
  have he := h.error_bound i (hi.real_region hx y) hz
  have h₁ := slopeK_bound he (h.distance i y hU hz) (hβ i z hz)
  have h₂ := costK_bound he (hβ i z hz)
  have hy := mul_nonneg (abs_nonneg y) h0
  have h₃ : ‖slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)‖ ≤ 1e6*Real.exp (B-|y|) := by
    refine h₁.trans ?_
    linarith only [hd,hy,h0]
  refine ⟨h₃,?_,?_⟩
  · refine h₂.trans ?_
    linarith only [hd,hy,h0]
  rw [cellRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul (h.dens_bound i hU hz) (by linarith only [h.ellUp i x hU z hz] :
    2*‖S.ell i x z‖ ≤ 20) (by positivity) (by norm_num)) h₃ (norm_nonneg _) (by norm_num)).trans ?_
  linarith only [Real.exp_pos (B-|y|)]

theorem Good.Inner.pair_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    {F : ℂ → ℝ × ℝ → ℂ} (hF : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} F) :
    Continuous (F x) :=
  hF.1.comp_continuous (f := fun p : ℝ × ℝ => ((x:ℂ),p)) (by fun_prop) fun p => hi.real_region hx p.1

theorem Good.slope_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
      (fun x p => slopeK (S.signal i x p.2-S.fit x p.1) (p.1-S.signal i x p.2)) :=
  slopeK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i)))

theorem Good.Inner.cell_swap {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : ∫ y : ℝ, ∫ z in (-1:ℝ)..1, S.cellRow i x y z =
      ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z := by
  simp only [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num)]
  refine integral_integral_swap ?_
  have hc := hi.pair_cont hx (h.cellRow_holo i)
  have hd : Integrable (fun p : ℝ × ℝ => (1.02e7*Real.exp (B-|p.1|))*(1:ℝ))
      (volume.prod (volume.restrict (Ioc (-1:ℝ) 1))) :=
    Integrable.mul_prod (ν := volume.restrict (Ioc (-1:ℝ) 1))
      ((dom_integrable h.low).const_mul 1.02e7) (integrable_const (1:ℝ))
  refine hd.mono' hc.aestronglyMeasurable ?_
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (-1:ℝ) 1} := measurable_snd measurableSet_Ioc
  have ha : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioc (-1:ℝ) 1))), p.2 ∈ Ioc (-1:ℝ) 1 := by
    refine Measure.ae_prod_mem_iff_ae_ae_mem hm |>.mpr (ae_of_all _ fun y => ?_)
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [ha] with p hp
  rw [mul_one]
  exact (hi.cell_dom hx p.1 i (Ioc_subset_Icc_self hp)).2.2

theorem Good.Inner.cut_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : Integrable (fun y : ℝ => S.cutRow i x y z) := by
  refine ((dom_integrable h.low).const_mul 1e6).mono' ?_ (ae_of_all _ fun y =>
    (hi.cell_dom hx y i hz).2.1)
  exact ((hi.pair_cont hx (h.cutRow_holo i)).comp (g := _)
    (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable

theorem Good.Inner.slope_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    Integrable (fun y : ℝ => slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)) := by
  refine ((dom_integrable h.low).const_mul 1e6).mono' ?_ (ae_of_all _ fun y =>
    (hi.cell_dom hx y i hz).1)
  exact ((hi.pair_cont hx (h.slope_holo i)).comp (g := _)
    (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable

theorem Good.Inner.cell_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : Integrable (fun y : ℝ => ∫ z in (-1:ℝ)..1, S.cellRow i x y z) := by
  refine ((dom_integrable h.low).const_mul (1.02e7*2)).mono' ?_ (ae_of_all _ fun y => ?_)
  · have hc : Continuous (Function.uncurry fun (y z : ℝ) => S.cellRow i x y z) :=
      hi.pair_cont hx (h.cellRow_holo i)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-1)
      1).aestronglyMeasurable
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => S.cellRow i x y z)
    (C := 1.02e7*Real.exp (B-|y|)) (a := -1) (b := 1) fun z hz => by
      rw [uIoc_of_le (by norm_num)] at hz
      exact (hi.cell_dom hx y i (Ioc_subset_Icc_self hz)).2.2
  norm_num at h₁ ⊢
  linarith only [h₁]

theorem Good.effort_cell (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (fun z => S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) := by
  have h₀ {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) : Continuous (f x) :=
    hf.1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩
  have h₁ := h₀ (h.dens_holo i)
  have h₂ := h₀ (h.holoE i)
  have h₃ := h₀ (h.holoR i)
  have h₄ := h₀ (h.holoX i)
  unfold gapC
  fun_prop

/-- The full force as a sum over cells and cuts. -/
theorem Good.Inner.full_split {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    S.full x = (∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*S.rowC i x z) +
      ∑ k : Fin m, S.cutMass k x*S.speed k x*
        (S.costC k.castSucc x 1-S.costC k.succ x (-1)) := by
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hU := hi.mem hx
  have hj (k : Fin m) : Integrable (fun y : ℝ => S.cutMass k x*S.speed k x*
      (S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))) :=
    ((hi.cut_integrable hx _ h1).sub (hi.cut_integrable hx _ h2)).const_mul _
  have h₁ : ∫ y : ℝ, S.line x y = (∑ i, ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z) +
      ∑ k : Fin m, S.cutMass k x*S.speed k x*
        ((∫ y : ℝ, S.cutRow k.castSucc x y 1)-∫ y : ℝ, S.cutRow k.succ x y (-1)) := by
    unfold line
    rw [integral_add (integrable_finsetSum _ fun i _ => hi.cell_integrable hx i)
      (integrable_finsetSum _ fun k _ => hj k),integral_finsetSum _ fun i _ => hi.cell_integrable hx i,
      integral_finsetSum _ fun k _ => hj k]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hi.cell_swap hx i
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul,integral_sub (hi.cut_integrable hx _ h1) (hi.cut_integrable hx _ h2)]
  have h₂ (i : Fin (m+1)) : (∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*S.rowC i x z) =
      (∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) +
        ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z := by
    have he (z : ℝ) : S.dens i x z*(2*S.ell i x z)*S.rowC i x z =
        S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)+∫ y : ℝ, S.cellRow i x y z := by
      unfold cellRow
      rw [integral_const_mul,rowC,mul_add]
    simp only [he]
    refine intervalIntegral.integral_add ((h.effort_cell i hU).intervalIntegrable _ _) ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hc := hi.pair_cont hx (h.cellRow_holo i)
    have hd : Integrable (fun p : ℝ × ℝ => (1:ℝ)*(1.02e7*Real.exp (B-|p.2|)))
        ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) :=
      Integrable.mul_prod (μ := volume.restrict (Ioc (-1:ℝ) 1)) (integrable_const (1:ℝ))
        ((dom_integrable h.low).const_mul 1.02e7)
    have hp : Integrable (fun p : ℝ × ℝ => S.cellRow i x p.2 p.1)
        ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) := by
      refine hd.mono' (hc.comp continuous_swap).aestronglyMeasurable ?_
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (-1:ℝ) 1} := measurable_fst measurableSet_Ioc
      have ha : ∀ᵐ p ∂((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume : Measure ℝ)),
          p.1 ∈ Ioc (-1:ℝ) 1 := by
        refine Measure.ae_prod_mem_iff_ae_ae_mem hm |>.mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact ae_of_all _ fun _ => hz
      filter_upwards [ha] with p hp
      rw [one_mul]
      exact (hi.cell_dom hx p.2 i (Ioc_subset_Icc_self hp)).2.2
    exact hp.integral_prod_left
  rw [full,effort,h₁,Finset.sum_congr rfl fun i _ => h₂ i,Finset.sum_add_distrib,add_add_add_comm]
  congr 1
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [costC,costC]
  ring

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Poly -/
@[expose] public section

/-! Claim E.18. Chebyshev sums at a complex phase, and certified majorants of
their size, their derivative and their imaginary part. The majorants are natural
numbers in units of 1e-6 and are propagated along the coefficient list. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Bernstein.Recurrence

def T : ℕ → ℂ → ℂ
  | 0,_ => 1
  | 1,z => z
  | n+2,z => 2*z*T (n+1) z-T n z
def D : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,z => 2*T (n+1) z+2*z*D (n+1) z-D n z

theorem T_deriv (n : ℕ) (z : ℂ) : HasDerivAt (T n) (D n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 1
  | one => exact hasDerivAt_id' z
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' z).const_mul 2).mul hb).sub ha)) (Eq.symm ?_)
    rw [D,mul_one]

theorem T_diff (n : ℕ) : Differentiable ℂ (T n) := fun z => (T_deriv n z).differentiableAt

theorem D_diff (n : ℕ) : Differentiable ℂ (D n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const 0
  | one => exact differentiable_const 1
  | more n ha hb =>
    have h1 := T_diff (n+1)
    have h2 : D (n+2) = fun z => 2*T (n+1) z+2*z*D (n+1) z-D n z := rfl
    rw [h2]
    fun_prop

theorem T_real (n : ℕ) (x : ℝ) : T n x = (Outer.cheb n x:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,Outer.cheb]
  | one => simp [T,Outer.cheb]
  | more n ha hb => rw [T,Outer.cheb,ha,hb]; push_cast; rfl

theorem cheb_same (n : ℕ) (x : ℝ) : Outer.cheb n x = cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ha hb => rw [Outer.cheb,cheb,ha,hb]

theorem D_real (n : ℕ) (x d : ℝ) : (d:ℂ)*D n x = (tangent x d n:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,tangent]
  | one => simp [D,tangent]
  | more n ha hb =>
    rw [D,tangent]
    push_cast
    rw [←ha,←hb,T_real,cheb_same]
    ring

theorem T_unit (n : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : |Outer.cheb n z| ≤ 1 := by
  have h (t : ℝ) (n : ℕ) : Outer.cheb n (Real.cos t) = Real.cos (n*t) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [Outer.cheb]
    | one => simp [Outer.cheb]
    | more n ha hb =>
      rw [Outer.cheb,ha,hb]
      push_cast
      have h₁ := Real.cos_add ((n+1)*t) t
      have h₂ := Real.cos_sub ((n+1)*t) t
      rw [show ((n:ℝ)+1)*t+t = (n+2)*t by ring] at h₁
      rw [show ((n:ℝ)+1)*t-t = n*t by ring] at h₂
      linear_combination -h₁-h₂
  rw [←Real.cos_arccos hz.1 hz.2,h]
  exact Real.abs_cos_le_one _

/-! One-dimensional sums. -/

def dotC (F : ℕ → ℂ) (k : ℕ) : List ℤ → ℂ
  | [] => 0
  | a::l => F k*(Outer.ordinate a:ℂ)+dotC F (k+1) l
def polyC (F G : ℕ → ℂ) (k : ℕ) : Outer.Polynomial → ℂ
  | [] => 0
  | l::p => G k*dotC F 0 l+polyC F G (k+1) p

/-- Majorants in units of 1e-6: two values and two derivatives. -/
structure Mark where
  t₀ : ℕ
  t₁ : ℕ
  d₀ : ℕ
  d₁ : ℕ

def Mark.next (A : ℕ) (s : Mark) : Mark :=
  ⟨s.t₁,2*A*s.t₁/100+1+s.t₀,s.d₁,2*s.t₁+2*A*s.d₁/100+1+s.d₀⟩
def mark (A : ℕ) : ℕ → Mark
  | 0 => ⟨10^6,A*10^4,0,10^6⟩
  | n+1 => (mark A n).next A

def charge (sel : Mark → ℕ) (A : ℕ) (s : Mark) : List ℤ → ℕ
  | [] => 0
  | a::l => sel s*a.natAbs+charge sel A (s.next A) l
def wide (sel : Mark → ℕ) (A : ℕ) (g : ℕ → ℕ) (k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => g k*charge sel A (mark A 0) l+wide sel A g (k+1) p

theorem mark_ok {A : ℕ} {x : ℂ} (hx : ‖x‖ ≤ (A:ℝ)/100) (n : ℕ) :
    ‖T n x‖*10^6 ≤ (mark A n).t₀ ∧ ‖T (n+1) x‖*10^6 ≤ (mark A n).t₁ ∧
    ‖D n x‖*10^6 ≤ (mark A n).d₀ ∧ ‖D (n+1) x‖*10^6 ≤ (mark A n).d₁ ∧
    |(T n x).im| * 10^6 ≤ |x.im| * (mark A n).d₀ ∧ |(T (n+1) x).im| * 10^6 ≤ |x.im| * (mark A n).d₁ := by
  induction n with
  | zero =>
    simp only [mark,T,D,zero_add]
    norm_num
    linarith only [hx]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih
    have up (a : ℕ) : 2*(A:ℝ)*a/100 ≤ ((2*A*a/100+1:ℕ):ℝ) := by
      have h : 2*A*a < (2*A*a/100+1)*100 := by omega
      have h' : ((2*A*a:ℕ):ℝ) ≤ (((2*A*a/100+1)*100:ℕ):ℝ) := by exact_mod_cast h.le
      rw [Nat.cast_mul _ 100] at h'
      push_cast at h' ⊢
      linarith only [h']
    have hn := norm_nonneg x
    have hi := abs_nonneg x.im
    have h2 : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
    simp only [mark,Mark.next]
    refine ⟨h₂,?_,h₄,?_,h₆,?_⟩
    · have h := norm_sub_le (2*x*T (n+1) x) (T n x)
      rw [norm_mul,norm_mul,h2] at h
      have hm := mul_le_mul hx h₂ (by positivity) (by positivity)
      have hu := up (mark A n).t₁
      rw [Nat.cast_add]
      change ‖2*x*T (n+1) x-T n x‖*10^6 ≤ _
      linarith only [h,hm,hu,h₁]
    · have h := norm_sub_le (2*T (n+1) x+2*x*D (n+1) x) (D n x)
      have h' := norm_add_le (2*T (n+1) x) (2*x*D (n+1) x)
      rw [norm_mul,norm_mul,norm_mul,h2] at h'
      have hm := mul_le_mul hx h₄ (by positivity) (by positivity)
      have hu := up (mark A n).d₁
      rw [show 2*(mark A n).t₁+2*A*(mark A n).d₁/100+1+(mark A n).d₀ =
        2*(mark A n).t₁+(2*A*(mark A n).d₁/100+1)+(mark A n).d₀ by omega,Nat.cast_add,Nat.cast_add]
      push_cast at hu ⊢
      change ‖2*T (n+1) x+2*x*D (n+1) x-D n x‖*10^6 ≤ _
      linarith only [h,h',hm,hu,h₂,h₃]
    have he : (T (n+1+1) x).im =
        2*(x.re*(T (n+1) x).im+x.im*(T (n+1) x).re)-(T n x).im := by
      change (2*x*T (n+1) x-T n x).im = _
      rw [Complex.sub_im,mul_assoc,Complex.mul_im,Complex.mul_im]
      norm_num
    have ha : |(T (n+1+1) x).im| ≤
        2*(‖x‖*|(T (n+1) x).im|+|x.im| * ‖T (n+1) x‖)+|(T n x).im| := by
      rw [he]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hi)
    have hm := mul_le_mul hx h₆ (by positivity) (by positivity)
    have hu := mul_le_mul_of_nonneg_left (up (mark A n).d₁) hi
    have ht := mul_le_mul_of_nonneg_left h₂ hi
    rw [show 2*(mark A n).t₁+2*A*(mark A n).d₁/100+1+(mark A n).d₀ =
      2*(mark A n).t₁+(2*A*(mark A n).d₁/100+1)+(mark A n).d₀ by omega,Nat.cast_add,Nat.cast_add]
    push_cast at hu ⊢
    linarith only [ha,hm,hu,ht,h₅]

/-- The two gauges used below: the norm and the imaginary part. -/
structure Gauge (N : ℂ → ℝ) : Prop where
  zero : N 0 = 0
  add : ∀ z w, N (z+w) ≤ N z+N w
  real : ∀ (a : ℝ) z, N ((a:ℂ)*z) = |a| * N z
  pos : ∀ z, 0 ≤ N z

theorem gauge_norm : Gauge (fun z : ℂ => ‖z‖) :=
  ⟨norm_zero,norm_add_le,fun a z => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs],norm_nonneg⟩
theorem gauge_im : Gauge (fun z : ℂ => |z.im|) :=
  ⟨by simp,fun z w => by simpa only [Complex.add_im] using abs_add_le z.im w.im,
    fun a z => by rw [Complex.im_ofReal_mul,abs_mul],fun z => abs_nonneg _⟩

theorem ordinate_abs (a : ℤ) : |Outer.ordinate a| * (Outer.scale:ℝ) = (a.natAbs:ℝ) := by
  have h : (0:ℝ) < (Outer.scale:ℝ) := by norm_num [Outer.scale]
  rw [Outer.ordinate,abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne',Nat.cast_natAbs,Int.cast_abs]

theorem Gauge.dot {N : ℂ → ℝ} (hN : Gauge N) {F : ℕ → ℂ} {sel : Mark → ℕ} {A : ℕ} {c : ℝ}
    (hF : ∀ k, N (F k)*10^6 ≤ c*sel (mark A k)) (k : ℕ) (l : List ℤ) :
    N (dotC F k l)*(10^6*Outer.scale) ≤ c*charge sel A (mark A k) l := by
  induction l generalizing k with
  | nil => simp [dotC,charge,hN.zero]
  | cons a l ih =>
    have h₁ := ih (k+1)
    have h₂ := hN.add (F k*(Outer.ordinate a:ℂ)) (dotC F (k+1) l)
    rw [mul_comm (F k),hN.real] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (hF k) (Nat.cast_nonneg (α := ℝ) a.natAbs)
    rw [←ordinate_abs a] at h₃
    rw [dotC,charge]
    rw [mul_comm (F k)]
    have hs : (0:ℝ) ≤ 10^6*Outer.scale := by positivity
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs
    have h₅ : (charge sel A (mark A (k+1)) l:ℝ) = charge sel A ((mark A k).next A) l := rfl
    rw [h₅] at h₁
    push_cast
    rw [←ordinate_abs a]
    linarith only [h₁,h₃,h₄]

theorem Gauge.poly {N : ℂ → ℝ} (hN : Gauge N) {F : ℕ → ℂ} {sel : Mark → ℕ} {A : ℕ} {c : ℝ}
    (hF : ∀ k, N (F k)*10^6 ≤ c*sel (mark A k)) {γ : ℕ → ℝ} {g : ℕ → ℕ} {u : ℝ}
    (hγ : ∀ k, |γ k| * u ≤ g k) (hu : 0 ≤ u) (k : ℕ) (p : Outer.Polynomial) :
    N (polyC F (fun k => (γ k:ℂ)) k p)*(u*(10^6*Outer.scale)) ≤ c*wide sel A g k p := by
  induction p generalizing k with
  | nil => simp [polyC,wide,hN.zero]
  | cons l p ih =>
    have h₁ := ih (k+1)
    have h₂ := hN.add ((γ k:ℂ)*dotC F 0 l) (polyC F (fun k => (γ k:ℂ)) (k+1) p)
    rw [hN.real] at h₂
    have h₃ := hN.dot hF 0 l
    have h₄ : 0 ≤ N (dotC F 0 l)*(10^6*Outer.scale) := mul_nonneg (hN.pos _) (by positivity)
    have h₅ := mul_le_mul (hγ k) h₃ h₄ (Nat.cast_nonneg _)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ u*(10^6*(Outer.scale:ℝ)) by positivity)
    rw [polyC,wide]
    push_cast
    linarith only [h₁,h₅,h₆]

/-! Dependence on the phase and on the cell coordinate. -/

section holo
variable {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)}

theorem dot_holo {F : ℕ → ℂ → P → ℂ} (hF : ∀ k, Holo V (F k)) (k : ℕ) (l : List ℤ) :
    Holo V (fun x p => dotC (fun k => F k x p) k l) := by
  induction l generalizing k with
  | nil => exact Holo.const 0
  | cons a l ih => exact ((hF k).mul (Holo.const _)).add (ih (k+1))

theorem poly_holo {F G : ℕ → ℂ → P → ℂ} (hF : ∀ k, Holo V (F k)) (hG : ∀ k, Holo V (G k))
    (k : ℕ) (p : Outer.Polynomial) :
    Holo V (fun x q => polyC (fun k => F k x q) (fun k => G k x q) k p) := by
  induction p generalizing k with
  | nil => exact Holo.const 0
  | cons l p ih => exact ((hG k).mul (dot_holo hF 0 l)).add (ih (k+1))
end holo

/-! Agreement with the real definitions. -/

theorem dot_real (x : ℝ) (k : ℕ) (l : List ℤ) :
    dotC (fun k => T k x) k l = (Outer.evaluate x Outer.ordinate k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,Outer.evaluate]
  | cons a l ih => rw [dotC,Outer.evaluate,ih,T_real]; push_cast; rfl

theorem dot_tangent (x d : ℝ) (k : ℕ) (l : List ℤ) :
    (d:ℂ)*dotC (fun k => D k x) k l = (exactDot (tangent x d) k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,exactDot]
  | cons a l ih =>
    rw [dotC,exactDot]
    push_cast
    rw [←ih,←D_real]
    ring

theorem dot_values (x : ℝ) (k : ℕ) (l : List ℤ) :
    dotC (fun k => T k x) k l = (exactDot (valuesAt x) k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,exactDot]
  | cons a l ih => rw [dotC,exactDot,ih,T_real,cheb_same]; push_cast; rfl

theorem poly_real (x z : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    polyC (fun k => T k x) (fun k => T k z) k p =
      (Outer.evaluate z (Outer.evaluate x Outer.ordinate 0) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [polyC,Outer.evaluate]
  | cons l p ih => rw [polyC,Outer.evaluate,ih,T_real,dot_real]; push_cast; rfl

theorem velocity_real (x z d a : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    (d:ℂ)*polyC (fun k => D k x) (fun k => T k z) k p-
      (a:ℂ)*polyC (fun k => T k x) (fun k => D k z) k p =
      (Bernstein.Tables.total (velocityValue x z d a) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [polyC,Bernstein.Tables.total]
  | cons l p ih =>
    rw [polyC,polyC,Bernstein.Tables.total,velocityValue]
    push_cast
    rw [←ih,←dot_tangent,←dot_values,←D_real k z 1,T_real k z,cheb_same]
    push_cast
    ring

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Trial -/
@[expose] public section

/-! Claim E.18. The complex shape of a coefficient table, its finite certificate,
and the geometry that follows from the certificate on a box of complex phases. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Coefficients of the cuts and cells. The translation is a + b x in table units. -/
structure Trial (m : ℕ) where
  cuts : Fin (m+2) → List ℤ
  cells : Fin (m+1) → Outer.Polynomial
  rate : ℝ
  a : ℤ
  b : ℤ

def centre (a : ℤ) : Outer.Polynomial → ℤ
  | (u::_)::_ => u-a
  | _ => 0
def centered (b : ℤ) : Outer.Polynomial → Outer.Polynomial
  | (_::v::l)::p => (0::(v-b)::l)::p
  | p => p
def formed : Outer.Polynomial → Bool
  | (_::_::_)::_ => true
  | _ => false
def gapList (c e : List ℤ) : List ℤ := List.zipWith (fun u v => v-u) c e
def headless : List ℤ → List ℤ
  | _::l => 0::l
  | [] => []

/-- Table units in the certificates. -/
def grain : ℕ := 10^6*Outer.scale

def cellCheck (a b : ℤ) (A E K L : ℕ) (p : Outer.Polynomial) : Bool :=
  let s := centered b p
  formed p && decide (10^6*(centre a p).natAbs+wide Mark.t₀ A (fun _ => 1) 0 s ≤ E) &&
    decide (wide Mark.d₀ A (fun _ => 1) 0 s ≤ K) &&
    decide (wide Mark.d₀ A (fun _ => 1) 0 p ≤ L) &&
    decide (wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p ≤ 10^6*grain)
def cutCheck (A K : ℕ) (c : List ℤ) : Bool :=
  decide (charge Mark.t₀ A (mark A 0) c ≤ 50*grain) && decide (charge Mark.d₀ A (mark A 0) c ≤ K)
def gapCheck (A K : ℕ) (c e : List ℤ) : Bool :=
  let g := gapList c e
  decide (c.length = e.length) &&
    decide (34*(grain:ℤ)+10*charge Mark.t₀ A (mark A 0) (headless g) ≤ 10*(10^6*g.headD 0)) &&
    decide (10*charge Mark.t₀ A (mark A 0) g ≤ 126*grain) &&
    decide (charge Mark.d₀ A (mark A 0) g ≤ K)

variable {m : ℕ}

namespace Trial
def check (t : Trial m) (A E K L V : ℕ) : Bool :=
  decide (∀ i, cellCheck t.a t.b A E K L (t.cells i) = true) &&
    decide (∀ j, cutCheck A V (t.cuts j) = true) &&
    decide (∀ i : Fin (m+1), gapCheck A V (t.cuts i.castSucc) (t.cuts i.succ) = true)

def shape (t : Trial m) : Shape m where
  input i x z := ((1-(z:ℂ))*dotC (fun k => T k x) 0 (t.cuts i.castSucc)+
    (1+(z:ℂ))*dotC (fun k => T k x) 0 (t.cuts i.succ))/2
  signal i x z := polyC (fun k => T k x) (fun k => T k z) 0 (t.cells i)-
    ((Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ))
  ell i x z := (t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)-
    2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
      (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
      (dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc))*
      polyC (fun k => T k x) (fun k => D k z) 0 (t.cells i)
  length i x := dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc)
  shift x := (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)
  speed k x := (t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts k.castSucc.succ)
end Trial

def box (p q : ℝ) : Set ℂ := {x | |x.re| < p ∧ |x.im| < q}

theorem box_open (p q : ℝ) : IsOpen (box p q) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem box_norm {p q A : ℝ} (hA : 0 ≤ A) (h : p^2+q^2 ≤ A^2) {x : ℂ} (hx : x ∈ box p q) :
    ‖x‖ ≤ A := by
  apply le_of_sq_le_sq _ hA
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h₁ : x.re^2 ≤ p^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1.le 2
  have h₂ : x.im^2 ≤ q^2 := by
    rw [←sq_abs x.im]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2.le 2
  nlinarith only [h₁,h₂,h]

theorem grain_pos : (0:ℝ) < (grain:ℝ) := by norm_num [grain,Outer.scale]
theorem grain_cast : ((grain:ℕ):ℝ) = 10^6*(Outer.scale:ℝ) := by unfold grain; push_cast; ring

/-! Linear facts on coefficient lists. -/

theorem ordinate_zero : Outer.ordinate 0 = 0 := by simp [Outer.ordinate]
theorem ordinate_sub (u v : ℤ) : Outer.ordinate (u-v) = Outer.ordinate u-Outer.ordinate v := by
  unfold Outer.ordinate; push_cast; ring

theorem signal_split (a b : ℤ) (x : ℂ) (G : ℕ → ℂ) (hG : G 0 = 1) {p : Outer.Polynomial}
    (hp : formed p = true) :
    polyC (fun k => T k x) G 0 p-((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ)) =
      (Outer.ordinate (centre a p):ℂ)+polyC (fun k => T k x) G 0 (centered b p) := by
  match p with
  | [] | []::_ | [_]::_ => simp [formed] at hp
  | (u::v::l)::p =>
    simp only [centre,centered,polyC,dotC,hG,ordinate_sub,ordinate_zero,T]
    push_cast
    ring

theorem gap_dot (F : ℕ → ℂ) (k : ℕ) {c e : List ℤ} (h : c.length = e.length) :
    dotC F k (gapList c e) = dotC F k e-dotC F k c := by
  induction c generalizing k e with
  | nil => rw [List.eq_nil_of_length_eq_zero h.symm]; simp [gapList,dotC]
  | cons a c ih =>
    cases e with
    | nil => simp at h
    | cons b e =>
      have h' : gapList (a::c) (b::e) = (b-a)::gapList c e := rfl
      rw [h',dotC,dotC,dotC,ih _ (by simpa using h),ordinate_sub]
      push_cast
      ring

theorem headless_dot (F : ℕ → ℂ) (hF : F 0 = 1) (l : List ℤ) :
    dotC F 0 l = (Outer.ordinate (l.headD 0):ℂ)+dotC F 0 (headless l) := by
  cases l with
  | nil => simp [dotC,headless,ordinate_zero]
  | cons a l => simp [dotC,headless,hF,ordinate_zero]

section bounds
variable {A : ℕ} {x : ℂ}

theorem T_size (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖T k x‖ * 10^6 ≤ 1*((mark A k).t₀:ℝ) := by
  rw [one_mul]; exact (mark_ok hx k).1
theorem D_size (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖D k x‖ * 10^6 ≤ 1*((mark A k).d₀:ℝ) := by
  rw [one_mul]; exact (mark_ok hx k).2.2.1
theorem T_imag (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) :
    |(T k x).im| * 10^6 ≤ |x.im| * ((mark A k).d₀:ℝ) := (mark_ok hx k).2.2.2.2.1

theorem T_cell {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    |Outer.cheb k z| * 1 ≤ ((1:ℕ):ℝ) := by
  rw [mul_one,Nat.cast_one]; exact T_unit k hz

theorem T_fun (z : ℝ) : (fun k => T k (z:ℂ)) = fun k => (Outer.cheb k z:ℂ) := funext fun k => T_real k z
theorem D_fun (z : ℝ) :
    (fun k => D k (z:ℂ)) = fun k => (Bernstein.Recurrence.tangent z 1 k:ℂ) := by
  funext k
  rw [←D_real]
  push_cast
  ring

theorem D_cell {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    |Bernstein.Recurrence.tangent z 1 k| * 10^6 ≤ ((mark 100 k).d₀:ℝ) := by
  have h : ‖(z:ℂ)‖ ≤ ((100:ℕ):ℝ)/100 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hz).trans (by norm_num)
  have h₁ := (mark_ok h k).2.2.1
  have h₂ := congrFun (D_fun z) k
  try simp only at h₂
  rwa [h₂,Complex.norm_real,Real.norm_eq_abs] at h₁

/-- A certificate in table units gives a bound in physical units. -/
theorem descend {N c : ℝ} {n e : ℕ} (h : N*(10^6*(Outer.scale:ℝ)) ≤ c*n) (hc : 0 ≤ c)
    (hn : n ≤ e) : N ≤ c*((e:ℝ)/grain) := by
  have h₁ : (n:ℝ) ≤ e := by exact_mod_cast hn
  rw [←grain_cast] at h
  rw [←mul_div_assoc,le_div_iff₀ grain_pos]
  exact h.trans (mul_le_mul_of_nonneg_left h₁ hc)

theorem poly_norm (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.t₀ A (fun _ => 1) 0 p ≤ e) :
    ‖polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p‖ ≤ (e:ℝ)/grain := by
  rw [T_fun]
  have h₁ := gauge_norm.poly (T_size hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  simpa using descend h₁ zero_le_one h

theorem poly_im (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.d₀ A (fun _ => 1) 0 p ≤ e) :
    |(polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p).im| ≤ |x.im| * ((e:ℝ)/grain) := by
  rw [T_fun]
  have h₁ := gauge_im.poly (T_imag hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  exact descend h₁ (abs_nonneg _) h

theorem poly_rate (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.d₀ A (fun _ => 1) 0 p ≤ e) :
    ‖polyC (fun k => D k x) (fun k => T k (z:ℂ)) 0 p‖ ≤ (e:ℝ)/grain := by
  rw [T_fun]
  have h₁ := gauge_norm.poly (D_size hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  simpa using descend h₁ zero_le_one h

theorem poly_slope (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} (h : wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p ≤ 10^6*grain) :
    ‖polyC (fun k => T k x) (fun k => D k (z:ℂ)) 0 p‖ ≤ 1 := by
  rw [D_fun]
  have h₁ := gauge_norm.poly (T_size hx) (D_cell hz) (by norm_num) 0 p
  have h₂ : ((wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p:ℕ):ℝ) ≤ 10^6*(grain:ℝ) := by
    exact_mod_cast h
  rw [one_mul,←grain_cast] at h₁
  have hg := grain_pos
  have h₃ := h₁.trans h₂
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₃) (show (0:ℝ) < 10^6*grain by positivity)

theorem dot_norm (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.t₀ A (mark A 0) l ≤ e) : ‖dotC (fun k => T k x) 0 l‖ ≤ (e:ℝ)/grain := by
  simpa using descend (gauge_norm.dot (T_size hx) 0 l) zero_le_one h

theorem dot_im (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.d₀ A (mark A 0) l ≤ e) :
    |(dotC (fun k => T k x) 0 l).im| ≤ |x.im| * ((e:ℝ)/grain) :=
  descend (gauge_im.dot (T_imag hx) 0 l) (abs_nonneg _) h

theorem dot_rate (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.d₀ A (mark A 0) l ≤ e) : ‖dotC (fun k => D k x) 0 l‖ ≤ (e:ℝ)/grain := by
  simpa using descend (gauge_norm.dot (D_size hx) 0 l) zero_le_one h
end bounds

/-- Convex combinations on a cell. -/
theorem blend_norm {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2‖ ≤ M := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show (1:ℂ)-z = ((1-z:ℝ):ℂ) by push_cast; rfl,
    show (1:ℂ)+z = ((1+z:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [hz.2]),
    abs_of_nonneg (by linarith [hz.1])]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-z by linarith [hz.2]),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+z by linarith [hz.1])]

theorem blend_part {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |((1-z)*u+(1+z)*v)/2| ≤ M := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 1-z by linarith [hz.2]),
    abs_of_nonneg (show 0 ≤ 1+z by linarith [hz.1])]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-z by linarith [hz.2]),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+z by linarith [hz.1])]

theorem blend_parts (z : ℝ) (u v : ℂ) :
    (((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2).re = ((1-z)*u.re+(1+z)*v.re)/2 ∧
    (((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2).im = ((1-z)*u.im+(1+z)*v.im)/2 := by
  have h : ((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2 = (((1-z:ℝ):ℂ)*u+((1+z:ℝ):ℂ)*v)/((2:ℝ):ℂ) := by
    push_cast; ring
  rw [h,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨rfl,rfl⟩

/-- Numerical constraints between a certificate and its box of phases. -/
structure Scale (t : Trial m) (A E K L V : ℕ) (p q B : ℝ) : Prop where
  size : m+1 ≤ 14
  phase : p^2+q^2 ≤ ((A:ℝ)/100)^2
  high : B ≤ 60
  low : 56 ≤ B
  edge : (E:ℝ)/grain+14.4 ≤ B
  imag : q*((K:ℝ)/grain) ≤ 0.03
  near : (K:ℝ)/grain ≤ 0.7
  cut : q*((V:ℝ)/grain) ≤ 0.1
  along : |t.rate| * ((L:ℝ)/grain) ≤ 3
  speed : |t.rate| * ((V:ℝ)/grain) ≤ 1.5
  shift : |Outer.ordinate t.a|+(A:ℝ)/100 * |Outer.ordinate t.b| ≤ 5

namespace Trial
variable {t : Trial m} {A E K L V : ℕ} {p q B : ℝ}

theorem unpack (h : t.check A E K L V = true) :
    (∀ i, cellCheck t.a t.b A E K L (t.cells i) = true) ∧ (∀ j, cutCheck A V (t.cuts j) = true) ∧
      ∀ i : Fin (m+1), gapCheck A V (t.cuts i.castSucc) (t.cuts i.succ) = true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem signal_near (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) (i : Fin (m+1))
    {x : ℂ} (hx : x ∈ box p q) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {e : ℕ}
    (he : wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)) ≤ e) :
    |(t.shape.signal i x z).re-Outer.ordinate (centre t.a (t.cells i))| ≤ (e:ℝ)/grain := by
  have hn := box_norm (by positivity) hs.phase hx
  have hc := (unpack h).1 i
  simp only [cellCheck,Bool.and_eq_true] at hc
  have h₁ : t.shape.signal i x z = _ :=
    signal_split t.a t.b x (fun k => T k (z:ℂ)) (by simp [T]) hc.1.1.1.1
  rw [h₁,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (poly_norm hn hz he)

theorem good (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
    (hc : ∀ y : ℝ, |y| ≤ B+1/20 → ∃ i, ∀ x ∈ box p q, ∀ z ∈ Icc (-1:ℝ) 1,
      |y-(t.shape.signal i x z).re| ≤ 17) : t.shape.Good (box p q) B := by
  obtain ⟨h₁,h₂,h₃⟩ := unpack h
  have hn {x} (hx : x ∈ box p q) := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hg := grain_pos
  have hcut {x} (hx : x ∈ box p q) (j) : ‖dotC (fun k => T k x) 0 (t.cuts j)‖ ≤ 50 ∧
      |(dotC (fun k => T k x) 0 (t.cuts j)).im| ≤ 0.1 ∧
      ‖(t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts j)‖ ≤ 1.5 := by
    have h := h₂ j
    simp only [cutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨?_,?_,?_⟩
    · refine (dot_norm (hn hx) h.1).trans_eq ?_
      push_cast
      field_simp
    · refine (dot_im (hn hx) h.2).trans (le_trans ?_ hs.cut)
      exact mul_le_mul_of_nonneg_right hx.2.le (by positivity)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (dot_rate (hn hx) h.2) (abs_nonneg _)).trans hs.speed
  have hlen {x} (hx : x ∈ box p q) (i) : 3.4 ≤ (t.shape.length i x).re ∧
      |(t.shape.length i x).im| ≤ 0.1 ∧ ‖t.shape.length i x‖ ≤ 12.6 := by
    have h := h₃ i
    simp only [gapCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₄,h₅⟩,h₆⟩,h₇⟩ := h
    have he : t.shape.length i x =
        dotC (fun k => T k x) 0 (gapList (t.cuts i.castSucc) (t.cuts i.succ)) := (gap_dot _ 0 h₄).symm
    generalize gapList (t.cuts i.castSucc) (t.cuts i.succ) = g at h₅ h₆ h₇ he
    refine ⟨?_,?_,?_⟩
    · rw [he,headless_dot _ (by simp [T]),Complex.add_re,Complex.ofReal_re]
      have h₈ := (abs_le.mp ((Complex.abs_re_le_norm _).trans (dot_norm (hn hx)
        (le_refl (charge Mark.t₀ A (mark A 0) (headless g)))))).1
      have h₉ : (34*(grain:ℝ)+10*(charge Mark.t₀ A (mark A 0) (headless g):ℝ)) ≤
          10*(10^6*(g.headD 0:ℝ)) := by exact_mod_cast h₅
      have h₀ : Outer.ordinate (g.headD 0) = 10^6*(g.headD 0:ℝ)/grain := by
        rw [Outer.ordinate,grain_cast,mul_div_mul_left _ _ (by norm_num)]
      have ha : 3.4+(charge Mark.t₀ A (mark A 0) (headless g):ℝ)/grain ≤
          Outer.ordinate (g.headD 0) := by
        rw [h₀,←sub_nonneg,show 10^6*(g.headD 0:ℝ)/grain-(3.4+
          (charge Mark.t₀ A (mark A 0) (headless g):ℝ)/grain) = (10^6*(g.headD 0:ℝ)-
          (3.4*grain+(charge Mark.t₀ A (mark A 0) (headless g):ℝ)))/grain by
            field_simp]
        exact div_nonneg (by linarith only [h₉]) hg.le
      linarith only [h₈,ha]
    · rw [he]
      refine (dot_im (hn hx) h₇).trans (le_trans ?_ hs.cut)
      exact mul_le_mul_of_nonneg_right hx.2.le (by positivity)
    rw [he]
    refine (dot_norm (hn hx) (le_refl _)).trans ?_
    rw [div_le_iff₀ hg]
    have h₈ : 10*(charge Mark.t₀ A (mark A 0) g:ℝ) ≤ 126*grain := by exact_mod_cast h₆
    linarith only [h₈]
  have hsig {x} (hx : x ∈ box p q) (i) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
      |(t.shape.signal i x z).re| ≤ (E:ℝ)/grain ∧
      |(t.shape.signal i x z).im| ≤ |x.im| * ((K:ℝ)/grain) := by
    have hc := h₁ i
    simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h₄,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hc
    have he : t.shape.signal i x z = _ :=
      signal_split t.a t.b x (fun k => T k (z:ℂ)) (by simp [T]) h₄
    constructor
    · have h₉ := signal_near h hs i hx hz le_rfl
      have h₀ : |Outer.ordinate (centre t.a (t.cells i))| =
          ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain := by
        rw [eq_div_iff hg.ne',grain_cast]
        push_cast
        rw [←ordinate_abs]
        ring
      have ha : ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain+
          (wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)):ℝ)/grain ≤ (E:ℝ)/grain := by
        rw [←add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h₅) hg.le
      have hb := abs_sub_abs_le_abs_sub (t.shape.signal i x z).re
        (Outer.ordinate (centre t.a (t.cells i)))
      linarith only [h₉,h₀,ha,hb]
    rw [he,Complex.add_im,Complex.ofReal_im,zero_add]
    exact poly_im (hn hx) hz h₆
  have uT (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun x _ => T k x) := Holo.entire (T_diff k)
  have uD (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun x _ => D k x) := Holo.entire (D_diff k)
  have zT (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => T k (z:ℂ)) :=
    Holo.param ((T_diff k).continuous.comp Complex.continuous_ofReal)
  have zD (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => D k (z:ℂ)) :=
    Holo.param ((D_diff k).continuous.comp Complex.continuous_ofReal)
  have hz₀ : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => (z:ℂ)) :=
    Holo.param Complex.continuous_ofReal
  have sm {u v : ℂ → ℝ → ℂ} (hu : Holo (box p q ×ˢ (univ : Set ℝ)) u)
      (hv : Holo (box p q ×ˢ (univ : Set ℝ)) v) : Holo (box p q ×ˢ (univ : Set ℝ))
        (fun x z => ((1-(z:ℂ))*u x z+(1+(z:ℂ))*v x z)/2) :=
    ((((Holo.const 1).sub hz₀).mul hu).add (((Holo.const 1).add hz₀).mul hv)).div
      (Holo.const 2) fun _ _ _ => two_ne_zero
  have lin : Holo (box p q ×ˢ (univ : Set ℝ))
      (fun x _ => (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)) :=
    Holo.entire ((differentiable_fun_id.mul_const _).const_add _)
  have dT (l) : Differentiable ℂ (fun x => dotC (fun k => T k x) 0 l) := fun x =>
    ((dot_holo (P := Unit) (V := univ) (F := fun k x _ => T k x)
      (fun k => Holo.entire (T_diff k)) 0 l).2 ()).differentiableAt (by simp)
  have dD (l) : Differentiable ℂ (fun x => dotC (fun k => D k x) 0 l) := fun x =>
    ((dot_holo (P := Unit) (V := univ) (F := fun k x _ => D k x)
      (fun k => Holo.entire (D_diff k)) 0 l).2 ()).differentiableAt (by simp)
  have hne {x} (hx : x ∈ box p q) (i) : t.shape.length i x ≠ 0 := by
    intro h0
    have := (hlen hx i).1
    rw [h0,Complex.zero_re] at this
    norm_num at this
  exact {
    isOpen := box_open p q
    size := hs.size
    holoX := fun i => sm (dot_holo uT 0 _) (dot_holo uT 0 _)
    holoR := fun i => (poly_holo uT zT 0 _).sub lin
    holoE := fun i => ((Holo.const _).mul (poly_holo uD zT 0 _)).sub
      ((((Holo.const 2).mul (sm ((Holo.const _).mul (dot_holo uD 0 _))
        ((Holo.const _).mul (dot_holo uD 0 _)))).div
        ((dot_holo uT 0 _).sub (dot_holo uT 0 _)) fun x _ hx => hne hx.1 i).mul
        (poly_holo uT zD 0 _))
    holoL := fun i => ((dT _).sub (dT _)).differentiableOn
    holoS := ((differentiable_fun_id.mul_const _).const_add _).differentiableOn
    holoV := fun k => ((dD _).const_mul _).differentiableOn
    inputRe := fun i x hx z hz => by
      change |(((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2).re| ≤ 50
      rw [(blend_parts z _ _).1]
      exact blend_part hz ((Complex.abs_re_le_norm _).trans (hcut hx _).1)
        ((Complex.abs_re_le_norm _).trans (hcut hx _).1)
    inputIm := fun i x hx z hz => by
      change |(((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2).im| ≤ 0.1
      rw [(blend_parts z _ _).2]
      exact blend_part hz (hcut hx _).2.1 (hcut hx _).2.1
    signalRe := fun i x hx z hz => (hsig hx i hz).1.trans (by linarith [hs.edge,hs.high])
    signalIm := fun i x hx z hz => (hsig hx i hz).2.trans
      ((mul_le_mul_of_nonneg_right hx.2.le (by positivity)).trans hs.imag)
    signalNear := fun i x hx z hz => (hsig hx i hz).2.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs.near (abs_nonneg _))
    lengthRe := fun i x hx => (hlen hx i).1
    lengthIm := fun i x hx => (hlen hx i).2.1
    lengthUp := fun i x hx => (hlen hx i).2.2
    ellUp := fun i x hx z hz => by
      have hc := h₁ i
      simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
      have ha : ‖(t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)‖ ≤ 3 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (poly_rate (hn hx) hz hc.1.2) (abs_nonneg _)).trans hs.along
      have hb := poly_slope (hn hx) hz hc.2
      have hd := blend_norm hz (hcut hx i.castSucc).2.2 (hcut hx i.succ).2.2
      have hl : 3.4 ≤ ‖t.shape.length i x‖ :=
        (hlen hx i).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hq : ‖2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
          (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
          t.shape.length i x‖ ≤ 1 := by
        rw [norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by linarith only [hl])]
        linarith only [hd,hl]
      refine (norm_sub_le _ _).trans ?_
      have hr := norm_mul_le_of_le hq hb
      refine (add_le_add ha hr).trans (by norm_num)
    shiftUp := fun x hx => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hn hx) (abs_nonneg _))).trans hs.shift
    speedUp := fun k x hx => (hcut hx _).2.2.trans (by norm_num)
    high := hs.high
    low := by linarith [hs.low]
    cover := hc }

theorem inner (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
    (hg : t.shape.Good (box p q) B) {w : ℝ} (hw : w+1/400 < p) (hq : 1/400 < q) :
    hg.Inner {x | |x| < w} := by
  refine ⟨isOpen_lt continuous_abs continuous_const,fun x hx y hy => ?_,hs.low,
    fun i x hx z hz => ?_⟩
  · have hd := mem_closedBall_iff_norm.mp hy
    have h₁ := (Complex.abs_re_le_norm (y-x)).trans hd
    have h₂ := (Complex.abs_im_le_norm (y-x)).trans hd
    rw [Complex.sub_re,Complex.ofReal_re] at h₁
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
    refine ⟨?_,by linarith only [h₂,hq]⟩
    have h₃ := abs_sub_abs_le_abs_sub y.re x
    have h₄ : |x| < w := hx
    linarith only [h₁,h₃,h₄,hw]
  have hc := (unpack h).1 i
  simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hg' := grain_pos
  have h₉ := signal_near h hs i hx hz le_rfl
  have h₀ : |Outer.ordinate (centre t.a (t.cells i))| =
      ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain := by
    rw [eq_div_iff hg'.ne',grain_cast]
    push_cast
    rw [←ordinate_abs]
    ring
  have ha : ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain+
      (wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)):ℝ)/grain ≤ (E:ℝ)/grain := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc.1.1.1.2) hg'.le
  have hb := abs_sub_abs_le_abs_sub (t.shape.signal i x z).re
    (Outer.ordinate (centre t.a (t.cells i)))
  linarith only [h₉,h₀,ha,hb,hs.edge]

end Trial
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Real -/
@[expose] public section

/-! Claim E.18. At a real phase the complex force of a coefficient table is the
force of the corresponding real family. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables

variable {m : ℕ} {x : ℝ}

theorem rootTwo_unit : rootTwo = Bernstein.Arithmetic.unit := by
  rw [rootTwo,Bernstein.Arithmetic.unit,one_div]

theorem bell_real (t : ℝ) : Shape.bell t = (V13.Flow.gauss t:ℂ) := by
  rw [Shape.bell,V13.Flow.gauss,unitFactor,rootTwo]
  push_cast
  rfl

theorem slope_real (e t : ℝ) :
    Shape.slopeK e t = ((e*(1+e*t/2)*V13.Flow.gauss t:ℝ):ℂ) := by
  rw [Shape.slopeK,bell_real]; push_cast; rfl
theorem cost_real (e t : ℝ) : Shape.costK e t = ((e^2*V13.Flow.gauss t:ℝ):ℂ) := by
  rw [Shape.costK,bell_real]; push_cast; rfl

/-- An interval integral of a real function, seen in the complex numbers. -/
theorem cast_interval (f : ℝ → ℂ) (g : ℝ → ℝ) (a b : ℝ) (h : ∀ z, f z = (g z:ℂ)) :
    ∫ z in a..b, f z = ((∫ z in a..b, g z:ℝ):ℂ) := by
  simp only [h]
  exact intervalIntegral.integral_ofReal
theorem cast_line (f : ℝ → ℂ) (g : ℝ → ℝ) (h : ∀ y, f y = (g y:ℂ)) :
    ∫ y, f y = ((∫ y, g y:ℝ):ℂ) := by
  simp only [h]
  exact integral_ofReal

namespace Trial
variable (t : Trial m)

/-- The real family at a real phase. -/
def family (x : ℝ) : Family (m+1) :=
  ⟨x,t.rate,Outer.ordinate t.a+x*Outer.ordinate t.b,t.cuts,t.cells⟩

theorem cut_real (l : List ℤ) : dotC (fun k => T k x) 0 l = (cutPos x l:ℂ) := dot_real x 0 l
theorem vel_real (l : List ℤ) :
    (t.rate:ℂ)*dotC (fun k => D k x) 0 l = (cutVel x t.rate l:ℂ) := dot_tangent x t.rate 0 l

theorem blend_cast (u v z : ℝ) :
    ((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2 = (blend u v z:ℂ) := by
  rw [blend]; push_cast; rfl

theorem input_real (i : Fin (m+1)) (z : ℝ) :
    t.shape.input i x z = ((t.family x).input i z:ℂ) := by
  change ((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2 = _
  rw [cut_real,cut_real,blend_cast]
  rfl

theorem shift_real : t.shape.shift x = ((t.family x).shift:ℂ) := by
  change (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ) = ((Outer.ordinate t.a+x*Outer.ordinate t.b:ℝ):ℂ)
  push_cast; rfl

theorem signal_real (i : Fin (m+1)) (z : ℝ) :
    t.shape.signal i x z = ((t.family x).r i z:ℂ) := by
  change polyC (fun k => T k x) (fun k => T k z) 0 (t.cells i)-t.shape.shift x = _
  rw [poly_real,shift_real,Family.r,Complex.ofReal_sub]
  rfl

theorem length_real (i : Fin (m+1)) : t.shape.length i x =
    ((cutPos x (t.cuts i.succ)-cutPos x (t.cuts i.castSucc):ℝ):ℂ) := by
  change dotC _ 0 _-dotC _ 0 _ = _
  rw [cut_real,cut_real,Complex.ofReal_sub]

theorem ell_real (i : Fin (m+1)) (z : ℝ) : t.shape.ell i x z =
    (physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i):ℂ) := by
  change (t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)-
    2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
      (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
      (dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc))*
      polyC (fun k => T k x) (fun k => D k z) 0 (t.cells i) = _
  rw [vel_real,vel_real,blend_cast,cut_real,cut_real,physicalEll,ell,←velocity_real]
  push_cast
  rfl

theorem dens_real (i : Fin (m+1)) (z : ℝ) : t.shape.dens i x z =
    (Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z:ℂ) := by
  rw [Shape.dens,length_real,input_real,Bernstein.Tables.density,Bernstein.Arithmetic.normal,rootTwo_unit]
  change _ = ((_*(Bernstein.Arithmetic.unit*Real.exp (-((t.family x).input i z/5)*
    ((t.family x).input i z/5)/2)):ℝ):ℂ)
  push_cast
  congr 3
  ring

theorem speed_real (k : Fin m) : t.shape.speed k x = ((t.family x).cutSpeed k:ℂ) :=
  t.vel_real _

theorem mass_real (k : Fin m) : t.shape.cutMass k x = ((t.family x).cutWeight k:ℂ) := by
  have h : (t.family x).input k.castSucc 1 = cutPos x (t.cuts k.castSucc.succ) := by
    change blend _ _ 1 = _
    unfold blend
    change ((1-1)*_+(1+1)*cutPos x (t.cuts k.castSucc.succ))/2 = _
    ring
  rw [Shape.cutMass,input_real,h,Family.cutWeight,Bernstein.Arithmetic.normal,rootTwo_unit]
  change _ = ((Bernstein.Arithmetic.unit*Real.exp (-(cutPos x (t.cuts k.castSucc.succ)/5)*
    (cutPos x (t.cuts k.castSucc.succ)/5)/2)/5:ℝ):ℂ)
  push_cast
  rw [mul_div_right_comm]
  congr 2
  ring

theorem weight_real (i : Fin (m+1)) (y z : ℝ) :
    t.shape.weight i x y z = ((t.family x).joint y i z:ℂ) := by
  rw [Shape.weight,dens_real,signal_real,←Complex.ofReal_sub,bell_real,Family.joint,
    Complex.ofReal_mul]
  rfl

theorem total_real (y : ℝ) : t.shape.total x y = ((t.family x).total y:ℂ) := by
  rw [Shape.total,Family.total,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => t.weight_real i y z

theorem moment_real (y : ℝ) : t.shape.moment x y = ((t.family x).moment y:ℂ) := by
  rw [Shape.moment,Family.moment,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [weight_real,signal_real,Complex.ofReal_mul]

theorem fit_real (y : ℝ) : t.shape.fit x y = ((t.family x).fit y:ℂ) := by
  rw [Shape.fit,Family.fit,total_real,moment_real,Complex.ofReal_div]

theorem gap_real (i : Fin (m+1)) (z : ℝ) : t.shape.gapC i x z =
    (((t.family x).r i z-((t.family x).input i z-(t.family x).shift):ℝ):ℂ) := by
  rw [Shape.gapC,signal_real,input_real,shift_real]; push_cast; rfl

theorem slope_point (i : Fin (m+1)) (y z : ℝ) :
    Shape.slopeK (t.shape.signal i x z-t.shape.fit x y) (y-t.shape.signal i x z) =
      ((((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-(t.family x).fit y)*
        (y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) := by
  rw [signal_real,fit_real,←Complex.ofReal_sub,←Complex.ofReal_sub,slope_real]

theorem cost_point (i : Fin (m+1)) (y z : ℝ) : t.shape.cutRow i x y z =
      ((((t.family x).r i z-(t.family x).fit y)^2*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) := by
  rw [Shape.cutRow,signal_real,fit_real,←Complex.ofReal_sub,←Complex.ofReal_sub,cost_real]

theorem row_real (i : Fin (m+1)) (z : ℝ) : t.shape.rowC i x z =
    (givenRow true (t.family x).fit x (t.family x).shift (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i) z:ℂ) := by
  rw [Shape.rowC,gap_real,cast_line _ _ fun y => t.slope_point i y z]
  change _ = ((0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))+
    ∫ y, _:ℝ):ℂ)
  push_cast
  norm_num
  rfl

theorem costRow_real (i : Fin (m+1)) (z : ℝ) : t.shape.costC i x z =
    ((t.family x).cutCost (t.family x).fit i z:ℂ) := by
  rw [Shape.costC,gap_real,cast_line _ _ fun y => t.cost_point i y z]
  change _ = ((0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))^2+
    ∫ y, _:ℝ):ℂ)
  push_cast
  norm_num

/-- The full complex force at a real phase is the force of the real family. -/
theorem full_real {U : Set ℂ} {B : ℝ} {I : Set ℝ} {h : t.shape.Good U B} (hi : h.Inner I)
    (hx : x ∈ I) : t.shape.full x = ((t.family x).continuousForce:ℂ) := by
  rw [hi.full_split hx,Family.continuousForce,Complex.ofReal_add,Family.exactMaterial,
    Family.boundary,Complex.ofReal_sum,Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
    rw [dens_real,ell_real,row_real]
    change _ = ((Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
      (2*givenRow true (t.family x).fit x (t.family x).shift (t.cuts i.castSucc)
      (t.cuts i.succ) (t.cells i) z*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i)):ℝ):ℂ)
    push_cast
    ring
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mass_real,speed_real,costRow_real,costRow_real]
  change _ = (((t.family x).cutWeight k*((t.family x).cutSpeed k*
    ((t.family x).cutCost (t.family x).fit k.castSucc 1-
      (t.family x).cutCost (t.family x).fit k.succ (-1))):ℝ):ℂ)
  push_cast
  ring

/-- The truncated force is real at a real phase. -/
theorem force_real (B : ℝ) : (t.shape.force B x).im = 0 := by
  have hl (y : ℝ) : ∃ r : ℝ, t.shape.line x y = (r:ℂ) := by
    refine ⟨(∑ i, ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
        (2*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))*
        (((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-(t.family x).fit y)*
          (y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z)))+
      ∑ k : Fin m, (t.family x).cutWeight k*(t.family x).cutSpeed k*
        (((t.family x).r k.castSucc 1-(t.family x).fit y)^2*
            V13.Flow.gauss (y-(t.family x).r k.castSucc 1)-
          ((t.family x).r k.succ (-1)-(t.family x).fit y)^2*
            V13.Flow.gauss (y-(t.family x).r k.succ (-1))),?_⟩
    rw [Shape.line,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
      rw [Shape.cellRow,dens_real,ell_real,slope_point]
      push_cast
      ring
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := t.cost_point (x := x) k.succ y (-1)
    rw [mass_real,speed_real,cost_point,hc]
    push_cast
    ring
  choose r hr using hl
  have he : ∃ e : ℝ, t.shape.effort x = (e:ℂ) := by
    refine ⟨(∑ i, ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
        (2*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))*
        (0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))))+
      ∑ k : Fin m, (t.family x).cutWeight k*(t.family x).cutSpeed k*
        (0.04*((t.family x).r k.castSucc 1-((t.family x).input k.castSucc 1-(t.family x).shift))^2-
          0.04*((t.family x).r k.succ (-1)-((t.family x).input k.succ (-1)-(t.family x).shift))^2),?_⟩
    rw [Shape.effort,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
      rw [dens_real,ell_real,gap_real]
      push_cast
      norm_num
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := t.gap_real (x := x) k.succ (-1)
    rw [mass_real,speed_real,gap_real,hc]
    push_cast
    norm_num
  obtain ⟨e,he⟩ := he
  rw [Shape.force,he,cast_interval _ r _ _ hr,←Complex.ofReal_add,Complex.ofReal_im]

end Trial
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Arc -/
@[expose] public section

/-! Claim E.18. The arc and the wide tables satisfy the finite certificate. Hence
their complex posterior, force and omitted observations are controlled on boxes of
complex phases which contain the panel ellipses. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
open Bernstein.Tables

def arcTrial : Trial 11 :=
  ⟨Outer.Arc.cuts,Outer.Arc.cells,2/pin,1317849849407312664000,1317849849407312664000⟩
def wideTrial : Trial 12 :=
  ⟨Outer.Wide13.cuts,Outer.Wide13.cells,6.25,0,128000000000000000000⟩

theorem arc_family (x : ℝ) : arcTrial.family x = arcFamily x := by
  have h : Outer.ordinate 1317849849407312664000 = pin/2 := by
    norm_num [Outer.ordinate,Outer.scale,pin]
  change (⟨x,2/pin,Outer.ordinate 1317849849407312664000+x*Outer.ordinate 1317849849407312664000,
    Outer.Arc.cuts,Outer.Arc.cells⟩ : Family 12) = _
  rw [h,arcFamily]
  congr 1
  ring

theorem wide_family (x : ℝ) : wideTrial.family x = wideFamily x := by
  have h : Outer.ordinate 128000000000000000000 = 0.16 := by
    norm_num [Outer.ordinate,Outer.scale]
  change (⟨x,6.25,Outer.ordinate 0+x*Outer.ordinate 128000000000000000000,
    Outer.Wide13.cuts,Outer.Wide13.cells⟩ : Family 13) = _
  rw [h,ordinate_zero,wideFamily]
  congr 1
  ring

theorem arc_check : arcTrial.check 107 (3328*10^25) (536*10^24) (24*10^26) (1792*10^24) = true := by
  decide +kernel
theorem wide_check : wideTrial.check 122 (3648*10^25) (552*10^23) (24*10^25) (184*10^24) = true := by
  decide +kernel

theorem grain_value : (grain:ℝ) = 8*10^26 := by norm_num [grain,Outer.scale]

theorem arc_scale : Scale arcTrial 107 (3328*10^25) (536*10^24) (24*10^26) (1792*10^24)
    1.06 0.0445 56 where
  size := by norm_num
  phase := by norm_num
  high := by norm_num
  low := le_rfl
  edge := by rw [grain_value]; norm_num
  imag := by rw [grain_value]; norm_num
  near := by rw [grain_value]; norm_num
  cut := by rw [grain_value]; norm_num
  along := by
    rw [grain_value]
    change |2/pin| * _ ≤ _
    norm_num [pin,abs_of_pos]
  speed := by
    rw [grain_value]
    change |2/pin| * _ ≤ _
    norm_num [pin,abs_of_pos]
  shift := by
    change |Outer.ordinate 1317849849407312664000|+_*|Outer.ordinate 1317849849407312664000| ≤ _
    norm_num [Outer.ordinate,Outer.scale,abs_of_pos]

theorem wide_scale : Scale wideTrial 122 (3648*10^25) (552*10^23) (24*10^25) (184*10^24)
    1.134 0.43 60 where
  size := by norm_num
  phase := by norm_num
  high := le_rfl
  low := by norm_num
  edge := by rw [grain_value]; norm_num
  imag := by rw [grain_value]; norm_num
  near := by rw [grain_value]; norm_num
  cut := by rw [grain_value]; norm_num
  along := by
    rw [grain_value]
    change |(6.25:ℝ)| * _ ≤ _
    norm_num [abs_of_pos]
  speed := by
    rw [grain_value]
    change |(6.25:ℝ)| * _ ≤ _
    norm_num [abs_of_pos]
  shift := by
    change |Outer.ordinate 0|+_*|Outer.ordinate 128000000000000000000| ≤ _
    norm_num [Outer.ordinate,Outer.scale,abs_of_pos]

/-- One cell retains every observation near its signal. -/
theorem Trial.cover_cell {m : ℕ} {t : Trial m} {A E K L V : ℕ} {p q B : ℝ}
    (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) (i : Fin (m+1)) (c : ℤ) (e : ℕ)
    (hc : centre t.a (t.cells i) = c)
    (he : wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)) ≤ e) {y : ℝ}
    (hy : |y-(c:ℝ)/(8*10^20)|+(e:ℝ)/(8*10^26) ≤ 17) :
    ∃ i, ∀ x ∈ box p q, ∀ z ∈ Icc (-1:ℝ) 1, |y-(t.shape.signal i x z).re| ≤ 17 := by
  refine ⟨i,fun x hx z hz => ?_⟩
  have h₁ := Trial.signal_near h hs i hx hz he
  rw [hc,grain_value] at h₁
  have h₂ : Outer.ordinate c = (c:ℝ)/(8*10^20) := by
    rw [Outer.ordinate]; norm_num [Outer.scale]
  rw [h₂] at h₁
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le y ((c:ℝ)/(8*10^20)) _).trans ((add_le_add le_rfl h₁).trans hy)

theorem arc_cover (y : ℝ) (hy : |y| ≤ 56+1/20) : ∃ i, ∀ x ∈ box 1.06 0.0445,
    ∀ z ∈ Icc (-1:ℝ) 1, |y-(arcTrial.shape.signal i x z).re| ≤ 17 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_or_gt y (-25) with h₁|h₁
  · refine Trial.cover_cell arc_check arc_scale 0 (-31842485678046014391200) (577018*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [hl,h₁]
  rcases le_or_gt y 5 with h₂|h₂
  · refine Trial.cover_cell arc_check arc_scale 4 (-7905086479674484227200) (125000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₁,h₂]
  rcases le_or_gt y 30 with h₃|h₃
  · refine Trial.cover_cell arc_check arc_scale 8 (13552260684002591711200) (239000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₂,h₃]
  refine Trial.cover_cell arc_check arc_scale 11 (32639211545907532872800) (590000*10^21)
    (by decide +kernel) (by decide +kernel) ?_
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> norm_num <;> linarith only [h₃,hu]

theorem wide_cover (y : ℝ) (hy : |y| ≤ 60+1/20) : ∃ i, ∀ x ∈ box 1.134 0.43,
    ∀ z ∈ Icc (-1:ℝ) 1, |y-(wideTrial.shape.signal i x z).re| ≤ 17 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_or_gt y (-29) with h₁|h₁
  · refine Trial.cover_cell wide_check wide_scale 0 (-35780230797076202822400) (170000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [hl,h₁]
  rcases le_or_gt y 0 with h₂|h₂
  · refine Trial.cover_cell wide_check wide_scale 4 (-10649989170003351249600) (102000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₁,h₂]
  rcases le_or_gt y 29 with h₃|h₃
  · refine Trial.cover_cell wide_check wide_scale 8 (10649969728927133676000) (102000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₂,h₃]
  refine Trial.cover_cell wide_check wide_scale 12 (35780205632840495464000) (170000*10^21)
    (by decide +kernel) (by decide +kernel) ?_
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> norm_num <;> linarith only [h₃,hu]

theorem arc_good : arcTrial.shape.Good (box 1.06 0.0445) 56 :=
  Trial.good arc_check arc_scale arc_cover
theorem wide_good : wideTrial.shape.Good (box 1.134 0.43) 60 :=
  Trial.good wide_check wide_scale wide_cover
theorem arc_inner : arc_good.Inner {x | |x| < 1.05} :=
  Trial.inner arc_check arc_scale arc_good (by norm_num) (by norm_num)
theorem wide_inner : wide_good.Inner {x | |x| < 1.13} :=
  Trial.inner wide_check wide_scale wide_good (by norm_num) (by norm_num)

/-- Full and truncated real force on the arc: size and derivative of the difference. -/
theorem arc_omitted {x : ℝ} (hx : |x| < 1.05) :
    ‖((arcFamily x).continuousForce:ℂ)-arcTrial.shape.force 56 x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt
        (fun t : ℝ => ((arcFamily t).continuousForce:ℂ)-arcTrial.shape.force 56 t) e x := by
  have hf {t : ℝ} (ht : |t| < 1.05) : arcTrial.shape.full t = ((arcFamily t).continuousForce:ℂ) := by
    rw [←arc_family]; exact arcTrial.full_real arc_inner ht
  obtain ⟨h₁,e,he,hd⟩ := arc_inner.omitted (x := x) hx
  rw [hf hx] at h₁
  refine ⟨h₁,e,he,hd.congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (arc_inner.isOpen.mem_nhds hx) fun t ht => by
    simp only; rw [hf ht]

theorem wide_omitted {x : ℝ} (hx : |x| < 1.13) :
    ‖((wideFamily x).continuousForce:ℂ)-wideTrial.shape.force 60 x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt
        (fun t : ℝ => ((wideFamily t).continuousForce:ℂ)-wideTrial.shape.force 60 t) e x := by
  have hf {t : ℝ} (ht : |t| < 1.13) :
      wideTrial.shape.full t = ((wideFamily t).continuousForce:ℂ) := by
    rw [←wide_family]; exact wideTrial.full_real wide_inner ht
  obtain ⟨h₁,e,he,hd⟩ := wide_inner.omitted (x := x) hx
  rw [hf hx] at h₁
  refine ⟨h₁,e,he,hd.congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (wide_inner.isOpen.mem_nhds hx) fun t ht => by
    simp only; rw [hf ht]

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Panel -/
@[expose] public section

/-! Claim E.18. The arc and wide analogues of V14TrialLocalCurve: each panel residual
extends holomorphically to its closed Bernstein ellipse with the size 1e15, and the
omitted observations satisfy the `Removed` estimate with 1e-30. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables

/-- Position of the elliptic coordinate. -/
theorem jouk_parts {z : ℂ} {r : ℝ} (hz : ‖z‖ ∈ Icc 1 r) :
    |(jouk z).re| ≤ (r+r⁻¹)/2 ∧ |(jouk z).im| ≤ (r-r⁻¹)/2 := by
  obtain ⟨h₁,h₂⟩ := hz
  have hp : 0 < ‖z‖ := one_pos.trans_le h₁
  have hr : 0 < r := hp.trans_le h₂
  have hn : Complex.normSq z = ‖z‖^2 := (Complex.sq_norm z).symm
  have hi : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hj : 0 < ‖z‖⁻¹ := inv_pos.mpr hp
  have hrj : 0 < r⁻¹ := inv_pos.mpr hr
  have hi' : r⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hp h₂
  have e₁ : (jouk z).re = z.re*(1+(‖z‖⁻¹)^2)/2 := by
    rw [jouk,Complex.div_ofNat_re,Complex.add_re,Complex.inv_re,hn]
    field_simp
  have e₂ : (jouk z).im = z.im*(1-(‖z‖⁻¹)^2)/2 := by
    rw [jouk,Complex.div_ofNat_im,Complex.add_im,Complex.inv_im,hn]
    field_simp
    ring
  have hm : ‖z‖*‖z‖⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hq : (‖z‖⁻¹)^2 ≤ 1 := pow_le_one₀ hj.le hi
  have hs : r+r⁻¹-(‖z‖+‖z‖⁻¹) = (r-‖z‖)*(1-r⁻¹*‖z‖⁻¹) := by
    field_simp
    ring
  have hb : r⁻¹*‖z‖⁻¹ ≤ 1 := mul_le_one₀ (hi'.trans hi) hj.le hi
  have hk : 0 ≤ (r-‖z‖)*(1-r⁻¹*‖z‖⁻¹) :=
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hb)
  constructor
  · rw [e₁,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1+(‖z‖⁻¹)^2),abs_two]
    have h₃ : |z.re| * (1+(‖z‖⁻¹)^2) ≤ ‖z‖*(1+(‖z‖⁻¹)^2) :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (by positivity)
    have h₄ : ‖z‖*(1+(‖z‖⁻¹)^2) = ‖z‖+‖z‖⁻¹ := by
      rw [mul_add,mul_one,sq,←mul_assoc,hm,one_mul]
    linarith only [h₃,h₄,hs,hk]
  rw [e₂,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq),abs_two]
  have h₃ : |z.im| * (1-(‖z‖⁻¹)^2) ≤ ‖z‖*(1-(‖z‖⁻¹)^2) :=
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (sub_nonneg.mpr hq)
  have h₄ : ‖z‖*(1-(‖z‖⁻¹)^2) = ‖z‖-‖z‖⁻¹ := by
    rw [mul_sub,mul_one,sq,←mul_assoc,hm,one_mul]
  linarith only [h₃,h₄,hi',h₂]

/-- An affine image of the ellipse in a box of phases. -/
theorem jouk_box {z : ℂ} {r a b p q P Q : ℝ} (hz : ‖z‖ ∈ Icc 1 r) (hb : 0 ≤ b)
    (hP : (r+r⁻¹)/2 ≤ P) (hQ : (r-r⁻¹)/2 ≤ Q) (h₁ : |a|+b*P < p) (h₂ : b*Q < q) :
    (a:ℂ)+b*jouk z ∈ box p q := by
  obtain ⟨hr,hi⟩ := jouk_parts hz
  constructor
  · rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) h₁)
    rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (hr.trans hP) hb
  rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left (hi.trans hQ) hb).trans_lt h₂

/-- The size of the sine in a strip. -/
theorem sine_bound {w : ℂ} (hw : |w.im| ≤ 1/2) : ‖Complex.sin w‖ ≤ 2 := by
  have h₀ : Real.exp (1/2) ≤ 2 := by
    have h := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : ‖Complex.exp (-w*Complex.I)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans h₀
    simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im]
    linarith only [(abs_le.mp hw).2]
  have h₂ : ‖Complex.exp (w*Complex.I)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans h₀
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im]
    linarith only [(abs_le.mp hw).1]
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  have h₃ := norm_sub_le (Complex.exp (-w*Complex.I)) (Complex.exp (w*Complex.I))
  linarith only [h₁,h₂,h₃]

/-! ### The twelve-cell arc -/

/-- The phase variable of the arc tables and its complex form. -/
def arcX (θ : ℝ) : ℝ := 2*θ/pin-1
def arcPoint (c h : ℝ) (τ : ℂ) : ℂ := (arcX c:ℂ)+((2*h/pin:ℝ):ℂ)*τ
/-- The comparison force in the phase variable. -/
def waveC (x : ℂ) : ℂ := (-2.24e-7:ℂ)*Complex.sin ((Real.pi:ℂ)/2*(x+1))
/-- The residual of one arc panel on complex phases, and its real values. -/
def arcResidual (c h : ℝ) (τ : ℂ) : ℂ :=
  arcTrial.shape.force 56 (arcPoint c h τ)-waveC (arcPoint c h τ)
def arcReal (θ : ℝ) : ℝ := (arcTrial.shape.force 56 (arcX θ)).re-force12 θ

theorem pin_pos : 0 < pin := by norm_num [pin]

theorem arc_point_real (c h τ : ℝ) : arcPoint c h τ = (arcX (c+h*τ):ℂ) := by
  rw [arcPoint,←Complex.ofReal_mul,←Complex.ofReal_add,arcX,arcX]
  congr 1
  ring

theorem wave_real (θ : ℝ) : waveC (arcX θ) = (force12 θ:ℂ) := by
  have h : (Real.pi:ℂ)/2*((arcX θ:ℂ)+1) = ((Real.pi/pin*θ:ℝ):ℂ) := by
    rw [arcX]
    push_cast
    ring
  rw [waveC,h,←Complex.ofReal_sin,force12]
  push_cast
  norm_num

/-- `ht` of `first_data` and `extended_data`. -/
theorem arc_values (c h t : ℝ) :
    arcReal (c+h*Real.cos t) = (arcResidual c h (Real.cos t)).re := by
  rw [arcResidual,arc_point_real,wave_real,Complex.sub_re,Complex.ofReal_re,arcReal]

/-- `hf` of `first_data` and `extended_data`, for every panel in the arc box. -/
theorem arc_ellipse {c h : ℝ} (hh : 0 ≤ h) (h₁ : |arcX c|+2*h/pin*1.40834 < 1.06)
    (h₂ : 2*h/pin*0.99167 < 0.0445) : Ellipse 1e15 2.4 (arcResidual c h) := by
  have hb : 0 ≤ 2*h/pin := div_nonneg (by linarith only [hh]) pin_pos.le
  have hin (z : ℂ) (hz : ‖z‖ ∈ Icc (1:ℝ) 2.4) : arcPoint c h (jouk z) ∈ box 1.06 0.0445 :=
    jouk_box hz hb (by norm_num) (by norm_num) h₁ h₂
  refine ⟨by norm_num,fun z hz => ?_,fun z hz => ?_⟩
  · have hd : DifferentiableAt ℂ (fun x => arcTrial.shape.force 56 x-waveC x)
        (arcPoint c h (jouk z)) := by
      refine ((arc_good.force_diff).differentiableAt
        ((box_open _ _).mem_nhds (hin z hz))).sub ?_
      unfold waveC
      fun_prop
    exact hd.comp (jouk z) (show DifferentiableAt ℂ (arcPoint c h) (jouk z) by
      unfold arcPoint; fun_prop)
  have hi := hin z ⟨by rw [hz]; norm_num,hz.le⟩
  have h₃ := arc_good.force_bound hi
  have h₄ : ‖waveC (arcPoint c h (jouk z))‖ ≤ 1 := by
    have h₅ : |((Real.pi:ℂ)/2*(arcPoint c h (jouk z)+1)).im| ≤ 1/2 := by
      have h₆ : ((Real.pi:ℂ)/2*(arcPoint c h (jouk z)+1)).im =
          Real.pi/2*(arcPoint c h (jouk z)).im := by
        rw [show (Real.pi:ℂ)/2 = ((Real.pi/2:ℝ):ℂ) by push_cast; rfl,Complex.im_ofReal_mul,
          Complex.add_im,Complex.one_im,add_zero]
      rw [h₆,abs_mul,abs_of_pos (by positivity)]
      have h₇ := mul_le_mul (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) hi.2.le
        (abs_nonneg _) (by norm_num)
      exact h₇.trans (by norm_num)
    rw [waveC,norm_mul]
    have h₈ : ‖(-2.24e-7:ℂ)‖ = 2.24e-7 := by rw [norm_neg]; norm_num
    rw [h₈]
    linarith only [sine_bound h₅]
  refine (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans (by norm_num))

theorem original_ellipse {i : ℕ} (hi : i < 28) :
    Ellipse 1e15 2.4 (arcResidual (center12 i) span12) := by
  have hv : (i:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hp := pin_pos.ne'
  have h₁ : arcX (center12 i) = (i+1/2)/14-1 := by
    rw [arcX,center12]
    field_simp
    ring
  have h₂ : 2*span12/pin = 0.625/14 := by
    rw [span12]
    field_simp
    ring
  refine arc_ellipse (by norm_num [span12,pin]) ?_ (by rw [h₂]; norm_num)
  rw [h₁,h₂]
  have h₃ : |((i:ℝ)+1/2)/14-1| ≤ 27/28 := by
    rw [abs_le]
    constructor <;> linarith only [hv,Nat.cast_nonneg (α := ℝ) i]
  norm_num at h₃ ⊢
  linarith only [h₃]

theorem extended_ellipse : Ellipse 1e15 2.4 (arcResidual (pin+0.035) 0.04375) := by
  refine arc_ellipse (by norm_num) ?_ (by norm_num [pin])
  rw [arcX,abs_of_pos (by norm_num [pin])]
  norm_num [pin]

theorem arc_close {θ : ℝ} (hθ : |arcX θ| < 1.05) :
    |(arcFamily (arcX θ)).continuousForce-force12 θ-arcReal θ| ≤ 1e-32 := by
  have h₁ := (Complex.abs_re_le_norm _).trans (arc_omitted hθ).1
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [arcReal]
  convert h₁ using 2
  ring

/-- `hq` of `first_data` and `extended_data` from the evaluator's force. -/
theorem arc_sample {θ w v : ℝ} (hθ : |arcX θ| < 1.05)
    (hw : |w-(arcFamily (arcX θ)).continuousForce| ≤ 3e-23) (hv : v = w-force12 θ) :
    |arcReal θ-v| ≤ 1e-21 := by
  have h₁ := arc_close hθ
  rw [abs_le] at *
  constructor <;> linarith only [h₁.1,h₁.2,hw.1,hw.2,hv]

/-- The omitted part, from the exact first variation of the cost. -/
theorem arc_removed {J : ℝ → ℝ} {θ : ℝ} (hθ : |arcX θ| < 1.05)
    (hJ : ∀ᶠ t in 𝓝 θ, HasDerivAt J (arcFamily (arcX t)).continuousForce t) :
    Removed J force12 arcReal θ 1e-30 := by
  obtain ⟨-,e,he,hd⟩ := arc_omitted hθ
  have hx : HasDerivAt arcX (2/pin) θ := by
    have h := (((hasDerivAt_id θ).const_mul 2).div_const pin).sub_const 1
    rw [mul_one] at h
    exact h
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (arcX θ) hd
  have h₂ : HasDerivAt (fun t : ℝ => (((arcFamily (arcX t)).continuousForce:ℂ)-
      arcTrial.shape.force 56 (arcX t)).re) (e.re*(2/pin)) θ :=
    HasDerivAt.comp (h := arcX) θ (h₂ := fun x : ℝ =>
      (((arcFamily x).continuousForce:ℂ)-arcTrial.shape.force 56 x).re) h₁ hx
  refine ⟨e.re*(2/pin),?_,h₂.congr_of_eventuallyEq ?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num [pin] : 0 < 2/pin)]
    have h₃ := mul_le_mul ((Complex.abs_re_le_norm e).trans he)
      (by norm_num [pin] : 2/pin ≤ 1) (by norm_num [pin]) (by norm_num)
    exact h₃.trans (by norm_num)
  filter_upwards [hJ] with t ht
  rw [ht.deriv,arcReal,Complex.sub_re,Complex.ofReal_re]
  ring

theorem arc_range {θ : ℝ} (h : θ ∈ Icc 0 (pin+0.07)) : |arcX θ| < 1.05 := by
  have h₁ : 0 ≤ 2*θ/pin := div_nonneg (by linarith only [h.1]) pin_pos.le
  have h₂ : 2*θ/pin ≤ 2.045 := by
    rw [div_le_iff₀ pin_pos]
    have := h.2
    norm_num [pin] at this ⊢
    linarith only [this]
  rw [arcX,abs_lt]
  constructor <;> linarith only [h₁,h₂]

/-! ### The wide thirteen-cell family -/

def wideX (θ : ℝ) : ℝ := (θ-pin)/0.16
def widePoint (c : ℝ) (τ : ℂ) : ℂ := (wideX c:ℂ)+((0.625:ℝ):ℂ)*τ
/-- The residual of a wide panel of half-width 0.10. -/
def wideResidual (c : ℝ) (τ : ℂ) : ℂ :=
  wideTrial.shape.force 60 (widePoint c τ)-3.404e-8*widePoint c τ
/-- The same text as `Bernstein.read c (wideResidual c)`. -/
def wideReal (c x : ℝ) : ℝ := (wideResidual c (((x-c)/0.10:ℝ):ℂ)).re

theorem wide_point_real (c τ : ℝ) : widePoint c τ = (wideX (c+0.10*τ):ℂ) := by
  rw [widePoint,←Complex.ofReal_mul,←Complex.ofReal_add,wideX,wideX]
  congr 1
  ring

theorem wide_at (c x : ℝ) :
    wideReal c x = (wideTrial.shape.force 60 (wideX x)).re-force13 x := by
  have h : c+0.10*((x-c)/0.10) = x := by ring
  have h₁ : (3.404e-8:ℂ)*(wideX x:ℂ) = (force13 x:ℂ) := by
    rw [show (3.404e-8:ℂ) = ((3.404e-8:ℝ):ℂ) by norm_num,←Complex.ofReal_mul,force13,wideX]
    congr 1
    ring
  rw [wideReal,wideResidual,wide_point_real,h,h₁,Complex.sub_re,Complex.ofReal_re]

theorem wide_value (c t : ℝ) : (wideResidual c (Real.cos t)).re =
    (wideTrial.shape.force 60 (wideX (c+0.10*Real.cos t))).re-force13 (c+0.10*Real.cos t) := by
  rw [←wide_at c,wideReal]
  congr 4
  ring

/-- `hf` of `wide_data`. -/
theorem wide_ellipse {c : ℝ} (hc : |c-pin| ≤ 0.06) : Ellipse 1e15 1.9 (wideResidual c) := by
  have hx : |wideX c| ≤ 0.375 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact hc.trans (by norm_num)
  have hin (z : ℂ) (hz : ‖z‖ ∈ Icc (1:ℝ) 1.9) : widePoint c (jouk z) ∈ box 1.134 0.43 :=
    jouk_box (P := 1.21316) (Q := 0.68685) hz (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hx]) (by norm_num)
  refine ⟨by norm_num,fun z hz => ?_,fun z hz => ?_⟩
  · have hd : DifferentiableAt ℂ (fun x => wideTrial.shape.force 60 x-3.404e-8*x)
        (widePoint c (jouk z)) := by
      refine ((wide_good.force_diff).differentiableAt
        ((box_open _ _).mem_nhds (hin z hz))).sub ?_
      fun_prop
    exact hd.comp (jouk z) (show DifferentiableAt ℂ (widePoint c) (jouk z) by
      unfold widePoint; fun_prop)
  have hi := hin z ⟨by rw [hz]; norm_num,hz.le⟩
  have h₃ := wide_good.force_bound hi
  have h₄ := box_norm (A := 1.22) (by norm_num) (by norm_num) hi
  have h₅ : ‖(3.404e-8:ℂ)*widePoint c (jouk z)‖ ≤ 1 := by
    rw [norm_mul,show ‖(3.404e-8:ℂ)‖ = (3.404e-8:ℝ) by norm_num]
    linarith only [h₄]
  exact (norm_sub_le _ _).trans ((add_le_add h₃ h₅).trans (by norm_num))

theorem wide_close {θ : ℝ} (hθ : |wideX θ| < 1.13) (c : ℝ) :
    |(wideFamily (wideX θ)).continuousForce-force13 θ-wideReal c θ| ≤ 1e-32 := by
  have h₁ := (Complex.abs_re_le_norm _).trans (wide_omitted hθ).1
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [wide_at]
  convert h₁ using 2
  ring

/-- `hq` of `wide_data` from the evaluator's force. -/
theorem wide_sample {c t w v : ℝ} (ht : |wideX (c+0.10*Real.cos t)| < 1.13)
    (hw : |w-(wideFamily (wideX (c+0.10*Real.cos t))).continuousForce| ≤ 3e-23)
    (hv : v = w-force13 (c+0.10*Real.cos t)) :
    |(wideResidual c (Real.cos t)).re-v| ≤ 1e-18+1e-21 := by
  have h₁ := wide_close ht c
  rw [wide_at,←wide_value c t] at h₁
  rw [abs_le] at *
  constructor <;> linarith only [h₁.1,h₁.2,hw.1,hw.2,hv]

/-- `hd` of `wide_data`, from the exact first variation of the cost. -/
theorem wide_removed {J : ℝ → ℝ} {c θ : ℝ} (hθ : |wideX θ| < 1.13)
    (hJ : ∀ᶠ t in 𝓝 θ, HasDerivAt J (wideFamily (wideX t)).continuousForce t) :
    Removed J force13 (wideReal c) θ 1e-30 := by
  obtain ⟨-,e,he,hd⟩ := wide_omitted hθ
  have hx : HasDerivAt wideX (1/0.16) θ :=
    ((hasDerivAt_id θ).sub_const pin).div_const 0.16
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (wideX θ) hd
  have h₂ : HasDerivAt (fun t : ℝ => (((wideFamily (wideX t)).continuousForce:ℂ)-
      wideTrial.shape.force 60 (wideX t)).re) (e.re*(1/0.16)) θ :=
    HasDerivAt.comp (h := wideX) θ (h₂ := fun x : ℝ =>
      (((wideFamily x).continuousForce:ℂ)-wideTrial.shape.force 60 x).re) h₁ hx
  refine ⟨e.re*(1/0.16),?_,h₂.congr_of_eventuallyEq ?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/0.16)]
    have h₃ := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm e).trans he)
      (by norm_num : (0:ℝ) ≤ 1/0.16)
    exact h₃.trans (by norm_num)
  filter_upwards [hJ] with t ht
  rw [ht.deriv,wide_at,Complex.sub_re,Complex.ofReal_re]
  ring

theorem wide_range {θ : ℝ} (h : |θ-pin| ≤ 0.17) : |wideX θ| < 1.13 := by
  rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_lt_iff₀ (by norm_num)]
  exact h.trans_lt (by norm_num)

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Bridge -/
@[expose] public section

/-! Claim E.18. The first variation in physical coordinates (`Force.Family.terms`)
is the translated force `continuousForce` of the coefficient tables. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial

/-! ### Derivatives of the polynomial tables -/

section deriv
variable {f g : ℂ → ℂ} {f' g' w : ℂ}

theorem dot_deriv (hf : HasDerivAt f f' w) (k : ℕ) (l : List ℤ) :
    HasDerivAt (fun w => dotC (fun k => T k (f w)) k l) (f'*dotC (fun k => D k (f w)) k l) w := by
  induction l generalizing k with
  | nil => simpa [dotC] using hasDerivAt_const w (0:ℂ)
  | cons a l ih =>
    have h := (((T_deriv k (f w)).comp w hf).mul_const (Outer.ordinate a:ℂ)).add (ih (k+1))
    refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
    rw [dotC]
    ring

theorem poly_deriv (hf : HasDerivAt f f' w) (hg : HasDerivAt g g' w) (k : ℕ)
    (p : Outer.Polynomial) :
    HasDerivAt (fun w => polyC (fun k => T k (f w)) (fun k => T k (g w)) k p)
      (f'*polyC (fun k => D k (f w)) (fun k => T k (g w)) k p+
        g'*polyC (fun k => T k (f w)) (fun k => D k (g w)) k p) w := by
  induction p generalizing k with
  | nil => simpa [polyC] using hasDerivAt_const w (0:ℂ)
  | cons l p ih =>
    have h := (((T_deriv k (g w)).comp w hg).mul (dot_deriv hf 0 l)).add (ih (k+1))
    refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
    rw [polyC,polyC]
    simp only [Function.comp_apply]
    ring
end deriv

/-- The derivative of a cut in the phase variable. -/
theorem cut_deriv (l : List ℤ) (x : ℝ) :
    HasDerivAt (fun x => cutPos x l) (dotC (fun k => D k x) 0 l).re x := by
  have h := (dot_deriv (hasDerivAt_id' (x:ℂ)) 0 l).real_of_complex
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [dot_real,Complex.ofReal_re]
  rfl

theorem cut_rate (l : List ℤ) (x d : ℝ) :
    (dotC (fun k => D k x) 0 l).re*d = cutVel x d l := by
  have h := congrArg Complex.re (dot_tangent x d 0 l)
  rw [Complex.re_ofReal_mul,Complex.ofReal_re] at h
  rw [mul_comm]
  exact h

/-! ### One cell -/

def middle (l r z : ℝ) := blend l r z

theorem unit_arg {l r : ℝ} (h : l < r) (z : ℝ) : 2*(blend l r z-l)/(r-l)-1 = z := by
  have hn : r-l ≠ 0 := by linarith only [h]
  rw [blend]
  field_simp
  ring

theorem cell_integral {l r : ℝ} (h : l < r) (A : ℝ → ℝ) :
    ∫ s in l..r, A s = ∫ z in (-1:ℝ)..1, (r-l)/2*A (blend l r z) := by
  have hn : (r-l)/2 ≠ 0 := by linarith only [h]
  have hs (z : ℝ) : blend l r z = (r-l)/2*z+(l+r)/2 := by rw [blend]; ring
  simp only [hs]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add A hn,
    smul_eq_mul,mul_inv_cancel_left₀ hn]
  congr 1 <;> ring

theorem dens_classical (x : ℝ) :
    Central.dens Reference.classical x = Bernstein.Arithmetic.normal (x/5)/5 := by
  have hd : Central.dens Reference.classical x = (Real.sqrt (2*Real.pi*5^2))⁻¹*Real.exp (-(x-0)^2/(2*5^2)) := rfl
  rw [hd]
  unfold Bernstein.Arithmetic.normal Bernstein.Arithmetic.unit
  simp only [sub_zero]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  have he : -(x/5)*(x/5)/2 = -x^2/(2*5^2) := by ring
  rw [he]
  field_simp

theorem density_dens (l r z : ℝ) :
    Bernstein.Tables.density l r z = (r-l)/2*Central.dens Reference.classical (blend l r z) := by
  rw [Bernstein.Tables.density,dens_classical]
  ring

theorem dens_cont : Continuous (Central.dens Reference.classical) := by
  unfold Central.dens gaussianPDFReal
  fun_prop

/-- The source integral of a function of the policy, cell by cell. -/
theorem source_integral {m : ℕ} {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial}
    {x L : ℝ} (h0 : a 0 = -L) (hL : a (Fin.last (m+1)) = L)
    (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ s, F (basic a P x s) ∂(mu Reference.classical L) =
      ∑ i : Fin (m+1), ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*F (Outer.trial (P i) x z) := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  let G : ℝ → ℝ := fun s => F (basic a P x s)*Central.dens Reference.classical s
  have hv : ((⟨Reference.classical.σ^2,sq_nonneg _⟩ : NNReal)) ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (5:ℝ)^2 = 0 at h'
    norm_num at h'
  have h₁ : ∫ s, F (basic a P x s) ∂(mu Reference.classical L) = ∫ s in (-L)..L, G s := by
    have hle : -L ≤ L := by
      rw [←h0,←hL]; exact hm.monotone (Fin.zero_le _)
    rw [mu,←integral_indicator measurableSet_Icc,Parameters.source,
      integral_gaussianReal_eq_integral_smul hv,intervalIntegral.integral_of_le hle,
      ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (-L) L
    · simp only [indicator_of_mem hs,smul_eq_mul,G,Central.dens]
      ring
    simp only [indicator_of_notMem hs,smul_zero]
  have hu (i : Fin (m+1)) {s : ℝ} (hs : s ∈ Ioc (a i.castSucc) (a i.succ)) :
      basic a P x s = u a P x i s := by
    unfold basic assemble
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hs _
    · intro j _ hj
      refine indicator_of_notMem (fun hc => ?_) _
      rcases lt_or_gt_of_ne hj with hj|hj
      · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show j.castSucc < i.castSucc from hj))
        linarith only [this,hc.2,hs.1]
      · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show i.castSucc < j.castSucc from hj))
        linarith only [this,hc.1,hs.2]
    · intro hn
      exact absurd (Finset.mem_univ i) hn
  have hz (i : Fin (m+1)) : Continuous (fun s => F (u a P x i s)*Central.dens Reference.classical s) := by
    refine (hF.comp ?_).mul dens_cont
    have ht : Continuous (fun z => Outer.trial (P i) x z) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have h := (poly_deriv (hasDerivAt_const (z:ℂ) (x:ℂ)) (hasDerivAt_id' (z:ℂ)) 0
        (P i)).real_of_complex
      refine h.continuousAt.congr (Eventually.of_forall fun t => ?_)
      simp only
      rw [poly_real,Complex.ofReal_re]
      rfl
    unfold u
    exact ht.comp (by fun_prop)
  have hi (i : Fin (m+1)) : IntervalIntegrable G volume (a i.castSucc) (a i.succ) ∧
      ∫ s in a i.castSucc..a i.succ, G s = ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*F (Outer.trial (P i) x z) := by
    have he : ∀ s ∈ Ioc (a i.castSucc) (a i.succ), F (u a P x i s)*
        Central.dens Reference.classical s = G s := fun s hs => by
      simp only [G]; rw [hu i hs]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha i).le]
      exact (((hz i).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun he
        measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (ha i).le,←setIntegral_congr_fun measurableSet_Ioc he,
      ←intervalIntegral.integral_of_le (ha i).le,cell_integral (ha i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [u]
    rw [unit_arg (ha i),density_dens]
    ring
  let b : ℕ → ℝ := fun k => if h : k < m+2 then a ⟨k,h⟩ else 0
  have hb (i : Fin (m+1)) : b i.val = a i.castSucc ∧ b (i.val+1) = a i.succ := by
    constructor
    · exact dif_pos (show i.val < m+2 by omega)
    · exact dif_pos (show i.val+1 < m+2 by omega)
  have h₂ := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume) (a := b)
    (n := m+1) fun k hk => by
      have h := (hi ⟨k,hk⟩).1
      rw [←(hb ⟨k,hk⟩).1,←(hb ⟨k,hk⟩).2] at h
      exact h
  have hb0 : b 0 = -L := by rw [←h0]; exact dif_pos (by omega)
  have hbn : b (m+1) = L := by rw [←hL]; exact dif_pos (by omega)
  rw [h₁,←hb0,←hbn,←h₂,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hb i).1,(hb i).2]
  exact (hi i).2

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Terms -/
@[expose] public section

/-! Claim E.18. The physical first variation equals the translated force of the
coefficient tables, for the arc and for the wide family. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial

/-! ### Translation of the observation -/

theorem slope_shift {b b' : ℝ → ℝ} {s : ℝ} (hb : ∀ y, b y = b' (y-s)+s) (K X v : ℝ) :
    V13.Flow.rowSlope K b X v = V13.Flow.rowSlope K b' (X-s) (v-s) := by
  unfold V13.Flow.rowSlope
  rw [←integral_sub_right_eq_self (fun y => (v-s-b' y)*(1+(v-s-b' y)*(y-(v-s))/2)*
    V13.Flow.gauss (y-(v-s))) s]
  congr 1
  · ring
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₁ : v-b y = v-s-b' (y-s) := by rw [hb]; ring
  have h₂ : y-v = y-s-(v-s) := by ring
  simp only
  rw [h₁,h₂]

theorem price_shift {b b' : ℝ → ℝ} {s : ℝ} (hb : ∀ y, b y = b' (y-s)+s) (K X v : ℝ) :
    V13.Flow.rowPrice K b X v = V13.Flow.rowPrice K b' (X-s) (v-s) := by
  unfold V13.Flow.rowPrice
  rw [←integral_sub_right_eq_self (fun y => (v-s-b' y)^2*V13.Flow.gauss (y-(v-s))) s]
  congr 1
  · ring
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₁ : v-b y = v-s-b' (y-s) := by rw [hb]; ring
  have h₂ : y-v = y-s-(v-s) := by ring
  simp only
  rw [h₁,h₂]

/-- A physical family which reads the coefficient tables at the phase `X`. -/
structure Match {m : ℕ} (q : Force.Family m) (t : Trial m) (X : ℝ → ℝ) : Prop where
  nodes : ∀ θ j, q.nodes θ j = cutPos (X θ) (t.cuts j)
  coeff : q.coeff = t.cells
  arg : q.arg = X
  rate : ∀ θ, HasDerivAt X t.rate θ

theorem trial_cont (p : Outer.Polynomial) (x : ℝ) : Continuous (Outer.trial p x) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h := (poly_deriv (hasDerivAt_const (z:ℂ) (x:ℂ)) (hasDerivAt_id' (z:ℂ)) 0
    p).real_of_complex
  refine h.continuousAt.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [poly_real,Complex.ofReal_re]
  rfl

theorem gauss_cont : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss; fun_prop
theorem density_cont (l r : ℝ) : Continuous (Bernstein.Tables.density l r) := by
  unfold Bernstein.Tables.density Bernstein.Arithmetic.normal blend
  fun_prop

namespace Match
variable {m : ℕ} {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {U : Set ℂ} {B θ : ℝ} {I : Set ℝ}

theorem width (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1)) :
    q.nodes θ i.castSucc < q.nodes θ i.succ := by
  have h₁ := h.lengthRe i _ hx
  rw [t.length_real,Complex.ofReal_re] at h₁
  rw [hq.nodes,hq.nodes]
  linarith only [h₁]

/-- The physical posterior is the translated posterior of the real family. -/
theorem fit (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) (y : ℝ) :
    q.fit θ y = (t.family (X θ)).fit (y-(t.family (X θ)).shift)+(t.family (X θ)).shift := by
  set g := t.family (X θ) with hg
  set s := g.shift with hs
  have hw := hq.width h (hi.mem hx)
  have hr (i : Fin (m+1)) (z : ℝ) : Outer.trial (q.coeff i) (q.arg θ) z = g.r i z+s := by
    rw [hq.coeff,hq.arg,Family.r,sub_add_cancel]
    rfl
  have hj (i : Fin (m+1)) (y z : ℝ) : Bernstein.Tables.density (q.nodes θ i.castSucc) (q.nodes θ i.succ) z*
      V13.Flow.gauss (y-(g.r i z+s)) = g.joint (y-s) i z := by
    rw [hq.nodes,hq.nodes,Family.joint,show y-(g.r i z+s) = y-s-g.r i z by ring]
    rfl
  have hc₀ (i : Fin (m+1)) : Continuous (g.r i) :=
    (trial_cont _ _).fun_sub continuous_const
  have hc (i : Fin (m+1)) : Continuous (g.joint (y-s) i) :=
    (density_cont _ _).fun_mul (gauss_cont.comp (continuous_const.fun_sub (hc₀ i)))
  have hm : V13.FixedPath.mass (mu Reference.classical q.level)
      (basic (q.nodes θ) q.coeff (q.arg θ)) 0 0 y = g.total (y-s) := by
    have h₁ := source_integral (P := q.coeff) (x := q.arg θ) (q.ends θ).1 (q.ends θ).2 hw
      (F := fun v => V13.Flow.gauss (y-v)) (gauss_cont.comp (by fun_prop))
    rw [Family.total]
    refine Eq.trans ?_ (h₁.trans (Finset.sum_congr rfl fun i _ => ?_))
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero]
    refine intervalIntegral.integral_congr fun z _ => ?_
    (ring_nf; field_simp; ring)
    rw [hr,hj]
  have hn : V13.FixedPath.avg (mu Reference.classical q.level)
      (basic (q.nodes θ) q.coeff (q.arg θ)) 0 (V13.FixedPath.factor y 0 0) =
      g.moment (y-s)+s*g.total (y-s) := by
    have h₁ := source_integral (P := q.coeff) (x := q.arg θ) (q.ends θ).1 (q.ends θ).2 hw
      (F := fun v => v*V13.Flow.gauss (y-v)) (continuous_id.fun_mul (gauss_cont.comp (by fun_prop)))
    have h₂ : ∫ u, basic (q.nodes θ) q.coeff (q.arg θ) u*
        V13.Flow.gauss (y-basic (q.nodes θ) q.coeff (q.arg θ) u) ∂mu Reference.classical q.level =
        V13.FixedPath.avg (mu Reference.classical q.level)
          (basic (q.nodes θ) q.coeff (q.arg θ)) 0 (V13.FixedPath.factor y 0 0) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [V13.FixedPath.factor,V13.FixedPath.bell,V13.FixedPath.atTime,
        V13.FixedPath.position,zero_mul,add_zero,sub_zero]
    rw [←h₂,h₁,Family.moment,Family.total,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold V13.FixedPath.referenceW
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      (((hc i).fun_mul (hc₀ i)).intervalIntegrable _ _)
      ((continuous_const.fun_mul (hc i)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    try simp only
    rw [hr,←hj]
    ring
  have ht : g.total (y-s) ≠ 0 := by
    have h₁ := h.total_ne (hi.real_region hx (y-s))
    rw [t.total_real] at h₁
    exact fun h₂ => h₁ (by rw [←hg,h₂,Complex.ofReal_zero])
  change V13.FixedPath.post _ _ 0 0 y = _
  rw [V13.FixedPath.post,hm,hn,Family.fit,add_div,mul_div_assoc,div_self ht,mul_one]

theorem policy (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1))
    (z : ℝ) : u (q.nodes θ) q.coeff (q.arg θ) i
      (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
        (t.family (X θ)).r i z+(t.family (X θ)).shift := by
  rw [u,unit_arg (hq.width h hx i),hq.coeff,hq.arg,Family.r,sub_add_cancel]
  rfl

theorem slope (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    q.slope θ i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
      givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc)
        (t.cuts i.succ) (t.cells i) z := by
  change V13.Flow.rowSlope 0.04 (q.fit θ) _ (u (q.nodes θ) q.coeff (q.arg θ) i _) = _
  rw [slope_shift (hq.fit hi hx),hq.policy h (hi.mem hx),add_sub_cancel_right,hq.nodes,hq.nodes]
  rfl

theorem price (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    V13.Flow.rowPrice 0.04 (q.fit θ) (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z)
      (u (q.nodes θ) q.coeff (q.arg θ) i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z)) =
      (t.family (X θ)).cutCost (t.family (X θ)).fit i z := by
  rw [price_shift (hq.fit hi hx),hq.policy h (hi.mem hx),add_sub_cancel_right,hq.nodes,hq.nodes]
  rfl

theorem speed (hq : Match q t X) (j : Fin (m+2)) :
    q.speed θ j = cutVel (X θ) t.rate (t.cuts j) := by
  have h₁ : (fun θ => q.nodes θ j) = fun θ => cutPos (X θ) (t.cuts j) :=
    funext fun θ => hq.nodes θ j
  rw [Force.Family.speed,h₁]
  have h₂ := (cut_deriv (t.cuts j) (X θ)).comp θ (hq.rate θ)
  rw [cut_rate] at h₂
  exact h₂.deriv

/-- The trajectory of the policy at a fixed source point. -/
theorem ell (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1)) (z : ℝ) :
    q.ell i θ (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
      physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i) := by
  have hw := hq.width h hx i
  set v := blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z with hv
  let c : ℂ → ℂ := fun w => dotC (fun k => T k w) 0 (t.cuts i.castSucc)
  let e : ℂ → ℂ := fun w => dotC (fun k => T k w) 0 (t.cuts i.succ)
  let c' : ℂ := dotC (fun k => D k (X θ)) 0 (t.cuts i.castSucc)
  let e' : ℂ := dotC (fun k => D k (X θ)) 0 (t.cuts i.succ)
  let Z : ℂ → ℂ := fun w => 2*((v:ℂ)-c w)/(e w-c w)-1
  have hcr (w : ℝ) : c w = (cutPos w (t.cuts i.castSucc):ℂ) := dot_real w 0 _
  have her (w : ℝ) : e w = (cutPos w (t.cuts i.succ):ℂ) := dot_real w 0 _
  have hc : HasDerivAt c c' (X θ) := by
    have h₁ := dot_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) 0 (t.cuts i.castSucc)
    rwa [one_mul] at h₁
  have he : HasDerivAt e e' (X θ) := by
    have h₁ := dot_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) 0 (t.cuts i.succ)
    rwa [one_mul] at h₁
  have hn : e (X θ)-c (X θ) ≠ 0 := by
    rw [hcr,her,←Complex.ofReal_sub,←hq.nodes θ,←hq.nodes θ]
    exact_mod_cast (sub_pos.mpr hw).ne'
  have hZ₀ : Z (X θ) = z := by
    have h₁ := unit_arg hw z
    simp only [Z]
    rw [hcr,her,←hq.nodes θ,←hq.nodes θ]
    exact_mod_cast h₁
  have hvc : (v:ℂ) = ((1-z)*c (X θ)+(1+z)*e (X θ))/2 := by
    rw [hcr,her,←hq.nodes θ,←hq.nodes θ,hv,blend]
    push_cast
    rfl
  have hZ : HasDerivAt Z (-((1-z)*c'+(1+z)*e')/(e (X θ)-c (X θ))) (X θ) := by
    have h₁ := ((((hasDerivAt_const ((X θ:ℝ):ℂ) (v:ℂ)).sub hc).const_mul 2).div
      (he.sub hc) hn).sub_const 1
    convert h₁ using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    rw [hvc]
    field_simp
    ring
  have hG := poly_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) hZ 0 (t.cells i)
  rw [hZ₀,one_mul] at hG
  have hR := hG.real_of_complex.comp θ (hq.rate θ)
  have hf : (fun θ' => q.field i θ' v) =ᶠ[𝓝 θ] (fun x : ℝ => (polyC (fun k => T k (x:ℂ))
      (fun k => T k (Z x)) 0 (t.cells i)).re) ∘ X := by
    refine Eventually.of_forall fun θ' => ?_
    have h₁ : Z (X θ') = ((2*(v-q.nodes θ' i.castSucc)/(q.nodes θ' i.succ-q.nodes θ' i.castSucc)-1:ℝ):ℂ) := by
      simp only [Z]
      rw [hcr,her,←hq.nodes θ',←hq.nodes θ']
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [h₁,poly_real,Complex.ofReal_re,Force.Family.field,u,hq.coeff,hq.arg]
    rfl
  rw [Force.Family.ell,(hR.congr_of_eventuallyEq hf).deriv]
  have h₂ : ((physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i):ℝ):ℂ) =
      (polyC (fun k => D k (X θ:ℂ)) (fun k => T k (z:ℂ)) 0 (t.cells i)+
        -((1-z)*c'+(1+z)*e')/(e (X θ)-c (X θ))*
          polyC (fun k => T k (X θ:ℂ)) (fun k => D k (z:ℂ)) 0 (t.cells i))*(t.rate:ℂ) := by
    rw [←t.ell_real i z]
    change (t.rate:ℂ)*polyC (fun k => D k (X θ:ℂ)) (fun k => T k (z:ℂ)) 0 (t.cells i)-
      2*(((1-(z:ℂ))*((t.rate:ℂ)*c')+(1+(z:ℂ))*((t.rate:ℂ)*e'))/2)/(e (X θ)-c (X θ))*
      polyC (fun k => T k (X θ:ℂ)) (fun k => D k (z:ℂ)) 0 (t.cells i) = _
    field_simp
    ring
  have h₃ := congrArg Complex.re h₂
  rw [Complex.ofReal_re,Complex.re_mul_ofReal] at h₃
  exact h₃.symm

/-- The physical first variation is the translated force of the tables. -/
theorem terms (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) :
    q.terms θ = (t.family (X θ)).continuousForce := by
  have hU := hi.mem hx
  have hw := hq.width h hU
  rw [Force.Family.terms,Family.continuousForce,Family.exactMaterial,Family.boundary]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Force.Family.localIntegral,cell_integral (hw i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [hq.slope hi hx,hq.ell h hU]
    change _ = Bernstein.Tables.density (cutPos (X θ) (t.cuts i.castSucc)) (cutPos (X θ) (t.cuts i.succ)) z*
      (2*givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc)
        (t.cuts i.succ) (t.cells i) z*
        physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))
    rw [density_dens,←hq.nodes θ,←hq.nodes θ]
    ring
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ : blend (q.nodes θ k.castSucc.castSucc) (q.nodes θ k.castSucc.succ) 1 =
      q.nodes θ k.succ.castSucc := by
    rw [blend,Fin.succ_castSucc]; ring
  have h₂ : blend (q.nodes θ k.succ.castSucc) (q.nodes θ k.succ.succ) (-1) =
      q.nodes θ k.succ.castSucc := by rw [blend]; ring
  have h₃ := hq.price hi hx k.castSucc 1
  have h₄ := hq.price hi hx k.succ (-1)
  rw [h₁] at h₃
  rw [h₂] at h₄
  have h₅ : q.jump θ k = (t.family (X θ)).jump (t.family (X θ)).fit k := by
    rw [Family.jump,←h₃,←h₄]
    rfl
  rw [h₅,hq.speed,hq.nodes,dens_classical]
  change _ = Bernstein.Arithmetic.normal (cutPos (X θ) (t.cuts k.succ.castSucc)/5)/5*
    (cutVel (X θ) t.rate (t.cuts k.succ.castSucc)*
      (t.family (X θ)).jump (t.family (X θ)).fit k)
  ring

end Match

/-! ### The two families -/

theorem arcX_rate (θ : ℝ) : HasDerivAt arcX (2/pin) θ := by
  have h := (((hasDerivAt_id θ).const_mul 2).div_const pin).sub_const 1
  rw [mul_one] at h
  exact h
theorem wideX_rate (θ : ℝ) : HasDerivAt wideX 6.25 θ := by
  have h := ((hasDerivAt_id θ).sub_const pin).div_const 0.16
  refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
  norm_num

/-- `model.terms = continuousForce` for the arc: use with `Arc.Endpoint.Right.model`. -/
theorem arc_terms {q : Force.Family 11} (h₁ : q.nodes = short) (h₂ : q.coeff = Outer.Arc.cells)
    (h₃ : q.arg = Outer.Arc.argument) {θ : ℝ} (hθ : |arcX θ| < 1.05) :
    q.terms θ = (arcFamily (arcX θ)).continuousForce := by
  have hq : Match q arcTrial arcX := by
    refine ⟨fun θ j => ?_,h₂,h₃,arcX_rate⟩
    rw [h₁]
    rfl
  rw [←arc_family]
  exact hq.terms arc_inner hθ

/-- The same for the wide family. -/
theorem wide_terms {q : Force.Family 12} (h₁ : q.nodes = Outer.Debit.Moving.Trial.wide) (h₂ : q.coeff = Outer.Wide13.cells)
    (h₃ : q.arg = Outer.Wide13.argument) {θ : ℝ} (hθ : |wideX θ| < 1.13) :
    q.terms θ = (wideFamily (wideX θ)).continuousForce := by
  have hq : Match q wideTrial wideX := by
    refine ⟨fun θ j => ?_,h₂,h₃,wideX_rate⟩
    rw [h₁]
    rfl
  rw [←wide_family]
  exact hq.terms wide_inner hθ

end Wits.Gaussian.V14.Interpolation.Extension
end
end
