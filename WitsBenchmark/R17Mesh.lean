/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.TblMesh_T_M
public import WitsBenchmark.E17RiskTail

public import WitsBenchmark.E17RiskCol_T
public import WitsBenchmark.R17Calc




/- Source module: R17Wave -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 1: the trapezoidal rule with an arbitrary origin for a
function that is analytic and bounded in a strip, against the standard normal density. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open V13.Discrete V14.MapTable
open Complex (I)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Standard normal density. -/
def nd (x : ℝ) : ℝ := (√(2*Real.pi))⁻¹*Real.exp (-(x^2/2))
def ndC (z : ℂ) : ℂ := ((√(2*Real.pi))⁻¹:ℝ)*Complex.exp (-(z^2/2))

theorem nd_pos (x : ℝ) : 0 < nd x := by unfold nd;have := Real.pi_pos;positivity
theorem nd_pdf : nd = gaussianPDFReal 0 1 := by
  funext x
  unfold nd gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  congr 2
  ring
theorem nd_cont : Continuous nd := by unfold nd;fun_prop

theorem ndC_norm (x t : ℝ) : ‖ndC (x+t*I)‖ = Real.exp (t^2/2)*nd x := by
  have hp : 0 ≤ (√(2*Real.pi))⁻¹ := by positivity
  unfold ndC nd
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,Complex.norm_exp]
  have : (-(((x:ℂ)+t*I)^2/2)).re = -(x^2/2)+t^2/2 := by
    have e : -(((x:ℂ)+t*I)^2/2) = ((-(x^2/2)+t^2/2:ℝ):ℂ)+((-(x*t):ℝ):ℂ)*I := by
      push_cast
      linear_combination (-(t:ℂ)^2/2)*Complex.I_sq
    rw [e]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]
  rw [this,Real.exp_add]
  ring

theorem ndC_real (x : ℝ) : ndC x = (nd x:ℂ) := by unfold ndC nd;push_cast;rfl
theorem ndC_an (z : ℂ) : AnalyticAt ℂ ndC z := by
  have : Differentiable ℂ ndC := by unfold ndC;fun_prop
  exact this.analyticAt z

variable {F : ℂ → ℂ} {f g : ℝ → ℝ} {a h x₀ B D : ℝ}

/-- `f` extends to the strip of half width `a` with the bound `g`. -/
structure Wave (a : ℝ) (F : ℂ → ℂ) (f g : ℝ → ℝ) : Prop where
  an : ∀ x t : ℝ, |t| ≤ a → AnalyticAt ℂ F (x+t*I)
  le : ∀ x t : ℝ, |t| ≤ a → ‖F (x+t*I)‖ ≤ g x
  re : ∀ x : ℝ, F x = (f x:ℂ)

theorem Wave.nonneg (w : Wave a F f g) (ha : 0 ≤ a) (x : ℝ) : 0 ≤ g x :=
  (norm_nonneg _).trans (w.le x 0 (by rwa [abs_zero]))
theorem Wave.abs (w : Wave a F f g) (ha : 0 ≤ a) (x : ℝ) : |f x| ≤ g x := by
  have := w.le x 0 (by rwa [abs_zero])
  rwa [Complex.ofReal_zero,zero_mul,add_zero,w.re,Complex.norm_real] at this
theorem Wave.cont (w : Wave a F f g) (ha : 0 ≤ a) : Continuous f := by
  have h : Continuous (fun x : ℝ => (f x:ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have k : AnalyticAt ℂ F x := by simpa using w.an x 0 (by rwa [abs_zero])
    have := k.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto
    simpa only [Function.comp_def,w.re] using! this
  simpa using! Complex.continuous_re.comp h

theorem quad_shift (x x₀ : ℝ) : (x+x₀)^2/8-(x+x₀)^2/2 ≤ 3/4*x₀^2-x^2/4 := by
  nlinarith only [sq_nonneg (x+3*x₀)]

theorem wave_int (w : Wave a F f g) (ha : 0 ≤ a) (hc : Continuous g) (hd : ∀ x, g x ≤ D*Real.exp (x^2/8)) :
    Integrable (fun x => g x*nd x) := by
  have d₀ : 0 ≤ D := by
    have := (w.nonneg ha 0).trans (hd 0)
    norm_num at this
    exact this
  have hi : Integrable (fun x : ℝ => D*(√(2*Real.pi))⁻¹*Real.exp (-(3/8)*x^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hi.mono' (hc.mul nd_cont).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (w.nonneg ha x) (nd_pos x).le)]
  refine (mul_le_mul_of_nonneg_right (hd x) (nd_pos x).le).trans (le_of_eq ?_)
  unfold nd
  rw [show -(3/8)*x^2 = x^2/8+-(x^2/2) by ring,Real.exp_add]
  ring

/-- The mesh error, with the strip bound. -/
theorem wave_mesh (w : Wave a F f g) (ha : 0 < a) (ha' : a ≤ 1) (hh : 0 < h) (hc : Continuous g)
    (hd : ∀ x, g x ≤ D*Real.exp (x^2/8)) (hB : ∫ x, g x*nd x ≤ B) (B₀ : 0 < B) (x₀ : ℝ) :
    Summable (fun n : ℤ => f (n*h+x₀)*nd (n*h+x₀)) ∧
    |h*(∑' n : ℤ, f (n*h+x₀)*nd (n*h+x₀))-∫ x, f x*nd x| ≤
      2*(Real.exp (a^2/2)*B)/(Real.exp (2*Real.pi*a/h)-1) := by
  have hi := wave_int w ha.le hc hd
  have d₀ : 0 ≤ D := by
    have := (w.nonneg ha.le 0).trans (hd 0)
    norm_num at this
    exact this
  let G : ℂ → ℂ := fun z => F (z+x₀)*ndC (z+x₀)
  have shift (x t : ℝ) : (x:ℂ)+t*I+x₀ = ((x+x₀:ℝ):ℂ)+t*I := by push_cast;ring
  have nt (t : ℝ) (ht : |t| ≤ a) : Real.exp (t^2/2) ≤ Real.exp (a^2/2) :=
    Real.exp_le_exp.mpr (by have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2;linarith only [this])
  have hn (x t : ℝ) (ht : |t| ≤ a) : ‖G (x+t*I)‖ ≤ Real.exp (a^2/2)*(g (x+x₀)*nd (x+x₀)) := by
    change ‖F ((x:ℂ)+t*I+x₀)*ndC ((x:ℂ)+t*I+x₀)‖ ≤ _
    rw [shift,norm_mul,ndC_norm]
    have h₁ := mul_le_mul (w.le (x+x₀) t ht) (mul_le_mul_of_nonneg_right (nt t ht) (nd_pos (x+x₀)).le)
      (mul_nonneg (Real.exp_pos _).le (nd_pos _).le) (w.nonneg ha.le _)
    exact h₁.trans (le_of_eq (by ring))
  have an (x t : ℝ) (ht : |t| ≤ a) : AnalyticAt ℂ G (x+t*I) := by
    have e : AnalyticAt ℂ (fun z : ℂ => z+x₀) (x+t*I) := by fun_prop
    have h₁ : AnalyticAt ℂ F ((fun z : ℂ => z+x₀) (x+t*I)) := by
      change AnalyticAt ℂ F ((x:ℂ)+t*I+x₀)
      rw [shift]
      exact w.an _ t ht
    exact (AnalyticAt.comp (g:=F) (f:=fun z : ℂ => z+x₀) (x:=(x:ℂ)+t*I) h₁ e).mul
      (AnalyticAt.comp (g:=ndC) (f:=fun z : ℂ => z+x₀) (x:=(x:ℂ)+t*I) (ndC_an _) e)
  have ea : 1/(1/a) = a := one_div_one_div a
  have band : Band G (1/a) (Real.exp (a^2/2)*B) (Real.exp (a^2/2)*(D*(√(2*Real.pi))⁻¹*Real.exp (3/4*x₀^2))+1) := by
    refine ⟨by rw [le_div_iff₀ ha];linarith only [ha'],by positivity,by positivity,?_,?_,?_⟩
    · intro x t ht
      rw [ea] at ht
      exact an x t ht
    · intro x t ht
      rw [ea] at ht
      refine (hn x t ht).trans ?_
      have h₁ : g (x+x₀)*nd (x+x₀) ≤ D*(√(2*Real.pi))⁻¹*Real.exp (3/4*x₀^2)*Real.exp (-(x^2/4)) := by
        refine (mul_le_mul_of_nonneg_right (hd _) (nd_pos _).le).trans ?_
        have h₂ : Real.exp ((x+x₀)^2/8)*Real.exp (-((x+x₀)^2/2)) ≤ Real.exp (3/4*x₀^2)*Real.exp (-(x^2/4)) := by
          rw [←Real.exp_add,←Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [quad_shift x x₀])
        have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D*(√(2*Real.pi))⁻¹)
        refine le_trans (le_of_eq ?_) (h₃.trans (le_of_eq ?_))
        · unfold nd;ring
        ring
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (a^2/2)).le
      have h₃ := Real.exp_pos (-(x^2/4))
      linarith only [h₂,h₃]
    intro t ht
    rw [ea] at ht
    have hs : Integrable (fun x : ℝ => Real.exp (a^2/2)*(g (x+x₀)*nd (x+x₀))) :=
      (hi.comp_add_right x₀).const_mul _
    have hG : Continuous (fun x : ℝ => G (x+t*I)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (an x t ht).continuousAt.tendsto.comp
        (show ContinuousAt (fun x : ℝ => (x:ℂ)+t*I) x by fun_prop).tendsto
    have h₁ := hs.mono' hG.aestronglyMeasurable (.of_forall fun x => hn x t ht)
    refine ⟨h₁,(integral_mono h₁.norm hs fun x => hn x t ht).trans ?_⟩
    rw [integral_const_mul,integral_add_right_eq_self (fun x => g x*nd x) x₀]
    exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  have hr (x : ℝ) : G x = ((f (x+x₀)*nd (x+x₀):ℝ):ℂ) := by
    change F ((x:ℂ)+x₀)*ndC ((x:ℂ)+x₀) = _
    rw [←Complex.ofReal_add,w.re,ndC_real,Complex.ofReal_mul]
  obtain ⟨k₁,k₂⟩ := free_mesh band (inv_pos.mpr hh) (f:=fun x => f (x+x₀)*nd (x+x₀)) hr
  have e₁ (n : ℤ) : (n:ℝ)/h⁻¹ = n*h := div_inv_eq_mul _ _
  simp only [mesh,e₁,inv_inv] at k₁ k₂
  rw [integral_add_right_eq_self (fun x => f x*nd x) x₀] at k₂
  refine ⟨k₁,k₂.trans (le_of_eq ?_)⟩
  unfold leak
  have : 2*Real.pi*h⁻¹/(1/a) = 2*Real.pi*a/h := by field_simp
  rw [this]

/-! ### Closure -/
variable {F₁ F₂ : ℂ → ℂ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
theorem Wave.add (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) :
    Wave a (fun z => F₁ z+F₂ z) (fun x => f₁ x+f₂ x) (fun x => g₁ x+g₂ x) :=
  ⟨fun x t h => (u.an x t h).add (v.an x t h),
   fun x t h => (norm_add_le _ _).trans (add_le_add (u.le x t h) (v.le x t h)),
   fun x => by simp only [u.re,v.re,Complex.ofReal_add]⟩
theorem Wave.sub (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) :
    Wave a (fun z => F₁ z-F₂ z) (fun x => f₁ x-f₂ x) (fun x => g₁ x+g₂ x) :=
  ⟨fun x t h => (u.an x t h).sub (v.an x t h),
   fun x t h => (norm_sub_le _ _).trans (add_le_add (u.le x t h) (v.le x t h)),
   fun x => by simp only [u.re,v.re,Complex.ofReal_sub]⟩
theorem Wave.mul (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) (ha : 0 ≤ a) :
    Wave a (fun z => F₁ z*F₂ z) (fun x => f₁ x*f₂ x) (fun x => g₁ x*g₂ x) :=
  ⟨fun x t h => (u.an x t h).mul (v.an x t h),
   fun x t h => by
    rw [norm_mul]
    exact mul_le_mul (u.le x t h) (v.le x t h) (norm_nonneg _) (u.nonneg ha x),
   fun x => by simp only [u.re,v.re,Complex.ofReal_mul]⟩
theorem Wave.const (a c : ℝ) : Wave a (fun _ => (c:ℂ)) (fun _ => c) (fun _ => |c|) :=
  ⟨fun _ _ _ => analyticAt_const,fun _ _ _ => by rw [Complex.norm_real];rfl,fun _ => rfl⟩
theorem Wave.expo (a c : ℝ) : Wave a (fun z => Complex.exp (c*z)) (fun x => Real.exp (c*x)) (fun x => Real.exp (c*x)) := by
  refine ⟨fun x t _ => ?_,fun x t _ => ?_,fun x => ?_⟩
  · have : Differentiable ℂ (fun z : ℂ => Complex.exp (c*z)) := by fun_prop
    exact this.analyticAt _
  · rw [Complex.norm_exp]
    refine le_of_eq ?_
    congr 1
    simp
  push_cast
  rfl
theorem Wave.lin (a : ℝ) : Wave a (fun z => z) (fun x => x) (fun x => |x|+a) := by
  refine ⟨fun x t _ => analyticAt_id,fun x t h => ?_,fun x => rfl⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  exact add_le_add le_rfl h
theorem Wave.mono (u : Wave a F₁ f₁ g₁) (h : ∀ x, g₁ x ≤ g₂ x) : Wave a F₁ f₁ g₂ :=
  ⟨u.an,fun x t k => (u.le x t k).trans (h x),u.re⟩

/-! ### The logistic function in a strip -/
/-- `1/(1+e^{-t})`. -/
def sig (t : ℝ) : ℝ := (1+Real.exp (-t))⁻¹
theorem sig_pos (t : ℝ) : 0 < sig t := inv_pos.mpr (by positivity)
theorem sig_lt (t : ℝ) : sig t < 1 := inv_lt_one_of_one_lt₀ (by have := Real.exp_pos (-t);linarith only [this])
theorem sig_neg (t : ℝ) : sig (-t) = 1-sig t := by
  unfold sig
  have h := Real.exp_pos t
  rw [neg_neg,Real.exp_neg]
  field_simp
  (try ring)

/-- For an angle up to `5*π/6` the modulus of `1+e^{-z}` is at least `1/2`. -/
theorem den_low {s w : ℝ} (h : |w| ≤ 5*Real.pi/6) : 1/4 ≤ Complex.normSq (1+Complex.exp (((-s:ℝ):ℂ)+((-w:ℝ):ℂ)*I)) := by
  have hc : -(√3/2) ≤ Real.cos w := by
    have h₁ : Real.cos (5*Real.pi/6) = -(√3/2) := by
      rw [show 5*Real.pi/6 = Real.pi-Real.pi/6 by ring,Real.cos_pi_sub,Real.cos_pi_div_six]
    rw [←h₁,←Real.cos_abs w]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) h
  have hp := Real.exp_pos (-s)
  have e : (1:ℂ)+Complex.exp (((-s:ℝ):ℂ)+((-w:ℝ):ℂ)*I) =
      ((1+Real.exp (-s)*Real.cos w:ℝ):ℂ)+((-(Real.exp (-s)*Real.sin w):ℝ):ℂ)*I := by
    rw [Complex.exp_add,←Complex.ofReal_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
      Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  rw [e,Complex.normSq_add_mul_I]
  have hs := Real.sin_sq_add_cos_sq w
  have : (1+Real.exp (-s)*Real.cos w)^2+(-(Real.exp (-s)*Real.sin w))^2 =
      1+2*Real.exp (-s)*Real.cos w+Real.exp (-s)^2 := by linear_combination (Real.exp (-s))^2*hs
  rw [this]
  have h3 : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [sq_nonneg (Real.exp (-s)-√3/2),mul_le_mul_of_nonneg_left hc hp.le,h3]

/-- The share along the line `b+y*x`. -/
theorem Wave.sigm {y : ℝ} (b : ℝ) (h : a*|y| ≤ 5*Real.pi/6) :
    Wave a (fun z => (1+Complex.exp (-(b+y*z)))⁻¹) (fun x => sig (b+y*x)) (fun _ => 2) := by
  have e (x t : ℝ) : -((b:ℂ)+y*(x+t*I)) = ((-(b+y*x):ℝ):ℂ)+((-(y*t):ℝ):ℂ)*I := by push_cast;ring
  have k (x t : ℝ) (ht : |t| ≤ a) := den_low (s:=b+y*x) (w:=y*t) (by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg y),h])
  refine ⟨fun x t ht => ?_,fun x t ht => ?_,fun x => ?_⟩
  · have k := k x t ht
    have n : (1:ℂ)+Complex.exp (-(b+y*(x+t*I))) ≠ 0 := by
      rw [e]
      intro h₀
      rw [h₀,Complex.normSq_zero] at k
      norm_num at k
    have d : Differentiable ℂ (fun z : ℂ => 1+Complex.exp (-(b+y*z))) := by fun_prop
    exact (d.analyticAt _).inv n
  · have k := k x t ht
    change ‖((1:ℂ)+Complex.exp (-(b+y*(x+t*I))))⁻¹‖ ≤ _
    rw [e,norm_inv]
    have : 1/2 ≤ ‖(1:ℂ)+Complex.exp (((-(b+y*x):ℝ):ℂ)+((-(y*t):ℝ):ℂ)*I)‖ := by
      rw [Complex.norm_def]
      apply Real.le_sqrt_of_sq_le
      norm_num
      norm_num at k
      linarith only [k]
    calc _ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by positivity) this
      _ = _ := by norm_num
  unfold sig
  push_cast
  rfl

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Sig -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 3: the monomials `σ^i (1-σ)^j` of the logistic
function, and tables whose chords bound them from above or from below. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
variable {f f' f'' : ℝ → ℝ} {a h C u t s p q : ℝ} {i j : ℕ}

/-! ### Chords -/
theorem chord_up (h₀ : 0 ≤ h) (d₁ : ∀ x, HasDerivAt f (f' x) x) (d₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a (a+h), -C ≤ f'' x) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    f (a+u*h) ≤ (1-u)*f a+u*f (a+h)+C*(u*(1-u))*h^2/2 := by
  let g := fun x : ℝ => f x+C*x^2/2
  have fd (x : ℝ) : HasDerivAt g (f' x+C*x) x := by
    have h₂ := (d₁ x).fun_add (((hasDerivAt_pow 2 x).const_mul C).div_const 2)
    refine HasDerivAt.congr_deriv h₂ ?_
    push_cast
    ring
  have gd (x : ℝ) : HasDerivAt (fun x => f' x+C*x) (f'' x+C) x := by
    have h₂ := (d₂ x).fun_add ((hasDerivAt_id' x).const_mul C)
    refine HasDerivAt.congr_deriv h₂ ?_
    ring
  have hc : ConvexOn ℝ (Icc a (a+h)) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).differentiableAt.differentiableWithinAt)
    have e : deriv g = fun x => f' x+C*x := funext fun x => (fd x).deriv
    rw [e]
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _).interior
      (fun x _ => (gd x).continuousAt.continuousWithinAt)
      (fun x _ => (gd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(gd x).deriv]
    linarith only [hC x (interior_subset (interior_subset hx))]
  have k := hc.2 (left_mem_Icc.mpr (by linarith only [h₀])) (right_mem_Icc.mpr (by linarith only [h₀]))
    (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul,g] at k
  rw [show (1-u)*a+u*(a+h) = a+u*h by ring] at k
  linarith only [k]

theorem chord_dn (h₀ : 0 ≤ h) (d₁ : ∀ x, HasDerivAt f (f' x) x) (d₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a (a+h), f'' x ≤ C) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*f a+u*f (a+h)-C*(u*(1-u))*h^2/2 ≤ f (a+u*h) := by
  have := chord_up (f:=fun x => -f x) (f':=fun x => -f' x) (f'':=fun x => -f'' x) (C:=C) h₀
    (fun x => (d₁ x).fun_neg) (fun x => (d₂ x).fun_neg) (fun x hx => neg_le_neg (hC x hx)) u₀ u₁
  linarith only [this]

theorem quarter (u : ℝ) : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]

/-! ### The monomials -/
def mono (i j : ℕ) (t : ℝ) : ℝ := sig t^i*(1-sig t)^j
def slope (i j : ℕ) (t : ℝ) : ℝ := i*(1-sig t)-j*sig t

theorem sig_co (t : ℝ) : 0 < 1-sig t := sub_pos.mpr (sig_lt t)
theorem mono_pos (i j : ℕ) (t : ℝ) : 0 < mono i j t := mul_pos (pow_pos (sig_pos t) _) (pow_pos (sig_co t) _)
theorem mono_neg (i j : ℕ) (t : ℝ) : mono i j (-t) = mono j i t := by unfold mono;rw [sig_neg];ring_nf

theorem sig_deriv (t : ℝ) : HasDerivAt sig (sig t*(1-sig t)) t := by
  have p : (1+Real.exp (-t)) ≠ 0 := by positivity
  have h := (((hasDerivAt_neg t).exp).const_add 1).fun_inv p
  refine HasDerivAt.congr_deriv h ?_
  unfold sig
  field_simp
  (try ring)
theorem sig_mono : Monotone sig := monotone_of_deriv_nonneg (fun t => (sig_deriv t).differentiableAt) fun t => by
  rw [(sig_deriv t).deriv];exact (mul_pos (sig_pos t) (sig_co t)).le

theorem mono_deriv (i j : ℕ) (t : ℝ) : HasDerivAt (mono i j) (mono i j t*slope i j t) t := by
  have h₁ := (sig_deriv t).fun_pow i
  have h₂ := ((sig_deriv t).const_sub 1).fun_pow j
  refine HasDerivAt.congr_deriv (h₁.fun_mul h₂) ?_
  unfold mono slope
  rcases i with _|i <;> rcases j with _|j <;> simp only [Nat.cast_zero,Nat.cast_succ,pow_zero,pow_succ,Nat.add_sub_cancel] <;> ring
theorem mono_deriv2 (i j : ℕ) (t : ℝ) : HasDerivAt (fun t => mono i j t*slope i j t)
    (mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t)))) t := by
  have h := (sig_deriv t)
  have h₂ : HasDerivAt (slope i j) (-((i+j)*(sig t*(1-sig t)))) t := by
    refine HasDerivAt.congr_deriv (((h.const_sub 1).const_mul (i:ℝ)).fun_sub (h.const_mul (j:ℝ))) ?_
    ring
  refine HasDerivAt.congr_deriv ((mono_deriv i j t).fun_mul h₂) ?_
  ring

/-! ### Certified values -/
def S64 : ℕ := 18446744073709551616
def V164 : ℕ := 23384026197294446691258957323460528314494920687616
theorem S64_eq : (S64:ℝ) = 2^64 := by unfold S64;norm_num
theorem V164_eq : (V164:ℝ) = 2^164 := by unfold V164;norm_num

/-- `exp (-n/10)` in units of `2^-100`: one packed table, certified by forty squarings. -/
def atE (T n : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 104 n)) 20282409603651670423947251286015
def tryE (T n : ℕ) : Bool := also (Nat.ble (exHi 0 n 10) (Nat.shiftLeft (atE T n) 60))
  (Nat.ble (Nat.shiftLeft (atE T n) 60) (Nat.add (exLo 0 n 10) 1208925819614629174706176))
def EOK (T : ℕ) : Prop := ∀ n : ℕ, n < 1002 → Real.exp (-((n:ℝ)/10))*2^100 ≤ atE T n ∧ (atE T n:ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100+2^20

theorem tryE_ok {T n : ℕ} (hn : n ≤ 10000) (h : tryE T n = true) :
    Real.exp (-((n:ℝ)/10))*2^100 ≤ atE T n ∧ (atE T n:ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100+2^20 := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have a₁ := exHi_ok (a:=0) (b:=n) (q:=10) (by norm_num) (by omega)
  have a₂ := exLo_ok (a:=0) (b:=n) (q:=10) (by norm_num) (by omega)
  have k₁ : ((exHi 0 n 10:ℕ):ℝ) ≤ ((atE T n).shiftLeft 60:ℕ) := by exact_mod_cast le_of_ble h₁
  have k₂ : (((atE T n).shiftLeft 60:ℕ):ℝ) ≤ ((exLo 0 n 10+1208925819614629174706176:ℕ):ℝ) := by exact_mod_cast le_of_ble h₂
  rw [shl_eq] at k₁ k₂
  push_cast at a₁ a₂ k₂
  rw [show ((0:ℝ)-n)/10 = -(n/10) by ring] at a₁ a₂
  have p : (0:ℝ) < 2^60 := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ p
    linarith only [a₁,k₁]
  refine le_of_mul_le_mul_right ?_ p
  linarith only [a₂,k₂]

/-- `σ (n/10)` in units of `2^-64`. -/
def pHi (T n : ℕ) : ℕ := Nat.succ (Nat.div V164 (Nat.add S100 (Nat.sub (atE T n) 1048576)))
def pLo (T n : ℕ) : ℕ := Nat.div V164 (Nat.add S100 (atE T n))
theorem S100_pos (x : ℕ) : 0 < Nat.add S100 x := Nat.add_pos_left S_pos x

theorem pHi_ok {T n : ℕ} (hT : EOK T) (hn : n < 1002) : sig ((n:ℝ)/10)*2^64 ≤ pHi T n := by
  have h := (hT n hn).2
  have h₁ := div_hi V164 (S100_pos (Nat.sub (atE T n) 1048576))
  have h₂ : ((Nat.sub (atE T n) 1048576:ℕ):ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100 := by
    rcases le_total (atE T n) 1048576 with k|k
    · rw [show Nat.sub (atE T n) 1048576 = 0 from Nat.sub_eq_zero_of_le k,Nat.cast_zero];positivity
    rw [show Nat.sub (atE T n) 1048576 = atE T n-1048576 from rfl,Nat.cast_sub k]
    push_cast
    linarith only [h]
  unfold pHi
  generalize Nat.sub (atE T n) 1048576 = w at h₁ h₂ ⊢
  rw [Nat.cast_succ]
  refine le_trans ?_ h₁
  rw [V164_eq,Nat.add_eq,Nat.cast_add,S100_eq]
  unfold sig
  have p := Real.exp_pos (-((n:ℝ)/10))
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h₂]
theorem pLo_ok {T n : ℕ} (hT : EOK T) (hn : n < 1002) : (pLo T n:ℝ) ≤ sig ((n:ℝ)/10)*2^64 := by
  have h := (hT n hn).1
  unfold pLo
  refine (div_lo _ _).trans ?_
  rw [V164_eq,Nat.add_eq,Nat.cast_add,S100_eq]
  unfold sig
  have p := Real.exp_pos (-((n:ℝ)/10))
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

/-! ### One cell of a table -/
/-- Enclosure of the logistic function on a cell: `P₀ ≤ σ ≤ P₁`, `Q₁ ≤ 1-σ ≤ Q₀`, in units of `2^-64`. -/
structure Enc (P₀ P₁ Q₀ Q₁ : ℕ) (a b : ℝ) : Prop where
  p₀ : ∀ t ∈ Icc a b, (P₀:ℝ) ≤ sig t*2^64
  p₁ : ∀ t ∈ Icc a b, sig t*2^64 ≤ P₁
  q₀ : ∀ t ∈ Icc a b, (1-sig t)*2^64 ≤ Q₀
  q₁ : ∀ t ∈ Icc a b, (Q₁:ℝ) ≤ (1-sig t)*2^64
theorem Enc.swap {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) : Enc Q₁ Q₀ P₁ P₀ (-b) (-a) := by
  have k (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  constructor <;> intro t ht <;> [have := h.q₁ _ (k t ht);have := h.q₀ _ (k t ht);have := h.p₁ _ (k t ht);have := h.p₀ _ (k t ht)] <;>
    rw [sig_neg] at this <;> linarith only [this]

/-- Upper bound of the monomial, scale `2^(64(i+j))`. -/
def pw (i j P Q : ℕ) : ℕ := Nat.mul (Nat.pow P i) (Nat.pow Q j)
theorem pw_cast (i j P Q : ℕ) : (pw i j P Q:ℝ) = (P:ℝ)^i*(Q:ℝ)^j := by
  rw [pw,show Nat.mul (Nat.pow P i) (Nat.pow Q j) = P^i*Q^j from rfl];push_cast;rfl
theorem pw_hi {P Q : ℕ} (hp : sig t*2^64 ≤ P) (hq : (1-sig t)*2^64 ≤ Q) : mono i j t*(2^64)^(i+j) ≤ pw i j P Q := by
  rw [pw_cast,mono,pow_add]
  have h₁ := pow_le_pow_left₀ (mul_nonneg (sig_pos t).le (by positivity)) hp i
  have h₂ := pow_le_pow_left₀ (mul_nonneg (sig_co t).le (by positivity)) hq j
  calc _ = (sig t*2^64)^i*((1-sig t)*2^64)^j := by rw [mul_pow,mul_pow];ring
    _ ≤ _ := mul_le_mul h₁ h₂ (pow_nonneg (mul_nonneg (sig_co t).le (by positivity)) _) (by positivity)
theorem pw_lo {P Q : ℕ} (hp : (P:ℝ) ≤ sig t*2^64) (hq : (Q:ℝ) ≤ (1-sig t)*2^64) : (pw i j P Q:ℝ) ≤ mono i j t*(2^64)^(i+j) := by
  rw [pw_cast,mono,pow_add]
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg P) hp i
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg Q) hq j
  calc _ ≤ (sig t*2^64)^i*((1-sig t)*2^64)^j := mul_le_mul h₁ h₂ (by positivity) (pow_nonneg (mul_nonneg (sig_pos t).le (by positivity)) _)
    _ = _ := by rw [mul_pow,mul_pow];ring

/-- Lower bound of `|slope|`, upper bound of `|slope|`. -/
def sLo (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mul i Q₁) (Nat.mul j P₁)) (Nat.sub (Nat.mul j P₀) (Nat.mul i Q₀))
def sHi (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mul i Q₀) (Nat.mul j P₀)) (Nat.sub (Nat.mul j P₁) (Nat.mul i Q₁))

theorem sLo_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    (sLo i j P₀ P₁ Q₀ Q₁:ℝ) ≤ |slope i j t| *2^64 := by
  have h₁ := h.p₀ t ht
  have h₂ := h.p₁ t ht
  have h₃ := h.q₀ t ht
  have h₄ := h.q₁ t ht
  have i₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have p : (0:ℝ) < 2^64 := by positivity
  have e : slope i j t*2^64 = i*((1-sig t)*2^64)-j*(sig t*2^64) := by unfold slope;ring
  change ((i*Q₁-j*P₁+(j*P₀-i*Q₀):ℕ):ℝ) ≤ _
  have m₁ := mul_le_mul_of_nonneg_left h₁ j₀
  have m₂ := mul_le_mul_of_nonneg_left h₂ j₀
  have m₃ := mul_le_mul_of_nonneg_left h₃ i₀
  have m₄ := mul_le_mul_of_nonneg_left h₄ i₀
  rcases le_total (i*Q₁) (j*P₁) with k₁|k₁ <;> rcases le_total (j*P₀) (i*Q₀) with k₂|k₂
  · rw [Nat.sub_eq_zero_of_le k₁,Nat.sub_eq_zero_of_le k₂];push_cast;positivity
  · rw [Nat.sub_eq_zero_of_le k₁,zero_add,Nat.cast_sub k₂]
    push_cast
    have := mul_le_mul_of_nonneg_right (neg_le_abs (slope i j t)) p.le
    linarith only [this,e,m₁,m₃]
  · rw [Nat.sub_eq_zero_of_le k₂,add_zero,Nat.cast_sub k₁]
    push_cast
    have := mul_le_mul_of_nonneg_right (le_abs_self (slope i j t)) p.le
    linarith only [this,e,m₂,m₄]
  have c₁ : (j*P₁:ℝ) ≤ i*Q₁ := by exact_mod_cast k₁
  have c₂ : (i*Q₀:ℝ) ≤ j*P₀ := by exact_mod_cast k₂
  rw [Nat.cast_add,Nat.cast_sub k₁,Nat.cast_sub k₂]
  push_cast
  have := mul_nonneg (abs_nonneg (slope i j t)) p.le
  linarith only [this,m₁,m₂,m₃,m₄,c₁,c₂]
theorem sHi_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    |slope i j t| *2^64 ≤ sHi i j P₀ P₁ Q₀ Q₁ := by
  have h₁ := h.p₀ t ht
  have h₂ := h.p₁ t ht
  have h₃ := h.q₀ t ht
  have h₄ := h.q₁ t ht
  have i₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have p : (0:ℝ) < 2^64 := by positivity
  have e : slope i j t*2^64 = i*((1-sig t)*2^64)-j*(sig t*2^64) := by unfold slope;ring
  change _ ≤ ((i*Q₀-j*P₀+(j*P₁-i*Q₁):ℕ):ℝ)
  have m₁ := mul_le_mul_of_nonneg_left h₁ j₀
  have m₂ := mul_le_mul_of_nonneg_left h₂ j₀
  have m₃ := mul_le_mul_of_nonneg_left h₃ i₀
  have m₄ := mul_le_mul_of_nonneg_left h₄ i₀
  have s (A B : ℕ) : (A:ℝ)-B ≤ (A-B:ℕ) := by
    rcases le_total A B with k|k
    · rw [Nat.sub_eq_zero_of_le k];have : (A:ℝ) ≤ B := by exact_mod_cast k
      push_cast;linarith only [this]
    rw [Nat.cast_sub k]
  have s₁ := s (i*Q₀) (j*P₀)
  have s₂ := s (j*P₁) (i*Q₁)
  have z₁ : (0:ℝ) ≤ (i*Q₀-j*P₀:ℕ) := Nat.cast_nonneg _
  have z₂ : (0:ℝ) ≤ (j*P₁-i*Q₁:ℕ) := Nat.cast_nonneg _
  push_cast at s₁ s₂ ⊢
  rcases abs_cases (slope i j t) with ⟨k,_⟩|⟨k,_⟩ <;> rw [k]
  · linarith only [e,s₁,z₂,m₁,m₃]
  linarith only [e,s₂,z₁,m₂,m₄]

/-- Bounds of minus and plus the second derivative, scale `2^(64(i+j+2))`. -/
def cUp (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.mul (pw i j P₁ Q₀)
  (Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2))
def cDn (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.mul (pw i j P₁ Q₀)
  (Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)))

theorem sub_real (A B : ℕ) : (A:ℝ)-B ≤ (Nat.sub A B:ℕ) := by
  change (A:ℝ)-B ≤ (A-B:ℕ)
  rcases le_total A B with k|k
  · rw [Nat.sub_eq_zero_of_le k];have : (A:ℝ) ≤ B := by exact_mod_cast k
    push_cast;linarith only [this]
  rw [Nat.cast_sub k]

theorem cUp_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    -(cUp i j P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(i+j+2) ≤ mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t))) := by
  have m := pw_hi (i:=i) (j:=j) (h.p₁ t ht) (h.q₀ t ht)
  have m₀ := (mono_pos i j t).le
  have k := sub_real (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2)
  have z : (0:ℝ) ≤ (Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2):ℕ) := Nat.cast_nonneg _
  have s := pow_le_pow_left₀ (Nat.cast_nonneg _) (sLo_ok (i:=i) (j:=j) h ht) 2
  have r := mul_le_mul (h.p₁ t ht) (h.q₀ t ht) (mul_nonneg (sig_co t).le (by positivity)) (Nat.cast_nonneg _)
  have ij : (0:ℝ) ≤ i+j := by positivity
  have r := mul_le_mul_of_nonneg_left r ij
  rw [mul_pow,sq_abs] at s
  rw [show ((Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀):ℕ):ℝ) = (i+j)*(P₁*Q₀) by
      change (((i+j)*(P₁*Q₀):ℕ):ℝ) = _;push_cast;rfl,
    show ((Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2:ℕ):ℝ) = (sLo i j P₀ P₁ Q₀ Q₁:ℝ)^2 by
      change ((sLo i j P₀ P₁ Q₀ Q₁^2:ℕ):ℝ) = _;push_cast;rfl] at k
  unfold cUp
  rw [Nat.mul_eq,Nat.cast_mul]
  generalize ((Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2):ℕ):ℝ) = Z at k z ⊢
  have key : ((i+j)*(sig t*(1-sig t))-slope i j t^2)*(2^64)^2 ≤ Z := by linarith only [k,s,r]
  have a₁ := mul_le_mul_of_nonneg_left key (mul_nonneg m₀ (by positivity : (0:ℝ) ≤ (2^64)^(i+j)))
  have a₂ := mul_le_mul_of_nonneg_right m z
  rw [neg_div,neg_le,div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ (by positivity),pow_add]
  linarith only [a₁,a₂]
theorem cDn_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t))) ≤ (cDn i j P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(i+j+2) := by
  have m := pw_hi (i:=i) (j:=j) (h.p₁ t ht) (h.q₀ t ht)
  have m₀ := (mono_pos i j t).le
  have k := sub_real (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁))
  have z : (0:ℝ) ≤ (Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)):ℕ) := Nat.cast_nonneg _
  have s := pow_le_pow_left₀ (by positivity) (sHi_ok (i:=i) (j:=j) h ht) 2
  have r := mul_le_mul (h.p₀ t ht) (h.q₁ t ht) (Nat.cast_nonneg _) (mul_nonneg (sig_pos t).le (by positivity))
  have ij : (0:ℝ) ≤ i+j := by positivity
  have r := mul_le_mul_of_nonneg_left r ij
  rw [mul_pow,sq_abs] at s
  rw [show ((Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁):ℕ):ℝ) = (i+j)*(P₀*Q₁) by
      change (((i+j)*(P₀*Q₁):ℕ):ℝ) = _;push_cast;rfl,
    show ((Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2:ℕ):ℝ) = (sHi i j P₀ P₁ Q₀ Q₁:ℝ)^2 by
      change ((sHi i j P₀ P₁ Q₀ Q₁^2:ℕ):ℝ) = _;push_cast;rfl] at k
  unfold cDn
  rw [Nat.mul_eq,Nat.cast_mul]
  generalize ((Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)):ℕ):ℝ) = Z at k z ⊢
  have key : (slope i j t^2-(i+j)*(sig t*(1-sig t)))*(2^64)^2 ≤ Z := by linarith only [k,s,r]
  have a₁ := mul_le_mul_of_nonneg_left key (mul_nonneg m₀ (by positivity : (0:ℝ) ≤ (2^64)^(i+j)))
  have a₂ := mul_le_mul_of_nonneg_right m z
  rw [le_div_iff₀ (by positivity),pow_add]
  linarith only [a₁,a₂]

end Wits.Gaussian.V14.R17
end
end

/- Source module: E17RiskEdge -/
@[expose] public section

/-! E.17, risk tables, step 2: bounds of the posterior mean at the shifted observation `x-s`, where
`s*y` is the excess of the log ratio over the node `β`. The odds at `x-s` with the ratio `exp (β+s*y)`
are `exp (β+y*x-y²/2)`, so every bound is independent of the position between two nodes. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v y r β s S x l H e f a b c d p n q w : ℝ}

/-- The share of the far packet at the node. -/
def shareAt (β y x : ℝ) : ℝ := lone (Real.exp (β+y*x-y^2/2))

theorem shareAt_range (β y x : ℝ) : 0 ≤ shareAt β y x ∧ shareAt β y x < 1 := lone_range (Real.exp_pos _).le

theorem odds_shift (β y x s : ℝ) : Adjacent.odds (Real.exp (β+s*y)) y (x-s) = Real.exp (β+y*x-y^2/2) := by
  unfold Adjacent.odds
  rw [←Real.exp_add]
  ring_nf

theorem edge_up (h : sharpPacket v Φ y r) (hv : v < 2) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hr : r ≤ Real.exp (β+s*y)) (hs : s ≤ S) (hx : S ≤ x) (hx' : x ≤ l+1.65)
    (f₀ : 0 ≤ f) (hf : f ≤ shareAt β y x) (he : shareAt β y x ≤ e)
    (ha : hiA x ≤ a) (p₀ : 0 ≤ p) (n₀ : 0 ≤ n) (hb : p-n ≤ loB (x-S))
    (hc : hiA (x-l) ≤ c) (d₀ : 0 ≤ d) (hd : hiB (max (H-x+S) (x-l)) ≤ d) :
    post Φ (x-s) ≤ H*e+v/(1-v/2)*(max (a+H*e*n-l*f*p) 0*(1-f)+max (c+H*(1-f)*d) 0*e)+
      8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have l₀ : 0 ≤ l := zero_le_one.trans hl
  have y₀ : 0 ≤ y := l₀.trans h₁
  have H₀ := y₀.trans h₂
  have z₀ : 0 ≤ x-s := by linarith only [hs,hx]
  have k₁ := (h (x-s) ⟨z₀,by linarith only [hx',h₁,s₀]⟩).2
  have k₂ := double_order hu hw (hl.trans h₁) r₀ hr (x-s)
  obtain ⟨m,m₀,m₁,⟨_,hD⟩,hF,_⟩ := likelihood_box hu (x-s)
  obtain ⟨k,n₂,n₁,⟨_,hE⟩,_,hG⟩ := likelihood_box hw (x-s-y)
  rw [abs_of_nonneg z₀] at hF
  have t₀ := (Real.exp_pos (β+s*y)).le
  have hq := double_equation U V t₀ y (x-s)
  have ho := odds_shift β y x s
  have o₀ : 0 ≤ Adjacent.odds (Real.exp (β+s*y)) y (x-s) := by rw [ho];exact (Real.exp_pos _).le
  have hy : |x-s-y| ≤ max (H-x+S) (x-l) := abs_le.mpr
    ⟨by linarith only [h₂,hs,le_max_left (H-x+S) (x-l)],
      le_trans (by linarith only [h₁,s₀]) (le_max_right _ _)⟩
  have e₀ : 0 ≤ e := (shareAt_range β y x).1.trans he
  have k₃ := high_real (e:=e) (f:=f) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    (hD.trans (mul_le_mul_of_nonneg_right ((hiA_mono (by linarith only [s₀])).trans ha) m₀)) hF
    (hE.trans (mul_le_mul_of_nonneg_right ((hiA_mono (by linarith only [s₀,h₁])).trans hc) n₂))
    (hG.trans (add_le_add_right (mul_le_mul_of_nonneg_right ((hiB_mono (abs_nonneg _) hy).trans hd) n₂) 1))
    f₀ (by rw [ho];exact hf) (by rw [ho];exact he) l₀ h₁ h₂
  have k₄ : 8*cab y*Real.exp (4.2*(x-s-y-1.65))/0.9949 ≤ 8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [h₁,s₀])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos H₀))) (by norm_num)
  have b₀ : p-n ≤ loB (x-s) := hb.trans (loB_mono (sub_nonneg.mpr hx) (by linarith only [hs]))
  have fe : l*f ≤ H*e := mul_le_mul (h₁.trans h₂) (hf.trans he) f₀ H₀
  have lf : 0 ≤ l*f := mul_nonneg l₀ f₀
  have k₅ : max (a-min (l*f*loB (x-s)) (H*e*loB (x-s))) 0 ≤ max (a+H*e*n-l*f*p) 0 := by
    apply max_le_max _ le_rfl
    have k₆ : l*f*p-H*e*n ≤ min (l*f*loB (x-s)) (H*e*loB (x-s)) := by
      apply le_min
      · linarith only [mul_le_mul_of_nonneg_left b₀ lf,mul_le_mul_of_nonneg_right fe n₀]
      linarith only [mul_le_mul_of_nonneg_left b₀ (lf.trans fe),mul_le_mul_of_nonneg_right fe p₀]
    linarith only [k₆]
  have hK : 0 ≤ v/(1-v/2) := div_nonneg hu.pos (by linarith only [hv])
  have f₁ : 0 ≤ 1-f := by linarith only [hf,(shareAt_range β y x).2]
  rw [max_eq_left d₀] at k₃
  have k₇ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right k₅ f₁)
    (le_refl (max (c+H*(1-f)*d) 0*e))) hK
  linarith only [k₁,k₂,k₃,k₄,k₇]

theorem edge_lo (h : sharpPacket v Φ y r) (hv : v < 2) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hr : Real.exp (β+s*y) ≤ r) (hs : s ≤ S) (hx : S ≤ x) (hx' : x ≤ l)
    (f₀ : 0 ≤ f) (hf : f ≤ shareAt β y x) (he : shareAt β y x ≤ e) (e₁ : e ≤ 1)
    (hb : hiB x ≤ b) (b₀ : 0 ≤ b) (ha : a ≤ loA (x-S)) (hc : -c ≤ loA (x-S-H))
    (p₀ : 0 ≤ p) (n₀ : 0 ≤ n) (hd : p-n ≤ loB (l-x)) :
    l*f-v/(1-v/2)*(max (H*e*b-a) 0*(1-f)+max (c+H*(1-f)*n-l*(1-e)*p) 0*e)-
      8*cab H*Real.exp (-4.2*(x-S+1.65))/0.9949 ≤ post Φ (x-s) := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have l₀ : 0 ≤ l := zero_le_one.trans hl
  have y₀ : 0 ≤ y := l₀.trans h₁
  have H₀ := y₀.trans h₂
  have z₀ : 0 ≤ x-s := by linarith only [hs,hx]
  have k₁ := (h (x-s) ⟨z₀,by linarith only [hx',h₁,s₀]⟩).1
  have t₀ := (Real.exp_pos (β+s*y)).le
  have k₂ := double_order hu hw (hl.trans h₁) t₀ hr (x-s)
  obtain ⟨m,m₀,m₁,⟨hD,_⟩,_,hF⟩ := likelihood_box hu (x-s)
  obtain ⟨k,n₂,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hw (x-s-y)
  rw [abs_of_nonneg z₀] at hF
  have hq := double_equation U V t₀ y (x-s)
  have ho := odds_shift β y x s
  have o₀ : 0 ≤ Adjacent.odds (Real.exp (β+s*y)) y (x-s) := by rw [ho];exact (Real.exp_pos _).le
  have hy : l-x ≤ |x-s-y| := le_trans (by linarith only [h₁,s₀]) (neg_le_abs _)
  have e₀ : 0 ≤ e := (shareAt_range β y x).1.trans he
  have k₃ := low_real (e:=e) (f:=f) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    ((mul_le_mul_of_nonneg_right (ha.trans (loA_mono (by linarith only [hs]))) m₀).trans hD)
    (hF.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      ((hiB_mono z₀ (by linarith only [s₀])).trans hb) m₀) 1))
    ((mul_le_mul_of_nonneg_right (hc.trans (loA_mono (by linarith only [hs,h₂]))) n₂).trans hE)
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (hd.trans (loB_mono (sub_nonneg.mpr hx') hy)) n₂) 1).trans hG)
    f₀ (by rw [ho];exact hf) (by rw [ho];exact he) e₁ l₀ h₁ h₂
  have k₄ : 8*cab y*Real.exp (-4.2*(x-s+1.65))/0.9949 ≤ 8*cab H*Real.exp (-4.2*(x-S+1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [hs])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos H₀))) (by norm_num)
  have f₁ : 0 ≤ 1-f := by linarith only [hf,(shareAt_range β y x).2]
  have e₂ : 0 ≤ 1-e := sub_nonneg.mpr e₁
  have fe : l*f ≤ H*e := mul_le_mul (h₁.trans h₂) (hf.trans he) f₀ H₀
  have fe' : l*(1-e) ≤ H*(1-f) := mul_le_mul (h₁.trans h₂) (by linarith only [hf,he]) e₂ H₀
  have k₅ : -max (H*e*b-a) 0 ≤ min (a-max (l*f*b) (H*e*b)) 0 := by
    rw [max_eq_right (mul_le_mul_of_nonneg_right fe b₀)]
    apply le_min
    · linarith only [le_max_left (H*e*b-a) 0]
    linarith only [le_max_right (H*e*b-a) 0]
  have k₆ : -max (c+H*(1-f)*n-l*(1-e)*p) 0 ≤ min (-c+min (l*(1-e)*(p-n)) (H*(1-f)*(p-n))) 0 := by
    apply le_min _ (by linarith only [le_max_right (c+H*(1-f)*n-l*(1-e)*p) 0])
    have k₇ : l*(1-e)*p-H*(1-f)*n ≤ min (l*(1-e)*(p-n)) (H*(1-f)*(p-n)) := by
      apply le_min
      · linarith only [mul_le_mul_of_nonneg_right fe' n₀]
      linarith only [mul_le_mul_of_nonneg_right fe' p₀]
    linarith only [k₇,le_max_left (c+H*(1-f)*n-l*(1-e)*p) 0]
  have hK : 0 ≤ v/(1-v/2) := div_nonneg hu.pos (by linarith only [hv])
  have k₈ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right k₅ f₁)
    (mul_le_mul_of_nonneg_right k₆ e₀)) hK
  linarith only [k₁,k₂,k₃,k₄,k₈]

/-- Crude bound up to the remote packet. -/
theorem edge_wide (h : sharpPacket v Φ y r) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hs : s ≤ x) (hx' : x ≤ l+1.65) :
    post Φ (x-s) ≤ H+1/2+8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have y₀ : 0 ≤ y := zero_le_one.trans (hl.trans h₁)
  have k₁ := (h (x-s) ⟨sub_nonneg.mpr hs,by linarith only [hx',h₁,s₀]⟩).2
  have k₂ := (hu.strip.mean (x-s)).2
  have k₃ := (hw.strip.mean (x-s-y)).2
  have hp := doubleP_in U V r₀ y (x-s)
  have k₄ : doubleH U V r y (x-s) ≤ y+1/2 := by
    unfold doubleH Adjacent.mix
    have k₅ := mul_le_mul_of_nonneg_left (show post U (x-s) ≤ y+1/2 by linarith only [k₂,y₀])
      (sub_nonneg.mpr hp.2.le)
    have k₆ := mul_le_mul_of_nonneg_left (show y+post V (x-s-y) ≤ y+1/2 by linarith only [k₃]) hp.1
    linarith only [k₅,k₆]
  have k₇ : 8*cab y*Real.exp (4.2*(x-s-y-1.65))/0.9949 ≤ 8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [h₁,s₀])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos (y₀.trans h₂)))) (by norm_num)
  linarith only [k₁,k₄,k₇,h₂]

theorem edge_last (h : sharpPacket v Φ y r) (s₀ : 0 ≤ s) (hs : s ≤ x) : post Φ (x-s) ≤ 2*x+11 := by
  have := h.2.1 (x-s)
  rw [abs_of_nonneg (sub_nonneg.mpr hs)] at this
  linarith only [this,le_abs_self (post Φ (x-s)),s₀]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
end

/- Source module: R17UpA -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 5: the paid amount at one observation below an
analytic function of the observation, at the exact gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S q l A G H P : ℝ} {m : ℕ}

theorem share_sig (β y x : ℝ) : shareAt β y x = sig (β+y*x-y^2/2) := by
  unfold shareAt lone sig
  rw [Real.exp_neg]
  have := Real.exp_pos (β+y*x-y^2/2)
  field_simp
  (try ring)

/-- `q^(m+l)`, linearly between two integers. -/
def qm (m : ℕ) (l q : ℝ) : ℝ := (1-l)*q^m+l*q^(m+1)
theorem qm_range (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (q₀ : 0 ≤ q) (q₁ : q ≤ 1) : 0 ≤ qm m l q ∧ qm m l q ≤ 1 := by
  have h₁ := pow_le_one₀ (n:=m) q₀ q₁
  have h₂ := pow_le_one₀ (n:=m+1) q₀ q₁
  have h₃ : 0 ≤ q^m := pow_nonneg q₀ _
  have h₄ : 0 ≤ q^(m+1) := pow_nonneg q₀ _
  have h₅ : 0 ≤ 1-l := sub_nonneg.mpr l₁
  unfold qm
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h₁ h₅,mul_le_mul_of_nonneg_left h₂ l₀]⟩
theorem bern (m : ℕ) (q₀ : 0 ≤ q) : 1-m*(1-q) ≤ q^m := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ q-1 by linarith only [q₀]) m
  rw [add_sub_cancel] at this
  linarith only [this]
theorem qm_bern (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (q₀ : 0 ≤ q) : 1-(m+l)*(1-q) ≤ qm m l q := by
  have h₁ := mul_le_mul_of_nonneg_left (bern m q₀) (sub_nonneg.mpr l₁)
  have h₂ := mul_le_mul_of_nonneg_left (bern (m+1) q₀) l₀
  push_cast at h₂
  unfold qm
  linarith only [h₁,h₂]

def Ax (k y x : ℝ) : ℝ := y+k*hC (y-x)
def Gx (k y S x : ℝ) : ℝ := k*(S+y*hB (y-x)+hD (y-x))
def Hx (k x : ℝ) : ℝ := k*hA x
/-- The analytic part of the square. -/
def Sq (A G H q P : ℝ) : ℝ := ((1-q)*(A+q*G))^2+2*((1-q)*(A+q*G))*(H*(q*P))

theorem BD_pos (hy : 4.2 ≤ y) (z : ℝ) : 0 ≤ y*hB z+hD z := by
  have h₁ := hD_hB z
  have h₂ := hB_low z
  have h₃ := mul_le_mul_of_nonneg_right hy (by linarith only [h₂] : 0 ≤ hB z)
  linarith only [h₁,h₂,h₃]

/-- Far term of the facing pair. -/
def farT (y x : ℝ) : ℝ := 8*cab y*Real.exp (4.2*(x-y-1.65))/0.9949
theorem farT_nonneg (hy : 0 ≤ y) (x : ℝ) : 0 ≤ farT y x := by
  unfold farT
  have := cab_pos hy
  positivity

theorem up_mean (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : (m+l)*hiA x-y*loB x ≤ S) (hq : q = 1-sig (β+y*x-y^2/2)) :
    post Φ x ≤ (1-q)*(Ax k y x+q*Gx k y S x)+k*hiA x*(q*qm m l q)+farT y x := by
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have sg : shareAt β y x = 1-q := by rw [share_sig,hq];ring
  have q₀ : 0 ≤ q := by rw [hq];exact (sig_co _).le
  have q₁ : q ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ : 0 ≤ 1-q := by linarith only [q₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have hb := hiB_le (z:=y-x) (by linarith only [hx])
  have e := edge_up (β:=β) (s:=0) (S:=0) (l:=y) (H:=y) (f:=1-q) (e:=1-q) (a:=hiA x) (p:=max (loB x) 0) (n:=max (-loB x) 0)
    (c:=hiA (x-y)) (d:=hB (y-x)) h hv (by linarith only [hy]) le_rfl le_rfl le_rfl (by rw [zero_mul,add_zero];exact hr)
    le_rfl x₀ hx s₀ sg.ge sg.le le_rfl (le_max_right _ _) (le_max_right _ _)
    (by rw [sub_zero];exact le_of_eq (max_zero_sub_eq_self (loB x))) le_rfl ((le_max_right _ _).trans hb)
    (by
      have : max (y-x+0) (x-y) = |y-x| := by rw [add_zero,abs_eq_max_neg,neg_sub]
      rw [this];exact (le_max_left _ _).trans hb)
  rw [sub_zero] at e
  have a₀ : 0 ≤ hiA x := le_trans (by linarith only [x₀]) (le_max_left _ _)
  have t₀ := qm_range (m:=m) l₀ l₁ q₀ q₁
  have t₁ := qm_bern (m:=m) l₀ l₁ q₀
  have b : max (loB x) 0-max (-loB x) 0 = loB x := max_zero_sub_eq_self _
  have c₁ : max (hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0) 0 ≤ hiA x*qm m l q+(1-q)*S := by
    refine max_le ?_ (add_nonneg (mul_nonneg a₀ t₀.1) (mul_nonneg s₀ S₀))
    have : hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0 = hiA x-y*(1-q)*loB x := by linear_combination -y*(1-q)*b
    rw [this]
    linarith only [mul_le_mul_of_nonneg_left t₁ a₀,mul_le_mul_of_nonneg_left hS s₀]
  have c₂ : max (hiA (x-y)+y*(1-(1-q))*hB (y-x)) 0 ≤ hC (y-x)+q*(y*hB (y-x)+hD (y-x)) := by
    refine max_le ?_ (add_nonneg (hC_pos _).le (mul_nonneg q₀ (BD_pos hy _)))
    have := hiA_mix (y-x) q₀ q₁
    rw [neg_sub] at this
    linarith only [this]
  have p₀ := add_nonneg (mul_nonneg (add_nonneg (mul_nonneg a₀ t₀.1) (mul_nonneg s₀ S₀)) q₀)
    (mul_nonneg (add_nonneg (hC_pos (y-x)).le (mul_nonneg q₀ (BD_pos hy (y-x)))) s₀)
  have c₃ := mul_le_mul hk (add_le_add (mul_le_mul_of_nonneg_right c₁ (show 0 ≤ 1-(1-q) by linarith only [q₀])) (mul_le_mul_of_nonneg_right c₂ s₀))
    (by have := le_max_right (hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0) 0
        have := le_max_right (hiA (x-y)+y*(1-(1-q))*hB (y-x)) 0
        have : 0 ≤ 1-(1-q) := by linarith only [q₀]
        positivity) k₀
  unfold Ax Gx farT
  have c₄ : 4.2*(x-y-1.65) = 4.2*(x-y-1.65) := rfl
  refine e.trans (add_le_add ?_ le_rfl)
  refine (add_le_add_right c₃ _).trans (le_of_eq ?_)
  ring

theorem Ax_nonneg (k₀ : 0 ≤ k) (y₀ : 0 ≤ y) (x : ℝ) : 0 ≤ Ax k y x := add_nonneg y₀ (mul_nonneg k₀ (hC_pos _).le)
theorem Gx_nonneg (k₀ : 0 ≤ k) (hy : 4.2 ≤ y) (S₀ : 0 ≤ S) (x : ℝ) : 0 ≤ Gx k y S x := by
  refine mul_nonneg k₀ ?_
  linarith only [S₀,BD_pos hy (y-x)]
theorem Hx_nonneg (k₀ : 0 ≤ k) (x : ℝ) : 0 ≤ Hx k x := mul_nonneg k₀ (by linarith only [hA_low x])
theorem Sq_nonneg (hA : 0 ≤ A) (hG : 0 ≤ G) (hH : 0 ≤ H) (q₀ : 0 ≤ q) (q₁ : q ≤ 1) (hP : 0 ≤ P) : 0 ≤ Sq A G H q P := by
  have : 0 ≤ 1-q := sub_nonneg.mpr q₁
  unfold Sq
  positivity

/-- The square of the positive part. -/
theorem up_paid (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : (m+l)*hiA x-y*loB x ≤ S) (hq : q = 1-sig (β+y*x-y^2/2)) :
    posPost Φ x ≤ Sq (Ax k y x) (Gx k y S x) (Hx k x) q (qm m l q)+(k*hiA x)^2+2*farT y x*(y+1/2+farT y x) := by
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have q₀ : 0 ≤ q := by rw [hq];exact (sig_co _).le
  have q₁ : q ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ : 0 ≤ 1-q := by linarith only [q₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have a₀ : 0 ≤ hiA x := le_trans (by linarith only [x₀]) (le_max_left _ _)
  have m₁ := up_mean (m:=m) h v₀ hv hk hy hr x₀ hx l₀ l₁ S₀ hS hq
  have m₂ := edge_wide (s:=0) (l:=y) (H:=y) h (by linarith only [hy]) le_rfl le_rfl le_rfl x₀ hx
  rw [sub_zero] at m₂
  change _ ≤ y+1/2+farT y x at m₂
  have f₀ := farT_nonneg y₀ x
  have t₀ := qm_range (m:=m) l₀ l₁ q₀ q₁
  have V₀ : 0 ≤ (1-q)*(Ax k y x+q*Gx k y S x) :=
    mul_nonneg s₀ (add_nonneg (Ax_nonneg k₀ y₀ x) (mul_nonneg q₀ (Gx_nonneg k₀ hy S₀ x)))
  have w₀ : 0 ≤ q*qm m l q := mul_nonneg q₀ t₀.1
  have w₁ : q*qm m l q ≤ 1 := mul_le_one₀ q₁ t₀.1 t₀.2
  have ka : 0 ≤ k*hiA x := mul_nonneg k₀ a₀
  have kh : k*hiA x ≤ Hx k x := mul_le_mul_of_nonneg_left (hiA_le x) k₀
  unfold posPost Sq
  generalize (1-q)*(Ax k y x+q*Gx k y S x) = V at *
  generalize q*qm m l q = w at *
  generalize k*hiA x = a at *
  generalize Hx k x = H at *
  generalize farT y x = F at *
  generalize post Φ x = p at *
  have e₁ : (V+a*w)^2 ≤ V^2+2*V*(H*w)+a^2 := by
    have h₁ : a*w ≤ H*w := mul_le_mul_of_nonneg_right kh w₀
    have h₂ : (a*w)^2 ≤ a^2 := pow_le_pow_left₀ (mul_nonneg ka w₀) (mul_le_of_le_one_right ka w₁) 2
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ V₀]
  have E₀ : 0 ≤ V+a*w := add_nonneg V₀ (mul_nonneg ka w₀)
  have r₀ : 0 ≤ 2*F*(y+1/2+F) := by positivity
  rcases le_total p 0 with hp|hp
  · rw [max_eq_right hp]
    have := sq_nonneg (V+a*w)
    linarith only [this,e₁,r₀]
  rw [max_eq_left hp]
  rcases le_total p (V+a*w) with h₃|h₃
  · linarith only [pow_le_pow_left₀ hp h₃ 2,e₁,r₀]
  have h₄ : p^2-(V+a*w)^2 = (p-(V+a*w))*(p+(V+a*w)) := by ring
  have h₅ : (p-(V+a*w))*(p+(V+a*w)) ≤ F*(2*(y+1/2+F)) :=
    mul_le_mul (by linarith only [m₁]) (by linarith only [h₃,m₂]) (by linarith only [hp,E₀]) f₀
  linarith only [h₄,h₅,e₁]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Half -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 6: the half-line integrals: the plateau
`∫_0^∞ hiA²`, the far terms, and the paid amount below the integral of the analytic part. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {f g : ℝ → ℝ} {a c x y s p : ℝ}

/-! ### The normal density -/
theorem noise_vol : noise = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero _ one_ne_zero
theorem noise_iff : Integrable f noise ↔ Integrable (fun x => f x*nd x) := by
  rw [noise_vol,integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
  refine integrable_congr (.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF,smul_eq_mul,nd_pdf]
  ring
theorem noise_int (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) : (∫ x in s, f x ∂noise) = ∫ x in s, f x*nd x := by
  rw [←integral_indicator hs,←integral_indicator hs,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x ∈ s
  · simp only [indicator_of_mem h,smul_eq_mul,nd_pdf];ring
  simp only [indicator_of_notMem h,smul_zero]

theorem nd_shift (c x : ℝ) : Real.exp (c*x)*nd x = Real.exp (c^2/2)*nd (x-c) := by
  unfold nd
  rw [mul_left_comm,mul_left_comm (Real.exp (c^2/2)),←Real.exp_add,←Real.exp_add]
  ring_nf
theorem nd_integrable : Integrable nd := by rw [nd_pdf];exact integrable_gaussianPDFReal 0 1
theorem nd_total : ∫ x, nd x = 1 := by rw [nd_pdf];exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
theorem exp_integrable (c : ℝ) : Integrable (fun x => Real.exp (c*x)*nd x) := by
  simp only [nd_shift]
  exact (nd_integrable.comp_sub_right c).const_mul _
theorem exp_total (c : ℝ) : ∫ x, Real.exp (c*x)*nd x = Real.exp (c^2/2) := by
  simp only [nd_shift]
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => nd x),nd_total,mul_one]

theorem nd_deriv (x : ℝ) : HasDerivAt nd (-(x*nd x)) x := by
  have := bell_deriv x
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this
theorem Q_nd (x : ℝ) : HasDerivAt TableBound.Q (-nd x) x := by
  have := Q_deriv x
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this

theorem xnd_le (hx : 1 ≤ x) : x*nd x ≤ 2/x := by
  unfold nd
  have h₁ := Real.add_one_le_exp (x^2/2)
  have h₂ : (√(2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith only [Real.pi_gt_three]))
  have h₃ : 0 < (√(2*Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [Real.pi_gt_three]))
  rw [Real.exp_neg]
  have h₄ : (Real.exp (x^2/2))⁻¹ ≤ 2/x^2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [h₁]
  calc _ ≤ x*(1*(2/x^2)) := mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₄ (by positivity) zero_le_one) (by linarith only [hx])
    _ = _ := by field_simp;(try ring)
theorem two_div_lim : Tendsto (fun x : ℝ => 2/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
theorem xnd_lim : Tendsto (fun x => x*nd x) atTop (𝓝 0) :=
  squeeze_zero' (eventually_atTop.mpr ⟨0,fun x hx => mul_nonneg hx (nd_pos x).le⟩)
    (eventually_atTop.mpr ⟨1,fun x hx => xnd_le hx⟩) two_div_lim
theorem nd_lim : Tendsto nd atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun x => (nd_pos x).le)
    (eventually_atTop.mpr ⟨1,fun x hx => (le_mul_of_one_le_left (nd_pos x).le hx).trans (xnd_le hx)⟩) two_div_lim
theorem Q_le (hx : 1 ≤ x) : TableBound.Q x ≤ nd x := by
  have := Q_far hx
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this
theorem Q_lim : Tendsto TableBound.Q atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun x => TableBound.Q_nn x) (eventually_atTop.mpr ⟨1,fun x hx => Q_le hx⟩) nd_lim

/-! ### Two families with closed tails -/
theorem closed {Ψ : ℝ → ℝ} (hΨ : ∀ x, HasDerivAt Ψ (-(g x*nd x)) x) (hg : ∀ x ∈ Ioi a, 0 ≤ g x) (h : Tendsto Ψ atTop (𝓝 0)) :
    IntegrableOn (fun x => g x*nd x) (Ioi a) ∧ ∫ x in Ioi a, g x*nd x = Ψ a := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -Ψ x) (g x*nd x) x := fun x _ => by
    have := (hΨ x).neg;rwa [neg_neg] at this
  have hp : ∀ x ∈ Ioi a, 0 ≤ g x*nd x := fun x hx => mul_nonneg (hg x hx) (nd_pos x).le
  have hl : Tendsto (fun x => -Ψ x) atTop (𝓝 0) := by have := h.neg;rwa [neg_zero] at this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl];ring

def polyT (p s c a : ℝ) : ℝ := p*(a*nd a+TableBound.Q a)+s*nd a+c*TableBound.Q a
theorem poly_closed (p s c : ℝ) {a : ℝ} (h : ∀ x ∈ Ioi a, 0 ≤ p*x^2+s*x+c) :
    IntegrableOn (fun x => (p*x^2+s*x+c)*nd x) (Ioi a) ∧ ∫ x in Ioi a, (p*x^2+s*x+c)*nd x = polyT p s c a := by
  refine closed (Ψ:=polyT p s c) (fun x => ?_) h ?_
  · have h₁ := ((((hasDerivAt_id' x).fun_mul (nd_deriv x)).fun_add (Q_nd x)).const_mul p).fun_add ((nd_deriv x).const_mul s)
    have h₂ := h₁.fun_add ((Q_nd x).const_mul c)
    refine HasDerivAt.congr_deriv h₂ ?_
    (try simp only [id])
    ring
  have h₁ := (((xnd_lim.add Q_lim).const_mul p).add (nd_lim.const_mul s)).add (Q_lim.const_mul c)
  norm_num at h₁
  exact h₁

def expT (a : ℝ) : ℝ := 4*Real.exp (1/4)*TableBound.Q (a-1)-8*TableBound.Q (a-1/2)+4*TableBound.Q a
theorem exp_closed (a : ℝ) : IntegrableOn (fun x => (2*(Real.exp (x/2-1/8)-1))^2*nd x) (Ioi a) ∧
    ∫ x in Ioi a, (2*(Real.exp (x/2-1/8)-1))^2*nd x = expT a := by
  refine closed (Ψ:=expT) (fun x => ?_) (fun x _ => sq_nonneg _) ?_
  · have h₁ := ((Q_nd (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)).const_mul (4*Real.exp (1/4))
    have h₂ := ((Q_nd (x-1/2)).comp x ((hasDerivAt_id' x).sub_const (1/2))).const_mul 8
    refine HasDerivAt.congr_deriv ((h₁.fun_sub h₂).fun_add ((Q_nd x).const_mul 4)) ?_
    have e₁ : Real.exp (1/4)*nd (x-1) = Real.exp (x/2-1/8)^2*nd x := by
      have := nd_shift 1 x
      have h : Real.exp (1/4) = Real.exp (-(1/4))*Real.exp (1^2/2) := by rw [←Real.exp_add];norm_num
      rw [h,mul_assoc,←this,←mul_assoc,←Real.exp_add,←Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have e₂ : nd (x-1/2) = Real.exp (x/2-1/8)*nd x := by
      have := nd_shift (1/2) x
      have h : Real.exp (x/2-1/8) = Real.exp (-(1/8))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
      rw [h,mul_assoc,this,←mul_assoc,←Real.exp_add]
      norm_num
    rw [mul_one,mul_one]
    linear_combination 8*e₂-4*e₁
  have l (d : ℝ) : Tendsto (fun x => TableBound.Q (x-d)) atTop (𝓝 0) := Q_lim.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h₁ := (((l 1).const_mul (4*Real.exp (1/4))).sub ((l (1/2)).const_mul 8)).add (Q_lim.const_mul 4)
  norm_num at h₁
  convert h₁ using 2
  rfl

/-! ### The plateau -/
theorem hiA_cont : Continuous hiA := by unfold hiA;fun_prop
theorem hiA_low {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1.5155) : hiA x ≤ x+1/4+0.0001 := by
  refine max_le (by linarith only) ?_
  have hc := (convexOn_exp).2 (mem_univ (-(1/8):ℝ)) (mem_univ (0.63275:ℝ)) (show 0 ≤ 1-x/1.5155 by
    rw [sub_nonneg,div_le_one (by norm_num)];exact h₁) (show 0 ≤ x/1.5155 by positivity) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-x/1.5155)*(-(1/8))+x/1.5155*0.63275 = x/2-1/8 by ring] at hc
  have h₂ : Real.exp 0.63275 ≤ 1.8828 := by
    have h := num_exp (p:=0.531126) (L:=-0.63275) 200 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp 0.63275*Real.exp (-0.63275) = 1 := by rw [←Real.exp_add];norm_num
    have := Real.exp_pos 0.63275
    nlinarith only [h,h',this]
  have h₃ : 0 ≤ 1-x/1.5155 := by rw [sub_nonneg,div_le_one (by norm_num)];exact h₁
  have h₄ : 0 ≤ x/1.5155 := by positivity
  have k₁ := mul_le_mul_of_nonneg_left e8_range.2 h₃
  have k₂ := mul_le_mul_of_nonneg_left h₂ h₄
  have k₃ : x = 1.5155*(x/1.5155) := by field_simp
  generalize x/1.5155 = w at *
  linarith only [hc,k₁,k₂,k₃,h₃,h₄]
theorem hiA_high {x : ℝ} (h : 1.5155 ≤ x) : hiA x = 2*(Real.exp (x/2-1/8)-1) := by
  refine max_eq_right ?_
  have h₁ := tan_exp (z:=1.88275) (L:=0.63275) (by norm_num) (num_exp 400 (by norm_num) (by norm_num) (by norm_num)) (x/2-1/8)
  linarith only [h₁,h]

theorem quarter_exp : Real.exp (1/4) ≤ 1.284026 := by
  have h := num_exp (p:=0.7788005) (L:=-(1/4)) 48 (by norm_num) (by norm_num) (by norm_num)
  have h' : Real.exp (1/4)*Real.exp (-(1/4)) = 1 := by rw [←Real.exp_add];norm_num
  have := Real.exp_pos (1/4)
  nlinarith only [h,h',this]
theorem Q_a : TableBound.Q 0.5155 ≤ 0.303102 := by
  have ht : TableBound.upperQ 51550 ≤ 303102000000000 := by decide +kernel
  have hh := (TableBound.Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show TableBound.val 51550=0.5155 by norm_num [TableBound.val,TableBound.unit]] at hh
  norm_num [TableBound.P,TableBound.prec] at hh
  linarith only [hh]
theorem Q_b : 0.154933 ≤ TableBound.Q 1.0155 := by
  have ht : 154933000000000 ≤ TableBound.lowerQ 101550 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (TableBound.Q_box _).1
  rw [show TableBound.val 101550=1.0155 by norm_num [TableBound.val,TableBound.unit]] at hh
  norm_num [TableBound.P,TableBound.prec] at hh
  linarith only [hh]
theorem Q_c : TableBound.Q 1.5155 ≤ 0.064824 ∧ 0.064822 ≤ TableBound.Q 1.5155 := by
  have ht : TableBound.upperQ 151550 ≤ 64824000000000 := by decide +kernel
  have ht' : 64822000000000 ≤ TableBound.lowerQ 151550 := by decide +kernel
  have hh := (TableBound.Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  have hh' := ((Int.cast_le (R:=ℝ)).mpr ht').trans (TableBound.Q_box _).1
  rw [show TableBound.val 151550=1.5155 by norm_num [TableBound.val,TableBound.unit]] at hh hh'
  norm_num [TableBound.P,TableBound.prec] at hh hh'
  exact ⟨by linarith only [hh],by linarith only [hh']⟩
theorem root_range : 0.398942 ≤ (√(2*Real.pi))⁻¹ ∧ (√(2*Real.pi))⁻¹ ≤ 0.398943 := by
  have h₁ := Real.pi_gt_d6
  have h₂ := Real.pi_lt_d6
  have p : 0 < √(2*Real.pi) := Real.sqrt_pos.mpr (by linarith only [h₁])
  have e : √(2*Real.pi)^2 = 2*Real.pi := Real.sq_sqrt (by linarith only [h₁])
  constructor
  · rw [le_inv_comm₀ (by norm_num) p]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [e];norm_num at h₂ ⊢;linarith only [h₂]
  rw [inv_le_comm₀ p (by norm_num)]
  refine le_of_sq_le_sq ?_ p.le
  rw [e];norm_num at h₁ ⊢;linarith only [h₁]

theorem plateau : IntegrableOn (fun x => hiA x^2*nd x) (Ioi 0) ∧ ∫ x in Ioi 0, hiA x^2*nd x ≤ 0.98366 := by
  obtain ⟨i₁,e₁⟩ := poly_closed 1 (1/2) (1/16) (a:=0) (fun x hx => by have : (0:ℝ) < x := hx;positivity)
  obtain ⟨i₂,e₂⟩ := poly_closed 1 (1/2) (1/16) (a:=1.5155) (fun x hx => by have : (0:ℝ) < x := lt_trans (by norm_num) (mem_Ioi.mp hx);positivity)
  obtain ⟨i₃,e₃⟩ := exp_closed 1.5155
  have u : Ioc (0:ℝ) 1.5155 ∪ Ioi 1.5155 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have j₀ : IntegrableOn (fun x => hiA x^2*nd x) (Ioc 0 1.5155) :=
    ((hiA_cont.pow 2).mul nd_cont).integrableOn_Ioc
  have j₁ : IntegrableOn (fun x => hiA x^2*nd x) (Ioi 1.5155) :=
    i₃.congr_fun (fun x hx => by simp only [hiA_high (le_of_lt hx)]) measurableSet_Ioi
  refine ⟨by rw [←u];exact j₀.union j₁,?_⟩
  rw [←u,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi j₀ j₁]
  have k₁ : ∫ x in Ioi 1.5155, hiA x^2*nd x = expT 1.5155 := by
    rw [←e₃];exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by simp only [hiA_high (le_of_lt hx)])
  have k₂ : ∫ x in Ioc 0 1.5155, hiA x^2*nd x ≤ ∫ x in Ioc 0 1.5155, ((1*x^2+1/2*x+1/16)*nd x+0.0004*nd x) := by
    refine setIntegral_mono_on j₀ (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)) measurableSet_Ioc fun x hx => ?_
    rw [←add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nd_pos x).le
    have h₀ := hiA_low hx.1.le hx.2
    have h₁ : 0 ≤ hiA x := le_trans (by linarith only [hx.1]) (le_max_left _ _)
    have := pow_le_pow_left₀ h₁ h₀ 2
    nlinarith only [this,hx.1,hx.2]
  have k₃ : ∫ x in Ioc 0 1.5155, ((1*x^2+1/2*x+1/16)*nd x+0.0004*nd x) =
      (∫ x in Ioc 0 1.5155, (1*x^2+1/2*x+1/16)*nd x)+0.0004*∫ x in Ioc 0 1.5155, nd x := by
    rw [integral_add (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)) (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)),
      integral_const_mul]
  have k₄ : ∫ x in Ioc 0 1.5155, nd x ≤ 1/2 := by
    obtain ⟨i,e⟩ := poly_closed 0 0 1 (a:=0) (fun x _ => by norm_num)
    have e' : ∫ x in Ioi 0, nd x = 1/2 := by
      rw [show polyT 0 0 1 0 = 1/2 by unfold polyT;rw [TableBound.Q_zero];ring] at e
      rw [←e];exact integral_congr_ae (.of_forall fun x => by ring)
    rw [←e']
    exact setIntegral_mono_set nd_integrable.integrableOn (.of_forall fun x => (nd_pos x).le) (.of_forall fun x hx => hx.1)
  have k₅ := e₁
  rw [←u,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i₁.mono_set (by rw [←u];exact subset_union_left)) i₂,e₂] at k₅
  have q₀ := TableBound.Q_zero
  have r := root_range
  have n₀ : nd 0 = (√(2*Real.pi))⁻¹ := by unfold nd;norm_num
  have n₁ : 0.12652 ≤ nd 1.5155 := by
    unfold nd
    have h := num_exp (p:=0.31714) (L:=-(1.5155^2/2)) 200 (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul r.1 h (by norm_num) (by linarith only [r.1])
    linarith only [this]
  have m := mul_le_mul quarter_exp Q_a (TableBound.Q_nn _) (by norm_num)
  have b := Q_b
  have c := Q_c
  unfold polyT expT at *
  rw [q₀,n₀] at k₅
  rw [show (1.5155:ℝ)-1 = 0.5155 by norm_num,show (1.5155:ℝ)-1/2 = 1.0155 by norm_num] at k₁
  linarith only [k₁,k₂,k₃,k₄,k₅,n₁,m,b,c.1,c.2,r.1,r.2]

/-! ### Far terms -/
def farB (y : ℝ) : ℝ := 4.8e-5*Real.exp (-3.8*(y-4.2))
def farF (y : ℝ) : ℝ := 8*cab y/0.9949
theorem farT_eq (y x : ℝ) : farT y x = farF y*Real.exp (-(4.2*(y+1.65)))*Real.exp (4.2*x) := by
  unfold farT farF
  rw [show 4.2*(x-y-1.65) = -(4.2*(y+1.65))+4.2*x by ring,Real.exp_add];ring

theorem big_exp {z M L : ℝ} (n : ℕ) (hz : 0 < z) (h : z ≤ Real.exp L) (hM : 1/M ≤ z^n) (M₀ : 0 < M) : Real.exp (-(n*L)) ≤ M := by
  rw [Real.exp_neg,Real.exp_nat_mul]
  have := hM.trans (pow_le_pow_left₀ hz.le h n)
  rw [inv_le_comm₀ (by positivity) M₀]
  rwa [one_div] at this

theorem far_small (hy : 4.2 ≤ y) :
    (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65)))*Real.exp (4.2^2/2))+2*(farF y^2*Real.exp (-(5.88*(y+1.65)))*Real.exp (5.88^2/2))+
      polyT 4 44 121 (y+1.65) ≤ farB y := by
  obtain ⟨d,rfl⟩ : ∃ d, y = 4.2+d := ⟨y-4.2,by ring⟩
  have d₀ : 0 ≤ d := by linarith only [hy]
  have ex (c : ℝ) : 1+c*d ≤ Real.exp (c*d) := by have := Real.add_one_le_exp (c*d);linarith only [this]
  have q := Q_le (x:=4.2+d+1.65) (by linarith only [d₀])
  have p := nd_pos (4.2+d+1.65)
  have a₁ : 2*(4.2+d)+1 ≤ 9.4*Real.exp (0.215*d) := by linarith only [ex 0.215,d₀]
  have a₂ : farF (4.2+d) ≤ 17.0395*Real.exp (0.1125*d) := by
    unfold farF cab
    rw [div_le_iff₀ (by norm_num)]
    have h := ex 0.1125
    generalize Real.exp (0.1125*d) = E at h ⊢
    norm_num at h ⊢
    linarith only [h,d₀]
  have a₃ : 0 ≤ farF (4.2+d) := by unfold farF cab;positivity
  have b₁ : Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2) ≤ 1.446e-7*Real.exp (-4.2*d) := by
    have := big_exp (z:=2.6761) (M:=1.446e-7) (L:=0.984375) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    rw [←Real.exp_add,show -(4.2*(4.2+d+1.65))+4.2^2/2 = -((16:ℕ)*0.984375)+-4.2*d by push_cast;ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have b₂ : Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2) ≤ 3.71e-8*Real.exp (-5.88*d) := by
    have := big_exp (z:=2.9137) (M:=3.71e-8) (L:=1.069425) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    rw [←Real.exp_add,show -(5.88*(4.2+d+1.65))+5.88^2/2 = -((16:ℕ)*1.069425)+-5.88*d by push_cast;ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have b₃ : nd (4.2+d+1.65) ≤ 1.484e-8*Real.exp (-5.85*d) := by
    have := big_exp (z:=2.9137) (M:=3.7105e-8) (L:=1.069453125) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    unfold nd
    have h : Real.exp (-((4.2+d+1.65)^2/2)) ≤ 3.7105e-8*Real.exp (-5.85*d) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le)
      rw [←Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith only [sq_nonneg d]
    have := mul_le_mul root_range.2 h (Real.exp_pos _).le (by norm_num)
    refine this.trans ?_
    have := Real.exp_pos (-5.85*d)
    linarith only [this]
  have c₁ : (2*(4.2+d)+1)*(farF (4.2+d)*Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2)) ≤ 2.32e-5*Real.exp (-3.8*d) := by
    have h₁ := mul_le_mul a₂ b₁ (by positivity) (by positivity)
    have h₂ := mul_le_mul a₁ h₁ (by positivity) (by positivity)
    have e : Real.exp (0.215*d)*(Real.exp (0.1125*d)*Real.exp (-4.2*d)) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_add,←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ = (2*(4.2+d)+1)*(farF (4.2+d)*(Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2))) := by ring
      _ ≤ _ := h₂
      _ = 9.4*17.0395*1.446e-7*(Real.exp (0.215*d)*(Real.exp (0.1125*d)*Real.exp (-4.2*d))) := by ring
      _ ≤ 9.4*17.0395*1.446e-7*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  have c₂ : 2*(farF (4.2+d)^2*Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2)) ≤ 2.155e-5*Real.exp (-3.8*d) := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ a₃ a₂ 2) b₂ (by positivity) (by positivity)
    have e : Real.exp (0.1125*d)^2*Real.exp (-5.88*d) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_nat_mul,←Real.exp_add];exact Real.exp_le_exp.mpr (by push_cast;linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ = 2*(farF (4.2+d)^2*(Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = 2*17.0395^2*3.71e-8*(Real.exp (0.1125*d)^2*Real.exp (-5.88*d)) := by ring
      _ ≤ 2*17.0395^2*3.71e-8*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  have c₃ : polyT 4 44 121 (4.2+d+1.65) ≤ 2.9e-6*Real.exp (-3.8*d) := by
    have h₁ : polyT 4 44 121 (4.2+d+1.65) ≤ (192.4+4*d)*nd (4.2+d+1.65) := by unfold polyT;nlinarith only [q,p]
    have h₂ : 192.4+4*d ≤ 192.4*Real.exp (0.021*d) := by linarith only [ex 0.021,d₀]
    have h₃ := mul_le_mul h₂ b₃ p.le (by positivity)
    have e : Real.exp (0.021*d)*Real.exp (-5.85*d) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ ≤ _ := h₁.trans h₃
      _ = 192.4*1.484e-8*(Real.exp (0.021*d)*Real.exp (-5.85*d)) := by ring
      _ ≤ 192.4*1.484e-8*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  unfold farB
  rw [show 4.2+d-4.2 = d by ring]
  linarith only [c₁,c₂,c₃,Real.exp_pos (-3.8*d)]

/-! ### The paid amount -/
theorem four_int {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x+f₂ x+f₃ x+f₄ x) ∂μ = (∫ x, f₁ x ∂μ)+(∫ x, f₂ x ∂μ)+(∫ x, f₃ x ∂μ)+∫ x, f₄ x ∂μ := by
  have a := integral_add h₁ h₂
  have b := integral_add (h₁.add h₂) h₃
  have c := integral_add ((h₁.add h₂).add h₃) h₄
  simp only [Pi.add_apply] at a b c
  rw [c,b,a]
theorem half_up {v k r β l : ℝ} {m : ℕ} {S q : ℝ → ℝ} (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (S₀ : ∀ x, 0 ≤ S x)
    (hS : ∀ x, 0 ≤ x → x ≤ y+1.65 → (m+l)*hiA x-y*loB x ≤ S x) (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2))
    (I : Integrable (fun x => Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))*nd x)) :
    halfPaid Φ ≤ (∫ x, Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))*nd x)+k^2*0.98366+farB y := by
  letI := h.1
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 ≤ y := by linarith only [hy]
  have hp := noise_iff.mp (paid_integrable h.2.1)
  have X₀ : 0 ≤ y+1.65 := by linarith only [y₀]
  have F₀ : 0 ≤ farF y := by unfold farF;have := cab_pos y₀;positivity
  have q₀ (x : ℝ) : 0 ≤ q x := by rw [hq];exact (sig_co _).le
  have q₁ (x : ℝ) : q x ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ (x : ℝ) : 0 ≤ Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x)) :=
    Sq_nonneg (Ax_nonneg k₀ y₀ x) (Gx_nonneg k₀ hy (S₀ x) x) (Hx_nonneg k₀ x) (q₀ x) (q₁ x) (qm_range l₀ l₁ (q₀ x) (q₁ x)).1
  generalize hF : (fun x => Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))) = F
  have hF' (x : ℝ) : Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x)) = F x := congrFun hF x
  simp only [hF'] at I s₀ ⊢
  have e : halfPaid Φ = (∫ x in Ioc 0 (y+1.65), posPost Φ x*nd x)+∫ x in Ioi (y+1.65), posPost Φ x*nd x := by
    change (∫ x in Ioi 0, posPost Φ x ∂noise) = _
    rw [noise_int _ measurableSet_Ioi,←Ioc_union_Ioi_eq_Ioi X₀,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hp.integrableOn hp.integrableOn]
  let g₁ := fun x => k^2*(hiA x^2*nd x)
  let g₂ := fun x => (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*(Real.exp (4.2*x)*nd x)
  let g₃ := fun x => 2*(farF y^2*Real.exp (-(5.88*(y+1.65))))*(Real.exp (5.88*x)*nd x)
  have i₁ : IntegrableOn g₁ (Ioi 0) := plateau.1.const_mul _
  have i₂ : Integrable g₂ := (exp_integrable _).const_mul _
  have i₃ : Integrable g₃ := (exp_integrable _).const_mul _
  have n₁ (x : ℝ) : 0 ≤ g₁ x := by have := nd_pos x;positivity
  have n₂ (x : ℝ) : 0 ≤ g₂ x := by have := nd_pos x;positivity
  have n₃ (x : ℝ) : 0 ≤ g₃ x := by have := nd_pos x;positivity
  have w : Ioc 0 (y+1.65) ⊆ Ioi 0 := fun x hx => hx.1
  have a₁ : ∫ x in Ioc 0 (y+1.65), posPost Φ x*nd x ≤ ∫ x in Ioc 0 (y+1.65), (F x*nd x+g₁ x+g₂ x+g₃ x) := by
    refine setIntegral_mono_on hp.integrableOn (((I.integrableOn.add (i₁.mono_set w)).add i₂.integrableOn).add i₃.integrableOn) measurableSet_Ioc fun x hx => ?_
    have u := up_paid (m:=m) h v₀ hv hk hy hr hx.1.le hx.2 l₀ l₁ (S₀ x) (hS x hx.1.le hx.2) (hq x)
    rw [hF'] at u
    have u := mul_le_mul_of_nonneg_right u (nd_pos x).le
    refine u.trans ?_
    have t : farT y x^2 ≤ farF y^2*Real.exp (-(5.88*(y+1.65)))*Real.exp (5.88*x) := by
      rw [farT_eq,mul_pow,mul_pow,mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith only [hx.2]
    have t := mul_le_mul_of_nonneg_right t (nd_pos x).le
    have t' := farT_eq y x
    simp only [g₁,g₂,g₃]
    have : 2*farT y x*(y+1/2)*nd x = (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*(Real.exp (4.2*x)*nd x) := by rw [t'];ring
    linarith only [t,this]
  have a₂ : ∫ x in Ioc 0 (y+1.65), (F x*nd x+g₁ x+g₂ x+g₃ x) = (∫ x in Ioc 0 (y+1.65), F x*nd x)+(∫ x in Ioc 0 (y+1.65), g₁ x)+
      (∫ x in Ioc 0 (y+1.65), g₂ x)+∫ x in Ioc 0 (y+1.65), g₃ x := by
    exact four_int I.integrableOn (i₁.mono_set w) i₂.integrableOn i₃.integrableOn
  have b₀ : ∫ x in Ioc 0 (y+1.65), F x*nd x ≤ ∫ x, F x*nd x := setIntegral_le_integral I (.of_forall fun x => mul_nonneg (s₀ x) (nd_pos x).le)
  have b₁ : ∫ x in Ioc 0 (y+1.65), g₁ x ≤ k^2*0.98366 := by
    refine (setIntegral_mono_set i₁ (.of_forall n₁) (.of_forall w)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left plateau.2 (sq_nonneg _)
  have b₂ : ∫ x in Ioc 0 (y+1.65), g₂ x ≤ (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*Real.exp (4.2^2/2) := by
    refine (setIntegral_le_integral i₂ (.of_forall n₂)).trans (le_of_eq ?_)
    rw [integral_const_mul,exp_total]
  have b₃ : ∫ x in Ioc 0 (y+1.65), g₃ x ≤ 2*(farF y^2*Real.exp (-(5.88*(y+1.65))))*Real.exp (5.88^2/2) := by
    refine (setIntegral_le_integral i₃ (.of_forall n₃)).trans (le_of_eq ?_)
    rw [integral_const_mul,exp_total]
  have b₄ : ∫ x in Ioi (y+1.65), posPost Φ x*nd x ≤ polyT 4 44 121 (y+1.65) := by
    obtain ⟨i,e⟩ := poly_closed 4 44 121 (a:=y+1.65) (fun x hx => by have : 0 < x := lt_of_le_of_lt X₀ hx;positivity)
    rw [←e]
    refine setIntegral_mono_on hp.integrableOn i measurableSet_Ioi fun x hx => mul_le_mul_of_nonneg_right ?_ (nd_pos x).le
    have x₀ : 0 < x := lt_of_le_of_lt X₀ hx
    have := h.2.1 x
    rw [abs_of_pos x₀] at this
    have k₁ : max (post Φ x) 0 ≤ 2*x+11 := max_le ((le_abs_self _).trans this) (by linarith only [x₀])
    have k₂ := pow_le_pow_left₀ (le_max_right _ _) k₁ 2
    unfold posPost
    linarith only [k₂]
  have c := far_small hy
  rw [e]
  linarith only [a₁,a₂,b₀,b₁,b₂,b₃,b₄,c]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Mesh -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 7: the integral of the analytic part of the square
against the mesh sum with the step `0.4/y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {a c x y k l β c₀ c₁ k₀ κ : ℝ} {m : ℕ} {F F₁ F₂ : ℂ → ℂ} {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}

/-! ### Sums of exponentials -/
def es (L : List (ℝ×ℝ)) (x : ℝ) : ℝ := (L.map fun p => p.1*Real.exp (p.2*x)).sum
def ei (L : List (ℝ×ℝ)) : ℝ := (L.map fun p => p.1*Real.exp (p.2^2/2)).sum
theorem es_cons (p : ℝ×ℝ) (L : List (ℝ×ℝ)) (x : ℝ) : es (p::L) x = p.1*Real.exp (p.2*x)+es L x := by simp [es]
theorem ei_cons (p : ℝ×ℝ) (L : List (ℝ×ℝ)) : ei (p::L) = p.1*Real.exp (p.2^2/2)+ei L := by simp [ei]
theorem es_cont (L : List (ℝ×ℝ)) : Continuous (es L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => (try simp only [es_cons,funext_iff] at *);exact (by fun_prop : Continuous fun x => p.1*Real.exp (p.2*x)).add ih |>.congr fun x => (es_cons p L x).symm
theorem es_int (L : List (ℝ×ℝ)) : Integrable (fun x => es L x*nd x) ∧ ∫ x, es L x*nd x = ei L := by
  induction L with
  | nil => simp [es,ei]
  | cons p L ih =>
    have e : (fun x => es (p::L) x*nd x) = fun x => p.1*(Real.exp (p.2*x)*nd x)+es L x*nd x := funext fun x => by rw [es_cons];ring
    have i := (exp_integrable p.2).const_mul p.1
    refine ⟨by rw [e];exact i.add ih.1,?_⟩
    rw [e,integral_add i ih.1,integral_const_mul,exp_total,ih.2,ei_cons]
theorem es_cap (L : List (ℝ×ℝ)) (h : ∀ p ∈ L, 0 ≤ p.1) : ∃ D, ∀ x, es L x ≤ D*Real.exp (x^2/8) := by
  induction L with
  | nil => exact ⟨0,fun x => by simp [es]⟩
  | cons p L ih =>
    obtain ⟨D,hD⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨p.1*Real.exp (2*p.2^2)+D,fun x => ?_⟩
    rw [es_cons,add_mul]
    refine add_le_add ?_ (hD x)
    rw [mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (h p (by simp))
    nlinarith only [sq_nonneg (x-4*p.2)]

theorem Wave.congr (w : Wave a F f g) (h : ∀ x, f₁ x = f x) : Wave a F f₁ g := by
  have : f₁ = f := funext h
  rwa [this]

/-! ### The mesh error -/
theorem step_big : (6.3e17:ℝ) ≤ Real.exp (2*Real.pi*(5*Real.pi/(6*y))/(0.4/y)) ∨ y = 0 := by
  rcases eq_or_ne y 0 with h|h
  · exact .inr h
  left
  have p := Real.pi_gt_d6
  have e : 2*Real.pi*(5*Real.pi/(6*y))/(0.4/y) = 25/6*Real.pi^2 := by field_simp;(try ring)
  have h₁ : (41:ℕ)*(1:ℝ) ≤ 25/6*Real.pi^2 := by push_cast;nlinarith only [p]
  have h₂ : (2.7182:ℝ) ≤ Real.exp 1 := by pexp
  rw [e]
  refine le_trans ?_ (Real.exp_le_exp.mpr h₁)
  rw [Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₂ 41)

/-- The mesh sum of an analytic function with a majorant from the list `L`. -/
theorem mesh_es (hy : 4.2 ≤ y) {L : List (ℝ×ℝ)} (hL : ∀ p ∈ L, 0 ≤ p.1) (w : Wave (5*Real.pi/(6*y)) F f g) (hg : ∀ x, g x ≤ es L x) (B₀ : 0 < ei L) (x₀ : ℝ) :
    Integrable (fun x => f x*nd x) ∧ Summable (fun n : ℤ => f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, f x*nd x| ≤ 3.9e-18*ei L := by
  have y₀ : 0 < y := by linarith only [hy]
  have p₁ := Real.pi_lt_d6
  have p₀ := Real.pi_gt_d6
  have a₀ : 0 < 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 0.624 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p₁,hy]
  obtain ⟨D,hD⟩ := es_cap L hL
  have w' := w.mono hg
  have hB := (es_int L).2.le
  obtain ⟨k₁,k₂⟩ := wave_mesh w' a₀ (by linarith only [a₁]) (h:=0.4/y) (by positivity) (es_cont L) hD hB B₀ x₀
  have i := wave_int w' a₀.le (es_cont L) hD
  refine ⟨?_,k₁,k₂.trans ?_⟩
  · refine i.mono' ((w'.cont a₀.le).mul nd_cont).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (nd_pos x)]
    exact mul_le_mul_of_nonneg_right (w'.abs a₀.le x) (nd_pos x).le
  have b := (step_big (y:=y)).resolve_right y₀.ne'
  have e₁ : Real.exp ((5*Real.pi/(6*y))^2/2) ≤ 1.22 := by
    have h := pow_le_pow_left₀ a₀.le a₁ 2
    have h₁ : (5*Real.pi/(6*y))^2/2 ≤ 0.195 := by norm_num at h ⊢;linarith only [h]
    have h₂ : (0.8228:ℝ) ≤ Real.exp (-0.195) := by pexp
    have h₃ : Real.exp 0.195*Real.exp (-0.195) = 1 := by rw [←Real.exp_add];norm_num
    refine (Real.exp_le_exp.mpr h₁).trans ?_
    nlinarith only [h₂,h₃,Real.exp_pos 0.195]
  rw [div_le_iff₀ (by linarith only [b])]
  have := mul_le_mul_of_nonneg_right e₁ B₀.le
  have := mul_le_mul_of_nonneg_left b B₀.le
  nlinarith only [this,mul_le_mul_of_nonneg_right e₁ B₀.le,B₀]

/-! ### The components -/
def Sx (c₀ c₁ k₀ κ x : ℝ) : ℝ := c₀*Real.exp (-k₀*x)+c₁*Real.exp (κ*x)
theorem Sx_nonneg (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (x : ℝ) : 0 ≤ Sx c₀ c₁ k₀ κ x := by unfold Sx;positivity

theorem wave_hB (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hB (y-x))
    (fun x => 3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x)) := by
  have w₁ := (Wave.const a (3.53*Real.exp (y/2))).mul (Wave.expo a (-(1/2))) ha
  have w₂ := (Wave.const a 2).mul (Wave.lin a) ha
  have w₃ := (Wave.const a (3.5*Real.exp (-y))).mul (Wave.expo a 1) ha
  refine ⟨_,(((w₁.add (Wave.const a (-4-2*y))).add w₂).add w₃).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hB
    have e₁ : Real.exp ((y-x)/2) = Real.exp (y/2)*Real.exp (-(1/2)*x) := by rw [←Real.exp_add];ring_nf
    have e₂ : Real.exp (-(y-x)) = Real.exp (-y)*Real.exp (1*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁,e₂];ring
  have h₁ : |(-4-2*y:ℝ)| ≤ 4+2*|y| := by
    have := abs_sub (-4:ℝ) (2*y)
    rw [abs_mul] at this
    norm_num at this ⊢
    exact this
  rw [abs_of_pos (by positivity : (0:ℝ) < 3.53*Real.exp (y/2)),abs_of_pos (by positivity : (0:ℝ) < 3.5*Real.exp (-y)),abs_two]
  linarith only [h₁]
theorem wave_hD (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hD (y-x)) (fun x => 1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2) := by
  have w₁ := (Wave.const a (1.765*Real.exp (-(y/2)))).mul (Wave.expo a (1/2)) ha
  refine ⟨_,(w₁.add (Wave.const a (-2))).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hD
    have e₁ : Real.exp (-((y-x)/2)) = Real.exp (-(y/2))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁];ring
  rw [abs_of_pos (by positivity : (0:ℝ) < 1.765*Real.exp (-(y/2)))]
  norm_num
theorem wave_hC (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hC (y-x)) (fun x => 0.65*Real.exp (-y)*Real.exp (1*x)) := by
  have w₁ := (Wave.const a (0.65*Real.exp (-y))).mul (Wave.expo a 1) ha
  refine ⟨_,w₁.congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hC
    have e₁ : Real.exp (-(y-x)) = Real.exp (-y)*Real.exp (1*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁];ring
  rw [abs_of_pos (by positivity : (0:ℝ) < 0.65*Real.exp (-y))]
theorem wave_hA (ha : 0 ≤ a) : ∃ F, Wave a F hA (fun x => 1.765*Real.exp (1/2*x)+2+0.65*Real.exp (-(1/2)*x)) := by
  have w₁ := (Wave.const a 1.765).mul (Wave.expo a (1/2)) ha
  have w₂ := (Wave.const a 0.65).mul (Wave.expo a (-(1/2))) ha
  refine ⟨_,((w₁.add (Wave.const a (-2))).add w₂).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hA
    rw [show x/2 = 1/2*x by ring,show -(1/2*x) = -(1/2)*x by ring];ring
  norm_num [abs_of_pos]
theorem wave_Sx (ha : 0 ≤ a) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (k₀ κ : ℝ) : ∃ F, Wave a F (Sx c₀ c₁ k₀ κ) (Sx c₀ c₁ k₀ κ) := by
  have w₁ := (Wave.const a c₀).mul (Wave.expo a (-k₀)) ha
  have w₂ := (Wave.const a c₁).mul (Wave.expo a κ) ha
  refine ⟨_,(w₁.add w₂).congr (fun x => rfl) |>.mono fun x => ?_⟩
  rw [abs_of_nonneg h₀,abs_of_nonneg h₁];rfl

theorem Wave.pow (w : Wave a F f g) (ha : 0 ≤ a) : ∀ n : ℕ, ∃ F', Wave a F' (fun x => f x^n) (fun x => g x^n)
  | 0 => ⟨_,(Wave.const a 1).congr (fun x => pow_zero _) |>.mono fun x => by rw [pow_zero,abs_one]⟩
  | n+1 => by
    obtain ⟨F',w'⟩ := Wave.pow w ha n
    exact ⟨_,(w'.mul w ha).congr (fun x => pow_succ _ _) |>.mono fun x => (pow_succ _ _).ge⟩

/-! ### The square -/
def LS (w₀ w₁ k₀ κ : ℝ) : List (ℝ×ℝ) :=
  [(19202,0),(6750001,-1),(60.1,1),(0.48,2),(192*w₀,-(2*k₀)),(192*w₁,2*κ)]

theorem LS_ei {w₀ w₁ : ℝ} (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    0 < ei (LS w₀ w₁ k₀ κ) ∧ 3.9e-18*ei (LS w₀ w₁ k₀ κ) ≤ 4.4e-11+4.95e-8*(w₀+w₁) := by
  have e₁ : Real.exp (1/2) ≤ 1.6488 := by
    have h := num_exp (p:=0.60652) (L:=-(1/2)) 48 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/2)*Real.exp (-(1/2)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/2)]
  have e₂ : Real.exp 2 ≤ 7.4 := by
    have h : Real.exp 2 = Real.exp (1/2)^4 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 4).trans (by norm_num)
  have e₃ : Real.exp 18 ≤ 6.6e7 := by
    have h : Real.exp 18 = Real.exp (1/2)^36 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 36).trans (by norm_num)
  have q₀ : Real.exp ((-(2*k₀))^2/2) ≤ 6.6e7 := (Real.exp_le_exp.mpr (by nlinarith only [a₀,a₁])).trans e₃
  have q₁ : Real.exp ((2*κ)^2/2) ≤ 6.6e7 := (Real.exp_le_exp.mpr (by nlinarith only [b₀,b₁])).trans e₃
  have e : ei (LS w₀ w₁ k₀ κ) = 19202+6750001*Real.exp (1/2)+60.1*Real.exp (1/2)+0.48*Real.exp 2+
      192*w₀*Real.exp ((-(2*k₀))^2/2)+192*w₁*Real.exp ((2*κ)^2/2) := by
    simp only [LS,ei_cons]
    simp only [ei,List.map_nil,List.sum_nil]
    norm_num
    ring
  rw [e]
  have r₀ := mul_le_mul_of_nonneg_left q₀ h₀
  have r₁ := mul_le_mul_of_nonneg_left q₁ h₁
  constructor
  · positivity
  norm_num at r₀ r₁ e₁ e₂ ⊢
  linarith only [r₀,r₁,e₁,e₂,h₀,h₁]

theorem maj_num (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) (x : ℝ) :
    y+k*(0.65*Real.exp (-y)*Real.exp (1*x))+2*(k*(y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x))+
      (1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2))) ≤ 20+375*Real.exp (-(1/2)*x)+1.1*Real.exp (1/2*x)+0.1*Real.exp (1*x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have e₁ : Real.exp (y/2) ≤ 424.2 := by
    have h : (424.2:ℝ)⁻¹ ≤ Real.exp (-6.05) := num_exp 400 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg] at h
    exact (Real.exp_le_exp.mpr (by linarith only [hy'])).trans ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h)
  have e₂ : Real.exp (-y) ≤ 0.0151 := by
    have h : (0.0151:ℝ)⁻¹ ≤ Real.exp 4.2 := num_exp 200 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg]
    have := h.trans (Real.exp_le_exp.mpr hy)
    exact (inv_le_comm₀ (by norm_num) (Real.exp_pos _)).mp this
  have e₃ : Real.exp (-(y/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [y₀])
  have x₁ : |x| ≤ 2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x) := by
    have h₁ := Real.add_one_le_exp (1/2*x)
    have h₂ := Real.add_one_le_exp (-(1/2)*x)
    exact abs_le.mpr ⟨by linarith only [h₂,Real.exp_pos (1/2*x)],by linarith only [h₁,Real.exp_pos (-(1/2)*x)]⟩
  have p₁ := Real.exp_pos (-(1/2)*x)
  have p₂ := Real.exp_pos (1/2*x)
  have p₃ := Real.exp_pos (1*x)
  rw [abs_of_nonneg y₀]
  have b₁ : 3.53*Real.exp (y/2)*Real.exp (-(1/2)*x) ≤ 3.53*424.2*Real.exp (-(1/2)*x) := by gcongr
  have b₂ : 3.5*Real.exp (-y)*Real.exp (1*x) ≤ 3.5*0.0151*Real.exp (1*x) := by gcongr
  have b₃ : 1.765*Real.exp (-(y/2))*Real.exp (1/2*x) ≤ 1.765*1*Real.exp (1/2*x) := by gcongr
  have b₄ : 0.65*Real.exp (-y)*Real.exp (1*x) ≤ 0.65*0.0151*Real.exp (1*x) := by gcongr
  have c₁ : y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*y)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x)) ≤
      12.1*(3.53*424.2*Real.exp (-(1/2)*x)+(4+2*12.1)+2*(2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x)+1)+3.5*0.0151*Real.exp (1*x)) :=
    (mul_le_mul_of_nonneg_left (by linarith only [b₁,b₂,x₁,ha,hy']) y₀).trans (mul_le_mul_of_nonneg_right hy' (by positivity))
  have c₂ := mul_le_mul hk (add_le_add c₁ (add_le_add_left b₃ 2)) (by positivity) (by norm_num)
  have c₃ := mul_le_mul hk b₄ (by positivity) (by norm_num)
  linarith only [c₂,c₃,hy',p₁,p₂,p₃]

theorem six_sq (p₁ p₂ p₃ p₄ p₅ p₆ : ℝ) : (p₁+p₂+p₃+p₄+p₅+p₆)^2 ≤ 6*(p₁^2+p₂^2+p₃^2+p₄^2+p₅^2+p₆^2) := by
  nlinarith only [sq_nonneg (p₁-p₂),sq_nonneg (p₁-p₃),sq_nonneg (p₁-p₄),sq_nonneg (p₁-p₅),sq_nonneg (p₁-p₆),sq_nonneg (p₂-p₃),
    sq_nonneg (p₂-p₄),sq_nonneg (p₂-p₅),sq_nonneg (p₂-p₆),sq_nonneg (p₃-p₄),sq_nonneg (p₃-p₅),sq_nonneg (p₃-p₆),sq_nonneg (p₄-p₅),
    sq_nonneg (p₄-p₆),sq_nonneg (p₅-p₆)]
theorem exp_two (c x : ℝ) : Real.exp (c*x)^2 = Real.exp (2*c*x) := by rw [←Real.exp_nat_mul];push_cast;ring_nf

theorem maj_sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (x : ℝ)
    {gA gB gH : ℝ} (hA : gA = y+k*(0.65*Real.exp (-y)*Real.exp (1*x)))
    (hB : gB = k*(Sx c₀ c₁ k₀ κ x+(y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x))+
      (1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2)))) (hH : gH = k*(1.765*Real.exp (1/2*x)+2+0.65*Real.exp (-(1/2)*x)))
    (l₀ : 0 ≤ l) (l₁ : l ≤ 1) :
    (2*(gA+2*gB))^2+2*(2*(gA+2*gB))*(gH*(2*(|1-l| *2^m+|l| *2^(m+1)))) ≤ es (LS ((k*c₀)^2) ((k*c₁)^2) k₀ κ) x := by
  have M := maj_num hy hy' k₀' hk a₀ ha x
  have y₀ : 0 ≤ y := by linarith only [hy]
  have M₀ : 0 ≤ gA+2*gB := by rw [hA,hB];have := Sx_nonneg (k₀:=k₀) (κ:=κ) h₀ h₁ x;positivity
  have H₀ : 0 ≤ gH := by rw [hH];positivity
  have M' : gA+2*gB ≤ 20+375*Real.exp (-(1/2)*x)+1.1*Real.exp (1/2*x)+0.1*Real.exp (1*x)+2*(k*c₀)*Real.exp (-k₀*x)+2*(k*c₁)*Real.exp (κ*x) := by
    rw [hA,hB]
    unfold Sx
    linarith only [M]
  have P : |1-l| *2^m+|l| *2^(m+1) ≤ 16 := by
    rw [abs_of_nonneg (sub_nonneg.mpr l₁),abs_of_nonneg l₀]
    have h₁ : (2:ℝ)^m ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hm
    have h₂ : (0:ℝ) < 2^m := by positivity
    rw [pow_succ]
    nlinarith only [h₁,h₂,l₀,l₁]
  have P₀ : 0 ≤ |1-l| *2^m+|l| *2^(m+1) := by positivity
  have k₂ : k^2 ≤ 1.061e-4 := by have := pow_le_pow_left₀ k₀' hk 2;norm_num at this ⊢;linarith only [this]
  have E := (pow_le_pow_left₀ M₀ M' 2).trans (six_sq _ _ _ _ _ _)
  have H : gH^2 ≤ 1.061e-4*(3*(3.2*Real.exp (1*x)+4+0.43*Real.exp (-1*x))) := by
    rw [hH,mul_pow]
    refine mul_le_mul k₂ ?_ (sq_nonneg _) (by norm_num)
    have e₁' : Real.exp (1/2*x)^2 = Real.exp x := by rw [exp_two];ring_nf
    have e₂' : Real.exp (-(1/2)*x)^2 = Real.exp (-x) := by rw [exp_two];ring_nf
    rw [show (1:ℝ)*x = x by ring,show (-1:ℝ)*x = -x by ring]
    generalize Real.exp (1/2*x) = p at *
    generalize Real.exp (-(1/2)*x) = r at *
    rw [←e₁',←e₂']
    nlinarith only [sq_nonneg (1.765*p-2),sq_nonneg (1.765*p-0.65*r),sq_nonneg (2-0.65*r),sq_nonneg p,sq_nonneg r]
  have T : (2*(gA+2*gB))^2+2*(2*(gA+2*gB))*(gH*(2*(|1-l| *2^m+|l| *2^(m+1)))) ≤ 8*(gA+2*gB)^2+1024*gH^2 := by
    generalize |1-l| *2^m+|l| *2^(m+1) = p at *
    generalize gA+2*gB = N at *
    have h := mul_le_mul_of_nonneg_left P (mul_nonneg M₀ H₀)
    nlinarith only [h,sq_nonneg (N-16*gH)]
  refine T.trans ?_
  have f₁ : (375*Real.exp (-(1/2)*x))^2 = 140625*Real.exp (-1*x) := by rw [mul_pow,exp_two];norm_num
  have f₂ : (1.1*Real.exp (1/2*x))^2 = 1.21*Real.exp (1*x) := by rw [mul_pow,exp_two];norm_num
  have f₃ : (0.1*Real.exp (1*x))^2 = 0.01*Real.exp (2*x) := by rw [mul_pow,exp_two];norm_num
  have f₄ : (2*(k*c₀)*Real.exp (-k₀*x))^2 = 4*(k*c₀)^2*Real.exp (-(2*k₀)*x) := by rw [mul_pow,exp_two,mul_neg];ring
  have f₅ : (2*(k*c₁)*Real.exp (κ*x))^2 = 4*(k*c₁)^2*Real.exp (2*κ*x) := by rw [mul_pow,exp_two];ring
  rw [f₁,f₂,f₃,f₄,f₅] at E
  simp only [LS,es_cons]
  simp only [es,List.map_nil,List.sum_nil,zero_mul,Real.exp_zero]
  have p₁ := Real.exp_pos (-1*x)
  have p₂ := Real.exp_pos (1*x)
  have p₃ := Real.exp_pos (2*x)
  linarith only [E,H,p₁,p₂,p₃]

theorem wave_Sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (β : ℝ)
    {q : ℝ → ℝ} (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2)) :
    ∃ F g, Wave (5*Real.pi/(6*y)) F (fun x => Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (q x) (qm m l (q x))) g ∧
      ∀ x, g x ≤ es (LS ((k*c₀)^2) ((k*c₁)^2) k₀ κ) x := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 1 := by rw [div_le_one (by positivity)];linarith only [hy,Real.pi_lt_d6]
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have ay' : 5*Real.pi/(6*y)*|(-y)| ≤ 5*Real.pi/6 := by rwa [abs_neg]
  generalize 5*Real.pi/(6*y) = a at *
  have s₁ := Wave.sigm (β-y^2/2) ay
  have s₂ := Wave.sigm (-(β-y^2/2)) ay'
  obtain ⟨_,wC⟩ := wave_hC a₀ y
  obtain ⟨_,wB⟩ := wave_hB a₀ y
  obtain ⟨_,wD⟩ := wave_hD a₀ y
  obtain ⟨_,wA⟩ := wave_hA (a:=a) a₀
  obtain ⟨_,wS⟩ := wave_Sx a₀ h₀ h₁ k₀ κ
  obtain ⟨_,wp₁⟩ := Wave.pow s₂ a₀ m
  obtain ⟨_,wp₂⟩ := Wave.pow s₂ a₀ (m+1)
  have A := (Wave.const a y).add ((Wave.const a k).mul wC a₀)
  have G := (Wave.const a k).mul (wS.add (((Wave.const a y).mul wB a₀).add wD)) a₀
  have H := (Wave.const a k).mul wA a₀
  have P := ((Wave.const a (1-l)).mul wp₁ a₀).add ((Wave.const a l).mul wp₂ a₀)
  have V := s₁.mul (A.add (s₂.mul G a₀)) a₀
  have W := (V.mul V a₀).add (((Wave.const a 2).mul V a₀).mul (H.mul (s₂.mul P a₀) a₀) a₀)
  refine ⟨_,_,W.congr fun x => ?_,fun x => ?_⟩
  · have e₁ : sig (β-y^2/2+y*x) = 1-q x := by rw [hq];ring_nf
    have e₂ : sig (-(β-y^2/2)+-y*x) = q x := by rw [hq,←sig_neg];ring_nf
    simp only [e₁,e₂]
    unfold Sq Ax Gx Hx qm
    ring
  refine le_trans (le_of_eq ?_) (maj_sq hy hy' k₀' hk a₀ a₁ h₀ h₁ hm x rfl rfl rfl l₀ l₁)
  rw [abs_of_pos y₀,abs_of_nonneg k₀',abs_two]
  ring

/-- The mesh sum of the analytic part of the square. -/
theorem mesh_Sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (β : ℝ) {q : ℝ → ℝ} (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2)) (x₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (q x) (qm m l (q x))) :
    Integrable (fun x => f x*nd x) ∧ Summable (fun n : ℤ => f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, f x*nd x| ≤ 4.4e-11+4.95e-8*((k*c₀)^2+(k*c₁)^2) := by
  obtain ⟨F,g,w,hg⟩ := wave_Sq (k₀:=k₀) (κ:=κ) hy hy' k₀' hk h₀ h₁ hm l₀ l₁ β hq
  have w := w.congr hf
  obtain ⟨e₁,e₂⟩ := LS_ei (k₀:=k₀) (κ:=κ) (sq_nonneg (k*c₀)) (sq_nonneg (k*c₁)) a₀ a₁ b₀ b₁
  obtain ⟨i,s,e⟩ := mesh_es hy (by
    intro p hp
    simp only [LS,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> first | positivity | norm_num) w hg e₁ x₀
  exact ⟨i,s,e.trans e₂⟩

end Wits.Gaussian.V14.R17
end
end
