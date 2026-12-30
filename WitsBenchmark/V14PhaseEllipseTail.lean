/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndFlowLeibniz


public import Wits.Moments


public import Wits.Smoothing

public import Wits.Moments

public import Wits.Smoothing

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Moments
public import Wits.Uniform
public import Wits.V11SwapAverage
public import WitsBenchmark.PracVol

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Moments
public import Wits.Smoothing
public import Wits.Uniform
public import Wits.V11Growth
public import Wits.V11SwapAverage


public import WitsBenchmark.V13EndPathKOutside_M

/- Source module: V13EndFlowMoment_M -/
@[expose] public section

/-! ### V13EndFlowMoment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def inside (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :=
  (val c t x-b)*density c f y q t x
def changeInside (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :=
  (c.q + (val c t x-b)*(c.q-q)*zed c y q t x)*density c f y q t x
def slab (c : Cell) (F : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in left c t..right c t, F t x
def traceTerm (c : Cell) (F : ℝ → ℝ → ℝ) (t : ℝ) :=
  c.vr * F t (right c t) - c.vl * F t (left c t)

theorem slab_deriv (c : Cell) {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t) (a : ℝ) :
    HasDerivAt (slab c F) (slab c G a + traceTerm c F a) a := by
  rw [traceTerm,←add_sub_assoc]
  exact cut_rule hc hd dh a _ _ _ _

theorem density_cell (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q a : ℝ) :
    HasDerivAt (slab c (density c f y q))
      (slab c (fun t x => (c.q-q)*zed c y q t x*density c f y q t x) a +
        traceTerm c (density c f y q) a) a := by
  apply slab_deriv c (density_cont c hf y q) _ (density_deriv c f y q)
  have := c.hu
  unfold Function.uncurry density gauss zed val
  fun_prop

theorem inside_deriv (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :
    HasDerivAt (fun a => inside c f y q b a x) (changeInside c f y q b t x) t := by
  refine HasDerivAt.congr_deriv (((signal_deriv c t x).sub_const b).mul (density_deriv c f y q t x)) ?_
  unfold changeInside
  ring

theorem inside_cell (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (slab c (inside c f y q b))
      (slab c (changeInside c f y q b) a + traceTerm c (inside c f y q b) a) a := by
  have := c.hu
  apply slab_deriv c _ _ (inside_deriv c f y q b)
  · unfold Function.uncurry inside density gauss zed val
    fun_prop
  · unfold Function.uncurry changeInside density gauss zed val
    fun_prop

end Wits.Gaussian.V13.Flow
end
end

/-! ### V14OuterLikelihood -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

theorem bell_positive (t : ℝ) : 0 < gauss t := mul_pos norm_pos (Real.exp_pos _)

theorem bell_mono {s t : ℝ} (hle : |s| ≤ |t|) : gauss t ≤ gauss s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_le_sq.mpr hle])) norm_pos.le

variable {W : ℝ}

theorem radial_decrease {z b D₀ : ℝ} (hW : 0 ≤ W) (hz : z ≤ 2.3) (hD : 5.39 ≤ D₀) (hd : D₀ ≤ b) :
    gauss (b-z) ≤ gauss (D₀-z) ∧
    (b+W)*gauss (b-z) ≤ (D₀+W)*gauss (D₀-z) := by
  have he : 0 ≤ D₀-z := by linarith
  have hb : 0 ≤ b-z := by linarith
  refine ⟨bell_mono (by rw [abs_of_nonneg he,abs_of_nonneg hb];linarith),?_⟩
  let t := ((b-z)^2-(D₀-z)^2)/2
  have h₁ : b-D₀ ≤ t := by
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ b+D₀-2*z-2 by linarith)]
  have h₂ : gauss (D₀-z) = Real.exp t*gauss (b-z) := by
    unfold gauss;rw [mul_left_comm,←Real.exp_add]
    congr 2;unfold t;ring
  rw [h₂,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (bell_positive _).le
  have ht : b-D₀ ≤ Real.exp t-1 := by linarith [Real.add_one_le_exp t]
  nlinarith [mul_nonneg (show 0 ≤ D₀+W-1 by linarith)
    (show 0 ≤ Real.exp t-1 by linarith)]

theorem likelihood_lower {c z y u : ℝ} (hy : |y-c| ≤ z) (hu : |u-c| ≤ W) :
    gauss (z+W) ≤ gauss (y-u) := by
  apply bell_mono
  refine le_trans ?_ (le_abs_self _)
  rw [show y-u = (y-c)-(u-c) by ring]
  exact (abs_sub _ _).trans (add_le_add hy hu)

theorem likelihood_upper {c z y u D₀ : ℝ} (hy : |y-c| ≤ z) (hW : 0 ≤ W) (hz : z ≤ 2.3)
    (hD : 5.39 ≤ D₀) (hd : D₀ ≤ |u-c|) :
    gauss (y-u) ≤ gauss (D₀-z) ∧
    |u-c| *gauss (y-u) ≤ (D₀+W)*gauss (D₀-z) := by
  have hu : gauss (y-u) ≤ gauss (|u-c|-z) := by
    refine bell_mono ?_
    rw [abs_of_nonneg (show 0 ≤ |u-c|-z by linarith)]
    have he := abs_sub (y-c) (y-u)
    rw [show y-c-(y-u) = u-c by ring] at he
    linarith
  have hr := radial_decrease hW hz hD hd
  refine ⟨hu.trans hr.1,le_trans ?_ hr.2⟩
  exact mul_le_mul (by linarith) hu (bell_positive _).le (by linarith)


end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V13EndFlowDensity_M -/
@[expose] public section

/-! ### V13EndFlowDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def total (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  ∑ j, slab (C j) (density (C j) f y q) t
def linear (C : ι → Cell) (f : ℝ → ℝ) (y q b t : ℝ) :=
  ∑ j, slab (C j) (inside (C j) f y q b) t
def receiver (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  linear C f y q 0 t / total C f y q t

theorem strictly_positive [Nonempty ι] (C : ι → Cell)
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (y q t : ℝ)
    (hs : ∀ j, left (C j) t < right (C j) t) : 0 < total C f y q t := by
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  have hh (x : ℝ) : 0 < density (C j) f y q t x :=
    mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp x)
  exact intervalIntegral.integral_pos (hs j)
    (continuous_slice (density_cont _ hf _ _) t).continuousOn (fun x _ => (hh x).le)
    ⟨_,left_mem_Icc.mpr (hs j).le,hh _⟩

theorem total_diff (C : ι → Cell) (hf : Continuous f) (y q t : ℝ) :
    DifferentiableAt ℝ (total C f y q) t := by
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun j => slab (C j) (density (C j) f y q))
    (fun j _ => (density_cell (C j) hf y q t).differentiableAt.hasDerivAt)).differentiableAt

theorem shifted_first (C : ι → Cell) (hf : Continuous f) (y q b t : ℝ) :
    linear C f y q b t = linear C f y q 0 t - b*total C f y q t := by
  rw [linear,linear,total,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := C j
  have h₁ : Continuous (inside c f y q 0 t) := by
    have := c.hu
    unfold inside density zed val gauss
    fun_prop
  have h₂ : Continuous (fun x => b*density c f y q t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y q) t)
  rw [slab,slab,slab,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by simp only [inside];ring

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowRelative -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def score (c : Cell) (f : ℝ → ℝ) (y q b a x : ℝ) :=
  (1 + (val c a x - b)*zed c y q a x)*density c f y q a x

theorem score_cont (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    Continuous (score c f y q b a) := by
  have := c.hu
  unfold score density zed val gauss
  fun_prop

theorem relative_deriv (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (slab c (inside c f y q b))
      (q * slab c (density c f y q) a +
        ((c.q-q)*slab c (score c f y q b) a + traceTerm c (inside c f y q b) a)) a := by
  have hd : Continuous (fun x => q*density c f y q a x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y q) a)
  have hs : Continuous (fun x => (c.q-q)*score c f y q b a x) :=
    continuous_const.mul (score_cont c hf y q b a)
  have he : slab c (changeInside c f y q b) a =
      q*slab c (density c f y q) a + (c.q-q)*slab c (score c f y q b) a := by
    rw [slab,slab,slab,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => by unfold score changeInside;ring
  rw [←add_assoc,←he]
  exact inside_cell c hf y q b a

theorem bulk_local (c : Cell) (f : ℝ → ℝ) (y b a : ℝ) :
    (c.q-c.q) * slab c (score c f y c.q b) a = 0 := by rw [sub_self,zero_mul]

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowWork -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def effort (c : Cell) (f : ℝ → ℝ) (K t x : ℝ) := K*(val c t x-x)^2*f x
def push (c : Cell) (f : ℝ → ℝ) (K t x : ℝ) := 2*K*(val c t x-x)*c.q*f x

theorem effort_cont (c : Cell) (hf : Continuous f) (K : ℝ) :
    Continuous (Function.uncurry (effort c f K)) ∧
    Continuous (Function.uncurry (push c f K)) := by
  have := c.hu
  constructor
  · unfold Function.uncurry effort val;fun_prop
  · unfold Function.uncurry push val;fun_prop

theorem cell_push (c : Cell) (hf : Continuous f) (K a : ℝ) :
    HasDerivAt (slab c (effort c f K))
      (slab c (push c f K) a + traceTerm c (effort c f K) a) a := by
  apply slab_deriv c (effort_cont c hf K).1 (effort_cont c hf K).2
  intro t x
  refine HasDerivAt.congr_deriv (((((signal_deriv c t x).sub_const x).pow 2).const_mul K).mul_const (f x)) ?_
  unfold push
  ring

def payment (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) := ∑ i, slab (C i) (effort (C i) f K) t
def paymentSlope (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) :=
  slab (C i) (push (C i) f K) t + traceTerm (C i) (effort (C i) f K) t
theorem pay_deriv (C : ι → Cell) (hf : Continuous f) (K a : ℝ) :
    HasDerivAt (payment C f K) (∑ i, paymentSlope C f K a i) a :=
  HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i => slab (C i) (effort (C i) f K))
    (fun i _ => cell_push (C i) hf K a)

end Wits.Gaussian.V13.Flow
end
end
end

/- Source module: V13EndFlowPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def numerator (C : ι → Cell) (f : ℝ → ℝ) (y q b t : ℝ) :=
  ∑ j, (((C j).q-q)*slab (C j) (score (C j) f y q b) t +
    traceTerm (C j) (inside (C j) f y q b) t)

def H (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  numerator C f y q (receiver C f y q t) t / total C f y q t

theorem linear_deriv (C : ι → Cell) (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (linear C f y q b)
      (q * total C f y q a + numerator C f y q b a) a := by
  rw [total,numerator,Finset.mul_sum,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun j => slab (C j) (inside (C j) f y q b))
    (fun j _ => relative_deriv (C j) hf y q b a)

theorem quotient_derivative {N P : ℝ → ℝ} {q a b d : ℝ}
    (hd : DifferentiableAt ℝ P a) (hp : P a ≠ 0) (hb : b = N a/P a)
    (hn : HasDerivAt (fun t => N t - b*P t) (q*P a + d) a) :
    HasDerivAt (fun t => N t / P t - t*q) (d/P a) a := by
  have h := hn.fun_add (hd.hasDerivAt.const_mul b)
  simp only [sub_add_cancel] at h
  have he := (h.div hd.hasDerivAt hp).sub ((hasDerivAt_id' a).mul_const q)
  convert he using 1
  rw [hb]
  field_simp
  ring

theorem receiver_relative (C : ι → Cell) (hf : Continuous f) (y q a : ℝ)
    (hp : total C f y q a ≠ 0) :
    HasDerivAt (fun t => receiver C f y q t - t*q) (H C f y q a) a := by
  apply quotient_derivative (N:=linear C f y q 0) (b:=receiver C f y q a)
    (total_diff C hf y q a) hp rfl
  exact (linear_deriv C hf y q (receiver C f y q a) a).congr_of_eventuallyEq
    (.of_forall fun t => (shifted_first C hf y q _ t).symm)

theorem row_relative [Nonempty ι] (C : ι → Cell) (hf : Continuous f)
    (hp : ∀ x, 0 < f x) (y a : ℝ) (hs : ∀ j, left (C j) a < right (C j) a)
    (i : ι) (x : ℝ) :
    HasDerivAt (fun t => val (C i) t x - receiver C f y (C i).q t)
      (-H C f y (C i).q a) a := by
  have hh := receiver_relative C hf y (C i).q a (strictly_positive C hf hp _ _ _ hs).ne'
  exact (hh.const_sub ((C i).u x)).congr_of_eventuallyEq (.of_forall fun t =>
    by unfold val;ring)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowSquares -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def loss (c : Cell) (f : ℝ → ℝ) (y b t x : ℝ) :=
  (val c t x-b)^2 * density c f y 0 t x
def force (c : Cell) (f : ℝ → ℝ) (y b t x : ℝ) :=
  c.q * (val c t x-b) * (2+(val c t x-b)*(y-val c t x)) * density c f y 0 t x

theorem loss_cell (c : Cell) (hf : Continuous f) (y b t : ℝ) :
    HasDerivAt (slab c (loss c f y b))
      (slab c (force c f y b) t + traceTerm c (loss c f y b) t) t := by
  have := c.hu
  apply slab_deriv
  · unfold Function.uncurry loss density zed gauss val
    fun_prop
  · unfold Function.uncurry force density zed gauss val
    fun_prop
  · intro s x
    refine HasDerivAt.congr_deriv ((((signal_deriv c s x).sub_const b).fun_pow 2).fun_mul (density_deriv c f y 0 s x)) ?_
    unfold force density zed
    ring

def square (C : ι → Cell) (f : ℝ → ℝ) (y b t : ℝ) :=
  ∑ i, slab (C i) (loss (C i) f y b) t
def slopeSquare (C : ι → Cell) (f : ℝ → ℝ) (y b t : ℝ) :=
  ∑ i, (slab (C i) (force (C i) f y b) t + traceTerm (C i) (loss (C i) f y b) t)

theorem square_deriv (C : ι → Cell) (hf : Continuous f) (y b a : ℝ) :
    HasDerivAt (square C f y b) (slopeSquare C f y b a) a :=
  HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i => slab (C i) (loss (C i) f y b))
    (fun i _ => loss_cell (C i) hf y b a)

theorem square_cell (c : Cell) (hf : Continuous f) (y b a : ℝ) :
    slab c (loss c f y b) a =
    slab c (loss c f y 0) a - 2*b*slab c (inside c f y 0 0) a +
      b^2*slab c (density c f y 0) a := by
  have := c.hu
  have h₁ : Continuous (loss c f y 0 a) := by
    unfold loss density gauss zed val;fun_prop
  have h₂ : Continuous (fun x => 2*b*inside c f y 0 0 a x) := by
    unfold inside density gauss zed val;fun_prop
  have h₃ : Continuous (fun x => b^2*density c f y 0 a x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y 0) a)
  rw [slab,slab,slab,slab,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ←intervalIntegral.integral_add ((h₁.fun_sub h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by unfold loss inside;ring

theorem square_expand (C : ι → Cell) (hf : Continuous f) (y b a : ℝ) :
    square C f y b a = square C f y 0 a - 2*b*linear C f y 0 0 a + b^2*total C f y 0 a := by
  rw [square,square,linear,total,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => square_cell _ hf _ _ _

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def best (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) :=
  square C f y (receiver C f y 0 t) t
def bestChange (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) :=
  slopeSquare C f y (receiver C f y 0 t) t

theorem square_min (C : ι → Cell) (hf : Continuous f) (y b t : ℝ)
    (hp : total C f y 0 t ≠ 0) :
    best C f t y = square C f y b t - total C f y 0 t * (receiver C f y 0 t-b)^2 := by
  rw [best,square_expand C hf,square_expand C hf y b,receiver]
  field_simp
  ring

theorem best_deriv (C : ι → Cell) (hf : Continuous f) (y a : ℝ)
    (hp : total C f y 0 a ≠ 0) :
    HasDerivAt (fun t => best C f t y) (bestChange C f a y) a := by
  have ht := total_diff C hf y 0 a
  have hr := receiver_relative C hf y 0 a hp
  simp only [mul_zero,sub_zero] at hr
  let b := receiver C f y 0 a
  have he : HasDerivAt (fun t => total C f y 0 t * (receiver C f y 0 t-b)^2) 0 a := by
    simpa [b] using ht.hasDerivAt.fun_mul ((hr.sub_const b).pow 2)
  have hs := (square_deriv C hf y b a).sub he
  rw [sub_zero] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually_ne hp] with t ht'
  exact square_min C hf y b t ht'

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowRegular_M -/
@[expose] public section

/-! ### V13EndFlowRegular -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_slab (c : Cell) (t : ℝ) {g : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => g p.1 t p.2)) :
    Continuous (fun y => slab c (g y) t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun y x => g y t x) hc _ _

theorem posterior_continuous [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) :
    Continuous (fun y => receiver C f y 0 t) := by
  unfold receiver
  refine Continuous.div₀ ?_ ?_ fun y => (strictly_positive C hf hp y 0 t hs).ne'
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => inside (C i) f y 0 0)
    unfold inside density zed gauss val
    fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => density (C i) f y 0)
    unfold density zed gauss val
    fun_prop

theorem continuous_cost [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) : Continuous (best C f t) ∧
    Continuous (bestChange C f t) := by
  let b := fun y => receiver C f y 0 t
  have hb : Continuous b := posterior_continuous hf hp hs
  constructor
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => loss (C i) f y (b y))
    unfold loss density zed gauss val
    fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => Continuous.add ?_ ?_
    · have := (C i).hu
      apply continuous_slab _ _ (g:=fun y => force (C i) f y (b y))
      unfold force density zed gauss val
      fun_prop
    · change Continuous (fun y => traceTerm (C i) (loss (C i) f y (b y)) t)
      unfold traceTerm loss density zed gauss
      fun_prop

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowWidth -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def sizeAt (c : Cell) (f : ℝ → ℝ) (t x : ℝ) :=
  |c.q| + |c.vl| + |c.vr| + |right c t - left c t| + |val c t x| + |f x|

theorem size_bound (c : Cell) (hf : Continuous f) (a : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (a-1) (a+1), ∀ x ∈ Icc (left c t) (right c t),
        sizeAt c f t x ≤ R := by
  let B := |c.l|+|c.r|+(|a|+1)*(|c.vl|+|c.vr|)
  have hi : IsCompact (Icc (a-1) (a+1) ×ˢ Icc (-B) B) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (Function.uncurry (sizeAt c f)) := by
    have := c.hu
    unfold Function.uncurry sizeAt right left cut val
    fun_prop
  obtain ⟨R,hR⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|R|,abs_nonneg _,?_⟩
  intro t ht x hx
  have ht' : |t| ≤ |a|+1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,le_abs_self a,neg_le_abs a]
  have he (d w : ℝ) : |cut d w t| ≤ |d| + (|a|+1)*|w| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
  have h₁ := (abs_le.mp (he c.l c.vl)).1
  have h₂ := (abs_le.mp (he c.r c.vr)).2
  have hz : x ∈ Icc (-B) B := by
    have h₃ : cut c.l c.vl t ≤ x := hx.1
    have h₄ : x ≤ cut c.r c.vr t := hx.2
    unfold B
    constructor <;> nlinarith [abs_nonneg c.l,abs_nonneg c.r,abs_nonneg c.vr,
      abs_nonneg c.vl,abs_nonneg a]
  exact (le_abs_self _).trans ((hR (t,x) ⟨ht,hz⟩).trans (le_abs_self R))

theorem uniform_size (C : ι → Cell) (hf : Continuous f) (a : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ Icc (a-1) (a+1), ∀ i,
      ∀ x ∈ Icc (left (C i) t) (right (C i) t), sizeAt (C i) f t x ≤ R := by
  choose r hr hs using fun i => size_bound (C i) hf a
  refine ⟨1+∑ i, r i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i),?_⟩
  exact fun t ht i x hx => (hs i t ht x hx).trans
    ((Finset.single_le_sum (f:=r) (fun j _ => hr j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))

structure Window (C : ι → Cell) (f : ℝ → ℝ) (R t : ℝ) : Prop where
  large : 1 ≤ R
  ordered : ∀ i, left (C i) t < right (C i) t
  bound : ∀ i x, x ∈ Icc (left (C i) t) (right (C i) t) → sizeAt (C i) f t x ≤ R

theorem nearby (C : ι → Cell) (hf : Continuous f) {a : ℝ}
    (hs : ∀ j, left (C j) a < right (C j) a) :
    ∃ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.ball a δ, Window C f R t := by
  obtain ⟨R,hR,hh⟩ := uniform_size C hf a
  have he : ∀ᶠ t in 𝓝 a, ∀ j, left (C j) t < right (C j) t := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt (show Continuous (left (C j)) by unfold left cut; fun_prop)
      (show Continuous (right (C j)) by unfold right cut; fun_prop)).eventually_mem (hs j)
  have hw : ∀ᶠ t in 𝓝 a, Window C f R t := by
    filter_upwards [he,Icc_mem_nhds (by linarith : a-1 < a) (by linarith : a < a+1)]
      with t ht hi
    exact ⟨hR,ht,hh t hi⟩
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp hw
  exact ⟨R,δ,hd,fun t ht => h ht⟩

end Wits.Gaussian.V13.Flow
end
end
end

/- Source module: V13EndFlowBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem size_fields {c : Cell} {x : ℝ} (h : sizeAt c f t x ≤ R) :
    |c.q| ≤ R ∧ |c.vl| ≤ R ∧ |c.vr| ≤ R ∧ |right c t - left c t| ≤ R ∧
    |val c t x| ≤ R ∧ |f x| ≤ R := by
  unfold sizeAt at h
  have h₁ := abs_nonneg c.q
  have h₂ := abs_nonneg c.vl
  have h₃ := abs_nonneg c.vr
  have h₄ := abs_nonneg (right c t - left c t)
  have h₅ := abs_nonneg (val c t x)
  have h₆ := abs_nonneg (f x)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

omit [Fintype ι] in
theorem cell_bound (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    (i : ι) (y : ℝ) :
    |slab (C i) (inside (C i) f y 0 0) t| ≤ R*slab (C i) (density (C i) f y 0) t := by
  let c := C i
  have hl : left c t ≤ right c t := (h.ordered i).le
  have hc : Continuous (inside c f y 0 0 t) := by
    have := c.hu
    unfold inside density zed val gauss
    fun_prop
  have hd : Continuous (fun x => R*density c f y 0 t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y 0) t)
  rw [slab,slab,←intervalIntegral.integral_const_mul]
  have hu : (∫ x in left c t..right c t, ‖inside c f y 0 0 t x‖) ≤
      ∫ x in left c t..right c t, R*density c f y 0 t x := by
    apply intervalIntegral.integral_mono_on hl (hc.norm.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro x hx
    have hn : 0 < density c f y 0 t x := mul_pos
      (mul_pos norm_pos (Real.exp_pos _)) (hp _)
    rw [Real.norm_eq_abs,inside,sub_zero,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right (size_fields (h.bound i x hx)).2.2.2.2.1 hn.le
  refine le_trans ?_ hu
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem receiver_bound [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (y : ℝ) : |receiver C f y 0 t| ≤ R := by
  have hn := strictly_positive C hf hp y 0 t h.ordered
  rw [receiver,abs_div,abs_of_pos hn,div_le_iff₀ hn,linear,total,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ => cell_bound hf hp h i y)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowMajor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def gaussianCap (R y : ℝ) := R*unitFactor * Real.exp (R^2/2) * Real.exp (-(y^2)/4)
def polyCap (R : ℝ) := (2*R)^2 + R*(2*R)*(2+2*R*(1+R))
def cap (R y : ℝ) := (polyCap R * (1+y^2)) * gaussianCap R y

theorem cap_int (R : ℝ) : Integrable (cap R) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  refine ((h₀.add h₂).const_mul (polyCap R*(R*unitFactor * Real.exp (R^2/2)))).congr
    (.of_forall fun y => ?_)
  simp only [Pi.add_apply,cap,gaussianCap]
  ring_nf

theorem cap_nonneg (h : 1 ≤ R) (y : ℝ) : 0 ≤ cap R y := by
  have hr : 0 < R := by linarith
  have := norm_pos
  unfold cap polyCap gaussianCap
  positivity

theorem density_cap {c : Cell} {x : ℝ} (h : sizeAt c f t x ≤ R) (y : ℝ) :
    |density c f y 0 t x| ≤ gaussianCap R y := by
  obtain ⟨_,_,_,_,hv,hf⟩ := size_fields h
  have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at he
  have hd : Real.exp (-((y-val c t x)^2/2)) ≤ Real.exp (R^2/2)*Real.exp (-(y^2)/4) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (y-2*val c t x)]
  rw [density,gauss,zed,mul_zero,add_zero,abs_mul,abs_of_pos (mul_pos norm_pos (Real.exp_pos _))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hd norm_pos.le) hf (abs_nonneg _)
    (mul_nonneg norm_pos.le (by positivity))).trans_eq (by unfold gaussianCap;ring)

theorem point_cap {c : Cell} {x b : ℝ} (hr : 1 ≤ R) (h : sizeAt c f t x ≤ R)
    (hb : |b| ≤ R) (y : ℝ) : ‖loss c f y b t x‖ ≤ cap R y ∧
    ‖force c f y b t x‖ ≤ cap R y := by
  obtain ⟨hq,_,_,_,hv,_⟩ := size_fields h
  have hp : 0 < R := by linarith
  have he : |val c t x-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hz : |y-val c t x| ≤ (1+R)*(1+y^2) := by
    refine (abs_sub _ _).trans ?_
    nlinarith [sq_nonneg (|y|-1),sq_abs y,mul_nonneg hp.le (sq_nonneg y)]
  have hu : |2+(val c t x-b)*(y-val c t x)| ≤ (2+2*R*(1+R))*(1+y^2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    linarith only [sq_nonneg y,mul_le_mul he hz (abs_nonneg _) (by positivity)]
  have h₁ : (2*R)^2 ≤ polyCap R :=
    le_add_of_nonneg_right (by positivity)
  have h₂ : R*(2*R)*(2+2*R*(1+R)) ≤ polyCap R := le_add_of_nonneg_left (sq_nonneg _)
  have hi : 0 ≤ polyCap R := (sq_nonneg _).trans h₁
  constructor
  · rw [Real.norm_eq_abs,loss,abs_mul,abs_pow,cap]
    refine mul_le_mul ?_ (density_cap h y) (abs_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
      (h₁.trans (le_mul_of_one_le_right hi (by nlinarith [sq_nonneg y])))
  · rw [Real.norm_eq_abs,force,abs_mul,abs_mul,abs_mul,cap]
    refine mul_le_mul ?_ (density_cap h y) (abs_nonneg _) (by positivity)
    refine (mul_le_mul (mul_le_mul hq he (abs_nonneg _) hp.le) hu (abs_nonneg _)
      (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowSwap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def obsLoss (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y x : ℝ) :=
  loss (C i) f y (receiver C f y 0 t) t x
def obsForce (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y x : ℝ) :=
  force (C i) f y (receiver C f y 0 t) t x

theorem double_bound {l r K : ℝ} {G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry G))
    (hb : ∀ y, ∀ x ∈ Icc l r, ‖G y x‖ ≤ cap K y) :
    Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioc l r))) := by
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc l r)) := integrable_const _
  apply ((cap_int K).mul_prod hi).mono' hc.aestronglyMeasurable
  have hh : ∀ᵐ z : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc l r)), z.2 ∈ Ioc l r :=
    (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ)) (ν:=volume.restrict (Ioc l r))).ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh] with z hz
  rw [mul_one]
  exact hb z.1 z.2 (Ioc_subset_Icc_self hz)

theorem obs_integrals [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (i : ι) :
    Integrable (Function.uncurry (obsForce C f t i))
      (volume.prod (volume.restrict (Ioc (left (C i) t) (right (C i) t)))) ∧
    ∀ x ∈ Icc (left (C i) t) (right (C i) t),
      Integrable (fun y => obsLoss C f t i y x) := by
  have hh (y x) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :=
    point_cap h.large (h.bound i x hx) (receiver_bound hf hp h y) y
  have hb := posterior_continuous hf hp h.ordered
  have := (C i).hu
  constructor
  · apply double_bound (G:=obsForce C f t i) (K:=R) _ (fun y x hx => (hh y x hx).2)
    unfold Function.uncurry obsForce force density gauss zed val
    fun_prop
  · intro x hx
    have hc : Continuous (fun y => obsLoss C f t i y x) := by
      unfold obsLoss loss density gauss zed
      fun_prop
    exact (cap_int R).mono' hc.aestronglyMeasurable (.of_forall fun y => (hh y x hx).1)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowUniform -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem slab_norm {c : Cell} {g : ℝ → ℝ → ℝ} {D : ℝ}
    (hl : left c t < right c t) (hw : |right c t-left c t| ≤ R) (hd : 0 ≤ D)
    (hg : ∀ x ∈ Icc (left c t) (right c t), ‖g t x‖ ≤ D) :
    ‖slab c g t‖ ≤ D*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hd)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hg x (by simpa only [uIcc_of_le hl.le] using uIoc_subset_uIcc hx)

omit [Fintype ι] in
theorem both_bounds (h : Window C f R t) (i : ι) {b : ℝ} (hb : |b| ≤ R) (y : ℝ) :
    ‖slab (C i) (loss (C i) f y b) t‖ ≤ cap R y*R ∧
    ‖slab (C i) (force (C i) f y b) t + traceTerm (C i) (loss (C i) f y b) t‖ ≤
      cap R y*R*3 := by
  have mm := cap_nonneg h.large y
  have h₁ := left_mem_Icc.mpr (h.ordered i).le
  have h₂ := right_mem_Icc.mpr (h.ordered i).le
  have hf (x) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :=
    point_cap h.large (h.bound i x hx) hb y
  obtain ⟨_,hl,hr,hw,_⟩ := size_fields (h.bound i _ h₁)
  refine ⟨slab_norm (h.ordered i) hw mm (fun x hx => (hf x hx).1),?_⟩
  have he (v w : ℝ) (hv : |v| ≤ R) (hw' : ‖w‖ ≤ cap R y) : ‖v*w‖ ≤ cap R y*R := by
    rw [mul_comm,norm_mul,Real.norm_eq_abs v]
    exact mul_le_mul hw' hv (abs_nonneg _) mm
  have ha := he _ _ hl (hf _ h₁).1
  have hh := he _ _ hr (hf _ h₂).1
  have ht := slab_norm (g:=force (C i) f y b) (h.ordered i) hw mm
    (fun x hx => (hf x hx).2)
  rw [traceTerm]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ht ((norm_sub_le _ _).trans (add_le_add hh ha))).trans_eq ?_
  ring

theorem risk_caps [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (y : ℝ) :
    ‖best C f t y‖ ≤ (Fintype.card ι:ℝ) * (cap R y*R) ∧
    ‖bestChange C f t y‖ ≤ (Fintype.card ι:ℝ) * (cap R y*R*3) := by
  have hh (i) := both_bounds h i (receiver_bound hf hp h y) y
  constructor
  · unfold best square
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hh i).1)
  · unfold bestChange slopeSquare
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hh i).2)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowAtCuts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def changeCell (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y : ℝ) :=
  slab (C i) (force (C i) f y (receiver C f y 0 t)) t +
    traceTerm (C i) (loss (C i) f y (receiver C f y 0 t)) t

def lossRow (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (x : ℝ) :=
  ∫ y, obsLoss C f t i y x
def forceRow (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (x : ℝ) :=
  ∫ y, obsForce C f t i y x

theorem split_rows [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (i : ι) :
    Integrable (changeCell C f t i) ∧
    IntegrableOn (forceRow C f t i) (Ioc (left (C i) t) (right (C i) t)) ∧
    (∫ y, changeCell C f t i y) =
      (∫ x in left (C i) t..right (C i) t, forceRow C f t i x) +
      ((C i).vr * lossRow C f t i (right (C i) t) - (C i).vl * lossRow C f t i (left (C i) t)) := by
  obtain ⟨hi,he⟩ := obs_integrals hf hp h i
  let c := C i
  let l := left c t
  let r := right c t
  have hl : l ≤ r := (h.ordered i).le
  have hu := (he r (right_mem_Icc.mpr hl)).const_mul c.vr
  have hv := (he l (left_mem_Icc.mpr hl)).const_mul c.vl
  have hq : Integrable (fun y => ∫ x in l..r, obsForce C f t i y x) := by
    simp_rw [intervalIntegral.integral_of_le hl]
    exact hi.integral_prod_left
  refine ⟨hq.add (hu.sub hv),hi.integral_prod_right,?_⟩
  change (∫ y, ((∫ x in l..r, obsForce C f t i y x) +
    (c.vr*obsLoss C f t i y r-c.vl*obsLoss C f t i y l))) =
    (∫ x in l..r, forceRow C f t i x) + (c.vr*lossRow C f t i r-c.vl*lossRow C f t i l)
  have hsub : Integrable (fun y => c.vr*obsLoss C f t i y r-c.vl*obsLoss C f t i y l) :=
    hu.sub hv
  rw [integral_add hq hsub,integral_sub hu hv,integral_const_mul,integral_const_mul,
    intervalIntegral.integral_of_le hl]
  simp_rw [intervalIntegral.integral_of_le hl]
  rw [integral_integral_swap (f:=obsForce C f t i) hi]
  rfl

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowCoordinates -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def rowPrice (K : ℝ) (b : ℝ → ℝ) (x v : ℝ) :=
  K*(v-x)^2 + ∫ y, (v-b y)^2 * gauss (y-v)
def rowSlope (K : ℝ) (b : ℝ → ℝ) (x v : ℝ) :=
  K*(v-x) + ∫ y, (v-b y)*(1+(v-b y)*(y-v)/2)*gauss (y-v)
def postAt (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) := receiver C f y 0 t

theorem rowCost_eq (C : ι → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : ι) (x : ℝ) :
    effort (C i) f K a x + (∫ y, obsLoss C f a i y x) =
    f x * rowPrice K (postAt C f a) x (val (C i) a x) := by
  rw [effort,rowPrice,mul_add,←integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (.of_forall fun y => by
    simp only [obsLoss,loss,density,zed,mul_zero,add_zero,postAt]
    ring)

theorem rowPush_eq (C : ι → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : ι) (x : ℝ) :
    push (C i) f K a x + (∫ y, obsForce C f a i y x) =
    2*(C i).q*f x*rowSlope K (postAt C f a) x (val (C i) a x) := by
  rw [push,rowSlope,mul_add,←integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (.of_forall fun y => by
    simp only [obsForce,force,density,zed,mul_zero,add_zero,postAt]
    ring)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowIntegrated -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def estimation (C : ι → Cell) (f : ℝ → ℝ) (a : ℝ) := ∫ y, best C f a y

theorem differentiation [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) :
    Integrable (best C f t) ∧ Integrable (bestChange C f t) ∧
    HasDerivAt (estimation C f) (∫ y, bestChange C f t y) t := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  have ht := hh t (Metric.mem_ball_self hd)
  have hi := ((cap_int K).mul_const K).const_mul (Fintype.card ι:ℝ)
  have hg := (((cap_int K).mul_const K).mul_const 3).const_mul (Fintype.card ι:ℝ)
  obtain ⟨h₁,h₂⟩ := continuous_cost hf hp hs
  have hj := hi.mono' h₁.aestronglyMeasurable (.of_forall fun y => (risk_caps hf hp ht y).1)
  refine ⟨hj,hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=best C f) (F':=bestChange C f) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_ hj h₂.aestronglyMeasurable ?_ hg ?_⟩
  · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    exact (continuous_cost hf hp (hh a ha).ordered).1.aestronglyMeasurable
  · exact .of_forall fun y a ha => (risk_caps hf hp (hh a ha) y).2
  · exact .of_forall fun y a ha =>
      best_deriv C hf y a (strictly_positive C hf hp y 0 a (hh a ha).ordered).ne'

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowDerivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def atBoundary (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) (x : ℝ) :=
  f x * rowPrice K (postAt C f t) x (val (C i) t x)
def withinCell (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) (x : ℝ) :=
  2*(C i).q*f x * rowSlope K (postAt C f t) x (val (C i) t x)
def singleChange (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) :=
  (∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
  (C i).vr * atBoundary C f K t i (right (C i) t) -
  (C i).vl * atBoundary C f K t i (left (C i) t)

theorem cell_formula [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (K : ℝ) (i : ι) :
    paymentSlope C f K t i + (∫ y, changeCell C f t i y) = singleChange C f K t i := by
  obtain ⟨_,hi,he⟩ := split_rows hf hp h i
  let c := C i
  have hu : IntegrableOn (push c f K t) (Ioc (left c t) (right c t)) :=
    (continuous_slice (effort_cont c hf K).2 t).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ (x) : withinCell C f K t i x = push (C i) f K t x + forceRow C f t i x :=
    (rowPush_eq _ _ _ _ _ _).symm
  have h₂ (x) : atBoundary C f K t i x = effort (C i) f K t x + lossRow C f t i x :=
    (rowCost_eq _ _ _ _ _ _).symm
  rw [he,paymentSlope,singleChange,traceTerm,slab]
  simp_rw [h₁,h₂,intervalIntegral.integral_of_le (h.ordered i).le]
  rw [integral_add hu hi]
  ring

def fitted (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) :=
  payment C f K t + estimation C f t

theorem moving_first_variation [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K) (∑ i, singleChange C f K t i) t := by
  obtain ⟨R,_,hd,hh⟩ := nearby C hf hs
  have h := hh t (Metric.mem_ball_self hd)
  have hi (i : ι) (_ : i ∈ Finset.univ) := (split_rows hf hp h i).1
  have he : (∫ y, bestChange C f t y) = ∑ i, ∫ y, changeCell C f t i y :=
    integral_finsetSum _ hi
  have hb := (pay_deriv C hf K t).add (differentiation hf hp hs).2.2
  rw [he,←Finset.sum_add_distrib] at hb
  simpa only [cell_formula hf hp h] using! hb

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowJoin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}
structure Joined (C : Fin (n+1) → Cell) : Prop where
  start : (C 0).vl = 0
  stop : (C (Fin.last n)).vr = 0
  meet : ∀ k : Fin n, (C k.castSucc).r = (C k.succ).l
  speed : ∀ k : Fin n, (C k.castSucc).vr = (C k.succ).vl

theorem common_cut (h : Joined C) (k : Fin n) (t : ℝ) :
    right (C k.castSucc) t = left (C k.succ) t := by
  rw [right,left,h.meet k,h.speed k]

theorem join_sum (h : Joined C) (u : Fin (n+1) → ℝ → ℝ) (t : ℝ) :
    (∑ i, ((C i).vr*u i (right (C i) t)-(C i).vl*u i (left (C i) t))) =
    ∑ k : Fin n, (C k.succ).vl *
      (u k.castSucc (left (C k.succ) t)-u k.succ (left (C k.succ) t)) := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i => (C i).vl*u i (left (C i) t)),
    h.start,h.stop,zero_mul,zero_mul,zero_add,add_zero,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [common_cut h,h.speed,mul_sub]

def jump (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :=
  let x := left (C k.succ) t
  rowPrice K (postAt C f t) x (val (C k.castSucc) t x) -
    rowPrice K (postAt C f t) x (val (C k.succ) t x)

theorem cut_variation (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K)
      ((∑ i, ∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
        ∑ k : Fin n, f (left (C k.succ) t)*(C k.succ).vl*jump C f K t k) t := by
  have he : (∑ i, singleChange C f K t i) =
      (∑ i, ∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
        ∑ k : Fin n, f (left (C k.succ) t)*(C k.succ).vl*jump C f K t k := by
    simp only [singleChange,add_sub_assoc,Finset.sum_add_distrib]
    rw [join_sum h (atBoundary C f K t) t]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold atBoundary jump;ring
  rw [←he]
  exact moving_first_variation hf hp hs K

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowKernel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def D (h y u : ℝ) := (1+(u-h)*(y-u))*gauss (y-u)
def E (h y u : ℝ) := (u-h)*gauss (y-u)

theorem follow (C : ι → Cell) (f : ℝ → ℝ) (q y t : ℝ) :
    receiver C f y q t = postAt C f t (y+t*q) ∧
    total C f y q t = total C f (y+t*q) 0 t := by
  simp only [postAt,receiver,linear,slab,inside,density,zed,total,mul_zero,add_zero,and_self]

theorem identify_D (c : Cell) (f : ℝ → ℝ) (q y t b : ℝ) :
    slab c (score c f y q b) t =
    ∫ x in left c t..right c t, D b (y+t*q) (val c t x)*f x := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [score,density,zed,D,mul_assoc]

theorem identify_E (c : Cell) (f : ℝ → ℝ) (q y t b x : ℝ) :
    inside c f y q b t x = E b (y+t*q) (val c t x)*f x := by
  simp only [inside,density,zed,E,mul_assoc]

variable {n : ℕ} {B : Fin (n+1) → Cell}
def jumpE (B : Fin (n+1) → Cell) (y b t : ℝ) (k : Fin n) :=
  let x := left (B k.succ) t
  E b y (val (B k.castSucc) t x) - E b y (val (B k.succ) t x)

def Hrow (B : Fin (n+1) → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  let b := postAt B f t y
  ((∑ j, ((B j).q-q)*(∫ x in left (B j) t..right (B j) t,
      D b y (val (B j) t x)*f x)) +
   ∑ k : Fin n, (B k.succ).vl*f (left (B k.succ) t)*jumpE B y b t k) /
    total B f y 0 t

theorem numerator_eq (h : Joined B) (f : ℝ → ℝ) (y q t : ℝ) :
    H B f y q t = Hrow B f (y+t*q) q t := by
  let b := postAt B f t (y+t*q)
  rw [H,(follow B f q y t).1,(follow B f q y t).2]
  unfold Hrow
  dsimp only
  congr 1
  rw [numerator,Finset.sum_add_distrib]
  simp_rw [identify_D]
  congr 1
  simp only [traceTerm]
  rw [join_sum h (fun j x => inside (B j) f y q b t x) t]
  exact Finset.sum_congr rfl fun k _ => by rw [identify_E,identify_E];unfold jumpE b;ring

theorem material (h : Joined B) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (B i) t < right (B i) t) (y q : ℝ) :
    HasDerivAt (fun a => postAt B f a (y+a*q) - a*q)
      (Hrow B f (y+t*q) q t) t := by
  rw [←numerator_eq h]
  exact (receiver_relative B hf y q t (strictly_positive B hf hp y q t hs).ne'
    ).congr_of_eventuallyEq (.of_forall fun a => by simp only [(follow B f q y a).1])

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {u v x l r A L d m : ℝ}

theorem near_gauss (y : ℝ) (ha : 1 ≤ A) (hl : 0 ≤ L)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (hd : |u-v| ≤ L/(1+|y|)) :
    gauss (y-u)*Real.exp (-(L*A)) ≤ gauss (y-v) := by
  have hp : 0 < A := by linarith
  have he : |y-(u+v)/2| ≤ (1+|y|)*A := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_add_le u v,abs_nonneg y]
  have h : |(u-v)*(y-(u+v)/2)| ≤ L*A := by
    rw [abs_mul]
    exact (mul_le_mul hd he (abs_nonneg _) (by positivity)).trans_eq
      (by have : 0 < 1+|y| := by positivity
          field_simp)
  rw [gauss,gauss,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp h).2]

theorem sector (_hl : l < r) (hd : 0 < d) (hw : d ≤ r-l)
    (he : x = l ∨ x = r) (y : ℝ) :
    ∃ a b : ℝ, l ≤ a ∧ a < b ∧ b ≤ r ∧ b-a = d/(1+|y|) ∧
    ∀ s ∈ Icc a b, |x-s| ≤ d/(1+|y|) := by
  let w := d/(1+|y|)
  have hp : 0 < w := by unfold w;positivity
  have hu : w ≤ r-l := (div_le_self hd.le (by simp)).trans hw
  rcases he with rfl|rfl
  · refine ⟨x,x+w,le_rfl,by linarith,by linarith,by unfold w;ring,?_⟩
    intro s hs
    change |x-s| ≤ w
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  · refine ⟨x-w,x,by linarith,by linarith,le_rfl,by unfold w;ring,?_⟩
    intro s hs
    change |x-s| ≤ w
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]

theorem edge_integral {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ u, 0 ≤ g u)
    (hl : l < r) (hd : 0 < d) (hw : d ≤ r-l) (he : x = l ∨ x = r)
    {b y : ℝ} (hh : ∀ s ∈ Icc l r, |x-s| ≤ d/(1+|y|) → b ≤ g s) :
    d/(1+|y|)*b ≤ ∫ s in l..r, g s := by
  obtain ⟨i,j,hi,hij,hj,hw',ht⟩ := sector hl hd hw he y
  have hh' : (∫ s in i..j, b) ≤ ∫ s in i..j, g s :=
    intervalIntegral.integral_mono_on hij.le intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun s hs => hh s ⟨hi.trans hs.1,hs.2.trans hj⟩ (ht s hs))
  rw [intervalIntegral.integral_const,smul_eq_mul,hw'] at hh'
  exact hh'.trans (intervalIntegral.integral_mono_interval hi hij.le hj
    (.of_forall hn) (hc.intervalIntegrable _ _))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowLikelihood -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem single_density (_hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t) (i : ι) (y : ℝ) :
    slab (C i) (density (C i) f y 0) t ≤ total C f y 0 t := by
  unfold total
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact intervalIntegral.integral_nonneg (hs j).le (fun x _ =>
    (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp x)).le)

def rateLimit (A L d m : ℝ) := (d * (Real.exp (-(L*A))*m))⁻¹

theorem boundary_likelihood (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {m d L : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hd' : d ≤ 1) (hl : 0 ≤ L) (i : ι)
    (hw : d ≤ right (C i) t - left (C i) t)
    (hm' : ∀ s ∈ Icc (left (C i) t) (right (C i) t), m ≤ f s)
    {x : ℝ} (he : x = left (C i) t ∨ x = right (C i) t)
    (hlip : ∀ s ∈ Icc (left (C i) t) (right (C i) t),
      |(C i).u x - (C i).u s| ≤ L*|x-s|) (y : ℝ) :
    gauss (y-val (C i) t x) / total C f y 0 t ≤ rateLimit R L d m * (1+|y|) := by
  haveI : Nonempty ι := ⟨i⟩
  have hn := strictly_positive C hf hp y 0 t h.ordered
  have hv : x ∈ Icc (left (C i) t) (right (C i) t) := by
    rcases he with he|he <;> rw [he]
    · exact left_mem_Icc.mpr (h.ordered i).le
    · exact right_mem_Icc.mpr (h.ordered i).le
  have hb : d/(1+|y|)*(gauss (y-val (C i) t x)*Real.exp (-(L*R))*m)
      ≤ slab (C i) (density (C i) f y 0) t := by
    apply edge_integral (continuous_slice (density_cont (C i) hf y 0) t)
      (fun s => (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp s)).le)
      (h.ordered i) hd hw he
    intro s hs hd''
    have hk : |val (C i) t x - val (C i) t s| ≤ L/(1+|y|) := by
      rw [val,val,add_sub_add_right_eq_sub]
      refine (hlip s hs).trans ((mul_le_mul_of_nonneg_left hd'' hl).trans ?_)
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hl hd') (by positivity)
    rw [density,zed,mul_zero,add_zero]
    exact mul_le_mul (near_gauss y h.large hl (size_fields (h.bound i x hv)).2.2.2.2.1
      (size_fields (h.bound i s hs)).2.2.2.2.1 hk) (hm' s hs) hm.le
      (mul_pos norm_pos (Real.exp_pos _)).le
  have hz := hb.trans (single_density hf hp h.ordered i y)
  have hv' : 0 < 1+|y| := by positivity
  have hq := Real.exp_pos (-(L*R))
  rw [rateLimit,div_le_iff₀ hn]
  field_simp at hz ⊢
  linarith only [hz]

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowGrowth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem local_lipschitz {u : ℝ → ℝ} {l r : ℝ} (hu : ContDiff ℝ 1 u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc l r, ∀ s ∈ Icc l r, |u x-u s| ≤ L*|x-s| := by
  have hh : Continuous (deriv u) := hu.continuous_deriv le_rfl
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro x hx s hs
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun a _ => hu.differentiable (by simpa using le_rfl) a)
      (fun a ha => (hL a ha).trans (le_abs_self _)) (convex_Icc l r) hs hx

theorem linear_growth (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (i : ι) (hc : ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, (x = left (C i) t ∨ x = right (C i) t) →
      ∀ y : ℝ, gauss (y-val (C i) t x)/total C f y 0 t ≤ B * (1+|y|) := by
  obtain ⟨K,_,hd,hh⟩ := nearby C hf hs
  have hw := hh t (Metric.mem_ball_self hd)
  let l := left (C i) t
  let r := right (C i) t
  have hl : l < r := hs i
  have hj : 0 < min (r-l) 1 := lt_min (sub_pos.mpr hl) zero_lt_one
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMinOn
    (nonempty_Icc.mpr hl.le) hf.continuousOn
  obtain ⟨L,hL,hu⟩ := local_lipschitz (l:=l) (r:=r) hc
  refine ⟨rateLimit K L (min (r-l) 1) (f a),?_,?_⟩
  · have := hp a
    unfold rateLimit
    positivity
  · intro x hx y
    have hm : x ∈ Icc l r := by
      rcases hx with hx|hx <;> rw [hx]
      · exact left_mem_Icc.mpr hl.le
      · exact right_mem_Icc.mpr hl.le
    exact boundary_likelihood hf hp hw (hp a) hj (min_le_right _ _) hL i
      (min_le_left _ _) (fun _ hs' => ha hs') hx (hu x hm) y

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowNearby -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def AtEnds (C : ι → Cell) (f : ℝ → ℝ) (i : ι) (B a : ℝ) :=
  ∀ x, (x = left (C i) a ∨ x = right (C i) a) →
    ∀ y : ℝ, gauss (y-val (C i) a x)/total C f y 0 a ≤ B * (1+|y|)

theorem nearby_ends (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (i : ι) (hc : ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 t, AtEnds C f i B a := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  let c := C i
  let l := left c t - 1
  let r := right c t + 1
  have hl : left c t < right c t := hs i
  have hm : l < r := by unfold l r;linarith
  let d := min ((right c t - left c t)/2) 1
  have hw : 0 < d := lt_min (by linarith) zero_lt_one
  have hw' : d < right c t-left c t := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMinOn
    (nonempty_Icc.mpr hm.le) hf.continuousOn
  obtain ⟨L,hL,hu⟩ := local_lipschitz (l:=l) (r:=r) hc
  have h₁ : Continuous (left c) := by unfold left cut;fun_prop
  have h₂ : Continuous (right c) := by unfold right cut;fun_prop
  have h₃ : ∀ᶠ a in 𝓝 t, l < left c a :=
    (isOpen_lt continuous_const h₁).eventually_mem (by change l < left c t;unfold l;linarith)
  have h₄ : ∀ᶠ a in 𝓝 t, right c a < r :=
    (isOpen_lt h₂ continuous_const).eventually_mem (by change right c t < r;unfold r;linarith)
  have h₅ : ∀ᶠ a in 𝓝 t, d < right c a-left c a :=
    (isOpen_lt continuous_const (h₂.sub h₁)).eventually_mem hw'
  refine ⟨rateLimit K L d (f b),?_,?_⟩
  · have := hp b
    unfold rateLimit
    positivity
  · filter_upwards [Metric.ball_mem_nhds t hd,h₃,h₄,h₅] with a ha h₆ h₇ h₈
    intro x hx y
    have hs' : Icc (left c a) (right c a) ⊆ Icc l r := Icc_subset_Icc h₆.le h₇.le
    have hn := (hh a ha).ordered i
    have hv : x ∈ Icc l r := by
      apply hs'
      rcases hx with hx|hx <;> rw [hx]
      · exact left_mem_Icc.mpr hn.le
      · exact right_mem_Icc.mpr hn.le
    exact boundary_likelihood hf hp (hh a ha) (hp b) hw (min_le_right _ _) hL i h₈.le
      (fun _ hy => hb (hs' hy)) hx (fun _ hy => hu x hv _ (hs' hy)) y

theorem every_end (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝 t, ∀ i, AtEnds C f i B a := by
  choose b hb h using fun i => nearby_ends hf hp hs i (hc i)
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => (hb i).le),?_⟩
  rw [eventually_all]
  intro i
  filter_upwards [h i] with a ha
  intro x hx y
  exact (ha x hx y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=b) (fun j _ => (hb j).le) (Finset.mem_univ i))
    (by positivity))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowScore -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def scoreK (R : ℝ) := 1+2*R^2

theorem score_abs {u b : ℝ} (hr : 1 ≤ R) (hu : |u| ≤ R) (hb : |b| ≤ R) (z : ℝ) :
    |1+(u-b)*(z-u)| ≤ scoreK R * (1+|z|) := by
  have hl : |u-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hz : |z-u| ≤ R*(1+|z|) := (abs_sub _ _).trans (by nlinarith [abs_nonneg z])
  have hp : 0 < R := by linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  unfold scoreK
  linarith only [abs_nonneg z,mul_le_mul hl hz (abs_nonneg _) (by positivity)]

theorem score_integral (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    {b : ℝ} (hb : |b| ≤ R) (i : ι) (y q : ℝ) :
    |slab (C i) (score (C i) f y q b) t| ≤
      scoreK R*(1+|y+t*q|)*total C f (y+t*q) 0 t := by
  let c := C i
  let k := scoreK R*(1+|y+t*q|)
  have hk : 0 ≤ k := by unfold k scoreK;positivity
  have hl : left c t ≤ right c t := (h.ordered i).le
  have hd : Continuous (fun x => k*density c f (y+t*q) 0 t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf _ _) _)
  have he : (∫ x in left c t..right c t, ‖score c f y q b t x‖) ≤
      ∫ x in left c t..right c t, k*density c f (y+t*q) 0 t x := by
    apply intervalIntegral.integral_mono_on hl
      ((score_cont c hf y q b t).norm.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
    intro x hx
    have hn : 0 < density c f y q t x := mul_pos
      (mul_pos norm_pos (Real.exp_pos _)) (hp _)
    have hh : density c f (y+t*q) 0 t x = density c f y q t x := by
      simp only [density,zed,mul_zero,add_zero]
    rw [Real.norm_eq_abs,score,abs_mul,abs_of_pos hn,hh]
    exact mul_le_mul_of_nonneg_right (score_abs h.large
      (size_fields (h.bound i x hx)).2.2.2.2.1 hb _) hn.le
  rw [intervalIntegral.integral_const_mul] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_density hf hp h.ordered i (y+t*q)) hk)
  refine le_trans ?_ he
  rw [slab,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem end_abs (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    {b B : ℝ} (hb : |b| ≤ R) (i : ι) (hc : AtEnds C f i B t) (y q : ℝ)
    {x : ℝ} (he : x = left (C i) t ∨ x = right (C i) t) :
    |inside (C i) f y q b t x| ≤
      2*R*(B*(1+|y+t*q|)*total C f (y+t*q) 0 t)*R := by
  haveI : Nonempty ι := ⟨i⟩
  have hx : x ∈ Icc (left (C i) t) (right (C i) t) := by
    rcases he with he|he <;> rw [he]
    · exact left_mem_Icc.mpr (h.ordered i).le
    · exact right_mem_Icc.mpr (h.ordered i).le
  obtain ⟨_,_,_,_,hu,hg⟩ := size_fields (h.bound i x hx)
  have ht : |val (C i) t x-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hk := (div_le_iff₀ (strictly_positive C hf hp (y+t*q) 0 t h.ordered)).mp
    (hc x he (y+t*q))
  have hd : 0 < gauss (y+t*q-val (C i) t x) := mul_pos norm_pos (Real.exp_pos _)
  rw [inside,density,zed,←mul_assoc,abs_mul,abs_mul,abs_of_pos hd]
  have hr : 0 < R := by linarith [h.large]
  exact mul_le_mul (mul_le_mul ht hk hd.le (by positivity)) hg (abs_nonneg _)
    (mul_nonneg (by positivity) (hd.le.trans hk))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowVelocity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def speedCap (R B q : ℝ) := (R+|q|)*scoreK R + 4*R^3*B

theorem one_cell_speed (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {B b : ℝ} (hb : |b| ≤ R) (i : ι)
    (he : AtEnds C f i B t) (y q : ℝ) :
    |((C i).q-q)*slab (C i) (score (C i) f y q b) t +
      traceTerm (C i) (inside (C i) f y q b) t| ≤
    speedCap R B q * (1+|y+t*q|) * total C f (y+t*q) 0 t := by
  obtain ⟨h₀,h₁,h₂,_⟩ := size_fields (h.bound i _ (left_mem_Icc.mpr (h.ordered i).le))
  have hr : 0 < R := by linarith [h.large]
  have hu := (abs_sub (C i).q q).trans (add_le_add h₀ le_rfl)
  have hl := end_abs hf hp h hb i he y q (Or.inl rfl)
  have hh := end_abs hf hp h hb i he y q (Or.inr rfl)
  have hi := score_integral hf hp h hb i y q
  rw [traceTerm]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hu hi (abs_nonneg _) (by positivity))
    (add_le_add (mul_le_mul h₂ hh (abs_nonneg _) hr.le)
      (mul_le_mul h₁ hl (abs_nonneg _) hr.le))).trans_eq ?_
  unfold speedCap
  ring

theorem velocity_bound [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {B : ℝ} (he : ∀ i, AtEnds C f i B t) (y q : ℝ) :
    |H C f y q t| ≤ (Fintype.card ι:ℝ) * speedCap R B q * (1+|y+t*q|) := by
  have hp' := strictly_positive C hf hp y q t h.ordered
  have hb : |receiver C f y q t| ≤ R := by
    rw [(follow C f q y t).1]
    exact receiver_bound hf hp h _
  rw [H,abs_div,abs_of_pos hp',div_le_iff₀ hp',(follow C f q y t).2,numerator]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    one_cell_speed hf hp h hb j (he j) y q)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem velocity_local [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (q : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a in 𝓝 t, (∀ j, left (C j) a < right (C j) a) ∧
      ∀ y, |receiver C f y q a| ≤ M ∧ |H C f y q a| ≤ M*(1+|y+a*q|) := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  obtain ⟨B,_,he⟩ := every_end hf hp hs hc
  let L := (Fintype.card ι:ℝ)*speedCap K B q
  refine ⟨max K L,(hh t (Metric.mem_ball_self hd)).large.trans (le_max_left _ _),?_⟩
  filter_upwards [Metric.ball_mem_nhds t hd,he] with a ha ha'
  refine ⟨(hh a ha).ordered,fun y => ⟨?_,?_⟩⟩
  · rw [(follow C f q y a).1]
    exact (receiver_bound hf hp (hh a ha) (y+a*q)).trans (le_max_left _ _)
  · exact (velocity_bound hf hp (hh a ha) ha' y q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowGaussianBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def absorb (K z : ℝ) := (2*K^2)*(1+|z|)^2*gauss z

theorem abs_int (K : ℝ) : Integrable (absorb K) := by
  have h₁ := (Transfer.normal_int 1).norm
  have h₂ := Transfer.normal_int 2
  refine (((integrable_gaussianPDFReal 0 1).add ((h₁.const_mul 2).add h₂)).const_mul
    (2*K^2)).congr (.of_forall fun z => ?_)
  have he : gauss z = gaussianPDFReal 0 1 z := by simpa using gauss_eq z 0
  simp only [Pi.add_apply,pow_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (gaussianPDFReal_nonneg _ _ _),absorb,he]
  rw [add_sq,sq_abs]
  ring

theorem gaussian_bounds {K e H z : ℝ} (hk : 1 ≤ K) (he : |e| ≤ K)
    (hh : |H| ≤ K*(1+|z|)) :
    ‖e*(1+e*z/2)*gauss z‖ ≤ absorb K z ∧ ‖e^2*gauss z‖ ≤ absorb K z ∧
    ‖-((1+e*z)*gauss z*H)‖ ≤ absorb K z ∧
    ‖-2*(e*gauss z*H)‖ ≤ absorb K z := by
  have hg : 0 < gauss z := mul_pos norm_pos (Real.exp_pos _)
  have hK : 0 < K := by linarith
  have h₁ : |1+e*z| ≤ 2*K*(1+|z|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg z),abs_nonneg z]
  have h₂ : |1+e*z/2| ≤ 2*K*(1+|z|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg z),abs_nonneg z]
  have h₃ : |e| ≤ K*(1+|z|) := he.trans (le_mul_of_one_le_right hK.le (by simp))
  have h₄ : |e| ≤ 2*K*(1+|z|) := h₃.trans (by nlinarith [abs_nonneg z])
  simp only [Real.norm_eq_abs,abs_neg,abs_mul,abs_pow,abs_of_pos hg,absorb]
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)) hg.le
      ).trans_eq (by ring)
  · have hs := mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hs hg.le).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hg.le) hh (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right h₃ hg.le) hh (abs_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowDirection -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def gap (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  v+t*q-receiver C f (v+z) q t
def rowI (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  gap C f v q t z * (1+gap C f v q t z*z/2)*gauss z
def rowII (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  (1+gap C f v q t z*z)*gauss z * H C f (v+z) q t
def valueI (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  (gap C f v q t z)^2 * gauss z
def valueII (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  gap C f v q t z * gauss z * H C f (v+z) q t

theorem H_cont [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (q : ℝ) :
    Continuous (fun y => H C f y q t) := by
  have hr : Continuous (fun y => receiver C f y q t) := by
    simp_rw [(fun y => (follow C f q y t).1)]
    exact (posterior_continuous hf hp hs).comp (continuous_id.add continuous_const)
  unfold H
  refine Continuous.div₀ ?_ ?_ fun y => (strictly_positive C hf hp y q t hs).ne'
  · refine continuous_finsetSum Finset.univ fun i _ => Continuous.add
      (continuous_const.mul ?_) ?_
    · have := (C i).hu
      apply continuous_slab _ _ (g:=fun y => score (C i) f y q (receiver C f y q t))
      unfold score density zed val gauss
      fun_prop
    · unfold traceTerm inside density zed gauss
      fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => density (C i) f y q)
    unfold density zed gauss val
    fun_prop

theorem gap_deriv [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    HasDerivAt (fun a => gap C f v q a z) (-H C f (v+z) q t) t := by
  have hd := receiver_relative C hf (v+z) q t (strictly_positive C hf hp _ _ _ hs).ne'
  exact (hd.fun_neg.const_add v).congr_of_eventuallyEq
    (.of_forall fun a => by simp only [gap];ring)

theorem integrand_derivs [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    HasDerivAt (fun a => rowI C f v q a z) (-rowII C f v q t z) t ∧
    HasDerivAt (fun a => valueI C f v q a z) (-2*valueII C f v q t z) t := by
  have hd := gap_deriv hf hp hs v q z
  constructor
  · refine HasDerivAt.congr_deriv (by simpa only [] using! (hd.fun_mul (((hd.mul_const z).div_const 2).const_add 1)).mul_const (gauss z)) ?_
    unfold rowII
    ring
  · refine HasDerivAt.congr_deriv ((hd.pow 2).mul_const (gauss z)) ?_
    unfold valueII
    ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowRowBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem uniform_row [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ a ∈ Metric.ball t δ,
      (∀ j, left (C j) a < right (C j) a) ∧
      ∀ z, ‖rowI C f v q a z‖ ≤ absorb K z ∧ ‖valueI C f v q a z‖ ≤ absorb K z ∧
      ‖-rowII C f v q a z‖ ≤ absorb K z ∧ ‖-2*valueII C f v q a z‖ ≤ absorb K z := by
  obtain ⟨M,hM,hh⟩ := velocity_local hf hp hs hc q
  let B := max M (|v+t*q|+1)
  have hv : ∀ᶠ a in 𝓝 t, |v+a*q| < |v+t*q|+1 :=
    (isOpen_lt (show Continuous (fun a : ℝ => |v+a*q|) by fun_prop)
      continuous_const).eventually_mem (by change |v+t*q| < |v+t*q|+1;linarith)
  have hb : M ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := hM.trans hb
  refine ⟨B*(1+B),?_⟩
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [hh,hv] with a ha hv'
  refine ⟨ha.1,?_⟩
  intro z
  have hu : |v+a*q| ≤ B := hv'.le.trans (le_max_right _ _)
  have he : |gap C f v q a z| ≤ B*(1+B) := by
    refine (abs_sub _ _).trans ?_
    nlinarith [(ha.2 (v+z)).1]
  have hd : |H C f (v+z) q a| ≤ B*(1+B)*(1+|z|) := by
    refine (ha.2 (v+z)).2.trans ?_
    have h₃ : |v+z+a*q| ≤ B+|z| := by
      rw [show v+z+a*q = v+a*q+z by ring]
      exact (abs_add_le _ _).trans (add_le_add hu le_rfl)
    refine (mul_le_mul hb (add_le_add le_rfl h₃) (by positivity) (by linarith)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [abs_nonneg z]
  exact gaussian_bounds (by nlinarith) he hd

theorem column_cont [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q : ℝ) :
    Continuous (rowI C f v q t) ∧ Continuous (valueI C f v q t) ∧
    Continuous (rowII C f v q t) ∧ Continuous (valueII C f v q t) := by
  have hr : Continuous (fun y => receiver C f (v+y) q t) := by
    simp_rw [(fun y => (follow C f q (v+y) t).1)]
    exact (posterior_continuous hf hp hs).comp
      (show Continuous (fun z : ℝ => v+z+t*q) by fun_prop)
  have he : Continuous (gap C f v q t) := continuous_const.sub hr
  have hH : Continuous (fun y => H C f (v+y) q t) :=
    (H_cont hf hp hs q).comp (continuous_const.add continuous_id)
  have hg : Continuous gauss := by unfold gauss;fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · unfold rowI;fun_prop
  · unfold valueI;fun_prop
  · unfold rowII;fun_prop
  · unfold valueII;fun_prop

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowSpeedBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem speed_major [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    ∃ K, ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), (∀ j, left (C j) p.1 < right (C j) p.1) ∧
      ∀ z, ‖rowII C f p.2 q p.1 z‖ ≤ absorb K z ∧
        ‖valueII C f p.2 q p.1 z‖ ≤ absorb K z := by
  obtain ⟨M,hM,hh⟩ := velocity_local hf hp hs hc q
  let B := max M (|v+t*q|+1)
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), |p.2+p.1*q| < |v+t*q|+1 :=
    (isOpen_lt (show Continuous (fun p : ℝ × ℝ => |p.2+p.1*q|) by fun_prop)
      continuous_const).eventually_mem (by change |v+t*q| < |v+t*q|+1;linarith)
  have hb : M ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := hM.trans hb
  have h₂ : 0 ≤ B := zero_le_one.trans h₁
  have h₃ := le_mul_of_one_le_left h₂ h₁
  refine ⟨B*(1+B),?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hh,hv] with p ha hv'
  refine ⟨ha.1,?_⟩
  intro z
  have hu : |p.2+p.1*q| ≤ B := hv'.le.trans (le_max_right _ _)
  have he : |gap C f p.2 q p.1 z| ≤ B*(1+B) := by
    refine (abs_sub _ _).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add hu (((ha.2 (p.2+z)).1.trans hb).trans h₃)
  have hd : |H C f (p.2+z) q p.1| ≤ B*(1+B)*(1+|z|) := by
    refine (ha.2 (p.2+z)).2.trans ?_
    have h₄ : |p.2+z+p.1*q| ≤ B+|z| := by
      rw [show p.2+z+p.1*q = p.2+p.1*q+z by ring]
      exact (abs_add_le _ _).trans (add_le_add hu le_rfl)
    refine (mul_le_mul hb (add_le_add le_rfl h₄) (by positivity) h₂).trans ?_
    rw [mul_assoc,←add_assoc,mul_add (1+B) 1,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right h₂))) h₂
  have h₅ : 1 ≤ B*(1+B) := one_le_mul_of_one_le_of_one_le h₁ (le_add_of_nonneg_right h₂)
  have ht := (gaussian_bounds h₅ he hd).2.2
  refine ⟨by simpa only [norm_neg] using! ht.1,?_⟩
  have hw := ht.2
  rw [norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hw
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hw

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowRowIntegral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem integral_derivs [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    HasDerivAt (fun a => ∫ z, rowI C f v q a z) (-(∫ z, rowII C f v q t z)) t ∧
    HasDerivAt (fun a => ∫ z, valueI C f v q a z) (-2*(∫ z, valueII C f v q t z)) t := by
  obtain ⟨K,δ,hd,hh⟩ := uniform_row hf hp hs hc v q
  have hj := (hh t (Metric.mem_ball_self hd)).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := column_cont hf hp hs v q
  have hu := abs_int K
  constructor
  · rw [←integral_neg]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=rowI C f v q) (F':=fun a z => -rowII C f v q a z) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_
      (hu.mono' h₁.aestronglyMeasurable (.of_forall fun z => (hj z).1))
      h₃.neg.aestronglyMeasurable ?_ hu ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
      exact (column_cont hf hp (hh a ha).1 v q).1.aestronglyMeasurable
    · exact .of_forall fun z a ha => ((hh a ha).2 z).2.2.1
    · exact .of_forall fun z a ha => (integrand_derivs hf hp (hh a ha).1 v q z).1
  · rw [←integral_const_mul]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=valueI C f v q) (F':=fun a z => -2*valueII C f v q a z) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_
      (hu.mono' h₂.aestronglyMeasurable (.of_forall fun z => (hj z).2.1))
      (continuous_const.mul h₄).aestronglyMeasurable ?_ hu ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
      exact (column_cont hf hp (hh a ha).1 v q).2.1.aestronglyMeasurable
    · exact .of_forall fun z a ha => ((hh a ha).2 z).2.2.2
    · exact .of_forall fun z a ha => (integrand_derivs hf hp (hh a ha).1 v q z).2

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowAlong -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem pair_gap (C : ι → Cell) (f : ℝ → ℝ) (v q a z : ℝ) :
    gap C f v q a z = v+a*q-postAt C f a (v+a*q+z) := by
  rw [gap,(follow C f q (v+z) a).1,show v+z+a*q = v+a*q+z by ring]

theorem row_shift (C : ι → Cell) (f : ℝ → ℝ) (v q a K x : ℝ) :
    rowSlope K (postAt C f a) x (v+a*q) =
      K*(v+a*q-x) + ∫ z, rowI C f v q a z := by
  rw [rowSlope,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [rowI,pair_gap,add_sub_cancel_left]

theorem charge_shift (C : ι → Cell) (f : ℝ → ℝ) (v q a K x : ℝ) :
    rowPrice K (postAt C f a) x (v+a*q) =
      K*(v+a*q-x)^2 + ∫ z, valueI C f v q a z := by
  rw [rowPrice,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [valueI,pair_gap,add_sub_cancel_left]

theorem fixed_point [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x v q : ℝ) :
    HasDerivAt (fun a => rowSlope K (postAt C f a) x (v+a*q))
      (K*q - ∫ z, rowII C f v q t z) t ∧
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (v+a*q))
      (2*(K*(v+t*q-x)*q - ∫ z, valueII C f v q t z)) t := by
  have hv : HasDerivAt (fun a => v+a*q-x) q t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).mul_const q).const_add v).sub_const x)
  obtain ⟨h₁,h₂⟩ := integral_derivs hf hp hs hc v q
  simp_rw [row_shift,charge_shift]
  constructor
  · exact (hv.const_mul K).add h₁
  · convert (((hv.pow 2).const_mul K).add h₂) using 1
    ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowResponse -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def gRow (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t v q : ℝ) :=
  K*q - ∫ y, D (postAt C f t y) y (v+t*q)*Hrow C f y q t
def bRow (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t x v q : ℝ) :=
  K*(v+t*q-x)*q - ∫ y, E (postAt C f t y) y (v+t*q)*Hrow C f y q t

theorem shift_D (h : Joined C) (f : ℝ → ℝ) (v q a K : ℝ) :
    gRow C f K a v q = K*q - ∫ z, rowII C f v q a z := by
  rw [gRow,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [rowII,numerator_eq h,pair_gap,show v+z+a*q = v+a*q+z by ring]
  simp only [D,add_sub_cancel_left]

theorem shift_E (h : Joined C) (f : ℝ → ℝ) (x v q a K : ℝ) :
    bRow C f K a x v q = K*(v+a*q-x)*q - ∫ z, valueII C f v q a z := by
  rw [bRow,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [valueII,numerator_eq h,pair_gap,show v+z+a*q = v+a*q+z by ring]
  simp only [E,add_sub_cancel_left]

theorem moving_gradient (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x v q : ℝ) :
    HasDerivAt (fun a => rowSlope K (postAt C f a) x (v+a*q))
      (gRow C f K t v q) t ∧
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (v+a*q))
      (2*bRow C f K t x v q) t := by
  rw [shift_D h,shift_E h]
  exact fixed_point hf hp hs hc K x v q

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowParam -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem param_int {F G : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ∀ᶠ a in 𝓝 t, Continuous (F a) ∧
      (∀ x, ContinuousAt (Function.uncurry G) (a,x)) ∧
      (∀ x, HasDerivAt (fun b => F b x) (G a x) a)) (l r : ℝ) :
    HasDerivAt (fun a => ∫ x in Ioc l r, F a x) (∫ x in Ioc l r, G t x) t := by
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp hu
  have hd' := half_pos hd
  have hco : ContinuousOn (Function.uncurry G) (Metric.closedBall t (δ/2) ×ˢ Icc l r) := by
    rintro ⟨a,x⟩ ha
    have hx : a ∈ Metric.ball t δ := lt_of_le_of_lt ha.1 (half_lt_self hd)
    exact ((hh hx).2.1 x).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t (δ/2)).prod isCompact_Icc).exists_bound_of_continuousOn hco
  have hb : ∀ᵐ x ∂volume.restrict (Ioc l r), ∀ a ∈ Metric.ball t (δ/2), ‖G a x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx a ha
    exact hB (a,x) ⟨Metric.ball_subset_closedBall ha,Ioc_subset_Icc_self hx⟩
  have hc : Continuous (G t) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g:=Function.uncurry G) (f:=fun z => (t,z))
        (hu.self_of_nhds.2.1 x) (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=F) (F':=G) (x₀:=t) (Metric.ball_mem_nhds _ hd')
    (hu.mono fun _ e => e.1.aestronglyMeasurable)
    (hu.self_of_nhds.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hc.aestronglyMeasurable hb (integrable_const B)
    (.of_forall fun x a ha => (hh (Metric.ball_subset_ball (half_le_self hd.le) ha)).2.2 x)).2

abbrev Rows (n : ℕ) := Fin (n+1) → ℝ → ℝ
def pairing (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (u v : Rows n) :=
  ∑ i, ∫ x in left (C i) t..right (C i) t, u i x*v i x*f x
def Gfield (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : Fin (n+1)) (x : ℝ) :=
  rowSlope K (postAt C f a) x (val (C i) a x)
def gfield (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : Fin (n+1)) (x : ℝ) :=
  gRow C f K a ((C i).u x) (C i).q
def fieldQ (C : Fin (n+1) → Cell) (i : Fin (n+1)) (_ : ℝ) := (C i).q

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowJoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_both {g : ℝ × ℝ → ℝ → ℝ} (c : Cell)
    (hc : Continuous (Function.uncurry g)) :
    Continuous (fun p : ℝ × ℝ => ∫ x in left c p.1..right c p.1, g p x) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => left c p.1) := by unfold left cut;fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => right c p.1) := by unfold right cut;fun_prop
  have h (s : ℝ × ℝ → ℝ) (hs : Continuous s) :
      Continuous (fun p => ∫ x in (0:ℝ)..s p, g p x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hs
  refine (h _ h₂).fun_sub (h _ h₁) |>.congr ?_
  intro p
  have cc : Continuous (g p) := hc.comp (continuous_const.prodMk continuous_id)
  have hi (a b : ℝ) := cc.intervalIntegrable (μ:=volume) a b
  change _ - _ = _
  rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem continuous_posterior [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (y : ℝ) :
    ContinuousAt (Function.uncurry (postAt C f)) (t,y) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => linear C f p.2 0 0 p.1) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both (C i) (g:=fun p x => inside (C i) f p.2 0 0 p.1 x)
    unfold Function.uncurry inside density zed gauss val
    fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => total C f p.2 0 p.1) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both (C i) (g:=fun p x => density (C i) f p.2 0 p.1 x)
    unfold Function.uncurry density zed gauss val
    fun_prop
  exact h₁.continuousAt.div h₂.continuousAt (strictly_positive C hf hp y 0 t hs).ne'

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowStationary -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem row_deriv {b : ℝ → ℝ} {L : ℝ} (hb : Continuous b) (hl : 0 ≤ L)
    (hg : ∀ y, |b y| ≤ 2*|y|+L) (K x v : ℝ) :
    HasDerivAt (rowPrice K b x) (2*rowSlope K b x v) v := by
  have he : rowPrice K b x = fun u => K*(u-x)^2 + Wits.Gaussian.R b u := by
    funext u
    rw [rowPrice,translated u hb.measurable]
    simp only [gauss_eq]
  rw [he]
  have h₁ := ((((hasDerivAt_id' v).sub_const x).pow 2).const_mul K)
  have h₂ := risk_derivative hb hl hg v
  have hid : unitFactor * (∫ y, riskD b v y) =
      2*(∫ y, (v-b y)*(1+(v-b y)*(y-v)/2)*gauss (y-v)) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [riskD,W,gauss,neg_div]
    ring
  rw [hid] at h₂
  convert h₁.add h₂ using 1
  unfold rowSlope
  ring

theorem row_gradient [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K x v : ℝ) :
    HasDerivAt (rowPrice K (postAt C f t) x) (2*rowSlope K (postAt C f t) x v) v := by
  obtain ⟨B,_,hd,hh⟩ := nearby C hf hs
  have h := hh t (Metric.mem_ball_self hd)
  exact row_deriv (posterior_continuous hf hp hs) (zero_le_one.trans h.large)
    (fun y => (receiver_bound hf hp h y).trans (le_add_of_nonneg_left (by positivity))) _ _ _

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowMeanValue -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

theorem between {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x) (a b : ℝ) :
    ∃ w, min a b ≤ w ∧ w ≤ max a b ∧ g b-g a = (b-a)*d w := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun x _ => hd x)
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨w,hw.1.le,hw.2.le,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]⟩
  · subst b;exact ⟨a,by simp⟩
  · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun x _ => hd x)
    rw [min_eq_right h.le,max_eq_left h.le]
    refine ⟨w,hw.1.le,hw.2.le,?_⟩
    rw [show b-a = -(a-b) by ring,he,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring

theorem two_changes {G D : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {a s r : ℝ}
    (h₁ : HasDerivAt (fun t => G t (v a)) s a)
    (h₂ : HasDerivAt v r a)
    (hd : ∀ᶠ t in 𝓝 a, ∀ u, HasDerivAt (G t) (D t u) u)
    (hc : ContinuousAt (Function.uncurry D) (a,v a)) :
    HasDerivAt (fun t => G t (v t)) (s + r*D a (v a)) a := by
  have hw (t : ℝ) : ∃ w, min (v a) (v t) ≤ w ∧ w ≤ max (v a) (v t) ∧
      ((∀ u, HasDerivAt (G t) (D t u) u) → G t (v t)-G t (v a) = (v t-v a)*D t w) := by
    by_cases h : ∀ u, HasDerivAt (G t) (D t u) u
    · obtain ⟨w,h₃,h₄,h₅⟩ := between h (v a) (v t)
      exact ⟨w,h₃,h₄,fun _ => h₅⟩
    · exact ⟨v a,min_le_left _ _,le_max_left _ _,fun H => (h H).elim⟩
  choose w hmin hmax he using hw
  have ht := h₂.continuousAt.tendsto
  have hw' : Tendsto w (𝓝 a) (𝓝 (v a)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ hmin hmax
    · simpa using (tendsto_const_nhds (x:=v a)).min ht
    · simpa using (tendsto_const_nhds (x:=v a)).max ht
  have hq : Tendsto (fun t => D t (w t)) (𝓝 a) (𝓝 (D a (v a))) :=
    hc.tendsto.comp (tendsto_id.prodMk_nhds hw')
  rw [hasDerivAt_iff_tendsto_slope] at h₁ h₂ ⊢
  refine (h₁.add (h₂.mul (hq.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with t ht'
  simp only [slope_def_field]
  rw [show G t (v t) = (v t-v a)*D t (w t) + G t (v a) from
    sub_eq_iff_eq_add.mp (he t ht')]
  ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowJointSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_slope [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K x v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) x p.2) (t,v) := by
  obtain ⟨B,δ,hd,hh⟩ := nearby C hf hs
  let A := B+(|v|+1)
  have ha : 1 ≤ A := le_trans (hh t (Metric.mem_ball_self hd)).large
    (le_add_of_nonneg_right (by positivity))
  have hw : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), Window C f B p.1 ∧ |p.2| ≤ |v|+1 := by
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), p.1 ∈ Metric.ball t δ :=
      continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds t hd)
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), |p.2| < |v|+1 :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simp)
    filter_upwards [h₁,h₂] with p h₁ h₂ using ⟨hh _ h₁,h₂.le⟩
  have hi : ContinuousAt (fun p : ℝ × ℝ => ∫ z, rowI C f p.2 0 p.1 z) (t,v) := by
    refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => rowI C f p.2 0 p.1)
      ?_ ?_ (abs_int A) ?_
    · filter_upwards [hw] with p h
      exact (column_cont hf hp h.1.ordered p.2 0).1.aestronglyMeasurable
    · filter_upwards [hw] with p h
      apply Eventually.of_forall
      intro z
      have he : |gap C f p.2 0 p.1 z| ≤ A := by
        simp only [gap,mul_zero,add_zero]
        rw [show A = |v|+1+B by unfold A;ring]
        exact (abs_sub _ _).trans (add_le_add h.2 (receiver_bound hf hp h.1 _))
      exact (gaussian_bounds (z:=z) (H:=0) ha he
        (by rw [abs_zero];exact mul_nonneg (by linarith) (by positivity))).1
    · apply Eventually.of_forall
      intro z
      have hl : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2+z)) (t,v) := by fun_prop
      have hu : ContinuousAt (fun p : ℝ × ℝ => postAt C f p.1 (p.2+z)) (t,v) :=
        ContinuousAt.comp (g:=Function.uncurry (postAt C f)) (f:=fun p : ℝ × ℝ => (p.1,p.2+z)) (continuous_posterior hf hp hs (v+z)) hl
      have he : ContinuousAt (fun p : ℝ × ℝ => gap C f p.2 0 p.1 z) (t,v) := by
        simp only [gap,add_zero,mul_zero]
        exact continuous_snd.continuousAt.sub hu
      exact (he.mul (continuousAt_const.add
        ((he.mul continuousAt_const).div_const _))).mul continuousAt_const
  have hz (p : ℝ × ℝ) : rowSlope K (postAt C f p.1) x p.2 =
      K*(p.2-x)+(∫ z, rowI C f p.2 0 p.1 z) := by
    simpa only [mul_zero,add_zero] using row_shift C f p.2 0 p.1 K x
  simp_rw [hz]
  exact (continuousAt_const.mul (continuous_snd.continuousAt.sub continuousAt_const)).add hi

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowPartial -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem cut_speed (c s t : ℝ) : HasDerivAt (cut c s) s t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const s).const_add c)

theorem polynomial_step (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x c s : ℝ) (i : Fin (n+1)) :
    let w := cut c s t
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (val (C i) a (cut c s a)))
      (2*bRow C f K t x ((C i).u w) (C i).q +
        deriv (C i).u w*s*(2*rowSlope K (postAt C f t) x (val (C i) t w))) t := by
  let q := (C i).q
  let u := (C i).u
  let w := cut c s t
  have hu : HasDerivAt (fun a => u (cut c s a)) (deriv u w*s) t :=
    (((hc i).differentiable (by simpa [Function.comp_def] using le_rfl) w).hasDerivAt).comp t (cut_speed c s t)
  refine two_changes (G:=fun a v => rowPrice K (postAt C f a) x (v+a*q))
    (D:=fun a v => 2*rowSlope K (postAt C f a) x (v+a*q))
    (moving_gradient h hf hp hs hc K x (u w) q).2 hu ?_ ?_
  · obtain ⟨_,δ,hd,hh⟩ := nearby C hf hs
    filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    intro v
    simpa only [mul_one] using!
      (row_gradient hf hp (hh a ha).ordered K x (v+a*q)).comp v
        ((hasDerivAt_id' v).add_const (a*q))
  · have hl : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2+p.1*q)) (t,u w) := by fun_prop
    exact continuousAt_const.mul (ContinuousAt.comp
      (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) x p.2)
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q))
      (continuous_slope hf hp hs K x (u w+t*q)) hl)

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowState -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem state_term {V X : ℝ → ℝ} {w s : ℝ} (hv : HasDerivAt V w t)
    (hx : HasDerivAt X s t) (K : ℝ) :
    HasDerivAt (fun a => K*((V a-X a)^2-(V a-X t)^2)) (-2*K*(V t-X t)*s) t := by
  refine HasDerivAt.congr_deriv ((((hv.fun_sub hx).fun_pow 2).fun_sub ((hv.sub_const (X t)).fun_pow 2)).const_mul K) ?_
  ring

theorem varying_row (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K c s : ℝ) (i : Fin (n+1)) :
    let w := cut c s t
    HasDerivAt (fun a => rowPrice K (postAt C f a) (cut c s a) (val (C i) a (cut c s a)))
      (2*bRow C f K t w ((C i).u w) (C i).q +
        deriv (C i).u w*s*(2*rowSlope K (postAt C f t) w (val (C i) t w)) +
        -2*K*(val (C i) t w-w)*s) t := by
  let X := cut c s
  have hx := cut_speed c s t
  have hu := (((hc i).differentiable (by simpa using le_rfl) (X t)).hasDerivAt).comp t hx
  have hv : HasDerivAt (fun a => val (C i) a (X a))
      (deriv (C i).u (X t)*s+1*(C i).q) t :=
    hu.add ((hasDerivAt_id' t).mul_const (C i).q)
  refine ((polynomial_step h hf hp hs hc K (X t) c s i).add
    (state_term hv hx K)).congr_of_eventuallyEq (.of_forall ?_)
  intro a
  simp only [Pi.add_apply,rowPrice,X]
  ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowJump -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def bCut (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :=
  let i := k.castSucc
  let j := k.succ
  let x := left (C j) t
  let v := (C j).vl
  K*(val (C j) t x - val (C i) t x)*v +
    bRow C f K t x ((C i).u x) (C i).q - bRow C f K t x ((C j).u x) (C j).q +
    v*(rowSlope K (postAt C f t) x (val (C i) t x) * deriv (C i).u x -
       rowSlope K (postAt C f t) x (val (C j) t x) * deriv (C j).u x)

theorem jump_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    HasDerivAt (fun a => jump C f K a k) (2*bCut C f K t k) t := by
  have hd := varying_row h hf hp hs hc K (C k.succ).l (C k.succ).vl
  refine HasDerivAt.congr_deriv ((hd k.castSucc).sub (hd k.succ)) ?_
  unfold bCut left
  dsimp only
  ring

theorem half_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    deriv (fun a => jump C f K a k) t/2 = bCut C f K t k := by
  rw [(jump_rate h hf hp hs hc K k).deriv]
  ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowContinuousH -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem along_slab {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → ℝ → ℝ} {a : X → ℝ} (c : Cell)
    (hc : Continuous (Function.uncurry g)) (ha : Continuous a) :
    Continuous (fun p => ∫ x in left c (a p)..right c (a p), g p x) := by
  have h₁ : Continuous (fun p => left c (a p)) := by unfold left cut;fun_prop
  have h₂ : Continuous (fun p => right c (a p)) := by unfold right cut;fun_prop
  have h (s : X → ℝ) (hs : Continuous s) :
      Continuous (fun p => ∫ x in (0:ℝ)..s p, g p x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hs
  refine (h _ h₂).fun_sub (h _ h₁) |>.congr ?_
  intro p
  have cc : Continuous (g p) := hc.comp (continuous_const.prodMk continuous_id)
  have hi (a b : ℝ) := cc.intervalIntegrable (μ:=volume) a b
  change _ - _ = _
  rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem velocity_joint [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (q y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => H C f p.2 q p.1) (t,y) := by
  let P := fun p : ℝ × ℝ => total C f p.2 q p.1
  let N := fun r : (ℝ × ℝ) × ℝ => numerator C f r.1.2 q r.2 r.1.1
  have hr : ContinuousAt (fun p : ℝ × ℝ => receiver C f p.2 q p.1) (t,y) := by
    simp_rw [(fun p : ℝ × ℝ => (follow C f q p.2 p.1).1)]
    exact ContinuousAt.comp (g:=Function.uncurry (postAt C f))
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q)) (continuous_posterior hf hp hs (y+t*q))
      (by fun_prop)
  have hp' : Continuous P := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both _ (g:=fun p x => density (C i) f p.2 q p.1 x)
    unfold Function.uncurry density zed gauss val
    fun_prop
  have hn : Continuous N := by
    refine continuous_finsetSum Finset.univ fun i _ =>
      Continuous.add (continuous_const.mul ?_) ?_
    · have := (C i).hu
      apply along_slab (C i) (a:=fun r : (ℝ × ℝ) × ℝ => r.1.1)
        (g:=fun r x => score (C i) f r.1.2 q r.2 r.1.1 x)
      · unfold Function.uncurry score density zed gauss val
        fun_prop
      · fun_prop
    · have := (C i).hu
      unfold traceTerm inside density zed gauss val left right cut
      fun_prop
  exact (hn.continuousAt.comp (f:=fun p : ℝ × ℝ => (p,receiver C f p.2 q p.1))
    (continuousAt_id.prodMk hr)).div hp'.continuousAt (strictly_positive C hf hp y q t hs).ne'

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowRateCont -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem motion_point [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => rowII C f p.2 q p.1 z) (t,v) ∧
    ContinuousAt (fun p : ℝ × ℝ => valueII C f p.2 q p.1 z) (t,v) := by
  have hg : ContinuousAt (fun p : ℝ × ℝ => gap C f p.2 q p.1 z) (t,v) := by
    simp only [pair_gap]
    refine ContinuousAt.sub (by fun_prop) ?_
    exact ContinuousAt.comp (g:=Function.uncurry (postAt C f))
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q+z))
      (continuous_posterior hf hp hs (v+t*q+z)) (by fun_prop)
  have hh : ContinuousAt (fun p : ℝ × ℝ => H C f (p.2+z) q p.1) (t,v) :=
    ContinuousAt.comp (g:=fun p : ℝ × ℝ => H C f p.2 q p.1)
      (f:=fun p : ℝ × ℝ => (p.1,p.2+z)) (velocity_joint hf hp hs q (v+z)) (by fun_prop)
  exact ⟨((continuousAt_const.add (hg.mul continuousAt_const)).mul continuousAt_const).mul hh,
     (hg.mul continuousAt_const).mul hh⟩

theorem motion_both [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (v q : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ z, rowII C f p.2 q p.1 z) (t,v) ∧
    ContinuousAt (fun p : ℝ × ℝ => ∫ z, valueII C f p.2 q p.1 z) (t,v) := by
  obtain ⟨K,hu⟩ := speed_major hf hp hs hc v q
  constructor
  · refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => rowII C f p.2 q p.1)
      ?_ ?_ (abs_int K) (.of_forall fun z => (motion_point hf hp hs v q z).1)
    · filter_upwards [hu] with p h
      exact (column_cont hf hp h.1 p.2 q).2.2.1.aestronglyMeasurable
    · filter_upwards [hu] with p h using .of_forall fun z => (h.2 z).1
  · refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => valueII C f p.2 q p.1)
      ?_ ?_ (abs_int K) (.of_forall fun z => (motion_point hf hp hs v q z).2)
    · filter_upwards [hu] with p h
      exact (column_cont hf hp h.1 p.2 q).2.2.2.aestronglyMeasurable
    · filter_upwards [hu] with p h using .of_forall fun z => (h.2 z).2

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowAtBoundary -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem joint_g (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K q v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gRow C f K p.1 p.2 q) (t,v) := by
  simp_rw [shift_D h]
  exact continuousAt_const.sub (motion_both hf hp hs hc v q).1

theorem along_b (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (i : Fin (n+1)) {X : ℝ → ℝ} (hx : Continuous X) :
    ContinuousAt (fun a => bRow C f K a (X a) ((C i).u (X a)) (C i).q) t := by
  simp_rw [shift_E h]
  have := (C i).hu
  refine ContinuousAt.sub (by fun_prop) ?_
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => ∫ z, valueII C f p.2 (C i).q p.1 z)
    (f:=fun a => (a,(C i).u (X a)))
    (motion_both hf hp hs hc ((C i).u (X t)) (C i).q).2 (by fun_prop)

theorem along_slope (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (K : ℝ) (i : Fin (n+1)) {X : ℝ → ℝ} (hx : Continuous X) :
    ContinuousAt (fun a => rowSlope K (postAt C f a) (X a) (val (C i) a (X a))) t := by
  have hv : Continuous (fun a => val (C i) a (X a)) :=
    ((C i).hu.comp hx).add (continuous_id.mul continuous_const)
  have he (a : ℝ) : rowSlope K (postAt C f a) (X a) (val (C i) a (X a)) =
      rowSlope K (postAt C f a) 0 (val (C i) a (X a)) - K*X a := by
    unfold rowSlope;ring
  simp_rw [he]
  refine ContinuousAt.sub ?_ (continuousAt_const.mul hx.continuousAt)
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) 0 p.2)
    (f:=fun a => (a,val (C i) a (X a))) (continuous_slope hf hp hs K 0 _)
    (continuousAt_id.prodMk hv.continuousAt)

theorem continuous_jump_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    ContinuousAt (fun a => bCut C f K a k) t := by
  let X := left (C k.succ)
  have hx : Continuous X := by unfold X left cut;fun_prop
  have hu (i : Fin (n+1)) : ContinuousAt (fun a => val (C i) a (X a)) t :=
    (((C i).hu.comp hx).add (continuous_id.mul continuous_const)).continuousAt
  have hd (i : Fin (n+1)) : ContinuousAt (fun a => deriv (C i).u (X a)) t :=
    (((hc i).continuous_deriv le_rfl).comp hx).continuousAt
  have hb (i : Fin (n+1)) := along_b h hf hp hs hc K i hx
  have hj (i : Fin (n+1)) := (along_slope hf hp hs K i hx).mul (hd i)
  exact ((((continuousAt_const.mul ((hu k.succ).sub (hu k.castSucc))).mul
    continuousAt_const).add (hb k.castSucc)).sub (hb k.succ)).add
      (continuousAt_const.mul ((hj k.castSucc).sub (hj k.succ)))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowTestRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem field_cont (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) (i : Fin (n+1)) :
    Continuous (Gfield C f K t i) := by
  have hv : Continuous (val (C i) t) := (C i).hu.add continuous_const
  have he (x : ℝ) : Gfield C f K t i x =
      rowSlope K (postAt C f t) 0 (val (C i) t x) - K*x := by
    unfold Gfield rowSlope;ring
  simp_rw [show Gfield C f K t i = _ from funext he]
  refine Continuous.sub (continuous_iff_continuousAt.mpr fun x => ?_) (by fun_prop)
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) 0 p.2)
    (f:=fun y => (t,val (C i) t y)) (continuous_slope hf hp hs K 0 _)
    (continuousAt_const.prodMk hv.continuousAt)

theorem g_joint (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (i : Fin (n+1)) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gfield C f K p.1 i p.2) (t,x) := by
  have := (C i).hu
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => gRow C f K p.1 p.2 (C i).q)
    (f:=fun p : ℝ × ℝ => (p.1,(C i).u p.2))
    (joint_g h hf hp hs hc K (C i).q _) (by fun_prop)

theorem field_test (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K θ : ℝ) {u : Rows n}
    (hu : ∀ i, Continuous (u i)) :
    HasDerivAt (fun a => pairing C f θ u (Gfield C f K a))
      (pairing C f θ u (gfield C f K t)) t := by
  obtain ⟨_,δ,hd,hh⟩ := nearby C hf hs
  apply HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i a =>
    ∫ x in left (C i) θ..right (C i) θ, u i x*Gfield C f K a i x*f x)
  intro i _
  let F := fun a x => u i x*Gfield C f K a i x*f x
  let H₁ := fun a x => u i x*gfield C f K a i x*f x
  have hw : ∀ᶠ a in 𝓝 t, Continuous (F a) ∧
      (∀ x, ContinuousAt (Function.uncurry H₁) (a,x)) ∧
      (∀ x, HasDerivAt (fun b => F b x) (H₁ a x) a) := by
    filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    have h₁ := (hh a ha).ordered
    refine ⟨((hu i).mul (field_cont hf hp h₁ K i)).mul hf,fun x => ?_,fun x => ?_⟩
    · exact (((hu i).comp continuous_snd).continuousAt.mul
        (g_joint h hf hp h₁ hc K i x)).mul (hf.comp continuous_snd).continuousAt
    · exact (((moving_gradient h hf hp h₁ hc K x ((C i).u x) (C i).q).1).const_mul
        (u i x)).mul_const (f x)
  exact (param_int hw (left (C i) θ) (right (C i) θ)).sub
    (param_int hw (right (C i) θ) (left (C i) θ))

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowBilinear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def atCut (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (θ : ℝ) (k : Fin n) :=
  f (left (C k.succ) θ)*(C k.succ).vl

def trial (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K θ a : ℝ) :=
  2*pairing C f θ (fieldQ C) (Gfield C f K a) +
    ∑ k : Fin n, atCut C f θ k * jump C f K a k

def gram (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K θ a : ℝ) :=
  pairing C f θ (fieldQ C) (gfield C f K a) +
    ∑ k : Fin n, atCut C f θ k * bCut C f K a k

theorem derivative_trial (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K θ : ℝ) :
    HasDerivAt (trial C f K θ) (2*gram C f K θ t) t := by
  have hd := (field_test h hf hp hs hc K θ (u:=fieldQ C)
    (fun _ => continuous_const)).const_mul 2
  have he := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k a => atCut C f θ k * jump C f K a k)
    (fun k _ => (jump_rate h hf hp hs hc K k).const_mul (atCut C f θ k))
  refine HasDerivAt.congr_deriv (f:=trial C f K θ) (hd.add he) ?_
  simp only [gram,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem diagonal (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K) (trial C f K t t) t := by
  rw [trial,pairing,Finset.mul_sum]
  convert cut_variation h hf hp hs K using 1
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold withinCell Gfield fieldQ
    ring

theorem slope_gives_increment {F G : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt F (G r) r)
    (hl : ∀ r ∈ Icc a b, m ≤ G r) :
    F a + m*(b-a) ≤ F b := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  have hc : ContinuousOn F (Icc a b) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G h hc
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hh := hl r (Ioo_subset_Icc_self hr)
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at hh
  linarith

theorem lift {L H : ℝ → ℝ} {B e : ℝ}
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt L (H r) r)
    (h : ∀ r ∈ Icc (0:ℝ) 1, 2*B*r - e ≤ H r) :
    B-e ≤ L 1-L 0 := by
  have hu (r) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => L x-B*x^2) (H r-2*B*r) r := by
    convert (hd r hr).sub (((hasDerivAt_id' r).pow 2).const_mul B) using 1
    ring
  have he := slope_gives_increment zero_le_one hu (m:=-e)
    (fun r hr => by linarith [h r hr])
  norm_num at he
  linarith

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V14PhaseEllipseModes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

open Complex (I)
def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k:ℂ)*I*t)
def circle6 (t : ℝ) := 6 * mode 1 t

theorem mode_cont (k : ℤ) : Continuous (mode k) := by unfold mode;fun_prop

theorem mode_add (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  rw [mode,mode,mode,←Complex.exp_add,Int.cast_add,add_mul,add_mul]

theorem mode_norm (k : ℤ) (t : ℝ) : ‖mode k t‖ = 1 := by
  rw [mode,show (k:ℂ)*I*t = ((k*t:ℝ):ℂ)*I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem circle_norm (t : ℝ) : ‖circle6 t‖ = 6 := by
  rw [circle6,norm_mul,mode_norm]
  norm_num

theorem circle_pos (t : ℝ) : circle6 t ≠ 0 :=
  norm_pos_iff.mp (by rw [circle_norm];norm_num)

theorem circle_pow (n : ℕ) (t : ℝ) :
    circle6 t ^ n = (6:ℂ)^n * mode n t ∧
    (circle6 t)⁻¹ ^ n = ((6:ℂ)^n)⁻¹ * mode (-n) t := by
  have he : (mode 1 t)^n = mode n t := by
    rw [mode,mode,←Complex.exp_nat_mul,Int.cast_one,Int.cast_natCast]
    ring_nf
  have hn : (mode n t)⁻¹ = mode (-n) t := by
    rw [mode,mode,←Complex.exp_neg,Int.cast_neg,neg_mul,neg_mul]
  rw [inv_pow,circle6,mul_pow,he,mul_inv,hn]
  exact ⟨rfl,rfl⟩

theorem mode_integral (k : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi, mode k t) =
      if k = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [mode]
  have hc : (k:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [if_neg hk]
  unfold mode
  rw [integral_exp_mul_complex hc,show (k:ℂ)*I*((2*Real.pi:ℝ):ℂ) =
      (k:ℂ)*(2*Real.pi*I) by push_cast;ring,Complex.exp_int_mul_two_pi_mul_I]
  simp

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseIntegral_M -/
@[expose] public section

/-! ### V14PhaseEllipseIntegral -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def response (a : ℂ) (j k : ℕ) (t : ℝ) :=
  a*T j (jouk (circle6 t))*mode (-k) t

theorem resolve (a : ℂ) (j k : ℕ) (t : ℝ) :
    response a j k t =
      a*((6:ℂ)^j/2)*mode (j + -(k:ℤ)) t +
      a*(((6:ℂ)^j)⁻¹/2)*mode (-(j:ℤ) + -(k:ℤ)) t := by
  rw [response,liftT j (circle_pos t),(circle_pow j t).1,(circle_pow j t).2,
    ←mode_add,←mode_add]
  ring

theorem response_cont (a : ℂ) (j k : ℕ) : Continuous (response a j k) := by
  simp_rw [show response a j k = _ from funext (resolve a j k)]
  exact (continuous_const.mul (mode_cont _)).add (continuous_const.mul (mode_cont _))

def alpha (k : ℕ) : ℝ := if k = 0 then 1 else 6^k/2

theorem response_integral (a : ℂ) (j k : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, response a j k t) =
    if j=k then a * alpha k * ((2*Real.pi:ℝ):ℂ) else 0 := by
  simp_rw [resolve]
  erw [intervalIntegral.integral_add
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _)
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mode_integral,mode_integral]
  by_cases h : j = k
  · subst j
    by_cases hk : k=0
    · subst k
      simp [alpha]
      ring
    have he : -(k:ℤ) + -(k:ℤ) ≠ 0 := by omega
    simp [alpha,hk,he]
  have h₁ : (j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  have h₂ : -(j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  simp [h,h₁,h₂]

variable {P : ℂ → ℂ} {a : ℕ → ℂ} {N k : ℕ} {B : ℝ}

theorem coeff_integral (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) :
    (∫ t in (0:ℝ)..2*Real.pi, P (jouk (circle6 t))*mode (-k) t) =
    a k * alpha k * ((2*Real.pi:ℝ):ℂ) := by
  simp only [hp,Finset.sum_mul]
  change (∫ t in (0:ℝ)..2*Real.pi, ∑ j ∈ Finset.range N, response (a j) j k t) = _
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (response_cont (a j) j k).intervalIntegrable _ _)]
  simp [response_integral,hk]

theorem coefficient (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hb : ∀ t, ‖P (jouk (circle6 t))‖ ≤ B)
    (hk : k < N) : ‖a k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hh : ‖a k * alpha k * ((2*Real.pi:ℝ):ℂ)‖ ≤ B*|(2*Real.pi:ℝ)-0| := by
    rw [←coeff_integral hp hk]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  have ha : 6^k/2 ≤ alpha k := by
    rw [alpha];split
    next h => rw [h];norm_num
    exact le_rfl
  have h0 : 0 < alpha k := lt_of_lt_of_le (by positivity) ha
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sub_zero,abs_of_pos Real.two_pi_pos,abs_of_pos h0] at hh
  have he := le_of_mul_le_mul_right hh Real.two_pi_pos
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (6:ℝ)^k)]
  linarith only [he,mul_le_mul_of_nonneg_left ha (norm_nonneg (a k))]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseMap -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

theorem wide_radius (t : ℝ) : ‖jouk (circle6 t)‖ ≤ 37/12 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

theorem narrow_radius (t : ℝ) : |(jouk (circle6 t)).im| ≤ 35/12 := by
  have he : (jouk (circle6 t)).im = 35/12*(mode 1 t).im := by
    rw [jouk,circle6,mul_inv,Complex.inv_eq_conj (mode_norm 1 t)]
    rw [show (6:ℂ) = ((6:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      ←Complex.ofReal_inv,Complex.div_ofReal_im]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<35/12)]
  exact mul_le_of_le_one_right (by norm_num)
    ((Complex.abs_im_le_norm _).trans_eq (mode_norm 1 t))

variable {a b : ℝ}

def affine (a b : ℝ) (z : ℂ) := (((b-a)/2:ℝ):ℂ)*z+(((b+a)/2:ℝ):ℂ)

theorem affine_bounds (ha : a < b) (hl : b-a < 9.044) (t : ℝ) :
    |(affine a b (jouk (circle6 t))).im| < 13.3 ∧
    a-9.5 < (affine a b (jouk (circle6 t))).re ∧
    (affine a b (jouk (circle6 t))).re < b+9.5 := by
  have hp : 0 < (b-a)/2 := by linarith
  simp only [affine,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,abs_mul,abs_of_pos hp]
  have hm := mul_le_mul_of_nonneg_left (narrow_radius t) hp.le
  obtain ⟨hx,hy⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (wide_radius t))
  have hs := mul_le_mul_of_nonneg_left hx hp.le
  have hu := mul_le_mul_of_nonneg_left hy hp.le
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hm,hs,hu]

def back (a b : ℝ) (z : ℂ) := 2*(z-a)/(↑(b-a):ℂ)-1

theorem back_radius (hl : 6.58 < b-a) {r s : ℝ} (hr : |r| ≤ 0.002)
    (hs : |s| ≤ 0.002) (t : ℝ) :
    ‖back a b (affine (a+r) (b+s) (jouk (circle6 t)))‖ < 3.10 := by
  have hp : 0 < b-a := by linarith
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
  let z := jouk (circle6 t)
  have he : back a b (affine (a+r) (b+s) z) =
      z+((((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ))/((b-a:ℝ):ℂ)) := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  have hr' := (abs_sub s r).trans (add_le_add hs hr)
  have hs' := (abs_add_le s r).trans (add_le_add hs hr)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₁ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖ ≤ (0.002+0.002)*(37/12)+(0.002+0.002) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hr' (wide_radius t) (norm_nonneg _) (by norm_num)) hs'
  have h₂ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖/(b-a) ≤ 0.01 := by
    rw [div_le_iff₀ hp]
    linarith only [h₁,hl]
  exact (add_le_add (wide_radius t) h₂).trans_lt (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
end

/- Source module: V14PhaseEllipseApprox -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F : ℂ → ℂ} {B : ℝ}

theorem circle_radius (t : ℝ) : ‖jouk (circle6 t)‖ ≤ 3.1 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

theorem approximate (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P, Expansion P ∧ ∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - P z‖ < δ := by
  let R : NNReal := ⟨3.5,by norm_num⟩
  let r : NNReal := ⟨3.2,by norm_num⟩
  let p := cauchyPowerSeries F 0 R
  have hR : 0 < R := show (0:ℝ)<3.5 by norm_num
  have hr : (r:ENNReal) < R := ENNReal.coe_lt_coe.mpr (show (3.2:ℝ) < 3.5 by norm_num)
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (R:=R) hf hR
  obtain ⟨N,hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (hp.tendstoUniformlyOn hr) δ hδ).exists
  refine ⟨p.partialSum N,?_,?_⟩
  · have he : p.partialSum N = (fun z => ∑ k ∈ Finset.range N, z^k * p.coeff k) := by
      funext z
      simp only [FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
    rw [he]
    exact power_series _ _
  intro z hz
  have hz' : z ∈ Metric.ball (0:ℂ) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_lt (show (3.1:ℝ)<3.2 by norm_num)
  have hh := hN z hz'
  rw [zero_add,dist_eq_norm] at hh
  exact hh

theorem finite_approx (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ (N : ℕ) (a : ℕ → ℂ),
      (∀ k < M+N, ‖a k‖ ≤ 2*(B+δ)*((6:ℝ)⁻¹)^k) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - ∑ k ∈ Finset.range (M+N), a k*T k z‖ < δ) := by
  obtain ⟨P,hP,hE⟩ := approximate hf hδ
  obtain ⟨N,a,ha⟩ := longer hP
  have he := ha (M+N) (by omega)
  have hh (t : ℝ) : ‖P (jouk (circle6 t))‖ ≤ B+δ := by
    refine (norm_le_norm_add_norm_sub (F (jouk (circle6 t))) _).trans ?_
    exact add_le_add (hb t) (hE _ (circle_radius t)).le
  exact ⟨N,a,fun _ hk => coefficient he hh hk,fun z hz => by rw [←he];exact hE z hz⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseCoeff -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F P : ℂ → ℂ} {B : ℝ} {a : ℕ → ℂ} {N k : ℕ}

def coef (F : ℂ → ℂ) (k : ℕ) :=
  (∫ t in (0:ℝ)..2*Real.pi, F (jouk (circle6 t))*mode (-k) t) /
    ((alpha k:ℂ) * ((2*Real.pi:ℝ):ℂ))

theorem alpha_lower (k : ℕ) : (6:ℝ)^k/2 ≤ alpha k := by
  rw [alpha]
  split
  next h => rw [h];norm_num
  exact le_rfl

theorem alpha_pos (k : ℕ) : 0 < alpha k := lt_of_lt_of_le (by positivity) (alpha_lower k)

theorem coef_poly (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) : coef P k = a k := by
  have ha : (alpha k:ℂ) ≠ 0 := by exact_mod_cast (alpha_pos k).ne'
  have ht : ((2*Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [coef,coeff_integral hp hk,div_eq_iff (mul_ne_zero ha ht),mul_assoc]

/-- The bound is uniform in the degree, including the constant term. -/
theorem coef_bound (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (k : ℕ) :
    ‖coef F k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hh : ‖∫ t in (0:ℝ)..2*Real.pi, F (jouk (circle6 t))*mode (-k) t‖ ≤
      B*|(2*Real.pi:ℝ)-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  rw [sub_zero,abs_of_pos Real.two_pi_pos] at hh
  have hB := (norm_nonneg _).trans (hb 0)
  rw [coef,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos Real.two_pi_pos,abs_of_pos (alpha_pos k),
    div_le_iff₀ (mul_pos (alpha_pos k) Real.two_pi_pos),←mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ Real.two_pi_pos.le)
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (6:ℝ)^k)]
  linarith only [mul_le_mul_of_nonneg_left (alpha_lower k) hB]

theorem circle_cont : Continuous (fun t => jouk (circle6 t)) := by
  have hc : Continuous circle6 := continuous_const.mul (mode_cont 1)
  exact (hc.add (hc.inv₀ circle_pos)).div_const _

theorem coef_close (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (he : ∀ z, ‖z‖ ≤ 3.1 → ‖F z-P z‖ < B)
    (hk : k < N) : ‖coef F k - a k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hc : Continuous (fun t => F (jouk (circle6 t))) :=
    hf.continuousOn.comp_continuous circle_cont (by
      intro t
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (circle_radius t).trans (by norm_num))
  have hd : Continuous (fun t => P (jouk (circle6 t))*mode (-k) t) := by
    simp only [hp,Finset.sum_mul]
    exact continuous_finsetSum _ fun i _ => response_cont (a i) i k
  have h : coef F k - coef P k = coef (fun z => F z-P z) k := by
    simp only [coef,sub_mul,intervalIntegral.integral_sub
      ((hc.fun_mul (mode_cont _)).intervalIntegrable _ _) (hd.intervalIntegrable _ _),sub_div]
  rw [coef_poly hp hk] at h
  rw [h]
  exact coef_bound (F:=fun z => F z-P z) (fun t => (he _ (circle_radius t)).le) k

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseEllipseTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F : ℂ → ℂ} {B x r : ℝ}

theorem geometric_sum (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r^k ≤ (1-r)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hr hr'
  exact (h.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq h.tsum_eq

theorem real_bound (hx : |x| ≤ 1) (n : ℕ) : ‖T n x‖ ≤ 1 := by
  rw [realT,Complex.norm_real,Real.norm_eq_abs]
  exact cheb_bounded n hx

theorem terms_bound {a : ℕ → ℂ} (N : ℕ) (hx : |x| ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ k < N, ‖a k‖ ≤ B*((6:ℝ)⁻¹)^k) (M : ℕ) :
    ‖∑ k ∈ Finset.range N, a k*T (M+k) x‖ ≤ B*(6/5) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((geometric_sum (by norm_num : 0 ≤ (6:ℝ)⁻¹) (by norm_num) N).trans (by norm_num)) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (real_bound hx _)).trans
    (ha k (Finset.mem_range.mp hk))

def approx (F : ℂ → ℂ) (N : ℕ) (z : ℂ) := ∑ k ∈ Finset.range N, coef F k * T k z

theorem ellipse_tail (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B)
    (hx : |x| ≤ 1) (M : ℕ) :
    ‖F x - approx F M x‖ ≤ 9*B*((6:ℝ)⁻¹)^M := by
  let δ := B*((6:ℝ)⁻¹)^M
  have hd : 0 < δ := by unfold δ;positivity
  have hu : δ ≤ B := mul_le_of_le_one_right hB.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨P,hp,he⟩ := approximate hf hd
  obtain ⟨N,a,ha⟩ := longer hp
  have hP := ha (M+N) (by omega)
  have hp' (t) : ‖P (jouk (circle6 t))‖ ≤ B+δ :=
    (norm_le_norm_add_norm_sub (F (jouk (circle6 t))) _).trans
      (add_le_add (hb t) (he _ (circle_radius t)).le)
  let Q := ∑ k ∈ Finset.range M, a k*T k x
  have h₁ : ‖P x-Q‖ ≤ 4*δ*(6/5) := by
    unfold Q
    rw [hP,Finset.sum_range_add,add_sub_cancel_left]
    refine terms_bound (a:=fun k => a (M+k)) N hx (by positivity) ?_ M
    intro k hk
    refine (coefficient hP hp' (show M+k < M+N by omega)).trans ?_
    rw [pow_add,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show 4*δ = 4*B*((6:ℝ)⁻¹)^M by unfold δ;ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)
  have h₂ : ‖approx F M x-Q‖ ≤ 2*δ*(6/5) := by
    have hh := terms_bound (a:=fun k => coef F k-a k) M hx
      (show 0 ≤ 2*δ by positivity) (fun _ hk => coef_close hf hP he (by omega)) 0
    simpa only [zero_add,sub_mul,Finset.sum_sub_distrib,approx,Q] using hh
  have hx' : ‖(x:ℂ)‖ ≤ 3.1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  rw [norm_sub_rev] at h₂
  have ht (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  refine (ht _ (P x) _).trans ?_
  have hr := ht (P x) Q (approx F M x)
  change _ ≤ 9*B*((6:ℝ)⁻¹)^M
  have hd' : δ = B*((6:ℝ)⁻¹)^M := rfl
  linarith only [hr,he _ hx',h₁,h₂,hd',hd]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
