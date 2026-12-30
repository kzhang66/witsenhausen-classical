/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.GainInverse
public import Wits.I94
public import Wits.JointSeries
public import Wits.Moments
public import Wits.Smoothing
public import Wits.Uniform
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11SwapAverage
public import Wits.Variation


public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11SwapAverage
public import Wits.Variation



/- Source module: V14OuterEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open Parameters
variable {K : ℝ} {f T : ℝ → ℝ}

def minimum (K : ℝ) (f : ℝ → ℝ) (x : ℝ) := sInf (Set.range (row K f x))

theorem minimum_achieved {x : ℝ} (h : Opt K f x (T x)) : minimum K f x = row K f x (T x) := by
  exact IsLeast.csInf_eq ⟨⟨T x,rfl⟩,by rintro _ ⟨v,rfl⟩;exact h v⟩

def slopeOf (K : ℝ) (f : ℝ → ℝ) (x y : ℝ) := (minimum K f y-minimum K f x)/(y-x)

theorem minimum_slope (h : ∀ x, Opt K f x (T x)) {x y : ℝ} (he : y ≠ x) :
    let a := K*(x+y-2*T x)
    let b := K*(x+y-2*T y)
    min a b ≤ slopeOf K f x y ∧ slopeOf K f x y ≤ max a b := by
  intro a b
  have hl : (y-x)*b ≤ minimum K f y - minimum K f x := by
    rw [minimum_achieved (h x),minimum_achieved (h y)]
    have ho := h x (T y)
    unfold row at ho ⊢
    unfold b
    linarith only [ho]
  have hr : minimum K f y - minimum K f x ≤ (y-x)*a := by
    rw [minimum_achieved (h x),minimum_achieved (h y)]
    have ho := h y (T x)
    unfold row at ho ⊢
    unfold a
    linarith only [ho]
  unfold slopeOf
  rcases lt_or_gt_of_ne he with hl'|hl'
  · have hn := sub_neg.mpr hl'
    exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg hn).mpr (by rwa [mul_comm _ (y-x)])),
      ((div_le_iff_of_neg hn).mpr (by rwa [mul_comm _ (y-x)])).trans (le_max_right _ _)⟩
  · have hp := sub_pos.mpr hl'
    exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hp).mpr (by rwa [mul_comm _ (y-x)])),
      ((div_le_iff₀ hp).mpr (by rwa [mul_comm _ (y-x)])).trans (le_max_left _ _)⟩

theorem minimum_derivative (h : ∀ x, Opt K f x (T x)) {x : ℝ} (hc : ContinuousAt T x) :
    HasDerivAt (minimum K f) (2*K*(x-T x)) x := by
  let a := fun y => K*(x+y-2*T x)
  let b := fun y => K*(x+y-2*T y)
  have ha : ContinuousAt a x := by unfold a;fun_prop
  have hb : ContinuousAt b x := by unfold b;fun_prop
  have hv : b x = a x := rfl
  have hl : min (a x) (b x) = 2*K*(x-T x) := by rw [hv,min_self];unfold a;ring
  have hr : max (a x) (b x) = 2*K*(x-T x) := by rw [hv,max_self];unfold a;ring
  have h₁ := (ha.min hb).mono_left (nhdsWithin_le_nhds (s:={x}ᶜ))
  have h₂ := (ha.max hb).mono_left (nhdsWithin_le_nhds (s:={x}ᶜ))
  rw [hl] at h₁
  rw [hr] at h₂
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact (minimum_slope h (show y ≠ x from hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact (minimum_slope h (show y ≠ x from hy)).2

theorem minimum_ae {p : Parameters} (h : T ∈ p.canonical) :
    ∀ᵐ x : ℝ, HasDerivAt (minimum (p.k^2) (R (p.fit T))) (2*p.k^2*(x-T x)) x := by
  have hc : ∀ᵐ x : ℝ, ContinuousAt T x :=
    ae_iff.mpr ((Gain.target h).inc.monotone.countable_not_continuousAt.measure_zero volume)
  exact hc.mono fun _ hx => minimum_derivative (Remote.canonical_policy h).opt hx

theorem phase_ceiling {a : ℝ} (h : a < 3.348) : a < 3.29462462351828166+0.060 := by
  linarith

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterExpRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def fac (n : ℕ) := 20000^n * n.factorial
def power (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => power x k * (20000*(k+1)) + x^(k+1)

def units : ℕ := 10^10
def bound (u v x : ℕ) := u * fac 55 * units / (v * power x 55) + 1

theorem power_pos (x k : ℕ) : 0 < power x k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [power];positivity

theorem power_exact (x n : ℕ) :
    (power x n:ℝ) = (fac n:ℝ) * ∑ k ∈ Finset.range (n+1),
      ((x:ℝ)/20000)^k/(k.factorial:ℝ) := by
  induction n with
  | zero => simp [power,fac]
  | succ n ih =>
    rw [power,Nat.cast_add,Nat.cast_mul,Finset.sum_range_succ,mul_add (fac (n+1):ℝ),ih]
    congr 1
    · have he : fac (n+1) = fac n * (20000*(n+1)) := by
        rw [fac,fac,pow_succ,Nat.factorial_succ];ring
      rw [he];push_cast;ring
    · unfold fac
      push_cast
      rw [div_pow,div_div]
      exact (mul_div_cancel₀ _ (by positivity)).symm

theorem power_le (x : ℕ) :
    (power x 55:ℝ) ≤ (fac 55:ℝ) * Real.exp ((x:ℝ)/20000) := by
  rw [power_exact]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)

theorem quotient_bound {u v x : ℕ} (hv : 0 < v) :
    ((u:ℝ)/v) * Real.exp (-((x:ℝ)/20000)) ≤ (bound u v x:ℝ)/(units:ℝ) := by
  have hi := power_pos x 55
  have hk : u * fac 55 * units < bound u v x * (v * power x 55) := by
    rw [bound,←Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_succ_self _
  have hh : (u:ℝ) * fac 55 * units ≤ (bound u v x:ℝ) * (v * (power x 55:ℝ)) := by
    exact_mod_cast hk.le
  have hu : 0 < (units:ℝ) := by norm_num [units]
  have hf : 0 < (fac 55:ℝ) := by unfold fac;positivity
  have hm := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (power_le x) (Nat.cast_nonneg v))
    (Nat.cast_nonneg (bound u v x)))
  rw [Real.exp_neg,←div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) hu]
  apply (mul_le_mul_iff_of_pos_right hf).mp
  linarith only [hm]

def pick (x : ℕ) := (x:ℝ)/100
def deficit (d w z : ℕ) := (d-z)^2-(z+w)^2

theorem deficit_eq {d w z : ℕ} (hd : 2*z+w ≤ d) :
    ((pick z + pick w)^2 - (pick d-pick z)^2)/2 = -((deficit d w z:ℝ)/20000) := by
  have hz : z+w ≤ d-z := by omega
  unfold deficit pick
  rw [Nat.cast_sub (Nat.pow_le_pow_left hz 2),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub (by omega : z ≤ d),Nat.cast_add]
  ring

end Rows

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterSeparated -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

def plane (x t : ℝ) := x^2*(1-t)^2-1+t*(1-t)
def sep (x : ℝ) := plane x (x/5.39)
def testB (x : ℝ) := if x < 0.8 then x^2*(1-x/5.39)^2-1 else sep x

theorem project (x l : ℝ) (hl : 5.39 ≤ l) :
    Wits.Variation.P x (x-l)/l^2 = plane x (x/l) := by
  have : 0 < l := by linarith
  unfold Wits.Variation.P plane
  field_simp
  ring

theorem negative_part (x l : ℝ) (hl : 5.39 ≤ l) :
    -1.02 ≤ Wits.Variation.P x (x-l)/l^2 := by
  have : 0 < l := by linarith
  rw [le_div_iff₀ (by positivity)]
  unfold Wits.Variation.P
  linarith only [sq_nonneg (x*(l-x)+1/2),mul_nonneg
    (by linarith : 0 ≤ l-5.39) (by linarith : 0 ≤ l+5.39)]

theorem parameter_anti {x t r : ℝ} (hx : 0.8 ≤ x) (ht : 0 ≤ t)
    (h : t ≤ r) (hr : r ≤ 1/2) : plane x r ≤ plane x t := by
  have he : 0 ≤ x^2*(2-t-r)-(1-t-r) := by
    have h' : 0.64 ≤ x^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 2-t-r),ht,h]
  unfold plane
  linarith only [mul_nonneg (sub_nonneg.mpr h) he]

theorem ratio55 (x : ℝ) : x/5.39 = x*100/539 := by ring

theorem test_lower {x l : ℝ} (hl : 5.39 ≤ l) (hx : 0 ≤ x) (hx' : x ≤ 1.65) :
    testB x ≤ Wits.Variation.P x (x-l)/l^2 := by
  rw [project x l hl,testB]
  have ht : 0 ≤ x/l := div_nonneg hx (by linarith)
  have hk : x/l ≤ x/5.39 := div_le_div_of_nonneg_left hx (by norm_num) hl
  have ht' : x/5.39 ≤ 1/2 := by rw [ratio55]; linarith
  split_ifs with he
  · have hw := pow_le_pow_left₀ (by linarith : 0 ≤ 1-x/5.39)
      (by linarith : 1-x/5.39 ≤ 1-x/l) 2
    unfold plane
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg x),mul_nonneg ht
      (by linarith : 0 ≤ 1-x/l)]
  · exact parameter_anti (by linarith) ht hk (by linarith)

theorem fixed_increase {x z l : ℝ} (hl : 5.39 ≤ l)
    (hx : 0 ≤ x) (h : x ≤ z) (hz : z ≤ l/2) :
    Wits.Variation.P x (x-l)/l^2 ≤ Wits.Variation.P z (z-l)/l^2 := by
  have h₁ : x*(l-x) ≤ z*(l-z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ l-x-z)]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hx (by linarith)) h₁ 2
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold Wits.Variation.P
  linarith only [h₁,h₂]

theorem left_line {x : ℝ} (hx : 0.8 ≤ x) (hx' : x ≤ 1.17) :
    1.2*(x-1.17) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx'
  have h₁ : (1.17-x)^2 ≤ 0.37*(1.17-x) := by nlinarith
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,pow_nonneg h₀ 3,pow_nonneg h₀ 4]

theorem right_line {x : ℝ} (hx : 1.4 ≤ x) (hx' : x ≤ 1.65) :
    0.265+(x-1.4) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx
  have h₁ : (x-1.4)^2 ≤ 0.25*(x-1.4) := by nlinarith
  have h₂ : (x-1.4)^3 ≤ 0.25*(x-1.4)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀]
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,h₂,pow_nonneg h₀ 4]

theorem positive_after {x l : ℝ} (hl : 5.39 ≤ l)
    (hx : 1.4 ≤ x) (he : x ≤ l/2) : 0 < Wits.Variation.P x (x-l)/l^2 :=
  lt_of_lt_of_le (show 0 < testB 1.4 by norm_num [testB,sep,plane])
    ((test_lower hl (by norm_num) (by norm_num)).trans
      (fixed_increase hl (by norm_num) hx he))

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterSegment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

def exponential (x : ℝ) := Real.exp (3.10*(x-1.4))
def negativeB (x : ℝ) := min (testB x) 0 * exponential x
def loB (x : ℝ) := x^2*(1-x/5.39)^2-1

theorem connected_integral {f g : ℝ → ℝ} {x z : ℝ} (hx : x ≤ z)
    (hg : Continuous g) (he : ∀ y ∈ Ioo x z, f y = g y) :
    IntervalIntegrable f volume x z := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx]
  refine (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using (he y hy).symm

theorem integrated_line {l r d b : ℝ} :
    (∫ x in l..r, (d*x+b)*exponential x) =
      (d*r+b-d/3.10)*exponential r/3.10-(d*l+b-d/3.10)*exponential l/3.10 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => (d*x+b-d/3.10)*exponential x/3.10)
  · intro x _
    have hv := (hasDerivAt_id' x)
    refine HasDerivAt.congr_deriv ((((((hv.const_mul d).add_const b).sub_const (d/3.10)).mul
      (((hv.sub_const 1.4).const_mul 3.10).exp)).div_const 3.10)) (Eq.symm ?_)
    unfold exponential
    ring
  · exact Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _

theorem neg_integrable :
    IntervalIntegrable negativeB volume 0 0.8 ∧
    IntervalIntegrable negativeB volume 0.8 1.17 ∧ IntervalIntegrable negativeB volume 1.17 1.4 ∧
    IntervalIntegrable testB volume 1.4 1.65 := by
  have hm {x z : ℝ} (h : x ≤ z) (hx : 0.8 ≤ x) :
      IntervalIntegrable negativeB volume x z :=
    connected_integral (g:=fun y => min (sep y) 0 * exponential y) h
      (by unfold sep plane exponential;fun_prop)
      (fun y hy => by rw [negativeB,testB,if_neg (not_lt.mpr (hx.trans hy.1.le))])
  refine ⟨?_,hm (by norm_num) le_rfl,hm (by norm_num) (by norm_num),?_⟩
  · exact connected_integral (g:=fun y => min (loB y) 0 * exponential y) (by norm_num)
      (by unfold loB exponential;fun_prop)
      (fun y hy => by rw [negativeB,testB,if_pos hy.2];rfl)
  · exact connected_integral (g:=sep) (by norm_num) (by unfold sep plane;fun_prop)
      (fun y hy => by rw [testB,if_neg (by linarith [hy.1])])

theorem sep_increase {x z : ℝ} (hx : 0 ≤ x) (he : x ≤ z) (hz : z ≤ 2.695) :
    sep x ≤ sep z := by
  have hl : (5.39:ℝ) ≤ 5.39 := le_rfl
  rw [sep,sep,←project _ _ hl,←project _ _ hl]
  exact fixed_increase hl hx he (by linarith)

end Wits.Gaussian.V14.Outer
end
end
