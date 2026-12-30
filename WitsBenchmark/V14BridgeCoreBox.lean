/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathPairBound
public import Mathlib.Analysis.Fourier.AddCircle
public import WitsBenchmark.V13EndPathVanishing_T
public import Mathlib.Analysis.Fourier.AddCircle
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
public import Wits.V11SwapAverage

public import WitsBenchmark.PracVol
public import Mathlib.Analysis.Fourier.AddCircle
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
public import Wits.V11SwapAverage
public import Wits.Moments
public import Wits.Smoothing

public import WitsBenchmark.TblMesh_T_M
public import Wits.V11Growth
public import Wits.RemoteReflect
public import Wits.V11Growth


public import WitsBenchmark.V13EndPathKSecond

public import WitsBenchmark.V14PhaseEllipseTail

public import WitsBenchmark.V14OuterArc_M
public import WitsBenchmark.V13EndPathKOutside_M
public import Wits.BoxConclusions
public import Wits.V13FiniteLog
public import Wits.Variation


/- Source module: V13EndPathDiameter -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.33

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ variance μ U V a y ∧ variance μ U V a y ≤ 0.66^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.33^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (post μ U V a y) a) = 0 := by
    rw [shift_first h,post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-post μ U V a y)) hm.le]

theorem zero_tangent {f g k : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h' : ∀ t, HasDerivAt g (k t) t) (hz : g 0 = 0) (hle : ∀ t, 0 ≤ k t) (x : ℝ) :
    f 0 ≤ f x := by
  have ee : deriv f = g := funext fun t => (h t).deriv
  have he := Wits.Variation.phase (j:=f) (d:=0) (s:=x) (e:=0) (c:=0)
    (by
      intro t _
      rw [ee]
      exact ⟨(h _).differentiableAt,(h' _).differentiableAt,by rw [(h' _).deriv];exact hle _⟩)
    (by rw [ee,hz,abs_zero])
  simpa using he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathCumulant -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def cumulant (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  Real.log (mass μ U V a (c+x)) + x^2/2 - Real.log (mass μ U V a c)

def generating (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  expect μ U V a c (fun p => Real.exp (x*(-p.1)))

theorem likelihood_ratio (h : Data μ U V M) (a c x : ℝ) :
    generating μ U V a c x = Real.exp (cumulant μ U V a c x) := by
  have he : raw μ U V a c (fun p => Real.exp (x*(-p.1))) =
      mass μ U V a (c+x)*Real.exp (x^2/2) := by
    unfold raw mass avg
    rw [←integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [bell,gauss]
    rw [mul_left_comm,←mul_assoc, mul_assoc unitFactor,←Real.exp_add,
      mul_assoc unitFactor,←Real.exp_add]
    congr 2
    ring
  unfold generating expect cumulant
  rw [he,Real.exp_sub,Real.exp_add,Real.exp_log (mass_pos h _ _),Real.exp_log (mass_pos h _ _)]

theorem cumulant_derivative (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (cumulant μ U V a c) (post μ U V a (c+x)-c) x := by
  have hm := mass_pos h a (c+x)
  have he := ((mass_diff h a (c+x)).log hm.ne').comp x ((hasDerivAt_id' x).const_add c)
  refine HasDerivAt.congr_deriv ((he.add (((hasDerivAt_id' x).pow 2).div_const 2)).sub_const
    (Real.log (mass μ U V a c))) ?_
  rw [noise_eq h]
  field_simp
  ring

theorem variance_log (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (generating μ U V a c t)))
      (variance μ U V a (c+x)) x := by
  have he : (fun t => Real.log (generating μ U V a c t)) = cumulant μ U V a c := by
    funext t;rw [likelihood_ratio h,Real.log_exp]
  rw [he,show deriv (cumulant μ U V a c) = fun t => post μ U V a (c+t)-c
    from funext fun t => (cumulant_derivative h a c t).deriv]
  simpa [Function.comp_def] using
    ((observation_derivative h a (c+x)).comp x ((hasDerivAt_id' x).const_add c)).sub_const c

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathTilted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tilt_bounds (h : Data μ U V M) (hc : smallCell μ U V a) (c x : ℝ) :
    1 ≤ Real.exp (-(post μ U V a c-c)*x) * generating μ U V a c x ∧
    Real.exp (-(post μ U V a c-c)*x) * generating μ U V a c x ≤
      Real.exp (0.66^2*x^2/8) := by
  let b := post μ U V a c-c
  let f := fun t => -b*t+cumulant μ U V a c t
  let g := fun t => -b+(post μ U V a (c+t)-c)
  have hf (t) : HasDerivAt f (g t) t := by
    simpa [f,g] using ((hasDerivAt_id' t).const_mul (-b)).fun_add (cumulant_derivative h a c t)
  have hg (t) : HasDerivAt g (variance μ U V a (c+t)) t := by
    simpa [g,Function.comp_def] using
      (((observation_derivative h a (c+t)).comp t ((hasDerivAt_id' t).const_add c)).sub_const c).const_add (-b)
  have hz : g 0 = 0 := by simp [g,b]
  have hm : f 0 = 0 := by simp [f,cumulant]
  have hh := zero_tangent hf hg hz (fun t => (midpoint_variance h hc _).1) x
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 0.66^2*s^2/8-f s)
      (0.66^2/4*t-g t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (0.66^2)).div_const 8).fun_sub (hf t) using 1
    ring
  have hb' (t : ℝ) : HasDerivAt (fun s : ℝ => 0.66^2/4*s-g s)
      (0.66^2/4-variance μ U V a (c+t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (0.66^2/4)).fun_sub (hg t)
  have hu := zero_tangent hb hb' (by simp [hz]) (fun t =>
    sub_nonneg.mpr (midpoint_variance h hc _).2) x
  rw [hm] at hh hu
  rw [likelihood_ratio h,←Real.exp_add,Real.one_le_exp_iff,Real.exp_le_exp]
  exact ⟨hh,show f x ≤ _ by linarith only [hu]⟩

theorem mean_mgf (h : Data μ U V M) (a c : ℝ) :
    expect μ U V a c (fun p => -p.1) = post μ U V a c-c := by
  have he : (fun p : ℝ × ℝ => -p.1) = (fun p => (-1:ℝ)*mon 1 0 p) := by
    funext p;simp [mon]
  rw [he]
  have hm : expect μ U V a c (fun p => (-1:ℝ)*mon 1 0 p) = -μm μ U V a 1 0 c := by
    simp only [μm,mom,expect,raw,avg,one_mul,neg_one_mul,neg_mul,integral_neg,neg_div]
  rw [hm,noise_eq h]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathCorridor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def separation (A : Fin 13 → ℝ) (i j : Fin 13) := min 14 (|A j-A i|-0.900001)

def allowed (A : Fin 13 → ℝ) (i : Fin 13) (u : ℝ) : Prop :=
  (i ≠ 0 → A i-0.45 ≤ u) ∧ (i ≠ 12 → u ≤ A i+0.45)

def blend (a u t : ℝ) := (1-a)*u+a*t

theorem continued {u e l q A : ℝ} (hu : |u-A| < 0.195) (he : |e| ≤ 0.065*|l|)
    (hl : |l| ≤ 0.002) (hq : |q| ≤ 0.0022) :
    |u+e+q-A| < 0.20 := by
  rw [abs_lt] at hu ⊢
  rw [abs_le] at hq
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem blend_abs {u t r s : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hu : |u-r| ≤ 0.20)
    (ht : |t-s| ≤ 0.33) : |blend a u t - blend a r s| ≤ 0.33 := by
  rw [show blend a u t - blend a r s = (1-a)*(u-r)+a*(t-s) by unfold blend;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left ht ha.1,ha.2]

theorem blend_allowed {A : Fin 13 → ℝ} {i : Fin 13} {u t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hu : allowed A i u) (ht : allowed A i t) : allowed A i (blend a u t) := by
  unfold blend
  constructor
  · intro hi
    linarith [mul_le_mul_of_nonneg_left (hu.1 hi) (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (ht.1 hi) ha.1]
  · intro hi
    linarith [mul_le_mul_of_nonneg_left (hu.2 hi) (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (ht.2 hi) ha.1]

theorem ordered_signals {A E : Fin 13 → ℝ} (hE : ∀ i, |A i-E i| ≤ 0.0000005)
    (he : StrictMono E) {i j : Fin 13} (hij : i < j) {u v : ℝ} (hu : allowed A i u)
    (hv : allowed A j v) : separation E i j ≤ |v-u| := by
  have hi : i ≠ 12 := by omega
  have hj : j ≠ 0 := by omega
  refine (min_le_right _ _).trans ?_
  rw [abs_of_pos (sub_pos.mpr (he hij))]
  linarith [(abs_le.mp (hE i)).2,(abs_le.mp (hE j)).1,hu.2 hi,hv.1 hj,le_abs_self (v-u)]

theorem band_gap {A E : Fin 13 → ℝ} (hE : ∀ i, |A i-E i| ≤ 0.0000005)
    (he : StrictMono E) {i j : Fin 13} (hij : j ≠ i) {u v : ℝ} (hu : allowed A i u)
    (hv : allowed A j v) : separation E i j ≤ |v-u| := by
  rcases lt_or_gt_of_ne hij with hs|hs
  · have hh := ordered_signals hE he hs hv hu
    rwa [separation,abs_sub_comm (E i),abs_sub_comm u] at hh
  · exact ordered_signals hE he hs hu hv

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathSeparated -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def plane (x t : ℝ) := x^2*(1-t)^2-1+t*(1-t)
def sep (x : ℝ) := plane x (x/5.5)
def testB (x : ℝ) := if x < 0.8 then x^2*(1-x/5.5)^2-1 else sep x

theorem project (x l : ℝ) (hl : 5.5 ≤ l) :
    Wits.Variation.P x (x-l)/l^2 = plane x (x/l) := by
  have : 0 < l := by linarith
  unfold Wits.Variation.P plane
  field_simp
  ring

theorem negative_part (x l : ℝ) (hl : 5.5 ≤ l) :
    -1.02 ≤ Wits.Variation.P x (x-l)/l^2 := by
  have : 0 < l := by linarith
  rw [le_div_iff₀ (by positivity)]
  unfold Wits.Variation.P
  linarith only [sq_nonneg (x*(l-x)+1/2),mul_nonneg
    (by linarith : 0 ≤ l-5.5) (by linarith : 0 ≤ l+5.5)]

theorem parameter_anti {x t r : ℝ} (hx : 0.8 ≤ x) (ht : 0 ≤ t)
    (h : t ≤ r) (hr : r ≤ 1/2) : plane x r ≤ plane x t := by
  have he : 0 ≤ x^2*(2-t-r)-(1-t-r) := by
    have h' : 0.64 ≤ x^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 2-t-r),ht,h]
  unfold plane
  linarith only [mul_nonneg (sub_nonneg.mpr h) he]

theorem ratio55 (x : ℝ) : x/5.5 = x*2/11 := by ring

theorem test_lower {x l : ℝ} (hl : 5.5 ≤ l) (hx : 0 ≤ x) (hx' : x ≤ 1.8) :
    testB x ≤ Wits.Variation.P x (x-l)/l^2 := by
  rw [project x l hl,testB]
  have ht : 0 ≤ x/l := div_nonneg hx (by linarith)
  have hk : x/l ≤ x/5.5 := div_le_div_of_nonneg_left hx (by norm_num) hl
  have ht' : x/5.5 ≤ 1/2 := by rw [ratio55]; linarith
  split_ifs with he
  · have hw := pow_le_pow_left₀ (by linarith : 0 ≤ 1-x/5.5)
      (by linarith : 1-x/5.5 ≤ 1-x/l) 2
    unfold plane
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg x),mul_nonneg ht
      (by linarith : 0 ≤ 1-x/l)]
  · exact parameter_anti (by linarith) ht hk (by linarith)

theorem fixed_increase {x z l : ℝ} (hl : 5.5 ≤ l)
    (hx : 0 ≤ x) (h : x ≤ z) (hz : z ≤ l/2) :
    Wits.Variation.P x (x-l)/l^2 ≤ Wits.Variation.P z (z-l)/l^2 := by
  have h₁ : x*(l-x) ≤ z*(l-z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ l-x-z)]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hx (by linarith)) h₁ 2
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold Wits.Variation.P
  linarith only [h₁,h₂]

theorem left_line {x : ℝ} (hx : 0.8 ≤ x) (hx' : x ≤ 1.16) :
    1.2*(x-1.16) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx'
  have h₁ : (1.16-x)^2 ≤ 0.36*(1.16-x) := by nlinarith
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,pow_nonneg h₀ 3,pow_nonneg h₀ 4]

theorem right_line {x : ℝ} (hx : 1.4 ≤ x) (hx' : x ≤ 1.8) :
    0.278+(x-1.4) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx
  have h₁ : (x-1.4)^2 ≤ 0.4*(x-1.4) := by nlinarith
  have h₂ : (x-1.4)^3 ≤ 0.4*(x-1.4)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀]
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,h₂,pow_nonneg h₀ 4]

theorem positive_after {x l : ℝ} (hl : 5.5 ≤ l)
    (hx : 1.4 ≤ x) (he : x ≤ l/2) : 0 < Wits.Variation.P x (x-l)/l^2 :=
  lt_of_lt_of_le (show 0 < testB 1.4 by norm_num [testB,sep,plane])
    ((test_lower hl (by norm_num) (by norm_num)).trans
      (fixed_increase hl (by norm_num) hx he))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKPrimitive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def sourceShape (x : ℝ) := Real.exp (-(x^2/50))
def Harea (x : ℝ) := ∫ y in (0:ℝ)..x, sourceShape y
def termG (x : ℝ) (k : ℕ) :=
  x^(2*k+1) / ((2*(k:ℝ)+1)*50^k*(k.factorial:ℝ))
def areaPoly (x : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k*termG x k

theorem area_integrand (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => Discrete.polynomial n (y^2/50)) volume 0 x := by
  exact Continuous.intervalIntegrable (by unfold Discrete.polynomial;fun_prop) _ _

theorem area_identity (n : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..x, Discrete.polynomial n (y^2/50)) = areaPoly x n := by
  unfold Discrete.polynomial areaPoly
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have he (y : ℝ) : (-(y^2/50))^k/(k.factorial:ℝ) =
        ((-1:ℝ)^k/(50^k*(k.factorial:ℝ)))*y^(2*k) := by
      rw [←neg_one_mul (y^2/50),mul_pow,div_pow,pow_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    unfold termG
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem area_sandwich {x : ℝ} (hx : 0 ≤ x) :
    areaPoly x 220 ≤ Harea x ∧ Harea x ≤ areaPoly x 221 := by
  have hi : IntervalIntegrable sourceShape volume 0 x :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  rw [←area_identity,←area_identity]
  exact ⟨intervalIntegral.integral_mono_on hx (area_integrand _ _) hi
    (fun _ _ => Discrete.odd_lower 220 (by decide) (by positivity)),
    intervalIntegral.integral_mono_on hx hi (area_integrand _ _)
    (fun _ _ => Discrete.even_upper 221 (by decide) (by positivity))⟩

theorem area_reflect (x : ℝ) : Harea (-x) = -Harea x := by
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=x) sourceShape
  rw [neg_zero] at he
  simp only [show ∀ y, sourceShape (-y) = sourceShape y by intro y;unfold sourceShape;rw [neg_sq]] at he
  unfold Harea
  rw [he,intervalIntegral.integral_symm (a:=(-x)) (b:=0)]

theorem area_mono : Monotone Harea := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  intro x y hxy
  unfold Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy
    (fun x _ => (Real.exp_pos _).le))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKArith -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def scaleH : ℕ := 10^35
def gridH : ℕ := 10^7
def valH (r : ℕ) := (r:ℝ)/gridH

def coefDen (k : ℕ) :=
  gridH^(2*k+1)*((2*k+1)*50^k*k.factorial)
def lowerTerm (r k : ℕ) :=
  (scaleH*r^(2*k+1))/coefDen k

theorem div_floor (x : ℕ) {d : ℕ} (hd : 0 < d) :
    ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d ≤ ((x/d:ℕ):ℝ)+1 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have he : x ≤ (x/d+1)*d := by
    rw [add_mul,one_mul]
    have h := Nat.mod_lt x hd
    have hh := Nat.mod_add_div x d
    rw [Nat.mul_comm d] at hh
    omega
  exact ⟨by exact_mod_cast Nat.div_mul_le_self x d,by exact_mod_cast he⟩

theorem term_enclosure (r k : ℕ) :
    (lowerTerm r k:ℝ) ≤ (scaleH:ℝ)*termG (valH r) k ∧
    (scaleH:ℝ)*termG (valH r) k ≤ (lowerTerm r k:ℝ)+1 := by
  have hd : 0 < coefDen k := by unfold coefDen gridH;positivity
  have he : (scaleH:ℝ)*termG (valH r) k = ((scaleH*r^(2*k+1):ℕ):ℝ)/coefDen k := by
    unfold termG valH coefDen
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [he];exact div_floor _ hd

def plusH (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n%2=0 then plusH r n+lowerTerm r n else plusH r n

def minusH (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n%2=0 then minusH r n else minusH r n+lowerTerm r n

theorem sum_enclosure (r n : ℕ) :
    |(scaleH:ℝ)*areaPoly (valH r) n-((plusH r n:ℝ)-(minusH r n:ℝ))| ≤ n := by
  induction n with
  | zero => simp [areaPoly,plusH,minusH]
  | succ k ih =>
    rw [areaPoly] at ih ⊢
    rw [abs_le] at ih ⊢
    rw [Finset.sum_range_succ,plusH,minusH,Nat.cast_succ]
    have ⟨hl,hr⟩ := term_enclosure r k
    by_cases hh : k%2=0
    · rw [if_pos hh,if_pos hh,(Nat.even_iff.mpr hh).neg_one_pow,Nat.cast_add]
      constructor <;> linarith
    · rw [if_neg hh,if_neg hh,(Nat.odd_iff.mpr (by omega : k%2=1)).neg_one_pow,Nat.cast_add]
      constructor <;> linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKBracket -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def unitsH : ℕ := 10^29
def tested (l r m n : ℕ) : Prop :=
  m*1000000 + minusH l 220 + 220 ≤ plusH l 220 ∧
  plusH r 221 + 221 ≤ n*1000000 + minusH r 221

def boundedH (x : ℝ) (m n : ℕ) : Prop :=
  (m:ℝ) ≤ (unitsH:ℝ)*Harea x ∧ (unitsH:ℝ)*Harea x ≤ n

theorem units_positive : 0 < (unitsH:ℝ) := by norm_num [unitsH]

theorem bracketing {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ x) (hr : x ≤ valH r) : boundedH x m n := by
  have hn (q) : 0 ≤ valH q := by unfold valH;positivity
  have hp : (scaleH:ℝ) = (unitsH:ℝ)*1000000 := by norm_num [scaleH,unitsH]
  have hu := units_positive
  have e₁ : (m:ℝ)*1000000 + (minusH l 220:ℝ) + 220 ≤ (plusH l 220:ℝ) := by
    exact_mod_cast h.1
  have e₂ : (plusH r 221:ℝ) + 221 ≤ (n:ℝ)*1000000 + (minusH r 221:ℝ) := by
    exact_mod_cast h.2
  have h₁ := (abs_le.mp (sum_enclosure l 220)).1
  have h₂ := (abs_le.mp (sum_enclosure r 221)).2
  rw [hp] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((area_sandwich (hn l)).1.trans (area_mono hl)) hu.le)
    linarith only [e₁,h₁]
  · refine le_trans (mul_le_mul_of_nonneg_left
      ((area_mono hr).trans (area_sandwich (hn r)).2) hu.le) ?_
    linarith only [e₂,h₂]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKHeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def withinHeight (x : ℝ) (l r : ℤ) : Prop :=
  (l:ℝ) ≤ (unitsH:ℝ)*Harea x ∧ (unitsH:ℝ)*Harea x ≤ r

theorem high_side {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ x) (hr : x ≤ valH r) :
    withinHeight x m n := by
  unfold withinHeight
  push_cast
  exact bracketing h hl hr

theorem low_side {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ -x) (hr : -x ≤ valH r) :
    withinHeight x (-(n:ℤ)) (-(m:ℤ)) := by
  obtain ⟨h₁,h₂⟩ := bracketing h hl hr
  rw [area_reflect] at h₁ h₂
  unfold withinHeight
  push_cast
  constructor <;> linarith

def physicalMass (l r : ℝ) := ∫ x in l..r, (unitFactor/5)*sourceShape x

theorem interval_mass (l r : ℝ) :
    physicalMass l r = unitFactor/5*(Harea r-Harea l) := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  unfold Harea physicalMass
  rw [intervalIntegral.integral_const_mul,←intervalIntegral.integral_add_adjacent_intervals
    (hi 0 l) (hi l r),add_sub_cancel_left]

def massUnit := unitFactor/5/(unitsH:ℝ)
theorem massUnit_pos : 0 < massUnit :=
  div_pos (div_pos norm_pos (by norm_num)) units_positive

theorem mass_between {l r : ℝ} {e f g h : ℤ} (hl : withinHeight l e f)
    (hr : withinHeight r g h) (m n : ℕ) (hm : (m:ℤ) ≤ g-f) (hn : h-e ≤ (n:ℤ)) :
    massUnit*m ≤ physicalMass l r ∧ physicalMass l r ≤ massUnit*n := by
  have h₁ : (m:ℝ) ≤ (g:ℝ)-f := by exact_mod_cast hm
  have h₂ : (h:ℝ)-e ≤ (n:ℝ) := by exact_mod_cast hn
  have HE (k : ℕ) : massUnit*k = unitFactor/5*((k:ℝ)/unitsH) := by unfold massUnit;ring
  rw [interval_mass,HE m,HE n]
  have hp := div_pos norm_pos (by norm_num : (0:ℝ)<5)
  constructor
  · refine mul_le_mul_of_nonneg_left ((div_le_iff₀ units_positive).mpr ?_) hp.le
    linarith only [h₁,hr.1,hl.2]
  · refine mul_le_mul_of_nonneg_left ((le_div_iff₀ units_positive).mpr ?_) hp.le
    linarith only [h₂,hr.2,hl.1]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKNode0_M -/
@[expose] public section

/-! ### V13EndPathKNode0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_0 : tested 493979000 494021001 626657068657750125603909332609 626657068657750125603909599644 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_1 : tested 403695631 403737632 626657068657749698972014869204 626657068657749701898721616684 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_2 : tested 319699968 319741969 626657068556481024286301288468 626657068557036178529344863898 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_3 : tested 241667412 241709413 626656227335333757653650162647 626656230879761462657937492376 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode4 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_4 : tested 168702171 168744172 626192886954193260739894686288 626194301455599199508591483222 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_5 : tested 99615103 99657104 597619079894527605249428672324 597676753982097592691069340069 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKNode6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

theorem area_node_6 : tested 32925246 32967247 306928024082087754220119458451 307266071938403719855560512618 := by
  unfold tested
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathKReference -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

def arcScale : ℕ := 800000000000000000000

def cutZ : Fin 14 → ℤ := ![
  -39520000000000000000000,
  -32297330490771480672000,
  -25577677512590724224800,
  -19335072991225376508000,
  -13497853696644266336800,
  -7970888244359899940800,
  -2635699698814602672800,
  2635699698814625328000,
  7970888244359954555200,
  13497853696644348471200,
  19335072991225487465600,
  25577677512590866040800,
  32297330490771661380800,
  39520000000000000000000]

def centerN : Fin 13 → ℕ := ![
  4219865245248359439200,
  11195405088009994233600,
  17664744769850996535200,
  23690090318322190964800,
  29350059675591162408000,
  34745440836752286842400,
  40000000000000016924000,
  45254559163247757460800,
  50649940324408905016800,
  56309909681677898957600,
  62335255230149127859200,
  68804594911990157811200,
  75780134754751853474400]

def bottomZ : Fin 14 → ℤ := ![
  -626657068657750125603909599644,
  -626657068657749701898721616684,
  -626657068557036178529344863898,
  -626656230879761462657937492376,
  -626194301455599199508591483222,
  -597676753982097592691069340069,
  -307266071938403719855560512618,
  306928024082087754220119458451,
  597619079894527605249428672324,
  626192886954193260739894686288,
  626656227335333757653650162647,
  626657068556481024286301288468,
  626657068657749698972014869204,
  626657068657750125603909332609]

def topZ : Fin 14 → ℤ := ![
  -626657068657750125603909332609,
  -626657068657749698972014869204,
  -626657068556481024286301288468,
  -626656227335333757653650162647,
  -626192886954193260739894686288,
  -597619079894527605249428672324,
  -306928024082087754220119458451,
  307266071938403719855560512618,
  597676753982097592691069340069,
  626194301455599199508591483222,
  626656230879761462657937492376,
  626657068557036178529344863898,
  626657068657749701898721616684,
  626657068657750125603909599644]

def loN : Fin 13 → ℕ := ![
  423705187715925,
  100713520442670005306,
  837676719561628363796092,
  461925879734558145058679425,
  28516132972095668048825346219,
  290353007956123885393868159706,
  613856048164175508440238916902,
  290353007956123885393868159706,
  28516132972095668048825346219,
  461925879734558145058679425,
  837676719561628363796092,
  100713520442670005306,
  423705187715925]

def hiN : Fin 13 → ℕ := ![
  426631894730440,
  101268677612420328216,
  841221702420875694701251,
  463343925568201918042806088,
  28575221561071594259162810898,
  290748729900009838470949881618,
  614532143876807439711121025236,
  290748729900009838470949881618,
  28575221561071594259162810898,
  463343925568201918042806088,
  841221702420875694701251,
  101268677612420328216,
  426631894730440]


def cutRef (i : Fin 14) := (cutZ i:ℝ)/arcScale
def centerRef (i : Fin 13) := (centerN i:ℝ)/arcScale - 50

theorem bracket_all (i : Fin 14) (x : ℝ) (hx : |x-cutRef i| ≤ 0.0021) :
    withinHeight x (bottomZ i) (topZ i) := by
  rw [abs_le] at hx
  fin_cases i
  · refine low_side area_node_0 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_1 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_2 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_3 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_4 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_5 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_6 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_6 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_5 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_4 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_3 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_2 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_1 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_0 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith

theorem mass_subtract :
    ∀ i : Fin 13, (loN i:ℤ) ≤ bottomZ i.succ-topZ i.castSucc ∧
      topZ i.succ-bottomZ i.castSucc ≤ (hiN i:ℤ) ∧ 0 < loN i := by decide +kernel

def cellMass (t : Fin 14 → ℝ) (i : Fin 13) := physicalMass (t i.castSucc) (t i.succ)

def nearCuts (t : Fin 14 → ℝ) : Prop := ∀ i, |t i-cutRef i| ≤ 0.0021
def boxedMass (m : Fin 13 → ℝ) : Prop :=
  ∀ i, massUnit*loN i ≤ m i ∧ m i ≤ massUnit*hiN i

theorem true_bounds {t : Fin 14 → ℝ} (ht : nearCuts t) : boxedMass (cellMass t) := by
  intro i
  exact mass_between (bracket_all _ _ (ht i.castSucc)) (bracket_all _ _ (ht i.succ))
    (loN i) (hiN i) (mass_subtract i).1 (mass_subtract i).2.1

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKSpacing -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def radN (i j : Fin 13) := (centerN j-centerN i)+(centerN i-centerN j)
def shiftN : ℕ := 720000800000000000000
def distN (i j : Fin 13) := min (14*arcScale) (radN i j-shiftN)

theorem arith_scale : 0 < (arcScale:ℝ) := by norm_num [arcScale]
theorem center_order_check : ∀ i j : Fin 13, i < j → centerN i < centerN j := by decide +kernel
theorem distance_check : ∀ i j : Fin 13, j ≠ i →
    shiftN ≤ radN i j ∧ 55*arcScale < 10*distN i j := by decide +kernel

theorem center_sorted : StrictMono centerRef := by
  intro i j hij
  exact sub_lt_sub_right (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (center_order_check i j hij)) arith_scale) _

theorem cast_distance (i j : Fin 13) (hij : j ≠ i) :
    separation centerRef i j = (distN i j:ℝ)/arcScale := by
  have hp := arith_scale
  have hh : (radN i j:ℝ) = |(centerN j:ℝ)-centerN i| := by
    unfold radN
    rcases le_total (centerN i) (centerN j) with hi|hi
    · rw [Nat.sub_eq_zero_of_le hi,add_zero,Nat.cast_sub hi,abs_of_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
    · rw [Nat.sub_eq_zero_of_le hi,zero_add,Nat.cast_sub hi,abs_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr hi)),neg_sub]
  have he : (shiftN:ℝ)/arcScale = 0.900001 := by norm_num [shiftN,arcScale]
  rw [separation,centerRef,centerRef,sub_sub_sub_cancel_right,←sub_div,abs_div,abs_of_pos hp,
      distN,Nat.cast_min,Nat.cast_sub (distance_check i j hij).1,Nat.cast_mul,Nat.cast_ofNat,
      ←min_div_div_right hp.le,mul_div_cancel_right₀ _ hp.ne',sub_div,hh,he]

theorem separated (i j : Fin 13) (hij : j ≠ i) : 5.5 < separation centerRef i j := by
  have he : 55*(arcScale:ℝ) < 10*(distN i j:ℝ) := by exact_mod_cast (distance_check i j hij).2
  rw [cast_distance i j hij,lt_div_iff₀ arith_scale]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndJointExponent -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Wits.Gaussian.V13.EqualMix
open Parameters V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
variable {p : Parameters} {A B g : ℝ → ℝ} {a b y : ℝ}

open Real (exp)
variable {z : ℝ}

theorem exp_base (hz : 0 ≤ z) : 1-z ≤ exp (-z) ∧ exp (-z) ≤ (1+z)⁻¹ := by
  refine ⟨by linarith [Real.add_one_le_exp (-z)],?_⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp z])

theorem exp_sandwich {n : ℕ} (hz : 0 ≤ z) (ht : z < n) :
    (1-z/n)^n ≤ exp (-z) ∧ exp (-z) ≤ ((1+z/n)^n)⁻¹ := by
  have hn := hz.trans_lt ht
  have he : exp (-z) = exp (-(z/n))^n := by
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he,←inv_pow]
  obtain ⟨h,k⟩ := exp_base (div_nonneg hz hn.le)
  exact ⟨pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn).mpr ht.le)) h n,
    pow_le_pow_left₀ (Real.exp_pos _).le k n⟩

def U : ℕ := 2^84
def up (x n : ℕ) := (x+(n-1))/n

theorem up_le (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x:ℝ)/n ≤ up x n := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  have h₁ := Nat.div_add_mod (x+(n-1)) n
  have h₂ := Nat.mod_lt (x+(n-1)) hn
  have h₃ : x ≤ up x n*n := by unfold up;rw [mul_comm];omega
  exact_mod_cast h₃

theorem down_le (x : ℕ) {n : ℕ} (hn : 0 < n) :
    ((x/n:ℕ):ℝ) ≤ (x:ℝ)/n := by
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  exact_mod_cast Nat.div_mul_le_self x n

def sqDown (x : ℕ) := x^2/U
def sqUp (x : ℕ) := up (x^2) U

theorem upos : 0 < U := by decide
theorem uR : 0 < (U:ℝ) := by exact_mod_cast upos

theorem round_square {l h : ℕ} (hl : (l:ℝ)/U ≤ z) (hh : z ≤ (h:ℝ)/U) :
    (sqDown l:ℝ)/U ≤ z^2 ∧ z^2 ≤ (sqUp h:ℝ)/U := by
  have hn : 0 ≤ (l:ℝ)/U := div_nonneg (by positivity) uR.le
  have hu := down_le (l^2) upos
  have hv := up_le (h^2) upos
  rw [Nat.cast_pow] at hu hv
  rw [sqDown,sqUp]
  refine ⟨(div_le_div_of_nonneg_right hu uR.le).trans ?_,le_trans ?_
    (div_le_div_of_nonneg_right hv uR.le)⟩
  · convert pow_le_pow_left₀ hn hl 2 using 1
    ring
  · convert pow_le_pow_left₀ (hn.trans hl) hh 2 using 1
    ring
end Wits.Gaussian.V13.EqualMix
end
end

/- Source module: V13EndJointSquares_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Wits.Gaussian.V13.EqualMix
open Parameters V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
variable {p : Parameters} {A B g : ℝ → ℝ} {a b y : ℝ}

open Real (exp)

def bounds (w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (U-w,up (U*U) (U+w))
  | n+1 => let r := bounds w n; (sqDown r.1, sqUp r.2)

theorem start {w : ℕ} (hw : w < U) :
    ((bounds w 0).1:ℝ)/U ≤ exp (-((w:ℝ)/U)) ∧
    exp (-((w:ℝ)/U)) ≤ ((bounds w 0).2:ℝ)/U := by
  obtain ⟨h₁,h₂⟩ := exp_base (show 0 ≤ (w:ℝ)/U from div_nonneg (by positivity) uR.le)
  have hu := uR
  have hv := up_le (U*U) (show 0 < U+w from Nat.add_pos_left upos w)
  rw [Nat.cast_mul,Nat.cast_add] at hv
  simp only [bounds,Nat.cast_sub hw.le]
  refine ⟨le_trans (le_of_eq ?_) h₁,h₂.trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right hv hu.le))⟩
  · field_simp
  · rw [←one_div]
    field_simp

theorem squares {w : ℕ} (hw : w < U) (n : ℕ) :
    ((bounds w n).1:ℝ)/U ≤ exp (2^n*(-((w:ℝ)/U))) ∧
    exp (2^n*(-((w:ℝ)/U))) ≤ ((bounds w n).2:ℝ)/U := by
  induction n with
  | zero => simpa using start hw
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*(-((w:ℝ)/U)) = 2^n*(-((w:ℝ)/U))+2^n*(-((w:ℝ)/U)) by ring,
      Real.exp_add,←sq]
    exact round_square ih.1 ih.2

def arg (r : ℕ) := r*r*2^29
def gaussian (r : ℕ) := bounds (arg r) 30

end Wits.Gaussian.V13.EqualMix
end
end

/- Source module: V13EndPathKKernels_M -/
@[expose] public section

/-! ### V13EndPathKKernels -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def stepN : ℕ := 800000000000000000
def halfWidth : ℕ := 528000000000000000000
def bigN (d : ℕ) := d+halfWidth
def firstN (d z : ℕ) := d-(halfWidth+2*z*stepN)
def momentN (d z : ℕ) := (firstN d z*bigN d*2^53)/(arcScale^2)
def expN (d z : ℕ) := (EqualMix.bounds (momentN d z) 30).2
def abscissa (z : ℕ) := (z:ℝ)/1000

theorem width_cast : (halfWidth:ℝ) = 0.66*arcScale := by norm_num [arcScale,halfWidth]

theorem major_exp {d z : ℕ} (hd : halfWidth+2*z*stepN ≤ d)
    (hs : momentN d z < EqualMix.U) :
    Real.exp (((abscissa z+0.66)^2-((d:ℝ)/arcScale-abscissa z)^2)/2) ≤
      (expN d z:ℝ)/EqualMix.U := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (EqualMix.squares hs 30).2
  have hq := (div_floor (firstN d z*bigN d*2^53)
    (show 0 < arcScale^2 by norm_num [arcScale])).1
  change (momentN d z:ℝ) ≤ _ at hq
  have h' : (stepN:ℝ) = (arcScale:ℝ)/1000 := by norm_num [arcScale,stepN]
  have hm : (momentN d z:ℝ) ≤
      (((d:ℝ)/arcScale-abscissa z)^2-(abscissa z+0.66)^2)*2^53 := by
    refine hq.trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_mul,firstN,Nat.cast_sub hd,bigN]
    push_cast
    rw [width_cast,h',abscissa]
    have hp := arith_scale
    field_simp
    ring
  norm_num only [EqualMix.U,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hm]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKValues -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

/- One column per list. The common denominators are 800000000000000000000
   for the arc and 2^105 for the lift. The latter uses the exact binary64
   entries read from the decimal text, including their signs. -/
def arcColumns : Fin 157 → List ℤ := ![
  [-39520000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-32297330547593681305600, 4227594799406632000, -56822203476000, -842249600, -2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-25577677563592943206400, 3920141054742445600, -51002222534400, -676849600, -3552800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19335073035252613120000, 3650912443451008800, -44027238744000, -432780000, -2132000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-13497853731550997708800, 3431429424056016000, -34906729951200, -125150400, 1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-7970888267984930406400, 3277533175201152000, -23625027623200, 61296000, 2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2635699710460605235200, 3199972083443062400, -11645999364800, 52632000, 3197600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2635699698814625328000, 3200000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7970888256052771225600, 3277546106962843200, 11692818091200, -68452000, 1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [13497853719058264883200, 3431442008830930400, 22413915701600, -334142400, -710400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [19335073021960860467200, 3650925754592810400, 30735367317600, -704664800, -5684000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [25577677549321076736000, 3920155339210644800, 36730201458400, -999271200, -9236800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [32297330532202538598400, 4227610203149683200, 41430864428000, -1212501600, -12789600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [39520000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-35780134814778300825600, 4319989436598840000, -60026665948800, -819036800, -5684000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [108689242504328473600, 69929833548963200, 776544306400, -109266400, -649600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1846266680634803200, -2014370287132800, -184288176000, 28696800, 408800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-12277675668475200, -35764614694400, -17836967200, -2812800, -746400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2496554470245600, 5760552753600, 2275832800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19202883938400, -1490724800, 48992000, 788000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5655441328800, -21124230400, -15844800, 220800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [195282767200, 622431200, 852800, -280000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [11717248800, 65153600, -212800, 642400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-942249600, -5292000, -212800, 0, 497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10509600, 0, 0, -247200, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-28804594965938680627200, 4067040247811138400, -53948676281600, -768597600, -1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [103891004696443788800, -3000771988432800, 78487333600, 4325600, 1044000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1464237822042103200, 219948267347200, -6549534400, -600800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11656516272260800, 728985381600, 34354400, -1362400, -372800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1667741914436000, -428124775200, 28492800, 0, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2243999604800, 6696011200, -550400, 534400, -240000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3268595795200, 1164422400, 337600, 192800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [71591218400, -48348000, 0, -466400, -372800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6474284000, -2358400, 337600, -448800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-331032000, 962400, 426400, -394400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-8793600, 463200, -275200, 0, -386400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-22335255277882408960000, 3777870976637116800, -47733406916000, -582629600, -1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [99387761539240409600, -2419844910571200, 109820830400, 5672000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1132946677232961600, 182721503008000, -5313652000, 342400, -231200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10419327260221600, 662548645600, -64340000, 0, 212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1098492946428800, -268900917600, 21192000, -250400, 346400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5067818525600, 2665444800, -212800, 0, 390400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1797961647200, 660521600, -390400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [18900076000, -19476800, 0, 469600, -275200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3303396000, -1100800, 0, -497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-97934400, 216000, 0, 316800, 524000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-4752800, 0, 204000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16309909721800920268800, 3530690072365242400, -40123111233600, -332359200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [96037364358468940800, -1601068974402400, 142474743200, 2245600, 613600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-854415720719384000, 157846739444800, -2457589600, 1033600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-9909819075635200, -193833431200, -194777600, -317600, -186400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [758540389317600, -150353256000, 14300000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7959278846400, 1266484800, 177600, 412800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-983911999200, 347543200, -355200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-835839200, -6148800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1638181600, -521600, 799200, -722400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16264000, 0, 0, 239200, 168800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2188800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10649940354937511936000, 3337460611566364000, -30528671501600, -70962400, 2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [94163443039579084800, -683704276604000, 127429444800, -5208000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-597796848142958400, 158083160679200, 1999112000, 282400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11413338860300800, -1632675352800, -191713600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [564187058528800, -102340704800, -1288000, 257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10870959896000, 2734978400, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-595434298400, 144155200, 0, 0, -177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6360815200, -1805600, 0, 0, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [761065600, -411200, 0, -210400, -200000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10150400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-820000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5254559182154404659200, 3212474589766377600, -18906687771200, 135481600, 3730400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93600592896573260800, -85524326540000, 48628961600, -9073600, 164000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-318591346387581600, 182379541875200, 3837121600, -406400, -224000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-14714987801738400, -2003879032800, 132907200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [353672195708000, -169720934400, -15752000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [17304329492800, 4488770400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-387167570400, 156786400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10723396000, -3945600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [377213600, -201600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [14219200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5769051934400, 3168683053304068000, -5769066457600, 218639200, 2400800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93583444683164966400, 602391942400, -7720485600, -195200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-360643200, 198927179052800, -360632800, -650400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16630813475942400, -290273600, 404724000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [433600, -240393915200, 454400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [21908361240000, 412800, -1042400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 285580800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-15734455200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -304000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [16459200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5254559170459113062400, 3212487378771777600, 7211357377600, 35660800, 1776000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93600592896216256000, 85316306140000, 48271395200, 8688800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [318591345722285600, 182376568304800, -4502412000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-14714987808147200, 2003863173600, 125686400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-353672195167200, -169711152000, 16351200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [17304328215200, -4488928000, -168800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [387167597600, 156772800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10721838400, 4092000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-377247200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [14216800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10649940342786870476800, 3337472883736745600, 18377964394400, -251696800, -1065600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [94163443037086016000, 683697735248000, 124938254400, 4652800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [597796847567372800, 158083169009600, -2575344800, 976000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11413338864225600, 1632690148000, -197779200, -288800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-564187058549600, -102340465600, 1883200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10870957332800, -2734888000, 417600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [595434430400, 144176800, 0, 205600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6357840000, 1628800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-760717600, -441600, 0, -215200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10063200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [908000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [16309909708946820300800, 3530702949792687200, 27268916369600, -578172000, -4973600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [96037364352637683200, 1601074184203200, 136646455200, -3856800, -330400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [854415720144633600, 157847259899200, 1883453600, 519200, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-9909819072913600, 193835464000, -195505600, 239200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-758540388525600, -150353067200, -13784800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7959274826400, -1267151200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [983912077600, 347481600, -550400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-831464800, 6538400, 0, 0, 710400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1638464000, -782400, 0, 0, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16134400, -212800, 337600, 390400, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2316800, 359200, -452800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [22335255264128470220800, 3777884743383193600, 33979333124800, -881524000, -9236800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [99387761530429273600, 2419853666482400, 101011113600, -3893600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1132946676567936000, 182722163024000, 4648814400, 668800, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10419327254184800, -662550478400, -61284000, 0, -266400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1098492945894400, -268902345600, -20694400, -172000, -311200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5067814391200, -2665975200, -621600, 268000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1797961734400, 659951200, -355200, 0, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [18906120000, 19035200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3303314400, -1390400, 0, 217600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-97702400, -392000, 177600, 462400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4640800, -347200, 266400, 205600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [28804594951132027289600, 4067055066669424000, 39141856688800, -1113177600, -12789600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [103891004685511462400, 3000782913070400, 67563177600, -3912800, -793600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1464237821242084000, 219949067952000, 5746940800, -566400, 408800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11656516263059200, -728988049600, 36841600, 0, -212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1667741913626400, -428126372000, -26308000, 0, -435200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2244006434400, -6697242400, -461600, 0, 497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3268595935200, 1164326400, 0, 0, -346400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [71598909600, 48565600, 248800, 532800, -301600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6474060800, -2298400, -728000, 415200, -257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-331334400, -191200, -461600, 261600, -212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8996800, 362400, 168800, -416000, 182400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [35780134799050820812800, 4320005176823609600, 44298958812000, -1214811200, -8526400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [108689242758920486400, -69930088381532000, 1031145158400, 104195200, -632800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1846266687970355200, -2014377631546400, 191622576000, 25884800, -284000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-12277675791963200, 35764745525600, -17967280800, 3716000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2496554490672800, 5760574235200, -2297504800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19202890792000, 1490619200, 47996800, 312800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5655441504800, -21124564800, 15844800, 0, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [195292974400, -621636000, 212800, -231200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11716990400, 65040000, 0, -878400, -550400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-941948800, 4224000, 212800, 607200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10375200, -424000, 0, 530400, 612800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def liftRows : Fin 13 → List ℤ := ![
  [15922016206514394833669442240512, 5266594333007315975967764119552, 5199540456612482192903459831808, 5405998334598265171274843029504, 6171771793173645935391274958848, 5885592557094449221820280209408, 254726280318366891730656034816, 4639444930521463813287444480, 9571777263915618067808256, 1314675592138461020160, 6333207357511470],
  [431624274424173401674350592, 15594107699012717988716193251328, 6045188141307353976627970179072, 6285224107195821216691189186560, 7175542139979006731630113980416, 6842819019797446512727340089344, 296154689420986607546558054400, 5393999279411154745858981888, 11128520854851874881273856, 1528493020792734875648, 7363233411402651],
  [45191862448546442641408, 10895375340505827462363480064, 15414359104099902984567715266560, 7534139443603889087033892667392, 8601369520645059904259617718272, 8202532129836847889940276576256, 355002572528858561387004166144, 6465822385435013432754569216, 13339831085023194729414656, 1832214629235497631744, 8826356281202105],
  [83003654924501385216, 17230271018693336611422208, 144503099720599922175572443136, 16030947417014800508285867786240, 10763246717397592376381586538496, 10264165120323040646148533518336, 444229289797141806334554931200, 8090948935314446759340539904, 16692678159203940035461120, 2292725367321257836544, 11044781885281174],
  [1392975546029422080, 289160112314698226991104, 2105292138407212124223832064, 1151491928558827458947048275968, 19193691153937304258468424712192, 13720882115109239353477708120064, 593834729462482663704721620992, 10815780459436354503633272832, 22314359377792974245068800, 3064858575301781225472, 14764391302998394],
  [136997079887187728, 28438468370734891663360, 207052360749159386691141632, 100358376395936733415090421760, 6050081129979485060201497755648, 23571445040800547265093792956416, 891025737941369523642809974784, 16228654686471949581434224640, 33481821700263245288308736, 4598700174063725182976, 22153390502972292],
  [42073636786637872, 8733834253867842273280, 63588551151233429596536832, 30821400576248565919381454848, 1692232765031933456841298673664, 17596654577234192092801175388160, 1692232765031896865094326288384, 30821400576246195372311969792, 63588551151223576941559808, 8733834253865966370816, 42073636786621104],
  [22153390502981048, 4598700174064697212928, 33481821700268313349718016, 16228654686473143651061989376, 891025737941385708453970837504, 8486074146026364289389600702464, 6050081129979410750807646142464, 100358376395930189121881899008, 207052360749129665517453312, 28438468370729107718144, 136997079887134688],
  [14764391303004106, 3064858575302402506752, 22314359377796161110802432, 10815780459437055992051793920, 593834729462488433941744189440, 5655645319906221461990075793408, 19193691153937585733445135368192, 1151491928558795652274679971840, 2105292138406994146043625472, 289160112314650948796416, 1392975546028938240],
  [11044781885285402, 2292725367321713704960, 16692678159206261465284608, 8090948935314940440061411328, 444229289797144409978089504768, 4230812344169555897029717131264, 10763246717397799541964445581312, 16030947417015097745861274238976, 144503099720591460334085079040, 17230271018691309386858496, 83003654924476350464],
  [8826356281205429, 1832214629235850477568, 13339831085024966403424256, 6465822385435367475498713088, 355002572528858420649515810816, 3381022594779604491028328873984, 8601369520645173620150208823296, 7534139443604167184310882795520, 15414359104100733898698965123072, 10895375340505427240130969600, 45191862448536946737152],
  [7363233411405383, 1528493020793021136896, 11128520854853290072997888, 5393999279411420827672903680, 296154689420984848327953612800, 2820558987360265937342940839936, 7175542139979064152525362954240, 6285224107196019375074793488384, 6045188141308139854762946330624, 15594107699014145629798069698560, 431624274424124267248484352],
  [6333207357513768, 1314675592138696163328, 9571777263916756234141696, 4639444930521653479043235840, 254726280318363302924702973952, 2425997375471242196264872312832, 6171771793173643683591461273600, 5405998334598391272064409403392, 5199540456613114948651105386496, 5266594333008690699754018963456, 15922016206517355950424438341632]]

def atIndex (r : List ℤ) (k : ℕ) := r.getD k 0
def zeroT : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k+2 => -zeroT k
def absRow (r : List ℤ) := ∑ j ∈ Finset.range 21, (atIndex r j).natAbs
def movement (r : List ℤ) := ∑ j ∈ Finset.range 21, (atIndex r j).natAbs*(2*j)
def central (r : List ℤ) := ∑ j ∈ Finset.range 21, atIndex r j*zeroT j
def liftScale : ℕ := 2^105
def liftBound (i : Fin 13) := ∑ j : Fin 11, (atIndex (liftRows i) j.val).natAbs
def initial (i : Fin 14) : Fin 157 := ⟨i.val,by omega⟩
def modeIndex (i : Fin 13) (k : Fin 11) : Fin 157 := ⟨14+11*i.val+k.val,by omega⟩
def coeffRow (i : Fin 13) (k : Fin 11) := arcColumns (modeIndex i k)
def others (i : Fin 13) := ∑ k : Fin 10, absRow (coeffRow i k.succ)
def oscillation (i : Fin 13) := ∑ k : Fin 10, absRow (coeffRow i k.succ)*(k.val+1)^2
end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathSwap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem pair_fubini (h : Data μ U V M) (a : ℝ) :
    Integrable (Function.uncurry (measurePair μ U V a)) (volume.prod (μ.prod μ)) := by
  obtain ⟨B,hB⟩ := pair_major h a
  have hi := (gaussian_growth 4).const_mul B
  have hj : Integrable (fun _ => (1:ℝ)) (μ.prod μ) := integrable_const _
  have hx : Measurable (current U V a) := h.first.add (measurable_const.mul h.second)
  have hm := (observation_cont h a).1.measurable
  have hv := h.second
  have hc : Measurable (Function.uncurry (measurePair μ U V a)) := by
    unfold Function.uncurry measurePair w Wits.Variation.P gauss
    fun_prop
  refine (hi.mul_prod hj).mono' hc.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ))
    (ν:=μ.prod μ)).ae hB] with p hp
  simpa only [mul_one] using! hp p.1

theorem from_posterior (h : Data μ U V M) (a y : ℝ) :
    mass μ U V a y * triple (expect μ U V a y) pairTest =
      ∫ x, ∫ z, measurePair μ U V a y (x,z) ∂μ ∂μ := by
  let L := expect μ U V a y
  have he (p q : ℝ × ℝ) : L (pairTest p q) =
      Wits.Variation.P p.1 q.1*(p.2-q.2)^2 :=
    (law h a y).const _
  rw [triple]
  simp_rw [show ∀ p q, expect μ U V a y (pairTest p q) = _ from he]
  rw [mon_weighted h a y,raw,avg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [L,expect,raw,avg]
  rw [←integral_div,←integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [measurePair,w,current,bell,position,div_eq_mul_inv]
  ring

theorem reduce_pairs (h : Data μ U V M) (a : ℝ)
    (hs : ∀ᵐ p ∂μ.prod μ,
      let u := current U V a p.1
      let v := current U V a p.2
      0 ≤ ∫ y, w μ U V a u v y * Wits.Variation.P (y-u) (y-v)) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  have hi := pair_fubini h a
  apply pair_enough h
  have he : (∫ y, mass μ U V a y * triple (expect μ U V a y) pairTest) =
      ∫ y, ∫ p, measurePair μ U V a y p ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with y hy
    exact (from_posterior h a y).trans (integral_prod _ hy).symm
  rw [he,integral_integral_swap hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hs] with p hp
  simp only [measurePair,integral_mul_const]
  exact mul_nonneg hp (sq_nonneg _)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathCellMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def offsetMoment (μ : Measure Ω) (U V : Ω → ℝ) (a y c : ℝ) :=
  avg μ U V (factor y c a)

theorem bound_inside (h : Data μ U V M) {c z : ℝ} (hy : |y-c| ≤ z)
    (hu : ∀ᵐ x ∂μ, |current U V a x-c| ≤ 0.66) :
    μ.real univ*gauss (z+0.66) ≤ mass μ U V a y ∧
    |offsetMoment μ U V a y c| ≤ 0.66*mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg
  constructor
  · rw [←smul_eq_mul,←integral_const]
    exact integral_mono_ae (integrable_const _) hi (hu.mono fun x hx => likelihood_lower hy hx)
  · rw [←integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (hi.const_mul _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right hx (bell_pos _ _ _).le

def remoteCap (μ : Measure Ω) (z D₀ : ℝ) :=
  μ.real univ * ((D₀+0.66)*gauss (D₀-z))

theorem bound_outside (h : Data μ U V M) {c z D₀ : ℝ} (hy : |y-c| ≤ z)
    (hz : z ≤ 2.15) (hD : 5.5 ≤ D₀) (hu : ∀ᵐ x ∂μ, D₀ ≤ |current U V a x-c|) :
    6.16 * mass μ U V a y ≤ remoteCap μ z D₀ ∧
    |offsetMoment μ U V a y c| ≤ remoteCap μ z D₀ := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg remoteCap
  rw [←smul_eq_mul (μ.real univ),←integral_const,←integral_const_mul]
  constructor
  · refine integral_mono_ae (hi.const_mul _) (integrable_const _) ?_
    filter_upwards [hu] with x hx
    exact mul_le_mul (by linarith) (likelihood_upper hy hz hD hx).1
      (bell_pos _ _ _).le (by linarith)
  · refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (integrable_const _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact (likelihood_upper hy hz hD hx).2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathBands -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

structure Bands (μ : Measure Ω) (ν : ι → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    (U V : Ω → ℝ) (M a : ℝ) (J : ι → Set ℝ) (D₀ : ι → ι → ℝ) : Prop where
  split : μ = ∑ i, ν i
  data : ∀ i, Data (ν i) U V M
  support : ∀ i, ∀ᵐ x ∂ν i, current U V a x ∈ J i
  radius : ∀ i, ∃ m, ∀ u ∈ J i, |u-m| ≤ 0.33
  mid : ∀ i, ∀ u ∈ J i, ∀ v ∈ J i, (u+v)/2 ∈ J i
  distant : ∀ i j, j ≠ i → ∀ u ∈ J i, ∀ v ∈ J j, 5.5 ≤ D₀ i j ∧ D₀ i j ≤ |v-u|

theorem band_diameter {u v m : ℝ} (hu : |u-m| ≤ 0.33) (hv : |v-m| ≤ 0.33) :
    |v-u| ≤ 0.66 ∧ |(u+v)/2-m| ≤ 0.33 := by
  rw [abs_le] at hu hv
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem band_space {u v m n d : ℝ} (hu : |u-m| ≤ 0.33) (hv : |v-n| ≤ 0.33)
    (hd : d+0.66 ≤ |n-m|) : d ≤ |v-u| := by
  rw [abs_le] at hu hv
  rcases le_or_gt 0 (n-m) with h|h
  · rw [abs_of_nonneg h] at hd;linarith [le_abs_self (v-u)]
  · rw [abs_of_neg h] at hd;linarith [neg_le_abs (v-u)]

omit [DecidableEq ι] in
theorem sum_avg (hs : μ = ∑ i, ν i) (h : ∀ i, Data (ν i) U V M)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    avg μ U V f = ∑ i, avg (ν i) U V f := by
  unfold avg
  rw [hs]
  exact integral_finsetSum_measure (fun i _ => average_integrable (h i) hf)

omit [DecidableEq ι] in
theorem cover (h : Bands μ ν U V M a J D₀) :
    ∀ᵐ x ∂μ, ∃ i, current U V a x ∈ J i := by
  rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff]
  exact fun i => (h.support i).mono (fun _ hx => ⟨i,hx⟩)

theorem cell_sums (h : Bands μ ν U V M a J D₀) (i : ι) (y c : ℝ) :
    mass μ U V a y = mass (ν i) U V a y +
      ∑ j ∈ Finset.univ.erase i, mass (ν j) U V a y ∧
    offsetMoment μ U V a y c = offsetMoment (ν i) U V a y c +
      ∑ j ∈ Finset.univ.erase i, offsetMoment (ν j) U V a y c := by
  unfold mass offsetMoment
  constructor
  · rw [sum_avg h.split h.data (by unfold bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  · rw [sum_avg h.split h.data (by unfold factor bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

def tableEntry (m : ι → ℝ) (D₀ : ι → ι → ℝ) (z : ℝ) (i j : ι) :=
  (D₀ i j+0.66)*(m j/m i) * Real.exp (((z+0.66)^2-(D₀ i j-z)^2)/2)

def tableRow (m : ι → ℝ) (D₀ : ι → ι → ℝ) (z : ℝ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, tableEntry m D₀ z i j

def weights (ν : ι → Measure Ω) (i : ι) := (ν i).real univ

def SixBounds (m : ι → ℝ) (D₀ : ι → ι → ℝ) (i : ι) : Prop :=
  tableRow m D₀ 1.4 i ≤ 0.044 ∧ tableRow m D₀ 1.6 i ≤ 0.183 ∧
  tableRow m D₀ 1.8 i ≤ 0.976 ∧ tableRow m D₀ 1.95 i ≤ 3.416 ∧
  tableRow m D₀ 2.05 i ≤ 7.808 ∧ tableRow m D₀ 2.15 i ≤ 17.812

omit [Fintype ι] [DecidableEq ι] in
theorem table_ratio (h : Data (ν i) U V M) (D₀ : ι → ι → ℝ) (z : ℝ) (j : ι) :
    remoteCap (ν j) z (D₀ i j) =
      tableEntry (weights ν) D₀ z i j * ((ν i).real univ*gauss (z+0.66)) := by
  have hp := positive_mass h
  have e1 : Real.exp (((z+0.66)^2-(D₀ i j-z)^2)/2)*Real.exp (-((z+0.66)^2/2)) =
      Real.exp (-((D₀ i j-z)^2/2)) := by
    rw [←Real.exp_add];congr 1;ring
  unfold remoteCap tableEntry weights gauss
  rw [←e1]
  field_simp

theorem weighted_remote (h : Data (ν i) U V M) (D₀ : ι → ι → ℝ)
    (ht : tableRow (weights ν) D₀ z i ≤ B) :
    ∑ j ∈ Finset.univ.erase i, remoteCap (ν j) z (D₀ i j) ≤
      B*((ν i).real univ*gauss (z+0.66)) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
    (mul_pos (positive_mass h) (bell_positive _)).le)
  unfold tableRow
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => table_ratio h D₀ z j)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathSegment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def exponential (x : ℝ) := Real.exp (3.3*(x-1.4))
def negativeB (x : ℝ) := min (testB x) 0 * exponential x
def loB (x : ℝ) := x^2*(1-x/5.5)^2-1

theorem connected_integral {f g : ℝ → ℝ} {x z : ℝ} (hx : x ≤ z)
    (hg : Continuous g) (he : ∀ y ∈ Ioo x z, f y = g y) :
    IntervalIntegrable f volume x z := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx]
  refine (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using (he y hy).symm

theorem integrated_line {l r d b : ℝ} :
    (∫ x in l..r, (d*x+b)*exponential x) =
      (d*r+b-d/3.3)*exponential r/3.3-(d*l+b-d/3.3)*exponential l/3.3 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => (d*x+b-d/3.3)*exponential x/3.3)
  · intro x _
    have hv := (hasDerivAt_id' x)
    refine HasDerivAt.congr_deriv ((((((hv.const_mul d).add_const b).sub_const (d/3.3)).mul
      (((hv.sub_const 1.4).const_mul 3.3).exp)).div_const 3.3)) ?_
    unfold exponential
    ring
  · exact Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _

theorem neg_integrable :
    IntervalIntegrable negativeB volume 0 0.8 ∧
    IntervalIntegrable negativeB volume 0.8 1.16 ∧ IntervalIntegrable negativeB volume 1.16 1.4 ∧
    IntervalIntegrable testB volume 1.4 1.8 := by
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

theorem sep_increase {x z : ℝ} (hx : 0 ≤ x) (he : x ≤ z) (hz : z ≤ 2.75) :
    sep x ≤ sep z := by
  have hl : (5.5:ℝ) ≤ 5.5 := le_rfl
  rw [sep,sep,←project _ _ hl,←project _ _ hl]
  exact fixed_increase hl hx he (by linarith)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathHalfAxis_M -/
@[expose] public section

/-! ### V13EndPathHalfAxis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem first_piece :
    -exponential 0.8/3.3 + exponential 0/3.3 ≤ ∫ x in (0:ℝ)..0.8, negativeB x := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 0.8)
    (f:=fun x => (0*x+ -1)*exponential x)
    (Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _)
    neg_integrable.1
  rw [integrated_line] at hh
  have hl (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 0.8) :
      (0*x+ -1)*exponential x ≤ negativeB x := by
    unfold negativeB
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [testB,if_pos hx.2]
    exact le_min (by linarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x/5.5))]) (by linarith)
  exact le_trans (le_of_eq (by ring)) (hh hl)

theorem second_piece :
    (1.2*1.16+ -1.392-1.2/3.3)*exponential 1.16/3.3 -
    (1.2*0.8+ -1.392-1.2/3.3)*exponential 0.8/3.3 ≤
      ∫ x in (0.8:ℝ)..1.16, negativeB x := by
  rw [←integrated_line (d:=1.2) (b:=-1.392) (l:=0.8) (r:=1.16)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _) neg_integrable.2.1 ?_
  intro x hx
  rw [negativeB,testB,if_neg (not_lt.mpr hx.1.le)]
  exact mul_le_mul_of_nonneg_right (le_min (by linarith [left_line hx.1.le hx.2.le])
    (by linarith [hx.2])) (Real.exp_pos _).le

theorem third_piece : 0 ≤ ∫ x in (1.16:ℝ)..1.4, negativeB x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have he := sep_increase (by norm_num) hx.1 (by linarith [hx.2])
  rw [negativeB,testB,if_neg (by linarith [hx.1])]
  exact mul_nonneg (le_min ((show 0 ≤ sep 1.16 by norm_num [sep,plane]).trans he)
    le_rfl) (Real.exp_pos _).le

theorem last_piece : 0.1912 ≤ ∫ x in (1.4:ℝ)..1.8, testB x := by
  let F := fun x : ℝ => 0.278+(x-1.4)
  have hc : Continuous F := by unfold F;fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => 0.278*y+(y-1.4)^2/2) (F x) x := by
    convert ((hasDerivAt_id' x).const_mul 0.278).add
      ((((hasDerivAt_id' x).sub_const 1.4).pow 2).div_const 2) using 1
    unfold F;ring
  have hi := hc.intervalIntegrable (μ:=volume) 1.4 1.8
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi
    neg_integrable.2.2.2 (fun x hx => ?_))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    norm_num
  · rw [testB,if_neg (by linarith [hx.1])]
    exact right_line hx.1.le hx.2.le

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathRadial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def sameP (x : ℝ) := (x^2-0.33^2)^2-3*0.33^2-x^2
def threshold (x : ℝ) := if x ≤ 1.4 then (0.044:ℝ) else if x ≤ 1.6 then 0.183
  else if x ≤ 1.8 then 0.976 else if x ≤ 1.95 then 3.416 else if x ≤ 2.05 then 7.808
  else 17.812
def testM (m x : ℝ) := Real.exp (-x^2/2) *
  (min (sameP x) 0 + max (sameP x) 0 * Real.exp (-0.66^2*x^2/8)/(1+m/(5.5+0.66)))
def sameTest (x : ℝ) := testM (threshold x) x

def iTerm (k j : ℕ) (l r : ℝ) :=
   (r^(2*k+j+1)-l^(2*k+j+1))/((2*k+j:ℕ) + (1:ℝ))
def polyArea (n : ℕ) (z e l r : ℝ) :=
  ∑ k ∈ Finset.range n, ((-z)^k/(k.factorial:ℝ))*
    (iTerm k 4 l r-1.2178*iTerm k 2 l r-(0.31484079+e)*iTerm k 0 l r)
def piece (z e : ℝ) (k : ℕ) (x : ℝ) :=
  ((-z)^k/(k.factorial:ℝ))*(x^(2*k+4)-1.2178*x^(2*k+2)-(0.31484079+e)*x^(2*k+0))

theorem piece_int (z e l r : ℝ) (k : ℕ) :
    (∫ x in l..r, piece z e k x) = ((-z)^k/(k.factorial:ℝ))*
      (iTerm k 4 l r-1.2178*iTerm k 2 l r-(0.31484079+e)*iTerm k 0 l r) := by
  unfold piece
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
    intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  · rfl
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem poly_identity (n : ℕ) (z e x : ℝ) :
    Discrete.polynomial n (z*x^2)*(sameP x-e) = ∑ k ∈ Finset.range n, piece z e k x := by
  rw [Discrete.polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [piece,←neg_mul,mul_pow,←pow_mul,pow_add,pow_add,pow_add]
  unfold sameP
  ring

theorem poly_eval (n : ℕ) (z e l r : ℝ) :
    (∫ x in l..r, Discrete.polynomial n (z*x^2)*(sameP x-e)) = polyArea n z e l r := by
  simp_rw [poly_identity]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => piece_int _ _ _ _ k
  · exact fun k _ => Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _

theorem poly_integrable (n : ℕ) (z e l r : ℝ) :
    IntervalIntegrable (fun x => Discrete.polynomial n (z*x^2)*(sameP x-e)) volume l r := by
  simp_rw [poly_identity]
  exact Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathCrossNumeric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem endpoint_exp : exponential 0.8 ≤ 0.14 ∧ exponential 1.16 ≤ 0.46 := by
  have h₁ := Discrete.even_upper 9 (by decide) (by norm_num : (0:ℝ) ≤ 1.98)
  have h₂ := Discrete.even_upper 7 (by decide) (by norm_num : (0:ℝ) ≤ 0.792)
  unfold exponential
  rw [show (3.3:ℝ)*(0.8-1.4) = -1.98 by norm_num,
    show (3.3:ℝ)*(1.16-1.4) = -0.792 by norm_num]
  constructor
  · exact h₁.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])
  · exact h₂.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])

theorem distinct_integral :
    (0.12:ℝ) < -1.02*Real.exp (-3.3*1.4)/4.6 +
      (∫ x in (0:ℝ)..1.4, min (testB x) 0 * Real.exp (3.3*(x-1.4))) +
      ∫ x in (1.4:ℝ)..1.8, testB x := by
  obtain ⟨h₁,h₂,h₃,_⟩ := neg_integrable
  change (0.12:ℝ) < -1.02*Real.exp (-3.3*1.4)/4.6 +
    (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.8, testB x
  rw [show Real.exp (-3.3*1.4) = exponential 0 by unfold exponential;congr 1;ring,
    ←intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ←intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have ha := first_piece
  have hb := second_piece
  have hd (x : ℝ) : x/3.3 = x*10/33 := by ring
  have he (x : ℝ) : x/4.6 = x*10/46 := by ring
  simp only [hd,he] at ha hb ⊢
  linarith only [ha,hb,third_piece,last_piece,endpoint_exp.1,endpoint_exp.2,
    show 0 < exponential 0 from Real.exp_pos _]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathRadialBounds_M -/
@[expose] public section

/-! ### V13EndPathRadialBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem pre_root {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.2) : sameP x-0.0052 ≤ 0 := by
  have he : x^2 ≤ 1.44 := by nlinarith
  unfold sameP
  linarith only [he,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem after_root {x : ℝ} (hx : 1.2 ≤ x) : 0 < sameP x := by
  have he : 1.44 ≤ x^2 := by nlinarith
  unfold sameP
  linarith only [he,sq_nonneg (x^2-1.44)]

theorem same_lower {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.2) :
    Discrete.polynomial 5 (0.5*x^2)*(sameP x-0.0052) ≤ sameTest x := by
  have he := Discrete.even_upper 5 (by decide) (by positivity : 0 ≤ (0.5:ℝ)*x^2)
  rw [show -(0.5*x^2) = -x^2/2 by ring] at he
  refine (mul_le_mul_of_nonpos_right he (pre_root hx hr)).trans ?_
  rw [sameTest,testM,threshold,if_pos (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_add_of_le_of_nonneg (le_min (by linarith) (pre_root hx hr)) (by positivity)

theorem positive_lower {x m : ℝ} (hx : 1.2 ≤ x) (hm : 0 ≤ m) :
    Discrete.polynomial 10 (0.55445*x^2)*(sameP x-0)/(1+m/6.16) ≤ testM m x := by
  have ht := after_root hx
  have he := Discrete.odd_lower 10 (by decide) (by positivity : 0 ≤ (0.55445:ℝ)*x^2)
  rw [sub_zero,testM,min_eq_right ht.le,max_eq_left ht.le,zero_add,
    show (5.5:ℝ)+0.66 = 6.16 by norm_num,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_)
    (by positivity)
  rw [show -(0.55445*x^2) = -x^2/2 + -0.66^2*x^2/8 by ring,Real.exp_add]
  ring

theorem test_interval {l r m : ℝ} (hle : l ≤ r) (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    IntervalIntegrable sameTest volume l r :=
  connected_integral (g:=testM m) hle (by unfold testM sameP;fun_prop)
    (fun x hx => by rw [sameTest,hm x hx])

theorem start_lower : polyArea 5 0.5 0.0052 0 1.2 ≤
    ∫ x in (0:ℝ)..1.2, sameTest x := by
  rw [←poly_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (poly_integrable _ _ _ _ _)
    (test_interval (m:=0.044) (by norm_num) fun x hx => by
      rw [threshold,if_pos (by linarith [hx.2])])
    (fun _ hx => same_lower hx.1.le hx.2.le)

theorem panel_lower {l r m : ℝ} (hl : 1.2 ≤ l) (hle : l ≤ r) (hp : 0 ≤ m)
    (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    polyArea 10 0.55445 0 l r/(1+m/6.16) ≤ ∫ x in l..r, sameTest x := by
  rw [←poly_eval,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hle ((poly_integrable _ _ _ _ _).div_const _)
    (test_interval hle hm) (fun x hx => by
      rw [sameTest,hm x hx]
      exact positive_lower (hl.trans hx.1.le) hp)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathRadialExact -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
theorem panel_0 : (-0.472:ℝ) < polyArea 5 0.5 0.0052 0 1.2 := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_1 : (0.037:ℝ) < polyArea 10 0.55445 0 1.2 1.4/(1+0.044/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_2 : (0.111:ℝ) < polyArea 10 0.55445 0 1.4 1.6/(1+0.183/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_3 : (0.156:ℝ) < polyArea 10 0.55445 0 1.6 1.8/(1+0.976/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_4 : (0.106:ℝ) < polyArea 10 0.55445 0 1.8 1.95/(1+3.416/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_5 : (0.051:ℝ) < polyArea 10 0.55445 0 1.95 2.05/(1+7.808/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_6 : (0.029:ℝ) < polyArea 10 0.55445 0 2.05 2.15/(1+17.812/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathOtherCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

theorem sum_remote (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B) (ht : tableRow (weights ν) D₀ z i ≤ B) :
    0 ≤ mass μ U V a y-mass (ν i) U V a y ∧
    6.16*(mass μ U V a y-mass (ν i) U V a y) ≤ B*mass (ν i) U V a y ∧
    |offsetMoment μ U V a y c| ≤ (0.66+B)*mass (ν i) U V a y := by
  let S := Finset.univ.erase i
  obtain ⟨m,hm'⟩ := h.radius i
  have hi := bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    (band_diameter (hm' _ hc) (hm' _ hx)).1)
  have hj (j : ι) (hmem : j ∈ S) :
      6.16 * mass (ν j) U V a y ≤ remoteCap (ν j) z (D₀ i j) ∧
      |offsetMoment (ν j) U V a y c| ≤ remoteCap (ν j) z (D₀ i j) := by
    have hh := h.distant i j (Finset.mem_erase.mp hmem).1 c hc
    haveI : NeZero (ν j) := ⟨(h.data j).nonzero⟩
    obtain ⟨x,hx⟩ := (h.support j).exists
    exact bound_outside (h.data j) hy hz (hh _ hx).1
      ((h.support j).mono fun _ hu => (hh _ hu).2)
  have hs := (weighted_remote (h.data i) D₀ ht).trans (mul_le_mul_of_nonneg_left hi.1 hB)
  obtain ⟨hm,hn⟩ := cell_sums h i y c
  rw [hm,add_sub_cancel_left,hn]
  refine ⟨Finset.sum_nonneg (fun j _ => (mass_pos (h.data j) _ _).le),?_,?_⟩
  · rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j hj' => (hj j hj').1).trans hs
  · rw [add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add hi.2 (le_trans ?_ hs)
    have hn' : |∑ j ∈ S, offsetMoment (ν j) U V a y c| ≤
        ∑ j ∈ S, |offsetMoment (ν j) U V a y c| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun j => offsetMoment (ν j) U V a y c)
    exact hn'.trans (Finset.sum_le_sum fun j hj' => (hj j hj').2)

variable [IsFiniteMeasure μ]

theorem control_density (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B) (ht : tableRow (weights ν) D₀ z i ≤ B) :
    |post μ U V a y-c| ≤ 0.66+B ∧
      0 ≤ (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ∧
      (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ≤ B/6.16 := by
  obtain ⟨hp,hq,hr⟩ := sum_remote h hc hy hz hB ht
  have hm := mass_pos (h.data i) a y
  have hn := lt_of_lt_of_le hm (sub_nonneg.mp hp)
  refine ⟨?_,div_nonneg hp hm.le, (div_le_div_iff₀ hm (by norm_num : (0:ℝ)<6.16)).mpr (by linarith only [hq])⟩
  have hu : post μ U V a y-c = offsetMoment μ U V a y c/mass μ U V a y := by
    unfold post offsetMoment
    rw [shift_first hμ y a c,sub_div,mul_div_cancel_right₀ _ hn.ne']
  rw [hu,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr (hr.trans (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp hp) (by linarith)))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathTilt -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {W : ℝ → ℝ} {l : ℝ}

def halfCost (W : ℝ → ℝ) (l x : ℝ) :=
  Wits.Variation.P x (x-l)/l^2 * W x

structure LogSlopes (W : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < W x
  smooth : ∀ x, DifferentiableAt ℝ (fun t => Real.log (W t)) x
  left : ∀ x, x ≤ 0 → 4.6 ≤ deriv (fun t => Real.log (W t)) x
  mid : ∀ x ∈ Icc (0:ℝ) 1.4, 3.3 ≤ deriv (fun t => Real.log (W t)) x
  last : ∀ x ∈ Icc (1.4:ℝ) 1.8, 0 ≤ deriv (fun t => Real.log (W t)) x

theorem tilt (h : LogSlopes W) {x y m : ℝ} (hx : x ≤ y)
    (hd : ∀ t ∈ Icc x y, m ≤ deriv (fun r => Real.log (W r)) t) :
    W x ≤ Real.exp (m*(x-y))*W y := by
  have he := slope_gives_increment hx (fun t _ => (h.smooth t).hasDerivAt) hd
  have hm : Real.log (W x) ≤ m*(x-y)+Real.log (W y) := by linarith
  have hh := Real.exp_le_exp.mpr hm
  rwa [Real.exp_log (h.positive x),Real.exp_add,Real.exp_log (h.positive y)] at hh

def negTail (x : ℝ) := -1.02 * Real.exp (-3.3*1.4)*Real.exp (4.6*x)

theorem half_left (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ≤ 0) :
    negTail x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=4.6) hx (fun t ht => h.left t ht.2)
  have h₁ := tilt h (by norm_num : (0:ℝ) ≤ 1.4) h.mid
  rw [sub_zero] at h₀
  rw [show (3.3:ℝ)*(0-1.4) = -3.3*1.4 by norm_num] at h₁
  have hu := h₀.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  unfold negTail halfCost
  linarith only [hu,mul_le_mul_of_nonneg_right (negative_part x l hl) (h.positive x).le]

theorem half_mid (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.4) :
    negativeB x*W 1.4 ≤ halfCost W l x := by
  have h₀ : W x ≤ exponential x*W 1.4 :=
    tilt h hx.2 (fun t ht => h.mid t ⟨hx.1.trans ht.1,ht.2⟩)
  rw [negativeB,mul_assoc,halfCost]
  exact (mul_le_mul_of_nonpos_left h₀ (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (test_lower hl hx.1 (by linarith [hx.2]))) (h.positive x).le)

theorem half_last (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ∈ Icc (1.4:ℝ) 1.8) :
    testB x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=0) hx.1 (fun t ht => h.last t ⟨ht.1,ht.2.trans hx.2⟩)
  rw [zero_mul,Real.exp_zero,one_mul] at h₀
  exact mul_le_mul (test_lower hl (by linarith [hx.1]) hx.2) h₀
    (h.positive _).le (positive_after hl hx.1 (by linarith [hx.2])).le

theorem tail_integral {a : ℝ} :
    -1.02 * Real.exp (-3.3*1.4)/4.6 ≤ ∫ x in a..0, negTail x := by
  have hd (x : ℝ) : HasDerivAt (fun t => negTail t / 4.6) (negTail x) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).const_mul 4.6).exp.const_mul
      (-1.02 * Real.exp (-3.3*1.4))).div_const 4.6)) ?_
    unfold negTail;ring
  have hi : Continuous negTail := by unfold negTail;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable _ _)]
  simp only [negTail,mul_zero,Real.exp_zero,mul_one]
  exact (le_sub_self_iff _).mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le) (by norm_num))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathCosh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def narrow (x : ℝ) := Real.exp (-0.66^2*x^2/8)/(1+threshold x/6.16)

def LocalRatio (W : ℝ → ℝ) (C b : ℝ) : Prop :=
  0 < C ∧ ∀ x, |x| ≤ 2.15 →
    C*Real.exp (-b*x)*Real.exp (-x^2/2)*narrow |x| ≤ W x ∧
    W x ≤ C*Real.exp (-b*x)*Real.exp (-x^2/2)

def oriented (W : ℝ → ℝ) (d x : ℝ) := W x*Wits.Variation.P (x+d) (x-d)
def symmetric (W : ℝ → ℝ) (d x : ℝ) := oriented W d x+oriented W d (-x)

variable {W : ℝ → ℝ} {d C b : ℝ}

theorem combine_signs (h : LocalRatio W C b) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.15) :
    2*C*Real.cosh (b*x)*Real.exp (-x^2/2)*narrow x ≤ W x+W (-x) ∧
    W x+W (-x) ≤ 2*C*Real.cosh (b*x)*Real.exp (-x^2/2) := by
  have hp := h.2 x (by rwa [abs_of_nonneg hx])
  have hn := h.2 (-x) (by rwa [abs_neg,abs_of_nonneg hx])
  simp only [abs_neg,abs_of_nonneg hx,neg_sq,neg_mul_neg,neg_mul,mul_neg,neg_neg] at hp hn
  rw [Real.cosh_eq]
  constructor
  · linarith only [hp.1,hn.1]
  · linarith only [hp.2,hn.2]

theorem symmetric_lower (h : LocalRatio W C b) (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.33)
    {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.15) :
    2*C*Real.cosh (b*x)*sameTest x ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  have hb : sameP x ≤ Wits.Variation.P (x+d) (x-d) := Wits.Variation.same_cell x d hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (add_pos (hp x) (hp (-x))).le)
  obtain ⟨h₁,h₂⟩ := combine_signs h hx hm
  unfold sameTest testM
  rcases le_total (sameP x) 0 with hl|hl
  · rw [min_eq_left hl,max_eq_right hl,zero_mul,zero_div,add_zero,←mul_assoc]
    exact mul_le_mul_of_nonpos_right h₂ hl
  · rw [min_eq_right hl,max_eq_left hl,zero_add,show (5.5:ℝ)+0.66 = 6.16 by norm_num]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hl)
    unfold narrow;ring

theorem outside (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.33)
    {x : ℝ} (hx : 2.15 ≤ x) : 0 ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  exact mul_nonneg (add_pos (hp x) (hp (-x))).le
    ((after_root (by linarith : 1.2 ≤ x)).le.trans (Wits.Variation.same_cell x d hd))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathRoot -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem same_root : ∃ r ∈ Icc (1.19:ℝ) 1.2, sameP r = 0 ∧
    (∀ x, 0 ≤ x → x < r → sameP x < 0) ∧
    (∀ x, r < x → 0 < sameP x) ∧ (∀ x, 0 < x → sameP x = 0 → x = r) := by
  have hc : Continuous sameP := by unfold sameP;fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (1.19:ℝ) ≤ 1.2)
    hc.continuousOn (show (0:ℝ) ∈ Icc (sameP 1.19) (sameP 1.2) by
      constructor <;> norm_num [sameP])
  have hp (x : ℝ) : 0 < x^2+r^2-1.2178 := by nlinarith [hr.1,sq_nonneg x]
  have hf (x : ℝ) : sameP x = (x^2-r^2)*(x^2+r^2-1.2178) := by
    unfold sameP at he ⊢
    linarith only [he]
  have hl (x : ℝ) (hx : 0 ≤ x) (ht : x < r) : sameP x < 0 := by
    rw [hf];exact mul_neg_of_neg_of_pos (by nlinarith) (hp _)
  have hu (x : ℝ) (hx : r < x) : 0 < sameP x := by
    rw [hf];exact mul_pos (by nlinarith [hr.1]) (hp _)
  refine ⟨r,hr,he,hl,hu,fun x hx hy => ?_⟩
  rcases lt_trichotomy x r with h|h|h
  · exact False.elim ((hl x hx.le h).ne hy)
  · exact h
  · exact False.elim ((hu x h).ne' hy)

theorem radial_sign (x : ℝ) : 0 ≤ sameP x*sameTest x := by
  rw [sameTest,testM,mul_left_comm]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have ht : 0 ≤ threshold x := by unfold threshold;split_ifs <;> norm_num
  rcases le_total (sameP x) 0 with h|h
  · rw [min_eq_left h,max_eq_right h,zero_mul,zero_div,add_zero]
    exact mul_self_nonneg _
  · rw [min_eq_right h,max_eq_left h,zero_add]
    positivity

theorem replace_cosh (b : ℝ) :
    ∃ r ∈ Icc (1.19:ℝ) 1.2, sameP r = 0 ∧
      ∀ x, 0 ≤ x → Real.cosh (b*r)*sameTest x ≤ Real.cosh (b*x)*sameTest x := by
  obtain ⟨r,hr,he,hl,hu,_⟩ := same_root
  refine ⟨r,hr,he,fun x hx => ?_⟩
  have hm (z t : ℝ) (h : 0 ≤ z) (hle : z ≤ t) :
      Real.cosh (b*z) ≤ Real.cosh (b*t) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg (h.trans hle)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  rcases lt_trichotomy x r with h|h|h
  · have ht : sameTest x ≤ 0 := by
      exact le_of_not_gt fun hk => (mul_neg_of_neg_of_pos (hl x hx h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonpos_right (hm x r hx h.le) ht
  · rw [h]
  · have ht : 0 ≤ sameTest x := by
      exact le_of_not_gt fun hk => (mul_neg_of_pos_of_neg (hu x h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonneg_right (hm r x (by linarith [hr.1]) h.le) ht

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathSameNumeric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem same_integral :
    IntervalIntegrable sameTest volume 0 2.15 ∧
      (0.01:ℝ) < ∫ x in (0:ℝ)..2.15, sameTest x := by
  have h0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1.2) : threshold x = 0.044 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u0 := test_interval (by norm_num) h0
  have p0 := panel_0.trans_le start_lower
  have h1 (x : ℝ) (hx : x ∈ Ioo (1.2:ℝ) 1.4) : threshold x = 0.044 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u1 := test_interval (by norm_num) h1
  have p1 := panel_1.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h1)
  have s1 := u0.trans u1
  have h2 (x : ℝ) (hx : x ∈ Ioo (1.4:ℝ) 1.6) : threshold x = 0.183 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u2 := test_interval (by norm_num) h2
  have p2 := panel_2.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h2)
  have s2 := s1.trans u2
  have h3 (x : ℝ) (hx : x ∈ Ioo (1.6:ℝ) 1.8) : threshold x = 0.976 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u3 := test_interval (by norm_num) h3
  have p3 := panel_3.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h3)
  have s3 := s2.trans u3
  have h4 (x : ℝ) (hx : x ∈ Ioo (1.8:ℝ) 1.95) : threshold x = 3.416 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u4 := test_interval (by norm_num) h4
  have p4 := panel_4.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h4)
  have s4 := s3.trans u4
  have h5 (x : ℝ) (hx : x ∈ Ioo (1.95:ℝ) 2.05) : threshold x = 7.808 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u5 := test_interval (by norm_num) h5
  have p5 := panel_5.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h5)
  have s5 := s4.trans u5
  have h6 (x : ℝ) (hx : x ∈ Ioo (2.05:ℝ) 2.15) : threshold x = 17.812 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u6 := test_interval (by norm_num) h6
  have p6 := panel_6.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h6)
  have s6 := s5.trans u6
  refine ⟨s6,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals s5 u6,
    ←intervalIntegral.integral_add_adjacent_intervals s4 u5,
    ←intervalIntegral.integral_add_adjacent_intervals s3 u4,
    ←intervalIntegral.integral_add_adjacent_intervals s2 u3,
    ←intervalIntegral.integral_add_adjacent_intervals s1 u2,
    ←intervalIntegral.integral_add_adjacent_intervals u0 u1]
  linarith only [p0,p1,p2,p3,p4,p5,p6]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathOrient -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {W : ℝ → ℝ} {l : ℝ}

theorem integrate_half (h : LogSlopes W) (hl : 5.5 ≤ l)
    (hi : Integrable (halfCost W l)) {a : ℝ} (ha : a ≤ 0) :
    0 ≤ ∫ x in a..l/2, halfCost W l x := by
  have hf (x z : ℝ) : IntervalIntegrable (halfCost W l) volume x z := hi.intervalIntegrable
  have ht : Continuous negTail := by unfold negTail;fun_prop
  obtain ⟨h₁,h₂,h₃,h₄⟩ := neg_integrable
  have he := (h₁.trans h₂).trans h₃
  have u := intervalIntegral.integral_mono_on ha
    ((ht.intervalIntegrable (μ:=volume) a 0).mul_const (W 1.4)) (hf _ _)
    (fun x hx => half_left h hl hx.2)
  have v := intervalIntegral.integral_mono_on (by norm_num)
    (he.mul_const (W 1.4)) (hf _ _) (fun x hx => half_mid h hl hx)
  have z := intervalIntegral.integral_mono_on (by norm_num)
    (h₄.mul_const (W 1.4)) (hf _ _) (fun x hx => half_last h hl hx)
  rw [intervalIntegral.integral_mul_const] at u v z
  have hg : 0 ≤ ∫ x in (1.8:ℝ)..l/2, halfCost W l x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
      mul_nonneg (positive_after hl (by linarith [hx.1]) hx.2).le (h.positive x).le)
  have hb : (0:ℝ) < -1.02*Real.exp (-3.3*1.4)/4.6 +
      (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.8, testB x :=
    lt_trans (by norm_num : (0:ℝ) < 0.12) distinct_integral
  have hn := mul_pos hb (h.positive 1.4)
  have hu := mul_le_mul_of_nonneg_right (tail_integral (a:=a)) (h.positive 1.4).le
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf a 1.8) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 1.4) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 0) (hf _ _)]
  linarith only [hu,u,v,z,hg,hn]

theorem reflection (W : ℝ → ℝ) (l x : ℝ) :
    halfCost (fun t => W (l-t)) l x = halfCost W l (l-x) := by
  unfold halfCost Wits.Variation.P
  ring

theorem both_halves (h : LogSlopes W) (h' : LogSlopes (fun x => W (l-x)))
    (hl : 5.5 ≤ l) (hi : Integrable (halfCost W l)) :
    0 ≤ ∫ x, halfCost W l x := by
  have hj : Integrable (halfCost (fun t => W (l-t)) l) := by
    rw [show halfCost (fun t => W (l-t)) l = fun x => halfCost W l (l-x)
      from funext (reflection W l)]
    exact (integrable_comp_sub_left _ _).mpr hi
  have hw (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ ∫ t in -x..l+x, halfCost W l t := by
    have hv := integrate_half h' hl hj (neg_nonpos.mpr hx)
    simp_rw [reflection W l] at hv
    rw [intervalIntegral.integral_comp_sub_left,show l-l/2=l/2 by ring,sub_neg_eq_add] at hv
    rw [←intervalIntegral.integral_add_adjacent_intervals (show IntervalIntegrable (halfCost W l) volume (-x) (l/2) from hi.intervalIntegrable)
      hi.intervalIntegrable]
    exact add_nonneg (integrate_half h hl hi (neg_nonpos.mpr hx)) hv
  exact ge_of_tendsto (intervalIntegral_tendsto_integral hi
    (a:=fun x : ℝ => -x) (b:=fun x => l+x) (l:=atTop)
    tendsto_neg_atTop_atBot (tendsto_atTop_add_const_left _ _ tendsto_id))
    ((eventually_ge_atTop 0).mono hw)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathFar -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem sufficient_log {W q : ℝ → ℝ} {l : ℝ} (hl : 5.5 ≤ l)
    (hp : ∀ x, 0 < W x)
    (hd : ∀ x, HasDerivAt (fun t => Real.log (W t)) (l-x-q x) x)
    (hm : Monotone q) (h₁ : q 1.4 ≤ 0.66+0.044) (h₂ : q 1.8 ≤ 0.66+0.976) :
    LogSlopes W := by
  refine ⟨hp,fun x => (hd x).differentiableAt,?_,?_,?_⟩
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm (show x ≤ 1.4 by linarith)]
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm hx.2,hx.2]
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm hx.2,hx.2]

def endpoint (b : ℝ → ℝ) (u : ℝ) : Prop :=
  (∀ y, |y-u| ≤ 1.4 → |b y-u| ≤ 0.66+0.044) ∧
  (∀ y, |y-u| ≤ 1.8 → |b y-u| ≤ 0.66+0.976)

theorem left_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.5 ≤ v-u)
    (he : endpoint (post μ U V a) u) :
    LogSlopes (fun x => w μ U V a u v (u+x)) := by
  refine sufficient_log (q:=fun x => post μ U V a (u+x)-u) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (u+x)).comp x ((hasDerivAt_id' x).const_add u)) ?_
    unfold r;ring
  · exact fun x y hxy => sub_le_sub_right (post_monotone h a (add_le_add le_rfl hxy)) u
  · exact (abs_le.mp (he.1 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2
  · exact (abs_le.mp (he.2 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2

theorem right_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.5 ≤ v-u)
    (he : endpoint (post μ U V a) v) :
    LogSlopes (fun x => w μ U V a u v (v-x)) := by
  refine sufficient_log (q:=fun x => v-post μ U V a (v-x)) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (v-x)).comp x ((hasDerivAt_id' x).const_sub v)) ?_
    unfold r;ring
  · exact fun x y hxy => sub_le_sub_left (post_monotone h a (sub_le_sub_left hxy v)) v
  · exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (he.1 _
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos (by norm_num)])))
  · exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (he.2 _
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos (by norm_num)])))

theorem P_integrable (h : Data μ U V M) (a u v : ℝ) :
    Integrable (fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)) := by
  have hU := Growth.id.sub (Growth.con u)
  have hV := Growth.id.sub (Growth.con v)
  exact w_integrable h a u v ((((hU.sq.mul hV.sq).add (hU.mul hV)).sub hU.sq).sub hV.sq)

theorem far_pair (h : Data μ U V M) (a u v : ℝ) (hl : 5.5 ≤ v-u)
    (hu : endpoint (post μ U V a) u) (hv : endpoint (post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun t => w μ U V a u v (u+t)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have he : halfCost W (v-u) = fun x => F (u+x)/(v-u)^2 := by
    funext x
    unfold halfCost F W
    rw [add_sub_cancel_left,show u+x-v = x-(v-u) by ring]
    ring
  have hi : Integrable (halfCost W (v-u)) := by
    rw [he]
    have h₀ := (integrable_comp_sub_left F u).mpr (P_integrable h a u v)
    have h₁ := (integrable_comp_sub_left (fun x => F (u-x)) 0).mpr h₀
    simp only [zero_sub,sub_neg_eq_add] at h₁
    exact h₁.div_const _
  have hh : (fun x => W (v-u-x)) = fun x => w μ U V a u v (v-x) := by
    funext x
    unfold W
    rw [show u+(v-u-x) = v-x by ring]
  have hq := both_halves (left_log h a u v hl hu)
    (by rw [hh];exact right_log h a u v hl hv) hl hi
  rw [he,integral_div,integral_add_left_eq_self F u] at hq
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < v-u)),zero_mul] at hq
  exact hq

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathRelDensity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def multiplier (ν : Measure Ω) (U V : Ω → ℝ) (a c d : ℝ) :=
  gauss d^2/mass ν U V a c

def excess (μ ν : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  (mass μ U V a (c+x)-mass ν U V a (c+x))/mass ν U V a (c+x)

theorem excess_ratio (h : Data ν U V N) (μ : Measure Ω) (a c x : ℝ) :
    1+excess μ ν U V a c x = mass μ U V a (c+x)/mass ν U V a (c+x) := by
  rw [excess,sub_div,div_self (mass_pos h _ _).ne']
  ring

theorem shifted_product (c d x : ℝ) :
    gauss (c+x-(c-d))*gauss (c+x-(c+d))*Real.exp (x^2/2) =
    gauss d^2*Real.exp (-x^2/2) := by
  unfold gauss
  rw [mul_mul_mul_comm, mul_assoc,←Real.exp_add,←Real.exp_add,
    mul_pow, sq unitFactor,sq (Real.exp _),mul_assoc (unitFactor*unitFactor) _ _,←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem proportional (h : Data μ U V M) (h' : Data ν U V N) (a c d x : ℝ) :
    w μ U V a (c-d) (c+d) (c+x) =
      multiplier ν U V a c d*Real.exp (-x^2/2) / generating ν U V a c x /
        (1+excess μ ν U V a c x) := by
  rw [likelihood_ratio h',cumulant,Real.exp_sub,Real.exp_add,
    Real.exp_log (mass_pos h' _ _),Real.exp_log (mass_pos h' _ _),excess_ratio h']
  have hm := mass_pos h a (c+x)
  have hn := mass_pos h' a (c+x)
  have hz := mass_pos h' a c
  unfold w multiplier
  field_simp
  have he := shifted_product c d x
  simp only [add_sub_sub_cancel,add_sub_add_left_eq_sub] at he
  rw [show c+x-(c-d) = x+d by ring,show c+x-(c+d) = x-d by ring,show -(x^2/2) = -x^2/2 by ring]
  linear_combination he

theorem scalar_ratio {K t x B q g r : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hx : 0 < x) (hg : 1 ≤ t*g) (hr : t*g ≤ B)
    (hq : 1 ≤ q) (hu : q ≤ r) :
    K*t*x*(B⁻¹/r) ≤ K*x/g/q ∧ K*x/g/q ≤ K*t*x := by
  have hg' : 0 < g := pos_of_mul_pos_right (by linarith : 0 < t*g) ht.le
  have hq' : 0 < q := by linarith
  have hb : 0 < B := by linarith
  have hr' : 0 < r := by linarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathClose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem narrow_positive {W : ℝ → ℝ} {C b d : ℝ}
    (h : LocalRatio W C b) (hp : ∀ x, 0 < W x)
    (hd : |d| ≤ 0.33) (hi : Integrable (oriented W d)) :
    0 < ∫ x, oriented W d x := by
  obtain ⟨r,_,_,hs⟩ := replace_cosh b
  let k := 2*C*Real.cosh (b*r)
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) h.1) (Real.cosh_pos _)
  have hb : k*(∫ x in (0:ℝ)..2.15, sameTest x) ≤
      ∫ x in (0:ℝ)..2.15, symmetric W d x := by
    have hi' : Integrable (symmetric W d) := hi.add (hi.comp_neg)
    rw [←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (same_integral.1.const_mul k) hi'.intervalIntegrable ?_
    intro x hx
    unfold k
    rw [mul_assoc]
    have ht := mul_le_mul_of_nonneg_left (hs x hx.1)
      (mul_pos (by norm_num : (0:ℝ)<2) h.1).le
    exact ht.trans (by rw [←mul_assoc];exact symmetric_lower h hp hd hx.1 hx.2)
  have hl : 0 < ∫ x in (0:ℝ)..2.15, symmetric W d x :=
    lt_of_lt_of_le (mul_pos hk ((by norm_num : (0:ℝ)<0.01).trans same_integral.2)) hb
  have hT : ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..2.15, symmetric W d x) ≤
      ∫ x in -T..T, oriented W d x := by
    filter_upwards [eventually_ge_atTop (2.15:ℝ)] with T hT
    have hi' : Integrable (symmetric W d) := hi.add hi.comp_neg
    have hh : (∫ x in (0:ℝ)..T, symmetric W d x) = ∫ x in -T..T, oriented W d x := by
      rw [show symmetric W d = fun x => oriented W d x+oriented W d (0-x) by
        funext x;rw [zero_sub];rfl]
      have hn : Integrable (fun x => oriented W d (0-x)) :=
        (integrable_comp_sub_left _ _).mpr hi
      rw [intervalIntegral.integral_add hi.intervalIntegrable hn.intervalIntegrable,
        intervalIntegral.integral_comp_sub_left,sub_zero,zero_sub,add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    rw [←hh,←intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable (symmetric W d) volume 0 2.15 from hi'.intervalIntegrable)
      (show IntervalIntegrable (symmetric W d) volume 2.15 T from hi'.intervalIntegrable)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT
      (fun x hx => outside hp hd hx.1))
  exact hl.trans_le (ge_of_tendsto (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) hT)

theorem close_pair (h : Data μ U V M) (a u v c d : ℝ) (hu : u = c-d) (hv : v = c+d)
    (hd : |d| ≤ 0.33) {C b : ℝ} (he : LocalRatio (fun x => w μ U V a u v (c+x)) C b) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun x => w μ U V a u v (c+x)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have hoff : (fun x => F (c+x)) = oriented W d := by
    funext x
    unfold F oriented W
    rw [show c+x-u = x+d by linarith,show c+x-v = x-d by linarith]
  have h₀ := (integrable_comp_sub_left F c).mpr (P_integrable h a u v)
  have h₁ := (integrable_comp_sub_left (fun x => F (c-x)) 0).mpr h₀
  simp only [zero_sub,sub_neg_eq_add] at h₁
  change 0 < ∫ y, F y
  rw [←integral_add_left_eq_self F c]
  have h₂ : Integrable (oriented W d) := hoff ▸ h₁
  exact (integral_congr_ae (.of_forall (congrFun hoff))).symm ▸
    narrow_positive he (fun _ => w_pos h _ _ _ _) hd h₂

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathNear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def DensityBounds (μ ν : Measure Ω) (U V : Ω → ℝ) (a c : ℝ) : Prop :=
  ∀ x, |x| ≤ 2.15 → 0 ≤ excess μ ν U V a c x ∧ excess μ ν U V a c x ≤ threshold |x|/6.16

theorem from_table (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (he : DensityBounds μ ν U V a c) (d : ℝ) :
    LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) (multiplier ν U V a c d)
      (post ν U V a c-c) := by
  have hK : 0 < multiplier ν U V a c d :=
    div_pos (pow_pos (mul_pos norm_pos (Real.exp_pos _)) 2) (mass_pos h' _ _)
  refine ⟨hK,?_⟩
  intro x hx
  have ht := tilt_bounds h' hc c x
  have hl := he x hx
  simp only [proportional h h',narrow,sq_abs]
  rw [show -0.66^2*x^2/8 = -(0.66^2*x^2/8) by ring,Real.exp_neg (0.66^2*x^2/8)]
  exact scalar_ratio hK (Real.exp_pos _) (Real.exp_pos _) ht.1 ht.2
    (le_add_of_nonneg_right hl.1) (add_le_add_right hl.2 1)

theorem same_sign (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (u v : ℝ) (hd : |v-u| ≤ 0.66) (he : DensityBounds μ ν U V a ((u+v)/2)) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let c := (u+v)/2
  let d := (v-u)/2
  have hu : u = c-d := by unfold c d;ring
  have hv : v = c+d := by unfold c d;ring
  have ha : |d| ≤ 0.33 := by
    rw [abs_le] at hd ⊢
    unfold d;constructor <;> linarith
  have hh := from_table h h' hc he d
  change LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) _ _ at hh
  rw [←hu,←hv] at hh
  exact close_pair h a u v c d hu hv ha hh

theorem different_sign (h : Data μ U V M) (a u v : ℝ) (hl : 5.5 ≤ |v-u|)
    (hu : endpoint (post μ U V a) u) (hv : endpoint (post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  rcases le_total u v with hf|hf
  · rw [abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    exact far_pair h a u v hl hu hv
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    refine le_trans (far_pair h a v u hl hv hu) (le_of_eq ?_)
    exact integral_congr_ae (.of_forall fun y => by unfold w Wits.Variation.P;ring)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

theorem endpoints (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (ht : SixBounds (weights ν) D₀ i) : endpoint (post μ U V a) c := by
  constructor
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num) (by norm_num) ht.1).1
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num) (by norm_num) ht.2.2.1).1

theorem all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (ht : SixBounds (weights ν) D₀ i) : DensityBounds μ (ν i) U V a c := by
  intro x hx
  have hs {z B : ℝ} (hx : |x| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B)
      (ht : tableRow (weights ν) D₀ z i ≤ B) :
      0 ≤ excess μ (ν i) U V a c x ∧ excess μ (ν i) U V a c x ≤ B/6.16 :=
    (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz hB ht).2
  unfold threshold
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  split_ifs with h1 h2 h3 h4 h5
  · exact hs h1 (by norm_num) (by norm_num) h₁
  · exact hs h2 (by norm_num) (by norm_num) h₂
  · exact hs h3 (by norm_num) (by norm_num) h₃
  · exact hs h4 (by norm_num) (by norm_num) h₄
  · exact hs h5 (by norm_num) (by norm_num) h₅
  · exact hs hx (by norm_num) (by norm_num) h₆

theorem pair_from_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀)
    (ht : ∀ i, SixBounds (weights ν) D₀ i) {u v : ℝ} {j : ι} (hu : u ∈ J i) (hv : v ∈ J j) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  by_cases hj : j = i
  · subst j
    obtain ⟨m,hm⟩ := h.radius i
    have hh : smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx => hm _ hx⟩
    have hd := (band_diameter (hm _ hu) (hm _ hv)).1
    exact (same_sign hμ (h.data i) hh u v hd
      (all_columns hμ h (h.mid i u hu v hv) (ht i))).le
  · obtain ⟨hd,he⟩ := h.distant i j hj u hu v hv
    exact different_sign hμ a u v (hd.trans he) (endpoints hμ h hu (ht i))
      (endpoints hμ h hv (ht j))

theorem fitted_convexity (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀)
    (ht : ∀ i, SixBounds (weights ν) D₀ i) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  apply reduce_pairs hμ a
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cover h),
    Measure.quasiMeasurePreserving_snd.ae (cover h)] with p hp hq
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact pair_from_columns hμ h ht hi hj

theorem fixed_convexity {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Bands μ ν U V M a J D₀) (ht : ∀ i, SixBounds (weights ν) D₀ i) :
    0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) a := by
  rw [classical_effort hμ h' hw]
  exact le_add_of_nonneg_right (fitted_convexity hμ h ht)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathTrial -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {ν : Fin 13 → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
  {A E L : Fin 13 → ℝ}

def rangeAt (A L : Fin 13 → ℝ) (a : ℝ) (i : Fin 13) :=
  {s | |s-blend a (A i) (L i)| ≤ 0.33 ∧ allowed A i s}

theorem range_mid (A L : Fin 13 → ℝ) (a : ℝ) (i : Fin 13)
    (u : ℝ) (hu : u ∈ rangeAt A L a i) (v : ℝ) (hv : v ∈ rangeAt A L a i) :
    (u+v)/2 ∈ rangeAt A L a i := by
  refine ⟨(band_diameter hu.1 hv.1).2,fun hi => ?_,fun hi => ?_⟩
  · linarith [hu.2.1 hi,hv.2.1 hi]
  · linarith [hu.2.2 hi,hv.2.2 hi]

structure Trial (μ : Measure Ω) (ν : Fin 13 → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    (U V : Ω → ℝ) (M : ℝ) (A E L : Fin 13 → ℝ) : Prop where
  split : μ = ∑ i, ν i
  data : ∀ i, Data (ν i) U V M
  central : ∀ i, |A i-E i| ≤ 0.0000005
  ordered : StrictMono E
  gaps : ∀ i j, j ≠ i → 5.5 ≤ separation E i j
  endpoints : ∀ i, ∀ᵐ x ∂ν i, |U x-A i| ≤ 0.20 ∧
    |U x+V x-L i| ≤ 0.33 ∧ allowed A i (U x+V x)

omit [IsFiniteMeasure μ] in
theorem trial_bands (h : Trial μ ν U V M A E L) (ha : a ∈ Icc (0:ℝ) 1) :
    Bands μ ν U V M a (rangeAt A L a) (separation E) := by
  refine ⟨h.split,h.data,?_,fun i => ⟨blend a (A i) (L i),fun _ hs => hs.1⟩,
    range_mid A L a,fun i j hj _ hu _ hv =>
      ⟨h.gaps i j hj,band_gap h.central h.ordered hj hu.2 hv.2⟩⟩
  intro i
  filter_upwards [h.endpoints i] with x hx
  obtain ⟨hu,ht,hb⟩ := hx
  have hh : allowed A i (U x) := by
    rw [abs_le] at hu
    exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  rw [show current U V a x = blend a (U x) (U x+V x) by
    simp only [current,position,atTime,blend];ring]
  exact ⟨blend_abs ha hu ht,blend_allowed ha hh hb⟩

theorem segment_lower {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Trial μ ν U V M A E L) (ht : ∀ i, SixBounds (weights ν) (separation E) i) :
    ∀ t ∈ Icc (0:ℝ) 1, 0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) t :=
  fun _ ha => fixed_convexity hμ h' hw (trial_bands h ha) ht

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKEntry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def numeratorN (i j : Fin 13) (z : ℕ) :=
  bigN (distN i j)*hiN j*expN (distN i j) z*100000000
def denominatorN (i : Fin 13) := arcScale*loN i*EqualMix.U
def limitN (i j : Fin 13) (z : ℕ) := EqualMix.up (numeratorN i j z) (denominatorN i)

theorem loN_pos (i : Fin 13) : 0 < (loN i:ℝ) := by exact_mod_cast (mass_subtract i).2.2

theorem weight_ratio {m : Fin 13 → ℝ} (hm : boxedMass m) (i j : Fin 13) :
    0 ≤ m j/m i ∧ m j/m i ≤ (hiN j:ℝ)/loN i := by
  have hp (k) := (mul_pos massUnit_pos (loN_pos k)).trans_le (hm k).1
  refine ⟨(div_pos (hp j) (hp i)).le,(div_le_div_iff₀ (hp i) (loN_pos i)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right (hm j).2 (loN_pos i).le).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hm i).1 (Nat.cast_nonneg _)))

theorem limitN_cap (i j : Fin 13) (z : ℕ) :
    ((distN i j:ℝ)/arcScale+0.66)*((hiN j:ℝ)/loN i)*
      ((expN (distN i j) z:ℝ)/EqualMix.U) ≤ (limitN i j z:ℝ)/100000000 := by
  have hp := arith_scale
  have hq := loN_pos i
  have hs := EqualMix.uR
  have hd : 0 < denominatorN i := by
    exact mul_pos (mul_pos (by norm_num [arcScale]) (mass_subtract i).2.2) EqualMix.upos
  refine (le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr
    (le_trans (le_of_eq ?_) (EqualMix.up_le _ hd))
  unfold numeratorN denominatorN bigN
  push_cast
  rw [width_cast]
  field_simp

def safeArg (i j : Fin 13) (z : ℕ) : Prop :=
  halfWidth+2*z*stepN ≤ distN i j ∧ momentN (distN i j) z < EqualMix.U

theorem major_entry {m : Fin 13 → ℝ} (hm : boxedMass m) (i j : Fin 13)
    (hij : j ≠ i) (z : ℕ) (hs : safeArg i j z) :
    tableEntry m (separation centerRef) (abscissa z) i j ≤ (limitN i j z:ℝ)/100000000 := by
  rw [tableEntry,cast_distance i j hij]
  have hh := weight_ratio hm i j
  refine le_trans ?_ (limitN_cap i j z)
  have hp := arith_scale
  have hD : 0 ≤ (distN i j:ℝ)/arcScale+0.66 :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh.2 hD)
    (major_exp hs.1 hs.2) (Real.exp_pos _).le
      (mul_nonneg hD (div_nonneg (Nat.cast_nonneg _) (loN_pos i).le))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKRow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def columnTest (z cap : ℕ) : Prop :=
  ∀ i : Fin 13,
    (∀ j : Fin 13, j ≠ i → halfWidth+2*z*stepN ≤ distN i j ∧
      momentN (distN i j) z < EqualMix.U) ∧
    (∑ j ∈ Finset.univ.erase i, limitN i j z) ≤ cap * 100000

theorem column_sound {m : Fin 13 → ℝ} (hm : boxedMass m) {z cap : ℕ}
    (hc : columnTest z cap) (i : Fin 13) :
    tableRow m (separation centerRef) (abscissa z) i ≤ abscissa cap := by
  have hs : ∑ j ∈ Finset.univ.erase i, (limitN i j z:ℝ) ≤ (cap:ℝ)*100000 := by
    exact_mod_cast (hc i).2
  unfold tableRow
  refine le_trans (Finset.sum_le_sum (fun j hj =>
    major_entry hm i j (Finset.mem_erase.mp hj).1 z ((hc i).1 j (Finset.mem_erase.mp hj).1))) ?_
  rw [←Finset.sum_div,abscissa]
  linarith only [hs]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKTest1400_M -/
@[expose] public section

/-! ### V13EndPathKTest1400 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_1400 : columnTest 1400 44 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKTest1600 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_1600 : columnTest 1600 183 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKTest1800 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_1800 : columnTest 1800 976 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKTest1950 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_1950 : columnTest 1950 3416 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKTest2050 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_2050 : columnTest 2050 7808 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathKTest2150 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

set_option maxHeartbeats 200000000
set_option Elab.async false

theorem column_2150 : columnTest 2150 17812 := by
  unfold columnTest
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathKTrueTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


theorem columns_for_intervals {m : Fin 13 → ℝ} (hm : boxedMass m) (i : Fin 13) :
    SixBounds m (separation centerRef) i := by
  have h1400 := column_sound hm column_1400 i
  have h1600 := column_sound hm column_1600 i
  have h1800 := column_sound hm column_1800 i
  have h1950 := column_sound hm column_1950 i
  have h2050 := column_sound hm column_2050 i
  have h2150 := column_sound hm column_2150 i
  norm_num [abscissa] at h1400 h1600 h1800 h1950 h2050 h2150
  unfold SixBounds
  norm_num
  exact ⟨h1400,h1600,h1800,h1950,h2050,h2150⟩

theorem mass_table {t : Fin 14 → ℝ} (ht : nearCuts t) (i : Fin 13) :
    SixBounds (cellMass t) (separation centerRef) i :=
  columns_for_intervals (true_bounds ht) i

theorem arbitrary_switches (t : Fin 14 → ℝ)
    (ht : ∀ i, |t i-cutRef i| ≤ 0.00200011) (i : Fin 13) :
    tableRow (cellMass t) (separation centerRef) 1.4 i ≤ 0.044 ∧
    tableRow (cellMass t) (separation centerRef) 1.6 i ≤ 0.183 ∧
    tableRow (cellMass t) (separation centerRef) 1.8 i ≤ 0.976 ∧
    tableRow (cellMass t) (separation centerRef) 1.95 i ≤ 3.416 ∧
    tableRow (cellMass t) (separation centerRef) 2.05 i ≤ 7.808 ∧
    tableRow (cellMass t) (separation centerRef) 2.15 i ≤ 17.812 :=
  mass_table (t:=t) (fun j => (ht j).trans (by norm_num)) i

theorem reference_table (i : Fin 13) :
    SixBounds (cellMass cutRef) (separation centerRef) i :=
  mass_table (t:=cutRef) (fun _ => by norm_num) i

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem with_real_masses {ν : Fin 13 → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
    {A L : Fin 13 → ℝ} {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Trial μ ν U V M A centerRef L) {t : Fin 14 → ℝ} (ht : nearCuts t)
    (hm : weights ν = cellMass t) :
    ∀ a ∈ Icc (0:ℝ) 1, 0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) a := by
  apply segment_lower hμ h' hw h
  rw [hm];exact mass_table ht

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKCurve -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def arcSeries (r : List ℤ) (s : ℝ) :=
  (∑ k ∈ Finset.range 21, (atIndex r k:ℝ)*cheb k s)/(arcScale:ℝ)

theorem zero_value (k : ℕ) : cheb k 0 = (zeroT k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,zeroT]
  | one => simp [cheb,zeroT]
  | more k ih _ => rw [recur,zeroT,ih];simp

theorem series_zero (r : List ℤ) : arcSeries r 0 = (central r:ℝ)/arcScale := by
  unfold arcSeries central
  simp only [zero_value,Int.cast_sum,Int.cast_mul]

theorem real_coeff (r : List ℤ) {s : ℝ} (hs : |s| ≤ 1) :
    |arcSeries r s| ≤ (absRow r:ℝ)/arcScale := by
  rw [arcSeries,abs_div,abs_of_pos arith_scale]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [absRow,Nat.cast_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex r k:ℝ)*cheb k s)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded k hs)

theorem arc_drift (r : List ℤ) {s : ℝ} (hs : |s| ≤ 0.00000875)
    (hv : movement r*1000 ≤ 11*arcScale) :
    |arcSeries r s-arcSeries r 0| ≤ 0.00000011 := by
  have hn : (movement r:ℝ)*1000 ≤ 11*(arcScale:ℝ) := by exact_mod_cast hv
  have hp := arith_scale
  rw [arcSeries,arcSeries,←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,←Finset.sum_sub_distrib]
  refine le_trans ?_ (show (movement r:ℝ)*|s| ≤ 0.00000011*arcScale by
    linarith only [hn,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (movement r)),hp])
  rw [movement,Nat.cast_sum,Finset.sum_mul]
  apply le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex r k:ℝ)*cheb k s-(atIndex r k:ℝ)*cheb k 0))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [←mul_sub,abs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_move (hs.trans (by norm_num)) k) (abs_nonneg _)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKConfirm -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


set_option maxHeartbeats 250000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem switch_file : ∀ i : Fin 14, central (arcColumns (initial i)) = cutZ i ∧
    movement (arcColumns (initial i))*1000 ≤ 11*arcScale := by decide +kernel

theorem center_file : ∀ i : Fin 13, central (coeffRow i 0)+50*(arcScale:ℤ) = (centerN i:ℤ) ∧
    movement (coeffRow i 0)*1000 ≤ 11*arcScale := by decide +kernel

theorem row_file : ∀ i : Fin 13, others i*100 ≤ 14*arcScale ∧
    oscillation i*100 ≤ 15*arcScale ∧ liftBound i*10 ≤ 11*liftScale := by decide +kernel

theorem width_file : ∀ i : Fin 13, 6581*(arcScale:ℤ) ≤
    (cutZ i.succ-cutZ i.castSucc)*1000 ∧
    (cutZ i.succ-cutZ i.castSucc)*1000 ≤ 9039*(arcScale:ℤ) := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKCenters -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def pinned : ℝ := 3.29462462351828166
def phaseVar (θ : ℝ) := (θ-pinned)/0.004
def phaseCut (θ : ℝ) (i : Fin 14) := arcSeries (arcColumns (initial i)) (phaseVar θ)
def phaseCenter (θ : ℝ) (i : Fin 13) := arcSeries (coeffRow i 0) (phaseVar θ)
def phaseLength (θ : ℝ) (i : Fin 13) := phaseCut θ i.succ - phaseCut θ i.castSucc
def displaced (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 14) := phaseCut θ i + v i

theorem switch_zero (i : Fin 14) : phaseCut pinned i = cutRef i := by
  rw [phaseCut,phaseVar,sub_self,zero_div,series_zero,(switch_file i).1];rfl

theorem center_zero (i : Fin 13) : phaseCenter pinned i = centerRef i := by
  rw [phaseCenter,phaseVar,sub_self,zero_div,series_zero,centerRef]
  have hh : (central (coeffRow i 0):ℝ)+50*arcScale = (centerN i:ℝ) := by
    exact_mod_cast (center_file i).1
  rw [←hh,add_div,mul_div_cancel_right₀ _ arith_scale.ne',add_sub_cancel_right]

variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem normalized_phase (ht : |θ-pinned| ≤ 0.000000035) : |phaseVar θ| ≤ 0.00000875 := by
  rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
  linarith

theorem cut_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 14) :
    |phaseCut θ i-cutRef i| ≤ 0.00000011 := by
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  exact arc_drift _ (normalized_phase ht) (switch_file i).2

theorem center_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |phaseCenter θ i-centerRef i| ≤ 0.00000011 := by
  rw [←center_zero,phaseCenter,phaseCenter,show phaseVar pinned = 0 by simp [phaseVar]]
  exact arc_drift _ (normalized_phase ht) (center_file i).2

theorem cut_displacement (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 14) : |displaced θ v i-cutRef i| ≤ 0.00200011 := by
  rw [displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add (cut_drift ht i) (hv i)).trans (by norm_num))

theorem all_switch_tables (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 13) :
    SixBounds (cellMass (displaced θ v)) (separation (phaseCenter pinned)) i := by
  rw [funext center_zero]
  exact arbitrary_switches _ (cut_displacement ht hv) i

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKRange -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def localZ (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*(x-phaseCut θ i.castSucc)/phaseLength θ i-1

theorem width_center (i : Fin 13) :
    6.581 ≤ cutRef i.succ-cutRef i.castSucc ∧ cutRef i.succ-cutRef i.castSucc ≤ 9.039 := by
  have hl : 6581*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*1000 := by
    exact_mod_cast (width_file i).1
  have hu : ((cutZ i.succ:ℝ)-cutZ i.castSucc)*1000 ≤ 9039*(arcScale:ℝ) := by
    exact_mod_cast (width_file i).2
  rw [cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
  constructor <;> linarith

theorem lengths (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04 := by
  obtain ⟨h₀,h₁⟩ := width_center i
  obtain ⟨h₂,h₃⟩ := abs_le.mp (cut_drift ht i.castSucc)
  obtain ⟨h₄,h₅⟩ := abs_le.mp (cut_drift ht i.succ)
  unfold phaseLength;constructor <;> linarith

theorem proper_interval (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 13) : displaced θ v i.castSucc < displaced θ v i.succ := by
  have h := (lengths ht i).1
  unfold phaseLength at h
  unfold displaced
  linarith [(abs_le.mp (hv i.castSucc)).2,(abs_le.mp (hv i.succ)).1]

theorem extension_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |localZ θ i x| ≤ 1.00061 := by
  have h := (lengths ht i).1
  have hp : 0 < phaseLength θ i := by linarith
  rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold phaseLength at h ⊢
  obtain ⟨hl,hr⟩ := hx
  unfold displaced at hl hr
  constructor <;> linarith [(abs_le.mp (hv i.castSucc)).1,(abs_le.mp (hv i.succ)).2]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKProfile -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def cellSeries (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val z
def realSignal (θ : ℝ) (i : Fin 13) (x : ℝ) := cellSeries θ i (localZ θ i x)

def freeIndex (k : Fin 11) : Fin 14 :=
  if k.val < 6 then ⟨k.val+1, by omega⟩ else ⟨k.val+2, by omega⟩
def lifted (v : Fin 14 → ℝ) (i : Fin 13) :=
  ∑ k : Fin 11, ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k)
def raised (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :=
  realSignal θ i x + lifted v i

theorem lift_size (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) : |lifted v i| ≤ 0.0022 := by
  have hl : (liftBound i:ℝ)*10 ≤ 11*liftScale := by exact_mod_cast (row_file i).2.2
  have hp : 0 < (liftScale:ℝ) := by norm_num [liftScale]
  have ht : (liftBound i:ℝ)/liftScale*0.002 ≤ 0.0022 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  refine le_trans ?_ ht
  rw [liftBound,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  unfold lifted
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 11 => ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k))) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_div,abs_of_pos hp,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hv _) (div_nonneg (abs_nonneg _) hp.le)

theorem residual (θ : ℝ) (i : Fin 13) (z : ℝ) :
    cellSeries θ i z - phaseCenter θ i =
      ∑ k : Fin 10, arcSeries (coeffRow i k.succ) (phaseVar θ)*cheb k.succ.val z := by
  rw [cellSeries,Fin.sum_univ_succ]
  simp only [Fin.val_zero,cheb,mul_one,phaseCenter,add_sub_cancel_left]

theorem profile_deviation {z : ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hz : |z| ≤ 1.001) (i : Fin 13) : |cellSeries θ i z-phaseCenter θ i| ≤ 0.168 := by
  have hs : |phaseVar θ| ≤ 1 := (normalized_phase ht).trans (by norm_num)
  have hp := arith_scale
  have hb : (others i:ℝ)*100 ≤ 14*arcScale := by exact_mod_cast (row_file i).1
  have hh : (others i:ℝ)/arcScale*1.2 ≤ 0.168 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  refine le_trans ?_ hh
  rw [residual,others,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 => arcSeries (coeffRow i k.succ) (phaseVar θ)*cheb k.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (real_coeff _ hs) (extended_range hz _ (by omega))
    (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hp.le)

theorem raised_band (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |realSignal θ i x-phaseCenter θ i| < 0.195 ∧
    |raised θ v i x-phaseCenter θ i| < 0.20 := by
  have hu : |realSignal θ i x-phaseCenter θ i| ≤ 0.168 :=
    profile_deviation ht ((extension_size ht hv hx).trans (by norm_num)) i
  unfold raised
  rw [add_sub_right_comm]
  exact ⟨hu.trans_lt (by norm_num),
    (abs_add_le _ _).trans_lt ((add_le_add hu (lift_size hv i)).trans_lt (by norm_num))⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V14BridgeCoreBox -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 7200000
set_option maxRecDepth 10000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

/-- The switch comparison can be coarser than the phase and weighted-radius
    estimates needed for the final three action guarantees. -/
structure Box (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  phase : |θ-pinned| ≤ 3.45e-8
  shift : ∀ i, |v i| ≤ 0.00189
  first : v 0 = 0
  pin : v 7 = 0
  last : v 13 = 0

theorem Box.small (b : Box θ v) : |θ-pinned| ≤ 0.000000035 :=
  b.phase.trans (by norm_num)
theorem Box.smallV (b : Box θ v) (j : Fin 14) : |v j| ≤ 0.002 :=
  (b.shift j).trans (by norm_num)
theorem Box.ordered (b : Box θ v) : StrictMono (displaced θ v) :=
  Fin.strictMono_iff_lt_succ.mpr (proper_interval b.small b.smallV)

def Inner (i : Fin 13) := i ≠ 0 ∧ i ≠ 12
def lo (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := displaced θ v i.castSucc
def hi (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := displaced θ v i.succ

theorem reference_spacing (h : Inner i) :
    6.5 ≤ cutRef i.succ - cutRef i.castSucc ∧
    cutRef i.succ - cutRef i.castSucc ≤ 8.45 ∧
    |(cutRef i.castSucc + cutRef i.succ)/2| ≤ 36.8 := by
  have hd : ∀ k : Fin 13, k ≠ 0 → k ≠ 12 →
      65*(arcScale:ℤ) ≤ (cutZ k.succ-cutZ k.castSucc)*10 ∧
      (cutZ k.succ-cutZ k.castSucc)*100 ≤ 845*(arcScale:ℤ) ∧
      -736*(arcScale:ℤ) ≤ (cutZ k.succ+cutZ k.castSucc)*10 ∧
      (cutZ k.succ+cutZ k.castSucc)*10 ≤ 736*(arcScale:ℤ) := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := hd i h.1 h.2
  have ha' : 65*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*10 := by exact_mod_cast ha
  have hb' : ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 ≤ 845*(arcScale:ℝ) := by exact_mod_cast hb
  have hc' : -736*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)+cutZ i.castSucc)*10 := by exact_mod_cast hc
  have hd' : ((cutZ i.succ:ℝ)+cutZ i.castSucc)*10 ≤ 736*(arcScale:ℝ) := by exact_mod_cast hd
  rw [cutRef,cutRef,←sub_div,←add_div,le_div_iff₀ arith_scale,div_le_iff₀ arith_scale,
    abs_le,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
  exact ⟨by linarith only [ha'],by linarith only [hb'],by linarith only [hc'],by linarith only [hd']⟩

theorem Box.spacing (b : Box θ v) (h : Inner i) :
    0.2 < hi θ v i - lo θ v i ∧ hi θ v i - lo θ v i ≤ 8.5 ∧
    |(lo θ v i + hi θ v i)/2| ≤ 36.9 := by
  obtain ⟨hw,hb,hm⟩ := reference_spacing h
  have hu := abs_le.mp (cut_displacement b.small b.smallV i.castSucc)
  have ht := abs_le.mp (cut_displacement b.small b.smallV i.succ)
  unfold lo hi
  rw [abs_le] at hm ⊢
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem Box.edge_centers (b : Box θ v) :
    -44.93 ≤ phaseCenter θ 0 ∧ phaseCenter θ 12 ≤ 44.93 := by
  have h := center_drift b.small 0
  have k := center_drift b.small 12
  rw [centerRef,show centerN 0 = 4219865245248359439200 by decide +kernel] at h
  rw [centerRef,show centerN 12 = 75780134754751853474400 by decide +kernel] at k
  norm_num [arcScale,abs_le] at h k
  constructor <;> linarith

end Wits.Gaussian.V14.Inward.Reach
end
end
