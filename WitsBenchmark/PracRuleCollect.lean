/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleInside65_M
public import WitsBenchmark.PracRuleStrip


public import WitsBenchmark.PracBlockJoin
public import WitsBenchmark.PracRuleConstant
public import WitsBenchmark.PracRuleGaussian




public import WitsBenchmark.PracRuleRawRatio

public import WitsBenchmark.PracRulePolyI

public import WitsBenchmark.PracRuleNode

/- Source module: PracRuleMean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {d e : ℝ → ℝ}
def average (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

theorem shift_average (hf : Continuous f) (hp : Function.Periodic f 1) (x : ℝ) :
    (∫ y in x..(x+1), f y) = average f := by
  have hi (x y : ℝ) := hf.intervalIntegrable (μ:=volume) x y
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x+1))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (x+1))
  have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=x) f 1
  simp only [show (fun t => f (t+1)) = f from funext hp,zero_add] at he
  unfold average
  linarith only [ha,hb,he]

theorem mean_bound (hd : ∀ z, HasDerivAt f (d z) z)
    (he : ∀ z, HasDerivAt d (e z) z) (hp : Function.Periodic f 1)
    (hb : ∀ z, |e z| ≤ B) (x : ℝ) : |f x-average f| ≤ B/24 := by
  have h1 := mid_upper hd he (fun z => (abs_le.mp (hb z)).2) x
  have h2 := mid_upper (fun z => (hd z).fun_neg) (fun z => (he z).fun_neg)
    (B:=B) (fun z => neg_le.mpr (abs_le.mp (hb z)).1) x
  rw [intervalIntegral.integral_neg] at h2
  have h3 := shift_average (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt) hp (x-1/2)
  rw [show x-1/2+1=x+1/2 by ring] at h3
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3]

theorem zero_average (hd : ∀ z, HasDerivAt f (d z) z) (hc : Continuous d)
    (hp : Function.Periodic f 1) : average d = 0 := by
  rw [average,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hc.intervalIntegrable _ _),sub_eq_zero]
  simpa only [zero_add] using hp 0

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRulePeriod -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def Tower (g : ℕ → ℝ → ℝ) :=
  (∀ n t, HasDerivAt (g n) (g (n+1) t) t) ∧ ∀ n, Function.Periodic (g n) 1

variable {F : ℕ → ℝ → ℝ}

theorem mean_vanishes (ht : Tower F) (n : ℕ) : average (F (n+1)) = 0 :=
  zero_average (ht.1 n) (continuous_iff_continuousAt.mpr fun z =>
    (ht.1 (n+1) z).continuousAt) (ht.2 n)

theorem periodic_tail (ht : Tower F) (k n : ℕ)
    (hb : ∀ x, |F (n+1+2*k) x| ≤ B) (x : ℝ) : |F (n+1) x| ≤ B/24^k := by
  induction k generalizing n x with
  | zero => simpa using hb x
  | succ k ih =>
    have hh (y) : |F (n+1+1+1) y| ≤ B/24^k := by
      rw [show n+1+1+1 = n+2+1 by omega]
      apply ih
      rw [show n+2+1+2*k=n+1+2*(k+1) by omega]
      exact hb
    have hx := mean_bound (ht.1 (n+1)) (ht.1 (n+1+1)) (ht.2 _) hh x
    rw [mean_vanishes ht n,sub_zero] at hx
    rwa [pow_succ,← div_div]

theorem periodic_bound (ht : Tower F) (k : ℕ)
    (hb : ∀ x, |F (2*(k+1)) x| ≤ B) (x : ℝ) : |F 0 x-average (F 0)| ≤ B/24^(k+1) := by
  rw [pow_succ,← div_div]
  apply mean_bound (ht.1 0) (ht.1 1) (ht.2 0)
  apply periodic_tail ht k 1
  rw [show 1+1+2*k=2*(k+1) by omega]
  exact hb

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleTiling_M -/
@[expose] public section

/-! ### PracRuleTiling -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def tile (j : ℤ) := Ioc (j:ℝ) (j+1)
def realAxis (F : ℂ → ℂ) (x : ℝ) := (F (x:ℂ)).re

theorem tile_cover : ⋃ j : ℤ, tile j = univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨-⌊-x⌋-1,?_⟩
  rw [tile,mem_Ioc]
  push_cast
  constructor <;> linarith only [Int.floor_le (-x),Int.lt_floor_add_one (-x)]

theorem tile_disjoint : Pairwise (Function.onFun Disjoint tile) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  change x ∈ Ioc (i:ℝ) (i+1) at hx
  change x ∈ Ioc (j:ℝ) (j+1) at hy
  rcases lt_or_gt_of_ne hij with h|h
  · linarith only [hx.2,hy.1,show (i:ℝ)+1 ≤ j by exact_mod_cast (show i+1 ≤ j by omega)]
  linarith only [hx.1,hy.2,show (j:ℝ)+1 ≤ i by exact_mod_cast (show j+1 ≤ i by omega)]

theorem tile_change (g : ℝ → ℝ) (j : ℤ) :
    (∫ x in tile j, g x) = ∫ t in Ioc (0:ℝ) 1, g (j+t) := by
  rw [tile,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_add_left,add_zero]

theorem sample_zero (F : ℂ → ℂ) (j : ℤ) (x : ℝ) :
    sample F 0 j x = realAxis F (j+x) := by
  simp only [sample,iteratedDeriv_zero,realAxis,Complex.ofReal_add,Complex.ofReal_intCast]

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem along_axis (h : StripCap F A) : Continuous (realAxis F) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h.diff x).differentiableAt (Metric.closedBall_mem_nhds _ (by norm_num))).hasDerivAt.real_of_complex.continuousAt

theorem tile_summable (h : StripCap F A) :
    Summable (fun j : ℤ => ∫ t in Ioc (0:ℝ) 1, ‖sample F 0 j t‖) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ h.summable
  intro j
  have hc := continuous_iff_continuousAt.mpr fun t => (sample_deriv h 0 j t).continuousAt
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖sample F 0 j t‖ ≤ A j := by
    simpa only [multiplier,Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul] using
      sample_bound h 0 j (show |t| ≤ 2 by rw [abs_of_nonneg ht.1];linarith [ht.2])
  have hh := intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable (μ:=volume) _ _)
    intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_of_le zero_le_one] at hh
  exact hh

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleTower -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem wrap_local (h : StripCap F A) (n : ℕ) (ht : |t| < 2) :
    HasDerivAt (wrapped F n) (wrapped F (n+1) t) t := by
  have hi : t ∈ Ioo (-2:ℝ) 2 := abs_lt.mp ht
  exact hasDerivAt_tsum_of_isPreconnected (g:=sample F n) (g':=sample F (n+1))
    (h.summable.mul_left (multiplier (n+1))) isOpen_Ioo (convex_Ioo (-2:ℝ) 2).isPreconnected
    (fun j t _ => sample_deriv h n j t)
    (fun j _ hy => sample_bound h (n+1) j (abs_lt.mpr hy).le) hi (sample_sum h n ht.le) hi

theorem unit_residue (x : ℝ) : |x-⌊x⌋| < 2 := by
  rw [abs_lt];constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

theorem wrapping_smooth (h : StripCap F A) : Tower (wrapped F) := by
  constructor
  · intro n x
    let k := ⌊x⌋
    have he := wrap_local h n (unit_residue x)
    change HasDerivAt (wrapped F n) (wrapped F (n+1) (x-k)) (x-k) at he
    have hd := he.comp x ((hasDerivAt_id' x).sub_const (k:ℝ))
    have ha (n : ℕ) (y : ℝ) : wrapped F n (y-k) = wrapped F n y := by
      simpa only [sub_add_cancel] using (all_shifts F n k (y-k)).symm
    simpa only [Function.comp_def,mul_one,ha] using hd
  intro n t
  simpa only [Int.cast_one] using all_shifts F n 1 t

theorem wrapping_bound (h : StripCap F A) (n : ℕ) (x : ℝ) :
    |wrapped F n x| ≤ multiplier n * ∑' j : ℤ, A j := by
  have ht := (unit_residue x).le
  have he := all_shifts F n ⌊x⌋ (x-⌊x⌋)
  rw [sub_add_cancel] at he
  rw [he,wrapped,← Real.norm_eq_abs,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (sample_sum h n ht).norm).trans
    (Summable.tsum_le_tsum (fun j => sample_bound h n j ht)
      (sample_sum h n ht).norm (h.summable.mul_left _))

theorem wrapped_error (h : StripCap F A) (k : ℕ) (x : ℝ) :
    |wrapped F 0 x - average (wrapped F 0)| ≤
    multiplier (2*(k+1)) * (∑' j : ℤ, A j)/24^(k+1) :=
  periodic_bound (wrapping_smooth h) k (wrapping_bound h _) x

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRuleInfinite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem axis_integrable (h : StripCap F A) : Integrable (realAxis F) := by
  have hs : Summable (fun j : ℤ => ∫ x in tile j, ‖realAxis F x‖) := by
    simp_rw [tile_change]
    simpa only [sample_zero] using tile_summable h
  have hi := integrableOn_iUnion_of_summable_integral_norm (s:=tile)
    (fun j => (along_axis h).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hs
  rwa [tile_cover,integrableOn_univ] at hi

theorem mean_integral (h : StripCap F A) :
    average (wrapped F 0) = ∫ x, realAxis F x := by
  have hi (j : ℤ) : IntegrableOn (sample F 0 j) (Ioc (0:ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (sample_deriv h 0 j t).continuousAt).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hh := integral_iUnion (s:=tile) (fun _ => measurableSet_Ioc) tile_disjoint
    (axis_integrable h).integrableOn
  rw [tile_cover,setIntegral_univ] at hh
  unfold average wrapped
  rw [intervalIntegral.integral_of_le zero_le_one,←
    integral_tsum_of_summable_integral_norm hi (tile_summable h),hh]
  simp_rw [tile_change,sample_zero]

def meshSum (F : ℂ → ℂ) := ∑' j : ℤ, realAxis F j

theorem mesh_summable (h : StripCap F A) :
    Summable (fun j : ℤ => realAxis F j) := by
  simpa only [sample_zero,add_zero] using sample_sum h 0 (t:=0) (by norm_num)

theorem mesh_error (h : StripCap F A) (k : ℕ) :
    |meshSum F - ∫ x, realAxis F x| ≤
      multiplier (2*(k+1)) * (∑' j : ℤ, A j)/24^(k+1) := by
  have hh := wrapped_error h k 0
  rw [mean_integral h] at hh
  simpa only [wrapped,sample_zero,add_zero,meshSum] using hh

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleFactor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem factor_118 : multiplier 118 / 24^59 < 3/10^50 := by
  norm_num [multiplier,Nat.factorial]

theorem scale_118 (ha : 0 ≤ a) (hb : a ≤ B) :
    multiplier (2*(58+1))*a/24^(58+1) ≤ B*(3/10^50) := by
  rw [mul_div_right_comm,mul_comm]
  exact mul_le_mul hb factor_118.le (by unfold multiplier;positivity) (ha.trans hb)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleMesh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem infinite_quadrature (h : StripCap F A) (hu : ∑' j, A j ≤ B) :
    |meshSum F - ∫ x, realAxis F x| ≤ B*(3/10^50) := by
  have hh (j : ℤ) : 0 ≤ A j :=
    (norm_nonneg _).trans (h.bound j 0 (by norm_num) _
      (Metric.mem_closedBall_self (by norm_num)))
  exact (mesh_error h 58).trans (scale_118 (tsum_nonneg hh) hu)

theorem mesh_mass (h : StripCap F A) (hu : ∑' j, A j ≤ 10^9) :
    |meshSum F - ∫ x, realAxis F x| < 1/10^40 :=
  (infinite_quadrature h hu).trans_lt (by norm_num)

theorem mesh_price (h : StripCap F A) (hu : ∑' j, A j ≤ 10^12) :
    |meshSum F - ∫ x, realAxis F x| < 1/10^37 :=
  (infinite_quadrature h hu).trans_lt (by norm_num)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleQuotient -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}

theorem quotient_major (h : Cloud m u) (hz : |z.im| ≤ 24) :
    ‖mode m u 1 z ^ 2 / mode m u 0 z‖ ≤ bulk m u z*135200 := by
  rw [norm_div,norm_pow]
  by_cases ha : mode m u 0 z = 0
  · rw [ha,norm_zero,div_zero]
    exact mul_nonneg (bulk_nn _ _ _) (by norm_num)
  have hh := (mode_lower h hz).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [div_le_iff₀ (norm_pos_iff.mpr ha)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (mode_le h 1 z) 2).trans
    (by linarith only [mul_le_mul_of_nonneg_left hh (bulk_nn m u z)])

theorem cost_major (h : Cloud m u) (hz : |z.im| ≤ 24) :
    ‖analyticCost m u z‖ ≤ ‖common z‖ * bulk m u z * 140000 := by
  rw [analyticCost,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  linarith only [mode_le h 2 z,quotient_major h hz,bulk_nn m u z]

theorem mass_major (h : Cloud m u) (z : ℂ) :
    ‖analyticMass m u z‖ ≤ ‖common z‖ * bulk m u z := by
  rw [analyticMass,norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_zero,mul_one] using mode_le h 0 z)
    (norm_nonneg _)

theorem imag_disk {w : ℂ} (hw : w ∈ Metric.closedBall (t:ℂ) 24) : |w.im| ≤ 24 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  simpa using (Complex.abs_im_le_norm _).trans hw

theorem mode_diff (m u : ι → ℝ) (k : ℕ) : Differentiable ℂ (mode m u k) := by
  unfold mode wave phasor
  fun_prop

theorem common_diff : Differentiable ℂ common := by
  unfold common
  fun_prop

theorem mass_diff (m u : ι → ℝ) : Differentiable ℂ (analyticMass m u) :=
  common_diff.mul (mode_diff m u 0)

theorem cost_disk (h : Cloud m u) (t : ℝ) :
    DifferentiableOn ℂ (analyticCost m u) (Metric.closedBall (t:ℂ) 24) := by
  by_cases ha : ∃ i, m i ≠ 0
  · exact common_diff.differentiableOn.mul ((mode_diff m u 2).differentiableOn.sub
      (((mode_diff m u 1).differentiableOn.pow 2).div (mode_diff m u 0).differentiableOn
        fun _ hw => denominator_nonzero h ha (imag_disk hw)))
  push_neg at ha
  have he : analyticCost m u = fun _ => 0 := by
    funext z
    simp [analyticCost,mode,wave,ha]
  rw [he]
  exact differentiableOn_const _

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleBellStrip -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {z : ℂ} {k : ℤ} {m : ℝ}

theorem real_disk (ht : |t| ≤ 2) (hw : z ∈ Metric.closedBall ((k:ℂ)+(t:ℂ)) 24) :
    |(k:ℝ)| ≤ |z.re|+26 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have hh := (Complex.abs_re_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.add_re,Complex.intCast_re,Complex.ofReal_re] at hh
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith [neg_le_abs z.re,le_abs_self z.re]

theorem strip_exp (hr : |(k:ℝ)| ≤ |z.re|+26) (hi : |z.im| ≤ 24) (hu : |u| ≤ 65) :
    (-(z/1040)^2/2 + phasor u z).re ≤ 1 + -|(k:ℝ)|/104000 := by
  have he : (-(z/1040)^2/2+phasor u z).re =
      -(z.re/1040-u)^2/2+(z.im/1040)^2/2 := by
    simp [phasor,Complex.div_re,pow_two,Complex.div_im]
    ring
  rw [he]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  rcases le_total 0 z.re with hx|hx
  · rw [abs_of_nonneg hx] at hr
    linarith only [sq_nonneg (z.re/1040-u-1/100),hr,hh,(abs_le.mp hu).2]
  rw [abs_of_nonpos hx] at hr
  linarith only [sq_nonneg (z.re/1040-u+1/100),hr,hh,(abs_le.mp hu).1]

theorem unit_exp : exp 1 ≤ 3 := by
  have he := exp_est.1
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add] at he
  nlinarith only [he]

theorem product_wave (m u : ℝ) (z : ℂ) : common z * wave m u z =
    (m:ℂ)*(unitFactor:ℂ)/1040*Complex.exp (-(z/1040)^2/2+phasor u z) := by
  rw [common,wave,Complex.exp_add]
  ring

theorem strip_wave (hm : 0 ≤ m) (hu : |u| ≤ 65) (ht : |t| ≤ 2)
    (hw : z ∈ Metric.closedBall ((k:ℂ)+(t:ℂ)) 24) :
    ‖common z‖*‖wave m u z‖ ≤ m*(3/1040*envBand k) := by
  have hi : |z.im| ≤ 24 := imag_disk (t:=k+t) (by
    rw [Complex.ofReal_add,Complex.ofReal_intCast];exact hw)
  have he := Real.exp_le_exp.mpr (strip_exp (real_disk ht hw) hi hu)
  rw [Real.exp_add] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right unit_exp (Real.exp_pos _).le)
  have hf := precise_constant.1.trans precise_constant.2.1
  rw [← norm_mul,product_wave,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
    show ‖(1040:ℂ)‖=(1040:ℝ) by norm_num]
  have hc : m*unitFactor/1040 ≤ m/1040 := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hm
      (Local.Low.GridBound.unit_upper.trans (by norm_num))) (by norm_num)
  exact (mul_le_mul hc hh (Real.exp_pos _).le (by positivity)).trans_eq (by unfold envBand;ring)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRulePhysicalMesh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

theorem kernel_real (m u y : ℝ) :
    (1040:ℂ)*common y*wave m u y = ((m * gaussianPDFReal u 1 (y/1040):ℝ):ℂ) := by
  rw [mul_assoc,product_wave]
  have he : -((y:ℂ)/1040)^2/2 + phasor u y = -((y:ℂ)/1040-u)^2/2 := by
    unfold phasor;ring
  rw [he]
  have hd : gaussianPDFReal u 1 (y/1040) = unitFactor*exp (-(y/1040-u)^2/2) := by
    simp [gaussianPDFReal,unitFactor]
  rw [hd]
  push_cast
  ring

theorem physical_mode (m u : ι → ℝ) (k : ℕ) (y : ℝ) :
    (1040:ℂ)*common y*mode m u k y = (mom (vector m u (y/1040)) u k:ℂ) := by
  rw [mode,mom,Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,kernel_real,vector]
  push_cast
  rfl

theorem scale_projection (a b c : ℂ) : (a*b)^2/(a*c) = a*(b^2/c) := by
  by_cases ha : a=0
  · rw [ha];simp
  rw [mul_pow,pow_two a,mul_assoc,mul_div_mul_left _ _ ha,mul_div_assoc]

theorem real_mass (m u : ι → ℝ) (y : ℝ) :
    realAxis (analyticMass m u) y = pointDensity m u (y/1040)/1040 := by
  have he := physical_mode m u 0 y
  rw [mul_assoc] at he
  have hh := congrArg Complex.re he
  change (common y*mode m u 0 y).re = mom (vector m u (y/1040)) u 0/1040
  norm_num [Complex.mul_re] at hh
  rw [Complex.mul_re]
  linarith only [hh]

theorem real_price (m u : ι → ℝ) (y : ℝ) :
    realAxis (analyticCost m u) y = pointPrice m u (y/1040)/1040 := by
  have he : (1040:ℂ)*analyticCost m u y = (pointPrice m u (y/1040):ℂ) := by
    rw [analyticCost,← mul_assoc,pointPrice,fitCost,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_pow,← physical_mode,← physical_mode,← physical_mode,scale_projection,mul_sub]
  have hh := congrArg Complex.re he
  norm_num [Complex.mul_re] at hh
  unfold realAxis
  linarith only [hh]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}

theorem strip_sum (h : Cloud m u) {j : ℤ} (ht : |t| ≤ 2)
    (hw : z ∈ Metric.closedBall ((j:ℂ)+(t:ℂ)) 24) :
    ‖common z‖*bulk m u z ≤ 3*envBand j := by
  rw [bulk,Finset.mul_sum]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    strip_wave (h.mass i) (h.signal i) ht hw
  rw [← Finset.sum_mul] at he
  have hp := env_pos j
  exact he.trans ((mul_le_mul_of_nonneg_right h.total (by positivity)).trans (by linarith only [hp]))

theorem density_strip (h : Cloud m u) : StripCap (analyticMass m u) (fun j => 3*envBand j) := by
  refine ⟨fun _ => (mass_diff _ _).differentiableOn,?_,env_sum.1.mul_left 3⟩
  intro j t ht z hw
  exact (mass_major h z).trans (strip_sum h ht hw)

theorem price_strip (h : Cloud m u) : StripCap (analyticCost m u) (fun j => 420000*envBand j) := by
  refine ⟨cost_disk h,?_,env_sum.1.mul_left 420000⟩
  intro j t ht z hw
  have hi : |z.im| ≤ 24 := imag_disk (t:=j+t) (by
    rw [Complex.ofReal_add,Complex.ofReal_intCast];exact hw)
  exact (cost_major h hi).trans ((mul_le_mul_of_nonneg_right (strip_sum h ht hw)
    (by norm_num : (0:ℝ) ≤ 140000)).trans_eq (by ring))

theorem cloud_mesh (h : Cloud m u) :
    |meshSum (analyticMass m u) - ∫ x, realAxis (analyticMass m u) x| < 1/10^40 ∧
    |meshSum (analyticCost m u) - ∫ x, realAxis (analyticCost m u) x| < 1/10^37 :=
  ⟨mesh_mass (density_strip h) ((env_sum_scaled (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)),
    mesh_price (price_strip h) ((env_sum_scaled (by norm_num : (0:ℝ) ≤ 420000)).trans (by norm_num))⟩

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleScale -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

def trap (g : ℝ → ℝ) := (∑' j : ℤ, g (j/1040))/1040

theorem trap_integral {F : ℂ → ℂ} (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    (∫ y, realAxis F y) = ∫ x, f x := by
  have he' (t : ℝ) : realAxis F t = f ((1/1040)*t)/1040 := by
    rw [he,show (1/1040)*t=t/1040 by ring]
  simp_rw [he']
  rw [integral_div,Measure.integral_comp_mul_left,smul_eq_mul]
  norm_num [abs_div]

theorem trap_sum {F : ℂ → ℂ} (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    meshSum F = trap f := by
  unfold meshSum trap
  simp_rw [he,tsum_div_const]

theorem trap_summable {F : ℂ → ℂ} {A : ℤ → ℝ} (h : StripCap F A)
    (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    Summable fun j : ℤ => f (j/1040) := by
  have hh := (mesh_summable h).mul_right (1040:ℝ)
  simpa only [he,div_mul_cancel₀ _ (by norm_num : (1040:ℝ) ≠ 0)] using hh

theorem price_sums (h : Cloud m u) :
    (Summable fun j : ℤ => pointDensity m u (j/1040)) ∧
    (Summable fun j : ℤ => pointPrice m u (j/1040)) :=
  ⟨trap_summable (density_strip h) (real_mass m u),trap_summable (price_strip h) (real_price m u)⟩

theorem trap_cost (h : Cloud m u) :
    |trap (pointDensity m u) - ∑ i, m i| < 1/10^40 ∧
    |trap (pointPrice m u) - fittedNoise m u| < 1/10^37 := by
  have hh := cloud_mesh h
  rw [trap_sum (real_mass m u),trap_sum (real_price m u),trap_integral (real_mass m u),
    trap_integral (real_price m u),density_total] at hh
  exact hh

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleDropped -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {V : ℤ → ι → ℝ} {s : Finset ℤ}

structure Retained (m u : ι → ℝ) (V : ℤ → ι → ℝ) (s : Finset ℤ) : Prop where
  nn : ∀ j i, 0 ≤ V j i
  le : ∀ j i, V j i ≤ vector m u (j/1040) i
  off : ∀ j ∉ s, ∀ i, V j i = 0

def vMass (V : ℤ → ι → ℝ) (j : ℤ) := ∑ i, V j i
def vCost (V : ℤ → ι → ℝ) (u : ι → ℝ) (j : ℤ) := fitCost (V j) u

theorem v_vanish (h : Retained m u V s) {j : ℤ} (hj : j ∉ s) :
    vMass V j = 0 ∧ vCost V u j = 0 := by
  simp [vMass,vCost,fitCost,mom,h.off j hj]

theorem column_gap (hc : Cloud m u) (h : Retained m u V s) (j : ℤ) :
    0 ≤ pointPrice m u (j/1040) - vCost V u j ∧
    pointPrice m u (j/1040) - vCost V u j ≤
      132^2*(pointDensity m u (j/1040) - vMass V j) := by
  rw [pointDensity,zeroth]
  exact fit_gap (h.nn j) (h.le j) hc.signal

theorem dropped_bound (hc : Cloud m u) (h : Retained m u V s) :
    0 ≤ trap (pointPrice m u) - (∑ j ∈ s, vCost V u j)/1040 ∧
    trap (pointPrice m u) - (∑ j ∈ s, vCost V u j)/1040 ≤
    132^2*(trap (pointDensity m u) - (∑ j ∈ s, vMass V j)/1040) := by
  have hm (j) (hj : j ∉ s) : vMass V j = 0 := (v_vanish h hj).1
  have hv (j) (hj : j ∉ s) : vCost V u j = 0 := (v_vanish h hj).2
  obtain ⟨hl,hr⟩ := price_sums hc
  have ha := summable_of_ne_finset_zero (L := .unconditional _) hm
  have hb := summable_of_ne_finset_zero (L := .unconditional _) hv
  rw [trap,trap,← tsum_eq_sum (L := .unconditional _) hm,← tsum_eq_sum (L := .unconditional _) hv,← sub_div,← sub_div,
      ← hr.tsum_sub hb,← hl.tsum_sub ha,← mul_div_assoc,← tsum_mul_left]
  exact ⟨div_nonneg (tsum_nonneg fun j => (column_gap hc h j).1) (by norm_num),
    div_le_div_of_nonneg_right
      ((hr.sub hb).tsum_le_tsum (fun j => (column_gap hc h j).2) ((hl.sub ha).mul_left _))
      (by norm_num)⟩

theorem restored_bound (hc : Cloud m u) (h : Retained m u V s)
    (hl : (∑ i, m i) - (∑ j ∈ s, vMass V j)/1040 + 1/10^40 < 2/10^40) :
    |(∑ j ∈ s, vCost V u j)/1040 - fittedNoise m u| < 4/10^36 := by
  obtain ⟨h1,h2⟩ := trap_cost hc
  obtain ⟨h3,h4⟩ := dropped_bound hc h
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith only [h1.2,h2.1,h2.2,h3,h4,hl]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleTotals_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {W M U X : ι → ℤ} {T : ℤ → ι → ℤ}

def grid86 := Finset.Icc (-(87360:ℤ)) 87360
def keptMass (T : ℤ → ι → ℤ) := ∑ j ∈ grid86, ∑ i, T j i
def gridWeight (T : ℤ → ι → ℤ) (j : ℤ) := decode (T j)
def secondI (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ∑ i, (∑ j ∈ grid86, T j i)*(U i)^2
def projectedI (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ∑ j ∈ grid86, (imom (T j) U 1)^2 / imom (T j) U 0
def effortI (M X U : ι → ℤ) := ∑ i, M i*(U i-X i)^2
def computedNoise (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ((secondI T U - projectedI T U:ℤ):ℝ)/(1040*(S:ℝ)^3)
def computedPrice (M X U : ι → ℤ) (T : ℤ → ι → ℤ) :=
  (effortI M X U:ℝ)/(25*(S:ℝ)^3)+computedNoise T U

theorem count_grid : grid86.card = 174721 := by rw [grid86,Int.card_Icc];rfl

theorem transpose_second (T : ℤ → ι → ℤ) (U : ι → ℤ) :
    secondI T U - projectedI T U = ∑ j ∈ grid86, roundedCol (T j) U := by
  simp only [secondI,projectedI,roundedCol,Finset.sum_sub_distrib,imom,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=grid86)]

theorem effort_roundtrip (M X U : ι → ℤ) :
    (effortI M X U:ℝ)/(25*(S:ℝ)^3) =
      ∑ i, decode M i * (0.04*(decode X i-decode U i)^2) := by
  rw [effortI,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hs := positive
  unfold decode cents
  push_cast
  field_simp
  ring

theorem all_columns (hw : ∀ j i, 0 ≤ gridWeight T j i) (U : ι → ℤ) :
    0 ≤ computedNoise T U -
      (∑ j ∈ grid86, vCost (gridWeight T) (decode U) j)/1040 ∧
    computedNoise T U - (∑ j ∈ grid86, vCost (gridWeight T) (decode U) j)/1040 ≤
       169/(S:ℝ)^3 := by
  rw [computedNoise,transpose_second,Int.cast_sum,mul_comm 1040,← div_div,← sub_div,
    Finset.sum_div,← Finset.sum_sub_distrib]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (column_floor (hw j) U).1) (by norm_num),?_⟩
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=grid86) (fun j _ =>
    (column_floor (hw j) U).2)) (by norm_num : (0:ℝ) ≤ 1040)).trans
  rw [Finset.sum_const,count_grid,nsmul_eq_mul]
  norm_num [S]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleAccount_M -/
@[expose] public section

/-! ### PracRuleAccount -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {W M U X : ι → ℤ} {T : ℤ → ι → ℤ}

structure Account where
  mass : ℤ
  kept : ℤ
  effort : ℤ
  second : ℤ
  projected : ℤ

def Account.total (a : Account) :=
  (a.effort:ℝ)/(25*(S:ℝ)^3) + ((a.second-a.projected:ℤ):ℝ)/(1040*(S:ℝ)^3)
def Account.lost (a : Account) :=
  ((a.mass*1040-a.kept:ℤ):ℝ)/(1040*(S:ℝ))+1/10^40
def account (M X U : ι → ℤ) (T : ℤ → ι → ℤ) : Account :=
  ⟨∑ i, M i,keptMass T,effortI M X U,secondI T U,projectedI T U⟩

theorem lost_formula (M X U : ι → ℤ) (T : ℤ → ι → ℤ) :
    (account M X U T).lost = (∑ i, decode M i) -
      (∑ j ∈ grid86, vMass (gridWeight T) j)/1040 + 1/10^40 := by
  simp only [Account.lost,account,keptMass,vMass,gridWeight,decode,cents,Int.cast_sub,
    Int.cast_mul,Int.cast_ofNat,Int.cast_sum,← Finset.sum_div]
  have hs := positive
  field_simp

theorem accounting_error (hc : Cloud (decode M) (decode U))
    (h : Retained (decode M) (decode U) (gridWeight T) grid86)
    (hl : (account M X U T).lost < 2/10^40) :
    |(account M X U T).total - gaussianPrice (decode M) (decode X) (decode U)| < 5/10^36 := by
  rw [lost_formula] at hl
  have hh := abs_lt.mp (restored_bound hc h hl)
  have hv := all_columns h.nn U
  have he : 169/(S:ℝ)^3 < 1/10^36 := by norm_num [S]
  simp only [Account.total,account]
  unfold computedNoise at hv
  rw [effort_roundtrip,gaussianPrice,add_sub_add_left_eq_sub,abs_lt]
  constructor <;> linarith only [hh.1,hh.2,hv.1,hv.2,he]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleRecursive -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def dx : ℝ := 1/1040
def startI (m : ℤ) (a : ℝ) := m*(C:ℤ)*expLo (-a^2/2)/((S:ℤ)^2)
def ratioI (a : ℝ) := expLo (-a*dx-dx^2/2)
def driftI := expLo (-dx^2)

def stepI (p : ℤ × ℤ) := (p.1*p.2/(S:ℤ),p.2*driftI/(S:ℤ))
def cursor (m : ℤ) (a : ℝ) : ℕ → ℤ × ℤ
 | 0 => (startI m a,ratioI a)
 | n+1 => stepI (cursor m a n)

def kernel (m a : ℝ) := m * unitFactor * exp (-a^2/2)
def ratioR (a : ℝ) := exp (-a*dx-dx^2/2)
def Enclosed (w : ℤ) (v : ℝ) := 0 ≤ cents w ∧ cents w ≤ v

variable {m c d : ℤ}

theorem first_exact (m : ℤ) (a : ℝ) :
    cents (startI m a) =
      snapped (cents m*((C:ℝ)/S)*cents (expLo (-a^2/2))) := by
  have hs := positive
  have he : cents m*((C:ℝ)/S)*cents (expLo (-a^2/2))*S =
      ((m*(C:ℤ)*expLo (-a^2/2):ℤ):ℝ)/(((S:ℤ)^2:ℤ):ℝ) := by
    unfold cents;push_cast;field_simp
  rw [snapped,round,he,floor_divided (by norm_num [S] : 0 < (S:ℤ)^2)]
  rfl

theorem step_under (hc : Enclosed c x) (hd : Enclosed d y) :
    Enclosed (c*d/(S:ℤ)) (x*y) := by
  rw [Enclosed,fixed_product]
  exact ⟨round_pos (mul_nonneg hc.1 hd.1),
    (round_interval _).1.trans (mul_le_mul hc.2 hd.2 hd.1 (hc.1.trans hc.2))⟩

theorem exp_under (hl : -200 ≤ x) (hu : x ≤ 0) : Enclosed (expLo x) (exp x) :=
  ⟨(lower_exponential hl hu).1,(lower_exponential hl hu).2.1⟩

theorem kernel_start (hm : 0 ≤ cents m) (ha : 0 ≤ a) (hb : a ≤ dx) :
    Enclosed (startI m a) (kernel (cents m) a) ∧
    Enclosed (ratioI a) (ratioR a) := by
  obtain ⟨hc,hd,_⟩ := precise_constant
  unfold dx at hb
  have h1 := exp_under (x:=-a^2/2) (by nlinarith) (by nlinarith)
  rw [Enclosed,first_exact]
  refine ⟨⟨round_pos (mul_nonneg (mul_nonneg hm hc) h1.1),(round_interval _).1.trans ?_⟩,?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hd hm) h1.2 h1.1 (mul_nonneg hm (hc.trans hd))
  unfold ratioI ratioR dx
  apply exp_under <;> linarith

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRuleCursor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {m : ℤ}

theorem drift_safe : Enclosed driftI (exp (-dx^2)) := by
  apply exp_under <;> norm_num [dx]

theorem kernel_step (m a : ℝ) : kernel m a * ratioR a = kernel m (a+dx) := by
  rw [kernel,ratioR,kernel,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem ratio_step_exact (a : ℝ) : ratioR a * exp (-dx^2) = ratioR (a+dx) := by
  rw [ratioR,ratioR,← Real.exp_add]
  congr 1
  ring

theorem cursor_safe (hm : 0 ≤ cents m) (ha : 0 ≤ a) (hb : a ≤ dx) (n : ℕ) :
    Enclosed (cursor m a n).1 (kernel (cents m) (a+n*dx)) ∧
    Enclosed (cursor m a n).2 (ratioR (a+n*dx)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,cursor]
    exact kernel_start hm ha hb
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← kernel_step,← ratio_step_exact]
    exact ⟨step_under ih.1 ih.2,step_under ih.2 drift_safe⟩

def lowerSite (U : ℤ) := (1040*U)/(S:ℤ)
def lowerGap (U : ℤ) := cents U-(lowerSite U:ℝ)/1040
def upperGap (U : ℤ) := ((lowerSite U:ℝ)+1)/1040-cents U

theorem lower_index (U : ℤ) : lowerSite U = ⌊1040*cents U⌋ := by
  rw [cents,← mul_div_assoc]
  have he : 1040*(U:ℝ)/(S:ℝ) = ((1040*U:ℤ):ℝ)/((S:ℤ):ℝ) := by push_cast;rfl
  rw [he,floor_divided (by norm_num [S] : 0 < (S:ℤ))]
  rfl

theorem bracket (U : ℤ) :
    (0 ≤ lowerGap U ∧ lowerGap U ≤ dx) ∧ (0 ≤ upperGap U ∧ upperGap U ≤ dx) := by
  have h1 := Int.floor_le (1040*cents U)
  have h2 := Int.lt_floor_add_one (1040*cents U)
  rw [lowerGap,upperGap,lower_index,dx]
  constructor <;> constructor <;> linarith only [h1,h2]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleOutput -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def referenceAccount : Account :=
  ⟨107839786668602559178668060348078522694548577280619451033724965630586,
   112153378135346661545814782762001663602330520371844229075073256600788398,
   4227474825268145362630442128503817147643696471029926327636343432377710958882794282374084119976564974594380735884259554132943379333079513301923504205996550877828217296918025964410048751340322829974315460310,
   36683641051343916306636885468933363909377738448177636356504316822573495055421652443389821663574089990769129035413491995550137137170568767714849603569702891097840891389130845674869914549024679487284488632999819,
   36641790791692978289579857660584779151661409820308137449638835742125212001175590255657623131675544185068711433056580713355047478636388597394554332161595106586082060413566246419437200437791692560461730955710477⟩
def anchorAccount : Account :=
  ⟨107839786668602559178662578537930045884213225864954010331130513694495,
   112153378135346661545809081679447247719581754899552170744375027404393326,
   4227474825268132988901327739695958690650817389058181937681787626143874242205410289448379024237468347867147821603264906938389773374211334318179650707926009978628464587166174728043410720870725949754258702103,
   36683641051343959529858292977907228926531053567701378661738613040890306711285193122741039100608512715133733458394675150416317111328335019075716407249733144344509947635670838408404479417659680235158818206366155,
   36641790791693020998054190370433208033375003312746318696977750529573279946625667940055263352990500148195445039432709445489627807171342107737171602570120801096244227263029902373820127498389226059463183303078463⟩

theorem actual_lost :
    (0 ≤ referenceAccount.lost ∧ referenceAccount.lost < 2/10^40) ∧
    (0 ≤ anchorAccount.lost ∧ anchorAccount.lost < 2/10^40) := by
  norm_num [Account.lost,referenceAccount,anchorAccount,S]

theorem actual_decimals :
    0.16692231009554064768261826809 < referenceAccount.total-1/10^32 ∧
    referenceAccount.total+1/10^32 < 0.16692231009554064768261826810 ∧
    4.32112011/10^23 < referenceAccount.total-anchorAccount.total-2/10^32 ∧
    referenceAccount.total-anchorAccount.total+2/10^32 < 4.32112013/10^23 := by
  norm_num [Account.total,referenceAccount,anchorAccount,S]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleRawSeed -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw

def rawGap (U : ℤ) : ℤ := 1040*U-lowerSite U*den
def initialR (v : ℤ) (a : ℝ) := (startI v a,ratioI a)
def launchR (p : Atom) : Launch :=
  let U := p.2.1
  let v := p.2.2
  (lowerSite U,startI v (lowerGap U),ratioI (lowerGap U),startI v (upperGap U),ratioI (upperGap U))

theorem left_offset (U : ℤ) : lowerGap U = (rawGap U:ℝ)/(1040*den) := by
  have hs := positive
  simp only [lowerGap,cents,rawGap,scale_code]
  push_cast
  field_simp

theorem right_offset (U : ℤ) : upperGap U = ((den-rawGap U:ℤ):ℝ)/(1040*den) := by
  have hs := positive
  simp only [upperGap,cents,rawGap,scale_code]
  push_cast
  field_simp
  ring

theorem initial_exact (m a : ℤ) :
    initial m a = initialR m ((a:ℝ)/(1040*den)) := by
  have hp := den_pos
  have h1 : exponential (-a^2) (2*(1040*den)^2) =
      expLo (-((a:ℝ)/(1040*den))^2/2) := by
    rw [exponential_code _ (by positivity)]
    push_cast
    apply congrArg expLo
    ring
  have h2 : exponential (-(2*a+den)) (2*1040^2*den) =
      expLo (-((a:ℝ)/(1040*den))*dx-dx^2/2) := by
    rw [exponential_code _ (by positivity)]
    push_cast
    apply congrArg expLo
    have hh : (0:ℝ)<den := Int.cast_pos.mpr hp
    unfold dx
    field_simp
    ring
  rw [initial,initialR,startI,ratioI,h1,h2,scale_code,normal_code]

theorem launch_exact (p : Atom) : launch p = launchR p := by
  let a := p.2.1
  let m := p.2.2
  have he : 1040*a/den = lowerSite a := by rw [scale_code];rfl
  unfold launch
  dsimp only
  rw [show 1040*p.2.1/den = lowerSite p.2.1 from he]
  change (lowerSite a,(initial m (rawGap a)).1,(initial m (rawGap a)).2,
    (initial m (den-rawGap a)).1,(initial m (den-rawGap a)).2) = _
  rw [initial_exact,initial_exact,← left_offset,← right_offset]
  rfl

theorem drift_exact : dropI = driftI := by
  rw [dropI,exponential_code _ (by norm_num),driftI,dx]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleReconstruct -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
variable {D : ℤ} {c : Raw.Cell} {d : Node}

def xn (c : Raw.Cell) (d : Node) := (c.1+c.2.1)*base+(c.2.1-c.1)*d.1
def xd (D : ℤ) := 2*D*base

theorem coded_location (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    loc (decodeCell D c) d = (xn c d:ℝ)/(xd D:ℝ) := by
  have hb : (0:ℝ)<base := Int.cast_pos.mpr base_pos
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  simp only [loc,position,center,half,decodeCell,recover,abscissa,xn,xd]
  rw [← show (base:ℝ)=(scale:ℝ) by exact_mod_cast base_code]
  push_cast
  field_simp

theorem xd_pos (hd : 0 < D) : 0 < xd D :=
  mul_pos (mul_pos (by norm_num) hd) base_pos

theorem coded_signal (hd : 0 < D) (c : Raw.Cell) (hn : d ∈ nodes) :
    out (decodeCell D c) d =
      (polyI d.1 c.2.2 1 d.1:ℝ)/((D*base^c.2.2.length:ℤ):ℝ) := by
  have hx := abs_le.mp (proper hn).1.le
  have hb : (0:ℝ)<base := Int.cast_pos.mpr base_pos
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  have he : (d.1:ℝ)=(base:ℝ)*abscissa d := by
    rw [abscissa,← show (base:ℝ)=(scale:ℝ) by exact_mod_cast base_code]
    field_simp
  have ha : ((1:ℤ):ℝ)=(base:ℝ)^0*trig (abscissa d) 0 := by simp [trig]
  have hc : (d.1:ℝ)=(base:ℝ)^(0+1)*trig (abscissa d) (0+1) := by
    simpa [trig,Real.cos_arccos hx.1 hx.2] using he
  rw [column_poly (show abscissa d ∈ Icc (-1:ℝ) 1 from hx) he hd _ 0 ha hc,
    zero_add,Int.cast_mul,Int.cast_pow]
  rw [mul_div_cancel_left₀ _ (mul_pos hD (pow_pos hb c.2.2.length)).ne']
  rfl

theorem coded_exponent (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    exponential (-(xn c d)^2) (50*(xd D)^2) = expLo (-(loc (decodeCell D c) d)^2/50) := by
  have hh := xd_pos hd
  rw [exponential_code _ (by positivity),coded_location hd]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleConvert -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
variable {D : ℤ} {c : Raw.Cell} {d : Node}

theorem coded_mass (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    (atomI D c d).2.2 = fixedQty (decodeCell D c) d := by
  have hb : (0:ℝ)<scale := by norm_num [scale]
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  have hs := positive
  have hh : 0 < 10*base*D*den := mul_pos (mul_pos (mul_pos (by norm_num) base_pos) hd) den_pos
  change Int.ofNat d.2*(c.2.1-c.1)*normal*exponential (-(xn c d)^2) (50*(xd D)^2)/
    (10*base*D*den) = _
  rw [coded_exponent hd,fixed_mass,← floor_divided hh]
  congr 1
  simp only [weight,decodeCell,recover,base_code,normal_code,scale_code]
  have hq : ((Int.ofNat d.2 : ℤ):ℝ) = (d.2:ℝ) := Int.cast_natCast _
  push_cast
  rw [hq]
  field_simp
  try ring

def atomR (c : Piece) (d : Node) : Atom :=
  (round (loc c d),round (out c d),fixedQty c d)

theorem coded_atom (hd : 0 < D) (c : Raw.Cell) (hn : d ∈ nodes) :
    atomI D c d = atomR (decodeCell D c) d := by
  apply Prod.ext
  · change xn c d*den/xd D=round (loc (decodeCell D c) d)
    rw [coded_location hd,fixed_fraction _ (xd_pos hd)]
  apply Prod.ext
  · change polyI d.1 c.2.2 1 d.1*den/(D*base^c.2.2.length)=round (out (decodeCell D c) d)
    rw [coded_signal hd c hn,fixed_fraction _ (mul_pos hd (pow_pos base_pos _))]
  exact coded_mass hd c d

theorem coded_list (hd : 0 < D) (c : Raw.Cell) :
    samples.map (atomI D c) = nodes.map (atomR (decodeCell D c)) := by
  rw [sample_code]
  exact List.map_congr_left fun _ hn => coded_atom hd c hn

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleCollect -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
def tuples (cs : List Piece) := cs.map (fun c => nodes.map (atomR c))
def starts (cs : List Piece) := (tuples cs).map (List.map launchR)
def tableI (D : ℤ) (cells : List Raw.Cell) := cells.map (fun c => samples.map (atomI D c))

theorem tuples_match {D : ℤ} (hd : 0 < D) (l : List Raw.Cell) :
    tuples (l.map (decodeCell D)) = tableI D l := by
  unfold tuples tableI
  rw [List.map_map]
  exact List.map_congr_left fun c _ => (coded_list hd c).symm

theorem start_match (cs : List Piece) : starts cs = (tuples cs).map (List.map launch) := by
  unfold starts
  rw [show launchR = launch from funext fun p => (launch_exact p).symm]

end Wits.Gaussian.Reference.Rule
end
end
