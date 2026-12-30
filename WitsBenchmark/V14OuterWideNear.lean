/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Variation
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathPairBound
public import Wits.Variation

public import WitsBenchmark.V13EndPathVanishing_T

public import WitsBenchmark.V14OuterSegment
public import WitsBenchmark.TblMesh_T_M





/- Source module: V14OuterNarrowDiameter_M -/
@[expose] public section

/-! ### V14OuterNarrowDiameter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.21

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ V13.FixedPath.variance μ U V a y ∧ V13.FixedPath.variance μ U V a y ≤ 0.42^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.21^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (V13.FixedPath.post μ U V a y) a) = 0 := by
    rw [shift_first h,V13.FixedPath.post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (V13.FixedPath.post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (V13.FixedPath.post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-V13.FixedPath.post μ U V a y)) hm.le]


end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterWideDiameter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.26

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ V13.FixedPath.variance μ U V a y ∧ V13.FixedPath.variance μ U V a y ≤ 0.52^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.26^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (V13.FixedPath.post μ U V a y) a) = 0 := by
    rw [shift_first h,V13.FixedPath.post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (V13.FixedPath.post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (V13.FixedPath.post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-V13.FixedPath.post μ U V a y)) hm.le]


end Wits.Gaussian.V14.Outer.Wide
end
end
end

/- Source module: V14OuterLocalTilt -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def cumulant (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  Real.log (mass μ U V a (c+x)) + x^2/2 - Real.log (mass μ U V a c)

def generating (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  expect μ U V a c (fun p => Real.exp (x*(-p.1)))

theorem gen_eq_exp (h : Data μ U V M) (a c x : ℝ) :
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
    HasDerivAt (cumulant μ U V a c) (V13.FixedPath.post μ U V a (c+x)-c) x := by
  have hm := mass_pos h a (c+x)
  have he := ((mass_diff h a (c+x)).log hm.ne').comp x ((hasDerivAt_id' x).const_add c)
  refine HasDerivAt.congr_deriv ((he.add (((hasDerivAt_id' x).pow 2).div_const 2)).sub_const
    (Real.log (mass μ U V a c))) (Eq.symm ?_)
  rw [noise_eq h]
  field_simp
  ring

theorem variance_log (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (generating μ U V a c t)))
      (V13.FixedPath.variance μ U V a (c+x)) x := by
  have he : (fun t => Real.log (generating μ U V a c t)) = cumulant μ U V a c := by
    funext t;rw [gen_eq_exp h,Real.log_exp]
  rw [he,show deriv (cumulant μ U V a c) = fun t => V13.FixedPath.post μ U V a (c+t)-c
    from funext fun t => (cumulant_derivative h a c t).deriv]
  simpa [Function.comp_def] using
    ((observation_derivative h a (c+x)).comp x ((hasDerivAt_id' x).const_add c)).sub_const c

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
  rw [gen_eq_exp h',cumulant,Real.exp_sub,Real.exp_add,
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

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterHalfAxis_M -/
@[expose] public section

/-! ### V14OuterHalfAxis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

theorem first_piece :
    -exponential 0.8/3.10 + exponential 0/3.10 ≤ ∫ x in (0:ℝ)..0.8, negativeB x := by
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
    exact le_min (by linarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x/5.39))]) (by linarith)
  exact le_trans (le_of_eq (by ring)) (hh hl)

theorem second_piece :
    (1.2*1.17+ -1.404-1.2/3.10)*exponential 1.17/3.10 -
    (1.2*0.8+ -1.404-1.2/3.10)*exponential 0.8/3.10 ≤
      ∫ x in (0.8:ℝ)..1.17, negativeB x := by
  rw [←integrated_line (d:=1.2) (b:=-1.404) (l:=0.8) (r:=1.17)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _) neg_integrable.2.1 ?_
  intro x hx
  rw [negativeB,testB,if_neg (not_lt.mpr hx.1.le)]
  exact mul_le_mul_of_nonneg_right (le_min (by linarith [left_line hx.1.le hx.2.le])
    (by linarith [hx.2])) (Real.exp_pos _).le

theorem third_piece : 0 ≤ ∫ x in (1.17:ℝ)..1.4, negativeB x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have he := sep_increase (by norm_num) hx.1 (by linarith [hx.2])
  rw [negativeB,testB,if_neg (by linarith [hx.1])]
  exact mul_nonneg (le_min ((show 0 ≤ sep 1.17 by norm_num [sep,plane]).trans he)
    le_rfl) (Real.exp_pos _).le

theorem last_piece : 0.0975 ≤ ∫ x in (1.4:ℝ)..1.65, testB x := by
  let F := fun x : ℝ => 0.265+(x-1.4)
  have hc : Continuous F := by unfold F;fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => 0.265*y+(y-1.4)^2/2) (F x) x := by
    convert ((hasDerivAt_id' x).const_mul 0.265).add
      ((((hasDerivAt_id' x).sub_const 1.4).pow 2).div_const 2) using 1
    unfold F;ring
  have hi := hc.intervalIntegrable (μ:=volume) 1.4 1.65
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi
    neg_integrable.2.2.2 (fun x hx => ?_))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    norm_num
  · rw [testB,if_neg (by linarith [hx.1])]
    exact right_line hx.1.le hx.2.le

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterNarrowRadial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

def sameP (x : ℝ) := (x^2-0.21^2)^2-3*0.21^2-x^2
def threshold (x : ℝ) := if x ≤ 1.4 then (0.06:ℝ) else
  if x ≤ 1.65 then (0.35:ℝ) else
  if x ≤ 1.70 then (0.5:ℝ) else
  if x ≤ 1.75 then (0.72:ℝ) else
  if x ≤ 1.80 then (1.06:ℝ) else
  if x ≤ 1.85 then (1.56:ℝ) else
  if x ≤ 1.90 then (2.29:ℝ) else
  if x ≤ 1.95 then (3.38:ℝ) else
  if x ≤ 2.00 then (4.98:ℝ) else
  if x ≤ 2.10 then (10.82:ℝ) else
  if x ≤ 2.20 then (23.53:ℝ) else 51.16
def testM (m x : ℝ) := Real.exp (-x^2/2) *
  (min (sameP x) 0 + max (sameP x) 0 * Real.exp (-0.42^2*x^2/8)/(1+m))
def sameTest (x : ℝ) := testM (threshold x) x

def iTerm (k j : ℕ) (l r : ℝ) :=
   (r^(2*k+j+1)-l^(2*k+j+1))/((2*k+j:ℕ) + (1:ℝ))
def polyArea (n : ℕ) (z e l r : ℝ) :=
  ∑ k ∈ Finset.range n, ((-z)^k/(k.factorial:ℝ))*
    (iTerm k 4 l r-1.0882*iTerm k 2 l r-(0.13035519+e)*iTerm k 0 l r)
def piece (z e : ℝ) (k : ℕ) (x : ℝ) :=
  ((-z)^k/(k.factorial:ℝ))*(x^(2*k+4)-1.0882*x^(2*k+2)-(0.13035519+e)*x^(2*k+0))

theorem piece_int (z e l r : ℝ) (k : ℕ) :
    (∫ x in l..r, piece z e k x) = ((-z)^k/(k.factorial:ℝ))*
      (iTerm k 4 l r-1.0882*iTerm k 2 l r-(0.13035519+e)*iTerm k 0 l r) := by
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


end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterWideRadial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

def sameP (x : ℝ) := (x^2-0.26^2)^2-3*0.26^2-x^2
def threshold (x : ℝ) := if x ≤ 1.4 then (0.0271:ℝ) else
  if x ≤ 1.65 then (0.1953:ℝ) else
  if x ≤ 1.70 then (0.2901:ℝ) else
  if x ≤ 1.75 then (0.4310:ℝ) else
  if x ≤ 1.80 then (0.6404:ℝ) else
  if x ≤ 1.85 then (0.9515:ℝ) else
  if x ≤ 1.90 then (1.4137:ℝ) else
  if x ≤ 1.95 then (2.1005:ℝ) else
  if x ≤ 2.00 then (3.1210:ℝ) else
  if x ≤ 2.10 then (6.8904:ℝ) else
  if x ≤ 2.20 then (15.2124:ℝ) else 33.5859
def testM (m x : ℝ) := Real.exp (-x^2/2) *
  (min (sameP x) 0 + max (sameP x) 0 * Real.exp (-0.52^2*x^2/8)/(1+m))
def sameTest (x : ℝ) := testM (threshold x) x

def iTerm (k j : ℕ) (l r : ℝ) :=
   (r^(2*k+j+1)-l^(2*k+j+1))/((2*k+j:ℕ) + (1:ℝ))
def polyArea (n : ℕ) (z e l r : ℝ) :=
  ∑ k ∈ Finset.range n, ((-z)^k/(k.factorial:ℝ))*
    (iTerm k 4 l r-1.1352*iTerm k 2 l r-(0.19823024+e)*iTerm k 0 l r)
def piece (z e : ℝ) (k : ℕ) (x : ℝ) :=
  ((-z)^k/(k.factorial:ℝ))*(x^(2*k+4)-1.1352*x^(2*k+2)-(0.19823024+e)*x^(2*k+0))

theorem piece_int (z e l r : ℝ) (k : ℕ) :
    (∫ x in l..r, piece z e k x) = ((-z)^k/(k.factorial:ℝ))*
      (iTerm k 4 l r-1.1352*iTerm k 2 l r-(0.19823024+e)*iTerm k 0 l r) := by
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


end Wits.Gaussian.V14.Outer.Wide
end
end
end

/- Source module: V14OuterTilt -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

variable {W : ℝ → ℝ} {l : ℝ}

def halfCost (W : ℝ → ℝ) (l x : ℝ) :=
  Wits.Variation.P x (x-l)/l^2 * W x

structure LogSlopes (W : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < W x
  smooth : ∀ x, DifferentiableAt ℝ (fun t => Real.log (W t)) x
  left : ∀ x, x ≤ 0 → 4 ≤ deriv (fun t => Real.log (W t)) x
  mid : ∀ x ∈ Icc (0:ℝ) 1.4, 3.10 ≤ deriv (fun t => Real.log (W t)) x
  last : ∀ x ∈ Icc (1.4:ℝ) 1.65, 0 ≤ deriv (fun t => Real.log (W t)) x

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

theorem tilt (h : LogSlopes W) {x y m : ℝ} (hx : x ≤ y)
    (hd : ∀ t ∈ Icc x y, m ≤ deriv (fun r => Real.log (W r)) t) :
    W x ≤ Real.exp (m*(x-y))*W y := by
  have he := slope_gives_increment hx (fun t _ => (h.smooth t).hasDerivAt) hd
  have hm : Real.log (W x) ≤ m*(x-y)+Real.log (W y) := by linarith
  have hh := Real.exp_le_exp.mpr hm
  rwa [Real.exp_log (h.positive x),Real.exp_add,Real.exp_log (h.positive y)] at hh

def negTail (x : ℝ) := -1.02 * Real.exp (-3.10*1.4)*Real.exp (4*x)

theorem half_left (h : LogSlopes W) (hl : 5.39 ≤ l) {x : ℝ} (hx : x ≤ 0) :
    negTail x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=4) hx (fun t ht => h.left t ht.2)
  have h₁ := tilt h (by norm_num : (0:ℝ) ≤ 1.4) h.mid
  rw [sub_zero] at h₀
  rw [show (3.10:ℝ)*(0-1.4) = -3.10*1.4 by norm_num] at h₁
  have hu := h₀.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  unfold negTail halfCost
  linarith only [hu,mul_le_mul_of_nonneg_right (negative_part x l hl) (h.positive x).le]

theorem half_mid (h : LogSlopes W) (hl : 5.39 ≤ l) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.4) :
    negativeB x*W 1.4 ≤ halfCost W l x := by
  have h₀ : W x ≤ exponential x*W 1.4 :=
    tilt h hx.2 (fun t ht => h.mid t ⟨hx.1.trans ht.1,ht.2⟩)
  rw [negativeB,mul_assoc,halfCost]
  exact (mul_le_mul_of_nonpos_left h₀ (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (test_lower hl hx.1 (by linarith [hx.2]))) (h.positive x).le)

theorem half_last (h : LogSlopes W) (hl : 5.39 ≤ l) {x : ℝ} (hx : x ∈ Icc (1.4:ℝ) 1.65) :
    testB x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=0) hx.1 (fun t ht => h.last t ⟨ht.1,ht.2.trans hx.2⟩)
  rw [zero_mul,Real.exp_zero,one_mul] at h₀
  exact mul_le_mul (test_lower hl (by linarith [hx.1]) hx.2) h₀
    (h.positive _).le (positive_after hl hx.1 (by linarith [hx.2])).le

theorem tail_integral {a : ℝ} :
    -1.02 * Real.exp (-3.10*1.4)/4 ≤ ∫ x in a..0, negTail x := by
  have hd (x : ℝ) : HasDerivAt (fun t => negTail t / 4) (negTail x) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).const_mul 4).exp.const_mul
      (-1.02 * Real.exp (-3.10*1.4))).div_const 4)) (Eq.symm ?_)
    unfold negTail;ring
  have hi : Continuous negTail := by unfold negTail;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable _ _)]
  simp only [negTail,mul_zero,Real.exp_zero,mul_one]
  exact (le_sub_self_iff _).mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le) (by norm_num))

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterCrossNumeric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

theorem endpoint_exp : exponential 0.8 ≤ 0.16 ∧ exponential 1.17 ≤ 0.50 := by
  have h₁ := Discrete.even_upper 9 (by decide) (by norm_num : (0:ℝ) ≤ 1.86)
  have h₂ := Discrete.even_upper 7 (by decide) (by norm_num : (0:ℝ) ≤ 0.713)
  unfold exponential
  rw [show (3.10:ℝ)*(0.8-1.4) = -1.86 by norm_num,
    show (3.10:ℝ)*(1.17-1.4) = -0.713 by norm_num]
  constructor
  · exact h₁.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])
  · exact h₂.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])

theorem distinct_integral :
    (0.01:ℝ) < -1.02*Real.exp (-3.10*1.4)/4 +
      (∫ x in (0:ℝ)..1.4, min (testB x) 0 * Real.exp (3.10*(x-1.4))) +
      ∫ x in (1.4:ℝ)..1.65, testB x := by
  obtain ⟨h₁,h₂,h₃,_⟩ := neg_integrable
  change (0.01:ℝ) < -1.02*Real.exp (-3.10*1.4)/4 +
    (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.65, testB x
  rw [show Real.exp (-3.10*1.4) = exponential 0 by unfold exponential;congr 1;ring,
    ←intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ←intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have ha := first_piece
  have hb := second_piece
  have hd (x : ℝ) : x/3.10 = x*10/31 := by ring
  have he (x : ℝ) : x/4 = x*10/40 := by ring
  simp only [hd,he] at ha hb ⊢
  linarith only [ha,hb,third_piece,last_piece,endpoint_exp.1,endpoint_exp.2,
    show 0 < exponential 0 from Real.exp_pos _]

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterOrient -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

variable {W : ℝ → ℝ} {l : ℝ}

theorem integrate_half (h : LogSlopes W) (hl : 5.39 ≤ l)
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
  have hg : 0 ≤ ∫ x in (1.65:ℝ)..l/2, halfCost W l x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
      mul_nonneg (positive_after hl (by linarith [hx.1]) hx.2).le (h.positive x).le)
  have hb : (0:ℝ) < -1.02*Real.exp (-3.10*1.4)/4 +
      (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.65, testB x :=
    lt_trans (by norm_num : (0:ℝ) < 0.01) distinct_integral
  have hn := mul_pos hb (h.positive 1.4)
  have hu := mul_le_mul_of_nonneg_right (tail_integral (a:=a)) (h.positive 1.4).le
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf a 1.65) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 1.4) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 0) (hf _ _)]
  linarith only [hu,u,v,z,hg,hn]

theorem reflection (W : ℝ → ℝ) (l x : ℝ) :
    halfCost (fun t => W (l-t)) l x = halfCost W l (l-x) := by
  unfold halfCost Wits.Variation.P
  ring

theorem both_halves (h : LogSlopes W) (h' : LogSlopes (fun x => W (l-x)))
    (hl : 5.39 ≤ l) (hi : Integrable (halfCost W l)) :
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

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterFar -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem sufficient_log {W q : ℝ → ℝ} {l : ℝ} (hl : 5.39 ≤ l)
    (hp : ∀ x, 0 < W x)
    (hd : ∀ x, HasDerivAt (fun t => Real.log (W t)) (l-x-q x) x)
    (hm : Monotone q) (h₁ : q 1.4 ≤ 0.84) (h₂ : q 1.65 ≤ 3.10) :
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
  (∀ y, |y-u| ≤ 1.4 → |b y-u| ≤ 0.84) ∧
  (∀ y, |y-u| ≤ 1.65 → |b y-u| ≤ 3.10)

theorem left_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (he : endpoint (V13.FixedPath.post μ U V a) u) :
    LogSlopes (fun x => w μ U V a u v (u+x)) := by
  refine sufficient_log (q:=fun x => V13.FixedPath.post μ U V a (u+x)-u) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (u+x)).comp x ((hasDerivAt_id' x).const_add u)) (Eq.symm ?_)
    unfold r;ring
  · exact fun x y hxy => sub_le_sub_right (post_monotone h a (add_le_add le_rfl hxy)) u
  · exact (abs_le.mp (he.1 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2
  · exact (abs_le.mp (he.2 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2

theorem right_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (he : endpoint (V13.FixedPath.post μ U V a) v) :
    LogSlopes (fun x => w μ U V a u v (v-x)) := by
  refine sufficient_log (q:=fun x => v-V13.FixedPath.post μ U V a (v-x)) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (v-x)).comp x ((hasDerivAt_id' x).const_sub v)) (Eq.symm ?_)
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

theorem far_pair (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (hu : endpoint (V13.FixedPath.post μ U V a) u) (hv : endpoint (V13.FixedPath.post μ U V a) v) :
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

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterWidePanel0_M -/
@[expose] public section

/-! ### V14OuterWidePanel0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_0 : (-326230:ℝ)/10^6 < polyArea 7 0.5 0.000211 0 1.1354 := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_1 : (62193:ℝ)/10^6 < polyArea 14 0.5338 0 1.1354 1.4/(1+0.0271) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_2 : (154530:ℝ)/10^6 < polyArea 14 0.5338 0 1.4 1.65/(1+0.1953) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Wide
end
end

/-! ### V14OuterWidePanel3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_3 : (38894:ℝ)/10^6 < polyArea 14 0.5338 0 1.65 1.7/(1+0.2901) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_4 : (37657:ℝ)/10^6 < polyArea 14 0.5338 0 1.7 1.75/(1+0.4310) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_5 : (34871:ℝ)/10^6 < polyArea 14 0.5338 0 1.75 1.8/(1+0.6404) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Wide
end
end

/-! ### V14OuterWidePanel6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_6 : (30792:ℝ)/10^6 < polyArea 14 0.5338 0 1.8 1.85/(1+0.9515) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_7 : (25904:ℝ)/10^6 < polyArea 14 0.5338 0 1.85 1.9/(1+1.4137) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_8 : (20800:ℝ)/10^6 < polyArea 14 0.5338 0 1.9 1.95/(1+2.1005) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Wide
end
end

/-! ### V14OuterWidePanel9 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_9 : (16010:ℝ)/10^6 < polyArea 14 0.5338 0 1.95 2/(1+3.1210) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_10 : (17048:ℝ)/10^6 < polyArea 14 0.5338 0 2 2.1/(1+6.8904) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_11 : (8318:ℝ)/10^6 < polyArea 14 0.5338 0 2.1 2.2/(1+15.2124) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Wide
end
end

/-! ### V14OuterWidePanel12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_12 : (3811:ℝ)/10^6 < polyArea 14 0.5338 0 2.2 2.3/(1+33.5859) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Wide
end
end

/-! ### V14OuterWideRadialBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem pre_root {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.1354) : sameP x-0.000211 ≤ 0 := by
  have he : x^2 ≤ 1.28913316 := by nlinarith
  unfold sameP
  linarith only [he,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem after_root {x : ℝ} (hx : 1.1354 ≤ x) : 0 < sameP x := by
  have he : 1.28913316 ≤ x^2 := by nlinarith
  unfold sameP
  linarith only [he,sq_nonneg (x^2-1.28913316)]

theorem same_lower {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.1354) :
    Discrete.polynomial 7 (0.5*x^2)*(sameP x-0.000211) ≤ sameTest x := by
  have he := Discrete.even_upper 7 (by decide) (by positivity : 0 ≤ (0.5:ℝ)*x^2)
  rw [show -(0.5*x^2) = -x^2/2 by ring] at he
  refine (mul_le_mul_of_nonpos_right he (pre_root hx hr)).trans ?_
  rw [sameTest,testM,threshold,if_pos (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_add_of_le_of_nonneg (le_min (by linarith) (pre_root hx hr)) (by positivity)

theorem positive_lower {x m : ℝ} (hx : 1.1354 ≤ x) (hm : 0 ≤ m) :
    Discrete.polynomial 14 (0.5338*x^2)*(sameP x-0)/(1+m) ≤ testM m x := by
  have ht := after_root hx
  have he := Discrete.odd_lower 14 (by decide) (by positivity : 0 ≤ (0.5338:ℝ)*x^2)
  rw [sub_zero,testM,min_eq_right ht.le,max_eq_left ht.le,zero_add,
    ←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_)
    (by positivity)
  rw [show -(0.5338*x^2) = -x^2/2 + -0.52^2*x^2/8 by ring,Real.exp_add]
  ring

theorem test_interval {l r m : ℝ} (hle : l ≤ r) (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    IntervalIntegrable sameTest volume l r :=
  connected_integral (g:=testM m) hle (by unfold testM sameP;fun_prop)
    (fun x hx => by rw [sameTest,hm x hx])

theorem start_lower : polyArea 7 0.5 0.000211 0 1.1354 ≤
    ∫ x in (0:ℝ)..1.1354, sameTest x := by
  rw [←poly_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (poly_integrable _ _ _ _ _)
    (test_interval (m:=0.0271) (by norm_num) fun x hx => by
      rw [threshold,if_pos (by linarith [hx.2])])
    (fun _ hx => same_lower hx.1.le hx.2.le)

theorem panel_lower {l r m : ℝ} (hl : 1.1354 ≤ l) (hle : l ≤ r) (hp : 0 ≤ m)
    (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    polyArea 14 0.5338 0 l r/(1+m) ≤ ∫ x in l..r, sameTest x := by
  rw [←poly_eval,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hle ((poly_integrable _ _ _ _ _).div_const _)
    (test_interval hle hm) (fun x hx => by
      rw [sameTest,hm x hx]
      exact positive_lower (hl.trans hx.1.le) hp)


end Wits.Gaussian.V14.Outer.Wide
end
end
end

/- Source module: V14OuterWideCosh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
theorem same_lower_p (t d : ℝ) (hd : |d| ≤ 0.26) :
    (t^2-0.26^2)^2-3*0.26^2-t^2 ≤ Wits.Variation.P (t+d) (t-d) := by
  have he : d^2 ≤ 0.26^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold Wits.Variation.P
  linarith [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ 2*t^2 + 3 - 0.26^2 - d^2 by nlinarith [sq_nonneg t])]


def narrow (x : ℝ) := Real.exp (-0.52^2*x^2/8)/(1+threshold x)

def LocalRatio (W : ℝ → ℝ) (C b : ℝ) : Prop :=
  0 < C ∧ ∀ x, |x| ≤ 2.3 →
    C*Real.exp (-b*x)*Real.exp (-x^2/2)*narrow |x| ≤ W x ∧
    W x ≤ C*Real.exp (-b*x)*Real.exp (-x^2/2)

def oriented (W : ℝ → ℝ) (d x : ℝ) := W x*Wits.Variation.P (x+d) (x-d)
def symmetric (W : ℝ → ℝ) (d x : ℝ) := oriented W d x+oriented W d (-x)

variable {W : ℝ → ℝ} {d C b : ℝ}

theorem combine_signs (h : LocalRatio W C b) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.3) :
    2*C*Real.cosh (b*x)*Real.exp (-x^2/2)*narrow x ≤ W x+W (-x) ∧
    W x+W (-x) ≤ 2*C*Real.cosh (b*x)*Real.exp (-x^2/2) := by
  have hp := h.2 x (by rwa [abs_of_nonneg hx])
  have hn := h.2 (-x) (by rwa [abs_neg,abs_of_nonneg hx])
  simp only [abs_neg,abs_of_nonneg hx,neg_sq,neg_mul_neg,neg_mul,mul_neg,neg_neg] at hp hn
  rw [Real.cosh_eq]
  constructor
  · linarith only [hp.1,hn.1]
  · linarith only [hp.2,hn.2]

theorem symmetric_lower (h : LocalRatio W C b) (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.26)
    {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.3) :
    2*C*Real.cosh (b*x)*sameTest x ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  have hb : sameP x ≤ Wits.Variation.P (x+d) (x-d) := same_lower_p x d hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (add_pos (hp x) (hp (-x))).le)
  obtain ⟨h₁,h₂⟩ := combine_signs h hx hm
  unfold sameTest testM
  rcases le_total (sameP x) 0 with hl|hl
  · rw [min_eq_left hl,max_eq_right hl,zero_mul,zero_div,add_zero,←mul_assoc]
    exact mul_le_mul_of_nonpos_right h₂ hl
  · rw [min_eq_right hl,max_eq_left hl,zero_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hl)
    unfold narrow;ring

theorem outside (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.26)
    {x : ℝ} (hx : 2.3 ≤ x) : 0 ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  exact mul_nonneg (add_pos (hp x) (hp (-x))).le
    ((after_root (by linarith : 1.1354 ≤ x)).le.trans (same_lower_p x d hd))


end Wits.Gaussian.V14.Outer.Wide
end
end

/- Source module: V14OuterWideRoot -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem same_root : ∃ r ∈ Icc (1.1353:ℝ) 1.1354, sameP r = 0 ∧
    (∀ x, 0 ≤ x → x < r → sameP x < 0) ∧
    (∀ x, r < x → 0 < sameP x) ∧ (∀ x, 0 < x → sameP x = 0 → x = r) := by
  have hc : Continuous sameP := by unfold sameP;fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (1.1353:ℝ) ≤ 1.1354)
    hc.continuousOn (show (0:ℝ) ∈ Icc (sameP 1.1353) (sameP 1.1354) by
      constructor <;> norm_num [sameP])
  have hp (x : ℝ) : 0 < x^2+r^2-1.1352 := by nlinarith [hr.1,sq_nonneg x]
  have hf (x : ℝ) : sameP x = (x^2-r^2)*(x^2+r^2-1.1352) := by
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
    ∃ r ∈ Icc (1.1353:ℝ) 1.1354, sameP r = 0 ∧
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


end Wits.Gaussian.V14.Outer.Wide
end
end

/- Source module: V14OuterWideSameNumeric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem same_integral :
    IntervalIntegrable sameTest volume 0 2.3 ∧
      (0.12420:ℝ) < ∫ x in (0:ℝ)..2.3, sameTest x := by
  have h0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1.1354) : threshold x = 0.0271 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u0 := test_interval (by norm_num) h0
  have p0 := panel_0.trans_le start_lower
  have h1 (x : ℝ) (hx : x ∈ Ioo (1.1354:ℝ) 1.4) : threshold x = 0.0271 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u1 := test_interval (by norm_num) h1
  have p1 := panel_1.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h1)
  have s1 := u0.trans u1
  have h2 (x : ℝ) (hx : x ∈ Ioo (1.4:ℝ) 1.65) : threshold x = 0.1953 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_pos (by linarith)]
  have u2 := test_interval (by norm_num) h2
  have p2 := panel_2.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h2)
  have s2 := s1.trans u2
  have h3 (x : ℝ) (hx : x ∈ Ioo (1.65:ℝ) 1.7) : threshold x = 0.2901 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u3 := test_interval (by norm_num) h3
  have p3 := panel_3.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h3)
  have s3 := s2.trans u3
  have h4 (x : ℝ) (hx : x ∈ Ioo (1.7:ℝ) 1.75) : threshold x = 0.4310 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u4 := test_interval (by norm_num) h4
  have p4 := panel_4.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h4)
  have s4 := s3.trans u4
  have h5 (x : ℝ) (hx : x ∈ Ioo (1.75:ℝ) 1.8) : threshold x = 0.6404 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u5 := test_interval (by norm_num) h5
  have p5 := panel_5.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h5)
  have s5 := s4.trans u5
  have h6 (x : ℝ) (hx : x ∈ Ioo (1.8:ℝ) 1.85) : threshold x = 0.9515 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u6 := test_interval (by norm_num) h6
  have p6 := panel_6.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h6)
  have s6 := s5.trans u6
  have h7 (x : ℝ) (hx : x ∈ Ioo (1.85:ℝ) 1.9) : threshold x = 1.4137 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u7 := test_interval (by norm_num) h7
  have p7 := panel_7.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h7)
  have s7 := s6.trans u7
  have h8 (x : ℝ) (hx : x ∈ Ioo (1.9:ℝ) 1.95) : threshold x = 2.1005 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u8 := test_interval (by norm_num) h8
  have p8 := panel_8.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h8)
  have s8 := s7.trans u8
  have h9 (x : ℝ) (hx : x ∈ Ioo (1.95:ℝ) 2) : threshold x = 3.1210 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u9 := test_interval (by norm_num) h9
  have p9 := panel_9.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h9)
  have s9 := s8.trans u9
  have h10 (x : ℝ) (hx : x ∈ Ioo (2:ℝ) 2.1) : threshold x = 6.8904 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u10 := test_interval (by norm_num) h10
  have p10 := panel_10.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h10)
  have s10 := s9.trans u10
  have h11 (x : ℝ) (hx : x ∈ Ioo (2.1:ℝ) 2.2) : threshold x = 15.2124 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u11 := test_interval (by norm_num) h11
  have p11 := panel_11.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h11)
  have s11 := s10.trans u11
  have h12 (x : ℝ) (hx : x ∈ Ioo (2.2:ℝ) 2.3) : threshold x = 33.5859 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
  have u12 := test_interval (by norm_num) h12
  have p12 := panel_12.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h12)
  have s12 := s11.trans u12
  refine ⟨s12,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals s11 u12,
    ←intervalIntegral.integral_add_adjacent_intervals s10 u11,
    ←intervalIntegral.integral_add_adjacent_intervals s9 u10,
    ←intervalIntegral.integral_add_adjacent_intervals s8 u9,
    ←intervalIntegral.integral_add_adjacent_intervals s7 u8,
    ←intervalIntegral.integral_add_adjacent_intervals s6 u7,
    ←intervalIntegral.integral_add_adjacent_intervals s5 u6,
    ←intervalIntegral.integral_add_adjacent_intervals s4 u5,
    ←intervalIntegral.integral_add_adjacent_intervals s3 u4,
    ←intervalIntegral.integral_add_adjacent_intervals s2 u3,
    ←intervalIntegral.integral_add_adjacent_intervals s1 u2,
    ←intervalIntegral.integral_add_adjacent_intervals u0 u1]
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]

end Wits.Gaussian.V14.Outer.Wide
end
end

/- Source module: V14OuterWideTilted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tilt_bounds (h : Data μ U V M) (hc : smallCell μ U V a) (c x : ℝ) :
    1 ≤ Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ∧
    Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ≤
      Real.exp (0.52^2*x^2/8) := by
  let b := V13.FixedPath.post μ U V a c-c
  let f := fun t => -b*t+cumulant μ U V a c t
  let g := fun t => -b+(V13.FixedPath.post μ U V a (c+t)-c)
  have hf (t) : HasDerivAt f (g t) t := by
    simpa [f,g] using ((hasDerivAt_id' t).const_mul (-b)).fun_add (cumulant_derivative h a c t)
  have hg (t) : HasDerivAt g (V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa [g,Function.comp_def] using
      (((observation_derivative h a (c+t)).comp t ((hasDerivAt_id' t).const_add c)).sub_const c).const_add (-b)
  have hz : g 0 = 0 := by simp [g,b]
  have hm : f 0 = 0 := by simp [f,cumulant]
  have hh := zero_tangent hf hg hz (fun t => (midpoint_variance h hc _).1) x
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 0.52^2*s^2/8-f s)
      (0.52^2/4*t-g t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (0.52^2)).div_const 8).fun_sub (hf t) using 1
    ring
  have hb' (t : ℝ) : HasDerivAt (fun s : ℝ => 0.52^2/4*s-g s)
      (0.52^2/4-V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (0.52^2/4)).fun_sub (hg t)
  have hu := zero_tangent hb hb' (by simp [hz]) (fun t =>
    sub_nonneg.mpr (midpoint_variance h hc _).2) x
  rw [hm] at hh hu
  rw [gen_eq_exp h,←Real.exp_add,Real.one_le_exp_iff,Real.exp_le_exp]
  exact ⟨hh,show f x ≤ _ by linarith only [hu]⟩


end Wits.Gaussian.V14.Outer.Wide
end
end

/- Source module: V14OuterWideClose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem narrow_positive {W : ℝ → ℝ} {C b d : ℝ}
    (h : LocalRatio W C b) (hp : ∀ x, 0 < W x)
    (hd : |d| ≤ 0.26) (hi : Integrable (oriented W d)) :
    0 < ∫ x, oriented W d x := by
  obtain ⟨r,_,_,hs⟩ := replace_cosh b
  let k := 2*C*Real.cosh (b*r)
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) h.1) (Real.cosh_pos _)
  have hb : k*(∫ x in (0:ℝ)..2.3, sameTest x) ≤
      ∫ x in (0:ℝ)..2.3, symmetric W d x := by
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
  have hl : 0 < ∫ x in (0:ℝ)..2.3, symmetric W d x :=
    lt_of_lt_of_le (mul_pos hk ((by norm_num : (0:ℝ)<0.12420).trans same_integral.2)) hb
  have hT : ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..2.3, symmetric W d x) ≤
      ∫ x in -T..T, oriented W d x := by
    filter_upwards [eventually_ge_atTop (2.3:ℝ)] with T hT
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
      (show IntervalIntegrable (symmetric W d) volume 0 2.3 from hi'.intervalIntegrable)
      (show IntervalIntegrable (symmetric W d) volume 2.3 T from hi'.intervalIntegrable)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT
      (fun x hx => outside hp hd hx.1))
  exact hl.trans_le (ge_of_tendsto (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) hT)

theorem close_pair (h : Data μ U V M) (a u v c d : ℝ) (hu : u = c-d) (hv : v = c+d)
    (hd : |d| ≤ 0.26) {C b : ℝ} (he : LocalRatio (fun x => w μ U V a u v (c+x)) C b) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun x => w μ U V a u v (c+x)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have hoff : (fun x => F (c+x)) = oriented W d := by
    funext x
    unfold F oriented W
    rw [show c+x-u = x+d by linarith,show c+x-v = x-d by linarith]
  have h₀ := (integrable_comp_sub_left F c).mpr (Outer.P_integrable h a u v)
  have h₁ := (integrable_comp_sub_left (fun x => F (c-x)) 0).mpr h₀
  simp only [zero_sub,sub_neg_eq_add] at h₁
  change 0 < ∫ y, F y
  rw [←integral_add_left_eq_self F c]
  have h₂ : Integrable (oriented W d) := hoff ▸ h₁
  exact (integral_congr_ae (.of_forall (congrFun hoff))).symm ▸
    narrow_positive he (fun _ => w_pos h _ _ _ _) hd h₂


end Wits.Gaussian.V14.Outer.Wide
end
end

/- Source module: V14OuterWideNear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def DensityBounds (μ ν : Measure Ω) (U V : Ω → ℝ) (a c : ℝ) : Prop :=
  ∀ x, |x| ≤ 2.3 → 0 ≤ excess μ ν U V a c x ∧ excess μ ν U V a c x ≤ threshold |x|

theorem from_table (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (he : DensityBounds μ ν U V a c) (d : ℝ) :
    LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) (multiplier ν U V a c d)
      (V13.FixedPath.post ν U V a c-c) := by
  have hK : 0 < multiplier ν U V a c d :=
    div_pos (pow_pos (mul_pos norm_pos (Real.exp_pos _)) 2) (mass_pos h' _ _)
  refine ⟨hK,?_⟩
  intro x hx
  have ht := tilt_bounds h' hc c x
  have hl := he x hx
  simp only [proportional h h',narrow,sq_abs]
  rw [show -0.52^2*x^2/8 = -(0.52^2*x^2/8) by ring,Real.exp_neg (0.52^2*x^2/8)]
  exact scalar_ratio hK (Real.exp_pos _) (Real.exp_pos _) ht.1 ht.2
    (le_add_of_nonneg_right hl.1) (add_le_add_right hl.2 1)

theorem same_sign (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (u v : ℝ) (hd : |v-u| ≤ 0.52) (he : DensityBounds μ ν U V a ((u+v)/2)) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let c := (u+v)/2
  let d := (v-u)/2
  have hu : u = c-d := by unfold c d;ring
  have hv : v = c+d := by unfold c d;ring
  have ha : |d| ≤ 0.26 := by
    rw [abs_le] at hd ⊢
    unfold d;constructor <;> linarith
  have hh := from_table h h' hc he d
  change LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) _ _ at hh
  rw [←hu,←hv] at hh
  exact close_pair h a u v c d hu hv ha hh


end Wits.Gaussian.V14.Outer.Wide
end
end
