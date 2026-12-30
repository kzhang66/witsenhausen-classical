/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.GainInverse
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterGapLiftExp_M
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V14OuterGapLiftEight_T
public import WitsBenchmark.V14OuterGapPosterior
public import WitsBenchmark.PracAvg
public import Wits.GaussianRisk

public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import Wits.GaussianRisk
public import Wits.Suffix
public import Wits.TraceCheck


public import WitsBenchmark.V14OuterSegment






/- Source module: V14OuterGapLiftRecent -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r w y x u : ℝ} {T h : ℝ → ℝ}

structure Initial (p : Parameters) (T h : ℝ → ℝ) (r u : ℝ) : Prop where
  policy : Remote.Policy p T h
  scale : p.σ = 5
  cut : 39.76 ≤ r
  first : Opt (p.k^2) (R h) r u
  trace : R h u < 0.22
  near : ∀ x ∈ Ioc r (r+3.25), T x ≤ u+0.074*(x-r)

theorem hazard (hp : p.σ = 5) (hr : 39.76 ≤ r) (hx : 0 ≤ x) :
    Q p (r+x) / Q p r ≤ Real.exp (-1.58*x) := by
  rw [div_le_iff₀ (Q_pos p r)]
  apply (Cross.translation hp hx r).trans
  apply mul_le_mul_of_nonneg_right _ (Q_pos _ _).le
  apply Real.exp_le_exp.mpr
  unfold Cross.exponent
  linarith only [mul_le_mul_of_nonneg_right hr hx,hx,sq_nonneg x]

theorem small : Real.exp (-1.58*3.25) < 0.006 := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [←Real.exp_nat_mul,mul_one] at he
  push_cast at he
  have hh := mul_le_mul he (Real.add_one_le_exp 0.135) (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at hh
  rw [show (-1.58:ℝ)*3.25 = -(5+0.135) by norm_num,Real.exp_neg,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith only [hh]

theorem outside (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    Q p (r+3.25) < 0.006 * Q p r :=
  (div_lt_iff₀ (Q_pos _ _)).mp ((hazard hp hr (by norm_num : (0:ℝ) ≤ 3.25)).trans_lt small)

theorem inside (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    0.994 * Q p r ≤ p.source.real (Ioc r (r+3.25)) ∧
    p.source.real (Ioc r (r+3.25)) ≤ Q p r := by
  have he : p.source.real (Ioc r (r+3.25)) = Q p r-Q p (r+3.25) := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi]
    rfl
  rw [he]
  constructor <;> linarith only [outside hp hr,Q_pos p (r+3.25)]

theorem short_mean (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    0.074 * (∫ x in Ioc r (r+3.25), x-r ∂p.source) ≤ 0.047 * Q p r := by
  have hh := gaussian_excess hp (by linarith : 0 < r) (by linarith : r ≤ r+3.25)
  have hp₀ : 0 < r := by linarith
  have ht : 25/r ≤ 1/1.58 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
  have hu := hh.trans (mul_le_mul (inside hp hr).2 ht (by positivity) (Q_pos _ _).le)
  linarith only [hu,Q_pos p r]

theorem near_weight {j : ℝ} (hj : j ∈ Icc (0:ℝ) 0.241) (y : ℝ) :
    Real.exp (-(0.241*max (-y) 0+0.241^2/2)) ≤ likelihood j y ∧
    likelihood j y ≤ Real.exp (0.241*max y 0) := by
  unfold likelihood
  rw [Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hj.1,
      mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ max (-y) 0),pow_le_pow_left₀ hj.1 hj.2 2]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left y 0) hj.1,
      mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ max y 0),sq_nonneg j]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftConvex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift
theorem checkConvex {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (0:ℝ) 0.5)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    (∫ x in (-5:ℝ)..5, charge true 2.8 d x (m x)) + 0.11*2.8 + 0.0001 < 1-0.13413 := by
  suffices h : passing 2800 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 0.1
  · apply approved (by decide) (by decide) _ hc hm cert0
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 0.2
  · apply approved (by decide) (by decide) _ hc hm cert100
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 0.3
  · apply approved (by decide) (by decide) _ hc hm cert200
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 0.4
  · apply approved (by decide) (by decide) _ hc hm cert300
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  apply approved (by decide) (by decide) _ hc hm cert400
  constructor <;> norm_num [q] <;> linarith only [h3,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift
theorem checkSlope {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (0.5:ℝ) 1)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    (∫ x in (-5:ℝ)..5, charge false 0.85 d x (m x)) + 0.11*0.85 + 0.0001 < 1.04*d-0.256-0.0504 := by
  suffices h : passing 850 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 0.505
  · apply approved (by decide) (by decide) _ hc hm cert500
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 0.51
  · apply approved (by decide) (by decide) _ hc hm cert505
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 0.52
  · apply approved (by decide) (by decide) _ hc hm cert510
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 0.54
  · apply approved (by decide) (by decide) _ hc hm cert520
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  by_cases h4 : d ≤ 0.58
  · apply approved (by decide) (by decide) _ hc hm cert540
    constructor <;> norm_num [q] <;> linarith only [h3,h4]
  by_cases h5 : d ≤ 0.66
  · apply approved (by decide) (by decide) _ hc hm cert580
    constructor <;> norm_num [q] <;> linarith only [h4,h5]
  by_cases h6 : d ≤ 0.8
  · apply approved (by decide) (by decide) _ hc hm cert660
    constructor <;> norm_num [q] <;> linarith only [h5,h6]
  apply approved (by decide) (by decide) _ hc hm cert800
  constructor <;> norm_num [q] <;> linarith only [h6,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftSeparation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift
theorem checkSeparation {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (1:ℝ) 3.5)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    0.22+0.04*d*(12.8-d)+0.0643 < ∫ x in (-5:ℝ)..5, weight d m x := by
  suffices h : passing 0 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 1.002
  · apply approved (by decide) (by decide) _ hc hm cert1000
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 1.005
  · apply approved (by decide) (by decide) _ hc hm cert1002
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 1.01
  · apply approved (by decide) (by decide) _ hc hm cert1005
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 1.02
  · apply approved (by decide) (by decide) _ hc hm cert1010
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  by_cases h4 : d ≤ 1.04
  · apply approved (by decide) (by decide) _ hc hm cert1020
    constructor <;> norm_num [q] <;> linarith only [h3,h4]
  by_cases h5 : d ≤ 1.08
  · apply approved (by decide) (by decide) _ hc hm cert1040
    constructor <;> norm_num [q] <;> linarith only [h4,h5]
  by_cases h6 : d ≤ 1.16
  · apply approved (by decide) (by decide) _ hc hm cert1080
    constructor <;> norm_num [q] <;> linarith only [h5,h6]
  by_cases h7 : d ≤ 1.32
  · apply approved (by decide) (by decide) _ hc hm cert1160
    constructor <;> norm_num [q] <;> linarith only [h6,h7]
  by_cases h8 : d ≤ 1.64
  · apply approved (by decide) (by decide) _ hc hm cert1320
    constructor <;> norm_num [q] <;> linarith only [h7,h8]
  by_cases h9 : d ≤ 2.2
  · apply approved (by decide) (by decide) _ hc hm cert1640
    constructor <;> norm_num [q] <;> linarith only [h8,h9]
  by_cases h10 : d ≤ 3
  · apply approved (by decide) (by decide) _ hc hm cert2200
    constructor <;> norm_num [q] <;> linarith only [h9,h10]
  apply approved (by decide) (by decide) _ hc hm cert3000
  constructor <;> norm_num [q] <;> linarith only [h10,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r y u : ℝ} {T h : ℝ → ℝ}

def early (y : ℝ) := Real.exp (0.241*max y 0)
def later (y : ℝ) := gain (root (max y 0)) (max y 0)
def std (y : ℝ) := Real.exp (-(0.241*max (-y) 0 + 0.241^2/2))

theorem late_nn (y : ℝ) : 0 ≤ later y :=
  mul_nonneg (root_positive (le_max_right _ _)).le (Real.exp_pos _).le

theorem H_pos (y : ℝ) : 0 ≤ H y := by
  have h := late_nn y
  unfold later at h
  unfold H;dsimp only;positivity

theorem H_identity (y : ℝ) :
    0.994*H y*std y = 0.047*early y+0.006*later y := by
  unfold H std early later
  dsimp only
  rw [Real.exp_neg]
  field_simp

def region (r y x : ℝ) :=
  (Ioc r (r+3.25)).indicator (fun x => H y*std y-(x-r)*(0.074*early y)) x +
  (Ioi (r+3.25)).indicator (fun _ => -later y) x

theorem integrate_region (hp : p.σ = 5) (hr : 39.76 ≤ r) (y : ℝ) :
    Integrable (region r y) p.source ∧ 0 ≤ ∫ x, region r y x ∂p.source := by
  have hm := (excess_integrable p r (r+3.25)).mul_const (0.074*early y)
  have h₁ : IntegrableOn (fun x => H y*std y-(x-r)*(0.074*early y))
      (Ioc r (r+3.25)) p.source := (integrable_const _).sub hm
  have h₂ : IntegrableOn (fun _ => -later y) (Ioi (r+3.25)) p.source := integrable_const _
  refine ⟨(h₁.integrable_indicator measurableSet_Ioc).add
    (h₂.integrable_indicator measurableSet_Ioi),?_⟩
  unfold region
  rw [integral_add (h₁.integrable_indicator measurableSet_Ioc) (h₂.integrable_indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    integral_sub (integrable_const _) hm,integral_mul_const,integral_mul_const,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  have h₃ := mul_le_mul_of_nonneg_right (inside hp hr).1
    (mul_nonneg (H_pos y) (show 0 ≤ std y from (Real.exp_pos _).le))
  have h₄ := mul_le_mul_of_nonneg_right (short_mean hp hr)
    (show 0 ≤ early y from (Real.exp_pos _).le)
  have h₅ := mul_le_mul_of_nonneg_right (outside hp hr).le (late_nn y)
  change 0 ≤ _ + Q p (r+3.25)*(-later y)
  linarith only [h₃,h₄,h₅,congrArg (Q p r * ·) (H_identity y)]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftMajorized -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r y u : ℝ} {T h : ℝ → ℝ}

theorem Initial.weighted (h₀ : Initial p T h r u) (y : ℝ) :
    ∀ᵐ x ∂p.source, region r y x ≤ (u+H y-T x)*likelihood (T x-u) y := by
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [hn] with x hx
  simp only [region,indicator,mem_Ioc,mem_Ioi]
  rcases lt_or_gt_of_ne hx with hl|hl
  · rw [if_neg (by rintro ⟨_,_⟩;linarith),if_neg (by linarith),zero_add]
    exact mul_nonneg (by linarith only [ordered p.Kpos hl (h₀.policy.opt x) h₀.first,H_pos y])
      (Real.exp_pos _).le
  have hi := sub_nonneg.mpr (ordered p.Kpos hl h₀.first (h₀.policy.opt x))
  rcases le_or_gt x (r+3.25) with hr|hr
  · rw [if_pos ⟨hl,hr⟩,if_neg (not_lt.mpr hr),add_zero]
    have he := h₀.near x ⟨hl,hr⟩
    have hm := near_weight (j:=T x-u) ⟨hi,by linarith⟩ y
    have ha : H y*std y ≤ H y*likelihood (T x-u) y :=
      mul_le_mul_of_nonneg_left hm.1 (H_pos y)
    have hb : (T x-u)*likelihood (T x-u) y ≤ (0.074*(x-r))*early y :=
      mul_le_mul (by linarith) hm.2 (Real.exp_pos _).le (by linarith)
    linarith only [ha,hb]
  · rw [if_neg (by rintro ⟨_,_⟩;linarith),if_pos hr,zero_add]
    have he : (T x-u)*likelihood (T x-u) y ≤ later y := by
      apply le_trans _ (optimizer (le_max_right y 0) (T x-u))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hi) le_rfl)) hi
    linarith only [he,mul_nonneg (H_pos y)
      (show 0 ≤ likelihood (T x-u) y from (Real.exp_pos _).le)]

theorem Initial.majorized (h₀ : Initial p T h r u) (y : ℝ) :
    h (u+y)-u ≤ H y := by
  have hh := h₀.policy
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hh.adm.sig.aemeasurable).mpr inferInstance
  have hi := actual p hh.adm.sig u (-H y) (-y)
  have hr := integrate_region h₀.scale h₀.cut y
  have hn : 0 ≤ ∫ x, cost T u (-H y) (-y) x ∂p.source := by
    have he := mul_nonneg hr.2 (Real.exp_pos (-y^2/2)).le
    rw [←integral_mul_const] at he
    refine he.trans (integral_mono_ae (hr.1.mul_const _) hi.1 ?_)
    filter_upwards [h₀.weighted y] with x hx
    rw [cost,factor (T x) u (-y)]
    simp only [sub_neg_eq_add,neg_sq,
      show likelihood (u-T x) (-y) = likelihood (T x-u) y by
        unfold likelihood;congr 1;ring]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  rw [hi.2,sub_nonneg,sub_neg_eq_add,sub_neg_eq_add] at hn
  rw [hh.fit,sub_le_iff_le_add,add_comm (H y) u,post,div_le_iff₀ (Zpos _ _)]
  exact hn

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftDerivatives -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open Local.Low
variable {h : ℝ → ℝ} {B : ℝ}

def shift (h : ℝ → ℝ) (u d z : ℝ) := h (u+d+z)-u
def form (cv : Bool) (d z w : ℝ) := slope cv d z*w-quad cv z*w^2/2

theorem derivative_turn (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (v : ℝ) : deriv (R (turn h v 1)) 0 = deriv (R h) v := by
  have he := ((risk_derivative hc hb hg (v+0)).differentiableAt.hasDerivAt).comp
    (x:=(0:ℝ)) ((hasDerivAt_id' (0:ℝ)).const_add v)
  rw [show R (turn h v 1) = R h ∘ (fun x => v+x) by
    ext x;rw [turn_risk hc (by norm_num)];simp]
  simpa using he.deriv

theorem first_formula (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => form false d z (shift h u d z)) (d - deriv (R h) (u+d)/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := turn_growth hc hb hg (show |(1:ℝ)|=1 by norm_num) (u+d)
  have he := avg_score h₁ h₂ h₃
  rw [derivative_turn hc hb hg] at he
  have hm : Avg (fun z => z) 0 := Remote.centered_noise
  refine (((avg_const d).plus (hm.scale (d^2/2))).minus (he.scale (1/2))).congr
    (fun z => ?_) (by ring)
  simp only [form,slope,quad,Bool.false_eq_true,if_false,shift,Local.Low.score,turn,one_mul]
  ring

theorem second_formula (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => form true d z (shift h u d z)) (1 - deriv (deriv (R h)) (u+d)/2) := by
  obtain ⟨hi,he⟩ := Central.second_formula hc hb hg (u+d)
  have ha : Avg (fun z => Central.second h (u+d) (u+d+z)) (deriv (deriv (R h)) (u+d)) :=
    ⟨hi,he.deriv.symm⟩
  have hm : Avg (fun z => z) 0 := Remote.centered_noise
  have hv : Avg (fun z => z^2) 1 := unit_second
  have hw := ((avg_const 1).plus (hm.scale (2*d))).plus
    ((hv.minus (avg_const 1)).scale (d^2/2))
  refine (hw.minus (ha.scale (1/2))).congr (fun z => ?_) (by ring)
  simp only [form,slope,quad,if_true,shift,Central.second,add_sub_cancel_left]
  ring

theorem shifted_budget (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => (shift h u d z)^2 * Real.exp (-(z*d+d^2/2))) (R h u) := by
  let f := fun z => (shift h u d z)^2
  have hm : Avg (fun z => f (-d+z)) (R h u) := by
    have he : Avg (fun z => (u-h (u+z))^2) (R h u) :=
      ⟨R_integrable hc hb hg u,rfl⟩
    exact he.congr (fun z => by unfold f shift; rw [show u+d+(-d+z)=u+z by ring];ring) rfl
  refine (Avg.tilt (f:=f) (by unfold f shift;fun_prop) hm).congr (fun z => ?_) rfl
  unfold f Local.Low.likelihood
  rw [show -d*z-(-d)^2/2=-(z*d+d^2/2) by ring]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftBudget -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open TableBound Local.Low

theorem small_tail : 10*bell 5 < 0.0001 := by
  have hh := down 25000000
  rw [show ((25000000:ℤ):ℝ)/2000000 = 5^2/2 by norm_num] at hh
  have hq : 100000 < ex (e 25000000) := by
    have he : 100000000000000000000 < e 25000000 := by decide +kernel
    have hp := (Int.cast_lt (R:=ℝ)).mpr he
    push_cast at hp
    unfold ex
    linarith only [hp]
  unfold bell gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
  rw [←mul_assoc,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [normal_high,hh,hq]

theorem tail_integral {f : ℝ → ℝ} (hi : Integrable f noise)
    (hf : ∀ x, 5 ≤ |x| → f x ≤ x^2-1) :
    (∫ x, f x ∂noise) ≤ (∫ x in Ioc (-5) 5, f x ∂noise)+0.0001 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hn : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  have hs : (Ioc (-5:ℝ) 5)ᶜ = Iic (-5) ∪ Ioi 5 := by
    ext x;simp only [mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi];constructor
    · intro h;by_cases h₁ : -5 < x
      · exact Or.inr (lt_of_not_ge (fun h₂ => h ⟨h₁,h₂⟩))
      · exact Or.inl (le_of_not_gt h₁)
    · rintro (h|h) ⟨h₁,h₂⟩ <;> linarith
  have hd : Disjoint (Iic (-5:ℝ)) (Ioi 5) := by
    rw [disjoint_left]; intro x hx hy
    linarith only [show x ≤ -5 from hx,show 5 < x from hy]
  rw [←integral_add_compl measurableSet_Ioc hi]
  apply add_le_add le_rfl
  apply le_trans (b:=∫ x in (Ioc (-5:ℝ) 5)ᶜ, x^2-1 ∂noise)
  · refine integral_mono_ae hi.integrableOn hn.integrableOn ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.compl)] with x hx
    rw [hs] at hx
    rcases hx with he|he
    · exact hf x (by linarith only [show x ≤ -5 from he,neg_le_abs x])
    · exact hf x (by linarith only [show 5 < x from he,le_abs_self x])
  · have he := Resolution.centered_left (-5) 0
    simp only [Resolution.centered,zero_mul,sub_zero,zero_sub,neg_neg,bell_neg] at he
    rw [hs,setIntegral_union hd measurableSet_Ioi hn.integrableOn hn.integrableOn,
      integral_Iic_eq_integral_Iio,←integral_Ici_eq_integral_Ioi,he,Resolution.tail_two]
    linarith only [small_tail]

theorem middle_integral (cv : Bool) (t d : ℝ) (m : ℝ → ℝ) :
    (∫ z in Ioc (-5:ℝ) 5, test cv t d m z ∂noise) =
      ∫ z in (-5:ℝ)..5, charge cv t d z (m z) := by
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with z
  simp only [charge,test,smul_eq_mul,indicator]
  split <;> simp

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftLive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open Local.Low
variable {p : Parameters} {T h : ℝ → ℝ} {r u d t : ℝ}

theorem Initial.continuous (h₀ : Initial p T h r u) : Continuous h := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h₀.policy.adm.sig.aemeasurable).mpr inferInstance
  rw [h₀.policy.fit];exact post_cont _

theorem Initial.envelope (h₀ : Initial p T h r u) (d z : ℝ) :
    Envelope (d+z) (shift h u d z) := by
  rw [shift,add_assoc]
  exact Lift.envelope (h₀.majorized _)

theorem Initial.penalized (h₀ : Initial p T h r u)
    (cv : Bool) (t : ℝ) {w : ℝ}
    (he : Avg (fun z => form cv d z (shift h u d z)) w) :
    Avg (test cv t d (shift h u d)) (w-t/2*R h u) := by
  have hh := shifted_budget h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  refine (he.minus (hh.scale (t/2))).congr (fun z => ?_) rfl
  unfold form test boosted
  ring

theorem Initial.curvature (h₀ : Initial p T h r u) (hd : d ∈ Icc (0:ℝ) 0.5) :
    0.13413 < deriv (deriv (R h)) (u+d)/2 := by
  have h₁ := second_formula h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  obtain ⟨hi,he⟩ := h₀.penalized true 2.8 h₁
  have h₂ := tail_integral hi (fun z hz => curvature_tail hd hz _)
  rw [he,middle_integral] at h₂
  have hc := h₀.continuous
  have h₃ := checkConvex hd (by unfold shift;fun_prop) (h₀.envelope d)
  linarith only [h₂,h₃,h₀.trace]

theorem Initial.derivative (h₀ : Initial p T h r u) (hd : d ∈ Icc (0.5:ℝ) 1) :
    0.04*(9.65-3.25-d)+0.0504 < deriv (R h) (u+d)/2 := by
  have h₁ := first_formula h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  obtain ⟨hi,he⟩ := h₀.penalized false 0.85 h₁
  have h₂ := tail_integral hi (fun z hz => slope_tail hd hz _)
  rw [he,middle_integral] at h₂
  have hc := h₀.continuous
  have h₃ := checkSlope hd (by unfold shift;fun_prop) (h₀.envelope d)
  linarith only [h₂,h₃,h₀.trace]

theorem Initial.separated (h₀ : Initial p T h r u) (hd : d ∈ Icc (1:ℝ) 3.5) :
    0.22+0.04*d*(12.8-d)+0.0643 < R h (u+d) := by
  have hc := h₀.continuous
  have hi := R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv (u+d)
  have he := checkSeparation hd (by unfold shift;fun_prop) (h₀.envelope d)
  apply he.trans_le
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-5) 5) (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioc,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [weight,shift,smul_eq_mul,indicator]
  split <;> ring

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftAvoid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.force (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) :
    deriv (R h) (u+(v-u))/2 = 0.04*((x-r)-(u-r)-(v-u)) := by
  have hf := (risk_derivative h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ)
      h₀.policy.recv v).differentiableAt
  have hh := stationary hv hf.hasDerivAt
  rw [hk] at hh
  rw [add_sub_cancel]
  linarith only [hh]

theorem Initial.competes (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) :
    R h v < 0.22+0.04*(v-u)*(2*((x-r)-(u-r))-(v-u)) := by
  have he := hv u
  rw [row,row,hk] at he
  linarith only [h₀.trace,he]

theorem Initial.avoid (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v) :
    v-u < 0.5 ∨ 3.5 < v-u := by
  have hs : x-r ≤ 9.65 := by linarith only [hx,h₀.cut]
  by_contra! he
  rcases le_total (v-u) 1 with hl|hl
  · linarith only [hs,hD,h₀.derivative (d:=v-u) ⟨he.1,hl⟩,h₀.force hk hv]
  · have hh := h₀.separated (d:=v-u) ⟨hl,he.2⟩
    rw [add_sub_cancel] at hh
    linarith only [hh,h₀.competes hk hv,
      mul_le_mul_of_nonneg_left (sub_le_sub hs hD) (by linarith only [hl] : 0 ≤ v-u)]

theorem Initial.past (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) (hd : 3.5 ≤ v-u) : u < x := by
  by_contra! hh
  linarith only [h₀.competes hk hv,R_nn h v,mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hd] : 0 ≤ v-u) (sub_nonpos.mpr hh),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.5) hd 2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterExcessIdentity_M -/
@[expose] public section

/-! ### V14OuterExcessIdentity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {T h : ℝ → ℝ} {a z x : ℝ}

def extra (p : Parameters) (h : ℝ → ℝ) (a x : ℝ) :=
  row (p.k^2) (R h) x a - minimum (p.k^2) (R h) x

theorem bracket (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (_hz : z ≤ x) (a : ℝ) :
    extra p h a x - extra p h a z ∈
      Icc (0.08*(x-z)*(T z-a)) (0.08*(x-z)*(T x-a)) := by
  have h₁ := ht.opt x (T z)
  have h₂ := ht.opt z (T x)
  rw [extra,extra,minimum_achieved (ht.opt x),minimum_achieved (ht.opt z)]
  unfold row at *
  rw [hk] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem bracket_integral (ht : Remote.Policy p T h) (hz : z ≤ x) (a : ℝ) :
    0.08*(∫ b in z..x, T b-a) ∈
      Icc (0.08*(x-z)*(T z-a)) (0.08*(x-z)*(T x-a)) := by
  have hm := mono_choice p.Kpos ht.opt
  have hi : IntervalIntegrable (fun b => T b-a) volume z x :=
    hm.intervalIntegrable.sub intervalIntegrable_const
  have hl : (∫ _ in z..x, T z-a) ≤ ∫ b in z..x, T b-a :=
    intervalIntegral.integral_mono_on hz intervalIntegrable_const hi
      (fun b hb => sub_le_sub_right (hm hb.1) _)
  have hu : (∫ b in z..x, T b-a) ≤ ∫ _ in z..x, T x-a :=
    intervalIntegral.integral_mono_on hz hi intervalIntegrable_const
      (fun b hb => sub_le_sub_right (hm hb.2) _)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor <;> linarith only [hl,hu]

theorem refinement (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hz : z ≤ x)
    (a : ℝ) (n : ℕ) :
    2^n*|extra p h a x - extra p h a z - 0.08*(∫ b in z..x, T b-a)| ≤
      0.08*(x-z)*(T x-T z) := by
  have hm := mono_choice p.Kpos ht.opt
  induction n generalizing z x with
  | zero =>
    have hh := bracket ht hk hz a
    have hi := bracket_integral ht hz a
    rw [pow_zero,one_mul,abs_le]
    constructor <;> linarith only [hh.1,hh.2,hi.1,hi.2]
  | succ n ih =>
    let m := (z+x)/2
    have hl := ih (show z ≤ m by unfold m;linarith)
    have hu := ih (show m ≤ x by unfold m;linarith)
    have hi (s t : ℝ) : IntervalIntegrable (fun b => T b-a) volume s t :=
      hm.intervalIntegrable.sub intervalIntegrable_const
    rw [←intervalIntegral.integral_add_adjacent_intervals (hi z m) (hi m x),
      mul_add,show extra p h a x - extra p h a z =
        (extra p h a m - extra p h a z)+(extra p h a x - extra p h a m) by ring,
      add_sub_add_comm,pow_succ,mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) (by norm_num)) ?_
    unfold m at *
    linarith only [hl,hu]

theorem extra_integral (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hz : z ≤ x)
    (ha : Opt (p.k^2) (R h) z a) :
    extra p h a x = 0.08*(∫ b in z..x, T b-a) := by
  have he : extra p h a z = 0 := by rw [extra,minimum_achieved (T:=fun _ => a) ha,sub_self]
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hh⟩ := pow_unbounded_of_one_lt
    (0.08*(x-z)*(T x-T z)/|extra p h a x-0.08*(∫ b in z..x, T b-a)|)
    (by norm_num : (1:ℝ) < 2)
  have hi := refinement ht hk hz a n
  rw [he,sub_zero] at hi
  exact not_le_of_gt ((div_lt_iff₀ hp).mp hh) hi
end Debit

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterHalfMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters
variable {p : Parameters} {c x d r : ℝ} {T f : ℝ → ℝ}

theorem block_floor : (0.000225:ℝ) < Real.exp (-8.375) := by
  have he : 225000000000 < Gap.Lift.e (-16750000) := by decide +kernel
  have hh := (Int.cast_lt (R:=ℝ)).mpr he
  push_cast at hh
  rw [show (-8.375:ℝ) = ((-16750000:ℤ):ℝ)/2000000 by norm_num]
  refine lt_of_lt_of_le ?_ (Gap.Lift.down _)
  unfold Gap.Lift.ex
  linarith only [hh]

theorem density_floor (hp : p.σ = 5) (hx : |x| ≤ 40.9) : 1.6e-16 ≤ dens p x := by
  have ha : 0.066 ≤ (Real.sqrt (2*Real.pi*(5:ℝ)^2))⁻¹ := by
    have hh : Real.sqrt (2*Real.pi*(5:ℝ)^2) ≤ 15 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩
    rw [←one_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.066)).trans (by norm_num)
  have hb := pow_le_pow_left₀ (by norm_num) block_floor.le 4
  rw [←Real.exp_nat_mul] at hb
  push_cast at hb
  have he : 4*(-8.375) ≤ -(x^2)/(2*(5:ℝ)^2) := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]
  unfold dens gaussianPDFReal
  simp only [NNReal.coe_mk,hp,sub_zero]
  exact le_trans (by norm_num : (1.6e-16:ℝ) ≤ 0.066*0.000225^4)
    (mul_le_mul ha (hb.trans (Real.exp_le_exp.mpr he)) (by norm_num) (by positivity))

theorem half_mass (hp : p.σ = 5) (hc : c ∈ Icc (40.34:ℝ) 40.40) :
    8e-17 ≤ p.source.real (Ioc c (c+0.5)) := by
  have ht : c ≤ c+0.5 := by linarith
  have he := integrate_density p (fun _ => 1) ht
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at he
  rw [he]
  have hh : (∫ x in c..c+0.5, (1.6e-16:ℝ)) ≤ ∫ x in c..c+0.5, dens p x :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((continuous_dens hp).intervalIntegrable _ _) (fun x hx => density_floor hp
        (abs_le.mpr ⟨by linarith only [hx.1,hc.1],by linarith only [hx.2,hc.2]⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  linarith only [hh]

theorem discrepancy (hp : p.σ = 5) (hc : c ∈ Icc (40.34:ℝ) 40.40) (hr : c+0.5 ≤ r)
    (hd : 0 ≤ d) (hi : IntegrableOn (fun x => (T x-f x)^2) (Ioc c r) p.source)
    (he : (∫ x in Ioc c r, (T x-f x)^2 ∂p.source) < 8e-17*d^2) :
    ∃ x ∈ Ioc c (c+0.5), |T x-f x| < d := by
  by_contra! hn
  have hs : Ioc c (c+0.5) ⊆ Ioc c r := Ioc_subset_Ioc le_rfl hr
  apply not_le_of_gt he
  refine le_trans (mul_le_mul_of_nonneg_right (half_mass hp hc) (sq_nonneg d)) ?_
  rw [←smul_eq_mul,←setIntegral_const]
  apply le_trans _ (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs))
  refine integral_mono_ae (integrable_const _) (hi.mono_set hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (pow_le_pow_left₀ hd (hn x hx) 2).trans_eq (sq_abs _)
end Debit

end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V14OuterExcessBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Gap
variable {p : Parameters} {T h : ℝ → ℝ} {c u z x d a : ℝ}

theorem excess_step (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (x a : ℝ) :
    T x-a ≤ x-a+Real.sqrt ((x-a)^2+R h a/0.04) := by
  have he := ht.opt x a
  rw [row,row,hk] at he
  have hh : (T x-x)^2 ≤ (x-a)^2+R h a/0.04 := by
    rw [show R h a/0.04 = 25*R h a by ring]
    linarith only [he,R_nn h (T x)]
  linarith only [Real.le_sqrt_of_sq_le hh]

theorem at_stop (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5) :
    let w := Trace.leftSignal T z
    Opt (p.k^2) (R h) z w ∧ w-u ∈ Ico (0:ℝ) 0.5 ∧
    R h w ≤ 0.22+0.04*max (z-u) 0 := by
  intro w
  have hh := R_cont h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv
  obtain ⟨ha,hb⟩ := least_trace p.Kpos hh h₀.policy.opt z
  change Opt _ _ _ w at ha
  have hg := sub_nonneg.mpr (ordered p.Kpos hc h₀.first ha)
  have hi : w-u < 0.5 := (sub_le_sub_right (hb _ (h₀.policy.opt z)) u).trans_lt hz
  refine ⟨ha,⟨hg,hi⟩,?_⟩
  have hn := (mul_le_mul_of_nonneg_left (le_max_left (z-u) 0) hg).trans
    (mul_le_mul_of_nonneg_right hi.le (le_max_right _ _))
  linarith only [hn,h₀.competes hk ha,sq_nonneg (w-u)]

theorem limited (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04)
    (ha : u ≤ a) (hr : R h a ≤ 0.22+0.04*max (z-u) 0)
    (hv : x ≤ 49.4)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    T x-a ≤ d := by
  have he := ht.opt x a
  rw [row,row,hk] at he
  by_contra! hn
  rcases hs with ⟨rfl,hu,rfl⟩|⟨rfl,hu,rfl⟩
  · have hh : max (47-u) 0 ≤ 3.82 := max_le (by linarith) (by norm_num)
    have hv' : x-a ≤ 6.22 := by linarith
    have hi := mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ T x-a)
    linarith only [hr,hh,he,R_nn h (T x),hi,sq_nonneg (T x-a-13.6),hn]
  have hh : max (48.5-u) 0 ≤ 4.1 := max_le (by linarith) (by norm_num)
  have hv' : x-a ≤ 5 := by linarith
  have hi := mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ T x-a)
  linarith only [hr,hh,he,R_nn h (T x),hi,sq_nonneg (T x-a-11.2),hn]

theorem loss_bound (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5) (hx : x ∈ Icc z 49.4)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    extra p h (Trace.leftSignal T z) x ≤ 0.08*d*(x-z) := by
  obtain ⟨ha,hw,hr⟩ := at_stop h₀ hk hc hz
  have hh := (bracket h₀.policy hk hx.1 (Trace.leftSignal T z)).2
  have he : extra p h (Trace.leftSignal T z) z = 0 := by
    rw [extra,minimum_achieved (T:=fun _ => Trace.leftSignal T z) ha,sub_self]
  have hi := limited h₀.policy hk (sub_nonneg.mp hw.1) hr hx.2 hs
  linarith only [he,hh,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hx.1)]
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterExcessDebit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Gap Central Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {c u z x d : ℝ}

def charge (p : Parameters) (z d : ℝ) :=
  let b := (49.4-z)*z/25
  0.08*d*dens p z*(25/z)^2*(1-(1+b)*Real.exp (-b))

theorem source_debit (hp : p.σ = 5) (hz : 0 < z) (hz' : z ≤ 49.4) (hd : 0 ≤ d) :
    (∫ x in Ioc z 49.4, 0.08*d*(x-z) ∂p.source) ≤ charge p z d := by
  let F := fun x => -(0.08*d*dens p z)*(25/z)^2*(1+(x-z)*z/25)*Real.exp (-((x-z)*z/25))
  let f := fun x => 0.08*d*(x-z)*(Real.exp (-((x-z)*z/25))*dens p z)
  have hh (x : ℝ) : HasDerivAt F (f x) x := by
    have h := (((hasDerivAt_id' x).sub_const z).mul_const z).div_const 25
    refine HasDerivAt.congr_deriv ((((h.const_add 1).const_mul (-(0.08*d*dens p z)*(25/z)^2)).fun_mul h.fun_neg.exp)) (Eq.symm ?_)
    unfold f
    field_simp
    ring
  have hi : IntervalIntegrable f volume z 49.4 := Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  rw [integrate_density p _ hz']
  refine le_trans (b:=∫ x in z..49.4, f x)
    (intervalIntegral.integral_mono_on hz' (Continuous.intervalIntegrable
      (by have := continuous_dens hp;fun_prop) _ _) hi ?_) ?_
  · intro x hx
    have hx' : 0 ≤ x-z := sub_nonneg.mpr hx.1
    unfold f
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := dens_change hp z (x-z)
    rw [add_sub_cancel] at he
    rw [he]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (gaussianPDFReal_nonneg ..)
    linarith only [sq_nonneg (x-z)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x) hi]
  unfold F charge
  simp only [sub_self,zero_mul,zero_div,neg_zero,Real.exp_zero,mul_one,add_zero]
  exact le_of_eq (by ring)

theorem integrated_loss (h₀ : Gap.Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    (∫ x in Ioc z 49.4, extra p h (Trace.leftSignal T z) x ∂p.source) ≤ charge p z d := by
  have ht : 0 < z ∧ z ≤ 49.4 ∧ 0 ≤ d := by
    rcases hs with h|h <;> exact ⟨by linarith only [h.1],by linarith only [h.1],by linarith only [h.2.2]⟩
  refine le_trans ?_ (source_debit h₀.scale ht.1 ht.2.1 ht.2.2)
  refine integral_mono_of_nonneg (.of_forall fun x => ?_)
    ((show Continuous (fun x => 0.08*d*(x-z)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  · rw [extra,minimum_achieved (h₀.policy.opt x)]
    exact sub_nonneg.mpr (h₀.policy.opt _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact loss_bound h₀ hk hc hz (Ioc_subset_Icc_self hx) hs
end Debit

end Wits.Gaussian.V14.Outer
end
end
