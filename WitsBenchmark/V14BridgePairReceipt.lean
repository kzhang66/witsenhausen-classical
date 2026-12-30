/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.Benchmark
public import Wits.CanonicalPoints
public import Wits.Compactness
public import Wits.I94
public import Wits.Moments
public import Wits.Packets
public import Wits.RemoteLog
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeSplitTotals
public import WitsBenchmark.V14BridgeMatrixMirror_M
public import Wits.Central
public import Wits.GainMass
public import Wits.SharpContact
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast


public import Wits.CanonicalPoints
public import Wits.Central
public import Wits.GainMass
public import Wits.RemoteLog
public import Wits.SharpContact








/- Source module: V14BridgeMatrixSpread -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal

def spread (v h y : ℝ) :=
  φ (v+h) y - (1+h*(y-v)-h^2/2)*φ v y

theorem spread_pos (v h y : ℝ) : 0 ≤ spread v h y := by
  have hs : φ (v+h) y = Real.exp (h*(y-v)-h^2/2)*φ v y := by
    simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [spread,sub_nonneg,hs]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (h*(y-v)-h^2/2)])
    (phi_pos ..).le

theorem one_gain (v : ℝ) : Integrable (φ v) ∧ (∫ y, φ v y) = 1 := by
  have he := Transfer.shift v (measurable_const (a:=(1:ℝ)))
  have hi := (Transfer.shift_iff v (measurable_const (a:=(1:ℝ)))).mp (integrable_const _)
  simpa [φ] using And.intro hi he.symm

def envelope (v y : ℝ) := (1+(y-v)^2)/2*φ v y

theorem average (v : ℝ) :
    Integrable (envelope v) ∧ (∫ y, envelope v y) = 1 := by
  have hg : Measurable (fun y : ℝ => (1+(y-v)^2)/2) := by fun_prop
  have hi := (Transfer.shift_iff v hg).mp (by
    simp only [add_sub_cancel_left]
    exact ((integrable_const _).add unit_second.1).div_const _)
  refine ⟨hi,?_⟩
  unfold envelope φ
  rw [←Transfer.shift v hg]
  simp only [add_sub_cancel_left]
  have hb : Integrable (fun z : ℝ => z^2) noise ∧ (∫ z : ℝ, z^2 ∂noise) = 1 := unit_second
  rw [integral_div,integral_add (integrable_const _) hb.1,hb.2]
  norm_num

theorem moving_mean (v h : ℝ) :
    Integrable (spread v h) ∧ (∫ y, spread v h y) = h^2/2 := by
  have hg : Measurable (fun y : ℝ => 1+h*(y-v)-h^2/2) := by fun_prop
  have hi := (Transfer.shift_iff v hg).mp (by
    simp only [add_sub_cancel_left]
    exact ((integrable_const _).add (Remote.centered_noise.1.const_mul h)).sub (integrable_const _))
  refine ⟨(one_gain _).1.sub hi,?_⟩
  change Integrable (fun y => (1+h*(y-v)-h^2/2)*φ v y) at hi
  unfold spread
  rw [integral_sub (one_gain _).1 hi,(one_gain _).2]
  unfold φ
  rw [←Transfer.shift v hg]
  simp only [add_sub_cancel_left]
  have h₀ : Integrable (fun z : ℝ => 1+h*z) noise := (integrable_const _).add (Remote.centered_noise.1.const_mul h)
  rw [integral_sub h₀ (integrable_const _),
    integral_add (integrable_const _) (Remote.centered_noise.1.const_mul h),
    integral_const_mul,Remote.centered_noise.2]
  simp
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixShift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {g l v w M h y : ℝ}
def changeLimit (v h y : ℝ) :=
  |h| * envelope v y + (spread v h y + h^2/2 * φ v y)
def remainder (M v h y : ℝ) :=
  M^2 * spread v h y + 2*M*|h| *changeLimit v h y + h^2*φ (v+h) y

theorem envelope_abs (v y : ℝ) : |y-v| * φ v y ≤ envelope v y := by
  apply mul_le_mul_of_nonneg_right _ (phi_pos v y).le
  nlinarith only [sq_nonneg (|y-v|-1),sq_abs (y-v)]

theorem change_bound (v h y : ℝ) :
    |φ (v+h) y - φ v y| ≤ changeLimit v h y := by
  have he : φ (v+h) y - φ v y =
      h*((y-v)*φ v y) + (spread v h y - h^2/2 * φ v y) := by unfold spread;ring
  rw [he]
  apply (abs_add_le _ _).trans
  unfold changeLimit
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_mul,abs_of_pos (phi_pos v y)]
    exact mul_le_mul_of_nonneg_left (envelope_abs v y) (abs_nonneg _)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (spread_pos v h y),
    abs_of_nonneg (mul_nonneg (by positivity) (phi_pos v y).le)])

theorem remainder_pos (Mnon : 0 ≤ M) (v h y : ℝ) : 0 ≤ remainder M v h y :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (spread_pos ..))
    (mul_nonneg (by positivity) ((abs_nonneg _).trans (change_bound ..))))
      (mul_nonneg (sq_nonneg _) (phi_pos ..).le)

theorem remainder_mass (M v h : ℝ) :
    Integrable (remainder M v h) ∧
    (∫ y, remainder M v h y) = h^2*(1+M^2/2+2*M*(1+|h|)) := by
  have ha := (moving_mean v h).1
  have hb := (average v).1
  have hc := (one_gain v).1
  have hd := (one_gain (v+h)).1
  have hm : Integrable (changeLimit v h) :=
    (hb.const_mul _).add (ha.add (hc.const_mul _))
  have he : (∫ y, changeLimit v h y) = |h|+h^2 := by
    unfold changeLimit
    have hy : Integrable (fun y => spread v h y+h^2/2*φ v y) := ha.add (hc.const_mul _)
    rw [integral_add (hb.const_mul _) hy,integral_const_mul,
      integral_add ha (hc.const_mul _),integral_const_mul,(average _).2,(moving_mean _ _).2,(one_gain _).2]
    ring
  refine ⟨((ha.const_mul _).add (hm.const_mul _)).add (hd.const_mul _),?_⟩
  unfold remainder
  have hi : Integrable (fun y => M^2*spread v h y+2*M*|h| *changeLimit v h y) := (ha.const_mul _).add (hm.const_mul _)
  rw [integral_add hi (hd.const_mul _),
    integral_add (ha.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,(moving_mean _ _).2,he,(one_gain _).2]
  linear_combination (2*M)*(sq_abs h)
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixHinge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {g l v w M h y : ℝ}

def pointSlope (g l v b y : ℝ) :=
  tangent (φ v y) g l * ((y-v)*φ v y) * (max 0 (v-b))^2 +
    2 * rate (φ v y) g l * max 0 (v-b)

theorem point_upper {b : ℝ} (hg : 0 < g) (hl : 0 ≤ l)
    (hm : max 0 (v-b) ≤ M) (h y : ℝ) :
    rate (φ (v+h) y) g l * (max 0 (v+h-b))^2 ≤
      rate (φ v y) g l * (max 0 (v-b))^2 + h*pointSlope g l v b y + remainder M v h y := by
  let d := max 0 (v-b)
  let p := φ v y
  let q := φ (v+h) y
  let a := rate p g l
  let c := rate q g l
  let r := tangent p g l
  have hd : 0 ≤ d := le_max_left _ _
  have hp : 0 < p := phi_pos _ _
  have hq : 0 < q := phi_pos _ _
  obtain ⟨_,_,hr,hs,he,ht⟩ := fraction hp hq hg hl
  obtain ⟨hc,hc',_⟩ := fraction hq hp hg hl
  have hu : c-a ≤ r*(h*((y-v)*p)) + spread v h y := by
    apply ht.trans
    have h₁ := mul_nonneg hr (mul_nonneg (sq_nonneg h) hp.le)
    have h₂ := mul_le_of_le_one_left (spread_pos v h y) hs
    change r * (q-p) ≤ _
    change r ≤ 1 at hs
    change r * spread v h y ≤ _ at h₂
    unfold spread at h₂ ⊢
    dsimp [p,q] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hm 2) (spread_pos v h y)
  have h₃ : 2*(c-a)*d*h ≤ 2*M*|h| *changeLimit v h y := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₃ : |c-a| ≤ changeLimit v h y := he.trans (change_bound ..)
    have h₄ := mul_le_mul h₃ hm hd ((abs_nonneg _).trans h₃)
    linarith only [mul_le_mul_of_nonneg_right h₄ (abs_nonneg h)]
  have h₄ : c*h^2 ≤ q*h^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg h)
  have h₅ : c*(max 0 (v+h-b))^2 ≤ c*(d^2+2*d*h+h^2) := by
    rw [show v+h-b=v-b+h by ring]
    exact mul_le_mul_of_nonneg_left (hinge _ _) hc
  change c*(max 0 (v+h-b))^2 ≤ a*d^2+h*(r*((y-v)*p)*d^2+2*a*d)+
    (M^2*spread v h y+2*M*|h| *changeLimit v h y+h^2*q)
  linarith only [h₁,h₂,h₃,h₄,h₅]
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixTangent -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l : ℝ}
structure Allowed (w : Window) (v M : ℝ) : Prop where
  zone : MeasurableSet w.zone
  den : Measurable w.density
  mean : Measurable w.upper
  pos : ∀ y ∈ w.zone, 0 < w.density y
  span : ∀ y ∈ w.zone, max 0 (v-w.upper y) ≤ M
  size : 0 ≤ M

def slope (w : Window) (l v : ℝ) (y : ℝ) :=
  pointSlope (w.density y) l v (w.upper y) y

theorem slope_cap (hw : Allowed w v M) (hl : 0 ≤ l) {y : ℝ} (hy : y ∈ w.zone) :
    |slope w l v y| ≤ M^2 * envelope v y + 2*M*φ v y := by
  have hm := hw.span y hy
  have hd : 0 ≤ max 0 (v-w.upper y) := le_max_left _ _
  have hp := phi_pos v y
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := fraction hp hp (hw.pos y hy) hl
  have ha := (mul_le_of_le_one_left (mul_nonneg (abs_nonneg (y-v)) hp.le) h₄).trans
    (envelope_abs v y)
  have hb := mul_le_mul ha (pow_le_pow_left₀ hd hm 2) (sq_nonneg _)
    ((mul_nonneg (abs_nonneg _) hp.le).trans (envelope_abs v y))
  unfold slope pointSlope
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h₃,abs_of_pos hp,abs_of_nonneg (sq_nonneg (max 0 (v-w.upper y))),
        mul_comm (M^2)]
    exact hb
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₁) hd)]
  linarith only [mul_le_mul h₂ hm hd hp.le]

theorem smooth_integrals (hw : Allowed w v M) (hl : 0 ≤ l) :
    IntegrableOn (proxy true w.density w.upper l v) w.zone ∧
    IntegrableOn (slope w l v) w.zone := by
  have h₁ := hw.den
  have h₂ := hw.mean
  constructor
  · have hm : Measurable (proxy true w.density w.upper l v) := by
      unfold proxy signed φ gaussianPDFReal
      simp only [if_true]
      fun_prop
    apply ((one_gain v).1.mul_const (M^2)).integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hw.zone] with y hy
    obtain ⟨hh,hp,_⟩ := fraction (phi_pos v y) (phi_pos v y) (hw.pos y hy) hl
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ proxy true w.density w.upper l v y from
      mul_nonneg hh (sq_nonneg _))]
    exact mul_le_mul hp (pow_le_pow_left₀ (le_max_left _ _) (hw.span y hy) 2) (sq_nonneg _) (phi_pos ..).le
  have hm : Measurable (slope w l v) := by
    unfold slope pointSlope rate tangent φ gaussianPDFReal
    fun_prop
  apply (((average v).1.const_mul (M^2)).add ((one_gain v).1.const_mul (2*M))).integrableOn.mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hw.zone] with y hy
  rw [Real.norm_eq_abs]
  exact slope_cap hw hl hy
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixQuadratic_M -/
@[expose] public section

/-! ### V14BridgeMatrixQuadratic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l : ℝ}

def linear (w : Window) (l x v : ℝ) :=
  0.08 * (v-x) + ∫ y in w.zone, slope w l v y

def factor (M : ℝ) := (1.04:ℝ) + M^2/2 + 2*M*1.001

theorem swing (hw : Allowed w v M) (hl : 0 ≤ l) (x h : ℝ) (ha : |h| ≤ 0.001) :
    testPrice true w l x (v+h) ≤
      testPrice true w l x v + h * linear w l x v + h^2*factor M := by
  obtain ⟨hi,hs⟩ := smooth_integrals hw hl
  obtain ⟨hr,he⟩ := remainder_mass M v h
  have hn := remainder_pos hw.size v h
  have hc : IntegrableOn (fun y => proxy true w.density w.upper l v y + h*slope w l v y)
      w.zone := hi.add (hs.const_mul _)
  have hq : (∫ y in w.zone, proxy true w.density w.upper l (v+h) y) ≤
      ∫ y in w.zone, (proxy true w.density w.upper l v y + h*slope w l v y) +
        remainder M v h y := by
    refine integral_mono_of_nonneg ?_ (hc.add hr.integrableOn) ?_
    · filter_upwards [ae_restrict_mem hw.zone] with y hy
      have hp := phi_pos (v+h) y
      exact mul_nonneg (fraction hp hp (hw.pos y hy) hl).1 (sq_nonneg _)
    filter_upwards [ae_restrict_mem hw.zone] with y hy
    exact point_upper (hw.pos y hy) hl (hw.span y hy) h y
  rw [integral_add hc hr.integrableOn,integral_add hi (hs.const_mul _),integral_const_mul] at hq
  have hh := (setIntegral_le_integral (s:=w.zone) hr (.of_forall hn)).trans_eq he
  have h₀ : classical.k = 0.2 := by norm_num [classical]
  unfold testPrice linear factor
  rw [h₀]
  linarith only [hq,hh,mul_le_mul_of_nonneg_left ha (mul_nonneg hw.size (sq_nonneg h))]

def blend (t a b : ℝ) := (1-t)*a+t*b

theorem interpolate {a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a)
    (hb : b-a ≤ 0.001) (hw : Allowed w (blend t a b) M) (hl : 0 ≤ l) (x : ℝ) :
    blend t (testPrice true w l x a) (testPrice true w l x b) ≤
      testPrice true w l x (blend t a b) + (0.001^2/4)*factor M := by
  let v := blend t a b
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h₁ : |a-v| ≤ 0.001 := by
    rw [show a-v=-(t*(b-a)) by unfold v blend;ring,abs_neg,abs_of_nonneg (mul_nonneg ht.1 ha)]
    exact (mul_le_of_le_one_left ha ht.2).trans hb
  have h₂ : |b-v| ≤ 0.001 := by
    rw [show b-v=(1-t)*(b-a) by unfold v blend;ring,abs_of_nonneg (mul_nonneg ht' ha)]
    exact (mul_le_of_le_one_left ha (sub_le_self _ ht.1)).trans hb
  have H := hw.size
  have hf : 0 ≤ factor M := by unfold factor;positivity
  have hs := swing hw hl x (a-v) h₁
  have hu := swing hw hl x (b-v) h₂
  change testPrice true w l x (v+(a-v)) ≤ _ at hs
  change testPrice true w l x (v+(b-v)) ≤ _ at hu
  rw [add_sub_cancel] at hs hu
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hs ht')
    (mul_le_mul_of_nonneg_left hu ht.1)) ?_
  have hq : t*(1-t)*(b-a)^2 ≤ 0.001^2/4 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show t*(1-t) ≤ 1/4 by
      nlinarith only [sq_nonneg (t-1/2)]) (sq_nonneg (b-a)))
    linarith only [pow_le_pow_left₀ ha hb 2]
  unfold v blend
  linarith only [mul_le_mul_of_nonneg_right hq hf]
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixSpan -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal

theorem near_pos (y : ℝ) : 0 ≤ nearDensity y := by
  unfold nearDensity
  split
  · exact mul_nonneg (by norm_num) (phi_pos _ _).le
  exact le_rfl

theorem mean_low (i : Bool) (y : ℝ) : 35.96 ≤ upperMean (rates i) y := by
  obtain ⟨_,hm,hb,_,_,hh,hg⟩ := rates_ok i
  have hn : 0 < farUpper (rates i) y := mul_pos (mul_pos hb hm) (phi_pos _ _)
  unfold upperMean
  split
  · rw [le_sub_comm,div_le_iff₀ (add_pos_of_nonneg_of_pos (near_pos _) hn)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn.le) (sub_nonneg.mpr hh)
  split
  · exact hh
  exact hh.trans hg

theorem mass_meas : Measurable nearDensity := by
  unfold nearDensity
  apply Measurable.ite measurableSet_Iic
  · unfold φ gaussianPDFReal
    fun_prop
  exact measurable_const

theorem body_meas (a : Params) :
    Measurable (lowerDensity a) ∧ Measurable (upperMean a) := by
  have hn := mass_meas
  constructor
  · unfold lowerDensity φ gaussianPDFReal
    fun_prop
  unfold upperMean
  apply Measurable.ite measurableSet_Iio
  · unfold farUpper φ gaussianPDFReal
    fun_prop
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem low_allowed (i : Bool) {v : ℝ} (hv : v ≤ 49.5) :
    Allowed (lowWindow i) v 13.54 := by
  obtain ⟨hp,hb⟩ := body_meas (rates i)
  refine ⟨measurableSet_Icc,hp,hb,?_,?_,by norm_num⟩
  · intro y _
    exact add_pos_of_pos_of_nonneg (mul_pos (rates_ok i).1
      (lt_min (phi_pos _ _) (phi_pos _ _))) (near_pos _)
  intro y _
  refine max_le (by norm_num) ?_
  change v - upperMean (rates i) y ≤ _
  linarith only [hv,mean_low i y]

theorem high_allowed (i : Bool) {v : ℝ} (hv : v ≤ 59) :
    Allowed (highWindow i) v 14.388 := by
  refine ⟨measurableSet_Icc,?_,measurable_const,fun y _ =>
    mul_pos (rates_ok i).1 (phi_pos _ _),?_,by norm_num⟩
  · simp only [highWindow,φ,gaussianPDFReal]
    fun_prop
  intro y _
  refine max_le (by norm_num) ?_
  change v - (rates i).G ≤ _
  have hh : 44.612 ≤ (rates i).G := by cases i <;> norm_num [rates]
  linarith only [hv,hh]
end Signal
end Wits.Gaussian.V14.RayProof
end
end
end

/- Source module: V14BridgeMatrixInterpolation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l a b t : ℝ}
theorem between (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) :
    blend t a b ≤ b := by
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) ha]

theorem low_interpolation (i : Bool) (x : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) (hb : b-a ≤ 0.001) (hu : b ≤ 49.5) :
    blend t (testPrice true (lowWindow i) l x a) (testPrice true (lowWindow i) l x b) ≤
      testPrice true (lowWindow i) l x (blend t a b) + 0.00002995322 := by
  have h := interpolate ht ha hb (low_allowed i ((between ht ha).trans hu)) hl x
  rwa [show (0.001:ℝ)^2/4*factor 13.54 = 0.00002995322 by norm_num [factor]] at h

theorem high_interpolation (i : Bool) (x : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) (hb : b-a ≤ 0.001) (hu : b ≤ 59) :
    blend t (testPrice true (highWindow i) l x a) (testPrice true (highWindow i) l x b) ≤
      testPrice true (highWindow i) l x (blend t a b) + 0.000033338012 := by
  have h := interpolate ht ha hb (high_allowed i ((between ht ha).trans hu)) hl x
  rwa [show (0.001:ℝ)^2/4*factor 14.388 = 0.000033338012 by norm_num [factor]] at h

def node (a : ℝ) (n : ℕ) := a + n * (0.001:ℝ)

/-- A cell can end at the upper endpoint. Its coefficient t may equal one. -/
theorem locate {n : ℕ} (hn : 0 < n) (hv : v ∈ Icc a (node a n)) :
    ∃ k : ℕ, k < n ∧ ∃ t ∈ Icc (0:ℝ) 1, v = blend t (node a k) (node a (k+1)) := by
  let r := 1000*(v-a)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (sub_nonneg.mpr hv.1)
  have hr' : r ≤ n := by unfold r;linarith only [show v ≤ a+n*(0.001:ℝ) from hv.2]
  let k := min ⌊r⌋₊ (n-1)
  have hk : k < n := by unfold k;omega
  have hx : (k:ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hr)
  have hy : r ≤ (k:ℝ)+1 := by
    by_cases hp : ⌊r⌋₊ ≤ n-1
    · rw [show k = ⌊r⌋₊ from min_eq_left hp]
      exact (Nat.lt_floor_add_one _).le
    have he : n = k+1 := by unfold k;omega
    exact hr'.trans_eq (by exact_mod_cast he)
  refine ⟨k,hk,r-k,⟨sub_nonneg.mpr hx,by linarith only [hy]⟩,?_⟩
  simp only [blend,node,Nat.cast_add,Nat.cast_one,r]
  ring

theorem endpoints {F : ℝ → ℝ} {n : ℕ} {d m : ℝ} (hn : 0 < n)
    (hv : v ∈ Icc a (node a n))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ u w, 0 ≤ w-u → w-u ≤ 0.001 → w ≤ node a n →
      blend t (F u) (F w) ≤ F (blend t u w) + d)
    (he : ∀ k ≤ n, m+d ≤ F (node a k)) : m ≤ F v := by
  obtain ⟨k,hk,t,ht,rfl⟩ := locate hn hv
  have hh : node a (k+1) - node a k = 0.001 := by simp [node]; ring
  have hu : node a (k+1) ≤ node a n :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num))
  have hm := hc t ht (node a k) (node a (k+1)) (by rw [hh];norm_num) hh.le hu
  unfold blend at hm ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left (he k hk.le) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (he (k+1) hk) ht.1]
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixSource -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
namespace Signal

abbrev Scores := ℕ → ℝ
def knot (k : ℕ) := (49.4:ℝ) + k * (0.025:ℝ)
def cell (x : ℝ) := min ⌊40*(x-49.4)⌋₊ 239
def part (x : ℝ) := 40*(x-49.4) - cell x
def affine (p : Scores) (x : ℝ) :=
  max 0 (blend (part x) (p (cell x)) (p (cell x+1)) - 0.00000625)

theorem source_cell {x : ℝ} (hx : x ∈ states true) :
    cell x < 240 ∧ part x ∈ Icc (0:ℝ) 1 ∧
    x = blend (part x) (knot (cell x)) (knot (cell x + 1)) := by
  change x ∈ Ioc (49.4:ℝ) 55.4 at hx
  let r := 40*(x-49.4)
  have hr : 0 ≤ r := by unfold r;linarith only [hx.1]
  have hu : r ≤ 240 := by unfold r;linarith only [hx.2]
  have hh : 0 ≤ r - (cell x:ℝ) :=
    sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hr))
  have hs : r - (cell x:ℝ) ≤ 1 := by
    by_cases h : ⌊r⌋₊ ≤ 239
    · rw [show cell x = ⌊r⌋₊ from min_eq_left h]
      linarith only [Nat.lt_floor_add_one r]
    rw [show cell x = 239 from min_eq_right (le_of_not_ge h)]
    norm_num;linarith only [hu]
  refine ⟨by unfold cell;omega,⟨hh,hs⟩,?_⟩
  simp only [part,knot,blend,Nat.cast_add,Nat.cast_one]
  ring

theorem interpolate_source {p : Scores} {w : Window} {l x v : ℝ}
    (hx : x ∈ states true) (hn : 0 ≤ testPrice true w l x v)
    (he : ∀ n ≤ 240, p n ≤ testPrice true w l (knot n) v) :
    affine p x ≤ testPrice true w l x v := by
  obtain ⟨hn',ht,heq⟩ := source_cell hx
  let t := part x
  let a := knot (cell x)
  let b := knot (cell x+1)
  have hd : b = a+0.025 := by simp only [b,a,knot,Nat.cast_add,Nat.cast_one];ring
  have hi : blend t (testPrice true w l a v) (testPrice true w l b v) =
      testPrice true w l x v + 0.04 * t * (1-t) * 0.025^2 := by
    have hk : classical.k = 0.2 := by norm_num [classical]
    have hc : x = (1-t)*a + t*b := heq
    rw [hd] at hc
    rw [hc,hd]
    unfold blend testPrice
    rw [hk]
    ring
  have hl := mul_le_mul_of_nonneg_left (he (cell x) hn'.le) (sub_nonneg.mpr ht.2)
  have hr := mul_le_mul_of_nonneg_left (he (cell x + 1) hn') ht.1
  unfold affine
  apply max_le hn
  unfold blend at hi ⊢
  unfold t a b at hi
  linarith only [hl,hr,hi,sq_nonneg (part x-1/2)]
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixEdges -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l m : ℝ}

theorem effort (h : MeasurableSet w.zone) (hw : ∀ y ∈ w.zone, 0 ≤ w.density y) (hl : 0 ≤ l)
    (x v : ℝ) : classical.k^2 * (v-x)^2 ≤ testPrice true w l x v := by
  apply le_add_of_nonneg_right
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem h] with y hy
    have hd := hw y hy
    have hp := phi_pos v y
    exact mul_nonneg (div_nonneg (mul_nonneg hp.le hd)
      (add_nonneg hd (mul_nonneg hl hp.le))) (sq_nonneg _)

def LowGrid (i : Bool) (l x m : ℝ) :=
  m ≤ classical.k^2*(44.49-x)^2 ∧
  ∀ k ≤ 5010, m + 0.000031 ≤ testPrice true (lowWindow i) l x (node 44.49 k)

def HighGrid (i : Bool) (l x m : ℝ) :=
  m + 0.000062 ≤ classical.k^2*(59-x)^2 ∧
  ∀ k < 9500, m + 0.000062 ≤ testPrice true (highWindow i) l x (node 49.5 k)

theorem low_grid {i : Bool} {x : ℝ} (hl : 0 ≤ l) (hx : 49.4 ≤ x)
    (h : LowGrid i l x m) (hv : v < 49.5) :
    m ≤ testPrice true (lowWindow i) l x v := by
  have hu : node 44.49 5010 = 49.5 := by norm_num [node]
  rcases le_or_gt 44.49 v with hs | hs
  · refine endpoints (F:=testPrice true (lowWindow i) l x) (d:=0.00002995322)
      (by decide : 0 < 5010) (a:=44.49) ⟨hs,hv.le.trans_eq hu.symm⟩ ?_ ?_
    · intro t ht b c hb hc h'
      exact low_interpolation i x hl ht hb hc (h'.trans_eq hu)
    intro k hk
    exact le_trans (by linarith : m + 0.00002995322 ≤ m + 0.000031) (h.2 k hk)
  have he := effort (w:=lowWindow i) measurableSet_Icc (fun _ _ => low_pos i _) hl x v
  refine h.1.trans (le_trans ?_ he)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sub_sq_comm (44.49:ℝ) x,sub_sq_comm v x]
  exact pow_le_pow_left₀ (by linarith) (sub_le_sub_left hs.le x) _

theorem high_grid {i : Bool} {x : ℝ} (hl : 0 ≤ l) (hx : x ≤ 55.4)
    (h : HighGrid i l x m) (hv : 49.5 ≤ v) :
    m ≤ testPrice true (highWindow i) l x v := by
  have hu : node 49.5 9500 = 59 := by norm_num [node]
  have he := effort (w:=highWindow i) measurableSet_Icc
    (fun _ _ => mul_nonneg (rates_ok i).1.le (phi_pos _ _).le) hl x
  rcases le_or_gt v 59 with hs | hs
  · refine endpoints (F:=testPrice true (highWindow i) l x) (d:=0.000033338012)
      (by decide : 0 < 9500) (a:=49.5) ⟨hv,hs.trans_eq hu.symm⟩ ?_ ?_
    · intro t ht b c hb hc h'
      exact high_interpolation i x hl ht hb hc (h'.trans_eq hu)
    intro k hk
    apply le_trans (by linarith : m+0.000033338012 ≤ m+0.000062)
    rcases hk.eq_or_lt with rfl' | hk'
    · rw [rfl',hu];exact h.1.trans (he 59)
    exact h.2 k hk'
  refine le_trans (by linarith : m ≤ m+0.000062) (h.1.trans (le_trans ?_ (he v)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (sub_le_sub hs.le (le_refl x)) _) (sq_nonneg _)
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixRowsPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {i : Bool} {j : Bin} {p q : Scores} {v : ℝ}
def shareLo := ceilingMass true 49.4 / 0.0004
def shareHi (j : Bin) := ceilingMass true (edge j) / 0.9996

theorem shareLo_nonnegative : 0 ≤ shareLo :=
  div_nonneg measureReal_nonneg (by norm_num)
theorem shareHi_nonnegative (j : Bin) : 0 ≤ shareHi j :=
  div_nonneg measureReal_nonneg (by norm_num)

/-- On the straddling interval we take the smaller of the two bounds.
    For the last split we simply omit x ≥ 50.4. -/
def payable (j : Bin) (p q : Scores) (x : ℝ) : ℝ :=
  if x < edge j then affine p x
  else if j.val < 1000 then
    if x ≤ edge j + 0.001 then min (affine p x) (affine q x) else affine q x
  else 0

theorem payable_low (h : j.val < 1000 → x ≤ edge j + 0.001) :
    payable j p q x ≤ affine p x := by
  rw [payable]
  split
  · exact le_rfl
  split
  · next hj => rw [if_pos (h hj)]; exact min_le_left .. 
  exact le_max_left ..

theorem payable_high (h : edge j ≤ x) : payable j p q x ≤ affine q x := by
  rw [payable,if_neg (not_lt.mpr h)]
  split
  · split
    · exact min_le_right ..
    exact le_rfl
  exact le_max_left ..

theorem price_low (hp : ∀ n ≤ 240, LowGrid i shareLo (knot n) (p n))
    (hx : x ∈ states true) (hv : v < 49.5) :
    affine p x ≤ testPrice true (lowWindow i) shareLo x v := by
  have he := effort (w:=lowWindow i) measurableSet_Icc (fun _ _ => low_pos i _)
    shareLo_nonnegative x v
  apply interpolate_source hx ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans he)
  intro k hk
  have hu : 49.4 ≤ knot k := le_add_of_nonneg_right (by positivity)
  exact low_grid shareLo_nonnegative hu (hp k hk) hv

theorem price_high (hq : ∀ n ≤ 240, HighGrid i (shareHi j) (knot n) (q n))
    (hx : x ∈ states true) (hv : 49.5 ≤ v) :
    affine q x ≤ testPrice true (highWindow i) (shareHi j) x v := by
  have he := effort (w:=highWindow i) measurableSet_Icc
    (fun _ _ => mul_nonneg (rates_ok i).1.le (phi_pos _ _).le) (shareHi_nonnegative j) x v
  apply interpolate_source hx ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans he)
  intro k hk
  have hu : knot k ≤ 55.4 := by
    have hk' : (k:ℝ) ≤ 240 := by exact_mod_cast hk
    unfold knot
    linarith only [hk']
  exact high_grid (shareHi_nonnegative j) hu (hq k hk) hv

/-- Every signal inequality here has a finite index. The Gaussian
    integrations over observations and over the source remain exact. -/
def Grid (i : Bool) (b : ℝ) :=
  ∃ p : Scores, (∀ n ≤ 240, LowGrid i shareLo (knot n) (p n)) ∧
    ∀ j : Bin, ∃ q : Scores, (∀ n ≤ 240, HighGrid i (shareHi j) (knot n) (q n)) ∧
      b ≤ ∫ x in states true, payable j p q x ∂classical.source

theorem grid_covers {b : ℝ} (hb : 0 < b) (hg : Grid i b) :
    covers true (lowWindow i) (highWindow i) b := by
  obtain ⟨p,hp,hh⟩ := hg
  intro j
  obtain ⟨q,hq,he⟩ := hh j
  have hi : IntegrableOn (payable j p q) (states true) classical.source := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (not_le.mpr hb) he
  refine ⟨payable j p q,hi,he,?_,?_⟩
  · intro x hx h v hv
    exact (payable_low h).trans (price_low hp hx hv)
  intro x hx h v hv
  exact (payable_high h).trans (price_high hq hx hv)
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgePairBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {x y z p q r s : ℝ} {i : Bool}
theorem compare_pdf (h : |x-p| ≤ |y-q|) : φ q y ≤ φ p x := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr h)) (by positivity)

theorem near_drop (hx : 38 ≤ x) (hxy : x ≤ y) : nearDensity y ≤ nearDensity x := by
  unfold nearDensity
  split
  · next hy =>
    rw [if_pos (hxy.trans hy)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply compare_pdf
    rw [abs_of_nonneg (by linarith : 0 ≤ x-35.898),abs_of_nonneg (by linarith : 0 ≤ y-35.898)]
    exact sub_le_sub_right hxy _
  exact near_pos _

theorem far_rise (i : Bool) (hxy : x ≤ y) (hy : y < 44.59) :
    farUpper (rates i) x ≤ farUpper (rates i) y := by
  have ha : 44.59 ≤ (rates i).l := by cases i <;> norm_num [rates]
  unfold farUpper
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (rates_ok i).2.2.1.le (rates_ok i).2.1.le)
  apply compare_pdf
  rw [abs_of_nonpos (by linarith : y - (rates i).l ≤ 0),abs_of_nonpos (by linarith : x - (rates i).l ≤ 0)]
  exact neg_le_neg (sub_le_sub_right hxy _)

theorem ratio_order (hp : 0 ≤ p) (hq : p ≤ q) (hr : 0 < r) (hs : r ≤ s) :
    p/(p+s) ≤ q/(q+r) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hp (hr.trans_le hs))
    (add_pos_of_nonneg_of_pos (hp.trans hq) hr)]
  linarith only [mul_le_mul hq hs hr.le (hp.trans hq)]

theorem mean_rise (i : Bool) (hx : 38 ≤ x) (hxy : x ≤ y) :
    upperMean (rates i) x ≤ upperMean (rates i) y := by
  obtain ⟨_,hm,hb,_,_,hh,hg⟩ := rates_ok i
  have ht (a : ℝ) : 0 < farUpper (rates i) a := mul_pos (mul_pos hb hm) (phi_pos _ _)
  unfold upperMean
  by_cases h : y < 44.59
  · rw [if_pos h,if_pos (hxy.trans_lt h),sub_le_sub_iff_left, mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ratio_order (near_pos _) (near_drop hx hxy) (ht _)
      (far_rise i hxy h)) (sub_nonneg.mpr hh)
  rw [if_neg h]
  split
  · apply le_trans (sub_le_self _ (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hh) (near_pos _)) (add_nonneg (near_pos _) (ht _).le)))
    split
    · exact le_rfl
    exact hg
  split <;> split <;> first | exact le_rfl | exact hg | linarith

def floor (a : Params) (z : ℝ) :=
  a.A * min (φ a.l z) (φ a.u (z-0.002)) + nearDensity z

theorem floor_positive (i : Bool) (z : ℝ) : 0 < floor (rates i) z :=
  add_pos_of_pos_of_nonneg (mul_pos (rates_ok i).1 (lt_min (phi_pos ..) (phi_pos ..))) (near_pos _)

theorem floor_kernel (ha : p ≤ r) (hb : r ≤ q)
    (hx : z-0.002 ≤ x) (hy : x ≤ z) :
    min (φ p z) (φ q (z-0.002)) ≤ φ r x := by
  rcases le_total r x with h | h
  · apply le_trans (min_le_left ..)
    apply compare_pdf
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith : 0 ≤ z-p)]
    linarith only [ha,hy]
  apply le_trans (min_le_right ..)
  apply compare_pdf
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (by linarith : z-0.002-q ≤ 0)]
  linarith only [hb,hx]

theorem floor_lower (i : Bool) (hx : 38 ≤ x) (hz : x ∈ Icc (z-0.002) z) :
    floor (rates i) z ≤ lowerDensity (rates i) x := by
  have hu := (rates_ok i).2.2.2.1
  exact add_le_add (mul_le_mul_of_nonneg_left (le_min (floor_kernel le_rfl hu hz.1 hz.2)
    (floor_kernel hu le_rfl hz.1 hz.2)) (rates_ok i).1.le) (near_drop hx hz.2)
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairDiscount -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {a b u t r v g d : ℝ}

theorem inverse_blend (hb : 0 < b) (ha : b ≤ a) (hr : a ≤ 1.022*b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0.99987*blend t a⁻¹ b⁻¹ ≤ (blend t a b)⁻¹ := by
  have h₁ := hb.trans_le ha
  have h₂ : b ≤ blend t a b := by
    unfold blend;linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]
  have h₃ := hb.trans_le h₂
  have hs : t*(1-t)*(a-b)^2 ≤ 0.000121*(a*b) := by
    have hu : (a-b)^2 ≤ (0.022*b)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith only [hr]) 2
    have hv : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
    apply (mul_le_mul hv hu (sq_nonneg _) (by norm_num)).trans
    linarith only [mul_le_mul_of_nonneg_right ha hb.le]
  rw [←one_div (blend t a b),le_div_iff₀ h₃]
  have he : blend t a⁻¹ b⁻¹ * blend t a b =
      1 + (t*(1-t)*(a-b)^2)/(a*b) := by
    unfold blend
    field_simp
    ring
  have hl : t*(1-t)*(a-b)^2/(a*b) ≤ 0.000121 := (div_le_iff₀ (mul_pos h₁ hb)).mpr hs
  rw [mul_assoc,he]
  linarith only [hl]

theorem mix_rate (hg : 0 < g) (hd : 0 < d)
    (hb : 0 < b) (ha : b ≤ a) (hr : a ≤ 1.022*b) (ht : t ∈ Icc (0:ℝ) 1) :
    0.99987*blend t (rate d g a) (rate d g b) ≤ rate d g (blend t a b) := by
  have h₁ : 0 < g+b*d := add_pos hg (mul_pos hb hd)
  have h₂ : g+b*d ≤ g+a*d := add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hd.le)
  have h₃ : g+a*d ≤ 1.022*(g+b*d) := by linarith only [hg,mul_le_mul_of_nonneg_right hr hd.le]
  have hi := inverse_blend h₁ h₂ h₃ ht
  rw [show blend t (g+a*d) (g+b*d) = g+blend t a b*d by unfold blend;ring] at hi
  unfold rate
  simp only [div_eq_mul_inv]
  rw [show blend t (d*g*(g+a*d)⁻¹) (d*g*(g+b*d)⁻¹) =
    d*g*blend t (g+a*d)⁻¹ (g+b*d)⁻¹ by unfold blend;ring,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (mul_pos hd hg).le

theorem rate_down (hg : 0 < g) (hd : 0 < d) (hu : 0 ≤ u) (ha : u ≤ a) :
    rate d g a ≤ rate d g u := by
  have hh := add_pos_of_pos_of_nonneg hg (mul_nonneg hu hd.le)
  exact div_le_div_of_nonneg_left (mul_pos hd hg).le hh
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hd.le))
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
def groupStart (j : Bin) := 10 * min (j.val / 10) 99
def raw (n : ℕ) := (weights[n]?).getD 0
def amount (n : ℕ) := (raw n : ℝ) / 10^33
def shareStart (j : Bin) := amount (groupStart j)
def shareEnd (j : Bin) := amount (groupStart j + 10)
def mix (j : Bin) := (shareStart j-amount j.val)/(shareStart j-shareEnd j)
def shareAll := 63541143410104 / (10:ℝ)^33

theorem skip_blocks (n k : ℕ) (l : List ℕ) (hk : k ≤ n)
    (h : checkBlocks n l = true) : checkBlocks (n-k) (l.drop (10*k)) = true := by
  induction k generalizing n l with
  | zero => simpa using h
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hh := (Bool.and_eq_true_iff.mp (show (_ && checkBlocks n (l.drop 10)) = true from h)).2
      have ht := ih n (l.drop 10) (by omega) hh
      rwa [List.drop_drop,show 10+10*k = 10*(k+1) by omega,
        show n-k = n+1-(k+1) by omega] at ht

theorem block_k (j : Bin) :
    0 < raw (groupStart j+10) ∧ raw (groupStart j+10) < raw (groupStart j) ∧
    1000*raw (groupStart j) < 1022*raw (groupStart j+10) ∧
    raw (groupStart j+10) ≤ raw j.val ∧ raw j.val ≤ raw (groupStart j) := by
  let k := min (j.val/10) 99
  have hv : k ≤ 99 := min_le_right .. 
  have he : groupStart j ≤ j.val ∧ j.val ≤ groupStart j+10 := by unfold groupStart;omega
  have h := skip_blocks 100 k weights (by omega) weights_verified
  rw [show 100-k = (99-k)+1 by omega,checkBlocks] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.headD_eq_head?_getD,List.head?_eq_getElem?,
    List.getElem?_drop,Nat.add_zero] at h
  obtain ⟨⟨⟨h₁,h₂,h₃⟩,hall⟩,_⟩ := h
  refine ⟨h₁,h₂,h₃,?_⟩
  rcases he.2.eq_or_lt with h4 | h4
  · rw [show raw j.val = raw (groupStart j+10) from congrArg raw h4]
    exact ⟨le_rfl,h₂.le⟩
  have hm : raw j.val ∈ (weights.drop (10*k)).take 10 := by
    have ht : weights.length = 1001 := by decide +kernel
    have hl : j.val - groupStart j < 10 := by omega
    apply List.mem_of_getElem? (i:=j.val - groupStart j)
    rw [List.getElem?_take,if_pos hl,List.getElem?_drop,
      show 10*k+(j.val-groupStart j) = j.val from Nat.add_sub_of_le he.1]
    unfold raw
    rw [List.getElem?_eq_getElem (show j.val < weights.length by rw [ht];exact j.isLt)]
    rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)

theorem mix_ok (j : Bin) :
    0 < shareEnd j ∧ shareEnd j < shareStart j ∧ shareStart j ≤ 1.022 * shareEnd j ∧
    mix j ∈ Icc (0:ℝ) 1 ∧ blend (mix j) (shareStart j) (shareEnd j) = amount j.val := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := block_k j
  have hd : (0:ℝ) < 10^33 := by norm_num
  have h₆ : shareEnd j < shareStart j := div_lt_div_of_pos_right (Nat.cast_lt.mpr h₂) hd
  have h₇ : shareEnd j ≤ amount j.val := div_le_div_of_nonneg_right (Nat.cast_le.mpr h₄) hd.le
  have h₈ : amount j.val ≤ shareStart j := div_le_div_of_nonneg_right (Nat.cast_le.mpr h₅) hd.le
  have h₉ := sub_pos.mpr h₆
  refine ⟨div_pos (Nat.cast_pos.mpr h₁) hd,h₆,?_,⟨div_nonneg (sub_nonneg.mpr h₈) h₉.le,
    (div_le_one h₉).mpr (sub_le_sub_left h₇ _)⟩,?_⟩
  · have h : (1000:ℝ)*raw (groupStart j) < 1022*raw (groupStart j+10) := by exact_mod_cast h₃
    unfold shareStart shareEnd amount
    linarith only [h]
  unfold blend mix
  field_simp
  ring
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairRate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {r z : ℝ}
def credit (r : ℝ) := 1 - 80*r^2

theorem credit_pos (hr : |r| ≤ 0.005) : 0 < credit r := by
  unfold credit
  nlinarith only [sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2]

theorem exp_upper (hz : |z| ≤ 0.06) :
    Real.exp z ≤ 1+z+0.55*z^2 := by
  have he := (abs_le.mp (Real.exp_bound (hz.trans (by norm_num)) (by decide : 0<3))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hp : |z|^3 ≤ 0.06*z^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  linarith only [he,hp,sq_nonneg z]

theorem paired_exp (hr : |r| ≤ 0.005) (hz : |z| ≤ 12) :
    credit r * (Real.exp (r^2/2+z*r) + Real.exp (r^2/2-z*r)) ≤ 2 := by
  have h : |z*r| ≤ 0.06 := by
    rw [abs_mul]
    exact (mul_le_mul hz hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ := exp_upper h
  have h₂ := exp_upper (show |-(z*r)| ≤ 0.06 by rwa [abs_neg])
  have hh : (z*r)^2 ≤ 144*r^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2).trans
      (by norm_num)) (sq_nonneg _)
  have hc := credit_pos hr
  have hb : credit r * (Real.exp (z*r)+Real.exp (-(z*r))) ≤ 2 * Real.exp (-(r^2/2)) := by
    have hu : Real.exp (z*r)+Real.exp (-(z*r)) ≤ 2+158.4*r^2 := by
      linarith only [h₁,h₂,hh]
    apply (mul_le_mul_of_nonneg_left hu hc.le).trans
    unfold credit
    linarith only [Real.add_one_le_exp (-(r^2/2)),sq_nonneg r,sq_nonneg (r^2)]
  rw [sub_eq_add_neg, Real.exp_add,Real.exp_add,←mul_add,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairMean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {c v r l a : ℝ}
def reciprocalOK (p : ℝ → ℝ) (c r : ℝ) :=
  credit r * ((p (c+r))⁻¹+(p (c-r))⁻¹) ≤ 2 * (p c)⁻¹

theorem inv_shift (v c r : ℝ) :
    (φ v (c+r))⁻¹ = Real.exp (r^2/2+(c-v)*r) * (φ v c)⁻¹ := by
  have he : φ v (c+r) = φ v c * Real.exp (-(r^2/2+(c-v)*r)) := by
    simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
    rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add]
    congr 2
    ring
  rw [he,mul_inv_rev,Real.exp_neg,inv_inv]

theorem gaussian_pair (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) : reciprocalOK (φ v) c r := by
  unfold reciprocalOK
  rw [inv_shift, sub_eq_add_neg c r,inv_shift,neg_sq,mul_neg,←sub_eq_add_neg,←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (paired_exp hr hz) (inv_pos.mpr (phi_pos _ _)).le

theorem flat_pair (ha : 0 < a) (c r : ℝ) : reciprocalOK (fun _ => a) c r := by
  unfold reciprocalOK credit
  linarith only [mul_nonneg (sq_nonneg r) (inv_pos.mpr ha).le]

theorem scaled_pair (ha : 0 < a) (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) :
    reciprocalOK (fun y => a*φ v y) c r := by
  have h := gaussian_pair hr hz
  unfold reciprocalOK at h ⊢
  simp only [mul_inv_rev]
  linarith only [mul_le_mul_of_nonneg_right h (inv_pos.mpr ha).le]

def harmonic (D : ℝ → ℝ) (l v y : ℝ) := rate (φ v y) (D y) l
variable {D : ℝ → ℝ}
theorem harm_pos (hd : ∀ y, 0 < D y) (hl : 0 ≤ l) (v y : ℝ) :
    0 < harmonic D l v y :=
  div_pos (mul_pos (phi_pos ..) (hd _))
    (add_pos_of_pos_of_nonneg (hd _) (mul_nonneg hl (phi_pos ..).le))

theorem reciprocal (hd : ∀ y, 0 < D y) (l v y : ℝ) :
    (harmonic D l v y)⁻¹ = (φ v y)⁻¹ + l * (D y)⁻¹ := by
  have hp := phi_pos v y
  have hu := hd y
  rw [harmonic,rate,inv_div]
  field_simp

theorem pair_cost {u w m f : ℝ} (hu : 0 < u) (hw : 0 < w) (hm : 0 < m)
    (h : f * (u⁻¹+w⁻¹) ≤ 2 * m⁻¹) : 2*m*f ≤ u+w := by
  field_simp at h
  apply le_of_mul_le_mul_right _ (add_pos hu hw)
  linarith only [h,sq_nonneg (u-w)]

theorem lower_pair (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) (hl : 0 ≤ l)
    (hd : ∀ y, 0 < D y) (hp : reciprocalOK D c r) :
    2 * harmonic D l v c * credit r ≤ harmonic D l v (c+r)+harmonic D l v (c-r) := by
  refine pair_cost (harm_pos hd hl _ _) (harm_pos hd hl _ _) (harm_pos hd hl _ _)
    ?_
  simp only [reciprocal hd]
  have hv := gaussian_pair hr hz
  unfold reciprocalOK at hv hp
  linarith only [hv,mul_le_mul_of_nonneg_left hp hl]
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairBin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {D : ℝ → ℝ} {c b v l : ℝ}

theorem continuous_harm (hc : Continuous D) (hd : ∀ y, 0 < D y) (hl : 0 ≤ l) (v : ℝ) :
    Continuous (harmonic D l v) := by
  have hv : Continuous (φ v) := by unfold φ gaussianPDFReal;fun_prop
  exact (hv.mul hc).div (hc.add (continuous_const.mul hv))
    (fun y => (add_pos_of_pos_of_nonneg (hd y) (mul_nonneg hl (phi_pos v y).le)).ne')

theorem credit_integral (b : ℝ) :
    (∫ r in (0:ℝ)..b, credit r) = b * (1 - 80*b^2/3) := by
  have hh : Continuous (fun r : ℝ => 80*r^2) := by fun_prop
  unfold credit
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hh.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

theorem bin_bound (hb : 0 ≤ b) (hw : b ≤ 0.005) (hz : |c-v| ≤ 12) (hl : 0 ≤ l)
    (hc : Continuous D) (hd : ∀ y, 0 < D y)
    (hp : ∀ r ∈ Icc (0:ℝ) b, reciprocalOK D c r) :
    2*b*(1-80*b^2/3)*harmonic D l v c ≤
      ∫ y in (c-b)..(c+b), harmonic D l v y := by
  have hf := continuous_harm hc hd hl v
  have h₁ : Continuous (fun r => harmonic D l v (c+r)) := hf.comp (continuous_const.add continuous_id)
  have h₂ : Continuous (fun r => harmonic D l v (c-r)) := hf.comp (continuous_const.sub continuous_id)
  have h₃ : Continuous (fun r => 2 * harmonic D l v c * credit r) := by unfold credit;fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb (h₃.intervalIntegrable ..)
    ((h₁.add h₂).intervalIntegrable ..) (by
      intro x hx
      exact lower_pair (by rw [abs_of_nonneg hx.1];exact hx.2.trans hw) hz hl hd (hp x hx))
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_const_mul,credit_integral,
      intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
      intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
      add_zero,sub_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)] at hh
  linarith only [hh]

theorem discount_low (a : ℝ) (ha : 0 < a) (hl : 0 ≤ l) (hz : |c-v| ≤ 12) :
    0.002 * 0.99992 * harmonic (fun _ => a) l v c ≤
      ∫ y in (c-0.001)..(c+0.001), harmonic (fun _ => a) l v y := by
  have hh := bin_bound (by norm_num : (0:ℝ) ≤ 0.001) (by norm_num) hz hl
    continuous_const (fun _ => ha) (fun r _ => flat_pair ha c r)
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (harm_pos (fun _ => ha) hl v c).le) hh

theorem discount_high {a u : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hz : |c-v| ≤ 12)
    (hu : |c-u| ≤ 12) :
    0.01 * 0.99930 * harmonic (fun y => a*φ u y) l v c ≤
      ∫ y in (c-0.005)..(c+0.005), harmonic (fun y => a*φ u y) l v y := by
  have hc : Continuous (fun y => a*φ u y) := by unfold φ gaussianPDFReal;fun_prop
  have hd (y : ℝ) := mul_pos ha (phi_pos u y)
  have hh := bin_bound (by norm_num : (0:ℝ) ≤ 0.005) le_rfl hz hl hc hd
    (fun _ h => scaled_pair ha (by rw [abs_of_nonneg h.1];exact h.2) hu)
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (harm_pos hd hl v c).le) hh
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairObserve -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {v c l z y : ℝ} {i : Bool}
def lowTerm (i : Bool) (l v z : ℝ) :=
  0.002*0.99992 * harmonic (fun _ => floor (rates i) z) l v (z-0.001) *
    (max 0 (v-upperMean (rates i) z))^2

def highTerm (i : Bool) (l v z : ℝ) :=
  0.01*0.99930 * harmonic (highWindow i).density l v (z-0.005) *
    (max 0 (v-(rates i).G))^2

def loss (w : Window) (l v : ℝ) := proxy true w.density w.upper l v

theorem order_low (hl : 0 ≤ l) (hy : 38 ≤ y) (hz : y ∈ Icc (z-0.002) z) (i : Bool) (v : ℝ) :
    harmonic (fun _ => floor (rates i) z) l v y * (max 0 (v-upperMean (rates i) z))^2 ≤
      loss (lowWindow i) l v y := by
  have hd := floor_positive i z
  have hp := floor_lower i hy hz
  have hq := hd.trans_le hp
  have hf := phi_pos v y
  have hc := mul_nonneg hl hf.le
  have he : rate (φ v y) (floor (rates i) z) l ≤ rate (φ v y) (lowerDensity (rates i) y) l := by
    rw [rate,rate,div_le_div_iff₀ (add_pos_of_pos_of_nonneg hd hc) (add_pos_of_pos_of_nonneg hq hc)]
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hf.le hc)]
  exact mul_le_mul he (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub_left (mean_rise i hy hz.2) v)) 2)
    (sq_nonneg _) (fraction hf hf hq hl).1

theorem low_bin (i : Bool) (hl : 0 ≤ l) (hv : v ∈ Icc (44.49:ℝ) 49.5)
    (hz : 38 ≤ z-0.002) (hu : z ≤ 53) :
    lowTerm i l v z ≤ ∫ y in (z-0.002)..z, loss (lowWindow i) l v y := by
  have h₁ : |z-0.001-v| ≤ 12 := abs_le.mpr (by constructor <;> linarith only [hz,hu,hv.1,hv.2])
  have hr := discount_low _ (floor_positive i z) hl h₁
  rw [show z-0.001-0.001 = z-0.002 by ring,sub_add_cancel] at hr
  have he := mul_le_mul_of_nonneg_right hr (sq_nonneg (max 0 (v-upperMean (rates i) z)))
  rw [←intervalIntegral.integral_mul_const] at he
  have hc := continuous_harm continuous_const (fun _ => floor_positive i z) hl v
  have hi := (smooth_integrals (low_allowed i hv.2) hl).1
  have hc' : Continuous (fun y => harmonic (fun _ => floor (rates i) z) l v y *
      (max 0 (v-upperMean (rates i) z))^2) := hc.mul continuous_const
  have ha : z-0.002 ≤ z := by linarith
  apply he.trans
  apply intervalIntegral.integral_mono_on ha (hc'.intervalIntegrable ..)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (hi.mono_set (Icc_subset_Icc hz hu)))
  intro x hx
  exact order_low hl (hz.trans hx.1) hx i v

theorem high_bin (i : Bool) (hl : 0 ≤ l) (hv : v ∈ Icc (49.5:ℝ) 59)
    (hz : 47 ≤ z-0.01) (hu : z ≤ 53) :
    highTerm i l v z ≤ ∫ y in (z-0.01)..z, loss (highWindow i) l v y := by
  have h₁ : |z-0.005-v| ≤ 12 := abs_le.mpr (by constructor <;> linarith only [hz,hu,hv.1,hv.2])
  have hw : |z-0.005-(rates i).l| ≤ 12 := by
    cases i <;> norm_num [rates,abs_le] <;> constructor <;> linarith only [hz,hu]
  have hr := discount_high (rates_ok i).1 hl h₁ hw
  rw [show z-0.005-0.005 = z-0.01 by ring,sub_add_cancel] at hr
  have he := mul_le_mul_of_nonneg_right hr (sq_nonneg (max 0 (v-(rates i).G)))
  rw [←intervalIntegral.integral_mul_const] at he
  exact he
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {v l a b h : ℝ}
def mesh (a h : ℝ) (k : ℕ) := a + k*h
def bill (a h : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ Finset.range n, f (mesh a h (k+1))

theorem sum_bins (F f : ℝ → ℝ) (n : ℕ) (hh : 0 ≤ h) (hb : mesh a h n = b)
    (hi : IntegrableOn F (Icc a b))
    (hrow : ∀ z : ℝ, a ≤ z-h → z ≤ b → f z ≤ ∫ y in (z-h)..z, F y) :
    bill a h n f ≤ ∫ y in Icc a b, F y := by
  have hm : Monotone (mesh a h) := fun _ _ hu =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hh)
  have hz : mesh a h 0 = a := by simp [mesh]
  have hk (k : ℕ) : a ≤ mesh a h k := hz.ge.trans (hm (Nat.zero_le _))
  have hl (k : ℕ) (hkn : k < n) : mesh a h (k+1) ≤ b := (hm hkn).trans_eq hb
  have ht : ∀ k < n, IntervalIntegrable F volume (mesh a h k) (mesh a h (k+1)) :=
    fun k hk' => (intervalIntegrable_iff_integrableOn_Icc_of_le (hm (Nat.le_succ _))).mpr
      (hi.mono_set (Icc_subset_Icc (hk k) (hl k hk')))
  have ht' := intervalIntegral.sum_integral_adjacent_intervals ht
  rw [hz,hb] at ht'
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ((hk n).trans_eq hb),←ht']
  refine Finset.sum_le_sum (fun k hkn => ?_)
  have he : mesh a h (k+1)-h = mesh a h k := by simp [mesh];ring
  have h₀ := hrow _ ((hk k).trans_eq he.symm) (hl k (Finset.mem_range.mp hkn))
  rw [he] at h₀
  exact h₀

def lowQuote (i : Bool) (l x v : ℝ) :=
  classical.k^2 * (v-x)^2 + bill 38 0.002 7500 (lowTerm i l v)
def highQuote (i : Bool) (l x v : ℝ) :=
  classical.k^2 * (v-x)^2 + bill 47 0.01 600 (highTerm i l v)

theorem low_quote (i : Bool) (x : ℝ) (hl : 0 ≤ l) (hv : v ∈ Icc (44.49:ℝ) 49.5) :
    lowQuote i l x v ≤ testPrice true (lowWindow i) l x v :=
  add_le_add le_rfl (sum_bins (loss (lowWindow i) l v) _ 7500 (by norm_num)
    (show mesh 38 0.002 7500 = 53 by norm_num [mesh]) (smooth_integrals (low_allowed i hv.2) hl).1
    (fun _ => low_bin i hl hv))

theorem high_quote (i : Bool) (x : ℝ) (hl : 0 ≤ l) (hv : v ∈ Icc (49.5:ℝ) 59) :
    highQuote i l x v ≤ testPrice true (highWindow i) l x v :=
  add_le_add le_rfl (sum_bins (loss (highWindow i) l v) _ 600 (by norm_num)
    (show mesh 47 0.01 600 = 53 by norm_num [mesh]) (smooth_integrals (high_allowed i hv.2) hl).1
    (fun _ => high_bin i hl hv))
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairPrices -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {u l v : ℝ} {i : Bool} {j : Bin}

theorem low_decreases (i : Bool) (v z : ℝ) (hu : 0 ≤ u) (hl : u ≤ l) :
    lowTerm i l v z ≤ lowTerm i u v z :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rate_down (floor_positive i z) (phi_pos v _) hu hl) (by norm_num)) (sq_nonneg _)

theorem volume_discount (j : Bin) (i : Bool) (v z : ℝ) (hu : 0 ≤ u) (hl : u ≤ amount j.val) :
    0.99987 * blend (mix j) (highTerm i (shareStart j) v z) (highTerm i (shareEnd j) v z) ≤
      highTerm i u v z := by
  obtain ⟨ha,hb,hc,ht,he⟩ := mix_ok j
  have hd : 0 < (highWindow i).density (z-0.005) :=
    mul_pos (rates_ok i).1 (phi_pos _ _)
  have hf := phi_pos v (z-0.005)
  have hh := mix_rate hd hf ha hb.le hc ht
  rw [he] at hh
  have hp := hh.trans (rate_down hd hf hu hl)
  have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg (max 0 (v-(rates i).G)))
  unfold highTerm harmonic blend
  unfold blend at hm
  linarith only [hm]

def budgetQuote (j : Bin) (i : Bool) (x v : ℝ) :=
  classical.k^2*(v-x)^2 + 0.99987*blend (mix j)
    (bill 47 0.01 600 (highTerm i (shareStart j) v))
    (bill 47 0.01 600 (highTerm i (shareEnd j) v))

theorem budget_lower (i : Bool) (j : Bin) (x : ℝ) (hl : shareHi j ≤ amount j.val)
    (hv : v ∈ Icc (49.5:ℝ) 59) :
    budgetQuote j i x v ≤ testPrice true (highWindow i) (shareHi j) x v := by
  apply le_trans _ (high_quote i x (shareHi_nonnegative j) hv)
  unfold budgetQuote highQuote
  apply add_le_add le_rfl
  unfold blend bill
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => volume_discount j i v _ (shareHi_nonnegative j) hl

theorem lower_quote (i : Bool) (x : ℝ) (hl : shareLo ≤ shareAll)
    (hv : v ∈ Icc (44.49:ℝ) 49.5) :
    lowQuote i shareAll x v ≤ testPrice true (lowWindow i) shareLo x v := by
  apply le_trans _ (low_quote i x shareLo_nonnegative hv)
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => low_decreases i v _ shareLo_nonnegative hl)
end Wits.Gaussian.V14.RayProof.Midpoint
end
end

/- Source module: V14BridgePairReceipt -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {i : Bool} {j : Bin} {b : ℝ}
def minimum (N : ℕ) (h : 0 < N) (f : ℕ → ℝ) :=
  (Finset.range N).inf' (Finset.nonempty_range_iff.mpr h.ne') f

theorem minimize {N k : ℕ} (h : 0 < N) (f : ℕ → ℝ) (hk : k < N) :
    minimum N h f ≤ f k := Finset.inf'_le _ (Finset.mem_range.mpr hk)

/-- These scores use true Gaussian density values at observation midpoints.
    All indices, costs and discounts in the definitions are fixed. -/
def scoreLow (i : Bool) (n : ℕ) :=
  min (classical.k^2*(44.49-knot n)^2)
    (minimum 5011 (by decide) (fun k => lowQuote i shareAll (knot n) (node 44.49 k))-0.000031)

def scoreHigh (i : Bool) (j : Bin) (n : ℕ) :=
  min (classical.k^2*(59-knot n)^2)
    (minimum 9500 (by decide) (fun k => budgetQuote j i (knot n) (node 49.5 k))) - 0.000062

def MassCaps := shareLo ≤ shareAll ∧ ∀ j, shareHi j ≤ amount j.val

theorem knot_low (h : MassCaps) (i : Bool) (n : ℕ) :
    LowGrid i shareLo (knot n) (scoreLow i n) := by
  refine ⟨min_le_left ..,?_⟩
  intro k hk
  have hn : node 44.49 k ∈ Icc (44.49:ℝ) 49.5 := by
    have h₁ : (k:ℝ) ≤ 5010 := by exact_mod_cast hk
    unfold node
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [h₁]⟩
  exact (le_sub_iff_add_le.mp (min_le_right ..)).trans
    ((minimize (by decide : 0 < 5011) (fun m => lowQuote i shareAll (knot n) (node 44.49 m))
      (show k < 5011 by omega)).trans (lower_quote i _ h.1 hn))

theorem knot_high (h : MassCaps) (i : Bool) (j : Bin) (n : ℕ) :
    HighGrid i (shareHi j) (knot n) (scoreHigh i j n) := by
  unfold HighGrid scoreHigh
  rw [sub_add_cancel]
  refine ⟨min_le_left ..,?_⟩
  intro k hk
  have hn : node 49.5 k ∈ Icc (49.5:ℝ) 59 := by
    have h₁ : (k:ℝ) < 9500 := by exact_mod_cast hk
    unfold node
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [h₁]⟩
  exact (min_le_right ..).trans ((minimize (by decide : 0 < 9500)
    (fun m => budgetQuote j i (knot n) (node 49.5 m)) hk).trans (budget_lower i j _ (h.2 j) hn))

def area (i : Bool) (j : Bin) :=
  ∫ x in states true, payable j (scoreLow i) (scoreHigh i j) x ∂classical.source

def FloorTests := (∀ j, 2.1503250588e-23 ≤ area false j) ∧
  (∀ j, 2.1557988283e-23 ≤ area true j)

theorem from_areas (h : MassCaps) (hh : ∀ j, b ≤ area i j) : Grid i b :=
  ⟨scoreLow i,fun n _ => knot_low h i n,
    fun j => ⟨scoreHigh i j,fun n _ => knot_high h i j n,hh j⟩⟩
end Wits.Gaussian.V14.RayProof.Midpoint
end
end
