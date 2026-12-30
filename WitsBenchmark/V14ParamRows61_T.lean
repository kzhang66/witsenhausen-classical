/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14InlineTransferZEnvSixth_M
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.Benchmark
public import Wits.Bootstrap
public import Wits.BoxActual
public import Wits.BoxConclusions
public import Wits.BoxMoment
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.RemoteTheorem
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.Uniform
public import Wits.V11Growth
public import Wits.V11SwapAverage

public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol

public import Wits.Central
public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Projection


public import WitsBenchmark.V14OuterTangent
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14BridgeMatrixBoth_T
public import WitsBenchmark.V14BridgeConcrete61
public import WitsBenchmark.V14InlineTransferZZMass
public import WitsBenchmark.V14BridgeQuadSum
public import Wits.RemoteTheorem
public import WitsBenchmark.V14BridgeMatrixMirror_M
public import Wits.GainMass
public import Wits.RemoteTheorem
public import WitsBenchmark.V14BridgeCoreDyadic
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.V14BridgeQuadPower
public import WitsBenchmark.V14BridgeCoreEnter
public import Wits.AffineRigidity
public import WitsBenchmark.V14BridgePairReceipt
public import WitsBenchmark.V14BridgeWideGrid

/- Source module: V14InlineTransferZEnvPack -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
variable {V W V' W' : ℝ → ℝ} {a b e l u r s m p q y z t d j : ℝ}

def upper (q e l r s z : ℝ) :=
  if z < 44.59 then r-(r-35.96)*P z/(P z+B q e l z)
  else if z ≤ 47 then r else s

theorem sixth (h₆ : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h : Row6 ν W) (hr : Valid b e l u r s)
    (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    let g := density ν (fun x => 44.609 + V x) m y
    let k := posterior ν V 44.609 y
    0 ≤ g ∧ D p e l u a z ≤ g ∧
    (z < 44.59 → g ≤ B q e l z) ∧ (z ≤ 47 → k ≤ r) ∧ k ≤ s := by
  intro g k
  obtain ⟨ht,hc,h₁,h₂⟩ := row_6 h₆ h hr.check
  have hd := sixth_D h₆.moments.1 hm hp hr.error ht hc hy
  have hu := sixth_B h₆.moments.1 hm hp hr.min hr.max ht hc
    (h₆.range.mono fun _ h' => h'.1.1) (h₀.trans hy.1) hy.2
  have hnn : 0 ≤ D p e l u a z := mul_nonneg
    (mul_nonneg (mul_nonneg hp (by linarith only [hr.error])) norm_pos.le)
    (le_min (Wpos _ _).le (Wpos _ _).le)
  have ha := posterior_mono (ν:=ν) h₆.v 44.609
  exact ⟨hnn.trans hd,hd,hu,fun h' => (ha (hy.2.trans h')).trans h₁,(ha (hy.2.trans hz)).trans h₂⟩

theorem combine
    (h₅ : PacketData μ V' W' (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (h₆ : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h₁ : Row5 μ W') (h₂ : Row6 ν W) (hr : Valid b e l u r s)
    (hd : 8.05e-11 ≤ d) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) (ht : 0 ≤ t) (hj : j ≤ 35.96) :
    let f := density μ (fun x => 35.9 + V' x) d y
    let g := density ν (fun x => 44.609 + V x) m y
    let i := posterior μ V' 35.9 y
    let k := posterior ν V 44.609 y
    D p e l u a z + P z ≤ f+g+t ∧
      (f*i+g*k+t*j)/(f+g+t) ≤ upper q e l r s z := by
  intro f g i k
  obtain ⟨_,hf,hP,hi,hi'⟩ := fifth h₅ h₁ hd (h₀.trans hy.1) hy.2
  obtain ⟨hg,hD,hB,hk,hk'⟩ := sixth h₆ h₂ hr hm hp h₀ hy hz
  constructor
  · change P z ≤ f at hP
    change D p e l u a z ≤ g at hD
    linarith only [ht,hP,hD]
  unfold upper
  split_ifs with h h'
  · have he : z ≤ 47 := by linarith only [h]
    exact mixture (P_pos he) hP hg ht (hB h) (hi' h) hj (hk he)
      (by linarith only [hr.mean₁])
  · exact mixture_simple hf hg ht (hi.trans hr.mean₁) (by linarith only [hj,hr.mean₁]) (hk h')
  exact mixture_simple hf hg ht (hi.trans hr.mean₂) (by linarith only [hj,hr.mean₂]) hk'

theorem upper_density (hr : Valid b e l u r s) (hl : l ≤ u) (hy : 47 ≤ y) :
    D p e l u y y + P y ≥ p*(1-(0.01704+e)^2/2)*unitFactor*Gaussian.W y l := by
  have hg : Gaussian.W y l ≤ Gaussian.W y u := by
    unfold Gaussian.W
    apply exp_le_exp.mpr
    linarith only [pow_le_pow_left₀ (show 0 ≤ y-u by linarith only [hr.max,hy])
      (sub_le_sub le_rfl hl) 2]
  rw [D,min_eq_right hg]
  apply le_add_of_nonneg_right
  unfold P
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) norm_pos.le) (Wpos _ _).le
  exact le_rfl

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeBothObs -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Remote
namespace Exterior
variable {T h : ℝ → ℝ}

def center := Icc (-49.4:ℝ) 49.4
def centerLaw := ProbabilityTheory.cond classical.source center
def centerWeight (T : ℝ → ℝ) (y : ℝ) :=
  classical.source.real center * Gaussian.density (centerLaw.map T) y
def centerMean (T : ℝ → ℝ) := post (centerLaw.map T)
theorem center_pos : classical.source center ≠ 0 := by
  intro h
  have he := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
  norm_num [center,Real.volume_Icc] at he
def flipDensity (p : ℝ → ℝ) (y : ℝ) := p (-y)
end Exterior
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeBoundCenter -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Exterior
variable {T : ℝ → ℝ} {a b y : ℝ}

theorem center_weight (hm : Measurable T) (y : ℝ) :
    centerWeight T y = weight center T y := by
  rw [centerWeight,density_eq,Z,integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable,
    ←mul_assoc]
  rfl

theorem split (hm : Measurable T) (ha : -49.4 ≤ a) (hb : a ≤ b) (hc : b ≤ 49.4)
    (h₁ : classical.source (Ioc a b) ≠ 0) (h₂ : classical.source (Ioc b 49.4) ≠ 0)
    (h₃ : classical.source (Icc (-49.4) a) ≠ 0) (y : ℝ) :
    let f := weight (Ioc a b) T y
    let g := weight (Ioc b 49.4) T y
    let t := weight (Icc (-49.4) a) T y
    let i := estimate (Ioc a b) T y
    let k := estimate (Ioc b 49.4) T y
    let j := estimate (Icc (-49.4) a) T y
    centerWeight T y = f+g+t ∧ centerMean T y = (f*i+g*k+t*j)/(f+g+t) := by
  intro f g t i k j
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : Measurable (fun v => v*Gaussian.W y v) := measurable_id.mul (Wcont y).measurable
  have hz : Integrable (fun x => unitFactor*Gaussian.W y (T x)) classical.source :=
    ((integrable_map_measure (Wcont y).aestronglyMeasurable hm.aemeasurable).mp
      (Zint (classical.source.map T) y)).const_mul _
  have hi : Integrable (fun x => unitFactor*(T x*Gaussian.W y (T x))) classical.source :=
    ((integrable_map_measure hv.aestronglyMeasurable hm.aemeasurable).mp
      (Mint (classical.source.map T) y)).const_mul _
  have hw : weight center T y = f+g+t := by
    unfold f g t
    rw [weight_eq center_pos,weight_eq h₁,weight_eq h₂,weight_eq h₃]
    exact sum_three ha hb hc hz
  have hM : weight center T y*estimate center T y = f*i+g*k+t*j := by
    unfold f g t i k j
    rw [(weighted center_pos hm y).2,(weighted h₁ hm y).2,
      (weighted h₂ hm y).2,(weighted h₃ hm y).2]
    exact sum_three ha hb hc hi
  refine ⟨(center_weight hm y).trans hw,?_⟩
  rw [←hM,←hw,mul_div_cancel_left₀ _ (weighted center_pos hm y).1.ne']
  rfl

theorem earlier (hm : Monotone T) (h₁ : classical.source (Ioc a b) ≠ 0)
    (h₃ : classical.source (Icc (-49.4) a) ≠ 0)
    (hi : Integrable T (group (Ioc a b)))
    (ht : (∫ x, T x ∂group (Ioc a b)) ≤ 35.901) (y : ℝ) :
    estimate (Icc (-49.4) a) T y ≤ 35.96 := by
  letI : IsProbabilityMeasure (group (Ioc a b)) := cond_isProbabilityMeasure h₁
  letI : IsProbabilityMeasure (group (Icc (-49.4) a)) := cond_isProbabilityMeasure h₃
  letI : IsProbabilityMeasure ((group (Icc (-49.4) a)).map T) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  apply Packet.post_upper
  apply (ae_map_iff hm.measurable.aemeasurable measurableSet_Iic).mpr
  filter_upwards [ae_cond_mem (μ:=classical.source)
    (show MeasurableSet (Icc (-49.4) a) from measurableSet_Icc)] with x hx
  have hh : (∫ _ in Set.univ, T x ∂group (Ioc a b)) ≤ ∫ y, T y ∂group (Ioc a b) := by
    rw [setIntegral_univ]
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [ae_cond_mem (μ:=classical.source)
      (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with z hz
    exact hm (hx.2.trans hz.1.le)
  rw [setIntegral_univ,integral_const,probReal_univ,one_smul] at hh
  linarith only [hh,ht]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeBoundFull -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Exterior
variable {T W W' : ℝ → ℝ} {w x a b e l u r s p q y z : ℝ}

theorem actual
    (hm : Monotone T) (ha : -49.4 < w) (hb : w ≤ x) (hc : x ≤ 49.4)
    (h₁ : Row5 (group (Ioc w x)) W')
    (h₂ : Row6 (group (Ioc x 49.4)) W)
    (h₅ : PacketData (group (Ioc w x)) (fun t => T t-35.9) W' (-0.60) 0.60
      (packetError 0 1.05e-10 8.05e-11))
    (h₆ : PacketData (group (Ioc x 49.4)) (fun t => T t-44.609) W (-0.119) 0.591
      (packetError b 5.55e-16 3.378e-16))
    (hr : Valid b e l u r s)
    (hA : 8.05e-11 ≤ classical.source.real (Ioc w x))
    (hB : classical.source.real (Ioc x 49.4) ∈ Icc p q) (hp : 0 < p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ centerWeight T y ∧ centerMean T y ≤ upper q e l r s z := by
  have h₃ : classical.source (Icc (-49.4) w) ≠ 0 := by
    intro h
    have he := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
    rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at he
    linarith only [he,ha]
  have h₄ : classical.source (Ioc w x) ≠ 0 := by
    intro h
    norm_num [Measure.real,h] at hA
  have h₇ : classical.source (Ioc x 49.4) ≠ 0 := by
    intro h
    have hh := hp.trans_le hB.1
    simp [Measure.real,h] at hh
  letI : IsProbabilityMeasure (group (Ioc w x)) := cond_isProbabilityMeasure h₄
  letI : IsProbabilityMeasure (group (Ioc x 49.4)) := cond_isProbabilityMeasure h₇
  have he : (fun t => 35.9+(T t-35.9)) = T := by funext t;ring
  have he' : (fun t => 44.609+(T t-44.609)) = T := by funext t;ring
  have hi := h₅.moments.1.integrable (by norm_num)
  have ht : Integrable (fun t => 35.9+(T t-35.9)) (group (Ioc w x)) :=
    (integrable_const _).add hi
  have hh := (fifth h₅ h₁ hA (h₀.trans hy.1) hy.2).1
  have hs : (∫ t, T t ∂group (Ioc w x)) ≤ 35.901 := by
    have hh' : (∫ t, 35.9+(T t-35.9) ∂group (Ioc w x)) ≤ 35.901 := by
      rw [integral_add (integrable_const _) hi]
      simpa using hh
    rwa [he] at hh'
  rw [he] at ht
  have hj := earlier hm h₄ h₃ ht hs y
  have hq := combine h₅ h₆ h₁ h₂ hr hA hB hp.le h₀ hy hz (weighted h₃ hm.measurable y).1.le hj
  dsimp only at hq
  rw [posterior_eq h₅.v,posterior_eq h₆.v,he,he'] at hq
  obtain ⟨hc₁,hc₂⟩ := split hm.measurable ha.le hb hc h₄ h₇ h₃ y
  rw [hc₁,hc₂]
  exact hq

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeBoundSides -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Exterior Remote
variable {T : ℝ → ℝ} {w x a b e l u r s p q y z : ℝ}

theorem restricted {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x in center, f (-x) ∂classical.source) = ∫ x in center, f x ∂classical.source := by
  have hc : MeasurableSet center := measurableSet_Icc
  rw [←integral_indicator hc,←integral_indicator hc]
  apply Eq.trans _ (reflect_int _ (hf.indicator hc))
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : -x ∈ Exterior.center ↔ x ∈ Exterior.center := by
    constructor <;> intro hx <;> constructor <;> linarith only [hx.1,hx.2]
  change Exterior.center.indicator (fun t => f (-t)) x = Exterior.center.indicator f (-x)
  by_cases h : x ∈ Exterior.center
  · rw [indicator_of_mem h, indicator_of_mem (he.mpr h)]
  rw [indicator_of_notMem h, indicator_of_notMem (mt he.mp h)]

theorem mirror (hm : Measurable T) (y : ℝ) :
    centerWeight (flipLaw T) y = flipDensity (centerWeight T) y ∧
    centerMean (flipLaw T) y = flipLaw (centerMean T) y := by
  have hT : Measurable (flipLaw T) := (hm.comp measurable_neg).neg
  have he (x : ℝ) : Gaussian.W y (flipLaw T x) = Gaussian.W (-y) (T (-x)) := by
    simp only [flipLaw,Gaussian.W,show -T (-x)-y = -(T (-x)- -y) by ring,neg_sq]
  have hf := ((Wcont (-y)).measurable.comp hm)
  have hw : weight center (flipLaw T) y = weight center T (-y) := by
    rw [weight_eq center_pos,weight_eq center_pos]
    simp_rw [he]
    exact restricted (measurable_const.mul hf)
  have hs := (weighted center_pos hm (-y)).1
  have hk : weight center (flipLaw T) y * estimate center (flipLaw T) y =
      -(weight center T (-y)*estimate center T (-y)) := by
    rw [(weighted center_pos hT y).2,(weighted center_pos hm (-y)).2]
    simp_rw [he,flipLaw,neg_mul,mul_neg,integral_neg]
    exact congrArg Neg.neg (restricted (measurable_const.mul (hm.mul hf)))
  rw [hw,←mul_neg] at hk
  refine ⟨?_,mul_left_cancel₀ hs.ne' hk⟩
  rw [flipDensity,center_weight hT,center_weight hm]
  exact hw

structure Inputs (T : ℝ → ℝ) (b p q : ℝ) : Prop where
  data : ∃ (w x : ℝ) (W' W : ℝ → ℝ),
    -49.4 < w ∧ w ≤ x ∧ x ≤ 49.4 ∧
    Row5 (group (Ioc w x)) W' ∧ Row6 (group (Ioc x 49.4)) W ∧
    PacketData (group (Ioc w x)) (fun t => T t-35.9) W' (-0.60) 0.60
      (packetError 0 1.05e-10 8.05e-11) ∧
    PacketData (group (Ioc x 49.4)) (fun t => T t-44.609) W (-0.119) 0.591
      (packetError b 5.55e-16 3.378e-16) ∧
    8.05e-11 ≤ classical.source.real (Ioc w x) ∧
    classical.source.real (Ioc x 49.4) ∈ Icc p q

theorem right (hm : Monotone T) (hd : Inputs T b p q) (hr : Valid b e l u r s)
    (hp : 0 < p) (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ centerWeight T y ∧ centerMean T y ≤ upper q e l r s z := by
  obtain ⟨w,x,W',W,ha,hb,hc,h₁,h₂,h₅,h₆,hA,hB⟩ := hd.data
  exact actual hm ha hb hc h₁ h₂ h₅ h₆ hr hA hB hp h₀ hy hz

theorem left (hm : Monotone T) (hd : Inputs (flipLaw T) b p q) (hr : Valid b e l u r s)
    (hp : 0 < p) (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ flipDensity (centerWeight T) y ∧
      flipLaw (centerMean T) y ≤ upper q e l r s z := by
  have h : Monotone (flipLaw T) := fun _ _ hh => neg_le_neg (hm (neg_le_neg hh))
  rw [←(mirror hm.measurable y).1,←(mirror hm.measurable y).2]
  exact right h hd hr hp h₀ hy hz

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZEnvReflex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference (classical)
namespace Envelope
variable {a b l u e : ℝ} {V W : ℝ → ℝ}

theorem reverse_measure (a b : ℝ) :
    (group (Ioc (-b) (-a))).map (fun x => -x) = group (Ioc a b) := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  have hn : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  have he : (fun x : ℝ => -x) ⁻¹' Ioc a b = Ico (-b) (-a) := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hs : Ico (-b) (-a) =ᵐ[classical.source] Ioc (-b) (-a) :=
    Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
  have hh := Measure.map_apply (μ:=classical.source)
    (f:=fun x : ℝ => -x) measurable_neg (measurableSet_Ioc (a:=a) (b:=b))
  have hr := Measure.restrict_map (μ:=classical.source)
    (show Measurable (fun x : ℝ => -x) from measurable_neg) (measurableSet_Ioc (a:=a) (b:=b))
  rw [hn,he,measure_congr hs] at hh
  rw [hn,he,Measure.restrict_congr_set hs] at hr
  rw [group,group,ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul,←hh,←hr]
  all_goals exact Measurable.aemeasurable (by fun_prop)

theorem reverse_packet (h : PacketData (group (Ioc a b)) V W l u e) :
    PacketData (group (Ioc (-b) (-a))) (fun x => V (-x)) (fun x => W (-x)) l u e := by
  have he : MeasurePreserving (fun x : ℝ => -x) (group (Ioc (-b) (-a))) (group (Ioc a b)) :=
    ⟨measurable_neg,reverse_measure a b⟩
  refine ⟨h.v.comp measurable_neg,h.w.comp measurable_neg,he.quasiMeasurePreserving.ae h.range,?_⟩
  have hh := integral_map (μ:=group (Ioc (-b) (-a))) 
    (show Measurable (fun x : ℝ => -x) from measurable_neg).aemeasurable ((h.v.sub h.w).pow_const 2).aestronglyMeasurable
  rw [reverse_measure] at hh
  apply le_trans _ h.err
  exact Real.sqrt_le_sqrt hh.ge

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeMatchNorm -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
theorem interior_id (hm : Moved c (refcut θ)) :
    Arc.interior (moves θ c) = moves θ c := by
  obtain ⟨h₀,_,h₁⟩ := immobile hm
  funext j
  rw [Arc.interior]
  split
  next h' => rcases h' with rfl|rfl;exact h₀.symm;exact h₁.symm
  rfl

theorem speed (hm : Moved c (refcut θ)) :
    Arc.Vcost θ (Arc.interior (moves θ c)) = V classical θ c := by
  have hi : ∀ i j, free i = free j → i = j := by decide +kernel
  have hj : ∀ i j, Arc.rank i = Arc.rank j → i = j := by decide +kernel
  have hk : ∀ i : Fin 14, i = 0 ∨ i = 13 ∨ ∃ j, Arc.rank j = i := by decide +kernel
  obtain ⟨h₀,h₇,h₁⟩ := immobile hm
  rw [interior_id hm,Arc.Vcost,V,part_squared,part_squared,same_cut,←cuts_eq]
  congr 1
  let f := fun i => Central.dens classical (refcut θ i) * (moves θ c i)^2
  have hq : ∑ j, f (Arc.rank j) = ∑ i, f i := by
    rw [←Finset.sum_image (f:=f) (s:=Finset.univ) (fun i _ j _ h => hj i j h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases hk i with rfl|rfl|⟨j,rfl⟩
    · simp [f,h₀]
    · simp [f,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  have hu : ∑ i, f i = ∑ j, f (free j) := by
    rw [←Finset.sum_image (f:=f) (s:=Finset.univ) (fun i _ j _ h => hi i j h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases free_list i with rfl|rfl|rfl|⟨j,rfl⟩
    · simp [f,h₀]
    · simp [f,h₇]
    · simp [f,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  refine (hq.trans hu).trans ?_
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hn : extreme j <;> simp [f,moves,diffcut]

theorem same_error (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026)
    (hx : x ∈ Ioc (-49.4:ℝ) 49.4) :
    Arc.raised θ (Arc.interior (moves θ c)) (Arc.label θ (moves θ c) x) x =
      anchorSignal θ c x := by
  have hl : c 0 < x := by rw [hm.1];exact hx.1
  have hr : x ≤ c ⟨12+1, by decide⟩ := by
    change x ≤ c 13
    rw [hm.2.1];exact hx.2
  let k := Arc.indexUpTo c 12 (by decide) x
  have hcell : x ∈ Ioc (c k.castSucc) (c k.succ) :=
    ⟨index_strict c 12 (by decide) hl,(Arc.index_mem c 12 (by decide) hl.le hr).2⟩
  have hc : Cuts c :=
    (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hm
  rw [same_profile,Arc.label,interior_id hm,same_displaced,reroute,anchorSignal,
      piecewise_eq hc hcell,local_eq,shifts]
  rfl

theorem error (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026) (T : ℝ → ℝ) :
    Arc.Wcost T θ (Arc.interior (moves θ c)) (Arc.label θ (moves θ c)) =
      Outer.Debit.norm classical 49.4 (anchorSignal θ c) T := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  rw [Arc.Wcost,rms,Outer.Debit.norm,←integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  have hn : ∀ᵐ x ∂classical.source, x ≠ -49.4 := by rw [ae_iff];simp
  filter_upwards [hn] with x he
  by_cases hx : x ∈ Icc (-49.4:ℝ) 49.4
  · have hx' : x ∈ Ioc (-49.4:ℝ) 49.4 := ⟨lt_of_le_of_ne hx.1 (Ne.symm he),hx.2⟩
    simp only [Arc.residualD,core_mid,Rule.coreD,indicator_of_mem hx,same_error hm hθ hx']
  simp only [Arc.residualD,core_mid,Rule.coreD,indicator_of_notMem hx]
  norm_num
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatchMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
open InlineTransfer Central Real
def lo6 (i : Bool) : ℝ := if i then 40.371522 else 40.36984
def hi6 (i : Bool) : ℝ := if i then 40.371804 else 40.37349
def lo5 : ℝ := 31.972092
def hi5 : ℝ := 31.972102
def p (i : Bool) : ℝ := if i then 3.3915e-16 else 3.3820e-16
def q (i : Bool) : ℝ := if i then 3.39315e-16 else 3.4026e-16
def rad (i : Bool) : ℝ := if i then 3.263e-12 else 4.276e-11
def pass (i : Bool) : ℝ := if i then 2.1503250588 else 0
def eps (i : Bool) : ℝ := if i then 0.000219 else 0.002748

theorem pass_ok (i : Bool) : 0 ≤ pass i ∧ rad i ≤ Fine.rad (pass i) := by
  cases i <;> constructor
  all_goals try norm_num [pass]
  all_goals
    unfold Fine.rad
    rw [add_comm,←sub_le_iff_le_add,Real.le_sqrt (by norm_num [rad]) (by norm_num)]
    norm_num [rad]

theorem floors :
    5.54339e-16 ≤ dens classical 40.37349 ∧ 5.55851e-16 ≤ dens classical 40.371804 := by
  refine ⟨le_trans ?_ (strip_floor (n:=8150094) (m:=2887081199)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8149413) (m:=2889047974)
    (by norm_num) (by decide +kernel))⟩ <;> norm_num

theorem ceil :
    dens classical 40.36984 ≤ 5.57620e-16 ∧ dens classical 40.371522 ≤ 5.56108e-16 := by
  exact ⟨strip_upper (n:=32594479) (m:=14308752588543346286072) (by norm_num)
    (by norm_num) (by decide +kernel) (by norm_num),
    strip_upper (n:=32597195) (m:=14347667909041214426661) (by norm_num)
    (by norm_num) (by decide +kernel) (by norm_num)⟩

theorem terminal_low (i : Bool) :
    p i + 3e-23 ≤ classical.source.real (Ici (hi6 i)) := by
  rw [state_noise]
  apply le_trans _ (mills67 (show 0 < hi6 i / 5 by cases i <;> norm_num [hi6])).1
  unfold series7 series6 series4
  rw [state_bell]
  obtain ⟨h₁,h₂⟩ := floors
  cases i <;> norm_num [hi6,p] at h₁ h₂ ⊢ <;> linarith only [h₁,h₂]

theorem terminal_high (i : Bool) :
    classical.source.real (Ici (lo6 i)) ≤ q i := by
  rw [state_noise]
  apply le_trans (mills67 (show 0 < lo6 i / 5 by cases i <;> norm_num [lo6])).2
  unfold series6 series4
  rw [state_bell]
  obtain ⟨h₁,h₂⟩ := ceil
  cases i <;> norm_num [lo6,q] at h₁ h₂ ⊢ <;> linarith only [h₁,h₂]

theorem terminal_mass {i : Bool} (hx : x ∈ Icc (lo6 i) (hi6 i)) :
    classical.source.real (Ioc x 49.4) ∈ Icc (p i) (q i) := by
  have ha : Antitone (fun z => classical.source.real (Ici z)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hs : x ≤ 49.4 := hx.2.trans (by cases i <;> norm_num [hi6])
  rw [LiftCost.swap_mass,subtract_mass hs]
  exact ⟨le_sub_iff_add_le.mpr ((add_le_add le_rfl tail_caps.2.le).trans
    ((terminal_low i).trans (ha hx.2))), (sub_le_self _ measureReal_nonneg).trans
    ((ha hx.1).trans (terminal_high i))⟩
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeQuadConclude -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 250000000
variable {s : Bool} {x y : ℝ}
theorem conc (s : Bool) : valid s = true ∧ ∀ j, total s j ≤ 0 := by
  cases s
  · refine ⟨ok0,?_⟩
    intro j
    cases j
    · exact check0_lo
    · exact check0_hi
    · exact check0_sq
    · exact bound_first
    · exact check0_g
    · exact once0.2.2.2.2.2.2.1
    · exact once0.2.2.2.2.2.2.2
  refine ⟨ok1,?_⟩
  intro j
  cases j
  · exact check1_lo
  · exact check1_hi
  · exact check1_sq
  · exact check1_n
  · exact check1_g
  · exact check1_n'
  exact check1_g'

theorem integral_nonpos (hx : x ∈ Icc (grid (L s)) (grid (A s)))
    (hy : y ∈ Icc (grid (B s)) (grid (R s))) (j : Col) :
    (∫ t in Ioc x y, excess s j t) ≤ 0 := by
  have he := (sum_bound x y hx hy (conc s).1 j).trans (Int.cast_nonpos.mpr ((conc s).2 j))
  rw [sumOn,integral_const_mul] at he
  apply le_of_mul_le_mul_left _ spos
  rw [mul_zero]
  exact nonpos_of_mul_nonpos_left he (by norm_num)
end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeQuadExact -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real InlineTransfer.Envelope
variable {x y : ℝ}

theorem five (hx : x ∈ Icc 31.972092 31.972102) (hy : y ∈ Icc 40.36984 40.37349) :
    Row5 (group (Ioc x y)) arc5 := by
  have hg : x ∈ Icc (grid (L false)) (grid (A false)) := by
    norm_num [L,A,grid] at hx ⊢; exact hx
  have hh : y ∈ Icc (grid (B false)) (grid (R false)) := by
    norm_num [B,R,grid] at hy ⊢; exact hy
  have hxy : x < y := by linarith only [hx.2,hy.1]
  have h := fun j => group_price hxy (integral_nonpos hg hh j)
  have h₁ := h .lo
  have h₂ := h .hi
  have h₃ := h .sq
  have h₄ := h .n
  have h₅ := h .g
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · simp only [target,eval,signal,Bool.false_eq_true,if_false,integral_neg] at h₁
    norm_num [coord,cap] at h₁ ⊢
    linarith only [h₁]
  · norm_num [target,eval,signal,coord,cap] at h₂ ⊢
    exact h₂
  · norm_num [target,eval,signal,coord,cap] at h₃ ⊢
    exact h₃
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₄ ⊢
    exact h₄
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  norm_num [target,eval,signal,level,zone,coord,cap] at h₅ ⊢
  exact h₅

theorem six (hy : y ∈ Icc 40.36984 40.37349) :
    Row6 (group (Ioc y 49.4)) arc6 := by
  have hg : y ∈ Icc (grid (L true)) (grid (A true)) := by
    norm_num [L,A,grid] at hy ⊢; exact hy
  have hh : (49.4:ℝ) ∈ Icc (grid (B true)) (grid (R true)) := by
    norm_num [B,R,grid,mem_Icc]
  have hxy : y < 49.4 := by linarith only [hy.2]
  have h := fun j => group_price hxy (integral_nonpos hg hh j)
  have h₁ := h .lo
  have h₂ := h .hi
  have h₃ := h .sq
  have h₄ := h .n
  have h₅ := h .n'
  have h₆ := h .g
  have h₇ := h .g'
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp only [target,eval,signal,if_true,integral_neg] at h₁
    norm_num [coord,cap] at h₁ ⊢
    linarith only [h₁]
  · norm_num [target,eval,signal,coord,cap] at h₂ ⊢
    exact h₂
  · norm_num [target,eval,signal,coord,cap] at h₃ ⊢
    exact h₃
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₄ ⊢
    exact h₄
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₅ ⊢
    exact h₅
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    norm_num [target,eval,signal,level,zone,coord,cap] at h₆ ⊢
    exact h₆
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  norm_num [target,eval,signal,level,zone,coord,cap] at h₇ ⊢
  exact h₇
end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeMatchRates -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
open InlineTransfer InlineTransfer.Envelope RayProof Packet Real
variable {i : Bool}

theorem mesh_ok (i : Bool) :
    Envelope.Valid (pass i) (eps i) (rates i).l (rates i).u (rates i).H (rates i).G := by
  cases i
  · exact Envelope.mesh.1
  exact Envelope.mesh.2.1

theorem rate_low (i : Bool) : (rates i).A ≤ p i*(1-(0.01704+eps i)^2/2) := by
  cases i <;> norm_num [rates,p,eps]

theorem rate_high (i : Bool) :
    q i*(1+(0.01704+eps i)^2*InlineTransfer.allowance) ≤ (rates i).B * (rates i).M := by
  have h : exp (0.123*6.62) ≤ (2259:ℝ)/1000 :=
    InlineTransfer.exp_bound 814260 2259 1000 (by decide) (by norm_num) (by decide +kernel)
  cases i <;> norm_num [rates,q,eps,InlineTransfer.allowance] at h ⊢ <;> linarith only [h]

theorem near_eq (y : ℝ) : nearDensity y = Envelope.P y := by
  unfold nearDensity Envelope.P
  split
  · rw [φ,Gaussian.normalize]; ring
  rfl

theorem terminal_D (i : Bool) (y : ℝ) :
    lowerDensity (rates i) y ≤
      Envelope.D (p i) (eps i) (rates i).l (rates i).u y y + Envelope.P y := by
  rw [lowerDensity,near_eq,Envelope.D,min_comm,φ,φ,Gaussian.normalize,
    Gaussian.normalize,←mul_min_of_nonneg _ _ Gaussian.norm_pos.le,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (rate_low i)
    (mul_nonneg Gaussian.norm_pos.le (le_min (Wpos _ _).le (Wpos _ _).le))) le_rfl

theorem terminal_B (i : Bool) (y : ℝ) :
    Envelope.B (q i) (eps i) (rates i).l y ≤ farUpper (rates i) y := by
  rw [farUpper,φ,Gaussian.normalize,Envelope.B]
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate_high i)
    (mul_nonneg Gaussian.norm_pos.le (Wpos _ _).le))
  exact le_of_eq (by ring)

theorem upper_bound (i : Bool) (y : ℝ) :
    Envelope.upper (q i) (eps i) (rates i).l (rates i).H (rates i).G y ≤
    upperMean (rates i) y := by
  rw [upperMean,Envelope.upper,near_eq]
  split
  next h =>
    have hp : 0 < Envelope.P y := Envelope.P_pos (by linarith only [h])
    have hd : 0 < B (q i) (eps i) (rates i).l y := by
      have hq : 0 < q i := by cases i <;> norm_num [q]
      have hg := Gaussian.norm_pos
      have hw := Wpos y (rates i).l
      unfold Envelope.B InlineTransfer.allowance
      positivity
    exact sub_le_sub_left (div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr (rates_ok i).2.2.2.2.2.1) hp.le)
      (add_pos hp hd) (add_le_add le_rfl (terminal_B i y))) _
  exact le_rfl

end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatchCuts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
open InlineTransfer Central Real Outer.Local13 Outer.Rows
open InlineTransfer.Envelope
variable {w : ℝ} {i : Bool}

theorem root5 (i : Bool) : rad i / sqrt 1.05e-10 ≤ 0.0000042 := by
  have hl : 1.024e-5 ≤ sqrt 1.05e-10 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  cases i <;> norm_num [rad] at hl ⊢ <;> linarith only [hl]

theorem root6 (i : Bool) :
    rad i / sqrt 5.55e-16 ≤ if i then (0.0001386:ℝ) else 0.001816 := by
  have hl : 2.355e-8 ≤ sqrt 5.55e-16 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  cases i <;> norm_num [rad] at hl ⊢ <;> linarith only [hl]

theorem cut_norm {F R : ℝ} {ι : Type} [Fintype ι] {f v : ι → ℝ} {d : ℝ}
    (hf : ∀ j, 0 < f j) (hF : 0 < F) (j : ι) (hj : F ≤ f j)
    (hs : (∑ t, f t * v t^2) ≤ d^2) (hb : Fine.size d w ≤ R) :
    |v j| ≤ R / sqrt F := by
  have hh := (Finset.single_le_sum (f:=fun t => f t * v t^2)
    (fun t _ => mul_nonneg (hf t).le (sq_nonneg _)) (Finset.mem_univ j)).trans hs
  rw [le_div_iff₀ (Real.sqrt_pos.2 hF)]
  apply le_trans _ hb
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs,Real.sq_sqrt hF.le]
  linarith only [hh,mul_le_mul_of_nonneg_right hj (sq_nonneg (v j)),sq_nonneg w]

theorem switch_range (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ rad i) (s : Bool) :
    |c (cutIndex 4 s)| ∈ Icc lo5 hi5 ∧ |c (cutIndex 5 s)| ∈ Icc (lo6 i) (hi6 i) := by
  have hh {j : Fin 6} {F : ℝ} (hF : 0 < F) (hd : F ≤ dens classical (pinnedCut j s θ))
      (he : ∃ z, cutIndex j s = free z) :
      |c (cutIndex j s)-pinnedCut j s θ| ≤ rad i / sqrt F := by
    obtain ⟨z,hz⟩ := he
    change F ≤ dens classical (refcut θ (cutIndex j s)) at hd
    change |c (cutIndex j s)-refcut θ (cutIndex j s)| ≤ _
    rw [hz] at hd ⊢
    exact cut_norm (LiftCost.free_floor (θ:=θ)) hF z hd (Lift13.squared classical θ c).symm.le hr
  have hd (j : Fin 6) (z : ℝ) :
      |(|z| - anchorCut j)| ≤ |z-pinnedCut j s θ|+5.1e-8 := by
    rw [←signed_abs j s]
    exact (abs_abs_sub_abs_le _ _).trans
      ((abs_sub_le z (pinnedCut j s θ) (signedCut j s)).trans
        (add_le_add le_rfl (nominal_distance hθ j s)))
  have h₁ := (hd 4 (c (cutIndex 4 s))).trans
    (add_le_add ((hh (by norm_num) (nominal_floors hθ s).1.le
      (by cases s <;> decide +kernel)).trans (root5 i)) le_rfl)
  have h₂ := (hd 5 (c (cutIndex 5 s))).trans
    (add_le_add ((hh (by norm_num) (nominal_floors hθ s).2
      (by cases s <;> decide +kernel)).trans (root6 i)) le_rfl)
  rw [cut_eq,abs_le] at h₁ h₂
  have hu : cutNat 4 = 31972096890738547893227906874440850 := by decide +kernel
  have hv : cutNat 5 = 40371663110923566403157801297064190 := by decide +kernel
  rw [hu] at h₁
  rw [hv] at h₂
  cases i <;> norm_num [lo5,hi5,lo6,hi6,mem_Icc] at h₁ h₂ ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem ranges (hm : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ rad i) :
    (c 11 ∈ Icc lo5 hi5 ∧ c 12 ∈ Icc (lo6 i) (hi6 i)) ∧
    (-c 2 ∈ Icc lo5 hi5 ∧ -c 1 ∈ Icc (lo6 i) (hi6 i)) := by
  have ha : |c 2| ∈ Icc lo5 hi5 ∧ |c 1| ∈ Icc (lo6 i) (hi6 i) := switch_range hθ hr false
  have hb : |c 11| ∈ Icc lo5 hi5 ∧ |c 12| ∈ Icc (lo6 i) (hi6 i) := switch_range hθ hr true
  have hp := (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hm
  have h₁ : c 1 ≤ 0 := (hp 1).2.trans (by
    rw [show top 1 = -39760 by decide +kernel];norm_num [coord])
  have h₂ : c 2 ≤ 0 := (hp 2).2.trans (by
    rw [show top 2 = -31470 by decide +kernel];norm_num [coord])
  have h₃ : 0 ≤ c 11 := le_trans (by
    rw [show bottom 11 = 31470 by decide +kernel];norm_num [coord]) (hp 11).1
  have h₄ : 0 ≤ c 12 := le_trans (by
    rw [show bottom 12 = 39760 by decide +kernel];norm_num [coord]) (hp 12).1
  rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at ha
  rw [abs_of_nonneg h₃,abs_of_nonneg h₄] at hb
  exact ⟨hb,ha⟩

end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatchControl -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open InlineTransfer Outer.Local13
namespace Match
open InlineTransfer.Envelope
variable {a d b : ℝ}

theorem centers (θ : ℝ) (k : Fin 4) :
    LiftCost.center θ k = phaseCenter θ (LiftCost.row k) := by
  let i := LiftCost.row k
  have he : ∀ j : Fin 13, Outer.Local13.constant j = coeffRow j 0 := by decide +kernel
  rw [LiftCost.center,Outer.Local13.value,he,curves _ (((same_tables i).2 0).2.1)]
  rfl

/-- The conditional packet laws give zero mass to each moving endpoint.
    The interval convention here is open on the left, closed on the right. -/
theorem located (hm : Moved c (refcut θ)) (hc : InCells T θ (moves θ c))
    (hl : EndCell (flipLaw T) (-(hi θ (moves θ c) 0)) a)
    (hr : EndCell T (lo θ (moves θ c) 12) d)
    (k : Fin 4) : LiftCost.Located θ c T k := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  have hn : ∀ᵐ x ∂classical.source, x ≠ c (LiftCost.row k).succ := by
    rw [ae_iff]
    simp
  have hd : LiftCost.law c k ≪ classical.source := cond_absolutelyContinuous
  filter_upwards [ae_cond_mem (μ:=classical.source)
    (show MeasurableSet (LiftCost.region c k) from measurableSet_Ioc),
      hn.filter_mono hd.ae_le] with x hx he
  have hs : x ∈ Ioo (c (LiftCost.row k).castSucc) (c (LiftCost.row k).succ) :=
    ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
  have inner (j : Fin 4) (hj : Inner (LiftCost.row j))
      (hy : x ∈ Ioo (c (LiftCost.row j).castSucc) (c (LiftCost.row j).succ)) :
      |T x-LiftCost.center θ j| ≤ 0.45 := by
    rw [centers]
    exact (hc _ hj _ (by rw [lo,hi,reroute];exact hy)).2.le.trans (by norm_num)
  fin_cases k
  · rw [if_pos (by decide)]
    change ((-1:ℤ):ℝ)*T x ∈ Icc 44.49 45.20
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
    change c 0 < x ∧ x < c 1 at hs
    have hb := hl.band (-x) (by
      rw [hi,reroute]
      change -c 1 < -x ∧ -x < 49.4
      rw [hm.1] at hs
      exact ⟨neg_lt_neg hs.2,by linarith only [hs.1]⟩)
    rw [flipLaw,neg_neg] at hb
    exact ⟨hl.anchor.1.trans hb.1,hb.2.trans (by linarith only [hl.anchor.2])⟩
  · rw [if_neg (by decide)]
    exact inner 1 (by unfold Inner;decide) hs
  · rw [if_neg (by decide)]
    exact inner 2 (by unfold Inner;decide) hs
  rw [if_pos (by decide)]
  change ((1:ℤ):ℝ)*T x ∈ Icc 44.49 45.20
  rw [Int.cast_one,one_mul]
  change c 12 < x ∧ x < c 13 at hs
  rw [hm.2.1] at hs
  have hb := hr.band x (by rw [lo,reroute];exact hs)
  exact ⟨hr.anchor.1.trans hb.1,hb.2.trans (by linarith only [hr.anchor.2])⟩

theorem norm_id (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026) (T : ℝ → ℝ) :
    radius T θ (moves θ c) = Fine.size (V classical θ c) (Transport.W θ c T) := by
  rw [radius,speed hm,error hm hθ]
  rfl

theorem control (ht : T ∈ classical.canonical) (hm : Moved c (refcut θ))
    (he : Entry T θ (moves θ c) a d) (hb : 0 ≤ b)
    (hp : radius T θ (moves θ c) ≤ Fine.rad b) :
    Control θ c T b := by
  obtain ⟨hg,hc,hl,hr⟩ := he.cells ht
  rw [norm_id hm (hg.phase.trans (by norm_num))] at hp
  have ha := (canonical_policy ht).adm
  exact ⟨hg.phase,hm,hg.smallV,ha.sig,Transport.signal_lp ha,hb,hp,located hm hc hl hr⟩
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeBoundData -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Reference Outer Local13 Debit Rows.Thirteen Rebase LiftCost Remote
variable {θ b p q : ℝ} {c : Fin 14 → ℝ} {T : ℝ → ℝ}

structure Measured (w x p q : ℝ) : Prop where
  fifth : Row5 (group (Ioc w x)) arc5
  sixth : Row6 (group (Ioc x 49.4)) arc6
  terminal : classical.source.real (Ioc x 49.4) ∈ Icc p q

theorem positions (h : Control θ c T b) :
    (-49.4 < c 11 ∧ c 11 ≤ c 12 ∧ c 12 ≤ 49.4) ∧
    (-49.4 < -c 2 ∧ -c 2 ≤ -c 1 ∧ -c 1 ≤ 49.4) := by
  have hc := (Local13.family (small_argument (h.phase_near.trans (by norm_num)))).cuts _ h.moved
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith only [cell_length hc j]
  have hl : 3 < c 1-c 0 := cell_length hc 0
  have hu : 3 < c 13-c 12 := cell_length hc 12
  have h₁ : c 0 = -49.4 := h.moved.1
  have h₂ : c 13 = 49.4 := h.moved.2.1
  refine ⟨⟨?_,hm (by decide),?_⟩,?_,neg_le_neg (hm (by decide)),?_⟩ <;>
    linarith only [h₁,h₂,hl,hu,hm (show (1:Fin 14) ≤ 11 by decide),
      hm (show (2:Fin 14) ≤ 12 by decide)]

theorem control_right (h : Control θ c T b) (hd : Measured (c 11) (c 12) p q) :
    Inputs T b p q := by
  obtain ⟨ha,hb,hc⟩ := (positions h).1
  have hh := raw3 h
  have hj := raw2 h
  rw [show (0.6:ℝ) = 0.60 by norm_num] at hj
  rw [h.moved.2.1] at hh
  exact ⟨c 11,c 12,arc5,arc6,ha,hb,hc,hd.fifth,hd.sixth,hj,hh,
    lower_mass h.moved h.phase_near h.size h.pass 2,hd.terminal⟩

theorem control_left (h : Control θ c T b) (hd : Measured (-c 2) (-c 1) p q) :
    Inputs (flipLaw T) b p q := by
  obtain ⟨ha,hb,hc⟩ := (positions h).2
  have hh := reverse_packet (raw0 h)
  have hi := reverse_packet (raw1 h)
  rw [show (0.6:ℝ) = 0.60 by norm_num] at hi
  simp only [h.moved.1,neg_neg] at hh
  simp only [neg_neg] at hi
  have hm : 8.05e-11 ≤ classical.source.real (Ioc (c 1) (c 2)) :=
    lower_mass h.moved h.phase_near h.size h.pass 1
  rw [reflect_mass,←swap_mass] at hm
  exact ⟨-c 2,-c 1,arc5,arc6,ha,hb,hc,hd.fifth,hd.sixth,hi,hh,hm,hd.terminal⟩

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14ParamRows61_T -/
@[expose] public section

/- Isolated 6.1 bridge. Phase.RowsMatch is explicit. No import of V14PhaseVerified. -/

-- Source: V14BridgeCertifiedRows.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Allocation SplitTotals
variable {S : ℝ → ℝ}
end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixPhysical.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof
variable {S : ℝ → ℝ}






end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixCertified.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof SplitTotals
variable {S : ℝ → ℝ}

/-- The two-stage posterior inequalities and the price tests are stated
    separately. The latter have no optimizer in their quantifiers. -/
def grade (r : ℝ) := decide (r ≤ 3.263e-12)





end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixBenchmark.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof
variable {S : ℝ → ℝ}




end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatchPosterior.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Trace Gain MatrixProof Allocation SplitTotals RayProof
open InlineTransfer InlineTransfer.Envelope
open Wits.Gaussian.V14.Inward.Reach.Joint.Match
namespace MomentProof
variable {a d w : ℝ} {i : Bool}

/-- These are fixed, reference-only one-dimensional moment inequalities.
    The variables are endpoints of integration, not an optimal policy. -/
def MomentRows :=
  (∀ x y, x ∈ Icc lo5 hi5 → y ∈ Icc (lo6 false) (hi6 false) →
    Row5 (group (Ioc x y)) arc5) ∧
  (∀ y, y ∈ Icc (lo6 false) (hi6 false) →
    Row6 (group (Ioc y 49.4)) arc6)

theorem measured (hh : MomentRows) (hx : x ∈ Icc lo5 hi5) (hy : y ∈ Icc (lo6 i) (hi6 i)) :
    Measured x y (p i) (q i) := by
  have hs : y ∈ Icc (lo6 false) (hi6 false) :=
    ⟨le_trans (by cases i <;> norm_num [lo6]) hy.1,hy.2.trans (by cases i <;> norm_num [hi6])⟩
  exact ⟨hh.1 x y hx hs,hh.2 y hs,terminal_mass hy⟩

theorem two_sides (ht : T ∈ classical.canonical) (hm : Moved c (refcut θ))
    (he : Entry T θ (moves θ c) a d) (hh : MomentRows)
    (hr : radius T θ (moves θ c) ≤ rad i) (s : Bool) : bands s T i := by
  have hc := control ht hm he (pass_ok i).1 (hr.trans (pass_ok i).2)
  rw [norm_id hm (show |θ-pinned| ≤ 0.00026 from hc.phase_near.trans (by norm_num))] at hr
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ranges hm hc.phase_near hr
  have hp : 0 < p i := by cases i <;> norm_num [p]
  have ht' := mono_choice classical.Kpos (canonical_policy ht).opt
  intro z hz
  have hy : dir s z ∈ Icc (dir s z) (dir s z) := ⟨le_rfl,le_rfl⟩
  refine ⟨(terminal_D i (dir s z)).trans ?_,le_trans ?_ (upper_bound i (dir s z))⟩
  · cases s
    · have h := (Envelope.left ht' (control_left hc (measured hh h₃ h₄)) (mesh_ok i) hp
        hz.1 hy hz.2).1
      change _ ≤ innerObs classical TwoPass.D T (- -z) at h
      rwa [neg_neg] at h
    exact (Envelope.right ht' (control_right hc (measured hh h₁ h₂)) (mesh_ok i) hp
      hz.1 hy hz.2).1
  cases s
  · have h := (Envelope.left ht' (control_left hc (measured hh h₃ h₄)) (mesh_ok i) hp
      hz.1 hy hz.2).2
    change -innerFit classical TwoPass.D T (- -z) ≤ _ at h
    rwa [neg_neg] at h
  exact (Envelope.right ht' (control_right hc (measured hh h₁ h₂)) (mesh_ok i) hp
    hz.1 hy hz.2).2


end MomentProof
end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixReduction.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof RayProof.Signal
variable {S : ℝ → ℝ}

def GridTests :=
  Grid false 2.1503250588e-23 ∧ Grid true 2.1557988283e-23


end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgePairFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint
variable {S h : ℝ → ℝ}

theorem grid_from_areas (hc : MassCaps) (hn : FloorTests) : GridTests :=
  ⟨from_areas hc hn.1, from_areas hc hn.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeCapFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint
variable {S h : ℝ → ℝ}

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeAreaFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint.Source
variable {S h : ℝ → ℝ}

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeNoPosteriorAssumption.lean

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint.Source
variable {S h : ℝ → ℝ}

theorem moments_verified : MomentProof.MomentRows :=
  ⟨fun _ _ h k => CheckedQuad.five h k,fun _ h => CheckedQuad.six h⟩


end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end
end
