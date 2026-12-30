/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.AffineRigidity
public import Wits.Central
public import Wits.GainInverse
public import Wits.GainMass
public import Wits.GaussianRisk
public import Wits.Projection
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterTangent
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14BridgeCoreDyadic
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V14BridgePhaseDrift
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast

public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14OuterFamily13
public import WitsBenchmark.V14OuterNominalStart
public import WitsBenchmark.V14OuterSelected


/- Source module: V14BridgeStripInverse -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Wits.Dual
variable {a b l r : ℝ}

/-- Right continuity and the full support of the Gaussian rule out exceptions
    at interior points. This also works at a left endpoint if the cell is nonempty. -/
theorem cell_point (ht : T ∈ classical.canonical)
    (ha : ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc l r)
    (hx : x ∈ Ico a b) : T x ∈ Icc l r := by
  rw [Outer.Rows.cellLaw,ae_restrict_iff' measurableSet_Ioc] at ha
  by_contra hn
  have he := (ht.2.2 x).eventually (isClosed_Icc.isOpen_compl.mem_nhds hn)
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hz : classical.source (Ioo x (min b u)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ha)
    intro z hz
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz.2
    exact fun hf => hs (show z ∈ Ioo x u from ⟨hz.1,h₂⟩) (hf ⟨hx.1.trans_lt hz.1,h₁.le⟩)
  have h0 := gaussianReal_absolutelyContinuous' 0 classical.Vpos hz
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at h0
  exact not_le_of_gt (sub_pos.mpr (lt_min hx.2 hu)) h0

def state (T : ℝ → ℝ) := inverseState (0.04:ℝ) (R (classical.fit T))

theorem state_identity (ht : T ∈ classical.canonical) (x : ℝ) :
    state T (T x) = x := by
  have h := (classical.branch_conditions ht x).1
  rw [show classical.k^2 = 0.04 by change ((1:ℝ)/5)^2 = 0.04;norm_num] at h
  rw [state,inverseState]
  linarith only [h]

theorem analytic_row (ht : T ∈ classical.canonical) (y : ℝ) :
    AnalyticAt ℝ (R (classical.fit T)) y := by
  obtain ⟨s,hs,rfl⟩ := classical.canonical_stream ht
  rw [(classical.in_canonical hs).2]
  exact classical.signal_analytic_risk _ _

def bending (T : ℝ → ℝ) (l r : ℝ) :=
  ∀ y ∈ Icc l r, 0.92 ≤ deriv (deriv (R (classical.fit T))) y / 2

theorem state_rate (ht : T ∈ classical.canonical) (hh : bending T l r)
    (hy : y ∈ Icc l r) : 24 ≤ deriv (state T) y := by
  have h := ((analytic_row ht y).deriv).differentiableAt.hasDerivAt
  have he : HasDerivAt (state T) (1+(2*0.04)⁻¹*deriv (deriv (R (classical.fit T))) y) y :=
    (hasDerivAt_id' y).add (h.const_mul (2*0.04)⁻¹)
  rw [he.deriv]
  linarith only [hh y hy]

theorem estimate (ht : T ∈ classical.canonical) (hh : bending T l r)
    {u w : ℝ} (hu : u ∈ Icc l r) (hw : w ∈ Icc l r) (h : u < w) :
    24*(w-u) ≤ state T w-state T u := by
  have hd : Differentiable ℝ (state T) :=
    fun y => (analytic_state 0.04 (analytic_row ht) y).differentiableAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (state T) (deriv (state T)) h
    hd.continuous.continuousOn (fun z _ => (hd z).hasDerivAt)
  have hz := state_rate ht hh (show y ∈ Icc l r from
    ⟨hu.1.trans hy.1.le, hy.2.le.trans hw.2⟩)
  rw [he] at hz
  rw [le_div_iff₀ (sub_pos.mpr h)] at hz
  exact hz

/-- This formulation does not require a priori continuity, differentiability,
    or even the absence of switches inside the cell. -/
theorem regular_cell (ht : T ∈ classical.canonical)
    (ha : ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc l r)
    (hh : bending T l r) : slope T a b := by
  intro x hx
  have hx' := cell_point ht ha (show x ∈ Ico a b from ⟨hx.1.le,hx.2⟩)
  have hc : ContinuousAt T x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    intro y hy
    obtain ⟨hy₀,hy₁⟩ := lt_min_iff.mp hy
    have hy' : y ∈ Ioo a b := hb hy₀
    have hw := cell_point ht ha (show y ∈ Ico a b from ⟨hy'.1.le,hy'.2⟩)
    rw [Real.dist_eq,abs_lt] at hy₁ ⊢
    rcases lt_trichotomy (T y) (T x) with hl|hl|hl
    · have hj := estimate ht hh hw hx' hl
      rw [state_identity ht,state_identity ht] at hj
      constructor <;> linarith only [hy₁.1,hε,hl,hj]
    · rw [hl]; constructor <;> linarith only [hε]
    · have hj := estimate ht hh hx' hw hl
      rw [state_identity ht,state_identity ht] at hj
      constructor <;> linarith only [hy₁.2,hε,hl,hj]
  have h₁ := state_rate ht hh hx'
  have h₂ : 0 < deriv (state T) (T x) := lt_of_lt_of_le (by norm_num) h₁
  have hd : HasDerivAt (state T) (deriv (state T) (T x)) (T x) :=
    (analytic_state 0.04 (analytic_row ht) (T x)).differentiableAt.hasDerivAt
  have hf := hd.of_local_left_inverse hc h₂.ne' (Eventually.of_forall (state_identity ht))
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.deriv,abs_of_pos (inv_pos.mpr h₂)]
  exact (inv_anti₀ (by norm_num) h₁).trans (by norm_num)
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14OuterLocal13Family -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Local13
open Rows.Thirteen

theorem allCuts : Checked cuts := by decide +kernel
theorem allGaps : GapCheck constant := by decide +kernel

theorem terminal_offset {t : ℝ} (h : |t| ≤ 0.75) :
    12.73 < location 2 t - value 0 t ∧ 12.73 < value 12 t - location 11 t := by
  constructor
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=cuts 2) (D:=constant 0) (m:=127300) h (by decide +kernel))
    norm_num
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=constant 12) (D:=cuts 11) (m:=127300) h (by decide +kernel))
    norm_num

theorem family {t : ℝ} (h : |t| ≤ 0.75) : Family cells t (fun i => location i t) := by
  refine ⟨fun _ hc => moved_bounds h hc allCuts,nominal_width h,?_,
    gaps h allGaps,outer_gaps h,terminal_offset h⟩
  intro i z hz
  apply deviation i (by linarith)
  exact hz.trans (by norm_num [cellB,Axis.value])

end Local13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14BridgeStripTraces -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b A : ℝ}

def upperTrace (T : ℝ → ℝ) (b : ℝ) := sSup (T '' Iio b)
def traces (T : ℝ → ℝ) (a b A : ℝ) :=
  A-0.57 ≤ T a ∧ upperTrace T b ≤ A+0.57 ∧ bending T (T a) (upperTrace T b)

theorem ordered_policy (ht : T ∈ classical.canonical) : Monotone T := by
  have h := (Remote.canonical_policy ht).opt
  exact monotone_iff_forall_lt.mpr (fun x y hx => ordered classical.Kpos hx (h x) (h y))

theorem trace_range (ht : T ∈ classical.canonical) (hx : x ∈ Ioo a b) :
    T x ∈ Icc (T a) (upperTrace T b) := by
  have hm := ordered_policy ht
  refine ⟨hm hx.1.le, le_csSup ?_ (mem_image_of_mem _ hx.2)⟩
  refine ⟨T b,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hm (le_of_lt hu)

theorem trace_mass (ht : T ∈ classical.canonical) :
    ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc (T a) (upperTrace T b) := by
  rw [Outer.Rows.cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall (fun _ h => trace_range ht h)

theorem central_width (hb : |θ-pinned| ≤ 0.00026) (hc : Moved c (refcut θ))
    (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    c i.succ - c i.castSucc ≤ 7.89 := by
  have hl : Cuts c :=
    (Outer.Local13.family (small_argument (hb.trans (by norm_num)))).cuts c hc
  have h : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
      top i.succ - bottom i.castSucc ≤ 7890 := by decide +kernel
  have h₁ : (top i.succ:ℝ) - (bottom i.castSucc:ℝ) ≤ 7890 := by exact_mod_cast h i hi hj
  have h₂ := (hl i.succ).2
  have h₃ := (hl i.castSucc).1
  unfold Outer.Rows.coord at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem trace_diameter (ht : T ∈ classical.canonical) (h : traces T a b A)
    (hw : b-a ≤ 7.89) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    T x - T y ≤ 0.32875 := by
  rcases le_or_gt (T x) (T y) with he|he
  · linarith only [he]
  have hm := estimate ht h.2.2 (trace_range ht hy) (trace_range ht hx) he
  rw [state_identity ht,state_identity ht] at hm
  linarith only [hm,hx.2,hy.1,hw]

theorem trace_cell (ht : T ∈ classical.canonical) (h : traces T a b A)
    (hw : b-a ≤ 7.89) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) T A ∧ slope T a b := by
  refine ⟨?_,regular_cell ht (trace_mass ht) h.2.2⟩
  rw [Outer.Rows.Core,Outer.Rows.cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨?_,T '' Ioo a b,?_,?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall (fun y hy => ?_)
    have ht' := trace_range ht hy
    rw [abs_le]
    constructor <;> linarith only [ht'.1,ht'.2,h.1,h.2.1]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (trace_diameter ht h hw hx hy).trans (by norm_num)
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun y hy => mem_image_of_mem _ hy)
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end
