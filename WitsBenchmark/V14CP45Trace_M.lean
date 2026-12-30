/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol
public import WitsBenchmark.PracFlow

public import WitsBenchmark.PracInSlope246
public import WitsBenchmark.PracInStop
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.BoxActual
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.V14SavingCaps
public import WitsBenchmark.V14GeoEffortBound
public import WitsBenchmark.PracRebase
public import WitsBenchmark.V14SavingOuterTieTables
public import WitsBenchmark.PracUncutGap
public import WitsBenchmark.V14SavingKnot

public import WitsBenchmark.V14SavingFirstGrid
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth
public import WitsBenchmark.V14SavingNearLimits
public import WitsBenchmark.V14SavingNearInduction

public import WitsBenchmark.V14SavingOuterGate

public import WitsBenchmark.V14SavingOuterTiltPrice
public import WitsBenchmark.V14SavingRows
public import WitsBenchmark.V14SavingOuterEnvelopeTwo
public import WitsBenchmark.V14SavingOuterSelection
public import WitsBenchmark.PracHarm






/- Source module: V14SavingSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {G : ℝ → ℝ}
def gain (f G : ℝ → ℝ) (u x : ℝ) :=
  f u+0.04*(u-x)^2-Wits.row 0.04 f x (G x)

theorem derivative (hf : Forced f) (hg : DifferentiableAt ℝ G x)
    (ho : Wits.Opt 0.04 f x (G x)) :
    HasDerivAt (gain f G u) (0.08*(G x-u)) x := by
  have h0 := (hf.diff (G x)).hasDerivAt.comp x hg.hasDerivAt
  have h1 := (((hg.hasDerivAt.sub (hasDerivAt_id' x)).pow 2).const_mul (0.04:ℝ)).add h0
  have h2 := ((((hasDerivAt_id' x).const_sub u).pow 2).const_mul (0.04:ℝ)).const_add (f u)
  have h3 := Wits.stationary ho (hf.diff _).hasDerivAt
  refine HasDerivAt.congr_deriv (h2.sub h1) ?_
  simp only [Nat.add_one_sub_one,Nat.cast_ofNat,pow_one,Pi.sub_apply]
  linear_combination -deriv G x * h3

theorem integral_estimate (hf : Forced f)
    (hg : ∀ x ∈ Icc r b, DifferentiableAt ℝ G x ∧ deriv G x < 0.087)
    (ho : ∀ x ∈ Icc r b, Wits.Opt 0.04 f x (G x))
    (he : G r = u) (hx : x ∈ Icc r b) :
    gain f G u x ≤ 0.04*0.087*(x-r)^2 := by
  let F := fun t => gain f G u t-0.04*0.087*(t-r)^2
  let D := fun t => 0.08*(G t-u)-0.08*0.087*(t-r)
  have hd (t : ℝ) (ht : t ∈ Icc r b) : HasDerivAt F (D t) t := by
    have h1 := derivative (u:=u) hf (hg t ht).1 (ho t ht)
    have h2 := ((((hasDerivAt_id' t).sub_const r).pow 2).const_mul (0.04*0.087:ℝ))
    convert h1.sub h2 using 1
    unfold D
    norm_num
    ring
  have h₀ : F r = 0 := by unfold F gain Wits.row;rw [he];ring
  suffices h : F x ≤ F r by rw [h₀] at h; exact sub_nonpos.mp h
  rcases hx.1.eq_or_lt with h|h
  · rw [h]
  have hsub : Icc r x ⊆ Icc r b := Icc_subset_Icc le_rfl hx.2
  have hc : ContinuousOn F (Icc r x) :=
    fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope F D h hc
    (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
  have hsub' : Icc r z ⊆ Icc r b := Icc_subset_Icc le_rfl (hz.2.le.trans hx.2)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope G (deriv G) hz.1
    (fun t ht => (hg t (hsub' ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hg t (hsub' (Ioo_subset_Icc_self ht))).1.hasDerivAt)
  have hl := (hg y (hsub' (Ioo_subset_Icc_self hy))).2
  rw [hy',he,div_lt_iff₀ (sub_pos.mpr hz.1)] at hl
  have hn : D z ≤ 0 := by unfold D;linarith only [hl]
  rw [hz',div_le_iff₀ (sub_pos.mpr h)] at hn
  linarith only [hn]

theorem radius_loss (h : V+0.04*w^2-0.04*0.087*(D+w)^2 ≤ y) :
    V-0.00384*D^2 ≤ y := by
  linarith only [h,sq_nonneg (913*w-87*D),sq_nonneg D]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: PracInSlope219 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path219 : Route [3769, 3794, 3819, 3844, 3870, 3897, 3924, 3951, 3979, 4007, 4036, 4066, 4096, 4127, 4158, 4190, 4222, 4256, 4290, 4325, 4360, 4397, 4434, 4472, 4511, 4551, 4592, 4634, 4677, 4721, 4767, 4814, 4861, 4910, 4961, 5013, 5066, 5122, 5178, 5237, 5297, 5359, 5423, 5489, 5557, 5627, 5700, 5775, 5852, 5933, 6015, 6103, 6197, 6298, 6405, 6516, 6632, 6752, 6877, 7007, 7143, 7286, 7437, 7595, 7762, 7940, 8128, 8327, 8539, 8766, 9007, 9265, 9540, 9835, 10151, 10491, 10855, 11246, 11667, 12120, 12593, 13078, 13575, 14085, 14607, 15140, 15685, 16239, 16804, 17377, 17960, 18550, 19147, 19751, 20360, 20974, 21591, 22212, 22835, 23459, 24087, 24719, 25356, 25996, 26640, 27286, 27935, 28586, 29239, 29894, 30549, 31206, 31863, 32520, 33178, 33836, 34494, 35151, 35808, 36464, 37119, 37773, 38426, 39078, 39729, 40379, 41027, 41674, 42319] ⟨4200,660,19,25⟩ 42089 8 ⟨-203,258,833⟩ 4746 84306 := by
  have h0 := start_run (q:=42089) knot219_0 (by decide +kernel)
  have h1 := move_run h0 knot219_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot219_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot219_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot219_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot219_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot219_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot219_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot219_8 (by decide +kernel) (by decide +kernel)
  exact h8

theorem slope219 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.9:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  have ha := use_heights _ (Rise.physical219 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes219.map Rise.Attempt.c = [3769, 3794, 3819, 3844, 3870, 3897, 3924, 3951, 3979, 4007, 4036, 4066, 4096, 4127, 4158, 4190, 4222, 4256, 4290, 4325, 4360, 4397, 4434, 4472, 4511, 4551, 4592, 4634, 4677, 4721, 4767, 4814, 4861, 4910, 4961, 5013, 5066, 5122, 5178, 5237, 5297, 5359, 5423, 5489, 5557, 5627, 5700, 5775, 5852, 5933, 6015, 6103, 6197, 6298, 6405, 6516, 6632, 6752, 6877, 7007, 7143, 7286, 7437, 7595, 7762, 7940, 8128, 8327, 8539, 8766, 9007, 9265, 9540, 9835, 10151, 10491, 10855, 11246, 11667, 12120, 12593, 13078, 13575, 14085, 14607, 15140, 15685, 16239, 16804, 17377, 17960, 18550, 19147, 19751, 20360, 20974, 21591, 22212, 22835, 23459, 24087, 24719, 25356, 25996, 26640, 27286, 27935, 28586, 29239, 29894, 30549, 31206, 31863, 32520, 33178, 33836, 34494, 35151, 35808, 36464, 37119, 37773, 38426, 39078, 39729, 40379, 41027, 41674, 42319] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,660,19,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,660,19,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,660,19,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.42089:ℝ) = hurdle 42089 by norm_num [hurdle]]
  exact finish_run path219 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming
end

/- Source module: V14SavingOuterTieEffort -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {D V : ℝ}

def trunk (p : Parameters) (a b d D : ℝ) :=
  0.04*(rightEffort p b D+leftEffort p a d)

theorem trial_lower (hp : p.σ=5) (hr : r ∈ Icc a b) (hu : u-r ∈ Icc d D) (hd : 0 ≤ d) :
    trunk p a b d D ≤
      0.04*(∫ x, (x-r-(u-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  rw [both_halves,trunk]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · apply le_trans _ (cond_le (r:=r) (right_integrable p r D)
      (right_integrable p r (u-r)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_left hu.2 _) le_rfl) _))
    exact le_trans (trial_right hp b (hd.trans (hu.1.trans hu.2))).symm.le
      (cond_increase hp hr.2 (rightUp _) (right_integrable p _ _) (right_integrable p _ _))
  rw [← trial_left hp a hd]
  exact (left_order hp hr.1 _).trans (cond_le (left_integrable p r d)
    (left_integrable p r (u-r)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_right hu.1 _) le_rfl) _))

theorem price_exact (ht : T ∈ p.canonical) (r u : ℝ) :
    R (p.fit T) u + 0.04*(∫ x, (x-r-(u-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) -
      Saving.E p r (Saving.A (R (p.fit T)) T r u) =
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have h₀ : (fun x => Saving.A (R (p.fit T)) T r u (x-r)) =
      fun x => R (p.fit T) u+0.04*(x-r-(u-r))^2-costAt p T x := by
    funext x
    rw [Saving.A,add_sub_cancel,costAt]
    ring
  have hi := (whole_integrable p r (u-r)).const_mul (0.04:ℝ)
  have hh : Integrable (fun x => R (p.fit T) u + 0.04*(x-r-(u-r))^2) p.source :=
    (integrable_const _).add hi
  have hj : Integrable (costAt p T) p.source := row_int ht.1 0.04
  rw [Saving.E,h₀,conditional_formula,conditional_formula,conditional_formula,
    integral_sub hh.integrableOn hj.integrableOn,
    integral_add (integrable_const _) hi.integrableOn,integral_const_mul,
    setIntegral_const,smul_eq_mul]
  have he := tpos p r
  rw [sub_div,add_div,show p.source.real (Ioi r) = tail p r from rfl,
    mul_div_cancel_left₀ _ he.ne']
  ring

theorem from_savings (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hr : r ∈ Icc a b)
    (hu : u-r ∈ Icc d D) (hd : 0 ≤ d) (hD : D ≤ 32)
    (hl : l ≤ r) (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (B : ℕ → ℝ) (hB : ∀ i ≤ 320, Saving.A (R (p.fit T)) T r u (Saving.knot i) ≤ B i) :
    v + trunk p a b d D - Saving.Aupper p l V B ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have hq := (Remote.canonical_policy ht).opt
  rw [hk] at hq
  have hm : Measurable (R (p.fit T)) := (actual ht).diff.continuous.measurable
  rw [←price_exact ht r u]
  exact sub_le_sub (add_le_add hv (trial_lower hp hr hu hd))
    (Saving.saved hp (R_nn _) hm ht.1.sig hq ho hl (hd.trans hu.1) (hu.2.trans hD) hV B hB)

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieBinary -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s : ℕ} {D V ρ τ : ℝ}

def firstCap (s : ℕ) : ℝ :=
  if centerHi s ≤ 11.25 then 0.16 else if centerHi s ≤ 11.75 then 0.17 else 0.22

def cutCap (s j : ℕ) : ℝ :=
  if s < 60 then
    if 4.95 ≤ node j then 0.16 else if 4.55 ≤ node j then 0.20 else 0.22
  else 0.22

def capRisk (s j : ℕ) := min (firstCap s) (cutCap s j)

theorem cap_valid (hi : IncomingData T f r a) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hs : s < 60 ↔ a < 25) (hm : Marked.ThreeBounds f a)
    (hu : q < goal a (f a)) (hh : TieBox i j k q D V) :
    f a < capRisk s j ∧ (s < 60 → node j < 5.45) := by
  have h₁ : f a < firstCap s := by
    have he : |a| = a := abs_of_nonneg (by linarith only [hi.first])
    unfold firstCap
    split_ifs with h h'
    · apply hm.1;rw [he];linarith only [ha.2,h]
    · apply hm.2.1;rw [he];linarith only [ha.2,h']
    exact hi.risk
  have h₂ : s < 60 → node j < 5.45 := fun h =>
    lt_of_le_of_lt hh.qCell.1 (risk_marks (hs.mp h) hu).1
  refine ⟨lt_min h₁ ?_,h₂⟩
  unfold cutCap
  split_ifs with h h' h''
  · exact (risk_marks (hs.mp h) hu).2.2 (h'.trans hh.qCell.1)
  · exact (risk_marks (hs.mp h) hu).2.1 (h''.trans hh.qCell.1)
  all_goals exact hi.risk

def binaryFloor (ρ τ : ℝ) (i : ℕ) :=
  ((node i)^2*Saving.shortSum (node i+0.05) τ-ρ)/τ

theorem binary_bound (ht : T ∈ p.canonical) (hr : R (p.fit T) a ≤ ρ)
    (hd : u-a ∈ Ico (node i) (node i+0.05)) (hτ : 0 < τ) :
    binaryFloor ρ τ i ≤ R (p.fit T) u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hb : 0 ≤ 2*p.σ := by have := p.hs;positivity
  have hh := Saving.binary_grid hc hb (Remote.canonical_policy ht).recv hτ
    (show 0 ≤ node i by unfold node; positivity) hd.1 hd.2.le hr
  rwa [add_sub_cancel] at hh

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingCenter -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def angle (D e : ℝ) := min 0.971 (max (e-0.096*D) 0)
def second (V D e : ℝ) :=
  0.35-(0.35-V+0.00384*D^2)*cos (freq*angle D e)

theorem distance (hw : 0 ≤ w) (hw' : w ≤ 0.096*D) (hd : D ≤ 5.85)
    (he : 0 ≤ e) (he' : e ≤ 1.94) :
    angle D e ≤ |e-w| ∧ |e-w| ≤ 1.94 := by
  refine ⟨(min_le_right (0.971:ℝ) _).trans (max_le ?_ (abs_nonneg _)),?_⟩
  · exact le_trans (by linarith only [hw'] : _ ≤ e-w) (le_abs_self _)
  exact abs_le.mpr ⟨by linarith only [hw',hd,he],by linarith only [hw,he']⟩

theorem angle_limits (D e : ℝ) : 0 ≤ angle D e ∧ angle D e < reach :=
  ⟨le_min (by norm_num) (le_max_right _ _), (min_le_left _ _).trans_lt reach_bounds.1⟩

theorem second_price (hf : Forced f) (hb : Center f (u+w))
    (hw : 0 ≤ w) (hw' : w ≤ 0.096*D) (hd : D ≤ 5.85)
    (he : 0 ≤ e) (he' : e ≤ 1.94)
    (hu : V-0.00384*D^2 ≤ f (u+w)) :
    second V D e ≤ f (u+e) := by
  have hh := distance hw hw' hd he he'
  have ha := angle_limits D e
  have hc := cosine_distance hf hb.2 (show |u+e-(u+w)| ≤ 1.94 by
    rw [add_sub_add_left_eq_sub];exact hh.2)
  rw [add_sub_add_left_eq_sub] at hc
  have h₁ := cos_monotone ha.1 hh.2 hh.1
  have h₂ := reach_cos ha.1 ha.2.le
  unfold second
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.1.le),
    mul_le_mul_of_nonneg_right hu h₂]

theorem second_V (hv : V ≤ v) :
    second v D e - v ≤ second V D e - V := by
  unfold second
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (Real.cos_le_one (freq*angle D e)))]

theorem second_grid (hV : V ≤ v) (hv : v ≤ 0.35)
    (hd : 0 ≤ D) (hd' : D ≤ d) (he : a ≤ e) :
    second v d a - v ≤ second V D e - V := by
  refine (le_trans ?_ (second_V (D:=D) (e:=e) hV))
  have hh : angle d a ≤ angle D e := min_le_min le_rfl (max_le_max (by linarith) le_rfl)
  have ha := angle_limits d a
  have hc := cos_monotone ha.1 (by linarith only [(angle_limits D e).2,reach_bounds.2]) hh
  have hr := reach_cos ha.1 ha.2.le
  unfold second
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' 2) hr,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.35-v+0.00384*D^2 by
      linarith only [hv,sq_nonneg D])]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingJoin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem after_join (hf : Forced f) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hj : Incoming.Joins T f r 0.087 0.096 0.444) (hu : T r = u)
    (hr : r < u) (hd : u-r < 5.85) :
    ∃ b, Center f b ∧ u < b ∧ b-u < 0.096*(u-r) ∧
      (∀ s ∈ Icc (0:ℝ) (u-r+(b-u)), A f T r u s ≤ 0.04*0.087*s^2) ∧
      f u+0.04*(b-u)^2-0.04*0.087*(u-r+(b-u))^2 ≤ f b ∧
      f u-0.00384*(u-r)^2 ≤ f b ∧
      ∀ e ∈ Icc (0:ℝ) 1.94, second (f u) (u-r) e ≤ f (u+e) := by
  obtain ⟨b,_,hp,he,_⟩ := hj
  rw [hu] at hp
  obtain ⟨hb,_,hub,_,h₀,h₁,_,hs,hβ⟩ := hp
  have hw := (div_lt_iff₀ (sub_pos.mpr hr)).mp hβ
  have ht' : ∀ x ∈ Icc r b, Wits.Opt 0.04 f x (inverseBranch f b x) := by
    intro x hx
    rw [←he hx]
    exact ht x
  have hg (x : ℝ) (hx : x ∈ Icc r b) := integral_estimate hf
    (fun y hy => ⟨(hs y hy).1.differentiableAt,(hs y hy).2.2⟩) ht' h₀ hx
  have hb' := hg b ⟨(hr.trans hub).le,le_rfl⟩
  unfold gain Wits.row at hb'
  rw [h₁] at hb'
  have hh : f u+0.04*(b-u)^2-0.04*0.087*(u-r+(b-u))^2 ≤ f b := by
    linarith only [hb']
  have hl := radius_loss hh
  refine ⟨b,hb,hub,hw,?_,hh,hl,?_⟩
  · intro s h
    have hx : r+s ∈ Icc r b := ⟨by linarith [h.1],by linarith only [h.2]⟩
    have ha := hg (r+s) hx
    unfold gain at ha
    rw [← he hx,add_sub_cancel_left] at ha
    unfold A
    linarith only [ha]
  intro e h
  have hh := second_price (u:=u) (w:=b-u) hf
    (by rw [add_sub_cancel];exact hb) (sub_nonneg.mpr hub.le) hw.le hd.le h.1 h.2
    (V:=f u) (by rw [add_sub_cancel];exact hl)
  exact hh

end Wits.Gaussian.V14.Saving
end
end

/- Source module: PracInRow3 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Parameters Trace
variable {p : Parameters} {T : ℝ → ℝ} {r : ℝ}

theorem stop_row3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.9:ℝ) 5.9)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  obtain ⟨hl,hu⟩ := hd
  by_cases h0 : T r-r ≤ 2.5
  · exact slope219 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h1 : T r-r ≤ 3.5
  · exact slope225 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h2 : T r-r ≤ 4.6
  · exact slope235 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  exact slope246 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj

theorem continuation_row3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) :
    r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.9:ℝ) 5.9 →
      R (p.fit T) (T r) ≤ 0.27 → 4.2 ≤ T r-leftSignal T r →
      Joins T (R (p.fit T)) r 0.087 0.096 0.444 := by
  intro hr hd hv hj
  exact rising_join ht hk (by linarith only [hd.1]) (by linarith only [hv])
    trace_rows.2.2 (stop_row3 ht hp hk hr hd hv hj)

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: V14SavingOuterTieAfter -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

structure SecondData (T f : ℝ → ℝ) (r u : ℝ) : Prop where
  right : T r = u
  risk : f u < 0.27
  extent : u-r ∈ Ico (1.9:ℝ) 5.85
  interval : r ∈ Icc (12.4:ℝ) 46.75
  slope : ∀ s ∈ Icc (0:ℝ) (u-r), Saving.A f T r u s ≤ 0.04*0.087*s^2
  grid : ∀ e ∈ Icc (0:ℝ) 1.94, Saving.second (f u) (u-r) e ≤ f (u+e)
  meeting : ∃ b, Center f b ∧ u < b ∧ b-u < 0.096*(u-r)

theorem from_first (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hc : Candidate T (R (p.fit T)) a q u)
    (hf : PassOne T (R (p.fit T)) a q) :
    SecondData T (R (p.fit T)) (a+q) u := by
  obtain ⟨hg,hq,hd,hv⟩ := hf u hc
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,hq],by linarith only [ha,ho.upper]⟩
  have hh := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu];exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',hw,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun s hz => hs s ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',hw⟩

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieBetter -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving
variable {i j : ℕ} {D V : ℝ}

def better (v d D : ℝ) (j : ℕ) :=
  if j < 194 then
    second v D (step j)-v+0.04*step j*(2*d+step j)
  else 0

theorem better_bound (hh : SecondData T f r u)
    (hv : f u ≤ v) (hv' : v ≤ 0.35)
    (ho : Opt 0.04 f r u) (hd : 0 ≤ d) (hu : u-r ∈ Icc d D)
    (he : e ∈ Icc (step j) (step (j+1))) :
    better v d D j ≤ C f r u e := by
  unfold better
  split_ifs with hj
  · have hn : (j:ℝ)+1 ≤ 194 := by exact_mod_cast hj
    have ha : step (j+1) ≤ 1.94 := by unfold step; push_cast;linarith only [hn]
    have hl : 0 ≤ step j := by unfold step; positivity
    have hs := hh.grid e ⟨hl.trans he.1,he.2.trans ha⟩
    have hm := second_grid hv hv' (hd.trans hu.1) hu.2 he.1
    have hp := mul_le_mul he.1
      (show 2*d+step j ≤ 2*(u-r)+e by linarith only [hu.1,he.1])
      (by positivity) (hl.trans he.1)
    unfold C
    linarith only [hs,hm,hp]
  exact C_sign ho e

def entryFloor (next : Bool) (v d D t : ℝ) (j : ℕ) :=
  if next then max (savedLower v d t j) (better v d D j) else savedLower v d t j

def savedCeil (next : Bool) (v d : ℝ) (B : ℕ → ℤ) (i : ℕ) :=
  let z := max ((winningScore B i:ℝ)/10^9) (Saving.far v d (Saving.knot i))
  if next ∧ Saving.knot i ≤ d then min z (0.04*0.087*(Saving.knot i)^2) else z

theorem knot_cap (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hu : u-r ∈ Icc d D)
    {next : Bool} (hh : next → SecondData T (R (p.fit T)) r u ∧ v ≤ 0.35)
    (B : ℕ → ℤ)
    (hB : ∀ j < 800, ∃ t > 0, (B j:ℝ)/10^9 ≤ entryFloor next v d D t j)
    (hi : i ≤ 320) :
    Saving.A (R (p.fit T)) T r u (Saving.knot i) ≤ savedCeil next v d B i := by
  have hq := (Remote.canonical_policy ht).opt
  rw [hk] at hq
  have h := price_to_knot hi B hq ho (R_nn _) hu.1 hv (by
    intro j hj e he
    obtain ⟨t,ht',hs⟩ := hB j hj
    apply hs.trans
    have hl := c_grid ht ho hv hd hu.1 ht' j he
    unfold entryFloor
    split_ifs with h₀
    · exact max_le hl (better_bound (hh h₀).1 hv (hh h₀).2 ho hd hu he)
    exact hl)
  unfold savedCeil
  split_ifs with h'
  · exact le_min h ((hh h'.1).1.slope _ ⟨by unfold Saving.knot; positivity,h'.2.trans hu.1⟩)
  exact h

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterStops -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T : ℝ → ℝ} {r a q t m L β ξ c : ℝ} {s i j k n : ℕ}

/-- At an earlier artificial cut the left signal is a row minimizer. The
    uniqueness used here holds strictly before q, never at the actual exit. -/
theorem reach_prefix (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Reach T (R (p.fit T)) a q) (hl : 1.2 ≤ t) (hu : t ≤ q) :
    Reach T (R (p.fit T)) a t := by
  rcases hu.eq_or_lt with rfl|hu
  · exact ho
  have hh := (Remote.canonical_policy ht).opt
  rw [hk] at hh
  have hm : Opt 0.04 (R (p.fit T)) (a+t) (leftSignal T (a+t)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) hh).tendsto_nhdsLT (a+t)) (.of_forall hh)
  have he := ho.unique t ⟨by linarith,hu⟩ _ hm
  have sub {x} (hx : x ∈ Icc 0 t) : x ∈ Icc 0 q := ⟨hx.1,hx.2.trans hu.le⟩
  have same {x} (hx : x ∈ Icc 0 t) : sideValue T a t x = sideValue T a q x := by
    rw [sideValue,sideValue,if_neg (hx.2.trans_lt hu).ne]
    split
    · subst x
      exact he
    rfl
  refine ⟨hl,hu.le.trans ho.upper,?_,fun x hx => ho.price x (sub hx),?_,?_⟩
  · intro x hx
    rw [same hx]
    exact ho.slab x (sub hx)
  · intro x hx
    rw [same hx]
    obtain ⟨F,hf,hg,hw,hd,hm'⟩ := ho.regular x (sub hx)
    refine ⟨F,hf,hg,hw,hd,?_⟩
    filter_upwards [hm'] with y hy
    exact fun hy' => hy (sub hy')
  exact fun x hx => ho.unique x ⟨hx.1,hx.2.trans hu⟩

/-- v14 lines 4440–4443. The left endpoint of every earlier q-cell is
    a legal cut, charged at that cell's own upper endpoints. -/
def PrefixOK (p : Parameters) (s j : ℕ) (L ξ c : ℝ) :=
  ∀ n : ℕ, 48 ≤ n → n ≤ j →
    0.04 * leftEffort p (centerLo s+node n) (5*Real.sqrt (0.032*(node n)^2)) ≤
      bill p (centerLo s) (centerHi s) (node n) (node n+0.025) L ξ c

theorem prefix_ok (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hs : s < 124) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hb : Bands a (a-r) (centerHi s) m L β ξ c) (hj : j ≤ 229) (hj' : node j ≤ q) :
    PrefixOK p s j L ξ c := by
  intro n hn hn'
  have lo : 1.2 ≤ node n := by
    have he : 48 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold node; linarith
  have up : node n + 0.025 ≤ 5.75 := by
    have he : (n:ℝ) ≤ 229 := by exact_mod_cast hn'.trans hj
    unfold node; linarith
  have hnq : node n ≤ q :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn') (by norm_num)) hj'
  have hreach := reach_prefix ht (by rw [hk];norm_num) ho lo hnq
  have hbox : Box a (node n) r (centerLo s) (centerHi s) (node n) (node n+0.025) L ξ c :=
    ⟨ha,end_values hs,⟨le_rfl,by linarith⟩,⟨by linarith,up⟩,hb.range.2,hb.labor,hb.radius⟩
  apply le_trans _ (test_bill ht hk hp hi hreach hbox)
  apply floor_cost hp (add_le_add ha.1 le_rfl) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (0.032:ℝ)*(node n)^2)]
  have hh := (goal_class (a:=a) (R_nn (p.fit T) a)).1
  linarith only [hh]

/-- v14 lines 4445–4447. A non-strict comparison with the bill
    is insufficient for rejection, so the hypothesis is strict. -/
theorem cone_stops_higher {l d budget cost debit : ℝ} {k' : ℕ}
    (hp : p.σ=5) (hr : l ≤ r) (hd : 0 ≤ d)
    (hc : 0.04*d^2 ≤ minPrice i j k)
    (hstop : budget < 0.04 * leftEffort p l d) (hk : k ≤ k')
    (hl : coneMean p r (minPrice i j k') ≤ cost)
    (he : 0 ≤ debit) : budget < cost + debit := by
  have hv : floorV k ≤ floorV k' := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  have hm : minPrice i j k ≤ minPrice i j k' :=
    max_le_max le_rfl (add_le_add hv le_rfl)
  exact hstop.trans_le ((floor_cost hp hr hd (hc.trans hm)).trans
    (hl.trans (le_add_of_nonneg_right he)))

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterConditions -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T : ℝ → ℝ} {r a q u m L β ξ c : ℝ} {s i j k : ℕ}

/-- The cost and the debit are eliminated by comparing *both* with the
    same bill. Saving and gain witnesses may be chosen independently. -/
def GainLimit (p : Parameters) (lo hi d g v V : ℝ) (B : ℕ → ℝ) : Prop :=
  3.5 ≤ g → g ≤ 10.4 →
  ∀ (t l : ℝ), 0.025 ≤ t → t ≤ 1 → 1/16 < l → Real.exp (-2.74*t) < l → l ≤ 1 →
  ∀ P W : ℕ → ℝ,
    (∀ n < 2000, ∀ z ∈ Ioc (Saving.node n) (Saving.node (n+1)), φ 0 z ≤ P n) →
    (∀ n < 2000, Saving.WCell g V l t n (W n)) →
    (1-l)*v-(Saving.upperMass P W+1/10^6*t)-0.08*t*(d-(25*dens p hi/tail p hi-hi))-
      0.04*t^2-Saving.Aupper p lo V B ≤ 0

def SavingLimit (p : Parameters) (next : Bool) (lo hi d D g v V y : ℝ) : Prop :=
  0 ≤ d → D ≤ 32 → (next → V ≤ 0.35) →
  ∀ B : ℕ → ℤ,
    (∀ n < 800, ∃ t > 0, (B n:ℝ)/10^9 ≤ entryFloor next V d D t n) →
    let U := savedCeil next V d B
    v + trunk p lo hi d D - Saving.Aupper p lo V U ≤ y ∧
      GainLimit p lo hi D g v V U

/-- The Bool guard is the only route to the improved price and slope. -/
theorem saving_limit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u)
    {lo hi d D g v V : ℝ} {next : Bool}
    (hr : r ∈ Icc lo hi) (hd : u-r ∈ Icc d D)
    (hv : R (p.fit T) u ∈ Icc v V) (hg : g ≤ u-leftSignal T r)
    (hm : next → SecondData T (R (p.fit T)) r u) :
    SavingLimit p next lo hi d D g v V
      (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  intro hn hu hV B hB
  have hkn := fun n (hn' : n ≤ 320) =>
    knot_cap ht hk ho hv.2 hn hd (next:=next) (fun h => ⟨hm h,hV h⟩) B hB hn'
  refine ⟨from_savings ht hp hk ho hr hd hn hu hr.1 hv.1 hv.2 _ hkn,?_⟩
  intro hg₁ hg₂ t l ht₁ ht₂ hl₀ hl₁ hl₂ P W hP hW
  have hopt : Opt (p.k^2) (R (p.fit T)) r u := by rwa [hk]
  exact Saving.finite_gain ht hp hk hopt hg hg₁ hg₂ hr.1 hr.2 (hn.trans hd.1)
    hd.2 hu hv.1 hv.2 ht₁ ht₂ hl₀ hl₁ hl₂ _ P W hP hW hkn

/-- Numerical restrictions on a surviving cell. No policy, receiver,
    left or right trace occurs in this predicate. y is the conditional
    row cost and w the debit, shared by the separate lower bounds. -/
structure Necessary (p : Parameters) (next : Bool) (s i j k : ℕ)
    (m L β ξ c y w : ℝ) : Prop where
  indices : s < 124 ∧ 101 ≤ i ∧ i ≤ 489 ∧ 48 ≤ j ∧ j ≤ 229 ∧ k < 160
  gate : priceGate i j k
  cuts : PrefixOK p s j L ξ c
  early : s < 60 → node j < 5.45
  upper : floorV k+minEffort i j < capRisk s j+0.04*(node j+0.025)^2
  binary : ∀ τ > 0, binaryFloor (capRisk s j) τ i < floorV k+0.01
  nonneg : 0 ≤ w
  trial : y+w ≤ bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c
  cone : 0.04 * leftEffort p (centerLo s+node j) (5*Real.sqrt (minPrice i j k)) ≤ y
  pressure : ∀ M N : ℝ, ∀ n : ℕ, M ≤ floorProb p s j m → 0 < M →
    1.275-baseP i β ≤ edge (80+n) → 0 < N →
    gapFloor i j^2*debitRows M β i n < floorV k+0.01 ∧
      gapFloor i j^2*feeRows M β N i n-N*(floorV k+0.01) ≤ w
  saving : SavingLimit p next (centerLo s+node j) (centerHi s+(node j+0.025))
    (floorD i j) (floorD i j+0.025) (gapFloor i j) (floorV k) (floorV k+0.01) y

theorem necessary (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hs : s < 124) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hs' : s < 60 ↔ a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    {next : Bool} (hf : next → PassOne T (R (p.fit T)) a q) :
    Necessary p next s i j k m L β ξ c
      (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)))
      (Packet.L p.source (Iic (a+q)) T (p.fit T)) := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨hg,hd,_⟩ := gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap
  obtain ⟨hr,he⟩ := cap_valid hi ha hs' hm hu hh
  have hl := add_le_add ha.1 hh.qCell.1
  have hh' := add_le_add ha.2 hh.qCell.2.le
  have hu' := (price_test hc hh le_rfl).2.2.2
  refine ⟨⟨hs,hh.signal.1,hh.signal.2,hh.offset.1,hh.offset.2,hh.loss⟩,
    price_gate hc hi.risk hq hu hh,
    prefix_ok ht hp hk hi ho hs ha hb hh.offset.2 hh.qCell.1,he,?_,?_,?_,
    trial_bill ht hk hp hi ho (grid_box hs ha hb hh),?_,?_,?_⟩
  · exact hu'.trans_lt (by grind)
  · exact fun τ hτ => (binary_bound ht hr.le hd hτ).trans_lt hh.vCell.2
  · exact integral_nonneg fun y => mul_nonneg ((density_data ht (a+q)).2 y).le (sq_nonneg _)
  · apply le_trans _ (price_cone ht hc hh)
    apply floor_cost hp hl (by positivity)
    rw [mul_pow,Real.sq_sqrt (minPrice_nn i j k)]
    linarith
  · intro M N n hM hm' hz hn
    obtain ⟨h₁,h₂⟩ := tie_tables ht hp hk' hi ho ha hb hq hc hh hM hm' hz hn
    exact ⟨h₁.trans_lt hh.vCell.2,h₂⟩
  exact saving_limit ht hp hk' hc.chosen ⟨hl,hh'⟩ (Ico_subset_Icc_self hh.dCell)
    (Ico_subset_Icc_self hh.vCell) hg
    (fun h => from_first ht hp hk' hi (ha.2.trans (end_values hs).2) ho hc (hf h))

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterBell_M -/
@[expose] public section

/-! ### V14SavingOuterBell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {i m n : ℕ}

theorem small_normal : unitFactor ≤ 0.399 := by
  have hu := TableBound.normal_box.2
  norm_num only [TableBound.prec,TableBound.cHigh] at hu
  linarith

theorem tick_value (m : ℕ) : pt (tick m) = obs m := by
  simp only [pt,tick,obs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem delta_val {i j : ℕ} (h : j ≤ i) : pt (i-j) = pt i-pt j := by
  rw [pt,Nat.cast_sub h,sub_div];rfl

theorem sum_val (i j : ℕ) : pt (i+j) = pt i+pt j := by
  rw [pt,Nat.cast_add,add_div];rfl

theorem bell_val (i : ℕ) : bell (pt i) ≤ (density i).val := by
  rw [density,val_times,val_g,val_frac _ (by decide),
    bell,normalize,W,zero_sub,neg_sq]
  have hh := (exp_bounds (i*i)).2
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · norm_num at *
    linarith only [small_normal]
  rw [Nat.cast_mul,show -((i:ℝ)*i)/2000000 = -(pt i)^2/2 by unfold pt;ring] at hh
  exact hh

theorem tail_price (hi : 0 < i) : capTail (pt i) ≤ (tailPrice i).val := by
  rw [tailPrice,val_times,val_plus,val_g,val_frac _ hi,capTail]
  have he : 0.01+1/pt i = ((10:ℕ):ℝ)/1000+((1000:ℕ):ℝ)/i := by
    unfold pt
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (bell_val i) (by positivity)

theorem side_price (hi : 0 < i) : debit (pt i) ≤ (side i).val := by
  rw [side,val_times,val_plus,val_plus,
    val_frac _ hi,val_frac _ (Nat.mul_pos hi hi),val_frac _ (Nat.mul_pos (Nat.mul_pos hi hi) hi),
    debit]
  apply mul_le_mul (bell_val i) _ _ (nonneg _)
  · apply le_of_eq
    simp only [pt,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  unfold pt
  positivity

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/-! ### V14SavingOuterExponents -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {i j : ℕ}

def difference (i j : ℕ) := ((pt j)^2 - (pt i)^2)/50

theorem jump_grid (h : i ≤ j) :
    (jump i j:ℝ)/2000000 ≤ difference i j ∧
    difference i j ≤ ((jump i j:ℝ)+1)/2000000 := by
  have hm := Nat.mul_le_mul h h
  have hl : (jump i j:ℝ)*25 ≤ ((j*j-i*i:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (j*j-i*i) 25)
  have hh : ((j*j-i*i:ℕ):ℝ) ≤ 25*((jump i j:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (j*j-i*i) (by decide : 0<25)).le
  rw [Nat.cast_sub hm,Nat.cast_mul,Nat.cast_mul] at hl hh
  unfold difference pt
  constructor <;> linarith only [hl,hh]

theorem fall_upper (h : i ≤ j) : exp (-difference i j) ≤ (fall i j).val := by
  rw [fall,val_frac _ (by decide)]
  apply le_trans _ (exp_bounds _).2
  exact exp_le_exp.mpr (by linarith only [(jump_grid h).1])

theorem rise_upper (h : i ≤ j) (he : 0 < loE (jump i j+1)) :
    exp (difference i j) ≤ (rise i j).val := by
  have hh : (loE (jump i j+1):ℝ)/Acc.Q ≤ exp (-difference i j) := by
    apply (exp_bounds _).1.trans
    apply exp_le_exp.mpr
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(jump_grid h).2]
  rw [exp_neg,← one_div,div_le_div_iff₀ qpos (exp_pos _),one_mul] at hh
  rw [rise,val_frac _ he,le_div_iff₀ (by exact_mod_cast he),mul_comm]
  exact hh

theorem source_change (hp : p.σ=5) (i j : ℕ) :
    dens p (pt j) = dens p (pt i)*exp (-difference i j) := by
  rw [Numbers.source_density hp,Numbers.source_density hp,
    show -difference i j=(pt i)^2/50-(pt j)^2/50 by unfold difference;ring,
    exp_sub]
  field_simp

theorem ratio_eq (hp : p.σ=5) (i j : ℕ) :
    tail p (pt i)/tail p (pt j) =
    mass p (pt i)*rate p (pt j)*exp (difference i j)*(1/25) := by
  rw [rate,mass,source_change hp i j,exp_neg]
  have hd := density_pos p (pt i)
  have ht := tpos p (pt j)
  field_simp

theorem ratio_bound (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (he : 0 < loE (jump i j+1)) :
    tail p (pt i)/tail p (pt j) ≤ (ratio i j).val := by
  rw [ratio_eq hp,ratio,val_times,val_times,val_times,val_frac _ (by decide),Nat.cast_one,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (high_mass hp hi) (high_rate hp (hi.trans_le h))
      (positive_rate p _).le (nonneg _)) (rise_upper h he) (exp_pos _).le
      (mul_nonneg (nonneg _) (nonneg _))) (by norm_num)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
end

/- Source module: V14SavingOuterChecks0_M -/
@[expose] public section

/-! ### V14SavingOuterChecks0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify0 : ∀ i : Fin 60, tested i 0 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify1 : ∀ i : Fin 60, tested i 1 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify2 : ∀ i : Fin 60, tested i 2 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify3 : ∀ i : Fin 64, tested (i.val+60) 3 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end
end

/- Source module: V14SavingOuterThree -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A B D P R S : ℝ} {i j n m : ℕ}

theorem between_harm (hp : 0 < P) (hb : 0 < B) :
    harm P B ≤ (P+B)/4 := by
  rw [harm,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (P-B)]

theorem early_exact (hi : i<m) (hv : 1 ≤ v-obs m) :
    early v m i = coverB v (obs i) := by
  have hh := obs_mono (show i+1 ≤ m from hi)
  rw [next_obs] at hh
  rw [early,if_pos hi,next_obs,coverB,max_eq_right (show obs i-v ≤ v-(obs i+0.01) by linarith),max_eq_right (by linarith)]

def lateFee (R S d : ℝ) (m i : ℕ) :=
  R*late 0 m i + S*late d m i

def threeFee (R S d v : ℝ) (m n i : ℕ) :=
  0.75*early v m i + 0.25*early v n i +
  0.25*lateFee R S d m i + 0.75*lateFee R S d n i

theorem late_ge (hi : m ≤ i)
    (hp : P ≤ R*bell (obs i)+S*bell (obs i-d)) : P ≤ lateFee R S d m i := by
  unfold lateFee late
  rw [if_neg (not_lt.mpr hi),if_neg (not_lt.mpr hi),sub_zero]
  exact hp

theorem threshold (hp : 0 < P)
    (hh : P ≤ R*bell (obs i)+S*bell (obs i-d))
    (hmn : m ≤ n) (hv : 1 ≤ v-obs n) :
    harm P (coverB v (obs i)) ≤ threeFee R S d v m n i := by
  have hb : 0 < coverB v (obs i) := positive_bell _
  have hz : 1 ≤ v-obs m := by linarith only [hv,obs_mono hmn]
  have ht (k : ℕ) (h : i<k) : lateFee R S d k i = 0 := by simp [lateFee,late,h]
  have he (k : ℕ) (h : k ≤ i) : early v k i = 0 := if_neg (not_lt.mpr h)
  unfold threeFee
  by_cases hm : i < m
  · have hn := hm.trans_le hmn
    rw [early_exact hm hz,early_exact hn hv,ht _ hm,ht _ hn]
    linarith only [(sum_harm hp hb.le).2]
  by_cases hn : i < n
  · rw [he _ (not_lt.mp hm),early_exact hn hv,ht _ hn]
    linarith only [between_harm hp hb,late_ge (not_lt.mp hm) hh]
  rw [he _ (not_lt.mp hm),he _ (not_lt.mp hn)]
  have hh' := (sum_harm hb hp.le).2
  rw [show harm (coverB v (obs i)) P = harm P (coverB v (obs i)) by unfold harm;ring] at hh'
  linarith only [hh',late_ge (not_lt.mp hm) hh,late_ge (not_lt.mp hn) hh]

theorem obs_reduced (hp : 0 < P) (hv : 0 ≤ v) :
    obsCap 0.46 v P (coverB v y) y ≤ (v+0.46)^2*harm P (coverB v y) := by
  have hb : 0 < coverB v y := positive_bell _
  unfold obsCap
  split
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (by linarith) 2)
      (sum_harm hp hb.le).1
  exact le_rfl


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterFee -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L R S : ℝ} {m n N : ℕ}

def lateCap (R S d : ℝ) (m : ℕ) :=
  R*capTail (obs m) + S*capTail (obs m-d)

def feeCap (R S d v : ℝ) (m n : ℕ) :=
  0.75*capTail (v-obs m) + 0.25*capTail (v-obs n) +
  0.25*lateCap R S d m + 0.75*lateCap R S d n

theorem sum_late_fee (hr : 0 ≤ R) (hs : 0 ≤ S) (hd : 1 ≤ obs m-d) (N : ℕ) :
    ∑ i ∈ Finset.range N, 0.01*lateFee R S d m i ≤ lateCap R S d m := by
  have he := late_sum (show 1 ≤ obs m-0 by linarith only [obs_lo m]) N
  rw [sub_zero] at he
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left he hr)
    (mul_le_mul_of_nonneg_left (late_sum hd N) hs))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by unfold lateFee; exact le_of_eq (by ring)

theorem sum_three_fee (hr : 0 ≤ R) (hs : 0 ≤ S) (hd : 1 ≤ obs m-d)
    (hm : m ≤ n) (hn : n ≤ N) (hv : 1 ≤ v-obs n) :
    ∑ i ∈ Finset.range N, 0.01*threeFee R S d v m n i ≤ feeCap R S d v m n := by
  have hv' : 1 ≤ v-obs m := by linarith only [obs_mono hm,hv]
  have hd' : 1 ≤ obs n-d := by linarith only [obs_mono hm,hd]
  apply le_trans _ (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (early_sum (hm.trans hn) hv') (by norm_num : (0:ℝ) ≤ 0.75))
    (mul_le_mul_of_nonneg_left (early_sum hn hv) (by norm_num : (0:ℝ) ≤ 0.25)))
    (mul_le_mul_of_nonneg_left (sum_late_fee hr hs hd N) (by norm_num : (0:ℝ) ≤ 0.25)))
    (mul_le_mul_of_nonneg_left (sum_late_fee hr hs hd' N) (by norm_num : (0:ℝ) ≤ 0.75)))
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by unfold threeFee; exact le_of_eq (by ring)

def tableCap (p : Parameters) (A Q L v : ℝ) (m n : ℕ) :=
  (v+0.46)^2*feeCap (firstMass p A Q L) (secondMass p A Q) (0.20*Q) v m n +
    debit (v-1.5) + debit (18-v)

theorem sum_table (p : Parameters) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hl : 0 ≤ L)
    (hd : 1 ≤ obs m-0.20*Q) (hm : m ≤ n) (hn : n ≤ 1650) (hv : 1 ≤ v-obs n) :
    obsTable 0.46 v (envelope p A Q L) (coverB v) ≤ tableCap p A Q L v m n := by
  have hr : 0 ≤ firstMass p A Q L :=
    (div_pos (mul_pos (by norm_num) (tpos p _)) (tpos p _)).le
  have hs : 0 ≤ secondMass p A Q := (div_pos (tpos p _) (tpos p _)).le
  unfold obsTable tableCap
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_three_fee hr hs hd hm hn hv)
    (sq_nonneg (v+0.46)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := envelope_pos p A (obs i) hQ hl
  have hg : 0 ≤ v := by linarith only [hv,obs_lo n]
  rw [mul_left_comm ((v+0.46)^2)]
  exact mul_le_mul_of_nonneg_left ((obs_reduced hh hg).trans
    (mul_le_mul_of_nonneg_left (threshold hh (two_masses p A L hQ (obs_lo i)) hm hv)
      (sq_nonneg _))) (by norm_num)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterZone -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {i d m n : ℕ} {R S : F} {U V : ℝ}

theorem small_tail (hi : 0 < i) : 0 ≤ capTail (pt i) := by
  have hh := positive_bell (pt i)
  unfold capTail
  have he : 0 ≤ pt i := by unfold pt;positivity
  positivity

theorem zone_val (hr : U ≤ R.val) (hs : V ≤ S.val) (hd : d < tick m) :
    lateCap U V (pt d) m ≤ (zone R S d (tick m)).val := by
  have hh : 0 < tick m-d := by omega
  have hm : 0 < tick m := by omega
  rw [lateCap,←tick_value,←delta_val hd.le,zone,val_plus,val_times,val_times]
  exact add_le_add (mul_le_mul hr (tail_price hm) (small_tail hm) (nonneg _))
    (mul_le_mul hs (tail_price hh) (small_tail hh) (nonneg _))

theorem triple_val (hr : U ≤ R.val) (hs : V ≤ S.val) (hd : d < tick m)
    (hm : m ≤ n) (hn : tick n < i) :
    feeCap U V (pt d) (pt i) m n ≤ (triple R S d i (tick m) (tick n)).val := by
  have ht : tick m ≤ tick n := by unfold tick;omega
  have hh : capTail (pt i-obs m) ≤ (tailPrice (i-tick m)).val := by
    rw [←tick_value,←delta_val (ht.trans hn.le)]
    exact tail_price (by omega)
  have hk : capTail (pt i-obs n) ≤ (tailPrice (i-tick n)).val := by
    rw [←tick_value,←delta_val hn.le]
    exact tail_price (by omega)
  simp only [feeCap,triple,val_plus,val_times,show (g 750).val=0.75 by rw [val_g];norm_num,
    show (g 250).val=0.25 by rw [val_g];norm_num]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left hk (by norm_num)))
    (mul_le_mul_of_nonneg_left (zone_val hr hs hd) (by norm_num)))
    (mul_le_mul_of_nonneg_left (zone_val hr hs (hd.trans_le ht)) (by norm_num))

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {l A q L v t m n : ℕ}

theorem ticket_grid (hc : Checked l A q L v t m n) :
    pt (q/5) = 0.20*pt q ∧ 1 ≤ obs m-0.20*pt q ∧ 1 ≤ pt v-obs n := by
  obtain ⟨_,⟨he,_,_,hd,hv⟩,_,_⟩ := hc
  have hq : (q:ℝ) = 5*((q/5:ℕ):ℝ) := by
    exact_mod_cast (show q = 5*(q/5) by omega)
  have h₁ : (1000:ℝ)+((q/5:ℕ):ℝ) ≤ (tick m:ℝ) := by exact_mod_cast hd
  have h₂ : (1000:ℝ)+(tick n:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  rw [←tick_value,←tick_value]
  unfold pt
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,hq]

theorem fee_val (hp : p.σ=5) (hc : Checked l A q L v t m n) :
    feeCap (firstMass p (pt A) (pt q) (pt L)) (secondMass p (pt A) (pt q)) (0.20*pt q) (pt v) m n ≤
    (triple (g 1001*ratio (A-L) (A+q)) (ratio A (A+q)) (q/5) v (tick m) (tick n)).val := by
  rw [←(ticket_grid hc).1]
  obtain ⟨⟨he,hf⟩,⟨_,hm,_,hd,hv⟩,⟨_,_,_,_,hl,_,ha,_⟩,_⟩ := hc
  apply triple_val _ _ (by omega) hm (by omega)
  · have hh := ratio_bound hp (show 0<A-L by omega) (show A-L ≤ A+q by omega) he
    rw [delta_val hl.le,sum_val] at hh
    rw [firstMass,mul_div_assoc,val_times,show (g 1001).val = 1.001 by rw [val_g];norm_num]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hh := ratio_bound hp ha (show A ≤ A+q by omega) hf
  rw [sum_val] at hh
  exact hh

theorem table_val (hp : p.σ=5) (hc : Checked l A q L v t m n) :
    obsTable 0.46 (pt v) (envelope p (pt A) (pt q) (pt L)) (coverB (pt v)) ≤
    (table A q L v (tick m) (tick n)).val := by
  have hh := fee_val hp hc
  obtain ⟨_,hd,hv⟩ := ticket_grid hc
  obtain ⟨_,⟨_,hm,hn,_,hv'⟩,⟨hu,_,_,hq,_,_,_,_⟩,_⟩ := hc
  have hg : pt q ∈ Icc (0:ℝ) 5.75 := by
    have hx : (q:ℝ) ≤ 5750 := by exact_mod_cast hq
    unfold pt
    exact ⟨by positivity,by linarith⟩
  have hk : 1500 < v := by unfold tick at hv';omega
  apply (sum_table p hg (show 0 ≤ pt L by unfold pt;positivity) hd hm hn hv).trans
  have hl := side_price (show 0<v-1500 by omega)
  have hr := side_price (show 0<18000-v by omega)
  rw [delta_val hk.le,show pt 1500=1.5 by norm_num [pt]] at hl
  rw [delta_val hu.le,show pt 18000=18 by norm_num [pt]] at hr
  have he : (g (v+460)).val=pt v+0.46 := by
    rw [val_g,Nat.cast_add,Nat.cast_ofNat,pt];ring
  unfold tableCap table
  rw [val_plus,val_plus,val_times,val_times,he,←sq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) hl) hr

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterCharge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {i j : ℕ} {c : ℝ}

theorem right_positive (hp : p.σ=5) (hc : 0 ≤ c) :
    0 ≤ rightEffort p r c := by
  unfold rightEffort
  simp only
  rw [← trial_right hp r hc]
  exact integral_nonneg fun _ => sq_nonneg _

theorem common_value (j : ℕ) : (common j).val = 25+(pt j)^2 := by
  rw [common,val_plus,val_times,val_k,Nat.cast_ofNat,val_g,pow_two]
  rfl

theorem charge_identity (hp : p.σ=5) (hw : pt i+c=pt j) :
    rightEffort p (pt i) c =
    ((25+(pt j)^2)*mass p (pt j)-25*pt j)*rate p (pt i)*exp (-difference i j)*(1/25) := by
  simp only [rightEffort,hw,rate,mass]
  have hj := density_pos p (pt j)
  have ht := tpos p (pt i)
  have hh := source_change hp i j
  rw [mul_assoc (_-_) (25*dens p (pt i)/tail p (pt i))]
  rw [div_mul_eq_mul_div,mul_assoc (25:ℝ) (dens p (pt i)),←hh]
  field_simp

theorem charge_upper (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) :
    rightEffort p (pt i) c ≤ (charge i j).val := by
  rw [charge_identity hp hw,charge,val_times,val_times,val_times,
    val_frac _ (by decide),Nat.cast_one,Nat.cast_ofNat]
  have hh : (25+(pt j)^2)*mass p (pt j)-25*pt j ≤
      (common j*hiM j-k 25*g j).val := by
    apply le_trans _ (val_minus _ _)
    rw [val_times,val_times,common_value,val_k,Nat.cast_ofNat,val_g]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le h)) (by positivity)) le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hh (high_rate hp hi) (positive_rate p _).le (nonneg _))
      (fall_upper h) (exp_pos _).le (mul_nonneg (nonneg _) (nonneg _))) (by norm_num)

theorem left_identity (p : Parameters) (hw : pt i+c=pt j) :
    leftEffort p (pt i) c = (common j).val - rate p (pt i)*(2*pt j-pt i) -
      rightEffort p (pt i) c := by
  simp only [leftEffort,hw,common_value,rate]
  ring

theorem twice_sub (h : i ≤ j) : (g (2*j-i)).val=2*pt j-pt i := by
  rw [val_g,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  unfold pt; ring

theorem left_upper (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) (hc : 0 ≤ c) :
    leftEffort p (pt i) c ≤ (common j).val - (reward i j).val := by
  rw [left_identity p hw,reward,val_times,←twice_sub h]
  exact (sub_le_self _ (right_positive hp hc)).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (low_rate hp hi) (nonneg _)) _)

theorem left_lower (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) :
    (common j).val - (payment i j).val - (charge i j).val ≤ leftEffort p (pt i) c := by
  rw [left_identity p hw,payment,val_times,←twice_sub h]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right (high_rate hp hi)
    (nonneg _)) _) (charge_upper hp hi h hw)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieRules -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s : ℕ} {L : ℝ}

def TestTwo (s i j k : ℕ) :=
  let x := centerLo s + node j
  let D := floorD i j
  floorV k < 0.22 ∧ floorV k < 0.24 ∧ (D < 2.5 → x+D+0.81 < 25) ∧
    1.08*(D+0.025) < maxLength (x+D)

theorem second_pass (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hc : TieBox i j k q (T (a+q)-(a+q)) (f (T (a+q))))
    (he : TestTwo s i j k) : LastPass T f (a+q) := by
  obtain ⟨hv,_,hl,hu⟩ := he
  have hk : k<22 := by
    unfold floorV at hv
    exact_mod_cast (show (k:ℝ) < 22 by linarith only [hv])
  have ht : floorV k+0.01 ≤ 0.22 := by
    have hh : (k:ℝ) ≤ 21 := by exact_mod_cast (show k ≤ 21 by omega)
    unfold floorV;linarith only [hh]
  refine ⟨hc.vCell.2.trans_le ht,centerLo s+node j,floorD i j,add_le_add ha.1 hc.qCell.1,
    ?_,hc.dCell.1,hc.dCell.2.le,hl,hu⟩
  have hh := ha.2
  rw [centerHi] at hh
  linarith only [hh,hc.qCell.2]

theorem candidate_reach (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (hu : L ≤ goal a (R (p.fit T) a))
    (hr : NearConclusion (R (p.fit T)) a L) (hd : FirstDeparture (R (p.fit T)) a L q) :
    Reach T (R (p.fit T)) a q := by
  have hh := (departure_signals ht hk hd).2.2.1
  exact keep ht hk hi.center hi.risk.le hr (by linarith only [hd.1.1]) (hu.trans (goal_bounds _ _).2)
    hd.1.2 hd.2.2.1 hh

theorem actual_candidate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a)
    (hr : NearConclusion (R (p.fit T)) a L)
    (hd : FirstDeparture (R (p.fit T)) a L q) :
    Candidate T (R (p.fit T)) a q (T (a+q)) := by
  obtain ⟨_,ho,_,_,h⟩ := departure_signals ht hk hd
  exact outercell ht hk hi.center hi.risk.le hr hd ho (by linarith)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterCut -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving Saving.Near
variable {ρ : ℝ} {i : ℕ}

/-- A sufficient certificate with 60 times 3 plus 64 inequalities.
The longest length and largest posterior radius suffice for the artificial cut. -/
def CutTests (p : Parameters) :=
  ∀ i : ℕ, i < 124 → ∀ q d : ℝ, Regime i q d →
    bill p (centerLo i) (centerHi i) (q-0.025) q (maxLength (centerHi i)) 0 0.46 <
      0.04 * leftEffort p (centerLo i+q) d

theorem cut_box (hi : IncomingData T f r a) (hj : i < 124)
    (ha : a ∈ Icc (centerLo i) (centerHi i)) (ρ : ℝ) :
    Box a (goal a ρ) r (centerLo i) (centerHi i) (goal a ρ-0.025) (goal a ρ)
      (maxLength (centerHi i)) 0 0.46 :=
  ⟨ha,end_values hj,⟨sub_le_self _ (by norm_num),le_rfl⟩,
    ⟨le_trans (by norm_num) (goal_bounds a ρ).1,(goal_bounds a ρ).2⟩,
    hi.length.2.trans (limits_monotone ha.2),⟨le_rfl,by norm_num⟩,Or.inr (Or.inr rfl)⟩

theorem cut_limit (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hx : CutTests p) :
    LimitTest T (R (p.fit T)) a := by
  intro ho
  let ρ := R (p.fit T) a
  obtain ⟨j,hj,hg,hh⟩ := center_grid (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨d,hd,hd',hc⟩ := goal_cover hh ρ
  have hb := cut_box hi hj hg ρ
  have hm := test_bill ht hk hp hi ho hb
  have hn := floor_cost hp (add_le_add hg.1 (le_refl (goal a ρ))) hd' hc
  exact not_le.mpr (hx j hj _ _ hd) (hn.trans hm)

theorem forced_exit (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hx : CutTests p) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q :=
  find_exit ht hp (by rw [hk];norm_num) hi (cut_limit ht hk hp hi ha hx)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterAmount -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {l A q L v t m n : ℕ}

theorem join_costs {a b d e f h : ℕ} {x y u z : ℝ} {cost : F}
    (hs : source a b d e f h cost)
    (hx : x ≤ (charge a b).val)
    (hy : y ≤ (common e).val - (reward d e).val)
    (hu : (common h).val - (payment f h).val - (charge f h).val ≤ u)
    (hz : z ≤ cost.val) :
    0.04*(x+y)+z < 0.04*u := by
  have hh := below_val hs
  simp only [val_plus,val_times,show (g 40).val=0.04 by rw [val_g];norm_num] at hh
  linarith only [hx,hy,hu,hz,hh]

theorem certified_cell (hp : p.σ=5) (hc : Checked l A q L v t m n)
    (hv : b0 (pt A) (pt q) 0=pt v) :
    bill p (pt l) (pt A) (pt q-0.025) (pt q) (pt L) 0 0.46 <
      0.04*leftEffort p (pt l+pt q) (pt t) := by
  have ht := table_val hp hc
  obtain ⟨_,_,⟨_,h₀,h₁,_,_,hl,ha,_⟩,hs⟩ := hc
  simp only [bill,hv]
  apply join_costs hs _ _ _ ht
  · rw [show pt l+(pt q-0.025)=pt (l+q-25) by
      rw [delta_val (by omega),sum_val,show pt 25=0.025 by norm_num [pt]];ring]
    apply charge_upper hp (by omega) (by omega)
    rw [delta_val (by omega),delta_val (by omega),sum_val,sum_val]
    ring
  · rw [←sum_val]
    apply left_upper hp (by omega) (by omega)
    · rw [sum_val,sum_val,sum_val,show pt 25=0.025 by norm_num [pt]]
      ring
    have hh : (q:ℝ) ≤ v := by exact_mod_cast h₀
    unfold pt;linarith
  rw [←sum_val]
  apply left_lower hp (by omega) (by omega)
  rw [sum_val (l+q)]

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterFinish -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

open Saving.Near
variable {i j : ℕ}

theorem pt_start (i : ℕ) : pt (start i) = centerLo i := by
  simp only [pt,start,centerLo,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem pt_high (i : ℕ) : pt (start i+250) = centerHi i := by
  rw [sum_val,pt_start,centerHi,show pt 250=0.25 by norm_num [pt]]

theorem pt_length (A : ℕ) : pt (length A) = maxLength (pt A) := by
  have he (n : ℕ) : A ≤ 1000*n ↔ pt A ≤ n := by
    have hh : A ≤ 1000*n ↔ (A:ℝ) ≤ (1000:ℝ)*n := by norm_cast
    rw [hh,pt,div_le_iff₀ (by norm_num),mul_comm (n:ℝ)]
  have h₁ : A ≤ 20000 ↔ pt A ≤ 20 := by simpa using he 20
  have h₂ : A ≤ 26000 ↔ pt A ≤ 26 := by simpa using he 26
  have h₃ : A ≤ 34000 ↔ pt A ≤ 34 := by simpa using he 34
  simp only [length,maxLength,h₁,h₂,h₃]
  split_ifs <;> norm_num [pt]

theorem pt_trial (i j : ℕ) : b0 (pt (start i+250)) (pt (level j)) 0 = pt (trial i j) := by
  rw [pt_high,b0,centerHi,centerLo,trial,level]
  split_ifs <;> simp only [pt,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] <;> ring

theorem table_covered (hi : i < 124) (hr : Regime i q d) :
    ∃ j, tested i j ∧ q=pt (level j) ∧ 0 ≤ pt (high j) ∧ pt (high j) ≤ d := by
  unfold Regime at hr
  split at hr
  next h =>
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨0,verify0 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
    · refine ⟨1,verify1 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
    · refine ⟨2,verify2 ⟨i,h⟩,?_⟩;norm_num [pt,level,high]
  next h =>
    rcases hr with ⟨rfl,rfl⟩
    have hh : tested (i-60+60) 3 := verify3 ⟨i-60,by omega⟩
    rw [Nat.sub_add_cancel (by omega)] at hh
    refine ⟨3,hh,?_⟩;norm_num [pt,level,high]

theorem all_cuts (hp : p.σ=5) : CutTests p := by
  intro i hi q d hr
  obtain ⟨j,hc,rfl,hn,hd⟩ := table_covered hi hr
  have hh := certified_cell hp hc (pt_trial i j)
  rw [pt_length,pt_high,pt_start] at hh
  apply hh.trans_le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←trial_left hp _ hn,←trial_left hp _ (hn.trans hd)]
  apply cond_le (left_integrable _ _ _) (left_integrable _ _ _)
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hd _) le_rfl) _

theorem limit_verified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    LimitTest T (R (p.fit T)) a := cut_limit ht hk hp hi ha (all_cuts hp)

theorem exit_verified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q :=
  forced_exit ht hk hp hi ha (all_cuts hp)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14CP45Trace_M -/
@[expose] public section

/-! ### V14CP45Trace -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q u : ℝ}

/-- A low-risk optimizer strictly beyond the near trace must lie to the
right of the cut. Its basin's center cannot lie on the near branch. -/
theorem forward_of_low (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.35) : a+q < u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := Local.Low.actual ht
  obtain ⟨b,hb,hu⟩ := hf.owner hv
  have hrad := (hf.radius hb hu).trans reach_bounds.2
  have hL := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp [sideValue] at hL
  have hlt : leftSignal T (a+q) < b := by
    linarith only [hL.2.2.1, hc.spread,(abs_lt.mp hrad).2]
  have hp := Remote.canonical_policy ht
  have hop := hp.opt b
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hop
  have hw := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    hp.recv hb hop
  have hbr : a+q < b := by
    refine lt_of_not_ge ?_
    intro h
    rcases h.eq_or_lt with he | he
    · rw [he] at hb
      have hw' := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        hp.recv hb hL.1
      linarith only [hw',hlt,he]
    have hle := Wits.ordered (by norm_num) he hop hL.1
    linarith only [hle,hw,hlt]
  refine lt_of_not_ge ?_
  intro h
  have hbb : b ∈ basin (R (p.fit T)) b := mem_connectedComponentIn hb.1
  have he := (hf.grad b) hu hbb (h.trans_lt hbr)
  linarith only [he,h,hb.2,Wits.stationary hc.chosen (hf.diff u).hasDerivAt]

theorem low_is_last (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.35) :
    T (a+q) = u ∧ deriv (R (p.fit T)) u < 0 ∧
      ∀ v, Wits.Opt 0.04 (R (p.fit T)) (a+q) v → v ≤ u := by
  have hf := forward_of_low ht hk ho hc hv
  obtain ⟨h₁,h₂⟩ := Saving.trace_from_min ht (by rw [hk];norm_num) hc.chosen hf hv
  exact ⟨h₁,by linarith only [hf,Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt],h₂⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/-! ### V14GainKnot -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option Elab.async false
variable {d a x V : ℝ} {i j : ℕ} {next : Bool}

/-- Select a lower table from the nonnegative binary overlap, with a
large fixed multiplier. The small allowance pays for integer rounding. -/
def price (d e : ℝ) := 0.04*e*(2*d+e)
def costs (V d : ℝ) (j : ℕ) : ℤ :=
  max 0 ⌊(price d (step j)-V-0.0000001)*10^9⌋

theorem valid (next : Bool) (hV : V ≤ 1.6) (d D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs V d j : ℝ)/10^9 ≤ entryFloor next V d D t j := by
  intro j _
  refine ⟨1000000000,by norm_num,?_⟩
  apply le_trans _ (show savedLower V d 1000000000 j ≤
      entryFloor next V d D 1000000000 j from by
    unfold entryFloor
    split
    · exact le_max_left _ _
    exact le_rfl)
  rw [costs,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
  apply max_le
  · apply le_max_of_le_right
    split
    · exact le_max_left _ _
    exact le_rfl
  apply le_max_of_le_left
  have hx := mul_nonneg (sq_nonneg (step j))
    (short_lower (by norm_num : (0:ℝ) < 1000000000) (step (j+1))).1
  have hi := Int.floor_le ((price d (step j)-V-0.0000001)*10^9)
  unfold price at hi ⊢
  unfold harmonicCell
  linarith only [hx,hi,hV]

theorem lower (V d : ℝ) (j : ℕ) :
    price d (step j) - V - 0.000001 ≤ (costs V d j : ℝ)/10^9 := by
  have hh := Int.lt_floor_add_one ((price d (step j)-V-0.0000001)*10^9)
  rw [costs,Int.cast_max]
  have he := le_max_right ((0:ℤ):ℝ) ((⌊(price d (step j)-V-0.0000001)*10^9⌋ : ℤ):ℝ)
  linarith only [hh,he]

def bound (a d x : ℝ) := 0.08*(a+0.01)*x + 0.04*rightPiece (d+a) x

theorem square (x u y : ℝ) (hy : 0 ≤ y) :
    0.08*x*y - 0.04*y*(2*u+y) ≤ 0.04*rightPiece u x := by
  unfold rightPiece
  rcases le_total x u with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hy,sq_nonneg y]
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [sq_nonneg (x-u-y)]

theorem score_bound (hx : 0 ≤ Saving.knot i) (hv : V+0.000001 ≤ price d a) (j : ℕ) :
    (Saving.score (costs V d) i j : ℝ)/10^9 ≤ bound a d (Saving.knot i) := by
  have he : step (j+1) = step j + 0.01 := by unfold step;push_cast;ring
  rw [scale_score,he,bound]
  rcases le_total (step j) a with h|h
  · have h₀ : 0 ≤ (costs V d j:ℝ)/10^9 :=
      div_nonneg (Int.cast_nonneg (le_max_left _ _)) (by positivity)
    have hh : 0 ≤ rightPiece (d+a) (Saving.knot i) := sq_nonneg _
    linarith only [h₀,hh,mul_nonneg hx (sub_nonneg.mpr h)]
  have hh := lower V d j
  have hs := square (Saving.knot i) (d+a) (step j-a) (sub_nonneg.mpr h)
  unfold price at hv hh
  linarith only [hv,hh,hs]

theorem far_bound (hx : 0 ≤ x) (ha : a ≤ 8) (hv : V+0.000001 ≤ price d a) :
    Saving.far V d x ≤ bound a d x := by
  have hh := square x (d+a) (8-a) (sub_nonneg.mpr ha)
  unfold price at hv
  unfold Saving.far bound
  rcases le_total x (d+8) with h|h
  · rw [max_eq_left (by linarith only [h] : 0 ≤ d+8-x)]
    linarith only [hh,hv,hx]
  rw [max_eq_right (by linarith only [h] : d+8-x ≤ 0),rightPiece,
    max_eq_left (by linarith only [h,ha] : 0 ≤ x-(d+a))]
  linarith only [hv,hx]

theorem knot_bound (next : Bool) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V+0.000001 ≤ price d a) (i : ℕ) :
    savedCeil next V d (costs V d) i ≤ bound a d (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot;positivity
  have hh : (winningScore (costs V d) i:ℝ)/10^9 ≤ bound a d (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold bound rightPiece;positivity) (score_bound hx hv _)
  have he := max_le hh (far_bound hx ha' hv)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
end

/-! ### V14SavingOuterSweep -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u m L β ξ c : ℝ} {s i j k : ℕ}

/-- Use the cell on the right at 20 and 25. At 41 use the last cell. -/
theorem center_grid_bands (ha : 10 ≤ a) (hu : a ≤ 41) :
    ∃ s : ℕ, s < 124 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      (s < 40 ↔ a < 20) ∧ (s < 60 ↔ a < 25) := by
  by_cases he : a=20
  · subst a
    exact ⟨40,by norm_num [centerLo,centerHi]⟩
  obtain ⟨s,hs,hg,hh⟩ := center_grid ha hu
  refine ⟨s,hs,hg,?_,hh⟩
  unfold centerHi centerLo at hg
  constructor
  · intro hx
    have hh' : (s:ℝ) ≤ 39 := by exact_mod_cast (show s ≤ 39 by omega)
    exact lt_of_le_of_ne (by linarith only [hg.2,hh']) he
  intro hx
  exact_mod_cast (show (s:ℝ) < 40 by linarith only [hg.1,hx])

/-- Exactly the three early rows, the single middle row, and the late row. -/
inductive RowCode (s : ℕ) : ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | short (h : s < 40) : RowCode s 1.9 2.7 0.125 0.25 0.26
  | medium (h : s < 40) : RowCode s 2.7 3.65 0.175 0.15 0.35
  | long (h : s < 40) : RowCode s 3.65 (maxLength (centerHi s)) 0.25 0 0.46
  | middle (h : 40 ≤ s) (h' : s < 60) : RowCode s 1.9 (maxLength (centerHi s)) 0.15 0 0.46
  | late (h : 60 ≤ s) : RowCode s 2.5 (maxLength (centerHi s)) 0.20 0 0.46

theorem row_code (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (h₁ : s < 40 ↔ a < 20) (h₂ : s < 60 ↔ a < 25) :
    RowCode s m L β ξ c := by
  have hw := hb.weight
  rcases hb.code with ⟨rfl,rfl,rfl,rfl,h⟩|⟨rfl,rfl,rfl,rfl,h⟩|⟨h,rfl,rfl,rfl⟩
  · have hh : β=0.125 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .short (h₁.mpr h)
  · have hh : β=0.175 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .medium (h₁.mpr h)
  rcases h with ⟨rfl,he⟩|⟨_,he⟩
  · have hh : β=0.25 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .long (h₁.mpr he)
  rcases hw with ⟨hh,_⟩|⟨_,hh,rfl,rfl⟩|⟨hh,rfl,rfl⟩
  · exact (not_lt.mpr he hh).elim
  · exact .middle (le_of_not_gt (fun h => not_lt.mpr he (h₁.mp h))) (h₂.mpr hh)
  exact .late (le_of_not_gt (fun h => not_lt.mpr hh (h₂.mp h)))

/-- The numerical hypotheses. No optimal-strategy quantifiers,
    arbitrary branch-count assumption, or first-pass use of improved savings.
    At pass two one may reuse the first pass on the *same* cell. -/
def Sweep (p : Parameters) (next : Bool) : Prop :=
  ∀ (s i j k : ℕ) (m L β ξ c y w : ℝ), RowCode s m L β ξ c →
    Necessary p next s i j k m L β ξ c y w →
    (next → TestOne i j k) →
    if next then TestTwo s i j k else TestOne i j k

theorem exterior_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (h₁ : Sweep p false) (h₂ : Sweep p true) :
    ExteriorTests T (R (p.fit T)) r a := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  refine ⟨Calc.limit_verified ht hk hp hi ha,?_,?_⟩
  · intro L q hq hq' hu hr hd u hc
    have ho := candidate_reach ht hk' hi hu hr hd
    have hq'' := hq'.trans_le hu
    obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hq''
    have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
      (next:=false) (by simp)
    exact passes hh hg (h₁ _ _ _ _ _ _ _ _ _ _ _ row hn (by simp))
  intro L q hq hq' hu hr hd hf _
  have ho := candidate_reach ht hk' hi hu hr hd
  have hq'' := hq'.trans_le hu
  have hc := actual_candidate ht hk' hi hr hd
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hq''
  have hn (next : Bool) := necessary (next:=next) ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
  have hf₁ : TestOne i j k :=
    h₁ _ _ _ _ _ _ _ _ _ _ _ row (hn (next:=false) (by simp)) (by simp)
  exact second_pass he hh
    (h₂ _ _ _ _ _ _ _ _ _ _ _ row (hn (next:=true) (fun _ => hf)) (fun _ => hf₁))


/-- The E.5 hypothesis is needed only at incoming centers, not at arbitrary signals. -/
def MarkedIncoming (T f : ℝ → ℝ) : Prop :=
  ∀ r a, IncomingData T f r a → a ≤ 41 → Marked.ThreeBounds f a

theorem advance_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Sweep p false) (h₂ : Sweep p true) :
    Advances T (R (p.fit T)) :=
  using_checks ht hp (by rw [hk]; norm_num) hj fun r a hi ha =>
    exterior_of_sweeps ht hp hk hi ha (hm r a hi ha) h₁ h₂

theorem cover_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Sweep p false) (h₂ : Sweep p true)
    (hi : IncomingData T (R (p.fit T)) r a) :
    (∃ n ≤ 8, ∃ b, Chain T (R (p.fit T)) n a b ∧ 41 < b) ∧
    (∀ x ∈ Icc a 41, Center (R (p.fit T)) x →
      ∃! z : ℝ × ℝ, Step T (R (p.fit T)) x z.1 z.2) := by
  have hadv := advance_of_sweeps ht hp hk hm hj h₁ h₂
  exact ⟨reaches_41 hadv hi,fun _ hx hc => all_after hadv hi hc hx⟩

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
end
