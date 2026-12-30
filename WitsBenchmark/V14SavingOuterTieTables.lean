/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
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
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.V14SavingNearInduction

public import WitsBenchmark.V14SavingOuterEnvelopeTwo


public import WitsBenchmark.V14GeoEffortBound
public import WitsBenchmark.V14SavingOuterTiltPrice
public import WitsBenchmark.V14CP63Moment_M

/- Source module: V14SavingNearTied -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

/-- The displacement from the cut is signed. Neither side of zero is excluded. -/
theorem signed_bounds (h : Candidate T (R f) a q u) (hr : R f a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R f a)) :
    (u-(a+q))^2 ≤ q^2+5.5 ∧ u-a < 12 ∧ R f u < 1.60 := by
  have hi := hu.trans_le (goal_bounds _ _).2
  have hh : (u-(a+q))^2 ≤ q^2+5.5 := by linarith only [hr,h.high,R_nn f u]
  have hm : q^2 ≤ 5.75^2 := pow_le_pow_left₀ (by linarith only [hq]) hi.le 2
  have hd : u-(a+q) < 6.25 := by
    by_contra! hh'
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.25) hh' 2
    linarith only [hh,hb,hm]
  exact ⟨hh,by linarith only [hi,hd],by linarith only [hr,h.high,hm,sq_nonneg (u-(a+q))]⟩

theorem risk_marks (ha : a<25) (hu : q < goal a ρ) :
    q < 5.45 ∧ (4.55 ≤ q → ρ < 0.20) ∧ (4.95 ≤ q → ρ < 0.16) := by
  rw [goal,if_neg (not_le.mpr ha)] at hu
  split_ifs at hu <;> refine ⟨?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith

def node (i : ℕ) := (i:ℝ)/40
def floorV (k : ℕ) := (k:ℝ)/100
def floorD (i j : ℕ) := node i-node j
def slopeEdge (j : ℕ) := rate (node j+0.025)
def gapFloor (i j : ℕ) := node i-slopeEdge j*(node j+0.025)

structure TieBox (i j k : ℕ) (q D V : ℝ) : Prop where
  signal : 101 ≤ i ∧ i ≤ 489
  offset : 48 ≤ j ∧ j ≤ 229
  loss : k < 160
  qCell : q ∈ Ico (node j) (node j+0.025)
  dCell : D ∈ Ico (floorD i j) (floorD i j+0.025)
  vCell : V ∈ Ico (floorV k) (floorV k+0.01)

theorem cover_signed (hq : q ∈ Ioo (1.2:ℝ) 5.75) (hd : D+q ∈ Ioo (2.55:ℝ) 12)
    (hv : V ∈ Ico (0:ℝ) 1.60) : ∃ i j k, TieBox i j k q D V := by
  let j := ⌊40*q⌋₊
  have hj : (j:ℝ) ≤ 40*q := Nat.floor_le (by linarith only [hq.1])
  have hj' : 40*q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  let i := ⌊40*D+j⌋₊
  have hi : (i:ℝ) ≤ 40*D+j := Nat.floor_le (by linarith only [hd.1,hj'])
  have hi' : 40*D+j < (i:ℝ)+1 := Nat.lt_floor_add_one _
  let k := ⌊100*V⌋₊
  have hk : (k:ℝ) ≤ 100*V := Nat.floor_le (by linarith only [hv.1])
  have hk' : 100*V < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,j,k,⟨?_,?_⟩,⟨?_,?_⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact Nat.lt_iff_add_one_le.mp (show 100 < i by
      exact_mod_cast (show (100:ℝ) < i by linarith only [hi',hj',hd.1]))
  · exact_mod_cast (show (i:ℝ) ≤ 489 by linarith only [hi,hj,hd.2])
  · exact Nat.lt_iff_add_one_le.mp (show 47 < j by
      exact_mod_cast (show (47:ℝ) < j by linarith only [hj',hq.1]))
  · have : j < 230 := by exact_mod_cast (show (j:ℝ)<230 by linarith only [hj,hq.2])
    omega
  · exact_mod_cast (show (k:ℝ) < 160 by linarith only [hk,hv.2])
  all_goals simp only [node,floorV,floorD]; linarith only [hi,hi',hj,hj',hk,hk']

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingOuterTieAmount -/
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
variable {i j k s : ℕ} {β L c ξ M V D N ρ : ℝ}

def minEffort (i j : ℕ) :=
  0.04 * (max (max (floorD i j) (-floorD i j-0.025)) 0)^2
def maxEffort (i j : ℕ) :=
  0.04 * max ((floorD i j)^2) ((floorD i j+0.025)^2)

theorem endpoints (h : TieBox i j k q D V) :
    minEffort i j ≤ 0.04*D^2 ∧ 0.04*D^2 ≤ maxEffort i j := by
  obtain ⟨hl,hu⟩ := h.dCell
  constructor
  · have he : max (max (floorD i j) (-floorD i j-0.025)) 0 ≤ |D| :=
      max_le (max_le (hl.trans (le_abs_self _))
        (le_trans (by linarith only [hu] : -floorD i j-0.025 ≤ -D) (neg_le_abs _))) (abs_nonneg _)
    have hp := pow_le_pow_left₀ (le_max_right _ _) he 2
    rw [sq_abs] at hp
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total D 0 with hh|hh
  · have ht := pow_le_pow_left₀ (neg_nonneg.mpr hh) (neg_le_neg hl) 2
    rw [neg_sq,neg_sq] at ht
    exact le_max_of_le_left ht
  exact le_max_of_le_right (pow_le_pow_left₀ hh hu.le 2)

def minPrice (i j k : ℕ) :=
  max (0.032*(node j)^2) (floorV k+minEffort i j)

theorem price_test (hc : Candidate T (R f) a q u)
    (h : TieBox i j k q (u-(a+q)) (R f u)) (hr : R f a ≤ ρ) :
    minPrice i j k ≤ R f u+0.04*(u-(a+q))^2 ∧
    R f u+0.04*(u-(a+q))^2 ≤ ρ+0.04*(node j+0.025)^2 ∧
    0.032*(node j)^2-maxEffort i j ≤ R f u ∧
    floorV k+minEffort i j ≤ ρ+0.04*(node j+0.025)^2 := by
  have hq : 0 ≤ node j := by unfold node; positivity
  have h₁ := pow_le_pow_left₀ hq h.qCell.1 2
  have h₂ := pow_le_pow_left₀ (hq.trans h.qCell.1) h.qCell.2.le 2
  obtain ⟨hl,hu⟩ := endpoints h
  have hh := add_le_add h.vCell.1 hl
  have hlow : 0.032*(node j)^2 ≤ R f u+0.04*(u-(a+q))^2 :=
    by linarith only [R_nn f a,h₁,hc.low]
  have hhigh := hc.high.trans (add_le_add hr (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
  exact ⟨max_le hlow hh,hhigh,by linarith only [hlow,hu],hh.trans hhigh⟩

theorem minPrice_nn (i j k : ℕ) : 0 ≤ minPrice i j k :=
  le_max_of_le_left (by positivity)

theorem price_cone (ht : T ∈ p.canonical)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u)) :
    coneMean p (a+q) (minPrice i j k) ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)) := by
  apply cone_lower ht (minPrice_nn i j k)
  intro v
  have hp := (price_test hc hh le_rfl).1
  exact le_trans (by rw [row,add_comm]; exact hp) (hc.chosen v)

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterLevels -/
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
variable {c ρ : ℝ}

theorem cone_cost (c s : ℝ) :
    cone c s = 0.04 * leftPiece (5*sqrt c) s := by
  unfold leftPiece cone
  rw [max_comm 0,show sqrt c-0.2*s=0.2*(5*sqrt c-s) by ring,
    ← mul_zero (0.2:ℝ),←mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.2),mul_pow]
  norm_num

theorem cone_cost_mean (hp : p.σ=5) (r c : ℝ) :
    coneMean p r c = 0.04 * leftEffort p r (5*sqrt c) := by
  unfold coneMean
  simp_rw [cone_cost]
  rw [integral_const_mul,trial_left hp _ (by positivity)]

theorem floor_cost (hp : p.σ=5) (hl : l ≤ r) (hd : 0 ≤ d) (hc : 0.04*d^2 ≤ c) :
    0.04 * leftEffort p l d ≤ coneMean p r c := by
  have h1 : 0.2*d ≤ sqrt c := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d ≤ 5*sqrt c := by linarith only [h1]
  rw [cone_cost_mean hp,←trial_left hp l hd,←trial_left hp r (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (left_order hp hl d).trans
  apply cond_le (left_integrable _ _ _) (left_integrable _ _ _)
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h2 _) le_rfl) _

def centerLo (i : ℕ) := 10+(i:ℝ)/4
def centerHi (i : ℕ) := centerLo i+0.25

theorem center_grid (ha : 10 ≤ a) (hu : a ≤ 41) :
    ∃ i : ℕ, i < 124 ∧ a ∈ Icc (centerLo i) (centerHi i) ∧ (i < 60 ↔ a < 25) := by
  let k := ⌊4*(a-10)⌋₊
  have hl : (k:ℝ) ≤ 4*(a-10) := Nat.floor_le (by linarith)
  have hh : 4*(a-10) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rcases lt_or_ge k 124 with h|h
  · refine ⟨k,h,?_,?_⟩
    · unfold centerHi centerLo
      constructor <;> linarith
    constructor
    · intro hk
      have h' : (k:ℝ) ≤ 59 := by exact_mod_cast (show k ≤ 59 by omega)
      linarith
    intro hk
    exact_mod_cast (show (k:ℝ) < 60 by linarith)
  have h' : 124 ≤ (k:ℝ) := by exact_mod_cast h
  refine ⟨123,by decide,?_,?_⟩
  · norm_num [centerHi,centerLo]
    constructor <;> linarith
  norm_num
  linarith

theorem end_values {i : ℕ} (hi : i < 124) :
    centerHi i ∈ Icc (10:ℝ) 41 := by
  have h : (i:ℝ) ≤ 123 := by exact_mod_cast (show i ≤ 123 by omega)
  have h' : 0 ≤ (i:ℝ) := by positivity
  unfold centerHi centerLo
  constructor <;> linarith

def Regime (i : ℕ) (q d : ℝ) :=
  if i < 60 then (q=4.55 ∧ d=4.64349) ∨ (q=4.95 ∧ d=4.85818) ∨ (q=5.45 ∧ d=4.87462)
  else (q=5.75 ∧ d=5.14295)

theorem goal_cover {i : ℕ} (h : i<60 ↔ a<25) (ρ : ℝ) :
    ∃ d, Regime i (goal a ρ) d ∧ 0 ≤ d ∧
      0.04*d^2 ≤ baseRisk a ρ + 0.032*(goal a ρ)^2 := by
  unfold goal baseRisk Regime
  simp only [h]
  by_cases h₁ : 25 ≤ a
  · simp only [if_pos h₁,if_neg (not_lt.mpr h₁)]
    exact ⟨5.14295,⟨trivial,rfl⟩,by norm_num,by norm_num⟩
  simp only [if_neg h₁,if_pos (lt_of_not_ge h₁)]
  split_ifs
  · exact ⟨4.64349,Or.inl ⟨rfl,rfl⟩,by norm_num,by norm_num⟩
  · exact ⟨4.85818,Or.inr (Or.inl ⟨rfl,rfl⟩),by norm_num,by norm_num⟩
  exact ⟨4.87462,Or.inr (Or.inr ⟨rfl,rfl⟩),by norm_num,by norm_num⟩


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieSelect -/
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

structure Bands (a L A m M β ξ c : ℝ) : Prop where
  range : L ∈ Icc m M
  weight : WeightBand a m β
  labor : ξ ∈ Icc (0:ℝ) 0.25
  radius : RadiusOK a L c
  code : (m=1.9 ∧ M=2.7 ∧ ξ=0.25 ∧ c=0.26 ∧ a<20) ∨
    (m=2.7 ∧ M=3.65 ∧ ξ=0.15 ∧ c=0.35 ∧ a<20) ∨
    ((m=3.65 ∧ a<20 ∨ m=minLength a ∧ 20 ≤ a) ∧ M=maxLength A ∧ ξ=0 ∧ c=0.46)

variable {A L M β ξ c D V : ℝ} {i j k i' : ℕ}

theorem band_select (hi : IncomingData T f r a) (ha : a ≤ A) :
    ∃ m M β ξ c, Bands a (a-r) A m M β ξ c := by
  have hl := hi.length.1
  have hu := hi.length.2.trans (limits_monotone ha)
  by_cases h : a<20
  · rw [minLength,if_pos (show a<25 by linarith)] at hl
    rcases le_or_gt (a-r) 2.7 with hx|hx
    · exact ⟨1.9,2.7,0.125,0.25,0.26,⟨hl,hx⟩,Or.inl ⟨h,Or.inl ⟨rfl,rfl⟩⟩,
        ⟨by norm_num,le_rfl⟩,Or.inl ⟨h,hx,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,h⟩⟩
    rcases le_or_gt (a-r) 3.65 with hy|hy
    · exact ⟨2.7,3.65,0.175,0.15,0.35,⟨hx.le,hy⟩,Or.inl ⟨h,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,
        ⟨by norm_num,by norm_num⟩,Or.inr (Or.inl ⟨h,hy,rfl⟩),Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h⟩)⟩
    exact ⟨3.65,maxLength A,0.25,0,0.46,⟨hy.le,hu⟩,Or.inl ⟨h,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,
      ⟨le_rfl,by norm_num⟩,Or.inr (Or.inr rfl),Or.inr (Or.inr ⟨Or.inl ⟨rfl,h⟩,rfl,rfl,rfl⟩)⟩
  have h' := le_of_not_gt h
  have hw : ∃ β, WeightBand a (minLength a) β := by
    rcases lt_or_ge a 25 with ht|ht
    · exact ⟨0.15,Or.inr (Or.inl ⟨h',ht,if_pos ht,rfl⟩)⟩
    exact ⟨0.20,Or.inr (Or.inr ⟨ht,if_neg (not_lt.mpr ht),rfl⟩)⟩
  obtain ⟨β,hβ⟩ := hw
  exact ⟨minLength a,maxLength A,β,0,0.46,⟨hl,hu⟩,hβ,⟨le_rfl,by norm_num⟩,
    Or.inr (Or.inr rfl),Or.inr (Or.inr ⟨Or.inr ⟨rfl,h'⟩,rfl,rfl,rfl⟩)⟩

theorem grid_box (hi : i < 124) (ha : a ∈ Icc (centerLo i) (centerHi i))
    (hb : Bands a (a-r) (centerHi i) m M β ξ c)
    (hc : TieBox j k i' q D V) :
    Box a q r (centerLo i) (centerHi i) (node k) (node k+0.025) M ξ c := by
  have hl : (48:ℝ) ≤ k := by exact_mod_cast hc.offset.1
  have hu : (k:ℝ) ≤ 229 := by exact_mod_cast hc.offset.2
  refine ⟨ha,end_values hi,Ico_subset_Icc_self hc.qCell,?_,hb.range.2,hb.labor,hb.radius⟩
  unfold node
  constructor <;> linarith only [hl,hu]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingNearTiedGap -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

variable {i j K : ℕ}

theorem gap_valid (hb : TieBox i j K q D V) (_hq : 1.2 < q)
    (hu : u-a=D+q) (hg : u-a-rate q*q ≤ u-leftSignal T (a+q)) :
    gapFloor i j ≤ u-leftSignal T (a+q) ∧
    u-a ∈ Ico (node i) (node i+0.05) ∧ 0 < gapFloor i j := by
  have hq' := hb.qCell
  have hd := hb.dCell
  unfold floorD at hd
  have hd' : u-a ∈ Ico (node i) (node i+0.05) := by
    constructor <;> linarith only [hu,hq'.1,hq'.2,hd.1,hd.2]
  have hh : rate q*q ≤ slopeEdge j*(node j+0.025) := by
    unfold slopeEdge rate
    have hh := hq'.2
    split_ifs <;> linarith
  have hn : 101 ≤ (i:ℝ) := by exact_mod_cast hb.signal.1
  have hj : (j:ℝ) ≤ 229 := by exact_mod_cast hb.offset.2
  unfold gapFloor
  refine ⟨by linarith only [hg,hh,hd'.1],hd',?_⟩
  unfold slopeEdge rate node
  split <;> linarith only [hn,hj]

theorem every_candidate (h : Candidate T (R f) a q u) (hr : R f a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R f a)) :
    ∃ i j k, TieBox i j k q (u-(a+q)) (R f u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      u-a ∈ Ico (node i) (node i+0.05) ∧ 0 < gapFloor i j := by
  obtain ⟨_,hd,hv⟩ := signed_bounds h hr hq hu
  have he : u-a=u-(a+q)+q := by ring
  obtain ⟨i,j,k,hb⟩ := cover_signed ⟨hq,hu.trans_le (goal_bounds _ _).2⟩
    (D:=u-(a+q)) (by rw [←he]; exact ⟨h.spread,hd⟩) ⟨R_nn f u,hv⟩
  exact ⟨i,j,k,hb,gap_valid hb hq he h.gap⟩

def TestOne (i j K : ℕ) :=
  4.2 < gapFloor i j ∧ 2.30 < node j ∧ 1.9 ≤ floorD i j ∧
  floorD i j < 5.85 ∧ floorV K < 0.27

theorem passes (hb : TieBox i j K q (u-(a+q)) (f u))
    (hg : gapFloor i j ≤ u-leftSignal T (a+q)) (ht : TestOne i j K) :
    4.2 < u-leftSignal T (a+q) ∧ 2.30 < q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧ f u < 0.27 := by
  obtain ⟨ha,hl,hm,hn,hk⟩ := ht
  have hD : floorD i j + 0.025 ≤ 5.85 := by
    unfold floorD node at hn ⊢
    have he : i < j+234 := by
      exact_mod_cast (show (i:ℝ) < (j:ℝ)+234 by linarith only [hn])
    have hh : (i:ℝ) ≤ (j:ℝ)+233 := by exact_mod_cast (show i ≤ j+233 by omega)
    linarith only [hh]
  have hV : floorV K + 0.01 ≤ 0.27 := by
    unfold floorV at hk ⊢
    have he : K < 27 := by exact_mod_cast (show (K:ℝ)<27 by linarith only [hk])
    have hh : (K:ℝ) ≤ 26 := by exact_mod_cast (show K ≤ 26 by omega)
    linarith only [hh]
  exact ⟨ha.trans_le hg,hl.trans_le hb.qCell.1,
    ⟨hm.trans hb.dCell.1,hb.dCell.2.trans_le hD⟩,hb.vCell.2.trans_le hV⟩

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingOuterPress -/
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


variable {g N : ℝ} {E : Set ℝ} {B : ℝ → ℝ}

def barrierCost (g : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  φ 0 z * barrier (g*B z/(1+B z)) (-z) ^ 2
def dualCost (N : ℝ) (B : ℝ → ℝ) (z : ℝ) := φ 0 z * (N*B z/(B z+N))

theorem barrier_cost (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (he : MeasurableSet E)
    (hz : ∀ z ∈ E, z < 0) (hn : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, barrierCost g B z) ≤ R (p.fit T) u := by
  haveI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hr : 0 ≤ 2*p.σ := by have := p.hs; positivity
  let d := fun z => p.fit T (u+z)-u
  have hm : Measurable d := by unfold d;fun_prop
  have hi : Integrable (fun z => (0-d (0+z))^2) noise := by
    simpa [d,noise] using R_integrable hc hr (Remote.canonical_policy ht).recv u
  have hh : R (p.fit T) u = R d 0 := by simp [R,d]
  rw [hh,translated 0 hm]
  have hv := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s:=E)
    hv (.of_forall (fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (sq_nonneg _))) hv.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz'
  rw [barrierCost,mul_comm,show 0-d z = u-p.fit T (u+z) by unfold d;ring]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _ _).le
  have hu := (trace_bound ht ho hg hgap (hn z) (hb z hz') (hz z hz')).trans
    (max_le (le_abs_self _) (abs_nonneg _))
  simpa only [sq_abs] using! pow_le_pow_left₀ (le_max_right _ _) hu 2

theorem dual_point (hn : 0 < N) (hv : 0 < B z)
    (hb : B z ≤ prob p.source (Iic r) T u z) :
    dualCost N B z ≤ harm (Packet.P p.source (Iic r) T (z+u)) (N*φ u (z+u)) := by
  have hh := (le_div_iff₀ (phi_pos _ _)).mp hb
  rw [add_comm u z] at hh
  rw [shifted_φ,sub_self]
  apply le_trans _ (lower_harm (mul_pos hv (phi_pos _ _)) (mul_pos hn (phi_pos _ _)).le hh)
  rw [dualCost,harm,←add_mul]
  have hp := phi_pos 0 z
  exact le_of_eq (by field_simp)

theorem dual_integral (ht : T ∈ p.canonical)
    (hn : 0 < N) (he : MeasurableSet E) (hv : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, dualCost N B z) ≤
      ∫ y, harm (Packet.P p.source (Iic r) T y) (N*φ u y) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hi := (integrated hp hh u hn.le).comp_add_right u
  conv_rhs => rw [← integral_add_right_eq_self _ u]
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi
    (.of_forall (fun z => (sum_harm (hh _) (mul_pos hn (phi_pos _ _)).le).1)))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (div_pos (mul_pos hn (hv z)) (add_pos (hv z) hn)).le))
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz
  exact dual_point hn (hv z) (hb z hz)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieRectangles -/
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


variable {i j k : ℕ} {F : ℝ → ℝ} {B' : ℝ} {w : ℕ → ℝ}

def edge (i : ℕ) := -((i:ℝ)/100)
def rectangles (i n : ℕ) (w : ℕ → ℝ) :=
  ∑ j ∈ Finset.range n, w (i+j)/100

theorem edge_order (i j : ℕ) (h : i ≤ j) : edge j ≤ edge i := by
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  unfold edge
  linarith only [hh]

theorem edge_step (i : ℕ) : edge (i+1) = edge i-0.01 := by
  simp only [edge,Nat.cast_add,Nat.cast_one];ring

theorem lower_sum (i n : ℕ) (hi : IntegrableOn F (Ioc (edge (i+n)) (edge i)))
    (h : ∀ j, i ≤ j → j < i+n → ∀ z ∈ Ioc (edge (j+1)) (edge j), w j ≤ F z) :
    rectangles i n w ≤ ∫ z in Ioc (edge (i+n)) (edge i), F z := by
  induction n with
  | zero => simp [rectangles]
  | succ n ih =>
    let a := edge (i+n+1)
    let b := edge (i+n)
    have he : a=b-0.01 := edge_step _
    have h₁ : a ≤ b := by linarith only [he]
    have h₂ : b ≤ edge i := edge_order _ _ (by omega)
    have hs : IntegrableOn F (Ioc a b) := hi.mono_set (Ioc_subset_Ioc le_rfl h₂)
    have ht : IntegrableOn F (Ioc b (edge i)) := hi.mono_set (Ioc_subset_Ioc h₁ le_rfl)
    have hcell : (∫ _ in Ioc a b, w (i+n)) ≤ ∫ z in Ioc a b, F z :=
      setIntegral_mono_on (integrableOn_const (ne_of_lt (measure_Ioc_lt_top)))
        hs measurableSet_Ioc (h (i+n) (by omega) (by omega))
    rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,
      max_eq_left (sub_nonneg.mpr h₁),he] at hcell
    have hy : w (i+n)/100 ≤ ∫ z in Ioc a b, F z := by
      rw [he];exact le_trans (le_of_eq (by ring)) hcell
    have hd : Disjoint (Ioc a b) (Ioc b (edge i)) := disjoint_left.mpr
      (fun _ hx hy => not_lt_of_ge hx.2 hy.1)
    change rectangles i (n+1) w ≤ ∫ z in Ioc a (edge i), F z
    rw [← Ioc_union_Ioc_eq_Ioc h₁ h₂,setIntegral_union hd measurableSet_Ioc hs ht,
      rectangles,Finset.sum_range_succ,add_comm]
    exact add_le_add hy (ih ht (fun j hj hj' => h j hj (by omega)))

theorem odds_order (hM : 0 < m) (hB : 0 ≤ B') (hz : z ≤ y) :
    baseOdds m B' y ≤ baseOdds m B' z :=
  mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (add_le_add hz le_rfl) (neg_nonpos.mpr hB))) hM.le

theorem phi_edge (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    bell (-edge (i+1)) ≤ φ 0 z := by
  have hh : edge i ≤ 0 := by unfold edge; exact neg_nonpos.mpr (by positivity)
  rw [bell_neg]
  exact phi_increasing hz.1.le (hz.2.trans hh)

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPressLoss -/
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
variable {g N : ℝ} {E : Set ℝ} {B : ℝ → ℝ}

theorem restricted_dual (ht : T ∈ p.canonical) (hn : 0 < N)
    (he : MeasurableSet E) (hl : E ⊆ Ici l) (hv : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, dualCost N B z) ≤ ∫ y in Ici (l+u),
      harm (Packet.P p.source (Iic r) T y) (N*φ u y) := by
  let J := fun y => harm (Packet.P p.source (Iic r) T y) (N*φ u y)
  obtain ⟨hp,hh⟩ := density_data ht r
  have hi : Integrable (fun z => (Ici (l+u)).indicator J (z+u)) :=
    ((integrated hp hh u hn.le).indicator measurableSet_Ici).comp_add_right u
  have hh' (z : ℝ) : 0 ≤ (Ici (l+u)).indicator J (z+u) :=
    indicator_nonneg (fun y _ => (sum_harm (hh y) (mul_pos hn (phi_pos u y)).le).1) _
  conv_rhs => rw [← integral_indicator measurableSet_Ici,←integral_add_right_eq_self _ u]
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi (.of_forall hh'))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (div_pos (mul_pos hn (hv z)) (add_pos (hv z) hn)).le))
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz
  rw [indicator_of_mem (show z+u ∈ Ici (l+u) from add_le_add (show l ≤ z from hl hz) (le_refl u))]
  exact dual_point hn (hv z) (hb z hz)

theorem departure_debit (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r)
    (hn : 0 < N) (he : MeasurableSet E) (hl : E ⊆ Ici l)
    (hv : ∀ z, 0 < B z) (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    g^2*(∫ z in E, dualCost N B z)-N*R (p.fit T) u ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  have hh := (switch_order (Saving.pair ht) ho hgap).1
  have hj := (lemma_S3_6 p ht.1 ht.2.1 hh).2 u (l+u) N
    (sub_le_self u hg.le) hn.le
  rw [sub_sub_cancel] at hj
  exact le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (restricted_dual ht hn he hl hv hb) (sq_nonneg g)) le_rfl) hj


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPressPair -/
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
variable {g N D M L A Q β : ℝ} {E E' : Set ℝ}

theorem pressure_bounds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) (hM : 0 < M)
    (hD : u-a ≤ D) (hd : d ≤ u-a)
    (hc : Opt 0.04 (R (p.fit T)) (a+q) u)
    (hg : 0 < g) (hj : g ≤ u-leftSignal T (a+q))
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hb : E ⊆ Ico (1-d) 0) (hb' : E' ⊆ Icc (1-d) 0) (hn : 0 < N) :
    (∫ z in E, barrierCost g (baseOdds M (D+β)) z) ≤ R (p.fit T) u ∧
    g^2*(∫ z in E', dualCost N (baseOdds M (D+β)) z)-N*R (p.fit T) u ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have hc' : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk]; exact hc
  have hv (z : ℝ) : 0 < baseOdds M (D+β) z := mul_pos hM (exp_pos _)
  have hu (z : ℝ) (hz : 1-d ≤ z) := odds_estimate ht hp hk hi ho hl hw ha hq hQ hm hM hD
    (show 1 ≤ u-a+z by linarith only [hd,hz])
  exact ⟨barrier_cost ht hc' hg hj he (fun _ hz => (hb hz).2)
    hv (fun z hz => hu z (hb hz).1),
    departure_debit ht hc' hg hj hn he' (l:=1-d) (fun _ hz => (hb' hz).1)
      hv (fun z hz => hu z (hb' hz).1)⟩

theorem relative_barrier (hg : 0 < g) (hG : g ≤ B) (hc : 0 ≤ x) (ha : 0 < a) :
    barrier (g*x) a/g ≤ barrier (B*x) a/B := by
  have hB := hg.trans_le hG
  have hh : max (1-a*(B*x)) 0 ≤ max (1-a*(g*x)) 0 :=
    max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hG hc) ha.le) _) le_rfl
  have hs := pow_le_pow_left₀ (le_max_right _ _) hh 2
  let r := (max (1-a*(g*x)) 0)^2/(0.734*a)
  let s := (max (1-a*(B*x)) 0)^2/(0.734*a)
  have h₁ : s ≤ r := div_le_div_of_nonneg_right hs (by positivity)
  have h₂ : s*g ≤ r*B := mul_le_mul h₁ hG hg.le (by unfold r; positivity)
  rw [div_le_div_iff₀ hg hB,barrier,barrier,
    max_mul_of_nonneg _ _ hB.le,max_mul_of_nonneg _ _ hg.le]
  apply max_le_max _ (by simp)
  change (g*x-r)*B ≤ (B*x-s)*g
  linarith only [h₂]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieMass -/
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


variable {i j : ℕ} {D M N G g : ℝ}

def rateRect (M D G : ℝ) (i : ℕ) :=
  let P := baseOdds M D (edge i)
  bell (-edge (i+1))*(barrier (G*(P/(1+P))) (-edge i)/G)^2

def feeRect (M D N : ℝ) (i : ℕ) :=
  let P := baseOdds M D (edge i)
  bell (-edge (i+1))*(N*P/(P+N))

theorem fee_cell (hM : 0 < M) (hD : 0 ≤ D) (hN : 0 < N)
    (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    feeRect M D N i ≤ dualCost N (baseOdds M D) z := by
  have he := odds_order hM hD hz.2
  have hp (x : ℝ) : 0 < baseOdds M D x := mul_pos hM (exp_pos _)
  have hv := hp (edge i)
  have hu := hp z
  unfold feeRect dualCost
  refine mul_le_mul (phi_edge hz) ?_ (by positivity) (phi_pos _ _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg N)]

theorem rate_cell (hM : 0 < M) (hD : 0 ≤ D)
    (hG : 0 < G) (h : G ≤ g) (hi : 0 < i)
    (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    g^2 * rateRect M D G i ≤ barrierCost g (baseOdds M D) z := by
  let P := baseOdds M D (edge i)
  let Q := baseOdds M D z
  have hp : 0 < P := mul_pos hM (exp_pos _)
  have hq : 0 < Q := mul_pos hM (exp_pos _)
  have hg := hG.trans_le h
  have ha : 0 < -edge i := by unfold edge;rw [neg_neg];positivity
  have ho : P ≤ Q := odds_order hM hD hz.2
  have h₁ := relative_barrier (x:=P/(1+P)) hG h (by positivity) ha
  have h₂ : g*(P/(1+P)) ≤ g*Q/(1+Q) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ho hg.le]
  have h₃ := (barrier_mono ha h₂).trans (barrier_A_mono (by positivity) ha (neg_le_neg hz.2))
  have h₄ := ((le_div_iff₀' hg).mp h₁).trans h₃
  have h₅ : 0 ≤ g * (barrier (G*(P/(1+P))) (-edge i)/G) :=
    mul_nonneg hg.le (div_nonneg (le_max_right _ _) hG.le)
  have h₆ := pow_le_pow_left₀ h₅ h₄ 2
  rw [mul_pow] at h₆
  unfold rateRect barrierCost
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul (phi_edge hz) h₆ (by positivity) (phi_pos _ _).le

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTiePressure -/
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
variable {i j k s : ℕ} {β L c ξ M V D N : ℝ} {E E' : Set ℝ}

def baseP (i : ℕ) (β : ℝ) := node i+β
def pressGap (i : ℕ) (β : ℝ) := baseP i β-1.425

theorem weight_range (hw : WeightBand a m β) : β ∈ Icc (0.125:ℝ) 0.25 := by
  rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    constructor <;> norm_num

theorem pressure_range (hw : WeightBand a m β) (hc : TieBox i j k q D V) :
    0 < pressGap i β ∧ pressGap i β ≤ gapFloor i j ∧ 1-node i ≤ 1.275-baseP i β := by
  have hl : 101 ≤ (i:ℝ) := by exact_mod_cast hc.signal.1
  have hu : (j:ℝ) ≤ 229 := by exact_mod_cast hc.offset.2
  obtain ⟨h₁,h₂⟩ := weight_range hw
  unfold pressGap baseP gapFloor slopeEdge Saving.Near.rate node
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,hu,hl]

def floorProb (p : Parameters) (s j : ℕ) (m : ℝ) :=
  tail p (centerLo s-m)/tail p (centerLo s+node j)-1

theorem tie_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hm : M ≤ floorProb p s j m) (hM : 0 < M)
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hz : E ⊆ Icc (1.275-baseP i β) (-0.8)) (hz' : E' ⊆ Icc (1.275-baseP i β) 0)
    (hn : 0 < N) :
    let B := baseOdds M (baseP i β+0.05)
    (∫ z in E, barrierCost (gapFloor i j) B z) ≤ R (p.fit T) u ∧
    gapFloor i j ^ 2*(∫ z in E', dualCost N B z)-N*(floorV k+0.01) ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  obtain ⟨hg,hd,hg'⟩ := gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap
  have hw := (pressure_range hb.weight hh).2.2
  have h := pressure_bounds ht hp hk hi ho hb.range.1 hb.weight ha.1 hh.qCell.1
    (by unfold node; positivity) hm hM hd.2.le hd.1 hc.chosen hg' hg he he'
    (fun _ h => ⟨hw.trans (hz h).1,lt_of_le_of_lt (hz h).2 (by norm_num)⟩)
    (fun _ h => ⟨hw.trans (hz' h).1,(hz' h).2⟩) hn
  rw [show node i+0.05+β=baseP i β+0.05 by unfold baseP;ring] at h
  exact ⟨h.1,le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hh.vCell.2.le hn.le)) h.2⟩

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieIntegral -/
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


variable {n : ℕ} {D M N G g : ℝ}

theorem dual_sum (hM : 0 < M) (hD : 0 ≤ D) (hN : 0 < N) (n : ℕ) :
    rectangles 0 n (feeRect M D N) ≤
    ∫ z in Ioc (edge (0+n)) (edge 0), dualCost N (baseOdds M D) z := by
  have hp (x : ℝ) : baseOdds M D x + N ≠ 0 := (add_pos (mul_pos hM (exp_pos _)) hN).ne'
  have hc : Continuous (dualCost N (baseOdds M D)) := by
    unfold dualCost
    have ho : Continuous (baseOdds M D) := by unfold baseOdds;fun_prop
    have hφ : Continuous (φ 0) := by unfold φ gaussianPDFReal; fun_prop
    exact hφ.mul ((continuous_const.mul ho).div (ho.add continuous_const) hp)
  exact lower_sum 0 n (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ _ _ _ hz => fee_cell hM hD hN hz)

theorem risk_sum (hM : 0 < M) (hD : 0 ≤ D) (hg : 0 < G) (hg' : G ≤ g) (n : ℕ) :
    g^2 * rectangles 80 n (rateRect M D G) ≤
    ∫ z in Ioc (edge (80+n)) (edge 80), barrierCost g (baseOdds M D) z := by
  have hc : ContinuousOn (barrierCost g (baseOdds M D)) (Icc (edge (80+n)) (edge 80)) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have ho : Continuous (baseOdds M D) := by unfold baseOdds;fun_prop
    have hφ : Continuous (φ 0) := by unfold φ gaussianPDFReal;fun_prop
    have hn : 0 < -z := by
      have hh := hz.2
      norm_num [edge] at hh
      linarith
    have hp : 0 < baseOdds M D z := mul_pos hM (exp_pos _)
    unfold barrierCost barrier
    fun_prop (disch:=positivity)
  have h₁ := lower_sum 80 n (w:=fun j => g^2 * rateRect M D G j)
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ hj _ _ hz => rate_cell hM hD hg hg' (by omega) hz)
  simpa only [rectangles,Finset.mul_sum,mul_div_assoc] using h₁

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTieTables -/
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
variable {i j k s n : ℕ} {β L c ξ M V D N : ℝ}

def debitRows (M β : ℝ) (i n : ℕ) :=
  rectangles 80 n (rateRect M (baseP i β+0.05) (pressGap i β))

def feeRows (M β N : ℝ) (i n : ℕ) :=
  rectangles 0 (80+n) (feeRect M (baseP i β+0.05) N)

theorem tie_tables (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hm : M ≤ floorProb p s j m) (hM : 0 < M)
    (hz : 1.275-baseP i β ≤ edge (80+n)) (hn : 0 < N) :
    gapFloor i j^2*debitRows M β i n ≤ R (p.fit T) u ∧
    gapFloor i j^2*feeRows M β N i n-N*(floorV k+0.01) ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have he : Ioc (edge (80+n)) (edge 80) ⊆ Icc (1.275-baseP i β) (-0.8) :=
    fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  have hf : Ioc (edge (0+(80+n))) (edge 0) ⊆ Icc (1.275-baseP i β) 0 := by
    rw [zero_add]
    exact fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  obtain ⟨h₁,h₂⟩ := tie_pressure ht hp hk hi ho ha hb hq hc hh hm hM
    measurableSet_Ioc measurableSet_Ioc he hf hn
  obtain ⟨h₃,h₄,_⟩ := pressure_range hb.weight hh
  have hD : 0 ≤ baseP i β+0.05 := by unfold pressGap at h₃;linarith only [h₃]
  exact ⟨(risk_sum hM hD h₃ h₄ n).trans h₁,
    le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
        (dual_sum hM hD hn (80+n)) (sq_nonneg _)) le_rfl) h₂⟩

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
