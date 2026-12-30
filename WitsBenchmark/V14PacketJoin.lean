/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
public import Wits.BoxMoment
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRebase
public import WitsBenchmark.V14GeoWindows
public import WitsBenchmark.PracVol


public import WitsBenchmark.V14GeoBridge



/- Source module: V14PacketNeighbors -/
@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo
def InteriorList (f : ℝ → ℝ) := ∃ C : Finset ℝ, ∀ x, x ∈ C ↔ Center f x ∧ |x| ≤ 4

theorem previous (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hleft : Next f b d) (hb : b < -4) (hd : -4 ≤ d) :
    ∃ z, Next f z a := by
  obtain ⟨C,hC⟩ := hc
  let D := (insert b C).filter (fun z => z < a)
  have hn : D.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,hb.trans_le (abs_le.mp hw).1⟩⟩
  let z := D.max' hn
  have h := Finset.mem_filter.mp (D.max'_mem hn)
  have hz : Center f z := by
    rcases Finset.mem_insert.mp h.1 with he|he
    · exact (show z=b from he).symm ▸ hleft.1
    exact ((hC _).mp he).1
  have hbz : b ≤ z := Finset.le_max' D b (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,hb.trans_le (abs_le.mp hw).1⟩)
  refine ⟨z,hz,ha,h.2,?_⟩
  intro x hx hzx
  by_contra! hxa
  have hdx := hleft.2.2.2 x hx (hbz.trans_lt hzx)
  have hm := (hC x).mpr ⟨hx,abs_le.mpr ⟨hd.trans hdx,hxa.le.trans (abs_le.mp hw).2⟩⟩
  exact (not_le_of_gt hzx) (Finset.le_max' D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hm,hxa⟩))

theorem following (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hright : Next f d b) (hd : d ≤ 4) (hb : 4 < b) :
    ∃ z, Next f a z := by
  obtain ⟨C,hC⟩ := hc
  let D := (insert b C).filter (fun z => a < z)
  have hn : D.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,(abs_le.mp hw).2.trans_lt hb⟩⟩
  let z := D.min' hn
  have h := Finset.mem_filter.mp (D.min'_mem hn)
  have hz : Center f z := by
    rcases Finset.mem_insert.mp h.1 with he|he
    · exact (show z=b from he).symm ▸ hright.2.1
    exact ((hC _).mp he).1
  have hzb : z ≤ b := Finset.min'_le D b (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,(abs_le.mp hw).2.trans_lt hb⟩)
  refine ⟨z,ha,hz,h.2,?_⟩
  intro x hx hax
  by_contra! hxz
  have hxd : x ≤ d := le_of_not_gt (fun he =>
    (not_le_of_gt (hxz.trans_le hzb)) (hright.2.2.2 _ hx he))
  have hm := (hC x).mpr ⟨hx,abs_le.mpr ⟨(abs_le.mp hw).1.trans hax.le,hxd.trans hd⟩⟩
  exact (not_le_of_gt hxz) (Finset.min'_le D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hm,hax⟩))
end Wits.Gaussian.V14.PacketEstimate
end
end

/- Source module: V14PacketReflect -/
@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo
variable {U : ℝ → ℝ}
theorem center_reflected (f : ℝ → ℝ) (a : ℝ) :
    Center (fun x => f (-x)) a ↔ Center f (-a) := by
  simp only [Center,deriv_comp_neg,neg_eq_zero]

theorem next_reflected (hn : Next (fun x => f (-x)) a b) :
    Next f (-b) (-a) := by
  refine ⟨(center_reflected _ _).mp hn.2.1,(center_reflected _ _).mp hn.1,
    neg_lt_neg hn.2.2.1,?_⟩
  intro x hx h
  by_contra! he
  have hc := (center_reflected f (-x)).mpr (by simpa only [neg_neg] using hx)
  have hh := hn.2.2.2 _ hc (by linarith)
  linarith

theorem side_core (h : Geo.Side f T) :
    ∃ c d, Next f c d ∧ |c| ≤ 4 ∧ 4 < d := by
  obtain ⟨c,d,r,b,hn,hh,_,he,_⟩ := h.2
  have ha := he.start.1
  have hp := (h.1 c d hn hh (by linarith)).1.2.2.2
  exact ⟨c,d,hn,abs_le.mpr ⟨by linarith,hh⟩,ha⟩

theorem core_neighbors (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hr : Geo.Side f T) (hl : Geo.Side (fun x => f (-x)) U) :
    ∃ x y, Next f x a ∧ Next f a y := by
  obtain ⟨c₁,d₁,h₁,hc₁,hd₁⟩ := side_core hl
  obtain ⟨c₂,d₂,h₂,hc₂,hd₂⟩ := side_core hr
  obtain ⟨x,hx⟩ := previous hc ha hw (next_reflected h₁)
    (neg_lt_neg hd₁) (neg_le_neg (abs_le.mp hc₁).2)
  obtain ⟨y,hy⟩ := following hc ha hw h₂ (abs_le.mp hc₂).2 hd₂
  exact ⟨x,y,hx,hy⟩
end Wits.Gaussian.V14.PacketEstimate
end
end

/- Source module: V14PacketJoin -/
@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo

structure Junction (f : ℝ → ℝ) (a b r : ℝ) : Prop where
  pair : Next f a b
  close : NearPair f a b
  cut : r ∈ Icc a b
  left : r-a ∈ Ioo (2.5:ℝ) 4
  right : b-r ∈ Ioo (2.5:ℝ) 4
  count : ExactlyTwo f a b r
  unique : ∀ x ∈ Icc a b, Tie f x ↔ x=r
  lower : ∀ x ∈ Icc a r, BranchData f a x
  higher : ∀ x ∈ Icc r b, BranchData f b x

theorem junction (hr : Geo.Side f T) (hn : Next f a b) (ha : a ≤ 4) (hb : -4 ≤ b) :
    ∃ r, Junction f a b r := by
  obtain ⟨hc,_,r,ht,h1,h2,h3,h4,h5,_,h6,_⟩ := hr.1 a b hn ha hb
  exact ⟨r,hn,hc,ht,h1,h2,h3,h4,h5,h6⟩

theorem glue (hc : Center f a) (hf : f a < 0.16) (hl : a-l ∈ Ioo (2.5:ℝ) 4)
    (hr : r-a ∈ Ioo (2.15:ℝ) 4.15) (h1 : ∀ x ∈ Icc l a, BranchData f a x)
    (h2 : ∀ x ∈ Icc a r, BranchData f a x) :
    a ∈ Ioo l r ∧ Center f a ∧ f a < 0.16 ∧
    (∀ x ∈ Icc l r, |x-a| ≤ 4.15) ∧
    ∀ x ∈ Icc l r, ∃ u, Opt 0.04 f x u ∧ u ∈ basin f a := by
  refine ⟨⟨by linarith [hl.1],by linarith [hr.1]⟩,hc,hf,?_,?_⟩
  · intro x hx
    exact abs_le.mpr ⟨by linarith [hl.2,hx.1],by linarith [hr.2,hx.2]⟩
  intro x hx
  have h : BranchData f a x := (le_total x a).elim (fun hh => h1 _ ⟨hx.1,hh⟩)
    (fun hh => h2 _ ⟨hh,hx.2⟩)
  exact ⟨_,h.1,h.2.1⟩

theorem centered_junction {U : ℝ → ℝ} (hc : InteriorList f)
    (ha : Center f a) (hw : |a| ≤ 4) (hr : Geo.Side f T) (hl : Geo.Side (fun x => f (-x)) U) :
    ∃ x l y r, Junction f x a l ∧ Junction f a y r := by
  obtain ⟨x,y,hx,hy⟩ := core_neighbors hc ha hw hr hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  obtain ⟨l,hL⟩ := junction hr hx (hx.2.2.1.le.trans h₂) h₁
  obtain ⟨r,hR⟩ := junction hr hy h₂ (h₁.trans hy.2.2.1.le)
  exact ⟨x,l,y,r,hL,hR⟩
end Wits.Gaussian.V14.PacketEstimate
end
end
