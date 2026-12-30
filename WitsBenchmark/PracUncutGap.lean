/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracMarkedRamp




/- Source module: PracMarkedVertex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {C : ℝ → ℝ}

structure Vertices (C f : ℝ → ℝ) (a : ℝ) : Prop where
  central : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 285 → 0.16 ≤ f a → 16696364328 ≤ C t
  middle : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 295 → 0.17 ≤ f a → 16695139711 ≤ C t
  outer : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 323 → 0.22 ≤ f a → 16695573463 ≤ C t

def ThreeBounds (f : ℝ → ℝ) (a : ℝ) :=
  (|a| ≤ 11.40 → f a < 0.16) ∧ (|a| ≤ 11.80 → f a < 0.17) ∧ (|a| ≤ 12.92 → f a < 0.22)

theorem vertex_exclusion (hc : Budget C) (hm : Vertices C f a) : ThreeBounds f a := by
  refine ⟨fun ha => no_marked_node (i:=285) hc ?_ ?_,
    fun ha => no_marked_node (i:=295) hc ?_ ?_,
    fun ha => no_marked_node (i:=323) hc ?_ ?_⟩
  · norm_num [site];linarith only [ha]
  · exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.central t ht hi hp)
  · norm_num [site];linarith only [ha]
  · exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.middle t ht hi hp)
  · norm_num [site];linarith only [ha]
  exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.outer t ht hi hp)

structure OuterRows (C : ℝ → ℝ) (a z : ℝ) : Prop where
  narrow : ∀ t ∈ Ico (0:ℝ) 1, 130 ≤ index a t → index a t ≤ 163 →
            steps a z t ≤ 145 → 16722773451 ≤ C t
  wide : ∀ t ∈ Ico (0:ℝ) 1, 163 ≤ index a t → index a t ≤ 200 →
            steps a z t ≤ 140 → 16715569584 ≤ C t

theorem outer_rows (hc : Budget C) (hm : OuterRows C a z) :
    (a ∈ Icc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
    (a ∈ Icc (6.52:ℝ) 8 → 5.60 < z-a) := by
  constructor
  · intro ha
    have h1 : site 130 ≤ a := by norm_num [site];linarith only [ha.1]
    have h2 : a ≤ site 163 := by norm_num [site];linarith only [ha.2]
    have h3 := no_marked_pair (z:=z) (q:=145) hc h1 h2 (fun t ht hi hj hh =>
      le_trans (by norm_num [goal]) (hm.narrow t ht hi hj hh))
    norm_num [site] at h3;linarith only [h3]
  intro ha
  have h1 : site 163 ≤ a := by norm_num [site];linarith only [ha.1]
  have h2 : a ≤ site 200 := by norm_num [site];linarith only [ha.2]
  have h3 := no_marked_pair (z:=z) (q:=140) hc h1 h2 (fun t ht hi hj hh =>
    le_trans (by norm_num [goal]) (hm.wide t ht hi hj hh))
  norm_num [site] at h3;linarith only [h3]

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedExclude -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i : ℤ} {C : ℝ → ℝ} {A B : ℝ}

def ExcludeLeft (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
  PairPrices C a z i A B ∧
  ∀ t ∈ Ico (0:ℝ) 1, steps a z t ≤ i → goal ≤ C t

def ExcludeRight (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
  PairPrices C a z i A B ∧
  ∀ t ∈ Ico (0:ℝ) 1, i+1 ≤ steps a z t → goal ≤ C t

theorem lower_from_mark (hc : Budget C) (hp : ExcludeLeft C a z i A B)
    (hr : r ≤ site (i+1)) (hm : B ≤ A) (hg : goal ≤ ramp i A B r) : r < z-a := by
  by_contra! h
  rcases le_total (z-a) (site i) with h1|h1
  · exact hc.no_flat fun t ht => hp.2 t ht (rounded_high h1 t)
  have h2 := hc.ramp h1 (h.trans hr) hp.1
  have h3 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (by norm_num : (0:ℝ) ≤ 25))
    (sub_nonneg.mpr h)
  unfold ramp at hg h2
  linarith only [hg,h2,h3]

theorem upper_from_mark (hc : Budget C) (hp : ExcludeRight C a z i A B)
    (hr : site i ≤ r) (hm : A ≤ B) (hg : goal ≤ ramp i A B r) : z-a < r := by
  by_contra! h
  rcases le_total (site (i+1)) (z-a) with h1|h1
  · exact hc.no_flat fun t ht => hp.2 t ht (rounded_low h1 t)
  have h2 := hc.ramp (hr.trans h) h1 hp.1
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by norm_num : (0:ℝ) ≤ 25))
    (sub_nonneg.mpr h)
  unfold ramp at hg h2
  linarith only [hg,h2,h3]

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedBand -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

structure Band where
  span : ℤ
  other : ℕ
  i : ℤ
  j : ℤ
  A : ℕ
  B : ℕ
  U : ℕ
  V : ℕ
  lo : ℝ
  hi : ℝ

def Band.floor (W : Band) (n : ℤ) : ℝ :=
  if n ≤ W.i then W.A else if n=W.i+1 then W.B else if n=W.j then W.U
    else if W.j < n then W.V else 0

structure Valid (W : Band) : Prop where
  ok : W.i+1 < W.j
  non : goal ≤ W.other
  outside1 : goal ≤ W.A
  outside2 : goal ≤ W.V
  slope1 : (W.B:ℝ) ≤ W.A
  slope2 : (W.U:ℝ) ≤ W.V
  first : W.lo ≤ site (W.i+1)
  last : site W.j ≤ W.hi
  low : goal ≤ ramp W.i W.A W.B W.lo
  high : goal ≤ ramp W.j W.U W.V W.hi

variable {C : ℝ → ℝ} {W : Band}

theorem left_pair (hv : Valid W) (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    ExcludeLeft C a z W.i W.A W.B := by
  constructor
  · intro t ht
    have hh := h t ht
    constructor
    · intro he;simpa only [Band.floor,he,if_pos le_rfl] using hh
    intro he
    rw [Band.floor,he,if_neg (by omega : ¬ W.i+1 ≤ W.i),if_pos rfl] at hh
    exact hh
  intro t ht hl
  have hh := h t ht
  rw [Band.floor,if_pos hl] at hh
  exact hv.outside1.trans hh

theorem right_pair (hv : Valid W) (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    ExcludeRight C a z W.j W.U W.V := by
  have hh := hv.ok
  have hz (n : ℤ) (hn : W.j < n) : W.floor n = W.V := by
    unfold Band.floor;split_ifs <;> first | rfl | omega
  constructor
  · intro t ht
    have h1 := h t ht
    constructor
    · intro he
      rw [Band.floor,he,if_neg (by omega : ¬ W.j ≤ W.i),
        if_neg (by omega : W.j ≠ W.i+1),if_pos rfl] at h1
      exact h1
    intro he
    rw [hz _ (by omega)] at h1
    exact h1
  intro t ht hl
  have h1 := h t ht
  rw [hz _ (by omega)] at h1
  exact hv.outside2.trans h1

theorem from_band (hc : Budget C) (hv : Valid W)
    (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    z-a ∈ Ioo W.lo W.hi :=
  ⟨lower_from_mark hc (left_pair hv h) hv.first hv.slope1 hv.low,
    upper_from_mark hc (right_pair hv h) hv.last hv.slope2 hv.high⟩

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedNumbers -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def central : Band :=
  ⟨100,16800307992,154,180,16713461007,16691296098,16687498200,16701041776,6.193,7.222⟩
def extended : Band :=
  ⟨130,16698930006,153,186,16701274394,16684030274,16690099665,16699808326,6.134,7.460⟩
def originBand : Band :=
  ⟨0,17502817649,156,171,16710778405,16677737007,16682951400,16709243032,6.259,6.859⟩

theorem central_valid : Valid central := by
  constructor <;> norm_num [central,goal,ramp,site]

theorem extended_valid : Valid extended := by
  constructor <;> norm_num [extended,goal,ramp,site]

theorem origin_valid : Valid originBand := by
  constructor <;> norm_num [originBand,goal,ramp,site]

theorem central_interpolation :
    ramp central.i central.A central.B central.lo = 667806998283/40 ∧
    ramp central.j central.U central.V central.hi = 83474735834/5 := by
  norm_num [central,ramp,site]

theorem extended_interpolation :
    ramp extended.i extended.A extended.B extended.lo = 16695238952 ∧
    ramp extended.j extended.U extended.V extended.hi = 33389907991/2 := by
  norm_num [extended,ramp,site]

theorem published_rounding :
    ⌊ramp central.i central.A central.B central.lo⌋=16695174957 ∧
    ⌊ramp central.j central.U central.V central.hi⌋=16694947166 ∧
    ⌊ramp extended.i extended.A extended.B extended.lo⌋=16695238952 ∧
    ⌊ramp extended.j extended.U extended.V extended.hi⌋=16694953995 := by
  rw [central_interpolation.1,central_interpolation.2,extended_interpolation.1,extended_interpolation.2]
  norm_num [Int.floor_eq_iff]

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedGap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {W : Band} {C : ℝ → ℝ}

def typeGG (f : ℝ → ℝ) (a z : ℝ) := f a < 0.16 ∧ f z < 0.16

def Meets (a z c : ℝ) := a ≤ c ∧ -c ≤ z
def MarkedCost (W : Band) (f C : ℝ → ℝ) (a z : ℝ) :=
  ∀ t ∈ Ico (0:ℝ) 1, index a t ≤ W.span → -W.span ≤ index z t →
    (typeGG f a z → W.floor (steps a z t) ≤ C t) ∧
    (¬typeGG f a z → (W.other:ℝ) ≤ C t)

theorem exclude_other (hc : Budget C) (hv : Valid W) (ha : Meets a z (site W.span))
    (hp : MarkedCost W f C a z) : typeGG f a z ∧ z-a ∈ Ioo W.lo W.hi := by
  have hh (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :=
    hp t ht (mark_meets ha.1 ha.2 ht).1 (mark_meets ha.1 ha.2 ht).2
  have hg : typeGG f a z := by
    by_contra hn
    exact hc.no_flat fun t ht => hv.non.trans ((hh t ht).2 hn)
  exact ⟨hg,from_band hc hv (fun t ht => (hh t ht).1 hg)⟩

theorem crosses_four (hc : Budget C) (ha : Meets a z 4) (hp : MarkedCost central f C a z) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222 := by
  rw [← show site central.span = 4 by norm_num [site,central]] at ha
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := exclude_other hc central_valid ha hp
  exact ⟨h1,h2,h3,h4⟩

theorem crosses_extended (hc : Budget C) (ha : Meets a z 5.20) (hp : MarkedCost extended f C a z) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460 := by
  rw [← show site extended.span = 5.20 by norm_num [site,extended]] at ha
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := exclude_other hc extended_valid ha hp
  exact ⟨h1,h2,h3,h4⟩

theorem crosses_origin (hc : Budget C) (ha : a ≤ 0) (hz : 0 ≤ z)
    (hp : MarkedCost originBand f C a z) : 6.259 < z-a ∧ z-a < 6.859 := by
  have hh : Meets a z (site originBand.span) := by
    rw [show site originBand.span = 0 by norm_num [site,originBand]]
    exact ⟨ha,by simpa using hz⟩
  exact (exclude_other hc origin_valid hh hp).2

theorem no_ray (hc : Budget C) (hv : Valid W)
    (hh : ∀ t ∈ Ico (0:ℝ) 1, (W.other:ℝ) ≤ C t) : False :=
  hc.no_flat fun t ht => hv.non.trans (hh t ht)

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedSet -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

open Classical
variable {C : ℝ → ℝ} {S : Finset ℝ}

def Consecutive (S : Finset ℝ) (a z : ℝ) :=
  a ∈ S ∧ z ∈ S ∧ a < z ∧ ∀ b ∈ S, a < b → z ≤ b

structure PriceData (S : Finset ℝ) (f C : ℝ → ℝ) : Prop where
  budget : Budget C
  vertex : ∀ a ∈ S, Vertices C f a
  other : ∀ t ∈ Ico (0:ℝ) 1, ((∀ a ∈ S, -130 ≤ index a t) ∨
    (∀ a ∈ S, index a t ≤ 130)) → 16698930006 ≤ C t
  inner : ∀ a z, Consecutive S a z → MarkedCost central f C a z
  wider : ∀ a z, Consecutive S a z → MarkedCost extended f C a z
  outside : ∀ a z, Consecutive S a z → f a < 0.16 → OuterRows C a z

theorem brackets (hn : PriceData S f C) :
    (∃ a ∈ S, a < -5.2) ∧ (∃ z ∈ S, 5.2 < z) := by
  constructor
  · by_contra! ha
    apply no_ray hn.budget extended_valid
    intro t ht
    apply hn.other t ht
    left
    intro a hm
    exact index_low (by norm_num [site];linarith only [ha a hm]) ht
  by_contra! hz
  apply no_ray hn.budget extended_valid
  intro t ht
  apply hn.other t ht
  right
  intro z hm
  exact index_high (by norm_num [site];linarith only [hz z hm]) ht

theorem span_at (hn : PriceData S f C) (hx : |x| ≤ 5.2) :
    ∃ a z, Consecutive S a z ∧ a ≤ x ∧ x < z := by
  obtain ⟨⟨l,hl,h1⟩,⟨u,hu,h2⟩⟩ := brackets hn
  let P := S.filter fun t => t ≤ x
  let Q := S.filter fun t => x < t
  have hp : P.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,h1.le.trans (abs_le.mp hx).1⟩⟩
  have hq : Q.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,(abs_le.mp hx).2.trans_lt h2⟩⟩
  let a := P.max' hp
  let z := Q.min' hq
  obtain ⟨ha,h3⟩ := Finset.mem_filter.mp (show a ∈ P from Finset.max'_mem _ _)
  obtain ⟨hz,h4⟩ := Finset.mem_filter.mp (show z ∈ Q from Finset.min'_mem _ _)
  refine ⟨a,z,⟨ha,hz,h3.trans_lt h4,?_⟩,h3,h4⟩
  intro b hb h
  apply Finset.min'_le Q
  exact Finset.mem_filter.mpr ⟨hb,lt_of_not_ge fun h5 =>
    not_le.mpr h (Finset.le_max' P b (Finset.mem_filter.mpr ⟨hb,h5⟩))⟩

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracUncutGap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Marked
variable {C : ℝ → ℝ} {S : Finset ℝ}

def CompleteCenters (S : Finset ℝ) (f : ℝ → ℝ) :=
  ∀ x, x ∈ S ↔ Center f x ∧ |x| ≤ 24

def Neighbors (f : ℝ → ℝ) (a z : ℝ) := Center f a ∧ Center f z ∧
  a < z ∧ ∀ x, Center f x → a < x → z ≤ x

theorem pair_retained (hS : CompleteCenters S f) (hp : Neighbors f a z)
    (ha : |a| ≤ 24) (hz : |z| ≤ 24) : Consecutive S a z :=
  ⟨(hS _).mpr ⟨hp.1,ha⟩,(hS _).mpr ⟨hp.2.1,hz⟩,hp.2.2.1,
    fun x hx => hp.2.2.2 x ((hS _).mp hx).1⟩

theorem crossing_retained (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 5.2) : Consecutive S a z := by
  obtain ⟨⟨l,hl,h1⟩,⟨r,hr,h2⟩⟩ := brackets hd
  obtain ⟨h3,h4⟩ := (hS l).mp hl
  obtain ⟨h5,h6⟩ := (hS r).mp hr
  have ha : l ≤ a := by
    by_contra! h
    linarith only [hp.2.2.2 _ h3 h,h1,hm.2]
  have hz := hp.2.2.2 _ h5 (hm.1.trans_lt h2)
  exact pair_retained hS hp
    (abs_le.mpr ⟨(abs_le.mp h4).1.trans ha,by linarith only [hm.1]⟩)
    (abs_le.mpr ⟨by linarith only [hm.2],hz.trans (abs_le.mp h6).2⟩)

theorem actual_four (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 4) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222 := by
  have hh : Meets a z 5.2 := ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
  exact crosses_four hd.budget hm (hd.inner _ _ (crossing_retained hd hS hp hh))

theorem actual_wide (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 5.20) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460 :=
  crosses_extended hd.budget hm (hd.wider _ _ (crossing_retained hd hS hp (by simpa only [show (5.2:ℝ)=5.20 by norm_num] using hm)))

theorem actual_limits (hd : PriceData S f C) (hS : CompleteCenters S f)
    (ha : Center f a) : ThreeBounds f a := by
  by_cases h : |a| ≤ 24
  · exact vertex_exclusion hd.budget (hd.vertex _ ((hS _).mpr ⟨ha,h⟩))
  unfold ThreeBounds
  exact ⟨fun h1 => (h (by linarith)).elim,fun h1 => (h (by linarith)).elim,
    fun h1 => (h (by linarith)).elim⟩

end Wits.Gaussian.Local.Location
end
end
