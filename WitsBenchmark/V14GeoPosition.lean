/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracUncutGap


public import WitsBenchmark.PracUnique

public import WitsBenchmark.PracChainS1


public import WitsBenchmark.PracSidesFull


public import WitsBenchmark.PracLocationTrace
public import WitsBenchmark.PracChainMirrorLong


public import WitsBenchmark.V14GeoBridge

/- Source module: PracMarkedCount -/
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

def coreSet (S : Finset ℝ) := S.filter (fun a => |a| ≤ 4)

theorem has_central (hn : PriceData S f C) : (coreSet S).Nonempty := by
  obtain ⟨a,z,h1,h2,h3⟩ := span_at (x:=0) hn (by norm_num)
  have h4 := (crosses_four hn.budget ⟨by linarith,by linarith⟩ (hn.inner _ _ h1)).2.2.2
  rcases le_total (-4) a with ha|ha
  · exact ⟨a,Finset.mem_filter.mpr ⟨h1.1,abs_le.mpr ⟨ha,by linarith⟩⟩⟩
  exact ⟨z,Finset.mem_filter.mpr ⟨h1.2.1,abs_le.mpr ⟨by linarith,by linarith⟩⟩⟩

theorem any_central_gap (hn : PriceData S f C) (ha : a ∈ coreSet S)
    (hz : z ∈ S) (haz : a < z) : 6.193 < z-a := by
  obtain ⟨ha',h0⟩ := Finset.mem_filter.mp ha
  obtain ⟨l,r,h1,h2,h3⟩ := span_at (x:=a) hn (h0.trans (by norm_num))
  have he : l=a := h2.eq_or_lt.resolve_right (fun h => not_le.mpr h3 (h1.2.2.2 a ha' h))
  subst l
  have hm : Meets a r 4 := ⟨(abs_le.mp h0).2,(abs_le.mp h0).1.trans h3.le⟩
  have hh := (crosses_four hn.budget hm (hn.inner _ _ h1)).2.2.1
  exact hh.trans_le (sub_le_sub (h1.2.2.2 z hz haz) le_rfl)

theorem count_central (hn : PriceData S f C) :
    (coreSet S).card=1 ∨ (coreSet S).card=2 := by
  have hp := Finset.card_pos.mpr (has_central hn)
  obtain ⟨l,r,h1,h2,h3⟩ := span_at (x:=0) hn (by norm_num)
  have hs : coreSet S ⊆ ({l,r} : Finset ℝ) := by
    intro a ha
    obtain ⟨ha',hv⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_insert,Finset.mem_singleton]
    rcases lt_trichotomy a l with h|h|h
    · linarith only [any_central_gap hn ha h1.1 h,(abs_le.mp hv).1,h2]
    · exact .inl h
    have hr := h1.2.2.2 a ha' h
    right
    apply le_antisymm _ hr
    by_contra! h4
    have hm : r ∈ coreSet S :=
      Finset.mem_filter.mpr ⟨h1.2.1,abs_le.mpr ⟨by linarith,hr.trans (abs_le.mp hv).2⟩⟩
    linarith only [any_central_gap hn hm ha' h4,(abs_le.mp hv).2,h3]
  have := (Finset.card_le_card hs).trans Finset.card_le_two
  omega

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracOuterLimits -/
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
def Apart (f : ℝ → ℝ) := ∀ a z, Center f a → Center f z → a < z →
  f a < 0.16 → f z < 0.16 → 4.60 < z-a

def FourRanges (f : ℝ → ℝ) (a z : ℝ) :=
  (a ∈ Ioc (4:ℝ) 5.20 → 6.134 < z-a) ∧
  (a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
  (a ∈ Ioc (6.52:ℝ) 8 → 5.60 < z-a) ∧
  (a ∈ Ioo (8:ℝ) 11.222 → (f z < 0.16 ∨ ∃ u, a+4.60 < u ∧ u < z) → 4.60 < z-a)

theorem four_ranges (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hs : Apart f) : FourRanges f a z := by
  have he := hp.2.2.1
  have hg (h1 : 4 < a) (h2 : a ≤ 11.222) : f a < 0.16 :=
    (actual_limits hd hS hp.1).1 (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hh (h1 : 4 < a) (h2 : a ≤ 8) :
      (a ∈ Icc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
      (a ∈ Icc (6.52:ℝ) 8 → 5.60 < z-a) := by
    rcases le_or_gt z 24 with hz|hz
    · have hv := pair_retained hS hp (abs_le.mpr ⟨by linarith,by linarith⟩)
        (abs_le.mpr ⟨by linarith,hz⟩)
      exact outer_rows hd.budget (hd.outside _ _ hv (hg h1 (by linarith)))
    exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact (actual_wide hd hS hp ⟨h.2,by linarith only [h.1,he]⟩).2.2.1
  · intro h
    exact (hh (by linarith only [h.1]) (by linarith only [h.2])).1 ⟨h.1.le,h.2⟩
  · intro h
    exact (hh (by linarith only [h.1]) h.2).2 ⟨h.1.le,h.2⟩
  intro h h0
  rcases h0 with h0|⟨u,h1,h2⟩
  · exact hs _ _ hp.1 hp.2.1 he (hg (by linarith only [h.1]) h.2.le) h0
  linarith only [h1,h2]

end Wits.Gaussian.Local.Location
end
end

/- Source module: PracLocated -/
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

structure Located (f : ℝ → ℝ) : Prop where
  vertex : ∀ a, Center f a → ThreeBounds f a
  bounded : (∃ a, Center f a ∧ a < -5.20) ∧ (∃ z, Center f z ∧ 5.20 < z)
  near : ∀ a z, Neighbors f a z → Meets a z 4 →
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222
  wide : ∀ a z, Neighbors f a z → Meets a z 5.20 →
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460
  outside : ∀ a z, Neighbors f a z → FourRanges f a z

theorem located (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hs : Apart f) : Located f := by
  refine ⟨fun _ => actual_limits hd hS,?_,fun _ _ => actual_four hd hS,
    fun _ _ => actual_wide hd hS,fun _ _ hp => four_ranges hd hS hp hs⟩
  obtain ⟨⟨a,ha,h1⟩,⟨z,hz,h2⟩⟩ := brackets hd
  exact ⟨⟨a,((hS _).mp ha).1,by linarith⟩,⟨z,((hS _).mp hz).1,by linarith⟩⟩

variable {T : ℝ → ℝ}
theorem apart_actual (ht : T ∈ p.canonical) : Apart (R (p.fit T)) := by
  intro a z ha hz h h1 h2
  have hv := (actual_centers ht).2.2 a z ha hz h.ne' |>.2.2 h1 h2
  rw [abs_of_pos (sub_pos.mpr h)] at hv
  linarith only [hv]

theorem switch_localized (ht : T ∈ p.canonical) (hd : Located (R (p.fit T)))
    (hp : Neighbors (R (p.fit T)) a z) (hm : Meets a z 4) :
    SingleSwitch (R (p.fit T)) a z := by
  obtain ⟨h1,h2,h3,h4⟩ := hd.near a z hp hm
  exact switch_of_gap_bounds ht hp.1 h1 hp.2.1 h2 h3.le h4.le

end Wits.Gaussian.Local.Location
end
end

/- Source module: PracChainEmpty -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

set_option maxRecDepth 30000
set_option maxHeartbeats 32000000

def centered (i : ℕ) := massInt ((i-500)+(500-i))
def prefixMass : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixMass i + centered i

theorem checked_total : prefixMass 1001 = 99993771192 := by decide +kernel

theorem prefix_mass (n : ℕ) : (∑ i ∈ Finset.range n, centered i) = prefixMass n := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih => rw [Finset.sum_range_succ,ih,prefixMass]

theorem total_mass : ∑ k ∈ Numbers.window, pointMass k = 99993771192 := by
  rw [← checked_total,← prefix_mass]
  symm
  have hh (i : ℕ) (hi : i ∈ Finset.range 1001) : (i:ℤ)-500 ∈ Numbers.window := by
    rw [Numbers.window,Finset.mem_Icc]
    rw [Finset.mem_range] at hi
    omega
  refine Finset.sum_bij (fun i _ => (i:ℤ)-500) hh ?_ ?_ ?_
  · intro i hi j hj he;change (i:ℤ)-500=(j:ℤ)-500 at he;omega
  · intro j hj
    rw [Numbers.window,Finset.mem_Icc] at hj
    refine ⟨(j+500).toNat,Finset.mem_range.mpr (by omega),?_⟩
    change (↑(j+500).toNat:ℤ)-500=j
    omega
  intro i hi
  rw [pointMass,if_pos (hh _ hi),centered,show i-500+(500-i)=((i:ℤ)-500).natAbs by omega]

theorem empty_price : costs.program.empty=34997819917 := by
  change down (regular Numbers.window)=34997819917
  have he : regular Numbers.window = (99993771192:ℝ)/10^11*0.35 := by
    rw [regular,budget,← Finset.sum_mul]
    congr 1
    unfold cash feeMass
    rw [← Finset.sum_div,← Nat.cast_sum,total_mass,Nat.cast_ofNat]
  rw [he,down,Int.floor_eq_iff]
  norm_num

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracMarkedSwitch -/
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
variable {C T : ℝ → ℝ} {S : Finset ℝ}

theorem first_left (hn : PriceData S f C) :
    ∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ f a < 0.16 := by
  obtain ⟨⟨l,hl,h1⟩,⟨u,hu,h2⟩⟩ := brackets hn
  let P := S.filter fun t => t < -4
  let Q := S.filter fun t => -4 ≤ t
  have hp : P.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,by linarith⟩⟩
  have hq : Q.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,by linarith⟩⟩
  let a := P.max' hp
  let z := Q.min' hq
  obtain ⟨ha,h3⟩ := Finset.mem_filter.mp (show a ∈ P from Finset.max'_mem _ _)
  obtain ⟨hz,h4⟩ := Finset.mem_filter.mp (show z ∈ Q from Finset.min'_mem _ _)
  have he : Consecutive S a z := by
    refine ⟨ha,hz,h3.trans_le h4,?_⟩
    intro b hb h
    apply Finset.min'_le Q
    exact Finset.mem_filter.mpr ⟨hb,le_of_not_gt fun h5 =>
      not_le.mpr h (Finset.le_max' P b (Finset.mem_filter.mpr ⟨hb,h5⟩))⟩
  obtain ⟨hh,_,_,hm⟩ := crosses_four hn.budget ⟨by linarith,h4⟩ (hn.inner a z he)
  exact ⟨a,z,he,h3,h4,by linarith,hh⟩

theorem first_right (hn : PriceData S f C) :
    ∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ f z < 0.16 := by
  obtain ⟨a,z,he,h1,h2⟩ := span_at (x:=4) hn (by norm_num)
  obtain ⟨_,hh,_,hm⟩ := crosses_four hn.budget ⟨h1,by linarith⟩ (hn.inner a z he)
  exact ⟨a,z,he,h1,h2,by linarith,hh⟩

theorem switch_from_prices (ht : T ∈ p.canonical) (hn : PriceData S (R (p.fit T)) C)
    (hS : ∀ a ∈ S, Center (R (p.fit T)) a) (he : Consecutive S a z) (hm : Meets a z 4) :
    let f := R (p.fit T)
    ∃ r ∈ Icc a z, r-a ∈ Ioo (2.5:ℝ) 4 ∧ z-r ∈ Ioo (2.5:ℝ) 4 ∧
      ExactlyTwo f a z r ∧ (∀ y ∈ Icc a z, Tie f y ↔ y=r) ∧
      (∀ x ∈ Icc a r, BranchData f a x) ∧ StrictMonoOn (inverseBranch f a) (Icc a r) ∧
      (∀ x ∈ Icc r z, BranchData f z x) ∧ StrictMonoOn (inverseBranch f z) (Icc r z) := by
  obtain ⟨h1,h2,h3,h4⟩ := crosses_four hn.budget hm (hn.inner a z he)
  exact full_pair ht (hS _ he.1) h1 (hS _ he.2.1) h2 h3.le h4.le

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracChainTargets -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open scoped Classical
variable {D : Vertex → ℤ}

def gate (W : Marked.Band) (u v : Vertex) :=
  if coord u ≤ W.span ∧ -W.span ≤ coord v then
    if green u ∧ green v then ⌊W.floor (coord v-coord u)⌋ else (W.other:ℤ)
  else 0

def outerA (u v : Vertex) :=
  if green u ∧ 130 ≤ coord u ∧ coord u ≤ 163 ∧ coord v-coord u ≤ 145
  then (16722773451:ℤ) else 0
def outerB (u v : Vertex) :=
  if green u ∧ 163 ≤ coord u ∧ coord u ≤ 200 ∧ coord v-coord u ≤ 140
  then (16715569584:ℤ) else 0
def edgeTarget (u v : Vertex) :=
  max (max (gate central u v) (gate extended u v)) (max (outerA u v) (outerB u v))

def finalTarget (v : Vertex) : ℤ := if coord v ≤ 130 then 16698930006 else 16579826864
def mark (v : Vertex) (x : ℤ) (j : ℕ) (d : ℤ) :=
  if |coord v| ≤ x ∧ bandD v j then d else 0
def vertexTarget (v : Vertex) :=
  max (mark v 285 16 16696364328) (max (mark v 295 17 16695139711) (mark v 323 22 16695573463))

def need (D : Vertex → ℤ) (u v : Vertex) :=
  max (D v - costs.program.price v) (edgeTarget u v - D (mirror v))

structure Labels (D : Vertex → ℤ) : Prop where
  single : ∀ v, D v ≤ costs.program.start v + costs.program.price v ∧
    finalTarget v ≤ D v + costs.program.finish v ∧
    vertexTarget v ≤ D v + D (mirror v) - costs.program.price v
  pair : ∀ u v, legal u v → need D u v ≤ D u + costs.program.between u v

theorem lower_amount (hd : Labels D) : costs.program.Lower D 16579826864 := by
  constructor
  · intro v;rw [add_comm];exact (hd.single v).1
  · intro u v he
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (hd.pair u v he))
  · intro v
    apply le_trans _ (hd.single v).2.1
    unfold finalTarget;split <;> norm_num
  rw [empty_price];norm_num

theorem lower_edge_target (hd : Labels D) (he : legal u v) :
    edgeTarget u v ≤ edgeLabel costs.program D u v :=
  sub_le_iff_le_add.mp ((le_max_right _ _).trans (hd.pair u v he))

theorem exact_band (W : Marked.Band) (i : ℤ) : (⌊W.floor i⌋:ℝ)=W.floor i := by
  unfold Marked.Band.floor
  split_ifs <;> simp

theorem gate_test (hd : Labels D) (W : Marked.Band)
    (hw : ∀ u v, gate W u v ≤ edgeTarget u v) : PairTest costs.program D W := by
  intro u v he hu hv
  have hh := (hw u v).trans (lower_edge_target hd he)
  rw [gate,if_pos ⟨hu,hv⟩] at hh
  constructor
  · intro hg
    rw [if_pos hg] at hh
    exact (exact_band W _).symm.trans_le (Int.cast_le.mpr hh)
  intro hg
  rw [if_neg hg] at hh
  exact_mod_cast hh

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracLocationData_T -/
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

open Route Marked
variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ} {C : ℝ → ℝ}

theorem outside_tests (ht : Tests P D) (hh : Realizes P S f C) (ha : Consecutive S a z)
    (hG : f a < 0.16) : OuterRows C a z := by
  constructor
  · intro t h hi hj hk
    obtain ⟨c,hc,hu⟩ := hh t h
    obtain ⟨u,v,h1,h2,h3⟩ := hc.edge _ _ ha
    have he := ht.short145 u v h3.1 (h1.2.1.mpr hG)
      (hi.trans_eq h1.1.symm) (h1.1.trans_le hj) (by rw [h2.1,h1.1];exact hk)
    have hl := he.trans (lower_edge ht.ref ht.lower h3)
    exact le_trans (by exact_mod_cast hl) hu
  intro t h hi hj hk
  obtain ⟨c,hc,hu⟩ := hh t h
  obtain ⟨u,v,h1,h2,h3⟩ := hc.edge _ _ ha
  have he := ht.short140 u v h3.1 (h1.2.1.mpr hG)
    (hi.trans_eq h1.1.symm) (h1.1.trans_le hj) (by rw [h2.1,h1.1];exact hk)
  have hl := he.trans (lower_edge ht.ref ht.lower h3)
  exact le_trans (by exact_mod_cast hl) hu

theorem price_data (ht : Tests P D) (hh : Realizes P S f C) (hb : Budget C) :
    PriceData S f C := by
  refine ⟨hb,fun _ ha => vertices ht hh ha,?_,fun _ _ ha => pairs ht hh ht.inner ha,
    fun _ _ ha => pairs ht hh ht.wide ha,fun _ _ ha hg => outside_tests ht hh ha hg⟩
  intro t h ho
  obtain ⟨c,hc,hu⟩ := hh t h
  exact le_trans (by exact_mod_cast open_mark ht hc ho) hu

open Parameters


end Wits.Gaussian.Local.Location
end
end

/- Source module: PracChainFullSpan -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem fringe_from (hh : 200 ≤ coord v-coord u) :
    fringe (betweenSet u v) u = fringe (beyondLast u) u := by
  have h1 := surrounding v
  have h2 : coord u ≤ 600 := by unfold coord;omega
  ext i
  simp only [fringe,betweenSet,beyondLast,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_Ioc,abs_le]
  omega

theorem fringe_to (hh : 200 ≤ coord v-coord u) :
    fringe (betweenSet u v) v = fringe (untilFirst v) v := by
  have h1 := surrounding u
  have h2 : -600 ≤ coord v := by unfold coord;omega
  ext i
  simp only [fringe,betweenSet,untilFirst,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_Ico,abs_le]
  omega

theorem all_regular :
    regular (Finset.Icc (-800) 800) = regular Numbers.window := by
  symm
  unfold regular budget
  refine Finset.sum_subset (s₁:=Numbers.window) (s₂:=Finset.Icc (-800:ℤ) 800) ?_ ?_
  · intro i
    simp only [Numbers.window,Finset.mem_Icc]
    omega
  intro i _ hi
  simp [cash,feeMass,pointMass,hi]

theorem long_regular (hh : 200 ≤ coord v-coord u) :
    regular (beyondLast u) + regular (untilFirst v) =
      regular Numbers.window + regular (betweenSet u v) := by
  have h1 := surrounding u
  have h2 := surrounding v
  have h3 := coord_bounds u
  have h4 := coord_bounds v
  have he : beyondLast u ∪ untilFirst v=Finset.Icc (-800) 800 := by
    ext i
    simp only [beyondLast,untilFirst,Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ico,Finset.mem_Icc]
    omega
  have hi : beyondLast u ∩ untilFirst v=betweenSet u v := by
    ext i
    simp only [beyondLast,untilFirst,betweenSet,Finset.mem_inter,Finset.mem_Ioc,Finset.mem_Ico,
      Finset.mem_Ioo]
    omega
  rw [← all_regular,← he,← hi]
  unfold regular budget
  symm;exact Finset.sum_union_inter

theorem long_separable (hh : 200 ≤ coord v-coord u) :
    longFee u v = tailCost (beyondLast u) u + tailCost (untilFirst v) v -
      regular Numbers.window := by
  rw [long_identity hh,adjustment,adjustment,fringe_from hh,fringe_to hh,
    rebate (beyondLast u) u,rebate (untilFirst v) v]
  linarith only [long_regular hh]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainHundred -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

def standard100 (U : Finset ℤ) := ∑ k ∈ U, 35*(pointMass k:ℤ)

def tail100 (U : Finset ℤ) (v : Vertex) : ℤ :=
  match v.kind with
  | .coarse j => ∑ k ∈ U, if |k-coord v| ≤ 99 then 100*(lowNat (coord v) (16+j.val) k:ℤ)
                            else 35*(pointMass k:ℤ)
  | .fine _ _ => standard100 U + 100*(endFee (coord v) (fringe U v) (massKey v):ℤ)

def opening (v : Vertex) := tail100 (untilFirst v) v
def closing (v : Vertex) := tail100 (beyondLast v) v

theorem standard_eq (U : Finset ℤ) :
    (standard100 U:ℝ)=100*(10^11*regular U) := by
  unfold standard100 regular budget cash feeMass
  rw [Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem standard_total : standard100 Numbers.window = 3499781991720 := by
  unfold standard100
  rw [← Finset.mul_sum,← Nat.cast_sum,total_mass]
  norm_num

theorem scaled_end (U : Finset ℤ) (v : Vertex) :
    (tail100 U v:ℝ)=100*(10^11*tailCost U v) := by
  unfold tail100 tailCost
  cases v.kind with
  | coarse j =>
    simp only [Int.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold cash feeMass
    split <;> push_cast <;> ring
  | fine l r =>
    simp only [Int.cast_add,standard_eq,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,feeMass]
    ring

theorem floor_hundred {x : ℝ} {a d : ℤ} (he : (a:ℝ)=100*(10^11*x)) :
    d ≤ down x ↔ 100*d ≤ a := by
  rw [down,Int.le_floor]
  have hq : 100*d ≤ a ↔ (100:ℝ)*d ≤ a := by exact_mod_cast Iff.rfl
  rw [hq,he]
  constructor <;> intro h <;> linarith only [h]

theorem start_scaled (v : Vertex) (d : ℤ) :
    d ≤ costs.program.start v ↔ 100*d ≤ opening v := floor_hundred (scaled_end _ _)

theorem finish_scaled (v : Vertex) (d : ℤ) :
    d ≤ costs.program.finish v ↔ 100*d ≤ closing v := floor_hundred (scaled_end _ _)

theorem long_scaled (hh : 200 ≤ coord v-coord u) (d : ℤ) :
    d ≤ costs.program.between u v ↔ 100*d ≤ closing u + opening v - 3499781991720 := by
  change d ≤ (if coord v-coord u < 200 then (shortFee u v:ℤ) else down (longFee u v)) ↔ _
  rw [if_neg (not_lt.mpr hh)]
  apply floor_hundred
  rw [closing,opening,← standard_total,Int.cast_sub,Int.cast_add,scaled_end,scaled_end,
    standard_eq,long_separable hh]
  ring

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainIntegerTests -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {D : Vertex → ℤ}

def redCost (D : Vertex → ℤ) (v : Vertex) := (vertexPay v:ℤ) - D v
def complement (D : Vertex → ℤ) (u v : Vertex) :=
  min (redCost D v) (D (mirror v) - edgeTarget u v)

def left100 (D : Vertex → ℤ) (u : Vertex) :=
  100*D u + closing u - 3499781991720
def right100 (D : Vertex → ℤ) (v : Vertex) :=
  opening v + 100*redCost D v
def reverse100 (D : Vertex → ℤ) (v : Vertex) :=
  opening v + 100*D (mirror v)

def singleTest (D : Vertex → ℤ) (v : Vertex) :=
  0 ≤ right100 D v ∧ 100*(finalTarget v - D v) ≤ closing v ∧
    vertexTarget v + redCost D v ≤ D (mirror v)
def bigTest (D : Vertex → ℤ) (u v : Vertex) :=
  0 ≤ left100 D u + min (right100 D v) (reverse100 D v - 100*edgeTarget u v)
def smallTest (D : Vertex → ℤ) (u v : Vertex) :=
  0 ≤ D u + (shortFee u v:ℤ) + complement D u v

theorem single_exact (v : Vertex) : singleTest D v ↔
    D v ≤ costs.program.start v + costs.program.price v ∧
    finalTarget v ≤ D v + costs.program.finish v ∧
    vertexTarget v ≤ D v + D (mirror v) - costs.program.price v := by
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add' (a:=finalTarget v) (b:=D v),
    start_scaled,finish_scaled]
  rw [show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold singleTest right100 redCost
  omega

theorem big_exact (hh : 200 ≤ coord v - coord u) :
    bigTest D u v ↔ need D u v ≤ D u + costs.program.between u v := by
  rw [← sub_le_iff_le_add',long_scaled hh]
  rw [need,show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold bigTest left100 right100 reverse100 redCost
  omega

theorem small_exact (hh : coord v - coord u < 200) :
    smallTest D u v ↔ need D u v ≤ D u + costs.program.between u v := by
  have he : costs.program.between u v=(shortFee u v:ℤ) := if_pos hh
  rw [he,need,show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold smallTest complement redCost
  omega

theorem integer_criterion : Labels D ↔ (∀ v, singleTest D v) ∧
    (∀ u v, 200 ≤ coord v-coord u → bigTest D u v) ∧
    (∀ u v, legal u v → coord v-coord u < 200 → smallTest D u v) := by
  constructor
  · intro hd
    refine ⟨fun v => (single_exact v).mpr (hd.single v),?_,
      fun u v he hh => (small_exact hh).mpr (hd.pair u v he)⟩
    intro u v hh
    exact (big_exact hh).mpr (hd.pair u v ⟨by omega,fun he => by omega⟩)
  rintro ⟨hs,hb,hk⟩
  refine ⟨fun v => (single_exact v).mp (hs v),?_⟩
  intro u v he
  rcases lt_or_ge (coord v-coord u) 200 with h|h
  · exact (small_exact h).mp (hk _ _ he h)
  exact (big_exact h).mp (hb _ _ h)

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainTests -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {D : Vertex → ℤ}

theorem tests_of_labels (hd : Labels D) : Tests costs.program D := by
  have hl := lower_amount hd
  have hs : (16579261002:ℤ) ≤ 16579826864 := by decide
  refine ⟨⟨hl.initial,hl.transition,fun v => hs.trans (hl.terminal v),hs.trans hl.vacant⟩,
    actual_reversal,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv hj
    have hh := (le_max_left _ _).trans (hd.single v).2.2
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (hd.single v).2.2)
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (hd.single v).2.2)
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · exact gate_test hd _ (fun _ _ => le_trans (le_max_left _ _) (le_max_left _ _))
  · exact gate_test hd _ (fun _ _ => le_trans (le_max_right _ _) (le_max_left _ _))
  · intro u v he hg hx hy hs
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (lower_edge_target hd he))
    rw [outerA,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro u v he hg hx hy hs
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (lower_edge_target hd he))
    rw [outerB,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro v hv
    have hh := (hd.single v).2.1
    rwa [finalTarget,if_pos hv] at hh
  rw [empty_price];norm_num

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainBuckets_M -/
@[expose] public section

/-! ### PracChainBuckets -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {D : Vertex → ℤ} {u' v' : Vertex}

def sameBucket (u v : Vertex) := coord u=coord v ∧ (green u ↔ green v)
theorem same_bucket_refl (v : Vertex) : sameBucket v v := ⟨rfl,Iff.rfl⟩

theorem target_invariant (hu : sameBucket u u') (hv : sameBucket v v') :
    edgeTarget u v=edgeTarget u' v' := by
  classical
  have same {A B : Prop} [Decidable A] [Decidable B] (x y : ℤ) (he : A ↔ B) :
      (if A then x else y) = (if B then x else y) := by split_ifs <;> tauto
  have gg : green u ∧ green v ↔ green u' ∧ green v' := and_congr hu.2 hv.2
  have eg (W : Marked.Band) : gate W u v = gate W u' v' := by
    unfold gate
    rw [hu.1,hv.1,same _ _ gg]
  have ea : outerA u v = outerA u' v' := by
    apply same
    rw [hu.2,hu.1,hv.1]
  have eb : outerB u v = outerB u' v' := by
    apply same
    rw [hu.2,hu.1,hv.1]
  rw [edgeTarget,edgeTarget,eg,eg,ea,eb]

theorem long_group (hu : sameBucket u u') (hv : sameBucket v v')
    {a b : ℤ} (ha : a ≤ left100 D u) (hb : b ≤ right100 D v)
    (hc : b ≤ reverse100 D v - 100*edgeTarget u' v')
    (hz : 0 ≤ a + b) : bigTest D u v := by
  unfold bigTest
  rw [target_invariant hu hv]
  exact hz.trans (add_le_add ha (le_min hb hc))

def endpoints (D : Vertex → ℤ) (u v w : Vertex) :=
  0 ≤ left100 D u + min (right100 D v) (reverse100 D w - 100*edgeTarget u v)

theorem compare_ends (hp : sameBucket u u') (hq : sameBucket v v') {w : Vertex}
    (ha : left100 D u' ≤ left100 D u)
    (hb : right100 D v' ≤ right100 D v)
    (hc : reverse100 D w ≤ reverse100 D v)
    (he : endpoints D u' v' w) : bigTest D u v := by
  unfold bigTest
  rw [target_invariant hp hq]
  apply le_trans he
  exact add_le_add ha (min_le_min hb (sub_le_sub_right hc _))

theorem endpoints_iff (hh : 200 ≤ coord v-coord u) {w : Vertex}
    (hs : sameBucket v w) (hb : ∀ u v, 200 ≤ coord v-coord u → bigTest D u v) :
    endpoints D u v w := by
  have hv := hb u v hh
  have hw := hb u w (by rwa [← hs.1])
  unfold bigTest at hv hw
  rw [← target_invariant (same_bucket_refl u) hs] at hw
  unfold endpoints
  omega

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainMonotone -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem rising_bill (s : ℕ) {x y z w : ℕ} (h1 : y ≤ x) (h2 : w ≤ z)
    (hx : x ≤ z) (hy : y ≤ w) :
    payment (tableList s) x y ≤ payment (tableList s) z w := by
  rw [← Int.ofNat_le,bill_formula s h1,bill_formula s h2]
  apply price_mono (prepared_good s) _ _ (by exact_mod_cast hx) (by exact_mod_cast hy)
  · have hh : (y:ℝ) ≤ x := by exact_mod_cast h1
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
  have hh : (w:ℝ) ≤ z := by exact_mod_cast h2
  rw [max_eq_left hh,min_eq_right hh];exact band_fits h2

theorem rising_gg (s : ℕ) {x y z w : ℕ} (hx : x ≤ z) (hy : y ≤ w) :
    Route.charge (tableList s) x y ≤ Route.charge (tableList s) z w :=
  rising_bill s min_le_max min_le_max (max_le_max hx hy) (min_le_min hx hy)

theorem rising_mix (U : Finset ℤ) (i j : ℤ) (r s : ℕ) :
    Monotone (mixedPrice U i j r s) := by
  intro x y h
  unfold mixedPrice
  exact Nat.add_le_add_left (mixed_mono _ _ h) _

def virtualFee (u v : Vertex) (x y : ℕ) : ℕ :=
  let s := (coord v-coord u).toNat
  match u.kind,v.kind with
  | .coarse i,.coarse j => twoD u v i j
  | .fine _ _,.coarse j => mixedPrice (betweenSet u v) (coord u) (coord v) (16+j.val) s x
  | .coarse i,.fine _ _ => mixedPrice (betweenSet u v) (coord v) (coord u) (16+i.val) s y
  | .fine _ _,.fine _ _ => baseline (betweenSet u v) 45000000 + Route.charge (tableList s) x y

theorem fee_at_key (u v : Vertex) :
    virtualFee u v (massKey u) (massKey v) = shortFee u v := by
  unfold virtualFee shortFee
  cases u.kind <;> cases v.kind <;> rfl

theorem rising_fee (u v : Vertex) {x y z w : ℕ} (hx : x ≤ z) (hy : y ≤ w) :
    virtualFee u v x y ≤ virtualFee u v z w := by
  unfold virtualFee
  cases u.kind <;> cases v.kind
  · exact le_rfl
  · exact rising_mix _ _ _ _ _ hy
  · exact rising_mix _ _ _ _ _ hx
  exact Nat.add_le_add_left (rising_gg _ hx hy) _

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainFaces -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

def facingState : State → State
  | .coarse i => .coarse i
  | .fine _ r => .fine 0 r

def grouped (u v : Vertex) := coord u=coord v ∧ facingState u.kind=facingState v.kind
def incomingGroup (u v : Vertex) := grouped (mirror u) (mirror v)

variable {u' v' : Vertex} {D : Vertex → ℤ}

theorem group_same (h : grouped u v) : sameBucket u v := by
  refine ⟨h.1,?_⟩
  have hh := h.2
  unfold green
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,facingState] at hh ⊢

theorem in_same (h : incomingGroup u v) : sameBucket u v := by
  have hh := group_same h
  have hc := hh.1
  rw [mirror_at,mirror_at] at hc
  refine ⟨by omega,?_⟩
  have he := hh.2
  unfold green at he ⊢
  rw [kind_mirror,kind_mirror] at he
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,reverseState] at he ⊢

theorem group_hi (h : grouped u v) : hi u=hi v := by
  rw [hi,hi,h.1]
  have he := h.2
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,facingState,spaceR] at he ⊢
  exact congrArg Fin.val he

theorem group_lo (h : incomingGroup u v) : lo u=lo v := by
  have he := group_hi h
  rw [high_mirror,high_mirror] at he
  omega

theorem grouped_fee (hu : grouped u u') (hv : incomingGroup v v') (x y : ℕ) :
    virtualFee u v x y=virtualFee u' v' x y := by
  have hh : betweenSet u v = betweenSet u' v' := by
    rw [betweenSet,betweenSet,group_hi hu,group_lo hv]
  have h1 := hu.2
  have h2 := hv.2
  rw [kind_mirror,kind_mirror] at h2
  simp only [virtualFee,twoD,hh,hu.1,(in_same hv).1]
  generalize u.kind = s at *
  generalize u'.kind = s' at *
  generalize v.kind = t at *
  generalize v'.kind = t' at *
  cases s <;> cases s' <;> cases t <;> cases t' <;>
    simp [facingState,reverseState] at h1 h2 ⊢ <;> simp_all

theorem grouped_target (hu : grouped u u') (hv : incomingGroup v v') :
    edgeTarget u v=edgeTarget u' v' := target_invariant (group_same hu) (in_same hv)

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainFrontiers -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {u' v' : Vertex} {D : Vertex → ℤ}

def trial (D : Vertex → ℤ) (marked : Bool) (v : Vertex) :=
  if marked then D (mirror v) else redCost D v

def joint (D : Vertex → ℤ) (marked : Bool) (u v : Vertex) :=
  D u + (shortFee u v:ℤ) + trial D marked v -
    (if marked then edgeTarget u v else 0)

theorem trial_exact (u v : Vertex) :
    smallTest D u v ↔ ∀ j, 0 ≤ joint D j u v := by
  simp only [smallTest,complement,Bool.forall_bool,joint,trial,Bool.false_eq_true,if_false,
    if_true]
  omega

theorem cheap_rectangle {j : Bool} {a b x y : ℤ} {m n : ℕ} (hu : a ≤ D u)
    (hv : b ≤ trial D j v) (hm : m ≤ massKey u) (hn : n ≤ massKey v)
    (ht : (if j then edgeTarget u v else (0:ℤ)) ≤ x)
    (hy : y ≤ virtualFee u v m n)
    (h : x ≤ a+y+b) : 0 ≤ joint D j u v := by
  have hh : (virtualFee u v m n:ℤ) ≤ shortFee u v := by
    rw [← fee_at_key]
    exact Int.ofNat_le.mpr (rising_fee _ _ hm hn)
  unfold joint
  omega

theorem covered_point {j : Bool} (hu : grouped u u') (hv : incomingGroup v v')
    (ha : D u' ≤ D u) (hb : trial D j v' ≤ trial D j v)
    (hm : massKey u' ≤ massKey u) (hn : massKey v' ≤ massKey v)
    (h : 0 ≤ joint D j u' v') : 0 ≤ joint D j u v := by
  have hf : (shortFee u' v':ℤ) ≤ virtualFee u v (massKey u') (massKey v') := by
    rw [grouped_fee hu hv,fee_at_key]
  unfold joint at h
  rw [← grouped_target hu hv] at h
  exact cheap_rectangle ha hb hm hn le_rfl hf (sub_nonneg.mp h)

theorem first_bound {j : Bool} {x y : ℤ} (ha : x ≤ D u) (hb : y ≤ trial D j v)
    (hc : (if j then edgeTarget u v else (0:ℤ)) ≤ x+y) : 0 ≤ joint D j u v := by
  have hh : 0 ≤ (shortFee u v:ℤ) := by omega
  unfold joint
  omega

def CheckFrontiers (D : Vertex → ℤ) :=
  ∀ u v, legal u v → coord v-coord u < 200 → ∀ j,
    ∃ u' v', grouped u u' ∧ incomingGroup v v' ∧
      D u' ≤ D u ∧ trial D j v' ≤ trial D j v ∧ massKey u' ≤ massKey u ∧
      massKey v' ≤ massKey v ∧ 0 ≤ joint D j u' v'

theorem frontiers_ok (h : CheckFrontiers D) (he : legal u v) (hs : coord v-coord u < 200) :
    smallTest D u v := by
  apply (trial_exact _ _).mpr
  intro j
  obtain ⟨_,_,h1,h2,h3,h4,h5,h6,h7⟩ := h _ _ he hs j
  exact covered_point h1 h2 h3 h4 h5 h6 h7

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainConsequences -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open Parameters
variable {T : ℝ → ℝ} {D : Vertex → ℤ}

theorem path_at_budget (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    ∃ t ∈ Ico (0:ℝ) 1, ∃ c, costs.program.Complete c ∧
      Traced S (R (p.fit T)) costs.program t c ∧ money c ≤ p.optimum+1/37500 := by
  obtain ⟨hi,hb⟩ := full_expectation ht hs hk hS
  let d := down (p.optimum+1/37500)
  by_contra! hno
  have he : ∀ᵐ t ∂uniform, money (d+1) ≤ fullCost S (p.fit T) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t hl
    obtain ⟨c,h1,h2,h3⟩ := all_path_charges ht hS hl
    have hh : d < c := by
      apply Int.floor_lt.mpr
      have hp := (lt_div_iff₀ (by norm_num : (0:ℝ)<10^11)).mp (hno t hl c h1 h2)
      rwa [mul_comm]
    exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (show d+1 ≤ c by omega))
      (by norm_num : (0:ℝ) ≤ 10^11)) h3
  have hh := (integral_mono_ae (integrable_const _) hi he).trans hb
  rw [integral_const,probReal_univ,one_smul,money,div_le_iff₀ (by norm_num),
    Int.cast_add,Int.cast_one,mul_comm] at hh
  exact (not_le.mpr (Int.lt_floor_add_one _)) hh

theorem path_from_parameters (hs : p.σ=5) (hk : p.k^2=0.04) :
    ∃ c, costs.program.Complete c ∧ money c ≤ p.optimum+1/37500 := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  obtain ⟨S,hS⟩ := center_set_exists ht
  obtain ⟨_,_,c,h1,_,h2⟩ := path_at_budget ht hs hk hS
  exact ⟨c,h1,h2⟩

theorem marks_from_S1 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) (hu : p.optimum ≤ 0.166922311)
    (hd : Tests costs.program D) :
    PriceData S (R (p.fit T)) (fun t => 10^11*fullCost S (p.fit T) t) := by
  apply price_data hd
  · intro t h
    obtain ⟨c,_,h1,h2⟩ := all_path_charges ht hS h
    exact ⟨_,h1,by change (c:ℝ) ≤ 10^11*fullCost S (p.fit T) t;rw [mul_comm];exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mp h2⟩
  obtain ⟨hi,hb⟩ := full_expectation ht hs hk hS
  apply budget_of_upper (hi.const_mul _) _ hu
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem central_from_S1 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hu : p.optimum ≤ 0.166922311) (hd : Tests costs.program D) :
    Located (R (p.fit T)) ∧
    (∀ a z, Neighbors (R (p.fit T)) a z → Meets a z 4 → SingleSwitch (R (p.fit T)) a z) ∧
    ∃ S, CompleteCenters S (R (p.fit T)) ∧
      ((coreSet S).card = 1 ∨ (coreSet S).card = 2) ∧
      (∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ R (p.fit T) a < 0.16) ∧
      (∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ R (p.fit T) z < 0.16) := by
  obtain ⟨S,hS⟩ := center_set_exists ht
  have hh := marks_from_S1 ht hs hk hS hu hd
  have hl := located hh hS (apart_actual ht)
  exact ⟨hl,fun _ _ => switch_localized ht hl,S,hS,count_central hh,first_left hh,first_right hh⟩

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainGrouped -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open Parameters
variable {D : Vertex → ℤ} {T : ℝ → ℝ}

def CheckEnds (D : Vertex → ℤ) :=
  ∀ u v, 200 ≤ coord v-coord u →
    ∃ u' v' w, sameBucket u u' ∧ sameBucket v v' ∧ sameBucket v w ∧
      left100 D u' ≤ left100 D u ∧ right100 D v' ≤ right100 D v ∧
      reverse100 D w ≤ reverse100 D v ∧ endpoints D u' v' w

structure IntegerChecks (D : Vertex → ℤ) : Prop where
  vertices : ∀ v, singleTest D v
  long : CheckEnds D
  short : CheckFrontiers D

theorem checks_labels (h : IntegerChecks D) : Labels D := by
  apply integer_criterion.mpr
  refine ⟨h.vertices,?_,fun _ _ he hs => frontiers_ok h.short he hs⟩
  intro u v hh
  obtain ⟨_,_,_,h1,h2,_,ha,hb,hc,he⟩ := h.long _ _ hh
  exact compare_ends h1 h2 ha hb hc he

theorem checks_equivalent : IntegerChecks D ↔ Labels D := by
  refine ⟨checks_labels,?_⟩
  intro hd
  obtain ⟨hv,hl,hs⟩ := integer_criterion.mp hd
  constructor
  · exact hv
  · intro u v hh
    exact ⟨u,v,v,same_bucket_refl _,same_bucket_refl _,same_bucket_refl _,le_rfl,le_rfl,le_rfl,
      endpoints_iff hh (same_bucket_refl _) hl⟩
  intro u v he hh j
  exact ⟨u,v,⟨rfl,rfl⟩,⟨rfl,rfl⟩,le_rfl,le_rfl,le_rfl,le_rfl,
    (trial_exact u v).mp (hs _ _ he hh) j⟩

theorem path_bound_checked (hs : p.σ=5) (hk : p.k^2=0.04) (h : IntegerChecks D) :
    0.16577160197 < p.optimum ∧ Tests costs.program D :=
  ⟨S1_lower hs hk (lower_amount (checks_labels h)), tests_of_labels (checks_labels h)⟩

theorem clustered_checked (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (h : IntegerChecks D) (hu : p.optimum ≤ 0.166922311) :
    Located (R (p.fit T)) ∧
    (∀ a z, Neighbors (R (p.fit T)) a z → Meets a z 4 → SingleSwitch (R (p.fit T)) a z) ∧
    ∃ S, CompleteCenters S (R (p.fit T)) ∧
      ((coreSet S).card = 1 ∨ (coreSet S).card = 2) ∧
      (∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ R (p.fit T) a < 0.16) ∧
      (∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ R (p.fit T) z < 0.16) :=
  central_from_S1 ht hs hk hu (path_bound_checked hs hk h).2

end Wits.Gaussian.Local.Chain
end
end

/- Source module: V14GeoPosition -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Location Marked
variable {S : Finset ℝ}

theorem consecutive (hs : CompleteCenters S f) (hc : Consecutive S a b) :
    Next f a b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  obtain ⟨ha,ha'⟩ := (hs a).mp h₁
  obtain ⟨hb,hb'⟩ := (hs b).mp h₂
  refine ⟨ha,hb,h₃,?_⟩
  intro x hx h
  rcases le_or_gt b x with hh|hh
  · exact hh
  obtain ⟨h₅,h₆⟩ := abs_le.mp ha'
  obtain ⟨h₇,h₈⟩ := abs_le.mp hb'
  exact h₄ x ((hs x).mpr ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩) h

theorem location (hl : Located f) (hs : CompleteCenters S f)
    (hr : ∃ c a, Consecutive S c a ∧ c ≤ 4 ∧ 4 < a ∧ a < 11.222 ∧ f a < 0.16) :
    Locations f := by
  obtain ⟨c,a,hc,h₁,h₂,h₃,_⟩ := hr
  refine ⟨⟨c,a,consecutive hs hc,h₁,h₂,h₃⟩,?_,?_⟩
  · exact fun b a hn hb ha => hl.near b a hn ⟨hb,ha⟩
  intro b d hd
  obtain ⟨h₄,h₅,h₆,_⟩ := hl.outside b d hd
  exact ⟨h₄,h₅,h₆⟩

def Count (f : ℝ → ℝ) :=
    ∃ C : Finset ℝ, (∀ x, x ∈ C ↔ Center f x ∧ |x| ≤ 4) ∧ (C.card = 1 ∨ C.card = 2)

theorem count (hs : CompleteCenters S f)
    (hn : (coreSet S).card = 1 ∨ (coreSet S).card = 2) : Count f := by
  refine ⟨coreSet S,?_,hn⟩
  intro x
  rw [coreSet,Finset.mem_filter,hs x]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩

end Wits.Gaussian.V14.Geo
end
end
