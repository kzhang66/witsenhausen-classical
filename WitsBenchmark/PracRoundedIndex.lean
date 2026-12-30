/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
import WitsBenchmark.V14Names
public import WitsBenchmark.PracSiteWeights

public import WitsBenchmark.PracCompare



public import WitsBenchmark.PracRaySeat




public import WitsBenchmark.PracMultiplier

/- Source module: PracPick -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem constant_quote (x : ℝ) (hc : c ≤ m) :
    Quote x m (fun _ => c) := Or.inr (Or.inr ⟨c,hc,rfl⟩)

theorem quote_profile (hc : Continuous h) (hb : 0 ≤ b) (hg : ∀ y, |h y| ≤ 2*|y|+b)
    (hh : profileAt h a x ≤ m) :
    ∃ f, Quote x m f ∧ (f = roundedG (balance h a) a x ∨
      f = roundedD (bin (R h a)) a x ∨ (0.45 ≤ m ∧ f = fun _ => 0.45)) := by
  unfold profileAt at hh
  split at hh
  · rcases le_total 3.45 |x-a| with hx|hx
    · rw [capped (accounted hc hb hg a).1 hx] at hh
      exact ⟨_,constant_quote x hh,.inr (.inr ⟨hh,rfl⟩)⟩
    rw [target,min_eq_left hx] at hh
    rcases min_le_iff.mp hh with hm|hm
    · exact ⟨_,constant_quote x hm,.inr (.inr ⟨hm,rfl⟩)⟩
    exact ⟨_,.inl ⟨_,_,hm,rfl⟩,.inl rfl⟩
  exact ⟨_,.inr (.inl ⟨_,_,hh,rfl⟩),.inr (.inl rfl)⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracAllocation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def takes (h : ℝ → ℝ) (a z x : ℝ) : Prop :=
  bid h a x ≤ spare h a z x ∧ bid h a x ≤ bid h z x ∧ (a < z ∨ bid h a x < bid h z x)

theorem unique_taker (hx : takes h a z x) : ¬ takes h z a x := by
  intro hy
  rcases hx.2.2 with hx'|hx'
  · rcases hy.2.2 with hy'|hy'
    · exact lt_asymm hx' hy'
    exact not_le_of_gt hy' hx.2.1
  exact not_le_of_gt hx' hy.2.1

theorem nobody (hne : a ≠ z) (hx : ¬ takes h a z x) (hy : ¬ takes h z a x) :
    spare h a z x < bid h a x ∧ spare h a z x < bid h z x := by
  rw [takes,spare_comm h z a x] at hy
  unfold takes at hx
  rcases lt_trichotomy (bid h a x) (bid h z x) with ht|ht|ht
  · have hv := lt_of_not_ge fun hg => hx ⟨hg,ht.le,.inr ht⟩
    exact ⟨hv,hv.trans ht⟩
  · rcases lt_or_gt_of_ne hne with hn|hn
    · have hv := lt_of_not_ge fun hg => hx ⟨hg,ht.le,.inl hn⟩
      exact ⟨hv,hv.trans_eq ht⟩
    have hv := lt_of_not_ge fun hg => hy ⟨hg,ht.ge,.inl hn⟩
    exact ⟨hv.trans_eq ht.symm,hv⟩
  have hv := lt_of_not_ge fun hg => hy ⟨hg,ht.le,.inr ht⟩
  exact ⟨hv.trans ht,hv⟩

theorem pair_cost (haz : a ≤ z) (h : ℝ → ℝ) (x : ℝ) :
    betweenCost h a z x = min (min (bid h a x) (bid h z x)) (spare h a z x) := by
  have hu := (spare_bounds h a z x).2
  rw [betweenCost,← spare_agrees h haz x,min_assoc,change_price h z x hu,
    change_price h a x ((min_le_right _ _).trans hu),min_assoc]

theorem taken_price (haz : a ≤ z) (hx : takes h a z x) :
    betweenCost h a z x = bid h a x := by
  rw [pair_cost haz,min_eq_left hx.2.1,min_eq_left hx.1]

theorem taken_price_right (haz : a ≤ z) (hx : takes h z a x) :
    betweenCost h a z x = bid h z x := by
  rw [pair_cost haz,min_eq_right hx.2.1,spare_comm h a z,min_eq_left hx.1]

def selected (h : ℝ → ℝ) (a x : ℝ) :=
  if R h a < 0.16 then roundedG (balance h a) a x else roundedD (bin (R h a)) a x

theorem quote_taken (hw : 0 ≤ balance h a) (hu : bid h a x ≤ 0.45) (hm : bid h a x ≤ m) :
    Quote x m (selected h a x) := by
  unfold selected
  split
  next hG =>
    have hd := g_distance hw hG hu
    rw [bid,if_pos hG,rawG,min_eq_left hd.le] at hm
    exact .inl ⟨_,_,hm,rfl⟩
  next hD =>
    rw [bid,if_neg hD] at hm
    exact .inr (.inl ⟨_,_,hm,rfl⟩)

theorem quote_chosen (h1 : 0 ≤ balance h a) (h2 : 0 ≤ balance h z)
    (haz : a < z) (hm : betweenCost h a z x ≤ m) :
    (takes h a z x ∧ Quote x m (selected h a x)) ∨
    (takes h z a x ∧ Quote x m (selected h z x)) ∨
    (¬takes h a z x ∧ ¬takes h z a x ∧ Quote x m (fun _ => spare h a z x)) := by
  by_cases hx : takes h a z x
  · rw [taken_price haz.le hx] at hm
    exact .inl ⟨hx,quote_taken h1 (hx.1.trans (spare_bounds _ _ _ _).2) hm⟩
  by_cases hy : takes h z a x
  · rw [taken_price_right haz.le hy] at hm
    exact .inr (.inl ⟨hy,quote_taken h2 (hy.1.trans (spare_bounds _ _ _ _).2) hm⟩)
  obtain ⟨ha,hb⟩ := nobody haz.ne hx hy
  rw [pair_cost haz.le,min_eq_right (le_min ha.le hb.le)] at hm
  exact .inr (.inr ⟨hx,hy,constant_quote _ hm⟩)

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracConsecutive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem takes_close (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    takes h a z x := by
  have ht : bid h a x < 0.35 ∧ bid h a x < bid h z x := by
    split at hx
    next hG =>
      obtain ⟨hu,hv⟩ := g_priority hc hm hb hg ha hz hne hG hx
      exact ⟨hu.trans (by norm_num),hu.trans hv⟩
    next hD =>
      obtain ⟨hu,hv⟩ := d_priority hc hm hb hg ha hz hne (le_of_not_gt hD) hx
      exact ⟨hu,hu.trans hv⟩
  exact ⟨ht.1.le.trans (spare_bounds _ _ _ _).1,ht.2.le,.inr ht.2⟩

theorem takes_distance (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : takes h a z x) : |x-a| < 3.45 :=
  g_distance hw hG (hx.1.trans (spare_bounds _ _ _ _).2)

theorem inside_strict (hy : y ∈ uIcc a x) (hne : y ≠ x) : |y-a| < |x-a| := by
  rw [mem_uIcc] at hy
  rcases hy with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_lt_sub_right (lt_of_le_of_ne h.2 hne) _
  rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
  exact neg_lt_neg (sub_lt_sub_right (lt_of_le_of_ne h.1 (Ne.symm hne)) _)

theorem consecutive (hw : 0 ≤ balance h a) (hw' : 0 ≤ balance h z) (hG : R h a < 0.16)
    (hz : Center (R h) z) (hx : takes h a z x) (hi : x ∈ uIcc a z) (hy : y ∈ uIcc a x) :
    takes h a z y := by
  by_cases he : y=x
  · rwa [he]
  have h1 := g_strict hw hG (hx.1.trans (spare_bounds _ _ _ _).2) (inside_strict hy he)
  have h2 := h1.trans_le (hx.2.1.trans (raw_order hw' hz (opp_geometry hi hy)))
  exact ⟨h1.le.trans (hx.1.trans (spare_decreasing hG (takes_distance hw hG hx).le hy z)),
    h2.le,.inr h2⟩

theorem ray_consecutive (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : bid h a x ≤ restraint h a x) (hy : y ∈ uIcc a x) :
    bid h a y ≤ restraint h a y := by
  by_cases he : y=x
  · rwa [he]
  exact (g_strict hw hG (hx.trans (restraint_bounds _ _ _).2) (inside_strict hy he)).le.trans
    (hx.trans (guard_order h hy))

theorem ray_near (hw : balance h a ≤ R h a) (ha : Center (R h) a)
    (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    bid h a x ≤ restraint h a x := by
  refine le_trans ?_ (restraint_bounds _ _ _).1
  rw [bid]
  split at hx
  next hG =>
    rw [if_pos hG]
    exact (raw_close (hw.trans hG.le) (abs_nonneg _) hx).le.trans (by norm_num)
  next hD =>
    rw [if_neg hD]
    exact (d_near (bin_cap ha.1) (abs_nonneg _) hx).le

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracStreet -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def owns (h : ℝ → ℝ) (a x : ℝ) (o : Option ℝ) : Prop := match o with
  | none => bid h a x ≤ restraint h a x
  | some z => takes h a z x

def Neighbor (h : ℝ → ℝ) (a : ℝ) (o : Option ℝ) : Prop := match o with
  | none => True
  | some z => Center (R h) z ∧ z ≠ a

variable {o L U : Option ℝ}

theorem near_owns (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (ho : Neighbor h a o)
    (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    owns h a x o := by
  cases o with
  | none => exact ray_near (accounted hc hb hg a).2.1 ha hx
  | some z => exact takes_close hc hm hb hg ha ho.1 ho.2 hx

theorem far_not (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : owns h a x o) : |x-a| < 3.45 := by
  cases o with
  | none => exact g_distance hw hG (le_trans hx (restraint_bounds _ _ _).2)
  | some z => exact takes_distance hw hG hx

def face (a x : ℝ) (L U : Option ℝ) := if x < a then L else U
def territory (h : ℝ → ℝ) (a : ℝ) (L U : Option ℝ) (x : ℝ) := owns h a x (face a x L U)

structure Street (h : ℝ → ℝ) (a : ℝ) (L U : Option ℝ) : Prop where
  left : Neighbor h a L
  right : Neighbor h a U
  smaller : ∀ z, L = some z → z < a
  larger : ∀ z, U = some z → a < z

theorem Street.neighbor (st : Street h a L U) (x : ℝ) : Neighbor h a (face a x L U) := by
  unfold face;split
  · exact st.left
  exact st.right

theorem Street.direction (st : Street h a L U) (he : face a x L U = some z) :
    (x < a ∧ z < a) ∨ (a ≤ x ∧ a < z) := by
  unfold face at he
  split at he
  next ht => exact .inl ⟨ht,st.smaller z he⟩
  next ht => exact .inr ⟨le_of_not_gt ht,st.larger z he⟩

structure Block (a : ℝ) (P : ℝ → Prop) : Prop where
  contains : ∀ {x}, |x-a| ≤ 1.60 → P x
  radius : ∀ {x}, P x → |x-a| < 3.45
  interval : ∀ {x y}, P x → y ∈ uIcc a x → P y

theorem g_block (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (st : Street h a L U)
    (hG : R h a < 0.16) : Block a (territory h a L U) := by
  have hw := (accounted hc hb hg a).1
  have hh (x : ℝ) (hx : |x-a| ≤ 1.60) : territory h a L U x :=
    near_owns hc hm hb hg ha (st.neighbor x) (by rw [if_pos hG];exact hx)
  refine ⟨fun {x} => hh x,fun hx => far_not hw hG hx,?_⟩
  intro x y hx hy
  by_cases hya : y = a
  · apply hh;rw [hya];norm_num
  have hd := far_not hw hG hx
  have he : face a y L U = face a x L U := by
    unfold face
    obtain ⟨_,h1,h2⟩ := ray_geometry hy
    by_cases hxa : x < a
    · rw [if_pos hxa,if_pos (lt_of_le_of_ne (h2 hxa.le) hya)]
    rw [if_neg hxa,if_neg (not_lt_of_ge (h1 (le_of_not_gt hxa)))]
  unfold territory at hx ⊢
  rw [he]
  have hn := st.neighbor x
  cases ho : face a x L U with
  | none =>
    rw [ho] at hx
    exact ray_consecutive hw hG hx hy
  | some z =>
    rw [ho] at hx hn
    have hs := (separation hc hm hb hg ha hn.1 hn.2).2.1 hG
    have hi : x ∈ uIcc a z := by
      rw [mem_uIcc]
      rcases st.direction ho with ⟨hr,ht⟩|⟨hr,ht⟩
      · rw [abs_of_neg (sub_neg.mpr ht)] at hs
        exact .inr ⟨by linarith [(abs_lt.mp hd).1],hr.le⟩
      rw [abs_of_pos (sub_pos.mpr ht)] at hs
      exact .inl ⟨hr,by linarith [(abs_lt.mp hd).2]⟩
    exact consecutive hw (accounted hc hb hg z).1 hG hn.1 hx hi hy

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracRoundedIndex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def index (a t : ℝ) := ⌊a/0.04+t⌋
theorem index_move (a t : ℝ) : site (index a t) = move a t := rfl

theorem index_dist (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : |site (index a t)-a| < 0.04 := by
  change |increment a t| < _
  rw [increment_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [knot_error (a/0.04) ht]

theorem grid_order {i j : ℤ} : site i ≤ site j ↔ i ≤ j := by
  rw [site,site,← Int.cast_le (R:=ℝ)]
  constructor <;> intro h <;> linarith

theorem no_cross (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) {j : ℤ} :
    (j < index a t → site j < a) ∧ (index a t < j → a < site j) := by
  have hd := abs_lt.mp (index_dist a ht)
  unfold site at *
  constructor
  · intro hj
    have hj' : (j:ℝ)+1 ≤ index a t := by exact_mod_cast (show j+1 ≤ index a t by omega)
    linarith only [hd.2,hj']
  intro hj
  have hj' : (index a t:ℝ)+1 ≤ j := by exact_mod_cast (show index a t+1 ≤ j by omega)
  linarith only [hd.1,hj']

theorem index_owned (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) {L U : Option ℝ}
    (st : Street h a L U) (ht : t ∈ Ico (0:ℝ) 1) :
    territory h a L U (site (index a t)) := by
  refine near_owns hc hm hb hg ha (st.neighbor _) ((index_dist a ht).le.trans ?_)
  split <;> norm_num

variable {P : ℝ → Prop} {i j k' : ℤ}
theorem Block.inside (hp : Block a P) (hi : |site i-a| < 0.04)
    (hj : i-39 ≤ j) (hj' : j ≤ i+39) : P (site j) := by
  apply hp.contains
  have hl : (i:ℝ)-39 ≤ j := by exact_mod_cast hj
  have hr : (j:ℝ) ≤ i+39 := by exact_mod_cast hj'
  unfold site at *
  rw [abs_le]
  constructor <;> linarith only [(abs_lt.mp hi).1,(abs_lt.mp hi).2,hl,hr]

theorem Block.outside (hp : Block a P) (hi : |site i-a| < 0.04)
    (hj : P (site j)) : i-87 ≤ j ∧ j ≤ i+87 := by
  have hd := abs_lt.mp (hp.radius hj)
  have he := abs_lt.mp hi
  unfold site at *
  have hl : (i:ℝ)-88 < j := by linarith only [hd.1,he.2]
  have hr : (j:ℝ) < i+88 := by linarith only [hd.2,he.1]
  have hu : i-88 < j := by exact_mod_cast hl
  have hv : j < i+88 := by exact_mod_cast hr
  omega

theorem Block.middle (hp : Block a P) (hi : P (site i)) (hk : P (site k'))
    (hij : i ≤ j) (hjk : j ≤ k') : P (site j) := by
  rcases le_total (site j) a with h|h
  · exact hp.interval hi (mem_uIcc.mpr (.inr ⟨grid_order.mpr hij,h⟩))
  exact hp.interval hk (mem_uIcc.mpr (.inl ⟨h,grid_order.mpr hjk⟩))

end Wits.Gaussian.Local.Sites
end
end
