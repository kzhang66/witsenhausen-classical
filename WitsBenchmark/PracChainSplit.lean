/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracGapResidual




public import WitsBenchmark.PracChainRank
public import WitsBenchmark.PracUncutGap
public import WitsBenchmark.PracChainType

public import WitsBenchmark.PracChainSites

public import WitsBenchmark.PracRoundedIndex



public import WitsBenchmark.PracRelabel








/- Source module: PracLongEdge -/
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

variable {i j k' : ℤ} {S : Finset ℤ} {q F : ℤ → ℝ}

theorem separate99 (hij : 200 ≤ j-i) (hk : |k'-i| ≤ 99) : 99 < |k'-j| := by
  rw [abs_le] at hk
  rw [lt_abs]
  omega

theorem opposite_long (h1 : |site (j-i)-(z-a)| < 0.04) (h2 : 200 ≤ j-i)
    (hi : |site i-a| < 0.04) (hk : |k'-i| ≤ 99) :
    3.96 < |site k'-z| := by
  have hd := long_edge h2 h1
  have hv := near99 hi hk
  have hh := abs_sub_le z (site k') a
  rw [abs_sub_comm z (site k')] at hh
  linarith only [hd,hv,hh,le_abs_self (z-a)]

theorem opposite_price (hw : 0 ≤ balance h z) (hx : 3.96 ≤ |x-z|) :
    0.45 < bid h z x := by
  unfold bid
  split
  · rw [rawG,min_eq_right (by linarith : 3.45 ≤ |x-z|)]
    exact (endpoint_row hw).1
  next hD =>
    linarith only [d_lower (d_bin (le_of_not_gt hD)) |x-z|,
      pow_le_pow_left₀ (by norm_num) hx 2]

theorem long_noninterference (hW : 0 ≤ balance h z)
    (h1 : |site (j-i)-(z-a)| < 0.04) (h2 : 200 ≤ j-i)
    (hi : |site i-a| < 0.04) (hk : |k'-i| ≤ 99) :
    ¬takes h z a (site k') := by
  intro hh
  exact not_le_of_gt (opposite_price hW (opposite_long h1 h2 hi hk).le)
    (hh.1.trans (spare_bounds _ _ _ _).2)

def supplement (i j : ℤ) := extra (0.04*((↑|j-i|:ℝ)+1))

theorem price99 (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Facing h a (site j) w) (hq : ∀ j ∈ S, 0 ≤ q j)
    (hS : ∀ j ∈ S, |j-i| ≤ 99)
    (hh : ∀ j ∈ S, restraint h a (site j) ≤ F j)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hw : 0 ≤ w) :
    budget S q (fun _ => 0.35)+min (0.0145*x) (budget S q (supplement i)) ≤
      budget S q F+y*w := by
  have h0 := budget_le hq (u:=fun _ => 0.35)
    (fun j hj => (restraint_bounds h a (site j)).1.trans (hh j hj))
  have h1 (hu : w < 0.0145) :
      budget S q (fun _ => 0.35) + budget S q (supplement i) ≤ budget S q F := by
    have hl := budget_le hq (u:=fun j => 0.35+supplement i j)
      (fun j hj => (long_payment hG (hf j hj) hi (hS j hj) hu).trans (hh j hj))
    simp only [budget,mul_add,Finset.sum_add_distrib] at hl
    exact hl
  have hm := common_extra hx hxy le_rfl hw h0 h1
  rw [mul_zero,add_zero,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 0.0145),mul_comm x,min_comm] at hm
  exact hm

theorem two_lengths (hG : R h a < 0.16) (hZ : R h z < 0.16)
    (haz : a < z) (hij : j-i < 200) (he : |site (j-i)-(z-a)| < 0.04) (k : ℤ) :
    0.35+supplement i k ≤ spare h a z (site k) ∧ spare h a z (site k)=0.45 := by
  have hh := close_edge hij he
  rw [spare,abs_of_pos (sub_pos.mpr haz),if_pos ⟨hG,hZ,hh.le⟩]
  exact ⟨by unfold supplement extra;apply le_trans (add_le_add le_rfl (min_le_left _ _));norm_num,rfl⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracVertexCash -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {P : ℝ → Prop} {S : Finset ℤ} {i j L U : ℤ}

def vertexTerm (i j : ℤ) := Route.pay (pointMass j) (Route.unitG (j-i).natAbs)
def vertexTotal (S : Finset ℤ) (i : ℤ) := ∑ j ∈ S, vertexTerm i j

theorem vertex_site (hd : (j-index a t).natAbs ≤ 200) (w : ℝ) :
    feeMass (vertexTerm (index a t) j) + cash j*(1+0.003*(site j-a)^2)*w ≤
      cash j*roundedG w a (site j) t := by
  have h1 := Route.vertex_pay (pointMass j) hd
  have he : 0.04*(((j-index a t).natAbs):ℝ) = |site j-move a t| := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,← index_move,site,site,← mul_sub,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  rw [he,sq_abs,show |site j-move a t|^4 = (site j-move a t)^4 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]] at h1
  unfold feeMass vertexTerm cash roundedG
  unfold feeMass
  linarith only [h1]

theorem radius_of_counts (hs : Assigned S P) (hc : Counts P i L U) (hj : j ∈ S) :
    (j-i).natAbs ≤ 88 := by
  have := (hc.2.2.2.2 _).mp ((hs _).mp hj)
  obtain ⟨_,hl,_,hu,_⟩ := hc
  omega

theorem vertex_weighted (hs : Assigned S P) (hc : Counts P (index a t) L U) (w : ℝ) :
    feeMass (vertexTotal S (index a t)) + sumWeight S pointMass a*w ≤
    budget S cash (fun j => roundedG w a (site j) t) := by
  rw [vertexTotal,cash_sum,sumWeight,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj =>
    vertex_site ((radius_of_counts hs hc hj).trans (by decide)) w

theorem split_vertex (hs : Assigned S P) (hc : Counts P (index a t) L U)
    (hG : R h a < 0.16) (hcont : Continuous h) (hD : 0 ≤ D)
    (hg : ∀ y, |h y| ≤ 2*|y|+D) :
    feeMass (vertexTotal S (index a t)) + sumWeight S pointMass a*leftPart h a +
      sumWeight S pointMass a*rightPart h a ≤
      budget S cash (fun j => selected h a (site j) t) := by
  have h1 := vertex_weighted hs hc (balance h a)
  rw [(accounted hcont hD hg a).2.2,mul_add,← add_assoc] at h1
  simpa only [selected,if_pos hG,(accounted hcont hD hg a).2.2] using h1

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracChainBracket_M -/
@[expose] public section

/-! ### PracChainBracket -/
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

theorem before_iff : predC S x = some a ↔
    a ∈ S ∧ a < x ∧ ∀ y ∈ S, y < x → y ≤ a := by
  constructor
  · intro hp
    unfold predC at hp
    split at hp
    next hn =>
      obtain rfl := Option.some.inj hp
      have hh := Finset.mem_filter.mp (show (earlier S x).max' hn ∈ earlier S x from Finset.max'_mem _ _)
      exact ⟨hh.1,hh.2,fun _ hy hl => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy,hl⟩)⟩
    cases hp
  rintro ⟨ha,hl,h⟩
  have h1 : a ∈ earlier S x := Finset.mem_filter.mpr ⟨ha,hl⟩
  have h2 : (earlier S x).Nonempty := ⟨a,h1⟩
  rw [predC,dif_pos h2]
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp (show (earlier S x).max' h2 ∈ earlier S x from Finset.max'_mem _ _)
  exact congrArg some (le_antisymm (h _ hy ht) (Finset.le_max' _ _ h1))

theorem after_iff : succC S x = some z ↔
    z ∈ S ∧ x < z ∧ ∀ y ∈ S, x < y → z ≤ y := by
  constructor
  · intro hp
    unfold succC at hp
    split at hp
    next hn =>
      obtain rfl := Option.some.inj hp
      have hh := Finset.mem_filter.mp (show (later S x).min' hn ∈ later S x from Finset.min'_mem _ _)
      exact ⟨hh.1,hh.2,fun _ hy hl => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hl⟩)⟩
    cases hp
  rintro ⟨hz,hl,h⟩
  have h1 : z ∈ later S x := Finset.mem_filter.mpr ⟨hz,hl⟩
  have h2 : (later S x).Nonempty := ⟨z,h1⟩
  rw [succC,dif_pos h2]
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp (show (later S x).min' h2 ∈ later S x from Finset.min'_mem _ _)
  exact congrArg some (le_antisymm (Finset.min'_le _ _ h1) (h _ hy ht))

theorem in_gap (hc : Consecutive S a z) (h1 : a < x) (h2 : x < z) :
    x ∉ S ∧ predC S x=some a ∧ succC S x=some z := by
  refine ⟨fun hx => not_le.mpr h2 (hc.2.2.2 x hx h1),before_iff.mpr ⟨hc.1,h1,?_⟩,
    after_iff.mpr ⟨hc.2.1,h2,fun y hy hu => hc.2.2.2 y hy (h1.trans hu)⟩⟩
  exact fun y hy hu => le_of_not_gt fun ht => not_le.mpr (hu.trans h2) (hc.2.2.2 y hy ht)

theorem surrounds (hx : x ∉ S) (h1 : predC S x=some a) (h2 : succC S x=some z) :
    Consecutive S a z ∧ x ∈ Icc a z := by
  obtain ⟨ha,hl,hp⟩ := before_iff.mp h1
  obtain ⟨hz,hr,hq⟩ := after_iff.mp h2
  refine ⟨⟨ha,hz,hl.trans hr,fun y hy h => hq y hy ?_⟩,hl.le,hr.le⟩
  exact lt_of_le_of_ne (le_of_not_gt fun hh => (not_le.mpr h (hp _ hy hh))) (by rintro rfl;contradiction)

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainOffers -/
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

open scoped Classical

def jointBid (h : ℝ → ℝ) (a z x : ℝ) :=
  if takes h a z x then selected h a x
  else if takes h z a x then selected h z x else fun _ => spare h a z x

def outsideBid (h : ℝ → ℝ) (a x : ℝ) :=
  if bid h a x ≤ restraint h a x then selected h a x else fun _ => restraint h a x

def offer (S : Finset ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  if x ∈ S then selected h x x
  else match predC S x, succC S x with
   | none,none => fun _ => 0.35
   | some a,none => outsideBid h a x
   | none,some z => outsideBid h z x
   | some a,some z => jointBid h a z x

def quotes (S : Finset ℝ) (h : ℝ → ℝ) (i : ℤ) := offer S h (site i)

theorem quote_inside (hw : 0 ≤ balance h a) (hz : 0 ≤ balance h z)
    (haz : a < z) (hh : betweenCost h a z x ≤ m) : Quote x m (jointBid h a z x) := by
  rcases quote_chosen hw hz haz hh with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2,h3⟩
  · rwa [jointBid,if_pos h1]
  · rwa [jointBid,if_neg (unique_taker h1),if_pos h1]
  rwa [jointBid,if_neg h1,if_neg h2]

theorem quote_outside (hw : 0 ≤ balance h a)
    (hh : min (profileAt h a x) (restraint h a x) ≤ m) :
    Quote x m (outsideBid h a x) := by
  rw [change_price h a x (restraint_bounds h a x).2] at hh
  unfold outsideBid
  split
  next hl =>
    rw [min_eq_left hl] at hh
    exact quote_taken hw (hl.trans (restraint_bounds h a x).2) hh
  next hl =>
    rw [min_eq_right (le_of_not_ge hl)] at hh
    exact constant_quote _ hh

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainQuotes -/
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

theorem whole_quote (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (hx : |x| ≤ 20) (u : ℝ) :
    Quote x (R h u+0.04*(x-u)^2) (offer S h x) := by
  have hw (a : ℝ) := accounted hc hb hh a
  unfold offer
  split
  next hax =>
    have ha := ((hS x).mp hax).1
    have hl := outside_all hc hm hb hh ha hx (fun c _ _ => (abs_sub_comm c x).le) u
    have hr := ray_near (hw x).2.1 ha (x:=x) (by rw [sub_self,abs_zero];split <;> norm_num)
    have he := quote_outside (hw x).1 hl
    rwa [outsideBid,if_pos hr] at he
  next hn =>
    cases hp : predC S x with
    | none =>
      cases hq : succC S x with
      | none =>
        apply constant_quote
        apply empty_all hc hm hb hh hx _ u
        intro y hy hd
        have hu := (hS y).mpr ⟨hy,hd⟩
        exact hn ((le_antisymm (ends_here.mp hq y hu) (starts_here.mp hp y hu)) ▸ hu)
      | some z =>
        obtain ⟨hz,hl,hr⟩ := after_iff.mp hq
        apply quote_outside (hw z).1
        apply outside_all hc hm hb hh ((hS z).mp hz).1 hx _ u
        intro c hy hd
        have hu := (hS c).mpr ⟨hy,hd⟩
        have hxc := (starts_here.mp hp c hu).lt_of_ne (by rintro rfl;contradiction)
        have hzc := hr c hu hxc
        rw [abs_of_nonneg (sub_nonneg.mpr hzc),abs_of_neg (sub_neg.mpr hxc)]
        linarith
    | some a =>
      cases hq : succC S x with
      | none =>
        obtain ⟨ha,hl,hr⟩ := before_iff.mp hp
        apply quote_outside (hw a).1
        apply outside_all hc hm hb hh ((hS a).mp ha).1 hx _ u
        intro c hy hd
        have hu := (hS c).mpr ⟨hy,hd⟩
        have hcx := (ends_here.mp hq c hu).lt_of_ne (by rintro rfl;contradiction)
        have hca := hr c hu hcx
        rw [abs_of_nonpos (sub_nonpos.mpr hca),abs_of_pos (sub_pos.mpr hcx)]
        linarith
      | some z =>
        obtain ⟨ht,hi⟩ := surrounds hn hp hq
        apply quote_inside (hw a).1 (hw z).1 ht.2.2.1
        apply between_all hc hm hb hh ((hS a).mp ht.1).1 ((hS z).mp ht.2.1).1 hi hx _ u
        exact fun y hy hd h => not_le.mpr h.2 (ht.2.2.2 _ ((hS y).mpr ⟨hy,hd⟩) h.1)

theorem window_bound {i : ℤ} (hi : i ∈ Numbers.window) : |site i| ≤ 20 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have ha : (-500:ℝ) ≤ i := by exact_mod_cast hl
  have hz : (i:ℝ) ≤ 500 := by exact_mod_cast hu
  rw [site,abs_le];constructor <;> linarith

open Parameters
variable {T : ℝ → ℝ}
theorem source_quotes (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    ∀ i ∈ Numbers.window, Quote (site i) (Remote.score p T (p.fit T) (site i))
      (quotes S (p.fit T) i) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  intro i hi
  rw [Remote.score,row,hk,add_comm,sub_sq_comm]
  exact whole_quote (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hS (window_bound hi) _

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainBlocks_T_M -/
@[expose] public section

/-! ### PracChainBlocks_T -/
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

def spaceL : State → ℤ
  | .coarse _ => 0
  | .fine i _ => i.val+38
def spaceR : State → ℤ
  | .coarse _ => 0
  | .fine _ j => j.val+38

def lo (v : Vertex) := coord v-spaceL v.kind
def hi (v : Vertex) := coord v+spaceR v.kind
def occupied (v : Vertex) := Finset.Icc (lo v) (hi v)
def betweenSet (u v : Vertex) := Finset.Ioo (hi u) (lo v)
def rowPrice (i : ℤ) : State → ℕ
  | .coarse r => Route.pay (pointMass i) (1000000*(16+r.val))
  | .fine l r => vertexTotal (Finset.Icc (i-(l.val+38)) (i+(r.val+38))) i

def vertexPay (v : Vertex) := rowPrice (coord v) v.kind

theorem surrounding (v : Vertex) :
    coord v-88 ≤ lo v ∧ lo v ≤ coord v ∧ coord v ≤ hi v ∧ hi v ≤ coord v+88 := by
  unfold lo hi
  cases v.kind <;> simp only [spaceL,spaceR] <;> omega

theorem separated_blocks (he : legal u v) : hi u < lo v := by
  by_cases hl : coord v-coord u < 200
  · have hx := (he.2 hl).2
    have hd := he.1
    unfold hi lo
    generalize u.kind = k at *
    generalize v.kind = l at *
    cases k <;> cases l <;> simp only [noCollision,spaceL,spaceR,FitsShort] at hx ⊢ <;> omega
  have := surrounding u
  have := surrounding v
  omega

theorem along_block {i : ℤ} (hu : coord u=index a t) (hv : coord v=index z t)
    (ht : t ∈ Ico (0:ℝ) 1) (hi : i ∈ betweenSet u v) :
    a < site i ∧ site i < z := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp hi
  have ht1 := index_dist a ht
  have ht2 := index_dist z ht
  rw [← hu] at ht1
  rw [← hv] at ht2
  have hu' : (coord u:ℝ)+1 ≤ i := by
    exact_mod_cast (show coord u+1 ≤ i by have := surrounding u;omega)
  have hv' : (i:ℝ)+1 ≤ coord v := by
    exact_mod_cast (show i+1 ≤ coord v by have := surrounding v;omega)
  unfold site at *
  constructor <;> linarith [(abs_lt.mp ht1).1,(abs_lt.mp ht2).2]

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainIntervals -/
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

theorem in_middle (hp : Consecutive S a z) (h1 : a < x) (h2 : x < z) :
    offer S h x = jointBid h a z x := by
  obtain ⟨hh,hl,hu⟩ := in_gap hp h1 h2
  rw [offer,if_neg hh,hl,hu]

theorem left_of_all (ha : a ∈ S) (hl : predC S a=none) (hx : x < a) :
    offer S h x = outsideBid h a x := by
  have hp := starts_here.mp hl
  have he : x ∉ S := fun hy => (not_le.mpr hx) (hp x hy)
  have h1 : predC S x=none := starts_here.mpr fun y hy => hx.le.trans (hp y hy)
  have h2 : succC S x=some a := after_iff.mpr ⟨ha,hx,fun y hy _ => hp y hy⟩
  rw [offer,if_neg he,h1,h2]

theorem right_of_all (ha : a ∈ S) (hr : succC S a=none) (hx : a < x) :
    offer S h x = outsideBid h a x := by
  have hp := ends_here.mp hr
  have he : x ∉ S := fun hy => (not_le.mpr hx) (hp x hy)
  have h1 : succC S x=none := ends_here.mpr fun y hy => (hp y hy).trans hx.le
  have h2 : predC S x=some a := before_iff.mpr ⟨ha,hx,fun y hy _ => hp y hy⟩
  rw [offer,if_neg he,h1,h2]

theorem matched (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (hx : |x-a| < 3.55) (hw : territory h a (predC S a) (succC S a) x) :
    offer S h x = selected h a x := by
  have ha' := ((hS _).mp ha).1
  have hd (z : ℝ) (hz : z ∈ S) (hne : z ≠ a) : 3.55 < |z-a| :=
    (separation hc hm hb hh ha' ((hS _).mp hz).1 hne).1
  rcases lt_trichotomy x a with hl|hl|hl
  · rw [territory,face,if_pos hl] at hw
    cases he : predC S a with
    | none =>
      simp only [he,owns] at hw
      rw [left_of_all ha he hl,outsideBid,if_pos hw]
    | some z =>
      simp only [he,owns] at hw
      have hp := prev_link ha he
      have hh' := hd _ hp.1 hp.2.2.1.ne
      rw [abs_of_neg (sub_neg.mpr hp.2.2.1)] at hh'
      rw [abs_of_neg (sub_neg.mpr hl)] at hx
      have ht : takes h a z x := hw
      rw [in_middle hp (by linarith) hl,jointBid,if_neg (unique_taker ht),if_pos ht]
  · subst x;rw [offer,if_pos ha]
  rw [territory,face,if_neg (not_lt.mpr hl.le)] at hw
  cases he : succC S a with
  | none =>
    simp only [he,owns] at hw
    rw [right_of_all ha he hl,outsideBid,if_pos hw]
  | some z =>
    simp only [he,owns] at hw
    have hp := next_link ha he
    have hh' := hd _ hp.2.1 hp.2.2.1.ne'
    rw [abs_of_pos (sub_pos.mpr hp.2.2.1)] at hh'
    rw [abs_of_pos (sub_pos.mpr hl)] at hx
    rw [in_middle hp hl (by linarith) ,jointBid,if_pos hw]

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainShare -/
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

def share (a : ℝ) (v : Vertex) : ℝ :=
  match v.kind with
  | .coarse _ => 0
  | .fine _ _ => sumWeight (occupied v) pointMass a

def massKey (v : Vertex) : ℕ :=
  match v.kind with
  | .coarse _ => 0
  | .fine l r => stateWeight (coord v) (l.val+38) (r.val+38)

def inShare (h : ℝ → ℝ) (a : ℝ) (v : Vertex) := share a v * leftPart h a
def outShare (h : ℝ → ℝ) (a : ℝ) (v : Vertex) := share a v * rightPart h a

theorem green_rows (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    R h a < 0.16 ∧ Counts (territory h a (predC S a) (succC S a)) (index a t)
      (l.val+38) (r.val+38) := by
  have hh := hv.2
  rwa [he,Encoded] at hh

theorem d_rows (hv : labelAt S h t a v) {j : Fin 19} (he : v.kind = .coarse j) :
    0.16 ≤ R h a ∧ ⌊100*R h a⌋=(j.val:ℤ)+16 := by
  have hh := hv.2
  rwa [he,Encoded] at hh

theorem matches_green (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    Assigned (occupied v) (territory h a (predC S a) (succC S a)) := by
  intro j
  rw [occupied,Finset.mem_Icc,lo,hi,he,hv.1,spaceL,spaceR,(green_rows hv he).2.2.2.2.2 j]

theorem share_bound (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v) :
    feeMass (massKey v) ≤ share a v := by
  unfold massKey share
  cases he : v.kind with
  | coarse i => simp [feeMass]
  | fine l r =>
    rw [hv.1]
    exact state_payment (matches_green hv he) (green_rows hv he).2 ht

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracRoundedDD -/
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

def clipped (r s : ℝ) := min (profileD r s) 0.35

def dd (r v a z x : ℝ) := min (clipped r (x-a)) (clipped v (z-x))

theorem clipped_up (hr : r ≤ 0.35) (hx : 0 ≤ x) (hxy : x ≤ y) :
    clipped r x ≤ clipped r y := min_le_min_right _ (d_up hr hx hxy)

theorem clipped_ends (hr : 0.16 ≤ r) (hs : 3.16 ≤ s) :
    clipped r s = 0.35 := min_eq_right (d_far hr (by linarith : 2.4 ≤ s)).le

theorem dd_ordered (hr : r ≤ 0.35) (hv : v ≤ 0.35)
    (ha : a ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    (hh : clipped r (y-a) ≤ clipped v (z-y)) :
    clipped r (x-a) ≤ clipped v (z-x) :=
  (clipped_up hr (sub_nonneg.mpr ha) (sub_le_sub_right hy a)).trans
    (hh.trans (clipped_up hv (sub_nonneg.mpr hz) (sub_le_sub_left hy z)))

theorem dd_split (hr : r ≤ 0.35) (hv : v ≤ 0.35)
    {i j : ℤ} (hij : i ≤ j) :
    ∃ k ∈ Finset.Icc i j, ∀ d ∈ Finset.Ioo i j,
      dd r v (site i) (site j) (site d) = if d ≤ k then clipped r (site d-site i)
        else clipped v (site j-site d) := by
  classical
  let H (d : ℤ) := clipped r (site d-site i) ≤ clipped v (site j-site d)
  let S := (Finset.Icc i j).filter (fun d => d=i ∨ H d)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hij⟩,Or.inl rfl⟩
  have hd : S.Nonempty := ⟨i,hi⟩
  let k := S.max' hd
  obtain ⟨hk,hh⟩ := Finset.mem_filter.mp (show k ∈ S from Finset.max'_mem _ _)
  refine ⟨k,hk,?_⟩
  intro d h
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp h
  rw [dd]
  split
  next hx =>
    rcases hh with he|he
    · omega
    exact min_eq_left (dd_ordered hr hv (grid_order.mpr h1.le) (grid_order.mpr hx)
      (grid_order.mpr (Finset.mem_Icc.mp hk).2) he)
  next hx =>
    apply min_eq_right
    apply le_of_not_gt
    intro hh'
    exact hx (Finset.le_max' S d (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1.le,h2.le⟩,.inr hh'.le⟩))

theorem dd_price (ha : move a t ≤ x) (hz : x ≤ move z t) (r v : ℝ) :
    dd r v (move a t) (move z t) x ≤ roundedD r a x t ∧
    dd r v (move a t) (move z t) x ≤ roundedD v z x t ∧
    dd r v (move a t) (move z t) x ≤ 0.35 := by
  rw [roundedD,roundedD,abs_of_nonneg (sub_nonneg.mpr ha),abs_sub_comm x (move z t),
    abs_of_nonneg (sub_nonneg.mpr hz)]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracChainCoarse -/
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

variable {r : ℕ} {i j : ℤ}

theorem red_signal (hD : 0.16 ≤ R h a) (hj : ⌊100*R h a⌋=(r:ℤ))
    (hi : i=index a t) (j : ℤ) : selected h a (site j) t = red i r j := by
  rw [selected,if_neg (not_lt.mpr hD),roundedD,bin,hj,Int.cast_natCast,red,hi,index_move]

theorem red_start (hr : r ≤ 35) (i : ℤ) : (r:ℝ)/100 ≤ red i r i := by
  have hr' : (r:ℝ)/100 ≤ 0.35 := by
    have h' : (r:ℝ) ≤ 35 := by exact_mod_cast hr
    linarith
  rw [red,sub_self,abs_zero]
  obtain ⟨d,_,h1⟩ := attained ((r:ℝ)/100) 0
  rw [h1,quadratic]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg _))).trans
    (le_add_of_nonneg_right (by positivity))

theorem red_price (hr : r ≤ 35) (i : ℤ) :
    feeMass (Route.pay (pointMass i) (1000000*r)) ≤ cash i*red i r i := by
  apply le_trans (Route.pay_bound _ _)
  apply mul_le_mul_of_nonneg_left _ (cash_pos i)
  apply le_trans _ (red_start hr i)
  push_cast;exact le_of_eq (by ring)

theorem central_site (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (ht : t ∈ Ico (0:ℝ) 1) :
    quotes S h (index a t) = selected h a (site (index a t)) := by
  exact matched hc hm hb hh hS ha ((index_dist a ht).trans (by norm_num))
    (index_owned hc hm hb hh ((hS _).mp ha).1 (actual_street hS ha) ht)

theorem coarse_cost (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (ht : t ∈ Ico (0:ℝ) 1) (hD : 0.16 ≤ R h a) {k : Fin 19}
    (hk : ⌊100*R h a⌋=(k.val:ℤ)+16) :
    feeMass (rowPrice (index a t) (.coarse k)) ≤ cash (index a t)*quotes S h (index a t) t := by
  have hj : ⌊100*R h a⌋=((16+k.val:ℕ):ℤ) := by omega
  rw [central_site hc hm hb hh hS ha ht,red_signal hD hj rfl,rowPrice]
  exact red_price (by omega) _

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainVertex -/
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

def siteBill (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (U : Finset ℤ) :=
  budget U cash (fun j => quotes S h j t)

theorem occupied_offer (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ha : a ∈ S) (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    {i : ℤ} (hi : i ∈ occupied v) :
    quotes S h i = selected h a (site i) := by
  cases he : v.kind with
  | coarse j =>
    have h1 : i=index a t := by
      rw [occupied,Finset.mem_Icc,lo,Chain.hi,he,hv.1,spaceL,spaceR] at hi
      omega
    exact h1.symm ▸ central_site hc hm hb hh hS ha ht
  | fine l r =>
    have hp := (matches_green hv he i).mp hi
    have hz := far_not (accounted hc hb hh a).1 (green_rows hv he).1 hp
    exact matched hc hm hb hh hS ha (by linarith) hp

theorem vertex_bill (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ha : a ∈ S) (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v) :
    feeMass (vertexPay v)+inShare h a v+outShare h a v ≤ siteBill S h t (occupied v) := by
  cases he : v.kind with
  | coarse j =>
    obtain ⟨hD,hk⟩ := d_rows hv he
    simpa only [vertexPay,inShare,outShare,share,occupied,lo,hi,he,hv.1,spaceL,spaceR,
      sub_zero,add_zero,zero_mul,Finset.Icc_self,siteBill,budget,Finset.sum_singleton] using
      coarse_cost hc hm hb hh hS ha ht hD hk
  | fine l r =>
    have hv' : vertexPay v=vertexTotal (occupied v) (index a t) := by
      rw [vertexPay,he,rowPrice,occupied,lo,hi,hv.1,he,spaceL,spaceR]
    have h1 := green_rows hv he
    rw [hv',inShare,outShare,share,he]
    refine le_trans (split_vertex (matches_green hv he) h1.2 h1.1 hc hb hh) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i hi => by
      change cash i * selected h a (site i) t = cash i*quotes S h i t
      rw [occupied_offer hc hm hb hh hS ha ht hv hi]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracSplitPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {r v u d : ℕ} {i j k l : ℤ}

theorem profile_rises (hr : r ≤ 35) : Monotone (profileInt r) := by
  intro u d h
  have ha : (r:ℝ) ≤ 35 := by exact_mod_cast hr
  have hb := (exact_floor hr u).1.trans
    (d_up (by linarith : (r:ℝ)/100 ≤ 0.35) (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ)≤25)))
  have hh := hb.trans_lt (exact_floor hr d).2
  rw [div_lt_div_iff_of_pos_right (by norm_num)] at hh
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem meet_prefix (hr : r ≤ 35) (hv : v ≤ 35)
    (hi : i ≤ k) (hk : k ≤ l) (hj : l ≤ j)
    (he : dUnit i r l ≤ dUnit j v l) : dUnit i r k ≤ dUnit j v k := by
  exact (profile_rises hr (show (k-i).natAbs ≤ (l-i).natAbs by omega)).trans
    (he.trans (profile_rises hv (show (l-j).natAbs ≤ (k-j).natAbs by omega)))

theorem cut_rule (hr : r ≤ 35) (hv : v ≤ 35) (hij : i < j) :
    ∃ k, i ≤ k ∧ k < j ∧ ∀ l ∈ Finset.Ioo i j, (l ≤ k ↔ dUnit i r l ≤ dUnit j v l) := by
  let S := (Finset.Ico i j).filter (fun d => d=i ∨ dUnit i r d ≤ dUnit j v d)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hij⟩,.inl rfl⟩
  let k := S.max' ⟨i,hi⟩
  have h0 : k ∈ S := Finset.max'_mem _ _
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h0
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp ha
  refine ⟨k,h1,h2,?_⟩
  intro l hl
  obtain ⟨h3,h4⟩ := Finset.mem_Ioo.mp hl
  constructor
  · intro hx
    rcases hb with h|h
    · omega
    exact meet_prefix hr hv h3.le hx h2.le h
  intro hx
  exact Finset.le_max' S l (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨h3.le,h4⟩,Or.inr hx⟩)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracPointCap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem source_max :
    ((List.range 501).map massInt).all (fun n => decide (n ≤ 319152122)) = true := by
  rw [source_entries]
  decide +kernel

theorem point_max (i : ℤ) : pointMass i ≤ 319152122 := by
  rw [pointMass]
  split
  next hi =>
    have hi' := Finset.mem_Icc.mp hi
    apply of_decide_eq_true
    exact List.all_eq_true.mp source_max _ (List.mem_map.mpr
      ⟨i.natAbs,List.mem_range.mpr (by omega),rfl⟩)
  exact Nat.zero_le _

variable {L U : ℤ}

theorem interval_size (hl : L ≤ 88) (hu : U ≤ 88) :
    (Finset.Icc (-L) U).card ≤ 177 := by
  rw [Int.card_Icc];omega

theorem zMass_cap (hl : L ≤ 88) (hu : U ≤ 88) (k : ℤ) :
    zMass (Finset.Icc (-L) U) (origin pointMass k) ≤ 177*319152122 := by
  apply le_trans (Finset.sum_le_sum (fun i _ => point_max (k+i)))
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (interval_size hl hu)

theorem zSquare_cap (hl : L ≤ 88) (hu : U ≤ 88) (N : ℤ → ℕ) :
    zSquare (Finset.Icc (-L) U) N ≤ 88^2 * zMass (Finset.Icc (-L) U) N := by
  rw [zMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hv := Finset.mem_Icc.mp hi
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracDDTotal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {r v d : ℕ} {i j k l : ℤ}

theorem stops (hl : 16 ≤ r) (hr : r ≤ 35) (hd : 60 ≤ d) :
    35000000 ≤ profileInt r d := by
  have ha : (16:ℝ) ≤ r := by exact_mod_cast hl
  have hb : (60:ℝ) ≤ d := by exact_mod_cast hd
  have hh := (d_far (by linarith : 0.16 ≤ (r:ℝ)/100)
    (by linarith : 2.4 ≤ (d:ℝ)/25)).trans (exact_floor hr d).2
  have hu : (35000000:ℝ) < (profileInt r d:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hu)

theorem low_stop (hl : 16 ≤ r) (hr : r ≤ 35) (hd : 60 ≤ (l-i).natAbs) :
    lowNat i r l = Route.pay (pointMass l) 35000000 := by
  rw [lowNat,dUnit,min_eq_right (stops hl hr hd)]

theorem d_intervals (hl : 16 ≤ r) (hr : r ≤ 35) (hu : 16 ≤ v) (hv : v ≤ 35)
    (hij : 200 ≤ j-i) :
    lowNat i r l = Route.pay (pointMass l) 35000000 ∨
    lowNat j v l = Route.pay (pointMass l) 35000000 := by
  by_cases hk : 60 ≤ (l-i).natAbs
  · exact Or.inl (low_stop hl hr hk)
  exact Or.inr (low_stop hu hv (by omega))

def splitCost (i j k : ℤ) (r v : ℕ) :=
  (∑ l ∈ Finset.Ioc i k, lowNat i r l) + (∑ l ∈ Finset.Ioo k j, lowNat j v l)

theorem low_le {l : ℤ} (h : dUnit i r l ≤ dUnit j v l) : lowNat i r l ≤ lowNat j v l :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min h le_rfl))

theorem dd_payment (hi : i ≤ k) (hj : k < j)
    (hk : ∀ l ∈ Finset.Ioo i j, l ≤ k ↔ dUnit i r l ≤ dUnit j v l) :
    splitCost i j k r v = ∑ l ∈ Finset.Ioo i j, min (lowNat i r l) (lowNat j v l) := by
  have hu : Finset.Ioo i j = Finset.Ioc i k ∪ Finset.Ioo k j := by
    ext l;rw [Finset.mem_Ioo,Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ioo];omega
  have hd : Disjoint (Finset.Ioc i k) (Finset.Ioo k j) := by
    rw [Finset.disjoint_left];intro l hl hm
    rw [Finset.mem_Ioc] at hl
    rw [Finset.mem_Ioo] at hm
    omega
  rw [splitCost,hu,Finset.sum_union hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hl
    exact (min_eq_left (low_le ((hk _ (Finset.mem_Ioo.mpr ⟨h1,h2.trans_lt hj⟩)).mp h2))).symm
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hl
  have hh := (hk _ (Finset.mem_Ioo.mpr ⟨hi.trans_lt h1,h2⟩)).not.mp (not_le.mpr h1)
  exact (min_eq_right (low_le (le_of_not_ge hh))).symm

theorem both_red (hr : r ≤ 35) (hv : v ≤ 35) (i j l : ℤ) :
    feeMass (min (lowNat i r l) (lowNat j v l)) ≤
      cash l * min (mixed0 (red i r) l) (mixed0 (red j v) l) := by
  rw [min_mass]
  rcases le_total (mixed0 (red i r) l) (mixed0 (red j v) l) with h|h
  · rw [min_eq_left h];exact (min_le_left _ _).trans (low_red hr i l)
  rw [min_eq_right h];exact (min_le_right _ _).trans (low_red hv j l)

theorem pay_split (hr : r ≤ 35) (hv : v ≤ 35) (hij : i < j) :
    ∃ k, i ≤ k ∧ k < j ∧ (∀ l ∈ Finset.Ioo i j, (l ≤ k ↔ dUnit i r l ≤ dUnit j v l)) ∧
      feeMass (splitCost i j k r v) ≤
        budget (Finset.Ioo i j) cash (fun l => min (mixed0 (red i r) l) (mixed0 (red j v) l)) := by
  obtain ⟨k,hi,hj,hk⟩ := cut_rule hr hv hij
  refine ⟨k,hi,hj,hk,?_⟩
  rw [dd_payment hi hj hk,cash_sum]
  exact Finset.sum_le_sum fun l _ => both_red hr hv i j l

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracChainMiddleD_M -/
@[expose] public section

/-! ### PracChainMiddleD -/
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

variable {i j : Fin 19} {k : ℤ}

theorem coarse_quote (hv : labelAt S h t z v) (he : v.kind = .coarse j) (k : ℤ) :
    selected h z (site k) t = red (coord v) (16+j.val) k := by
  obtain ⟨hd,hb⟩ := d_rows hv he
  exact red_signal hd (by omega) hv.1 _

def twoD (u v : Vertex) (i j : Fin 19) :=
  ∑ l ∈ betweenSet u v, min (lowNat (coord u) (16+i.val) l) (lowNat (coord v) (16+j.val) l)

theorem group_DD (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .coarse i) (hf : v.kind = .coarse j) :
    feeMass (twoD u v i j) ≤ siteBill S h t (betweenSet u v) := by
  rw [twoD,cash_sum,siteBill,budget]
  apply Finset.sum_le_sum
  intro k hk
  have ht' := along_block hu.1 hv.1 ht hk
  refine le_trans (both_red (show 16+i.val ≤ 35 by omega) (show 16+j.val ≤ 35 by omega) _ _ _)
    (mul_le_mul_of_nonneg_left ?_ (cash_pos k))
  rw [quotes,in_middle hp ht'.1 ht'.2,jointBid]
  split
  · rw [coarse_quote hu he];exact (min_le_left _ _).trans (min_le_left _ _)
  split
  · rw [coarse_quote hv hf];exact (min_le_right _ _).trans (min_le_left _ _)
  exact ((min_le_left _ _).trans (min_le_right _ _)).trans (spare_bounds _ _ _ _).1

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainSides -/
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

variable {k : ℤ} {l r : Fin 51}

theorem miss_right (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (he : u.kind = .fine l r)
    (hk : hi u < k) : ¬takes h a z (site k) := by
  intro hx
  have hl : a < site k := (no_cross a ht).2 (by rw [← hu.1];exact (surrounding u).2.2.1.trans_lt hk)
  have ht' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_neg (not_lt.mpr hl.le),(both_links hp).2]
    exact hx
  exact (not_le.mpr hk) (Finset.mem_Icc.mp ((matches_green hu he k).mpr ht')).2

theorem miss_left (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t z v) (hf : v.kind = .fine l r)
    (hk : k < lo v) : ¬takes h z a (site k) := by
  intro hx
  have hl : site k < z := (no_cross z ht).1 (by rw [← hv.1];exact hk.trans_le (surrounding v).2.1)
  have ht' : territory h z (predC S z) (succC S z) (site k) := by
    rw [territory,face,if_pos hl,(both_links hp).1]
    exact hx
  exact (not_le.mpr hk) (Finset.mem_Icc.mp ((matches_green hv hf k).mpr ht')).1

theorem bid_between (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hk : k ∈ betweenSet u v) :
    quotes S h k = jointBid h a z (site k) := by
  have hh := along_block hu.1 hv.1 ht hk
  exact in_middle hp hh.1 hh.2

theorem correct_gap (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : legal u v) : |z-a-gap (coord v-coord u).toNat| ≤ 0.04 := by
  have hd : 0 ≤ coord v-coord u := by have := he.1;omega
  have hb : gap (coord v-coord u).toNat=site (coord v-coord u) := by
    rw [gap,site,← Int.cast_natCast,Int.toNat_of_nonneg hd];ring
  rw [hb,hu.1,hv.1,abs_sub_comm]
  exact (gap_error a z t).le

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainSum_T -/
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

set_option maxRecDepth 6000
def through (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (k : ℤ) :=
  siteBill S h t (Numbers.window.filter fun j => j ≤ k)
def untilFirst (v : Vertex) := Finset.Ico (-800:ℤ) (lo v)
def beyondLast (v : Vertex) := Finset.Ioc (hi v) (800:ℤ)

theorem window_agrees (i : ℤ) (hi : i ∈ Numbers.window) : cash i = scaled i := by
  rw [cash,pointMass,if_pos hi];rfl

theorem extend_sum {l r : ℤ} (hr : l ≤ r) (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) :
    through S h t l + siteBill S h t (Finset.Ioc l r) = through S h t r := by
  let A := Numbers.window.filter fun i => i ≤ l
  let B := Numbers.window ∩ Finset.Ioc l r
  have hu : Numbers.window.filter (fun i => i ≤ r) = A ∪ B := by
    ext i
    simp only [A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hi,ht⟩
      rcases le_or_gt i l with h|h
      · exact .inl ⟨hi,h⟩
      exact .inr ⟨hi,h,ht⟩
    rintro (⟨hi,hl⟩|⟨hi,_,ht⟩)
    · exact ⟨hi,hl.trans hr⟩
    exact ⟨hi,ht⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i ha hb
    exact not_le.mpr (Finset.mem_Ioc.mp (Finset.mem_inter.mp hb).2).1 (Finset.mem_filter.mp ha).2
  have he : siteBill S h t B = siteBill S h t (Finset.Ioc l r) := by
    unfold siteBill budget B
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro i hi hn
    have hp : i ∉ Numbers.window := fun hm => hn (Finset.mem_inter.mpr ⟨hm,hi⟩)
    simp [cash,pointMass,hp,feeMass]
  rw [← he,through,through,hu]
  unfold siteBill budget
  rw [Finset.sum_union hd]

theorem coord_bounds (v : Vertex) : -800 ≤ lo v ∧ hi v ≤ 800 := by
  have h1 : -600 ≤ coord v ∧ coord v ≤ 600 := by unfold coord;omega
  have := surrounding v
  omega

theorem block_equal (v : Vertex) :
    through S h t (lo v-1) + siteBill S h t (occupied v) = through S h t (hi v) := by
  have he : occupied v=Finset.Ioc (lo v-1) (hi v) := by
    ext i;rw [occupied,Finset.mem_Icc,Finset.mem_Ioc];omega
  rw [he]
  exact extend_sum (by have := surrounding v;omega) _ _ _

theorem gap_equal (he : legal u v) :
    through S h t (hi u) + siteBill S h t (betweenSet u v) = through S h t (lo v-1) := by
  have hh : betweenSet u v=Finset.Ioc (hi u) (lo v-1) := by
    ext i;rw [betweenSet,Finset.mem_Ioo,Finset.mem_Ioc];omega
  rw [hh]
  exact extend_sum (by have := separated_blocks he;omega) _ _ _

theorem first_equal (v : Vertex) : siteBill S h t (untilFirst v) = through S h t (lo v-1) := by
  have he : untilFirst v=Finset.Ioc (-801:ℤ) (lo v-1) := by
    ext i;rw [untilFirst,Finset.mem_Ico,Finset.mem_Ioc];omega
  have hh := extend_sum (show (-801:ℤ) ≤ lo v-1 by have := coord_bounds v;omega) S h t
  have hz : Numbers.window.filter (fun i => i ≤ -801) = ∅ := by
    ext i;simp [Numbers.window];omega
  rw [through,hz,siteBill,budget,Finset.sum_empty,zero_add] at hh
  rw [he];exact hh

theorem final_equal (v : Vertex) :
    through S h t (hi v) + siteBill S h t (beyondLast v) =
      total Numbers.window scaled (quotes S h) t := by
  rw [beyondLast,extend_sum (coord_bounds v).2,through]
  have he : Numbers.window.filter (fun j : ℤ => j ≤ 800) = Numbers.window := by
    apply Finset.filter_true_of_mem
    intro i hi
    have := Finset.mem_Icc.mp hi
    omega
  rw [he,siteBill,budget,total]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (fun x => x*quotes S h i t) (window_agrees i hi)

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainAllowance -/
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
def siteGroup (S : Finset ℝ) (h : ℝ → ℝ) (a : ℝ) :=
  if hs : ∃ U, Assigned U (territory h a (predC S a) (succC S a)) then hs.choose else ∅

theorem matches_group (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    siteGroup S h a = occupied v := by
  have hh := matches_green hv he
  have hs : ∃ U, Assigned U (territory h a (predC S a) (succC S a)) := ⟨_,hh⟩
  rw [siteGroup,dif_pos hs]
  exact Finset.ext fun j => (hs.choose_spec j).trans (hh j).symm

def qualify (h : ℝ → ℝ) (a z : ℝ) :=
  R h a < 0.16 ∧ R h z < 0.16 ∧ 4.6 ≤ z-a ∧ z-a < 8

def edgeError (S : Finset ℝ) (h : ℝ → ℝ) (a z : ℝ) : ℝ → ℝ :=
  if hh : qualify h a z then
    Table.bill h (bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hh.2.2.1 hh.2.2.2)
  else fun _ => 0

def allowance (S : Finset ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ → ℝ :=
  match predC S z with
  | none => fun _ => 0
  | some a => edgeError S h a z

theorem on_edge (hc : Consecutive S a z) : allowance S h z=edgeError S h a z := by
  rw [allowance,(both_links hc).1]

theorem vanishes (hp : predC S z=none) : allowance S h z=fun _ => 0 := by
  rw [allowance,hp]

theorem expected (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (S : Finset ℝ) (z : ℝ) :
    Integrable (allowance S h z) uniform ∧ (∫ t, allowance S h z t ∂uniform) ≤ 0 := by
  have hz : Integrable (fun _ : ℝ => (0:ℝ)) uniform ∧ (∫ _ : ℝ, (0:ℝ) ∂uniform) ≤ 0 :=
    ⟨integrable_const _,by simp⟩
  unfold allowance
  cases predC S z with
  | none => exact hz
  | some a =>
    simp only [edgeError]
    split
    · exact bill_bounds hc hb hh _
    exact hz

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainGG -/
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

variable {l r L U : Fin 51}

def pairFee (u v : Vertex) :=
  Route.charge (tableList (coord v-coord u).toNat) (massKey u) (massKey v)

theorem key_actual (hu : labelAt S h t a u) (he : u.kind = .fine L l) :
    integerWeight (siteGroup S h a) pointMass a t = massKey u := by
  rw [matches_group hu he,weight_by_state (matches_green hu he) (green_rows hu he).2,massKey,he,hu.1]

theorem side_masses (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U) (hq : qualify h a z) :
    (bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hq.2.2.1 hq.2.2.2).physical h =
      outShare h a u+inShare h z v := by
  simp only [Table.Facing.physical,bySites,add_sub_cancel,outShare,inShare,share,he,hf,
    matches_group hu he,matches_group hv hf]

theorem reserve_pair (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U) (hq : qualify h a z) :
    (if coord v-coord u < 200 then feeMass (pairFee u v) else 0) ≤
      outShare h a u+inShare h z v+allowance S h z t := by
  let E := bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hq.2.2.1 hq.2.2.2
  have hj : (E.index t:ℤ)=coord v-coord u := by
    rw [index_nat,hv.1,hu.1];simp only [E,bySites,add_sub_cancel]
  have he' : E.fee t = if coord v-coord u < 200 then feeMass (pairFee u v) else 0 := by
    rw [Table.Facing.fee,show E.index t=(coord v-coord u).toNat by omega,
      show E.P t=massKey u from key_actual hu he,show E.Q t=massKey v from by
        simp only [E,bySites,add_sub_cancel];exact key_actual hv hf]
    split
    next hlt =>
      rw [if_pos (by omega : coord v-coord u < 200)]
      rfl
    rw [if_neg (by omega : ¬coord v-coord u < 200)]
  rw [← he',on_edge hp,edgeError,dif_pos hq,← side_masses hu hv he hf hq,Table.bill]
  change E.fee t ≤ E.physical h+(E.ceiling t-E.physical h)
  rw [add_sub_cancel]
  exact E.below ht

theorem both_green (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U)
    (hd : z-a ≤ 8) {k : ℤ} (hk : k ∈ betweenSet u v) :
    quotes S h k t = 0.45 := by
  rw [bid_between hp ht hu hv hk,jointBid,
    if_neg (miss_right hp ht hu he (Finset.mem_Ioo.mp hk).1),
    if_neg (miss_left hp ht hv hf (Finset.mem_Ioo.mp hk).2),
    spare,abs_of_pos (sub_pos.mpr hp.2.2.1),
    if_pos ⟨(green_rows hu he).1,(green_rows hv hf).1,hd⟩]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracBothMixed -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {S : Finset ℤ} {i k : ℤ} {r s x : ℕ} {F : ℤ → ℝ}

def mixedPrice (S : Finset ℤ) (i k : ℤ) (r s x : ℕ) :=
  let d := ∑ j ∈ S, lowNat k r j
  let e := ∑ j ∈ S, highNat i k r j
  d+Route.mixed (e-d) (mixedEntry s r) x

theorem add_mixed (hr : r ≤ 35) (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Sites.Facing h a (site j) w)
    (hh : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) (hw : feeCost (mixedEntry s r) ≤ w) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*w := by
  apply integer_extra (Finset.sum_le_sum (fun j _ => nat_charges i k r j)) hx hw
  · apply (red_low_sum hr _ _).trans (budget_le (fun j _ => cash_pos j) _)
    intro j hj
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1
  intro hW
  apply (red_high_sum hr _ _ _).trans (budget_le (fun j _ => cash_pos j) _)
  intro j hj
  rw [mixed1]
  split
  next hne =>
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he,mixed_full hG (hf j hj) hi hne hW]
    exact min_le_right _ _
  rcases hh j hj with he|he
  · rw [he];exact min_le_left _ _
  rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1

theorem outgoing_mixed (hs : 1 < s) (hS : s ≤ 200) (hg : |g-gap s| ≤ 0.04)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hr : r ≤ 35) (hbin : ⌊100*R h (a+g)⌋ = (r:ℤ))
    (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, a ≤ site j)
    (hF : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*rightPart h a :=
  add_mixed hr hG hi (fun j h => Or.inl ⟨hf j h,rfl⟩) hF hx (right_safe hs hS hg hc hD hh a hbin)

theorem incoming_mixed (hs : 1 < s) (hS : s ≤ 200) (hg : |g-gap s| ≤ 0.04)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hr : r ≤ 35) (hbin : ⌊100*R h (a-g)⌋ = (r:ℤ))
    (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, site j ≤ a)
    (hF : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*leftPart h a :=
  add_mixed hr hG hi (fun j h => Or.inr ⟨hf j h,rfl⟩) hF hx (left_safe hs hS hg hc hD hh a hbin)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracChainMixed -/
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

variable {l r : Fin 51} {j : Fin 19}

def gdFee (u v : Vertex) (j : Fin 19) :=
  mixedPrice (betweenSet u v) (coord u) (coord v) (16+j.val) (coord v-coord u).toNat (massKey u)

def dgFee (u v : Vertex) (j : Fin 19) :=
  mixedPrice (betweenSet u v) (coord v) (coord u) (16+j.val) (coord v-coord u).toNat (massKey v)

theorem g_d (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (he : legal u v) (hs : coord v-coord u < 200)
    (h1 : u.kind = .fine l r) (h2 : v.kind = .coarse j) :
    feeMass (gdFee u v j) ≤ siteBill S h t (betweenSet u v)+outShare h a u := by
  have hm := he.1
  have hd := (d_rows hv h2).2
  have hx := index_dist a ht
  rw [← hu.1] at hx
  unfold gdFee siteBill outShare
  refine outgoing_mixed (z:=z) (by omega) (by omega) (correct_gap hu hv he) hc hb hh
    (by omega) (by rw [add_sub_cancel];omega) (green_rows hu h1).1 hx
    (fun _ hk => (along_block hu.1 hv.1 ht hk).1.le) ?_ (share_bound ht hu)
  intro k hk
  rw [bid_between hp ht hu hv hk,jointBid,if_neg (miss_right hp ht hu h1 (Finset.mem_Ioo.mp hk).1)]
  split
  · exact .inl (coarse_quote hv h2 _)
  exact .inr rfl

theorem d_g (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (he : legal u v) (hs : coord v-coord u < 200)
    (h1 : u.kind = .coarse j) (h2 : v.kind = .fine l r) :
    feeMass (dgFee u v j) ≤ siteBill S h t (betweenSet u v)+inShare h z v := by
  have hm := he.1
  have hd := (d_rows hu h1).2
  have hx := index_dist z ht
  rw [← hv.1] at hx
  unfold dgFee siteBill inShare
  refine incoming_mixed (z:=a) (by omega) (by omega) (correct_gap hu hv he) hc hb hh
    (by omega) (by rw [sub_sub_cancel];omega) (green_rows hv h2).1 hx
    (fun _ hk => (along_block hu.1 hv.1 ht hk).2.le) ?_ (share_bound ht hv)
  intro k hk
  rw [bid_between hp ht hu hv hk,jointBid,if_neg (miss_left hp ht hv h2 (Finset.mem_Ioo.mp hk).2)]
  split
  · exact .inl (coarse_quote hu h1 _)
  exact .inr (spare_comm _ _ _ _)

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainShort -/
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

def shortFee (u v : Vertex) : ℕ :=
  match u.kind,v.kind with
  | .coarse i,.coarse j => twoD u v i j
  | .fine _ _,.coarse j => gdFee u v j
  | .coarse i,.fine _ _ => dgFee u v i
  | .fine _ _,.fine _ _ => baseline (betweenSet u v) 45000000 + pairFee u v

theorem no_extra (hp : Consecutive S a z) (hq : ¬ qualify h a z) :
    allowance S h z t=0 := by rw [on_edge hp,edgeError,dif_neg hq]

theorem left_red {i : Fin 19} (hp : Consecutive S a z)
    (hu : labelAt S h t a u) (hi : u.kind = .coarse i) :
    outShare h a u=0 ∧ allowance S h z t=0 := by
  refine ⟨by simp [outShare,share,hi],no_extra hp ?_⟩
  exact fun hq => not_lt.mpr (d_rows hu hi).1 hq.1

theorem right_red {j : Fin 19} (hp : Consecutive S a z)
    (hv : labelAt S h t z v) (hj : v.kind = .coarse j) :
    inShare h z v=0 ∧ allowance S h z t=0 := by
  refine ⟨by simp [inShare,share,hj],no_extra hp ?_⟩
  exact fun hq => not_lt.mpr (d_rows hv hj).1 hq.2.1

theorem short_paid (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hS : CompleteCenters S (R h)) (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : legal u v) (hs : coord v-coord u < 200) :
    feeMass (shortFee u v) ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  unfold shortFee
  cases hi : u.kind with
  | coarse i =>
    obtain ⟨h1,h2⟩ := left_red hp hu hi
    rw [h1,h2,add_zero,add_zero]
    cases hj : v.kind with
    | coarse j =>
      rw [(right_red hp hv hj).1,add_zero]
      exact group_DD hp ht hu hv hi hj
    | fine l r => exact d_g hc hb hh hp ht hu hv he hs hi hj
  | fine L l =>
    cases hj : v.kind with
    | coarse j =>
      obtain ⟨h1,h2⟩ := right_red hp hv hj
      rw [h1,h2,add_zero,add_zero]
      exact g_d hc hb hh hp ht hu hv he hs hi hj
    | fine r U =>
      have hl := (separation hc hm hb hh ((hS _).mp hp.1).1 ((hS _).mp hp.2.1).1 hp.2.2.1.ne').2.2
        (green_rows hu hi).1 (green_rows hv hj).1
      rw [abs_of_pos (sub_pos.mpr hp.2.2.1)] at hl
      have h0 : z-a < 8 := close_edge hs (by rw [hu.1,hv.1];exact gap_error a z t)
      have hq : qualify h a z := ⟨(green_rows hu hi).1,(green_rows hv hj).1,hl.le,h0⟩
      have he' := reserve_pair hp ht hu hv hi hj hq
      rw [if_pos hs] at he'
      have hf : feeMass (baseline (betweenSet u v) 45000000) ≤ siteBill S h t (betweenSet u v) := by
        apply le_trans (flat_payment _ _)
        apply budget_le (fun i _ => cash_pos i)
        intro k hk
        rw [both_green hp ht hu hv hi hj h0.le hk]
        norm_num [feeCost]
      simp only [add_mass]
      linarith only [he',hf]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracLongMoney -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {S : Finset ℤ} {i j : ℤ} {F : ℤ → ℝ} {p : ℕ}

def reserve (i j : ℤ) := 520-4*((j-i).natAbs+1)
def extraUnit (i j : ℤ) := min 10000000 (400*reserve i j*reserve i j)
def extraCost (i j : ℤ) := Route.pay (pointMass j) (extraUnit i j)
def endFee (i : ℤ) (S : Finset ℤ) (p : ℕ) :=
  Route.ending (∑ j ∈ S, extraCost i j) p

theorem extra_formula (hj : |j-i| ≤ 99) :
    feeCost (extraUnit i j) = supplement i j := by
  have hl : 4*((j-i).natAbs+1) ≤ 520 := by have := abs_le.mp hj;omega
  rw [extraUnit,cost_min,supplement,extra]
  congr 1
  · norm_num [feeCost]
  rw [feeCost,reserve,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl]
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  ring

theorem extra_money (hj : |j-i| ≤ 99) :
    feeMass (extraCost i j) ≤ cash j * supplement i j := by
  rw [← extra_formula hj]
  exact Route.pay_bound _ _

theorem extra_total (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    feeMass (∑ j ∈ S, extraCost i j) ≤ budget S cash (supplement i) := by
  rw [cash_sum]
  exact Finset.sum_le_sum fun _ hj => extra_money (hS _ hj)

theorem end_cap (p : ℕ) (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    feeMass (endFee i S p) ≤ min (0.0145*feeMass p) (budget S cash (supplement i)) := by
  rw [endFee,Route.ending,min_mass]
  refine min_le_min ?_ (extra_total hS)
  refine (Route.pay_bound _ _).trans ?_
  rw [feeMass]
  exact le_of_eq (by push_cast;ring)

theorem ending_budget (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Sites.Facing h a (site j) w) (hS : ∀ j ∈ S, |j-i| ≤ 99)
    (hh : ∀ j ∈ S, restraint h a (site j) ≤ F j)
    (hp : feeMass p ≤ y) (hw : 0 ≤ w) :
    budget S cash (fun _ => 0.35) + feeMass (endFee i S p) ≤ budget S cash F+y*w :=
  (add_le_add le_rfl (end_cap p hS)).trans (price99 hG hi hf (fun j _ => cash_pos j)
    hS hh (by unfold feeMass;positivity) hp hw)

theorem pay_from_H (p : ℕ) (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    budget S cash (fun _ => 0.35) + feeMass (endFee i S p) ≤ budget S cash (fun _ => 0.45) := by
  apply le_trans (add_le_add le_rfl ((end_cap p hS).trans (min_le_right _ _)))
  unfold budget
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (cash_pos j)
  unfold supplement extra
  apply le_trans (add_le_add le_rfl (min_le_left _ _))
  norm_num

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracChainEnds -/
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

def regular (U : Finset ℤ) := budget U cash (fun _ => 0.35)
def fringe (U : Finset ℤ) (v : Vertex) := U.filter fun k => |k-coord v| ≤ 99

def tailCost (U : Finset ℤ) (v : Vertex) : ℝ :=
  match v.kind with
  | .coarse j => ∑ k ∈ U, if |k-coord v| ≤ 99 then feeMass (lowNat (coord v) (16+j.val) k)
                            else cash k*0.35
  | .fine _ _ => regular U + feeMass (endFee (coord v) (fringe U v) (massKey v))

def outlet (U : Finset ℤ) (S : Finset ℝ) (h : ℝ → ℝ) (t a : ℝ) (v : Vertex) :=
  (∀ l r, v.kind = .fine l r → ∀ k ∈ U, restraint h a (site k) ≤ quotes S h k t) ∧
  (∀ j, v.kind = .coarse j → ∀ k ∈ U,
    quotes S h k t = red (coord v) (16+j.val) k ∨ 0.35 ≤ quotes S h k t)

theorem half_nonneg (h : ℝ → ℝ) (a : ℝ) : 0 ≤ leftPart h a ∧ 0 ≤ rightPart h a := by
  constructor <;> exact integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _))

theorem regular_le {U : Finset ℤ} (hp : ∀ k ∈ U, 0.35 ≤ quotes S h k t) :
    regular U ≤ siteBill S h t U := budget_le (fun k _ => cash_pos k) hp

theorem larger_set {U W : Finset ℤ} (hw : W ⊆ U) (hp : ∀ k ∈ U, 0.35 ≤ quotes S h k t)
    (hh : regular W+x ≤ siteBill S h t W+y) : regular U+x ≤ siteBill S h t U+y := by
  have hv := regular_le (S:=S) (h:=h) (t:=t) (U:=U \ W)
    (fun k hk => hp k (Finset.mem_sdiff.mp hk).1)
  unfold regular siteBill budget at *
  have hu := Finset.sum_sdiff hw (f:=fun k => cash k*quotes S h k t)
  have hz := Finset.sum_sdiff hw (f:=fun k => cash k*(0.35:ℝ))
  linarith only [hh,hv,hu,hz]

theorem coarse_tail {U : Finset ℤ} (hp : outlet U S h t a v)
    {j : Fin 19} (he : v.kind = .coarse j) :
    tailCost U v ≤ siteBill S h t U := by
  simp only [tailCost,he,siteBill,budget]
  apply Finset.sum_le_sum
  intro k hk
  split
  · refine le_trans (low_red (show 16+j.val ≤ 35 by omega) _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos k))
    rcases hp.2 j he k hk with heq|hu
    · rw [heq];exact min_le_left _ _
    exact (min_le_right _ _).trans hu
  next ht =>
    apply mul_le_mul_of_nonneg_left _ (cash_pos k)
    rcases hp.2 j he k hk with heq|hu
    · rw [heq,red]
      apply le_of_lt (d_far (by have hj : (16:ℝ) ≤ ((16+j.val:ℕ):ℝ) := by push_cast;linarith
                                linarith only [hj]) ?_)
      rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04)]
      have h1 : (100:ℝ) ≤ |(k:ℝ)-(coord v:ℝ)| := by exact_mod_cast (show 100 ≤ |k-coord v| by omega)
      linarith
    exact hu

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainGuard_M -/
@[expose] public section

/-! ### PracChainGuard -/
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

variable {U : Finset ℤ}

theorem tail_bill (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    (hp : outlet U S h t a v) (hw : 0 ≤ w) (hf : ∀ k ∈ U, Sites.Facing h a (site k) w) :
    tailCost U v ≤ siteBill S h t U + share a v*w := by
  cases he : v.kind with
  | coarse j =>
    simpa only [share,he,zero_mul,add_zero] using coarse_tail hp he
  | fine l r =>
    let W := fringe U v
    have hh := hp.1 _ _ he
    have hs : W ⊆ U := Finset.filter_subset _ _
    have hi : |site (coord v)-a| < 0.04 := hv.1.symm ▸ index_dist a ht
    have hr (k : ℤ) (hk : k ∈ W) : |k-coord v| ≤ 99 := (Finset.mem_filter.mp hk).2
    rw [tailCost,he]
    exact larger_set hs (fun k hk => (restraint_bounds h a _).1.trans (hh k hk))
      (ending_budget (green_rows hv he).1 hi (fun _ hk => hf _ (hs hk)) hr
        (fun _ hk => hh _ (hs hk)) (share_bound ht hv) hw)

theorem tail_high {l r : Fin 51} (he : v.kind = .fine l r)
    (hp : ∀ k ∈ U, 0.45 ≤ quotes S h k t) :
    tailCost U v ≤ siteBill S h t U := by
  have hs : fringe U v ⊆ U := Finset.filter_subset _ _
  have hh (k : ℤ) (hk : k ∈ fringe U v) : |k-coord v| ≤ 99 := (Finset.mem_filter.mp hk).2
  have hx := (pay_from_H (massKey v) hh).trans (budget_le (fun k _ => cash_pos k)
    (fun k hk => hp k (hs hk)))
  rw [tailCost,he]
  exact (larger_set (y:=0) hs (fun k hk => (by norm_num : (0.35:ℝ) ≤ 0.45).trans (hp k hk))
    (by rw [add_zero];exact hx)).trans_eq (add_zero _)

theorem out_far (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    {k : ℤ} (hk : 99 < |k-coord v|) : 3.96 < |site k-a| := by
  have hi := index_dist a ht
  rw [← hv.1] at hi
  have he : |site k-site (coord v)| = 0.04*(↑|k-coord v|:ℝ) := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),Int.cast_abs,Int.cast_sub]
  have hh := abs_sub_le (site k) a (site (coord v))
  rw [he,abs_sub_comm a (site (coord v))] at hh
  have hk' : (100:ℝ) ≤ (↑|k-coord v|:ℝ) := by exact_mod_cast (show 100 ≤ |k-coord v| by omega)
  linarith

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainRays -/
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

variable {U : Finset ℤ}

theorem outside_uses (hv : labelAt S h t a v)
    (hx : ∀ k ∈ U, quotes S h k = outsideBid h a (site k))
    (hd : ∀ l r, v.kind = .fine l r → ∀ k ∈ U, ¬ (bid h a (site k) ≤ restraint h a (site k))) :
    outlet U S h t a v := by
  constructor
  · intro l r he k hk
    rw [hx k hk,outsideBid,if_neg (hd _ _ he k hk)]
  intro j he k hk
  rw [hx k hk,outsideBid]
  split
  · exact .inl (coarse_quote hv he _)
  exact .inr (restraint_bounds h a _).1

theorem first_outlet (ha : a ∈ S) (hp : predC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) : outlet (untilFirst v) S h t a v := by
  have hz (k : ℤ) (hk : k ∈ untilFirst v) : site k < a := by
    apply (no_cross a ht).1
    rw [← hv.1]
    exact (Finset.mem_Ico.mp hk).2.trans_le (surrounding v).2.1
  apply outside_uses hv (fun _ hk => left_of_all ha hp (hz _ hk))
  intro l r he k hk hh
  have hh' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_pos (hz _ hk),hp]
    exact hh
  exact (not_le.mpr (Finset.mem_Ico.mp hk).2) (Finset.mem_Icc.mp ((matches_green hv he k).mpr hh')).1

theorem last_outlet (ha : a ∈ S) (hp : succC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) : outlet (beyondLast v) S h t a v := by
  have hz (k : ℤ) (hk : k ∈ beyondLast v) : a < site k := by
    apply (no_cross a ht).2
    rw [← hv.1]
    exact (surrounding v).2.2.1.trans_lt (Finset.mem_Ioc.mp hk).1
  apply outside_uses hv (fun _ hk => right_of_all ha hp (hz _ hk))
  intro l r he k hk hh
  have hh' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_neg (not_lt.mpr (hz _ hk).le),hp]
    exact hh
  exact (not_le.mpr (Finset.mem_Ioc.mp hk).1) (Finset.mem_Icc.mp ((matches_green hv he k).mpr hh')).2

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainSplit -/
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

def wingL (u v : Vertex) := (betweenSet u v).filter fun k => 99 < |k-coord v|
def wingR (u v : Vertex) := fringe (betweenSet u v) v
def longFee (u v : Vertex) := tailCost (wingL u v) u + tailCost (wingR u v) v

theorem wing_split (u v : Vertex) :
    siteBill S h t (wingL u v)+siteBill S h t (wingR u v) = siteBill S h t (betweenSet u v) := by
  have hh : wingL u v ∪ wingR u v = betweenSet u v := by
    ext k
    simp only [wingL,wingR,fringe,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun hp => hp.elim And.left And.left,fun hk =>
      (lt_or_ge 99 |k-coord v|).imp (fun h => ⟨hk,h⟩) (fun h => ⟨hk,h⟩)⟩
  have hd : Disjoint (wingL u v) (wingR u v) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (not_le.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
  unfold siteBill budget
  rw [← Finset.sum_union hd,hh]

theorem spare_above (h : ℝ → ℝ) (a z x : ℝ) :
    restraint h a x ≤ spare h a z x ∧ restraint h z x ≤ spare h a z x := by
  unfold spare
  split
  · exact ⟨(restraint_bounds _ _ _).2,(restraint_bounds _ _ _).2⟩
  exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem local_left (hw : 0 ≤ balance h z) (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v) :
    outlet (wingL u v) S h t a u := by
  have hn (k : ℤ) (hk : k ∈ wingL u v) : ¬takes h z a (site k) := by
    intro hx
    exact not_le.mpr (opposite_price hw (out_far ht hv (Finset.mem_filter.mp hk).2).le)
      (hx.1.trans (spare_bounds _ _ _ _).2)
  constructor
  · intro l r he k hk
    have hm := (Finset.mem_filter.mp hk).1
    rw [bid_between hp ht hu hv hm,jointBid,if_neg (miss_right hp ht hu he (Finset.mem_Ioo.mp hm).1),
      if_neg (hn k hk)]
    exact (spare_above _ _ _ _).1
  intro i he k hk
  rw [bid_between hp ht hu hv (Finset.mem_filter.mp hk).1,jointBid,if_neg (hn k hk)]
  split
  · exact .inl (coarse_quote hu he k)
  exact .inr (spare_bounds _ _ _ _).1

theorem local_right (hw : 0 ≤ balance h a) (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hd : 200 ≤ coord v-coord u) : outlet (wingR u v) S h t z v := by
  have hn (k : ℤ) (hk : k ∈ wingR u v) : ¬takes h a z (site k) := by
    intro hx
    have hl : 99 < |k-coord u| := by
      by_contra! hu
      exact not_le.mpr (separate99 hd hu) (Finset.mem_filter.mp hk).2
    exact not_le.mpr (opposite_price hw (out_far ht hu hl).le) (hx.1.trans (spare_bounds _ _ _ _).2)
  constructor
  · intro l r he k hk
    have hm := (Finset.mem_filter.mp hk).1
    rw [bid_between hp ht hu hv hm,jointBid,if_neg (hn k hk),
      if_neg (miss_left hp ht hv he (Finset.mem_Ioo.mp hm).2)]
    exact (spare_above _ _ _ _).2
  intro i he k hk
  rw [bid_between hp ht hu hv (Finset.mem_filter.mp hk).1,jointBid,if_neg (hn k hk)]
  split
  · exact .inl (coarse_quote hv he k)
  exact .inr (spare_bounds _ _ _ _).1

end Wits.Gaussian.Local.Chain
end
end
