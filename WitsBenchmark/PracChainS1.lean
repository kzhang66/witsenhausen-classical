/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracChainSplit


public import WitsBenchmark.PracChainLegal


public import WitsBenchmark.PracLocationTrace

public import WitsBenchmark.PracUncutGap
public import WitsBenchmark.PracEncoding







public import Wits.GainUpper





/- Source module: PracChainCharges -/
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

def money (d : ℤ) : ℝ := d/10^11

theorem money_add (d e : ℤ) : money (d+e) = money d+money e := by
  simp only [money,Int.cast_add,add_div]

theorem money_nat (d : ℕ) : money d = feeMass d := by
  rw [money,feeMass,Int.cast_natCast]

def partialError (S : Finset ℝ) (D : ℝ → ℝ) (z : ℝ) :=
  ∑ x ∈ S.filter (fun x => x ≤ z), D x

theorem error_first {D : ℝ → ℝ} (ha : a ∈ S) (hp : predC S a=none) :
    partialError S D a = D a := by
  have he : S.filter (fun y => y ≤ a)={a} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨h,k⟩ => le_antisymm k (starts_here.mp hp y h),by rintro rfl;exact ⟨ha,le_rfl⟩⟩
  rw [partialError,he,Finset.sum_singleton]

theorem error_next (hc : Consecutive S a z) (D : ℝ → ℝ) :
    partialError S D z = D z+partialError S D a := by
  have he : S.filter (fun x => x ≤ z)=insert z (S.filter (fun x => x ≤ a)) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hy,h⟩
      by_cases hh : y ≤ a
      · exact .inr ⟨hy,hh⟩
      exact .inl (le_antisymm h (hc.2.2.2 _ hy (not_le.mp hh)))
    rintro (rfl|⟨hy,h⟩)
    · exact ⟨hc.2.1,le_rfl⟩
    exact ⟨hy,h.trans hc.2.2.1.le⟩
  have hn : z ∉ S.filter (fun x => x ≤ a) := fun h => not_le.mpr hc.2.2.1 (Finset.mem_filter.mp h).2
  rw [partialError,partialError,he,Finset.sum_insert hn]

structure Payments (P : Program) (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (V : ℝ → Vertex)
    (D : ℝ → ℝ) : Prop where
  single : ∀ a ∈ S, money (P.price (V a))+inShare h a (V a)+outShare h a (V a) ≤
    siteBill S h t (occupied (V a))
  left : ∀ a ∈ S, predC S a=none → money (P.start (V a)) ≤
    siteBill S h t (untilFirst (V a))+inShare h a (V a)+D a
  next : ∀ a z, Consecutive S a z → money (P.between (V a) (V z)) ≤
    siteBill S h t (betweenSet (V a) (V z))+outShare h a (V a)+inShare h z (V z)+D z
  right : ∀ z ∈ S, succC S z=none → money (P.finish (V z)) ≤
    siteBill S h t (beyondLast (V z))+outShare h z (V z)
  vacant : S=∅ → money P.empty ≤ total Numbers.window scaled (quotes S h) t

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainPrefix -/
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

set_option maxRecDepth 6000
variable {A : Prices} {D : ℝ → ℝ}

theorem funds (hl : linked A.program S V) (hp : Payments A.program S h t V D) (ha : a ∈ S) :
    money (initialCost A.program S V a)+outShare h a (V a) ≤
      through S h t (hi (V a))+partialError S D a := by
  suffices ∀ n : ℕ, ∀ a ∈ S, (V a).coord.val=n →
      money (initialCost A.program S V a)+outShare h a (V a) ≤
        through S h t (hi (V a))+partialError S D a from this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    have hv := hp.single _ hz
    have he := block_equal (S:=S) (h:=h) (t:=t) (V z)
    cases hprev : predC S z with
    | none =>
      rw [initial hz hprev,money_add,error_first hz hprev]
      have hb := hp.left _ hz hprev
      rw [first_equal] at hb
      linarith only [hv,he,hb]
    | some x =>
      have hc := prev_link hz hprev
      have hlink : legal (V x) (V z) := hl x z hc
      have ht := ih _ (hn ▸ goes_up hlink) _ hc.1 rfl
      have hg := gap_equal (S:=S) (h:=h) (t:=t) hlink
      rw [increase hc,money_add,money_add,error_next hc]
      linarith only [hv,he,ht,hg,hp.next _ _ hc]

theorem total_paid (hl : linked A.program S V) (hp : Payments A.program S h t V D) :
    money (lengthCost A.program S V) ≤ total Numbers.window scaled (quotes S h) t + ∑ x ∈ S, D x := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    have hz : z ∈ S := Finset.max'_mem _ _
    have ht : ∀ x ∈ S, x ≤ z := fun _ hx => Finset.le_max' _ _ hx
    have he := ends_here.mpr ht
    have hb := funds hl hp hz
    rw [partialError,Finset.filter_true_of_mem ht] at hb
    have hr := hp.right _ hz he
    rw [finish_cost hz he,money_add]
    linarith only [hb,hr,final_equal (S:=S) (h:=h) (t:=t) (V z)]
  have hx := Finset.not_nonempty_iff_eq_empty.mp hn
  have hh := hp.vacant hx
  rw [lengthCost,dif_neg hn,hx,Finset.sum_empty,add_zero]
  rwa [hx] at hh

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainBridge_T -/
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
variable {T : ℝ → ℝ} {N : ℕ} {F : ℤ → ℝ → ℝ} {E : Fin N → Table.Facing} {A : Prices}

theorem from_optimal (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    (hs : t ∈ Ico (0:ℝ) 1) (A : Prices) :
    ∃ V, labeled S (p.fit T) t V ∧ A.program.Complete (lengthCost A.program S V) ∧
        Traced S (R (p.fit T)) A.program t (lengthCost A.program S V) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact every_shift (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hS hs A

def Billed (A : Prices) (S : Finset ℝ) (h C : ℝ → ℝ) :=
  ∀ t ∈ Ico (0:ℝ) 1, ∀ V, labeled S h t V → (lengthCost A.program S V:ℝ) ≤ 10^11*C t

theorem charged_path (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T)))
    (hF : ∀ i ∈ Numbers.window, Quote (site i) (Remote.score p T (p.fit T) (site i)) (F i))
    {D : Vertex → ℤ} (hd : A.program.Lower D 16579826864)
    (hb : Billed A S (p.fit T) (chargedSum (p.fit T) F E)) : 0.16577160197 < p.optimum := by
  apply lift_integer ht hs hk hF E hd
  intro t hx
  obtain ⟨V,hV,hc,_⟩ := from_optimal ht hS hx A
  exact ⟨_,hc,(div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mpr (by rw [mul_comm];exact hb t hx V hV)⟩

theorem charged_marks (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    {C : ℝ → ℝ} (hb : Billed A S (p.fit T) C) :
    Realizes A.program S (R (p.fit T)) (fun t => 10^11*C t) := by
  intro t hx
  obtain ⟨V,hV,_,hc⟩ := from_optimal ht hS hx A
  exact ⟨_,hc,hb t hx V hV⟩


end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracLocalizedResults_T -/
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

open Parameters Route Marked
variable {T : ℝ → ℝ} {F : ℤ → ℝ → ℝ} {N : ℕ} {E : Fin N → Table.Facing}
variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ}


theorem center_set_exists (ht : T ∈ p.canonical) :
    ∃ S, CompleteCenters S (R (p.fit T)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := finite_set (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv
  exact ⟨hh.toFinset,fun _ => hh.mem_toFinset⟩

end Wits.Gaussian.Local.Location
end
end

/- Source module: PracChainLong -/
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

theorem high_pair (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hd : 200 ≤ coord v-coord u) (hq : qualify h a z) :
    longFee u v ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  obtain ⟨L,l,h1⟩ := (label_info hu).2.1.mpr hq.1
  obtain ⟨r,U,h2⟩ := (label_info hv).2.1.mpr hq.2.1
  have hh := reserve_pair hp ht hu hv h1 h2 hq
  rw [if_neg (not_lt.mpr hd)] at hh
  have hh' (k : ℤ) (hk : k ∈ betweenSet u v) : 0.45 ≤ quotes S h k t :=
    (both_green hp ht hu hv h1 h2 hq.2.2.2.le hk).ge
  have ha := tail_high (U:=wingL u v) h1 (fun k hk => hh' k (Finset.mem_filter.mp hk).1)
  have hz := tail_high (U:=wingR u v) h2 (fun k hk => hh' k (Finset.mem_filter.mp hk).1)
  rw [longFee,← wing_split]
  linarith only [ha,hz,hh]

theorem long_paid (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (hd : 200 ≤ coord v-coord u) :
    longFee u v ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  by_cases hq : qualify h a z
  · exact high_pair hp ht hu hv hd hq
  have ha := tail_bill ht hu (local_left (accounted hc hb hh z).1 hp ht hu hv)
    (half_nonneg h a).2 (fun _ hk => Or.inl ⟨(along_block hu.1 hv.1 ht (Finset.mem_filter.mp hk).1).1.le,rfl⟩)
  have hz := tail_bill ht hv (local_right (accounted hc hb hh a).1 hp ht hu hv hd)
    (half_nonneg h z).1 (fun _ hk => Or.inr ⟨(along_block hu.1 hv.1 ht (Finset.mem_filter.mp hk).1).2.le,rfl⟩)
  rw [longFee,← wing_split,no_extra hp hq,outShare,inShare]
  linarith only [ha,hz]

theorem left_paid (ha : a ∈ S) (hp : predC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) :
    tailCost (untilFirst v) v ≤ siteBill S h t (untilFirst v)+inShare h a v+allowance S h a t := by
  rw [vanishes hp];simp only [add_zero]
  apply tail_bill ht hv (first_outlet ha hp ht hv) (half_nonneg h a).1
  intro k hk
  exact .inr ⟨((no_cross a ht).1 (by rw [← hv.1];exact (Finset.mem_Ico.mp hk).2.trans_le (surrounding v).2.1)).le,rfl⟩

theorem right_paid (ha : a ∈ S) (hp : succC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) :
    tailCost (beyondLast v) v ≤ siteBill S h t (beyondLast v)+outShare h a v := by
  apply tail_bill ht hv (last_outlet ha hp ht hv) (half_nonneg h a).2
  intro k hk
  exact .inl ⟨((no_cross a ht).2 (by rw [← hv.1];exact (surrounding v).2.2.1.trans_lt (Finset.mem_Ioc.mp hk).1)).le,rfl⟩

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainAverage -/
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
variable {T : ℝ → ℝ} {A : Prices} {D : Vertex → ℤ}

def fullCost (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  total Numbers.window scaled (quotes S h) t + ∑ z ∈ S, allowance S h z t

theorem full_expectation (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    Integrable (fullCost S (p.fit T)) uniform ∧
    (∫ t, fullCost S (p.fit T) t ∂uniform) ≤ p.optimum+1/37500 := by
  obtain ⟨h1,h2⟩ := debit_row ht hs hk (source_quotes ht hk hS)
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ha (z : ℝ) := expected (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv S z
  have hi (z : ℝ) (_ : z ∈ S) := (ha z).1
  have h3 := integrable_finsetSum S hi
  refine ⟨h1.add h3,?_⟩
  unfold Parameters.fit at h1 h2
  unfold fullCost Parameters.fit
  rw [integral_add h1 h3,integral_finsetSum _ hi]
  exact (add_le_of_nonpos_right (Finset.sum_nonpos fun z _ => (ha z).2)).trans h2

theorem full_bound (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) (hd : A.program.Lower D 16579826864)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, ∀ V, labeled S (p.fit T) t V →
      Payments A.program S (p.fit T) t V (fun x => allowance S (p.fit T) x t)) :
    0.16577160197 < p.optimum := by
  obtain ⟨h1,h2⟩ := full_expectation ht hs hk hS
  apply Reference.path_bound h1 _ h2
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht'
  obtain ⟨V,hV,hc,_⟩ := from_optimal ht hS ht' A
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hl : linked A.program S V := fun _ _ => actual_link (post_cont _) (post_mono _)
    (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hS ht' hV
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hd.any_path hc : (16579826864:ℝ) ≤ lengthCost A.program S V)
      (by norm_num : (0:ℝ) ≤ 10^11)) (total_paid hl (hp t ht' V hV))

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainS1 -/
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
variable {T : ℝ → ℝ}

def down (x : ℝ) := ⌊10^11*x⌋

def costs : Prices where
  start := fun v => down (tailCost (untilFirst v) v)
  price := fun v => (vertexPay v:ℤ)
  finish := fun v => down (tailCost (beyondLast v) v)
  between := fun u v =>
    if coord v-coord u < 200 then (shortFee u v:ℤ) else down (longFee u v)
  empty := down (regular Numbers.window)

theorem down_le (x : ℝ) : money (down x) ≤ x := by
  rw [money,div_le_iff₀ (by norm_num : (0:ℝ)<10^11),mul_comm]
  exact Int.floor_le _

theorem no_centers (h : ℝ → ℝ) (t : ℝ) :
    money costs.program.empty ≤ total Numbers.window scaled (quotes ∅ h) t := by
  apply le_trans (down_le (regular Numbers.window))
  unfold regular budget total
  apply Finset.sum_le_sum
  intro i hi
  rw [window_agrees i hi]
  have hp : predC ∅ (site i)=none := starts_here.mpr (by simp)
  have hq : succC ∅ (site i)=none := ends_here.mpr (by simp)
  simp [quotes,offer,hp,hq]

theorem assembled (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hS : CompleteCenters S (R h)) (ht : t ∈ Ico (0:ℝ) 1) (hv : labeled S h t V) :
    Payments costs.program S h t V (fun x => allowance S h x t) := by
  constructor
  · intro a ha
    rw [Prices.program,costs]
    simp only [money_nat]
    exact vertex_bill hc hm hb hh hS ha ht (hv _ ha)
  · intro a ha hp
    exact (down_le _).trans (left_paid ha hp ht (hv _ ha))
  · intro a z hp
    have he := actual_link hc hm hb hh hS ht hv hp
    change money (if coord (V z)-coord (V a) < 200 then (shortFee (V a) (V z):ℤ)
      else down (longFee (V a) (V z))) ≤ _
    split
    next hs =>
      rw [money_nat]
      exact short_paid hc hm hb hh hS hp ht (hv _ hp.1) (hv _ hp.2.1) he hs
    next hs =>
      exact (down_le _).trans (long_paid hc hb hh hp ht (hv _ hp.1) (hv _ hp.2.1) (le_of_not_gt hs))
  · intro z hz hp
    exact (down_le _).trans (right_paid hz hp ht (hv _ hz))
  intro hs
  subst S
  exact no_centers h t

theorem all_path_charges (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    (hs : t ∈ Ico (0:ℝ) 1) :
    ∃ c, costs.program.Complete c ∧ Traced S (R (p.fit T)) costs.program t c ∧
      money c ≤ fullCost S (p.fit T) t := by
  obtain ⟨V,hV,hc,htr⟩ := from_optimal ht hS hs costs
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := (Remote.canonical_policy ht).recv
  have hl : linked costs.program S V := fun _ _ =>
    actual_link (post_cont _) (post_mono _) (by have := p.hs;positivity) hh hS hs hV
  exact ⟨_,hc,htr,total_paid hl (assembled (post_cont _) (post_mono _) (by have := p.hs;positivity)
    hh hS hs hV)⟩

theorem S1_lower (hs : p.σ=5) (hk : p.k^2=0.04) {D : Vertex → ℤ}
    (hd : costs.program.Lower D 16579826864) : 0.16577160197 < p.optimum := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  obtain ⟨S,hS⟩ := center_set_exists ht
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact full_bound ht hs hk hS hd (fun _ hx _ hv => assembled (post_cont _) (post_mono _)
    (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hS hx hv)

end Wits.Gaussian.Local.Chain
end
end
