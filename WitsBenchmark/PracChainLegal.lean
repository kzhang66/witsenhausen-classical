/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRelabel


public import WitsBenchmark.PracCut088_M




public import WitsBenchmark.PracCatData



public import WitsBenchmark.PracChainRank
public import WitsBenchmark.PracRecursion


public import WitsBenchmark.PracLocationReport

public import WitsBenchmark.PracChainType




public import WitsBenchmark.PracChainSites



/- Source module: PracCutBoth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Parameters Packet TableBound

def fullLeft (h : ℝ → ℝ) (a g : ℝ) :=
  transport (fun z => (a-h (a+z))^2) g 0

theorem full_cost (hg : 0 < g) (a t : ℝ) (h : ℝ → ℝ) :
    Charge.core g t 1 1 ≤ fullLeft h a g t+fromFull h a g t := by
  let H := h (a+g*t)
  have hh := costs (bell_plus (g*t)).le (bell_plus (g*(t-1))).le (a-H) (a+g-H)
  rw [show a+g-H-(a-H) = g by ring] at hh
  rw [fullLeft,fromFull,transport,transport,sub_zero,
    show a+g+g*(t-1)=a+g*t by ring,Charge.core,one_mul,one_mul]
  unfold H at hh
  linarith only [mul_le_mul_of_nonneg_left hh hg.le]

theorem risk_compare (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ g) (hs : g ≤ s) (a : ℝ) :
    (∫ t in (-0.5:ℝ)..1.5, Charge.core s t 1 1) ≤ R h a+R h (a+g) := by
  have h0 : 0 < g := by linarith
  have hl : Integrable (fullLeft h a g) ∧ (∫ t, fullLeft h a g t) = R h a :=
    push h0 (R_integrable hc hb hh a) 0
  have hr := (parts hc hb hh h0 a).2.2
  have hi := hl.1.add hr.1
  have h2 (t : ℝ) : Charge.core s t 1 1 ≤ fullLeft h a g t+fromFull h a g t :=
    (less_far hg hs t).trans (full_cost h0 a t h)
  rw [← hl.2,← hr.2,← integral_add hl.1 hr.1,intervalIntegral.integral_of_le (by norm_num)]
  have he : 0 ≤ᶠ[ae volume] (fun t => fullLeft h a g t+fromFull h a g t) := by
    exact .of_forall fun t => (core_nonneg (h0.le.trans hs) zero_le_one zero_le_one t).trans (h2 t)
  exact le_trans (integral_mono ((continuous_core one_pos one_pos s).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hi.integrableOn h2) (setIntegral_le_integral hi he)

end Wits.Gaussian.Local.Cutoff
end
end

/- Source module: PracCatRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s : ℕ}

theorem sum_slices (s n : ℕ) : ∑ i ∈ Finset.range n, amount (slice s i) = amount (prefixSum s n) := by
  induction n with
  | zero => simp [prefixSum,amount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,prefixSum,amount,amount,amount,Nat.cast_add,add_div]

theorem raw_table (hs : s ≤ 117) :
    1/128*rho*gap s^3*amount (prefixSum s 256) ≤
      ∫ t in (-0.5:ℝ)..1.5, Charge.core (gap s) t 1 1 := by
  let F (t : ℝ) := Charge.core (gap s) t 1 1
  have hi (i : ℕ) (_ : i < 256) : IntervalIntegrable F volume (knot i) (knot (i+1)) :=
    (continuous_core one_pos one_pos _).intervalIntegrable _ _
  rw [← sum_slices,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun i hi => single hs (Finset.mem_range.mp hi))) ?_
  change (∑ i ∈ Finset.range 256, ∫ t in knot i..knot (i+1), F t) ≤ _
  rw [intervalIntegral.sum_integral_adjacent_intervals hi,show knot 0= -0.5 by norm_num [knot],
    show knot 256=1.5 by norm_num [knot]]

theorem kernel_bound (hs : s ≤ 117) :
    (cents s:ℝ)/100 ≤ ∫ t in (-0.5:ℝ)..1.5, Charge.core (gap s) t 1 1 := by
  apply le_trans _ (raw_table hs)
  have he := (division (100*phiInt*s^3*prefixSum s 256) (128*10^14*25^3*unit)
    (by have := unit_pos;positivity)).1
  refine le_trans (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 100)) (le_of_eq ?_)
  unfold gap rho amount
  push_cast
  ring

theorem safe_short (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ z-a) (hs : z-a ≤ gap s) (hj : s ≤ 117) :
    (cents s:ℝ)/100 ≤ R h a + R h z := by
  have hp := risk_compare hc hb hh hg hs a
  rw [add_sub_cancel] at hp
  exact (kernel_bound hj).trans hp

end Wits.Gaussian.Local.Cutoff
end
end

/- Source module: PracCatFull -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Parameters Packet TableBound

def binaryBox (g : ℝ) := ∫ t in (-0.5:ℝ)..2, Charge.core g t 1 1

theorem extended_cost (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ g) (a : ℝ) :
    binaryBox g ≤ R h a+R h (a+g) := by
  have h0 : 0 < g := by linarith
  have hl : Integrable (fullLeft h a g) ∧ (∫ t, fullLeft h a g t) = R h a :=
    push h0 (R_integrable hc hb hh a) 0
  have hr := (parts hc hb hh h0 a).2.2
  have hi := hl.1.add hr.1
  have h2 (t : ℝ) : Charge.core g t 1 1 ≤ fullLeft h a g t+fromFull h a g t :=
    full_cost h0 a t h
  rw [binaryBox,← hl.2,← hr.2,← integral_add hl.1 hr.1,intervalIntegral.integral_of_le (by norm_num)]
  have he : 0 ≤ᶠ[ae volume] (fun t => fullLeft h a g t+fromFull h a g t) := by
    exact .of_forall fun t => (core_nonneg h0.le zero_le_one zero_le_one t).trans (h2 t)
  exact le_trans (integral_mono ((continuous_core one_pos one_pos g).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hi.integrableOn h2) (setIntegral_le_integral hi he)


theorem segment_strict (hg : 3.55 ≤ g) (hs : g ≤ s) :
    (∫ t in (-0.5:ℝ)..1.5, Charge.core s t 1 1) < binaryBox g := by
  let F (t : ℝ) := Charge.core g t 1 1
  have hf : Continuous F := continuous_core one_pos one_pos g
  have hi := hf.intervalIntegrable (μ:=volume) (-0.5) 1.5
  have hj := hf.intervalIntegrable (μ:=volume) 1.5 2
  have h0 (t : ℝ) : 0 < F t := core_pos one_pos one_pos (by linarith) t
  have he : 0 < ∫ t in (1.5:ℝ)..2, F t := intervalIntegral.integral_pos
    (by norm_num) hf.continuousOn (fun t _ => (h0 t).le) ⟨2,by norm_num,h0 2⟩
  change _ < ∫ t in (-0.5:ℝ)..2, F t
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ he)
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_core one_pos one_pos s).intervalIntegrable _ _) hi (fun t _ => less_far hg hs t)

end Wits.Gaussian.Local.Cutoff
end
end

/- Source module: PracCatExact -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem every_cut {s : ℕ} (hs : 88 ≤ s) (ht : s ≤ 116) :
    required s ≤ cents (s+1) := by
  interval_cases s
  · exact proof88
  · exact proof89
  · exact proof90
  · exact proof91
  · exact proof92
  · exact proof93
  · exact proof94
  · exact proof95
  · exact proof96
  · exact proof97
  · exact proof98
  · exact proof99
  · exact proof100
  · exact proof101
  · exact proof102
  · exact proof103
  · exact proof104
  · exact proof105
  · exact proof106
  · exact proof107
  · exact proof108
  · exact proof109
  · exact proof110
  · exact proof111
  · exact proof112
  · exact proof113
  · exact proof114
  · exact proof115
  · exact proof116

theorem reject_only {s j : ℕ} (hs : 88 ≤ s) (ht : s ≤ 200)
    (hm : 32 ≤ j) (hx : 1000000*j < cutoff s) (hg : 3.55 ≤ g)
    (he : g ≤ gap (s+1)) : (j:ℝ)/100 < binaryBox g := by
  have hr : s ≤ 116 := by
    by_contra! hn
    have := safe_tail hn ht
    omega
  have hu : j ≤ required s := by unfold required;omega
  have hv : (j:ℝ) ≤ cents (s+1) := by exact_mod_cast hu.trans (every_cut hs hr)
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 100)).trans
    (kernel_bound (by omega))) (segment_strict hg he)

end Wits.Gaussian.Local.Cutoff
end
end

/- Source module: PracChainFees -/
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

def arrival (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (x : ℝ) :=
  P.price (V x)+match predC S x with
    | none => P.start (V x)
    | some y => P.between (V y) (V x)

def initialCost (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (x : ℝ) :=
  ∑ y ∈ S.filter (fun y => y ≤ x), arrival P S V y

def lengthCost (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) :=
  if h : S.Nonempty then (∑ y ∈ S, arrival P S V y)+P.finish (V (S.max' h)) else P.empty

def linked (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) :=
  ∀ a z, Consecutive S a z → P.allowed (V a) (V z)

theorem initial (ha : a ∈ S) (hp : predC S a=none) :
    initialCost P S V a = P.price (V a)+P.start (V a) := by
  have he : S.filter (fun y => y ≤ a)={a} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨h,k⟩ => le_antisymm k (starts_here.mp hp y h),by rintro rfl;exact ⟨ha,le_rfl⟩⟩
  rw [initialCost,he,Finset.sum_singleton,arrival,hp]

theorem increase (hc : Consecutive S a z) (P : Program) (V : ℝ → Vertex) :
    initialCost P S V z = P.price (V z)+(initialCost P S V a+P.between (V a) (V z)) := by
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
  rw [initialCost,initialCost,he,Finset.sum_insert hn,arrival,(both_links hc).1]
  simp only
  ring

theorem finish_cost (hz : z ∈ S) (hp : succC S z=none) :
    lengthCost P S V = initialCost P S V z+P.finish (V z) := by
  have hh : S.Nonempty := ⟨z,hz⟩
  have ht := ends_here.mp hp
  have he : S.max' hh = z := le_antisymm (ht _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ hz)
  have hf : S.filter (fun y => y ≤ z) = S := Finset.filter_true_of_mem ht
  rw [lengthCost,dif_pos hh,he,initialCost,hf]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainPaths -/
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

def remaining (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (a : ℝ) :=
  lengthCost P S V - initialCost P S V a + P.price (V a)

theorem prefix_real (hl : linked P S V) (ha : a ∈ S) :
    P.Path (V a) (initialCost P S V a) := by
  suffices ∀ n : ℕ, ∀ a ∈ S, (V a).coord.val=n → P.Path (V a) (initialCost P S V a) from
    this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    cases hp : predC S z with
    | none =>
      rw [initial hz hp]
      exact .start _
    | some x =>
      have he := prev_link hz hp
      have hv := hl x z he
      rw [increase he]
      exact .step (ih _ (hn ▸ P.increasing _ _ hv) _ he.1 rfl) hv

theorem suffix_real (hl : linked P S V) (ha : a ∈ S) :
    Tail P (V a) (remaining P S V a) := by
  suffices ∀ n : ℕ, ∀ a ∈ S, 1200-(V a).coord.val=n → Tail P (V a) (remaining P S V a) from
    this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hn
    cases hp : succC S x with
    | none =>
      rw [remaining,finish_cost hx hp,add_sub_cancel_left,add_comm]
      exact .final _
    | some z =>
      have he := next_link hx hp
      have hv := hl x z he
      have ht : 1200-(V z).coord.val < n := by have := P.increasing _ _ hv;omega
      have hr : remaining P S V x = P.price (V x)+(P.between (V x) (V z)+remaining P S V z) := by
        rw [remaining,remaining,increase he];ring
      rw [hr]
      exact .step hv (ih _ ht z he.2.1 rfl)

theorem joined (hl : linked P S V) : P.Complete (lengthCost P S V) := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    have hz : z ∈ S := Finset.max'_mem _ _
    have hh : succC S z=none := ends_here.mpr (fun _ hy => Finset.le_max' _ _ hy)
    exact .inr ⟨_,_,prefix_real hl hz,finish_cost hz hh⟩
  exact .inl (dif_neg hn)

theorem all_marks (hl : linked P S V) (hv : ∀ x ∈ S, records (V x) x (f x) t) :
    Traced S f P t (lengthCost P S V) := by
  by_cases hn : S.Nonempty
  · have hx := Finset.min'_mem S hn
    have hz := Finset.max'_mem S hn
    have he : predC S (S.min' hn)=none := starts_here.mpr (fun _ hy => Finset.min'_le _ _ hy)
    have hf : succC S (S.max' hn)=none := ends_here.mpr (fun _ hy => Finset.le_max' _ _ hy)
    constructor
    · intro u hu
      exact ⟨_,hv _ hu,_,_,prefix_real hl hu,suffix_real hl hu,by rw [remaining];ring⟩
    · intro a z hc
      exact ⟨_,_,hv _ hc.1,hv _ hc.2.1,hl _ _ hc,_,_,prefix_real hl hc.1,
        suffix_real hl hc.2.1,by rw [remaining,increase hc];ring⟩
    · right
      exact ⟨_,hx,_,_,hv _ hx,suffix_real hl hx,by rw [remaining,initial hx he];ring⟩
    right
    exact ⟨_,hz,_,_,hv _ hz,prefix_real hl hz,finish_cost hz hf⟩
  exact ⟨fun _ ha => (hn ⟨_,ha⟩).elim,fun _ _ he => (hn ⟨_,he.1⟩).elim,
    .inl (dif_neg hn),.inl (dif_neg hn)⟩

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainCollision -/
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

variable {L U : Option ℝ} {s r : State}

theorem wide_mixed (hu : 4 < |z-a|) (haz : a < z) (t : ℝ) :
    100 ≤ index z t-index a t := by
  rw [abs_of_pos (sub_pos.mpr haz)] at hu
  apply adjacent_floor
  norm_num [site];linarith

theorem fits_pair (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (hl : Street h a L (some z)) (hr : Street h z (some a) U)
    (ht : t ∈ Ico (0:ℝ) 1)
    (h1 : Encoded h a L (some z) t s) (h2 : Encoded h z (some a) U t r)
    (hd : index z t-index a t < 200) :
    noCollision (index a t) (index z t) s r := by
  cases s with
  | coarse i =>
    cases r with
    | coarse j => trivial
    | fine j k =>
      have hu := (separation hc hm hb hh hz ha haz.ne).2.1 h2.1
      rw [abs_sub_comm] at hu
      have := wide_mixed hu haz t
      simp only [noCollision]
      omega
  | fine i l =>
    cases r with
    | coarse j =>
      have hu := (separation hc hm hb hh ha hz haz.ne').2.1 h1.1
      have := wide_mixed hu haz t
      simp only [noCollision]
      omega
    | fine j k =>
      obtain ⟨l',r',he,⟨_,h3⟩,⟨_,h4⟩⟩ := build_edge hc hm hb hh ha hz haz h1.1 h2.1 hl hr ht
      have h5 := (distinct_count h3 h1.2).2
      have h6 := (distinct_count h4 h2.2).1
      rw [h5,h6] at he
      exact no_false_drop he hd

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracCatActive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s : ℕ} {v w : State} {L U K V : Option ℝ}

theorem no_drop (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (ha : Encoded h a L U t v) (hz : Encoded h z K V t w)
    (hg : 3.55 ≤ z-a) (he : z-a ≤ gap (s+1)) (hs : 88 ≤ s) (ht : s ≤ 200) :
    cutoff s ≤ 1000000*(limitBin v+limitBin w) := by
  by_contra! h1
  have hm : 32 ≤ limitBin v+limitBin w := by have := boundBin v;have := boundBin w;omega
  have hx := (reject_only hs ht hm h1 hg he).trans_le (extended_cost hc hb hh hg a)
  have h2 := add_lt_add (price_of_type ha) (price_of_type hz)
  rw [Nat.cast_add,add_sub_cancel,add_div] at hx
  exact (lt_asymm h2 hx)

theorem actual_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (h1 : Center (R h) a) (h2 : Center (R h) z) (haz : a < z)
    (ha : Encoded h a L U t v) (hz : Encoded h z K V t w)
    (he : (s:ℤ)=index z t-index a t) (ht : s ≤ 200) :
    88 ≤ s ∧ cutoff s ≤ 1000000*(limitBin v+limitBin w) := by
  have hl := (true_edge hc hm hb hh h1 h2 haz t).1
  have hs : 88 ≤ s := by omega
  have hd := (separation hc hm hb hh h1 h2 haz.ne').1
  rw [abs_of_pos (sub_pos.mpr haz)] at hd
  have hu := (abs_lt.mp (gap_error a z t)).1
  rw [← he,site,Int.cast_natCast] at hu
  exact ⟨hs,no_drop hc hb hh ha hz hd.le (by rw [gap];push_cast;linarith only [hu]) hs ht⟩

end Wits.Gaussian.Local.Cutoff
end
end

/- Source module: PracChainLegal -/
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

theorem actual_link (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ht : t ∈ Ico (0:ℝ) 1)
    (hV : labeled S h t V) (hp : Consecutive S a z) : legal (V a) (V z) := by
  obtain ⟨hi,h1⟩ := hV _ hp.1
  obtain ⟨hj,h2⟩ := hV _ hp.2.1
  have ha := ((hS _).mp hp.1).1
  have hz := ((hS _).mp hp.2.1).1
  have he := (true_edge hc hm hb hh ha hz hp.2.2.1 t).1
  simp only [legal,hi,hj]
  refine ⟨he,fun hd => ⟨?_,?_⟩⟩
  · exact (actual_edge hc hm hb hh ha hz hp.2.2.1 h1 h2
      (Int.toNat_of_nonneg (show 0 ≤ index z t-index a t by omega)) (by omega)).2
  have hl := actual_street hS hp.1
  have hr := actual_street hS hp.2.1
  rw [(both_links hp).1] at hr h2
  rw [(both_links hp).2] at hl h1
  exact fits_pair hc hm hb hh ha hz hp.2.2.1 hl hr ht h1 h2 hd

structure Prices where
  start : Vertex → ℤ
  price : Vertex → ℤ
  finish : Vertex → ℤ
  between : Vertex → Vertex → ℤ
  empty : ℤ

def Prices.program (A : Prices) : Program :=
  ⟨A.start,A.price,A.finish,A.between,legal,fun _ _ => goes_up,A.empty⟩

theorem Prices.reversible (A : Prices) (hm : ∀ v, A.price (mirror v)=A.price v)
    (he : ∀ v, A.start (mirror v)=A.finish v)
    (hf : ∀ u v, legal u v → A.between (mirror v) (mirror u)=A.between u v) :
    Reversible A.program := ⟨hm,he,fun _ _ => legal_mirror,hf⟩

theorem every_shift (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ht : t ∈ Ico (0:ℝ) 1) (A : Prices) :
    ∃ V, labeled S h t V ∧ A.program.Complete (lengthCost A.program S V) ∧
        Traced S (R h) A.program t (lengthCost A.program S V) := by
  obtain ⟨V,hV⟩ := has_labels hc hm hb hh hS ht
  have hl : linked A.program S V := fun _ _ => actual_link hc hm hb hh hS ht hV
  exact ⟨V,hV,joined hl,all_marks hl (fun _ hx => label_info (hV _ hx))⟩

end Wits.Gaussian.Local.Chain
end
end
