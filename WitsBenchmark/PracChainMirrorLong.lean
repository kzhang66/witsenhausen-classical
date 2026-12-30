/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.GainUpper
import WitsBenchmark.V14Names
public import WitsBenchmark.PracChainSplit










public import WitsBenchmark.PracChainS1

/- Source module: PracChainOpposite -/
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

def paired (U W : Finset ℤ) := ∀ i, -i ∈ U ↔ i ∈ W
variable {U W : Finset ℤ}

theorem reverse_sum {α : Type} [AddCommMonoid α] (hs : paired U W)
    (f g : ℤ → α) (hg : ∀ i, f (-i)=g i) :
    ∑ i ∈ U, f i = ∑ i ∈ W, g i := by
  symm
  refine Finset.sum_bij (fun i _ => -i) (fun _ hi => (hs _).mpr hi)
    (fun _ _ _ _ he => neg_injective he) ?_ (fun i _ => (hg i).symm)
  intro j hj
  exact ⟨-j,(hs _).mp (by simpa only [neg_neg] using hj),neg_neg j⟩

theorem paired_range (i j : ℤ) : paired (Finset.Icc (-j) (-i)) (Finset.Icc i j) := by
  intro k;rw [Finset.mem_Icc,Finset.mem_Icc];omega

theorem reversed_weight (i : ℤ) : pointMass (-i) = pointMass i := by
  have he : -i ∈ Numbers.window ↔ i ∈ Numbers.window := by
    simp only [Numbers.window,Finset.mem_Icc];omega
  simp only [pointMass,he,Int.natAbs_neg]

theorem reversed_origin (i j : ℤ) :
    origin pointMass (-i) (-j) = origin pointMass i j := by
  rw [origin,origin,← neg_add,reversed_weight]

theorem state_opposite (i l r : ℤ) :
    stateWeight (-i) r l = stateWeight i l r := by
  have hp : paired (Finset.Icc (-r) l) (Finset.Icc (-l) r) := by
    simpa only [neg_neg] using paired_range (-l) r
  have hm : zMass (Finset.Icc (-r) l) (origin pointMass (-i))=
      zMass (Finset.Icc (-l) r) (origin pointMass i) := reverse_sum hp _ _ (reversed_origin i)
  have hu : zSquare (Finset.Icc (-r) l) (origin pointMass (-i))=
      zSquare (Finset.Icc (-l) r) (origin pointMass i) := by
    unfold zSquare
    exact reverse_sum hp _ _ (fun j => by rw [reversed_origin,Int.natAbs_neg])
  have ht : zLinear (Finset.Icc (-r) l) (origin pointMass (-i))=
      -zLinear (Finset.Icc (-l) r) (origin pointMass i) := by
    unfold zLinear
    rw [← Finset.sum_neg_distrib]
    exact reverse_sum hp _ _ (fun j => by rw [reversed_origin,neg_mul])
  rw [stateWeight,stateWeight,computeMass,computeMass,hm,hu,ht,Int.natAbs_neg]

theorem low_mirror (v : Vertex) : lo (mirror v) = -hi v := by
  rw [lo,hi,mirror_at,show (mirror v).kind=reverseState v.kind by rfl]
  cases v.kind <;> simp [reverseState,spaceR,spaceL]
  omega

theorem high_mirror (v : Vertex) : hi (mirror v) = -lo v := by
  have he := low_mirror (mirror v)
  rw [mirror_twice] at he
  omega

theorem intervals_reverse (u v : Vertex) :
    paired (betweenSet (mirror v) (mirror u)) (betweenSet u v) := by
  intro i
  rw [betweenSet,betweenSet,high_mirror,low_mirror,Finset.mem_Ioo,Finset.mem_Ioo];omega

theorem rays_reverse (v : Vertex) : paired (untilFirst (mirror v)) (beyondLast v) := by
  intro i
  rw [untilFirst,beyondLast,low_mirror,Finset.mem_Ico,Finset.mem_Ioc];omega

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainOppCost -/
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

variable {U W : Finset ℤ}

theorem kind_mirror (v : Vertex) : (mirror v).kind=reverseState v.kind := rfl

theorem mass_mirror (v : Vertex) : massKey (mirror v)=massKey v := by
  rw [massKey,massKey,kind_mirror,mirror_at]
  cases v.kind with
  | coarse j => rfl
  | fine l r => exact state_opposite _ _ _

theorem abs_mirror (k i : ℤ) : (-k - -i).natAbs=(k-i).natAbs := by
  rw [show -k - -i = -(k-i) by omega,Int.natAbs_neg]

theorem dist_mirror (k i : ℤ) : |-k - -i|=|k-i| := by
  rw [show -k - -i = -(k-i) by omega,abs_neg]

theorem price_flip (i k : ℤ) : vertexTerm (-i) (-k)=vertexTerm i k := by
  rw [vertexTerm,vertexTerm,reversed_weight,abs_mirror]

theorem sum_flip (hs : paired U W) (i : ℤ) : vertexTotal U (-i) = vertexTotal W i :=
  reverse_sum hs _ _ (price_flip i)

theorem vertex_flip (v : Vertex) : vertexPay (mirror v) = vertexPay v := by
  rw [vertexPay,vertexPay,kind_mirror,mirror_at]
  cases v.kind with
  | coarse j => simp only [reverseState,rowPrice,reversed_weight]
  | fine l r =>
    apply sum_flip
    intro i;rw [Finset.mem_Icc,Finset.mem_Icc];omega

theorem low_flip (i k : ℤ) (r : ℕ) : lowNat (-i) r (-k) = lowNat i r k := by
  rw [lowNat,lowNat,dUnit,dUnit,reversed_weight,abs_mirror]

theorem high_flip (i j k : ℤ) (r : ℕ) : highNat (-i) (-j) r (-k) = highNat i j r k := by
  rw [highNat,highNat,low_flip,dUnit,dUnit,dist_mirror,abs_mirror,reversed_weight]

theorem end_flip (hs : paired U W) (v : Vertex) :
    endFee (coord (mirror v)) U (massKey (mirror v))=endFee (coord v) W (massKey v) := by
  have he (i : ℤ) : extraCost (-coord v) (-i)=extraCost (coord v) i := by
    rw [extraCost,extraCost,reversed_weight,extraUnit,extraUnit,reserve,reserve,abs_mirror]
  rw [endFee,endFee,mirror_at,mass_mirror,reverse_sum hs _ _ he]

theorem base_flip (hs : paired U W) (n : ℕ) : baseline U n=baseline W n := by
  have hh : zMass U pointMass = zMass W pointMass := reverse_sum hs _ _ reversed_weight
  rw [baseline,baseline,hh]

end Wits.Gaussian.Local.Chain
end
end

/- Source module: PracChainMirrorShort_M -/
@[expose] public section

/-! ### PracChainMirrorShort -/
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

variable {U W : Finset ℤ}

theorem mixed_flip (hs : paired U W) (i j : ℤ) (r s n : ℕ) :
    mixedPrice U (-i) (-j) r s n=mixedPrice W i j r s n := by
  have hl : ∑ k ∈ U, lowNat (-j) r k=∑ k ∈ W, lowNat j r k :=
    reverse_sum hs _ _ (fun k => low_flip j k r)
  have hh : ∑ k ∈ U, highNat (-i) (-j) r k=∑ k ∈ W, highNat i j r k :=
    reverse_sum hs _ _ (fun k => high_flip i j k r)
  simp only [mixedPrice,hl,hh]

theorem red_flip (u v : Vertex) (i j : Fin 19) : twoD (mirror v) (mirror u) j i=twoD u v i j := by
  rw [twoD,twoD,mirror_at,mirror_at]
  exact reverse_sum (intervals_reverse u v) _ _ (fun k => by rw [low_flip,low_flip,min_comm])

theorem pair_flip (u v : Vertex) : pairFee (mirror v) (mirror u)=pairFee u v := by
  rw [pairFee,pairFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mass_mirror,
    Route.charge,Route.charge,max_comm,min_comm]

theorem short_flip (u v : Vertex) : shortFee (mirror v) (mirror u)=shortFee u v := by
  rw [shortFee,shortFee,kind_mirror,kind_mirror]
  cases u.kind with
  | coarse i =>
    cases v.kind with
    | coarse j => exact red_flip u v i j
    | fine l r =>
      change gdFee _ _ i=dgFee _ _ i
      rw [gdFee,dgFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mixed_flip (intervals_reverse u v)]
  | fine l r =>
    cases v.kind with
    | coarse j =>
      change dgFee _ _ j=gdFee _ _ j
      rw [dgFee,gdFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mixed_flip (intervals_reverse u v)]
    | fine i j =>
      simp only [reverseState,base_flip (intervals_reverse u v),pair_flip]

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainMirrorTail -/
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

variable {U W : Finset ℤ}

theorem fringe_flip (hs : paired U W) (v : Vertex) : paired (fringe U (mirror v)) (fringe W v) := by
  intro i
  rw [fringe,fringe,Finset.mem_filter,Finset.mem_filter,mirror_at,dist_mirror,hs i]

theorem regular_flip (hs : paired U W) : regular U=regular W := by
  unfold regular budget
  exact reverse_sum hs _ _ (fun i => by rw [cash,cash,reversed_weight])

theorem tail_flip (hs : paired U W) (v : Vertex) : tailCost U (mirror v)=tailCost W v := by
  rw [tailCost,tailCost,kind_mirror]
  cases v.kind with
  | coarse j =>
    simp only [reverseState,mirror_at]
    exact reverse_sum hs _ _ (fun k => by rw [dist_mirror,low_flip,cash,cash,reversed_weight])
  | fine l r => simp only [reverseState,regular_flip hs,end_flip (fringe_flip hs v)]

theorem fringe_twice (U : Finset ℤ) (v : Vertex) : fringe (fringe U v) v=fringe U v := by
  ext i
  simp only [fringe,Finset.mem_filter,and_assoc,and_self]

theorem rebate (U : Finset ℤ) (v : Vertex) :
    tailCost U v = regular U + (tailCost (fringe U v) v - regular (fringe U v)) := by
  cases he : v.kind with
  | fine l r =>
    simp only [tailCost,he,fringe_twice];ring
  | coarse j =>
    have hs : fringe U v ⊆ U := Finset.filter_subset _ _
    let F (k : ℤ) := if |k-coord v| ≤ 99 then feeMass (lowNat (coord v) (16+j.val) k) else cash k*0.35
    let G (k : ℤ) := cash k*0.35
    have h1 := Finset.sum_sdiff hs (f:=F)
    have h2 := Finset.sum_sdiff hs (f:=G)
    have hh : ∑ i ∈ U \ fringe U v, F i = ∑ i ∈ U \ fringe U v, G i := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hk
      have he' : ¬ |k-coord v| ≤ 99 := fun hd => hn (Finset.mem_filter.mpr ⟨hl,hd⟩)
      exact if_neg he'
    simp only [tailCost,he]
    change ∑ i ∈ U, F i = (∑ i ∈ U, G i) + ((∑ i ∈ fringe U v, F i) - ∑ i ∈ fringe U v, G i)
    linarith only [h1,h2,hh]

end Wits.Gaussian.Local.Chain
end
end
end

/- Source module: PracChainMirrorLong -/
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

theorem wing_regular (u v : Vertex) :
    regular (wingL u v) + regular (wingR u v)=regular (betweenSet u v) := by
  have hu : wingL u v ∪ wingR u v=betweenSet u v := by
    ext i
    simp only [wingL,wingR,fringe,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (lt_or_ge 99 |i-coord v|).imp (fun q => ⟨h,q⟩) (fun q => ⟨h,q⟩)⟩
  have hd : Disjoint (wingL u v) (wingR u v) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (not_le.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
  unfold regular budget
  rw [← Finset.sum_union hd,hu]

theorem fringe_left (hh : 200 ≤ coord v-coord u) :
    fringe (wingL u v) u=fringe (betweenSet u v) u := by
  ext i
  simp only [fringe,wingL,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,separate99 hh h.2⟩,h.2⟩⟩

def adjustment (U : Finset ℤ) (v : Vertex) := tailCost (fringe U v) v - regular (fringe U v)

theorem long_identity (hh : 200 ≤ coord v-coord u) :
    longFee u v = regular (betweenSet u v)+adjustment (betweenSet u v) u+
      adjustment (betweenSet u v) v := by
  rw [longFee,rebate (wingL u v),rebate (wingR u v),fringe_left hh,
    show fringe (wingR u v) v=fringe (betweenSet u v) v from fringe_twice _ _,
    ← wing_regular]
  unfold adjustment
  ring

theorem reverse_adjustment {U W : Finset ℤ} (hs : paired U W) (v : Vertex) :
    adjustment U (mirror v)=adjustment W v := by
  rw [adjustment,adjustment,tail_flip (fringe_flip hs v),regular_flip (fringe_flip hs v)]

theorem long_flip (hh : 200 ≤ coord v-coord u) : longFee (mirror v) (mirror u)=longFee u v := by
  have hm : 200 ≤ coord (mirror u)-coord (mirror v) := by rwa [mirror_at,mirror_at,neg_sub_neg]
  rw [long_identity hh,long_identity hm,regular_flip (intervals_reverse u v),
    reverse_adjustment (intervals_reverse u v),reverse_adjustment (intervals_reverse u v)]
  ring

theorem actual_reversal : Reversible costs.program := by
  apply Prices.reversible
  · intro v; simp only [costs,vertex_flip]
  · intro v; simp only [costs,tail_flip (rays_reverse v)]
  intro u v _
  simp only [costs,mirror_at,neg_sub_neg,short_flip]
  split
  · rfl
  next hh => rw [long_flip (le_of_not_gt hh)]

end Wits.Gaussian.Local.Chain
end
end
