/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRelabel
public import WitsBenchmark.PracRecursion


public import WitsBenchmark.PracGapResidual



public import WitsBenchmark.PracCatData
public import WitsBenchmark.PracLocationReflect


/- Source module: PracLiftInteger -/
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

open Route Sites
variable {N : ℕ}
def bill (h : ℝ → ℝ) (E : Facing) (t : ℝ) := E.ceiling t - E.physical h
def actual (h : ℝ → ℝ) (E : Facing) (t : ℝ) := E.fee t - E.physical h

theorem bill_bounds (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (E : Facing) : Integrable (bill h E) uniform ∧ (∫ t, bill h E t ∂uniform) ≤ 0 := by
  obtain ⟨hi,hu⟩ := E.integral hc hD hh
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold bill
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_nonpos.mpr hu

def envelopeSum (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (t : ℝ) :=
  total Numbers.window scaled F t + ∑ i, bill h (E i) t

def chargedSum (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (t : ℝ) :=
  total Numbers.window scaled F t + ∑ i, actual h (E i) t

theorem concrete_bound (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ} (hF : ∀ i ∈ Numbers.window, Quote (site i)
      (Remote.score p f (p.fit f) (site i)) (F i)) (E : Fin N → Facing) :
    Integrable (envelopeSum (p.fit f) F E) uniform ∧
      (∫ t, envelopeSum (p.fit f) F E t ∂uniform) ≤ p.optimum+1/37500 := by
  obtain ⟨h1,h2⟩ := debit_row ht hs hk hF
  letI : IsProbabilityMeasure (p.source.map f) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ha (i : Fin N) := bill_bounds (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv (E i)
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := (ha i).1
  have h3 := integrable_finsetSum Finset.univ hi
  refine ⟨h1.add h3,?_⟩
  unfold envelopeSum Parameters.fit
  rw [integral_add h1 h3,integral_finsetSum _ hi]
  exact (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => (ha i).2)).trans h2

theorem charge_below (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (ht : t ∈ Ico (0:ℝ) 1) :
    chargedSum h F E t ≤ envelopeSum h F E t :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ => sub_le_sub ((E i).below ht) le_rfl)

theorem lift_integer (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ} (hF : ∀ i ∈ Numbers.window, Quote (site i)
      (Remote.score p f (p.fit f) (site i)) (F i))
    (E : Fin N → Facing) {P : Program} {D : Vertex → ℤ}
    (dp : P.Lower D 16579826864)
    (bridge : ∀ t ∈ Ico (0:ℝ) 1, ∃ cost, P.Complete cost ∧
      (cost:ℝ)/10^11 ≤ chargedSum (p.fit f) F E t) :
    0.16577160197 < p.optimum := by
  obtain ⟨h1,h2⟩ := concrete_bound ht hs hk hF E
  apply Reference.path_bound h1 _ h2
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht'
  obtain ⟨cost,hp,hu⟩ := bridge t ht'
  exact (div_le_div_of_nonneg_right (by exact_mod_cast dp.any_path hp : (16579826864:ℝ) ≤ cost)
    (by norm_num)).trans (hu.trans (charge_below _ _ _ ht'))

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracShortProgram -/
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
variable {i j l r L U : ℤ} {S T : Finset ℤ} {P Q : ℝ → Prop}

def edgeTotal (i j L l r U : ℤ) :=
  costH i j l r + Route.charge (tableList (j-i).toNat)
    (stateWeight i L l) (stateWeight j r U)

theorem paid_index (E : Facing) (t : ℝ)
    (hi : i=index E.z t) (hj : j=index (E.z+E.g) t) (hij : j-i < 200) :
    E.index t=(j-i).toNat ∧ E.index t < 200 := by
  have he := index_nat E t
  rw [← hi,← hj] at he
  omega

theorem formula_actual (hl : 4.6 ≤ g) (hu : g < 8)
    (hi : i=index a t) (hj : j=index (a+g) t) (hij : j-i < 200)
    (hs : Assigned S P) (ht : Assigned T Q) (hc : Counts P i L l) (hd : Counts Q j r U) :
    feeMass (edgeTotal i j L l r U) =
      feeMass (costH i j l r)+(bySites S T a g hl hu).fee t := by
  let E := bySites S T a g hl hu
  obtain ⟨hx,hy⟩ := paid_index E t hi hj hij
  rw [edgeTotal,add_mass,Facing.fee,if_pos hy,hx]
  change _ = _ + due (j-i).toNat (integerWeight S pointMass a t)
    (integerWeight T pointMass (a+g) t)
  subst i;subst j
  rw [weight_by_state hs hc,weight_by_state ht hd];rfl

def FitsShort (i j l r : ℤ) := 88 ≤ j-i ∧ l+r ≤ j-i-1 ∧
  (if l+r=j-i-1 then |l-r| ≤ 31 else 65 ≤ min l r)

theorem short_ledger (hl : 4.6 ≤ g) (hu : g < 8)
    (e : GEdge h a (a+g) i j l r) (hi : i=index a t) (hj : j=index (a+g) t)
    (hij : j-i < 200) (hs : Assigned S P) (ht : Assigned T Q)
    (hc : Counts P i L l) (hd : Counts Q j r U) :
    FitsShort i j l r ∧
    feeMass (edgeTotal i j L l r U) ≤
      budget (middle i j l r) cash (fun k => betweenCost h a (a+g) (site k)) +
      (sumWeight S pointMass a*rightPart h a+sumWeight T pointMass (a+g)*leftPart h (a+g)) +
      actual h (bySites S T a g hl hu) t := by
  refine ⟨no_false_drop e hij,?_⟩
  rw [formula_actual hl hu hi hj hij hs ht hc hd,actual,add_assoc]
  let E := bySites S T a g hl hu
  change _ ≤ _ + (E.physical h+(E.fee t-E.physical h))
  rw [add_sub_cancel]
  exact add_le_add (short_total e hij) le_rfl

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracChainType -/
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
variable {u c s : ℝ} {p : Parameters}

def noCollision (i j : ℤ) : State → State → Prop
  | .coarse _, .coarse _ => True
  | .fine _ l, .coarse _ => (l.val:ℤ)+38 < j-i
  | .coarse _, .fine r _ => (r.val:ℤ)+38 < j-i
  | .fine _ l, .fine r _ => FitsShort i j (l.val+38) (r.val+38)

def legal (u v : Vertex) :=
  let d := coord v-coord u
  88 ≤ d ∧ (d < 200 → Cutoff.cutoff d.toNat ≤ 1000000*(limitBin u.kind+limitBin v.kind) ∧
    noCollision (coord u) (coord v) u.kind v.kind)

theorem goes_up {u v : Vertex} (h : legal u v) : u.coord.val < v.coord.val := by
  have hu := h.1
  unfold coord at hu
  omega

theorem exchange_fit {i j l r : ℤ} (hh : FitsShort i j l r) : FitsShort (-j) (-i) r l := by
  unfold FitsShort at *
  rw [neg_sub_neg,add_comm r l,abs_sub_comm r l,min_comm r l]
  exact hh

theorem exchange_type {i j : ℤ} {u v : State} (hh : noCollision i j u v) :
    noCollision (-j) (-i) (reverseState v) (reverseState u) := by
  cases u <;> cases v <;> simp only [noCollision,reverseState,neg_sub_neg] at hh ⊢
  · exact hh
  · exact hh
  exact exchange_fit hh

theorem exchange_bin (u : State) : limitBin (reverseState u) = limitBin u := by cases u <;> rfl

theorem legal_mirror {u v : Vertex} (h : legal u v) : legal (mirror v) (mirror u) := by
  simp only [legal,mirror_at,neg_sub_neg]
  refine ⟨h.1,fun hl => ⟨?_,exchange_type (h.2 hl).2⟩⟩
  simp only [mirror,exchange_bin]
  rw [add_comm (limitBin v.kind)]
  exact (h.2 hl).1

theorem distinct_count {P : ℝ → Prop} {i l r L N : ℤ} (h1 : Counts P i l r) (h2 : Counts P i L N) :
    l=L ∧ r=N := by
  obtain ⟨ha,hb,hc,hd,hp⟩ := h1
  obtain ⟨he,hf,hg,hh,hq⟩ := h2
  have h3 := (hp (i-l)).symm.trans (hq (i-l))
  have h4 := (hp (i-L)).symm.trans (hq (i-L))
  have h5 := (hp (i+r)).symm.trans (hq (i+r))
  have h6 := (hp (i+N)).symm.trans (hq (i+N))
  omega

end Wits.Gaussian.Local.Chain
end
end
