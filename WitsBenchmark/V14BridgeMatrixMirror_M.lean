/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewGramSums
public import Wits.CanonicalPoints

public import WitsBenchmark.V14BridgeTwoPhysical
public import WitsBenchmark.V14BridgeSplitTotals
public import WitsBenchmark.V11WeightedNoise_T
public import WitsBenchmark.V14BridgeSplitPrices

public import Wits.BoxConclusions
public import Wits.RemoteReflect
public import Wits.SharpContact
public import Wits.V13FiniteLog

public import Wits.Central
public import Wits.GainMass
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast

/- Source module: V14BridgeMatrixReflect -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Remote Reference Inward
variable {S T h : ℝ → ℝ}

theorem neg_source : MeasurePreserving (fun x : ℝ => -x) classical.source classical.source :=
  ⟨measurable_neg,reflect_map _⟩

theorem both_preserve : MeasurePreserving Orient.both Reference.law Reference.law :=
  neg_source.prod (show MeasurePreserving (fun z : ℝ => -z) noise noise from
    ⟨measurable_neg,reflect_map _⟩)

theorem square_flip (T h : ℝ → ℝ) :
    squareErr (flipLaw T) (flipLaw h) = (squareErr T h) ∘ Orient.both := by
  funext w
  simp only [squareErr,Orient.both,Function.comp_apply,Prod.map_fst,Prod.map_snd,
    flipLaw,neg_add_rev,neg_neg]
  rw [add_comm (-w.2),neg_sub_neg]
  ring

theorem effort_flip (T : ℝ → ℝ) :
    (fun x => (flipLaw T x-x)^2) = (fun x => (T x-x)^2) ∘ (fun x => -x) := by
  funext x
  simp only [flipLaw,Function.comp_apply]
  ring

theorem admissible_flip (hT : Admissible classical.source T h) :
    Admissible classical.source (flipLaw T) (flipLaw h) := by
  refine ⟨(hT.sig.comp measurable_neg).neg,(hT.recv.comp measurable_neg).neg,?_,?_⟩
  · rw [effort_flip]
    exact (neg_source.integrable_comp hT.effort.aestronglyMeasurable).mpr hT.effort
  rw [square_flip]
  exact (both_preserve.integrable_comp hT.est.aestronglyMeasurable).mpr hT.est

theorem cost_flip (hT : Admissible classical.source T h) :
    classical.cost (flipLaw T) (flipLaw h) = classical.cost T h := by
  unfold Parameters.cost J
  rw [effort_flip,square_flip]
  have hm := hT.sig
  have hn := hT.recv
  rw [show (∫ x, ((fun x => (T x-x)^2) ∘ (fun x => -x)) x ∂classical.source) =
      ∫ x, (T x-x)^2 ∂classical.source from
      reflect_int _ (show Measurable (fun x => (T x-x)^2) by fun_prop)]
  congr 1
  exact Orient.change (squareErr T h) (by unfold squareErr;fun_prop)

theorem flip_flip (T : ℝ → ℝ) : flipLaw (flipLaw T) = T := by
  funext x;simp [flipLaw]

theorem flip_ae (he : S =ᵐ[classical.source] T) :
    flipLaw S =ᵐ[classical.source] flipLaw T := by
  have hm : S =ᵐ[classical.source.map (fun x => -x)] T := by
    rw [neg_source.map_eq];exact he
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hm] with x hx
  exact congrArg Neg.neg hx

theorem reflect_rep (ht : T ∈ classical.canonical) :
    ∃ U ∈ classical.canonical, flipLaw T =ᵐ[classical.source] U := by
  obtain ⟨r,hr,he⟩ := classical.exact_optimal_rep (admissible_flip ht.1)
    ((cost_flip ht.1).trans ht.2.1)
  exact ⟨_,(classical.in_canonical hr).1,he.1⟩
end Wits.Gaussian.V14.MatrixProof
end
end

/- Source module: V14BridgeMatrixCharge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
def tailRate (T : ℝ → ℝ) (O : Set ℝ) (L : ℝ) (x : ℝ) :=
  price O (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T)
    L (classical.k^2) x (T x)

theorem tail_measurable (ht : T ∈ classical.canonical) (O : Set ℝ) (L : ℝ) :
    Measurable (tailRate T O L) := by
  haveI := cond_isProbabilityMeasure TwoPass.mass_D
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond classical.source TwoPass.D) ht.1.sig.aemeasurable).mpr inferInstance
  have ht' := ht.1.sig
  have hp : Measurable (innerObs classical TwoPass.D T) :=
    measurable_const.mul (V11.Swap.density_meas _)
  have hh : Measurable (innerFit classical TwoPass.D T) := (post_cont _).measurable
  have hc : Measurable (fun w : ℝ × ℝ =>
      charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L (T w.1) w.2) := by
    unfold charge Packet.φ gaussianPDFReal
    fun_prop
  have hi : Measurable (fun x : ℝ => ∫ y in O,
      charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L (T x) y) :=
    hc.stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.mul ((ht'.sub measurable_id).pow_const 2)).add hi

theorem tail_integrable (ht : T ∈ classical.canonical) (O : Set ℝ) (hl : 0 < L) :
    Integrable (tailRate T O L) classical.source := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  let C := L⁻¹*(∫ y in O, lost (innerObs classical TwoPass.D T)
    (innerFit classical TwoPass.D T) (classical.fit T) y)
  refine ((row_int ht.1 (classical.k^2)).add (integrable_const C)).mono'
    (tail_measurable ht O L).aestronglyMeasurable ?_
  filter_upwards with x
  have h0 : 0 ≤ tailRate T O L x := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integral_nonneg (charge_lower hm.pos hl (T x)))
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact price_le hm hl _ _ _ _

/-- A null group may use any positive L. Its integral is zero. -/
def budget (A : Set ℝ) (α : ℝ) :=
  if classical.source.real A = 0 then 1 else classical.source.real A / α

theorem budget_ok (A : Set ℝ) (ha : 0 < α) :
    0 < budget A α ∧ classical.source.real A ≤ α * budget A α := by
  unfold budget
  split
  · next h => rw [h,mul_one];exact ⟨one_pos,ha.le⟩
  next h =>
    exact ⟨div_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm h)) ha,
      (mul_div_cancel₀ _ ha.ne').symm.le⟩

def exactGroup (ht : T ∈ classical.canonical) (O : Set ℝ) (hA : MeasurableSet A)
    (ha : 0 < α) : Group classical.source (classical.k^2) T
      (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) O α where
  A := A
  L := budget A α
  f := tailRate T O (budget A α)
  meas := hA
  pos := (budget_ok A ha).1
  mass := (budget_ok A ha).2
  int := (tail_integrable ht O (budget_ok A ha).1).integrableOn
  rows := .of_forall fun _ => le_rfl
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixGroups -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
/-- Both intervals exclude the endpoint of D. At exactly 49.5 the state
    belongs to the high group on its respective side. -/
def states (s : Bool) : Set ℝ :=
  if s then Ioc 49.4 55.4 else Ico (-55.4) (-49.4)
def obs (s : Bool) : Set ℝ := if s then Ioi 0 else (Ioi 0)ᶜ
def signed (s : Bool) (T : ℝ → ℝ) (x : ℝ) := if s then T x else -T x
def low (s : Bool) (T : ℝ → ℝ) := states s ∩ {x | signed s T x < 49.5}
def high (s : Bool) (T : ℝ → ℝ) := states s ∩ {x | 49.5 ≤ signed s T x}

theorem states_meas (s : Bool) : MeasurableSet (states s) := by
  cases s
  · exact measurableSet_Ico
  exact measurableSet_Ioc

theorem low_meas (ht : T ∈ classical.canonical) (s : Bool) : MeasurableSet (low s T) := by
  have hh : Measurable (signed s T) := by cases s;exact ht.1.sig.neg;exact ht.1.sig
  exact (states_meas s).inter (measurableSet_lt hh measurable_const)

theorem high_meas (ht : T ∈ classical.canonical) (s : Bool) : MeasurableSet (high s T) := by
  have hh : Measurable (signed s T) := by cases s;exact ht.1.sig.neg;exact ht.1.sig
  exact (states_meas s).inter (measurableSet_le measurable_const hh)

def actualRay (ht : T ∈ classical.canonical) (s : Bool) :
    Ray classical.source (classical.k^2) T (innerObs classical TwoPass.D T)
      (innerFit classical TwoPass.D T) (obs s) where
  low := exactGroup ht (obs s) (low_meas ht s) (by norm_num)
  high := exactGroup ht (obs s) (high_meas ht s) (by norm_num)
  split := Set.disjoint_left.mpr fun x hl hh =>
    not_le_of_gt (show signed s T x < 49.5 from hl.2) (show 49.5 ≤ signed s T x from hh.2)

theorem ray_states (ht : T ∈ classical.canonical) (s : Bool) :
    (actualRay ht s).states = states s := by
  change low s T ∪ high s T = states s
  ext x
  exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun h =>
    (lt_or_ge (signed s T x) 49.5).imp (fun hp => ⟨h,hp⟩) (fun hp => ⟨h,hp⟩)⟩

def exactTail (T : ℝ → ℝ) (s : Bool) :=
  (∫ x in low s T, tailRate T (obs s) (budget (low s T) 0.0004) x ∂classical.source) +
  (∫ x in high s T, tailRate T (obs s) (budget (high s T) 0.9996) x ∂classical.source)

theorem sum_eq (ht : T ∈ classical.canonical) (s : Bool) :
    (actualRay ht s).sum = exactTail T s := rfl

theorem separated (ht : T ∈ classical.canonical) :
    Disjoint (actualRay ht true).states (actualRay ht false).states ∧
      (actualRay ht true).states ∪ (actualRay ht false).states ⊆ TwoPass.Dᶜ := by
  rw [ray_states,ray_states]
  change Disjoint (Ioc (49.4:ℝ) 55.4) (Ico (-55.4) (-49.4)) ∧
    Ioc (49.4:ℝ) 55.4 ∪ Ico (-55.4) (-49.4) ⊆ (Icc (-49.4) 49.4)ᶜ
  constructor
  · exact Set.disjoint_left.mpr fun _ h k => by linarith only [h.1,k.2]
  intro x hx hh
  exact hx.elim (fun h => not_le.mpr h.1 hh.2) (fun h => not_le.mpr h.2 hh.1)

theorem minimal_iff {a : List ℕ} {r j b : ℕ} (h : FloorAt a r j b) (z : ℝ) :
    TwoPass.represented a z ↔ (r:ℝ)/10^43 ≤ z := by
  constructor
  · rintro ⟨n,hn,hz⟩
    have hr : r ≤ n := of_decide_eq_true ((List.all_eq_true.mp h.2.2.1) _ hn)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)) hz
  intro hz
  exact ⟨r,List.mem_of_getElem? h.2.1,hz⟩

theorem by_integrals (ht : T ∈ classical.canonical) {a : List ℕ} {r j b : ℕ}
    (hh : FloorAt a r j b)
    (he : ∀ s, (r:ℝ)/10^43 ≤ exactTail T s) : TwoPass.comparisons T a := by
  obtain ⟨hd,hs⟩ := separated ht
  exact ⟨actualRay ht true,actualRay ht false,hd,hs,
    (minimal_iff hh _).2 (he true),(minimal_iff hh _).2 (he false)⟩
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixKernel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {p H D B : ℝ → ℝ} {L' : ℝ} {s : Bool}
def proxy (s : Bool) (D B : ℝ → ℝ) (L v y : ℝ) :=
  φ v y * D y / (D y + L * φ v y) * (max 0 (signed s (fun _ => v) y - B y))^2

theorem compare_rate {f p d l u : ℝ} (hf : 0 < f) (hp : 0 < p) (hd : 0 ≤ d)
    (hdp : d ≤ p) (hl : 0 < l) (hu : l ≤ u) :
    f*d/(d+u*f) ≤ f*p/(p+l*f) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hd (mul_pos (hl.trans_le hu) hf))
    (add_pos hp (mul_pos hl hf))]
  have h := mul_le_mul hdp hu hl.le hp.le
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg f)]

theorem clip {a b c : ℝ} (h : b ≤ c) :
    (max 0 (a-c))^2 ≤ (a-b)^2 := by
  rw [←sq_abs (a-b)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _)
    ((sub_le_sub_left h _).trans (le_abs_self _))) _

theorem proxy_le {y v : ℝ} (hp : 0 < p y) (hd : 0 ≤ D y)
    (hdp : D y ≤ p y) (hH : signed s H y ≤ B y)
    (hl : 0 < L) (hl' : L ≤ L') :
    proxy s D B L' v y ≤ charge p H L v y := by
  have h : (max 0 (signed s (fun _ => v) y - B y))^2 ≤ (v-H y)^2 := by
    cases s
    · change -H y ≤ B y at hH
      change (max 0 (-v - B y))^2 ≤ _
      simpa only [neg_sub_neg,sub_sq_comm (H y) v] using clip (a:=-v) hH
    · exact clip (a:=v) hH
  have h0 := phi_pos v y
  exact mul_le_mul (compare_rate h0 hp hd hdp hl hl') h (sq_nonneg _)
    (div_nonneg (mul_nonneg h0.le hp.le) (add_pos hp (mul_pos hl h0)).le)

theorem proxy_nonneg {y v : ℝ} (hd : 0 ≤ D y) (hl : 0 < L) :
    0 ≤ proxy s D B L v y :=
  mul_nonneg (div_nonneg (mul_nonneg (phi_pos _ _).le hd)
    (add_nonneg hd (mul_pos hl (phi_pos _ _)).le)) (sq_nonneg _)
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixEnvelope_M -/
@[expose] public section

/-! ### V14BridgeMatrixEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {s : Bool} {p H h : ℝ → ℝ}
structure Window where
  zone : Set ℝ
  density : ℝ → ℝ
  upper : ℝ → ℝ

structure Valid (s : Bool) (T : ℝ → ℝ) (w : Window) : Prop where
  measurable : MeasurableSet w.zone
  side : w.zone ⊆ obs s
  nonneg : ∀ y ∈ w.zone, 0 ≤ w.density y
  lower : ∀ y ∈ w.zone, w.density y ≤ innerObs classical TwoPass.D T y
  mean : ∀ y ∈ w.zone, signed s (innerFit classical TwoPass.D T) y ≤ w.upper y

def testPrice (s : Bool) (w : Window) (u x v : ℝ) :=
  classical.k^2*(v-x)^2 + ∫ y in w.zone, proxy s w.density w.upper u v y

theorem charge_int (ht : T ∈ classical.canonical) (hl : 0 < L) (v : ℝ) :
    Integrable (charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L v) := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  have hd := (translated_int v hm.hm (hm.hi v)).add (hm.integrable.const_mul L⁻¹)
  haveI := cond_isProbabilityMeasure TwoPass.mass_D
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond classical.source TwoPass.D) ht.1.sig.aemeasurable).mpr inferInstance
  have hp : Measurable (innerObs classical TwoPass.D T) :=
    measurable_const.mul (V11.Swap.density_meas _)
  have hh : Measurable (innerFit classical TwoPass.D T) := (post_cont _).measurable
  have hc : Measurable (charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L v) := by
    unfold charge φ gaussianPDFReal
    fun_prop
  apply hd.mono' hc.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (charge_lower hm.pos hl _ _)]
  exact quadratic hm.pos hl v y

theorem price_transfer {w : Window} {u : ℝ} (ht : T ∈ classical.canonical)
    (hw : Valid s T w) (hl : 0 < L) (hu : L ≤ u) (x : ℝ) :
    testPrice s w u x (T x) ≤ tailRate T (obs s) L x := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  have hi := charge_int ht hl (T x)
  refine add_le_add le_rfl (le_trans ?_ (setIntegral_mono_set hi.integrableOn
    (.of_forall (charge_lower hm.pos hl (T x))) (.of_forall (fun _ hy => hw.side hy))))
  refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
  · filter_upwards [ae_restrict_mem hw.measurable] with y hy
    exact proxy_nonneg (hw.nonneg y hy) (hl.trans_le hu)
  filter_upwards [ae_restrict_mem hw.measurable] with y hy
  exact proxy_le (hm.pos y) (hw.nonneg y hy) (hw.lower y hy) (hw.mean y hy) hl hu
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixHarmonic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
namespace Signal
variable {p q g l d w M : ℝ}
def rate (p g l : ℝ) := p*g/(g+l*p)
def tangent (p g l : ℝ) := (g/(g+l*p))^2

theorem fraction {p q g l : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) (hl : 0 ≤ l) :
    0 ≤ rate p g l ∧ rate p g l ≤ p ∧ 0 ≤ tangent p g l ∧ tangent p g l ≤ 1 ∧
    |rate q g l-rate p g l| ≤ |q-p| ∧
    rate q g l-rate p g l ≤ tangent p g l*(q-p) := by
  have ha := add_pos_of_pos_of_nonneg hg (mul_nonneg hl hp.le)
  have hb := add_pos_of_pos_of_nonneg hg (mul_nonneg hl hq.le)
  have hu : g ≤ g+l*p := le_add_of_nonneg_right (mul_nonneg hl hp.le)
  have hv : g ≤ g+l*q := le_add_of_nonneg_right (mul_nonneg hl hq.le)
  unfold rate tangent
  refine ⟨div_nonneg (mul_nonneg hp.le hg.le) ha.le,?_,sq_nonneg _,?_,?_,?_⟩
  · rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hu hp.le
  · exact pow_le_one₀ (div_nonneg hg.le ha.le) ((div_le_one ha).mpr hu)
  · have he : q*g/(g+l*q)-p*g/(g+l*p) = (q-p)*(g*g/((g+l*q)*(g+l*p))) := by
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg hg.le hg.le) (mul_pos hb ha).le)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (mul_pos hb ha)).mpr (mul_le_mul hv hu hg.le hb.le))
  have h := mul_nonneg (mul_nonneg hl (sq_nonneg g)) (sq_nonneg (q-p))
  rw [div_pow,div_mul_eq_mul_div,div_sub_div _ _ hb.ne' ha.ne',div_le_div_iff₀ (mul_pos hb ha) (pow_pos ha 2)]
  linarith only [mul_nonneg h ha.le]

theorem hinge (a h : ℝ) :
    (max 0 (a+h))^2 ≤ (max 0 a)^2 + 2 * max 0 a * h + h^2 := by
  rw [show (max 0 a)^2+2*max 0 a*h+h^2 = (max 0 a+h)^2 by ring,←sq_abs (max 0 a + h)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _)
    ((add_le_add_left (le_max_right 0 a) h).trans (le_abs_self _))) _
end Signal
end Wits.Gaussian.V14.RayProof
end
end
end

/- Source module: V14BridgeMatrixSplit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Remote
/-- Both rays are indexed outwards. The observation point 0 has already
    been assigned in obs. Here 49.5 always belongs to the upper group. -/
def dir (s : Bool) (x : ℝ) := if s then x else -x

def forward (s : Bool) (T : ℝ → ℝ) (w : ℝ) := signed s T (dir s w)

theorem forward_value (s : Bool) (T : ℝ → ℝ) (x : ℝ) :
    forward s T (dir s x) = signed s T x := by cases s <;> simp [forward,dir]

theorem forward_mono (ht : T ∈ classical.canonical) (s : Bool) : Monotone (forward s T) := by
  have hm := mono_choice classical.Kpos (canonical_policy ht).opt
  intro a b ha
  cases s
  · exact neg_le_neg (hm (neg_le_neg ha))
  · exact hm ha

theorem outer_point {s : Bool} (hx : x ∈ states s) : dir s x ∈ Ioc (49.4:ℝ) 55.4 := by
  cases s
  · change x ∈ Ico (-55.4:ℝ) (-49.4) at hx
    change -x ∈ Ioc (49.4:ℝ) 55.4
    constructor <;> linarith only [hx.1,hx.2]
  exact hx

abbrev Bin := Fin 1001
def edge (j : Bin) : ℝ := 49.4 + j.val / (1000:ℝ)

structure Assigned (s : Bool) (T : ℝ → ℝ) (j : Bin) : Prop where
  lo : ∀ x ∈ low s T, j.val < 1000 → dir s x ≤ edge j + 0.001
  hi : ∀ x ∈ high s T, edge j ≤ dir s x

/-- The last index collapses all delayed splits. The first and last
    indices cover the empty lower and empty upper groups respectively. -/
theorem assigned (ht : T ∈ classical.canonical) (s : Bool) : ∃ j, Assigned s T j := by
  classical
  let b := Finset.univ.filter (fun j : Bin => j.val = 0 ∨ forward s T (edge j) < 49.5)
  have ok (k : Bin) : k ∈ b ↔ k.val = 0 ∨ forward s T (edge k) < 49.5 := by
    simp only [b,Finset.mem_filter,Finset.mem_univ,true_and]
  have hb : b.Nonempty := ⟨0,(ok 0).mpr (Or.inl rfl)⟩
  let j := b.max' hb
  have hj : j ∈ b := b.max'_mem hb
  have hm := forward_mono ht s
  refine ⟨j,?_,?_⟩
  · intro x hx hj'
    let k : Bin := ⟨j.val+1,by omega⟩
    have he : edge k = edge j + 0.001 := by
      simp only [edge,k,Nat.cast_add,Nat.cast_one]
      ring
    rw [←he]
    by_contra! hv
    have hl := hm hv.le
    rw [forward_value] at hl
    have hk : k ∈ b := (ok k).mpr (Or.inr (hl.trans_lt hx.2))
    have hl' : k.val ≤ j.val := b.le_max' k hk
    simp only [k] at hl'
    omega
  · intro x hx
    rcases (ok j).mp hj with hz | hz
    · simpa [edge,hz] using (outer_point hx.1).1.le
    by_contra! hv
    have hl := hm hv.le
    rw [forward_value] at hl
    exact (not_lt.mpr (show 49.5 ≤ signed s T x from hx.2)) (hl.trans_lt hz)
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {s : Bool} {j : Bin}

def ceilingMass (s : Bool) (b : ℝ) := classical.source.real {x | b ≤ dir s x}

theorem lo_mass (s : Bool) (T : ℝ → ℝ) :
    classical.source.real (low s T) ≤ ceilingMass s 49.4 :=
  measureReal_mono (fun _ h => (outer_point h.1).1.le)

theorem hi_mass (ha : Assigned s T j) :
    classical.source.real (high s T) ≤ ceilingMass s (edge j) :=
  measureReal_mono (fun _ h => ha.hi _ h)

/-- A source set of zero mass needs no comparison at all. -/
theorem on_group {u : ℝ} {w : Window} {f : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (hw : Valid s T w) (ha : 0 < α) (hA : MeasurableSet A)
    (hu : classical.source.real A / α ≤ u) (hf : IntegrableOn f A classical.source)
    (hp : ∀ x ∈ A, f x ≤ testPrice s w u x (T x)) :
    (∫ x in A, f x ∂classical.source) ≤
      ∫ x in A, tailRate T (obs s) (budget A α) x ∂classical.source := by
  by_cases hz : classical.source.real A = 0
  · have he : classical.source A = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
    simp [Measure.restrict_eq_zero.mpr he]
  have hl := (budget_ok A ha).1
  have hu' : budget A α ≤ u := by rw [budget,if_neg hz];exact hu
  apply integral_mono_ae hf (tail_integrable ht _ hl).integrableOn
  filter_upwards [ae_restrict_mem hA] with x hx
  exact (hp x hx).trans (price_transfer ht hw hl hu' x)
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixBins -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {s : Bool} {j : Bin}

/-- Lower tests on the two possible group assignments. The same f is used
    in a straddling source bin. No unknown signal occurs in this test. -/
structure Minorant (s : Bool) (j : Bin) (w z : Window) (b : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (states s) classical.source
  sum : b ≤ ∫ x in states s, f x ∂classical.source
  lo : ∀ x ∈ states s, (j.val < 1000 → dir s x ≤ edge j + 0.001) →
    ∀ v, dir s v < 49.5 →
      f x ≤ testPrice s w (ceilingMass s 49.4 / 0.0004) x v
  hi : ∀ x ∈ states s, edge j ≤ dir s x →
    ∀ v, 49.5 ≤ dir s v →
      f x ≤ testPrice s z (ceilingMass s (edge j) / 0.9996) x v

theorem from_assignment {w z : Window} {b : ℝ} {f : ℝ → ℝ}
    (ht : T ∈ classical.canonical) (hw : Valid s T w) (hz : Valid s T z)
    (ha : Assigned s T j) (hm : Minorant s j w z b f) :
    b ≤ exactTail T s := by
  have hu : low s T ∪ high s T = states s := ray_states ht s
  have h₁ : IntegrableOn f (low s T) classical.source := hm.integrable.mono_set inter_subset_left
  have h₂ : IntegrableOn f (high s T) classical.source := hm.integrable.mono_set inter_subset_left
  have h₃ := on_group ht hw (by norm_num : (0:ℝ)<0.0004) (low_meas ht s)
    (div_le_div_of_nonneg_right (lo_mass s T) (by norm_num)) h₁
    (fun x hx => hm.lo x hx.1 (ha.lo x hx) (T x) hx.2)
  have h₄ := on_group ht hz (by norm_num : (0:ℝ)<0.9996) (high_meas ht s)
    (div_le_div_of_nonneg_right (hi_mass ha) (by norm_num)) h₂
    (fun x hx => hm.hi x hx.1 (ha.hi x hx) (T x) hx.2)
  refine hm.sum.trans ?_
  have hd : Disjoint (low s T) (high s T) := (actualRay ht s).split
  rw [←hu,setIntegral_union hd (high_meas ht s) h₁ h₂]
  exact add_le_add h₃ h₄

/-- All 1001 tests may be prepared before T is given. -/
def covers (s : Bool) (w z : Window) (b : ℝ) :=
  ∀ j, ∃ f, Minorant s j w z b f

theorem by_bins {w z : Window} {b : ℝ}
    (ht : T ∈ classical.canonical) (hw : Valid s T w) (hz : Valid s T z)
    (hc : covers s w z b) : b ≤ exactTail T s := by
  obtain ⟨j,hj⟩ := assigned ht s
  obtain ⟨f,hf⟩ := hc j
  exact from_assignment ht hw hz hj hf
end Wits.Gaussian.V14.RayProof
end
end

/- Source module: V14BridgeMatrixMirror_M -/
@[expose] public section

/-! ### V14BridgeMatrixMirror -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open MatrixProof Packet
variable {j : Bin} {w z : Window} {b : ℝ} {f : ℝ → ℝ}
def reflected (w : Window) : Window where
  zone := (fun y : ℝ => -y) ⁻¹' w.zone
  density := fun y => w.density (-y)
  upper := fun y => w.upper (-y)

theorem ceiling_neg (b : ℝ) : ceilingMass false b = ceilingMass true b := by
  have hm := neg_source.measure_preimage (measurableSet_Ici (a:=b)).nullMeasurableSet
  exact congrArg ENNReal.toReal hm

theorem reflect_test (hw : MeasurableSet w.zone) (u x v : ℝ) :
    testPrice false (reflected w) u x v = testPrice true w u (-x) (-v) := by
  have he : (reflected w).zone.indicator (proxy false (reflected w).density (reflected w).upper u v)
      = fun y => w.zone.indicator (proxy true w.density w.upper u (-v)) (-y) := by
    funext y
    have h : φ v y = φ (-v) (-y) := by
      simp only [φ,gaussianPDFReal_def,neg_sub_neg,sub_sq_comm v y]
    by_cases hy : -y ∈ w.zone
    · rw [indicator_of_mem (show y ∈ (reflected w).zone from hy),indicator_of_mem hy]
      simp only [proxy,reflected,signed,h,if_true,Bool.false_eq_true,if_false]
    rw [indicator_of_notMem (show y ∉ (reflected w).zone from hy),indicator_of_notMem hy]
  have hm : MeasurableSet (reflected w).zone := hw.preimage measurable_neg
  rw [testPrice,testPrice,neg_sub_neg,sub_sq_comm x v,
    ←integral_indicator hm,←integral_indicator hw,he,integral_neg_eq_self _ volume]

theorem states_neg (x : ℝ) : x ∈ states false ↔ -x ∈ states true := by
  change x ∈ Ico (-55.4:ℝ) (-49.4) ↔ -x ∈ Ioc (49.4:ℝ) 55.4
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem reflect_source (hi : IntegrableOn f (states true) classical.source) :
    IntegrableOn (fun x => f (-x)) (states false) classical.source ∧
    (∫ x in states false, f (-x) ∂classical.source) =
      ∫ x in states true, f x ∂classical.source := by
  let m : MeasurableEquiv ℝ ℝ := ⟨⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩,measurable_neg,measurable_neg⟩
  have he : (states false).indicator (fun x => f (-x)) =
      ((states true).indicator f) ∘ (fun x => -x) := by
    funext x
    by_cases hx : x ∈ states false
    · rw [indicator_of_mem hx,Function.comp_apply,indicator_of_mem ((states_neg x).mp hx)]
    rw [indicator_of_notMem hx,Function.comp_apply,indicator_of_notMem (mt (states_neg x).mpr hx)]
  have h₁ := (integrable_indicator_iff (states_meas true)).mpr hi
  rw [←integrable_indicator_iff (states_meas false),←integral_indicator (states_meas false),
    ←integral_indicator (states_meas true),he]
  exact ⟨(neg_source.integrable_comp h₁.aestronglyMeasurable).mpr h₁,
    neg_source.integral_comp m.measurableEmbedding _⟩

theorem mirror_minorant (hw : MeasurableSet w.zone) (hz : MeasurableSet z.zone)
    (hf : Minorant true j w z b f) :
    Minorant false j (reflected w) (reflected z) b (fun x => f (-x)) := by
  obtain ⟨hin,he⟩ := reflect_source hf.integrable
  refine ⟨hin,hf.sum.trans_eq he.symm,?_,?_⟩
  · intro x hx hx' v hv
    rw [ceiling_neg,reflect_test hw]
    exact hf.lo (-x) ((states_neg _).mp hx) hx' (-v) hv
  · intro x hx hx' v hv
    rw [ceiling_neg,reflect_test hz]
    exact hf.hi (-x) ((states_neg _).mp hx) hx' (-v) hv
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixWindows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet

/-- Constants in the first two calls to ray.inputs in the v14 calculation.
    A includes the variance correction. The other mass is multiplied by
    the corresponding upper Taylor factor B. Units here are unscaled. -/
structure Params where
  A : ℝ
  M : ℝ
  B : ℝ
  l : ℝ
  u : ℝ
  H : ℝ
  G : ℝ

def rates (i : Bool) : Params :=
  if i then ⟨3.3909249125e-16,3.3932394370e-16,1.0147340706,44.6083,44.6090,44.6097,44.6120⟩
  else ⟨3.3803154331e-16,3.4037294473e-16,1.0193684806,44.6058,44.6115,44.6124,44.6431⟩

def nearDensity (y : ℝ) : ℝ :=
  if y ≤ 47 then 0.9997 * 8.04e-11 * φ 35.898 y else 0

def farUpper (a : Params) (y : ℝ) : ℝ := a.B * a.M * φ a.l y

def lowerDensity (a : Params) (y : ℝ) : ℝ :=
  a.A * min (φ a.l y) (φ a.u y) + nearDensity y

def upperMean (a : Params) (y : ℝ) :=
  if y < 44.59 then a.H - (a.H-35.96)*nearDensity y / (nearDensity y + farUpper a y)
  else if y ≤ 47 then a.H else a.G

def lowWindow (i : Bool) : Window := ⟨Icc 38 53,lowerDensity (rates i),upperMean (rates i)⟩
def highWindow (i : Bool) : Window :=
  ⟨Icc 47 53,fun y => (rates i).A * φ (rates i).l y,fun _ => (rates i).G⟩

theorem rates_ok (i : Bool) :
    0 < (rates i).A ∧ 0 < (rates i).M ∧ 0 < (rates i).B ∧ (rates i).l ≤ (rates i).u ∧
    (rates i).u ≤ 47 ∧ 35.96 ≤ (rates i).H ∧ (rates i).H ≤ (rates i).G := by
  cases i <;> norm_num [rates]

theorem low_pos (i : Bool) (y : ℝ) : 0 ≤ lowerDensity (rates i) y := by
  apply add_nonneg (mul_nonneg (rates_ok i).1.le
    (le_min (phi_pos _ _).le (phi_pos _ _).le))
  unfold nearDensity
  split
  · exact mul_nonneg (by norm_num) (phi_pos _ _).le
  exact le_rfl

theorem gaussian_order {l u y : ℝ} (h₀ : l ≤ u) (h₁ : u ≤ y) : φ l y ≤ φ u y := by
  unfold φ gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg
    (pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_sub_left h₀ y) _)) (by positivity)

theorem high_le (i : Bool) (y : ℝ) (hy : 47 ≤ y) :
    (highWindow i).density y ≤ (lowWindow i).density y ∧
    (lowWindow i).upper y ≤ (highWindow i).upper y := by
  obtain ⟨_,_,_,ha,hb,_,hd⟩ := rates_ok i
  change _ ≤ lowerDensity (rates i) y ∧ upperMean (rates i) y ≤ (rates i).G
  rw [lowerDensity,min_eq_left (gaussian_order ha (hb.trans hy)),upperMean,
    if_neg (show ¬ y < 44.59 by linarith only [hy])]
  constructor
  · apply le_add_of_nonneg_right
    unfold nearDensity
    split
    · exact mul_nonneg (by norm_num) (phi_pos _ _).le
    exact le_rfl
  split
  · exact hd
  exact le_rfl
end Wits.Gaussian.V14.RayProof
end
end
end
