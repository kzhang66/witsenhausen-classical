/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.V14SavingNearLimits
public import WitsBenchmark.V14GeoConvex_M
public import WitsBenchmark.V14SavingOuterTiltPrice
public import WitsBenchmark.V14SavingOuterEnvelopeTwo


/- Source module: V14SavingOuterTiltSignal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {L β : ℝ}

theorem incoming_gain (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (hx : x ∈ Ioc r a) :
    a - T x ≤ boundSlope a*(a-x) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hp := Remote.canonical_policy ht
  have hs : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨_,_,_,_,_,_,he,hu,hv,_⟩ := hi.profile
  have hm := hp.opt x
  rw [hk] at hm
  have hu' : inverseBranch (R (p.fit T)) a x=T x := (active_inverse (post_cont _) (post_mono _) hs hp.recv
    ((hu x hx).2 _ hm) hm).1
  rcases hx.2.eq_or_lt with h|h
  · subst x
    rw [←hu',he,sub_self,mul_zero]
  let G := inverseBranch (R (p.fit T)) a
  have hh : Icc x a ⊆ Icc r a := Icc_subset_Icc_left hx.1.le
  have hc : ContinuousOn G (Icc x a) := fun z hz =>
    (hv z (hh hz)).1.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) h hc
    (fun z hz => (hv z (hh (Ioo_subset_Icc_self hz))).1.differentiableAt.hasDerivAt)
  have hb := hd.symm.trans_lt (hv z (hh (Ioo_subset_Icc_self hz))).2.2
  unfold G at hb
  rw [hu',he,div_lt_iff₀ (sub_pos.mpr h)] at hb
  exact hb.le

theorem tangent_point (hy : 1 ≤ y) (hb : 0 < β) (hs : 0 < s)
    (hx : x ≤ a) (ht : a - T x ≤ s*(a-x)) (hu : T x ≤ a) :
    bell (y+β) + (deriv bell (y+β)*s)*(a-x-β/s) ≤ φ (T x) (a+y) := by
  have h₁ := bell_tangent (by linarith : 1 ≤ y+β)
    (by linarith only [hy,mul_nonneg hs.le (sub_nonneg.mpr hx)] : 1 ≤ y+s*(a-x))
  have h₂ : (deriv bell (y+β)*s)*(a-x-β/s) =
      deriv bell (y+β)*(y+s*(a-x)-(y+β)) := by
    field_simp
    ring
  rw [h₂]
  have hr : φ (T x) (a+y) = bell (a+y-T x) := by
    unfold φ bell;rw [normalize,normalize];unfold W;ring_nf
  rw [hr]
  apply h₁.trans
  exact bell_order (by linarith only [hu,hy]) (by linarith only [ht])


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTiltIntegral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {L β : ℝ}

theorem integrated_tangent (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) a)*bell (y+β) ≤
      ∫ x in Ioc (a-L) a, piece T (a+q) (a+y) x ∂p.source := by
  let E := Ioc (a-L) a
  let P := fun x => a-x-β/boundSlope a
  let c := deriv bell (y+β)*boundSlope a
  have hs := (band_data hw).2.2.1
  have hf := frame_from ht hi ho
  have hi' : Integrable (fun x : ℝ => x) p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
      (by norm_num)
  have hP : Integrable P p.source :=
    ((integrable_const a).sub hi').sub (integrable_const _)
  have hc : c ≤ 0 := by
    rw [show c=deriv bell (y+β)*boundSlope a from rfl,(bell_diff _).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hy,(band_data hw).2.1]) (positive_bell _).le) hs.le
  have hh : 0 ≤ ∫ x in E, c*P x ∂p.source := by
    rw [integral_const_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hc (band_integral hp hw)
  rw [mass_const]
  apply (le_add_of_nonneg_right hh).trans
  rw [←integral_add (integrable_const _) (hP.const_mul c).integrableOn]
  apply setIntegral_mono_on ((integrable_const _).add (hP.const_mul c)).integrableOn
    (piece_int ht.1.sig p _ _).integrableOn measurableSet_Ioc
  intro x hx
  rw [piece,indicator_of_mem (show x ∈ Iic (a+q) from by
    exact hx.2.trans (le_add_of_nonneg_right hf.nonneg))]
  exact tangent_point hy (band_data hw).2.1 hs hx.2
    (incoming_gain ht hk hi ⟨by linarith only [hl,hx.1],hx.2⟩) (hf.prior x hx.2)

theorem outward_piece (ht : T ∈ p.canonical)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc a (a+q))*bell (y+β) ≤
      ∫ x in Ioc a (a+q), piece T (a+q) (a+y) x ∂p.source := by
  refine piece_lower ht.1.sig p measurableSet_Ioc (fun _ hx => hx.2) ?_
  intro x hx hx'
  obtain ⟨hl,hu⟩ := (frame_from ht hi ho).live x ⟨hx.1,hx'⟩
  constructor
  · linarith only [hl,(band_data hw).2.1]
  have hh := ho.slab (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  simp only [sideValue,if_neg (show x-a ≠ q by linarith only [hx']),add_sub_cancel] at hh
  linarith only [hy,hh.2.2.1]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTiltPrefix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {L β A Q M : ℝ}

theorem band_prefix (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) (a+q))*bell (y+β) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have h₁ := integrated_tangent ht hp hk hi ho hl hw hy
  have h₂ := outward_piece ht hi ho hw hy
  have hq : a ≤ a+q := by linarith only [ho.lower]
  have ha : a-L ≤ a := sub_le_self _ (band_data hw).1.le
  have he : Ioc (a-L) (a+q) = Ioc (a-L) a ∪ Ioc a (a+q) :=
    (Ioc_union_Ioc_eq_Ioc ha hq).symm
  have hd : Disjoint (Ioc (a-L) a) (Ioc a (a+q)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hj := piece_int ht.1.sig p (a+q) (a+y)
  apply le_trans _ (setIntegral_le_integral (s:=Ioc (a-L) (a+q)) hj
    (.of_forall (piece_nn _ _ _)))
  rw [he,measureReal_union hd measurableSet_Ioc,add_mul,
    setIntegral_union hd measurableSet_Ioc hj.integrableOn hj.integrableOn]
  exact add_le_add h₁ h₂

theorem prior_charge (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y)
    (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) :
    M*bell (y+β) ≤ Packet.P p.source (Iic (a+q)) T (a+y) := by
  have hb := block_mono (L:=-L) hp ha hq hq
  simp only [←sub_eq_add_neg] at hb
  have ht' : Ioc (a-L) (a+Q) ⊆ Ioc (a-L) (a+q) :=
    Ioc_subset_Ioc_right (by linarith)
  have he := span p (show A-L ≤ A+Q by linarith only [hQ,(band_data hw).1])
  have hs : M ≤ p.source.real (Ioc (a-L) (a+q))/tail p (a+q) := by
    apply le_trans _ (hb.trans (div_le_div_of_nonneg_right
      (measureReal_mono ht') (tpos p _).le))
    rw [he,sub_div,div_self (tpos p _).ne']
    exact hm
  rw [prefix_integral ht.1.sig]
  apply (mul_le_mul_of_nonneg_right hs (positive_bell _).le).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (band_prefix ht hp hk hi ho hl hw hy) (tpos p _).le


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterOdds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {D β L A Q M g : ℝ}

def baseOdds (M D z : ℝ) := M*exp (-D*(z+D/2))

theorem odds_identity (M D z : ℝ) :
    baseOdds M D z * φ 0 z = M*bell (z+D) := by
  rw [baseOdds,φ,bell,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,
    mul_mul_mul_comm M,←exp_add]
  ring_nf

theorem odds_estimate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) (hM : 0 < M)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z) :
    baseOdds M (D+β) z ≤ prob p.source (Iic (a+q)) T u z := by
  rw [prob,le_div_iff₀ (phi_pos _ _),odds_identity]
  have hh := prior_charge ht hp hk hi ho hl hw hz ha hq hQ hm
  rw [show a+(u-a+z) = u+z by ring] at hh
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_left
    (bell_order (by linarith only [hz,(band_data hw).2.1]) (by linarith only [hD])) hM.le

theorem trace_bound (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r)
    (hv : 0 < v) (hb : v ≤ prob p.source (Iic r) T u z) (hz : z < 0) :
    barrier (g*v/(1+v)) (-z) ≤ max (u-p.fit T (u+z)) 0 := by
  have hh := (switch_order (Saving.pair ht) ho hgap).1
  have hl := kept_upper (source_halves p r).1 ht.1.sig hh (u+z)
  have hp := hv.trans_le hb
  refine (barrier_mono (by linarith only [hz]) ?_).trans
    ((lemma_E14 (Saving.pair ht) ho hg hgap).1 z hz)
  rw [Trace.F,Trace.U,div_le_div_iff₀ (by positivity) (by positivity)]
  have hn := mul_le_mul_of_nonneg_left
    (show g ≤ u-H p.source (Iic r) T (u+z) by linarith only [hl]) hp.le
  linarith only [mul_le_mul_of_nonneg_left hb hg.le,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+v by positivity)]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14CP62Double -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 35000
set_option Elab.async false
variable {L β A Q M W B a r q y u z D : ℝ} {p : Parameters} {T : ℝ → ℝ}

/-- Apply a common tangent to the incoming and outgoing subintervals.
The mass W may be certified independently of the total M. -/
theorem split_bell (hy : 1 ≤ y) (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B) :
    M*bell (y+B) ≤ M*bell (y+β) + W*(bell y-bell (y+β)) := by
  have h₀ : 1 ≤ y+B := by linarith only [hB,hy]
  have ht := bell_tangent h₀ (show 1 ≤ y+β by linarith only [hb,hy])
  have hn : deriv bell (y+B) ≤ 0 := by
    rw [(bell_diff _).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hB,hy]) (positive_bell _).le
  have hh := mul_le_mul_of_nonpos_right hc hn
  linarith only [hh,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hM),
    mul_le_mul_of_nonneg_left (bell_tangent h₀ hy) hW]

theorem split_prefix (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) (a+q))*bell (y+β) +
      p.source.real (Ioc a (a+q))*(bell y-bell (y+β)) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have h₁ := integrated_tangent ht hp hk hi ho hl hw hy
  have h₂ : p.source.real (Ioc a (a+q))*bell y ≤
      ∫ x in Ioc a (a+q), piece T (a+q) (a+y) x ∂p.source := by
    rw [show bell y=bell (y+0) by rw [add_zero]]
    refine piece_lower ht.1.sig p measurableSet_Ioc (fun _ hx => hx.2) ?_
    intro x hx hx'
    obtain ⟨hl',_⟩ := (frame_from ht hi ho).live x ⟨hx.1,hx'⟩
    have hh := ho.slab (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    simp only [sideValue,if_neg (show x-a ≠ q by linarith only [hx']),add_sub_cancel] at hh
    constructor <;> linarith only [hl',hy,hh.2.2.1]
  have hq : a ≤ a+q := by linarith only [ho.lower]
  have ha : a-L ≤ a := sub_le_self _ (band_data hw).1.le
  have he : Ioc (a-L) (a+q) = Ioc (a-L) a ∪ Ioc a (a+q) :=
    (Ioc_union_Ioc_eq_Ioc ha hq).symm
  have hd : Disjoint (Ioc (a-L) a) (Ioc a (a+q)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hj := piece_int ht.1.sig p (a+q) (a+y)
  apply le_trans _ (setIntegral_le_integral (s:=Ioc (a-L) (a+q)) hj
    (.of_forall (piece_nn _ _ _)))
  rw [he,measureReal_union hd measurableSet_Ioc,
    setIntegral_union hd measurableSet_Ioc hj.integrableOn hj.integrableOn]
  linarith only [h₁,h₂]

theorem prefix_mass (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hl : 0 ≤ L) (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) :
    M ≤ p.source.real (Ioc (a-L) (a+q))/tail p (a+q) := by
  have hb := block_mono (L:=-L) hp ha hq hq
  simp only [←sub_eq_add_neg] at hb
  have ht' : Ioc (a-L) (a+Q) ⊆ Ioc (a-L) (a+q) :=
    Ioc_subset_Ioc_right (by linarith)
  have he := span p (show A-L ≤ A+Q by linarith only [hQ,hl])
  apply le_trans _ (hb.trans (div_le_div_of_nonneg_right (measureReal_mono ht') (tpos p _).le))
  rw [he,sub_div,div_self (tpos p _).ne']
  exact hm

theorem split_charge (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y)
    (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1)
    (hm' : W ≤ tail p (A-0)/tail p (A+Q)-1)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B) :
    M*bell (y+B) ≤ Packet.P p.source (Iic (a+q)) T (a+y) := by
  have h₀ := (band_data hw).2.1
  have h₁ := prefix_mass hp ha hq hQ (band_data hw).1.le hm
  have h₂ := prefix_mass hp ha hq hQ le_rfl hm'
  rw [sub_zero] at h₂
  have h₃ : 0 ≤ bell y-bell (y+β) := sub_nonneg.mpr
    (bell_order (by linarith only [hy]) (by linarith only [h₀]))
  apply (split_bell hy h₀.le hB hW hM hc).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (positive_bell _).le)
    (mul_le_mul_of_nonneg_right h₂ h₃)).trans
  rw [prefix_integral ht.1.sig,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
  exact div_le_div_of_nonneg_right (split_prefix ht hp hk hi ho hl hw hy) (tpos p _).le

theorem split_odds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1)
    (hm' : W ≤ tail p (A-0)/tail p (A+Q)-1)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hM : W ≤ M) (hc : (M-W)*β ≤ M*B)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z) :
    baseOdds M (D+B) z ≤ prob p.source (Iic (a+q)) T u z := by
  rw [prob,le_div_iff₀ (phi_pos _ _),odds_identity]
  have hh := split_charge ht hp hk hi ho hl hw hz ha hq hQ hm hm' hB hW hM hc
  rw [show a+(u-a+z) = u+z by ring] at hh
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_left
    (bell_order (by linarith only [hz,hB]) (by linarith only [hD])) (hW.trans hM)
end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14CP63Moment_M -/
@[expose] public section

/-! ### V14CP63Moment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 13000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {u z r a g K L q β D A Q M : ℝ}

theorem moment_formula (ht : Measurable T) (p : Parameters) (r u z g : ℝ) :
    Trace.U p.source (Iic r) T u z - prob p.source (Iic r) T u z*g =
      (∫ x in Iic r, term u z g (T x) ∂p.source)/tail p r := by
  rw [←left_equation (source_halves p r).1 ht,mass,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,compl_Iic]
  have h₁ : p.source.real (Iic r) ≠ 0 :=
    (ENNReal.toReal_pos (source_halves p r).1 (measure_ne_top _ _)).ne'
  have h₂ := (tpos p r).ne'
  unfold tail Measure.real at *
  field_simp

theorem moment_raw (ht : T ∈ p.canonical) (hprior : ∀ x ≤ a, T x ≤ a)
    (hupper : ∀ x < r, T x ≤ u-g) (ha : a ≤ r)
    (he : K ≤ u-g-a) (L : ℝ) :
    (K / φ 0 z) * (∫ x in Ioc (a-L) a, piece T r (u+z) x ∂p.source) ≤
      ∫ x in Iic r, term u z g (T x) ∂p.source := by
  have hh := (term_formula (μ:=p.source) ht.1.sig u z g).1
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by rw [ae_iff];simp
  have hs : Ioc (a-L) a ⊆ Iic r := fun _ hx => hx.2.trans ha
  rw [←integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hh.integrableOn ?_ (Eventually.of_forall hs))
  · apply setIntegral_mono_on ((piece_int ht.1.sig p r (u+z)).const_mul _).integrableOn
      hh.integrableOn measurableSet_Ioc
    intro x hx
    change K / φ 0 z * piece T r (u+z) x ≤ term u z g (T x)
    rw [piece,indicator_of_mem (hs hx),φ,φ,normalize,normalize,term]
    have h₀ := norm_pos.ne'
    have h₁ := Wpos z 0
    have h₂ : K ≤ u-g-T x := by linarith only [he,hprior x hx.2]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Wpos (u+z) (T x)).le
    calc
      _ = K * W (u+z) (T x) / W z 0 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h₃ h₁.le
  · filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hne
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hupper x (lt_of_le_of_ne hx hne)))
      (Wpos _ _).le) (Wpos _ _).le

theorem incoming_mass (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hl : 0 ≤ L) (hm : M ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q)) :
    M ≤ p.source.real (Ioc (a-L) a)/tail p (a+q) := by
  have hh := block_mono (L:=-L) (U:=0) hp ha hq (hQ.trans hq)
  simp only [←sub_eq_add_neg,add_zero] at hh
  apply le_trans _ hh
  rwa [span p (sub_le_self A hl),sub_div]

/-- A separate price credit for all signals in the incoming source interval. -/
theorem moment_credit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q)) (hM : 0 ≤ M)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z)
    (hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hg : g ≤ u-leftSignal T (a+q)) (he : K ≤ u-g-a) (hK : 0 ≤ K) :
    K * baseOdds M (D+β) z ≤ Trace.U p.source (Iic (a+q)) T u z -
      prob p.source (Iic (a+q)) T u z * g := by
  have hh := integrated_tangent ht hp hk hi ho hl hw hz
  rw [show a+(u-a+z) = u+z by ring] at hh
  have hm' := incoming_mass hp ha hq hQ (band_data hw).1.le hm
  have hh' := moment_raw (z:=z) ht (frame_from ht hi ho).prior
    (switch_order (Saving.pair ht) hopt hg).1 (le_add_of_nonneg_right (hQ.trans hq)) he L
  rw [moment_formula ht.1.sig]
  refine le_trans ?_ (div_le_div_of_nonneg_right hh' (tpos p _).le)
  have h₁ : M*bell (z+(D+β)) ≤
      (∫ x in Ioc (a-L) a, piece T (a+q) (u+z) x ∂p.source)/tail p (a+q) := by
    refine (mul_le_mul_of_nonneg_left
      (bell_order (by linarith only [hz,(band_data hw).2.1])
        (show u-a+z+β ≤ z+(D+β) by linarith only [hD])) hM).trans ?_
    apply (mul_le_mul_of_nonneg_right hm' (positive_bell _).le).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh (tpos p _).le
  rw [←odds_identity] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (phi_pos 0 z)).mpr h₁) hK
  exact h₂.trans_eq (by ring)
end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/-! ### V14CP63Ratio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {A Q L d D z P U v δ : ℝ}

/-- Isolate a part of the lower odds using only the short prior interval.
Both inputs are normalized tail ratios on the original Gaussian law. -/
theorem reserve_mass (h : 11.476 ≤ tail p (A-L)/tail p (A+Q)-1)
    (h' : 1.59 ≤ tail p (A-L)/tail p (A+0)-1) :
    7.5 ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q) := by
  rw [add_zero] at h'
  have h₁ := (le_div_iff₀ (tpos p (A+Q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p A)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (A+Q))]
  linarith only [h₁,h₂,tpos p (A+Q)]

theorem reserve_odds (hD : D ≤ 5.158) (hz : z ≤ 0) :
    baseOdds 11.476 (D+0.084) z / 2 ≤ baseOdds 7.5 (D+0.125) z := by
  let t := -(D+0.084)*(z+(D+0.084)/2)
  let b := -(D+0.125)*(z+(D+0.125)/2)
  have hh : 0.77 ≤ exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hD,hz]
  have h₀ : 0.77*exp t ≤ exp b := by
    rw [Real.exp_sub] at hh
    exact (le_div_iff₀ (exp_pos _)).mp hh
  change 11.476*exp t / 2 ≤ 7.5*exp b
  linarith only [exp_pos t,h₀]

theorem reserve_posterior (hv : 0 ≤ v) (hc : v ≤ 11.476) (hp : v ≤ P)
    (hd : 4.025 ≤ d) (hδ : 0 ≤ δ) (hk : δ ≤ 0.486)
    (h : δ*(v/2) ≤ U-P*(d-δ)) :
    (d-δ/2)*(v/(1+v)) ≤ U/(1+P) := by
  have h₀ : 0 ≤ d-δ-δ*v/2 := by
    linarith only [hd,hk,mul_le_mul_of_nonneg_left hc hδ]
  have hp' := hv.trans hp
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) h₀,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+v)]

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
end
