/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoArithmetic_M

public import WitsBenchmark.V14GeoConvex_M
public import WitsBenchmark.V14GeoEnvelope


/- Source module: V14GeoPosterior -/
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

theorem weighted_signal (ht : T ∈ p.canonical) (r v : ℝ) :
    Integrable (fun x => T x * piece T r v x) p.source := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hi : Integrable (fun x => T x * W v (T x)) p.source :=
    (Mint _ v).comp_measurable ht.1.sig
  convert (hi.const_mul unitFactor).indicator measurableSet_Iic (s:=Iic r) using 1
  funext x
  by_cases hx : x ∈ Iic r
  · simp only [piece,indicator_of_mem hx,φ,normalize]
    ring
  simp [piece,hx]

theorem retained_first (ht : T ∈ p.canonical) (r v : ℝ) :
    Packet.P p.source (Iic r) T v * Packet.H p.source (Iic r) T v =
    (∫ x, T x*piece T r v x ∂p.source)/tail p r := by
  obtain ⟨ha,hb⟩ := source_halves p r
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hz := Zpos (kept p.source (Iic r) T) v
  have he : Packet.P p.source (Iic r) T v * Packet.H p.source (Iic r) T v =
      mass p.source (Iic r)*unitFactor*M (kept p.source (Iic r) T) v := by
    unfold Packet.P Packet.H post
    rw [density_eq]
    field_simp [hz.ne']
    skip
  have hm : Continuous (fun x => x*W v x) := by unfold W;fun_prop
  have hi : (fun x => T x*piece T r v x) =
      (Iic r).indicator (fun x => unitFactor*(T x*W v (T x))) := by
    funext x
    by_cases hx : x ∈ Iic r
    · simp only [piece,indicator_of_mem hx,φ,normalize]
      ring
    simp [piece,hx]
  rw [he,M,kept,integral_map ht.1.sig.aemeasurable hm.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    hi,integral_indicator measurableSet_Iic,integral_const_mul,mass,compl_Iic,tail]
  rw [compl_Iic] at hb
  have h1 := ENNReal.toReal_pos ha (measure_ne_top _ _)
  have h2 := ENNReal.toReal_pos hb (measure_ne_top _ _)
  unfold Measure.real
  field_simp [h1.ne',h2.ne']

def fee (T : ℝ → ℝ) (r v c x : ℝ) := (c-T x)^2 * piece T r v x

theorem fee_int (ht : T ∈ p.canonical) (r v c : ℝ) : Integrable (fee T r v c) p.source := by
  have hs : MemLp T 2 p.source := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.1).1
  have hi : Integrable (fun x => (c-T x)^2) p.source :=
    ((memLp_const c).sub hs).integrable_sq
  apply (hi.mul_const unitFactor).mono' (hi.aestronglyMeasurable.mul
    (piece_int ht.1.sig p r v).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (piece_nn T r v x))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases hx : x ∈ Iic r
  · rw [piece,indicator_of_mem hx,φ,normalize]
    exact mul_le_of_le_one_right norm_pos.le (Wle _ _)
  simpa [piece,hx] using norm_pos.le

theorem conditional_jensen (ht : T ∈ p.canonical) (r v c : ℝ) :
    Packet.P p.source (Iic r) T v * (c-Packet.H p.source (Iic r) T v)^2 ≤
      (∫ x, fee T r v c x ∂p.source)/tail p r := by
  let H := Packet.H p.source (Iic r) T v
  let A := c^2-H^2
  let B := 2*(H-c)
  have hi := (piece_int ht.1.sig p r v).const_mul A
  have hj := (weighted_signal ht r v).const_mul B
  have he : (∫ x, A*piece T r v x+B*(T x*piece T r v x) ∂p.source) ≤
      ∫ x, fee T r v c x ∂p.source := by
    apply integral_mono (hi.add hj) (fee_int ht r v c)
    intro x
    rw [Pi.add_apply]
    unfold A B fee
    linarith only [mul_nonneg (sq_nonneg (H-T x)) (piece_nn T r v x)]
  apply le_trans _ (div_le_div_of_nonneg_right he (tpos p _).le)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,add_div,mul_div_assoc,mul_div_assoc,
    ← prefix_integral ht.1.sig,← retained_first ht]
  unfold A B H
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoPoint -/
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
variable {θ A : ℝ}

def lossAt (θ y u : ℝ) := (θ-u)^2 * bell (y-u)

theorem loss_diff (θ z x : ℝ) : HasDerivAt (lossAt θ z)
    ((θ-x)*bell (z-x)*((θ-x)*(z-x)-2)) x := by
  have ht := (hasDerivAt_id' x).const_sub z
  refine HasDerivAt.congr_deriv (by simpa only [] using! (((hasDerivAt_id' x).const_sub θ).fun_pow 2).fun_mul ((bell_diff _).comp x ht)) (Eq.symm ?_)
  simp only [Function.comp_apply]
  ring

theorem loss_mono (ht : 0 ≤ θ) (hy : 0 ≤ y) (hh : 2 ≤ θ*y) :
    MonotoneOn (lossAt θ y) (Iic 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun t _ => (loss_diff θ y t).continuousAt.continuousWithinAt)
    (fun t _ => (loss_diff θ y t).differentiableAt.differentiableWithinAt)
  intro x hx
  have he : x ≤ 0 := (show x ∈ Iic (0:ℝ) from interior_subset hx)
  rw [(loss_diff θ y x).deriv]
  have hθ : θ ≤ θ-x := by linarith
  have hz : y ≤ y-x := by linarith
  exact mul_nonneg (mul_nonneg (ht.trans hθ) (phi_pos 0 _).le)
    (sub_nonneg.mpr (hh.trans (mul_le_mul hθ hz hy (ht.trans hθ))))

theorem price_translation (a z θ u : ℝ) :
    (a+θ-u)^2 * φ u (a+z) = lossAt θ z (u-a) := by
  rw [lossAt,φ,bell,normalize,normalize]
  unfold W
  ring_nf

theorem left_fee (ht : 0.5 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z) (hh : 2 ≤ θ*y)
    (hu : u-a ≤ 0) :
    (a+θ-u)^2*φ u (a+z) ≤ θ^2*bell y := by
  have hs := le_trans hh (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ θ))
  have hm := loss_mono (by linarith : 0 ≤ θ) (by linarith : 0 ≤ z) hs
  rw [price_translation]
  apply le_trans (hm hu (show 0 ∈ Iic (0:ℝ) from le_refl (0:ℝ)) hu)
  rw [lossAt,sub_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (bell_order (by linarith) hz) (sq_nonneg _)

theorem earlier_fee (ht : 0.5 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z) (hh : 2 ≤ θ*y)
    (hu : u-a ≤ -5.59) :
    (a+θ-u)^2*φ u (a+z) ≤ θ^2*(150*bell (y+5.59)) := by
  have hs := le_trans hh (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ θ))
  have hm := loss_mono (by linarith : 0 ≤ θ) (by linarith : 0 ≤ z) hs
  have h1 : u-a ≤ 0 := by linarith
  rw [price_translation]
  apply le_trans (hm h1 (show -5.59 ∈ Iic (0:ℝ) by norm_num) hu)
  rw [lossAt,sub_neg_eq_add,sub_neg_eq_add,← mul_assoc]
  have h2 : (θ+5.59)^2 ≤ θ^2*150 := by nlinarith [sq_nonneg (θ-0.5)]
  exact mul_le_mul h2 (bell_order (by linarith) (by linarith)) (phi_pos 0 _).le (by positivity)

theorem active_fee (ht : 0.5 ≤ θ) (hu : u-a ∈ Icc (0:ℝ) 0.72) :
    (a+θ-u)^2 ≤ θ^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hu.2],by linarith [hu.1]⟩) _

theorem mixed_square (ha : 0 < A) (hb : 0 ≤ B) (v : ℝ) :
    (v*B/(A+B))^2*A+(v-v*B/(A+B))^2*B = v^2*harm A B := by
  have hh : 0 < A+B := by linarith
  rw [harm]
  field_simp
  ring

theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -0.621 ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+0.621)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoCost -/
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
variable {θ A Q : ℝ}

theorem active_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hu : q ≤ 4.2)
    (hθ : 0.5 ≤ θ) (z : ℝ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source) ≤
      θ^2*(∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (fee_int ht _ _ _).integrableOn
    ((piece_int ht.1.sig p _ _).const_mul (θ^2)).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (cutoff_ae p (a+q))] with x hx hn
  by_cases hh : x ∈ Iic (a+q)
  · have hx' : a < x := hx
    have hxr := lt_of_le_of_ne (show x ≤ a+q from hh) hn
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx'.le,hxr⟩
    have hs := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    exact mul_le_mul_of_nonneg_right (active_fee hθ ⟨h1,h2.trans hs.1.2⟩) (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem active_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2 * ∑ i ∈ Finset.range 42, slab p A Q y i := by
  have hi := piece_int ht.1.sig p (a+q) (a+z)
  have he := integral_add_compl (s:=Iic a) measurableSet_Iic hi
  have hh := slab_control ht.1.sig hp ha hq hQ hw hy hc
  rw [compl_Iic] at he
  unfold accum at hh
  rw [piece_whole T p (by linarith : a+q ≤ a+Q),← he,add_sub_cancel_left] at hh
  apply le_trans (div_le_div_of_nonneg_right (active_cost ht hw (hq.trans hQ.2) hθ z) (tpos p _).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem old_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic (a+(-4.1)), fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ θ^2*(150*bell (y+5.59)) := by
  have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
  have h1 : p.source.real (Iic (a+(-4.1))) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply le_trans _ (mul_le_of_le_one_left hn h1)
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Iic
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact earlier_fee hθ hc hy hh (hw.remote x hx)
  simpa [fee,piece,h] using hn

theorem recent_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Ioc (a+(-4.1)) a, fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ p.source.real (Ioc (a+(-4.1)) a)*(θ^2*bell y) := by
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Ioc
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact left_fee hθ hc hy hh (hw.prior x hx.2)
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  simpa [fee,piece,h] using hn

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoSharp -/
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
variable {θ A Q : ℝ}

theorem past_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : 0 ≤ Q) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2*(150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4.1) 0*bell y) := by
  have hd : Disjoint (Iic (a+(-4.1))) (Ioc (a+(-4.1)) a) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx hy.1)
  have hu : Iic a = Iic (a+(-4.1)) ∪ Ioc (a+(-4.1)) a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x (a+(-4.1)) with hx|hx
      · exact Or.inl hx
      exact Or.inr ⟨hx,h⟩
    rintro (h|⟨_,h⟩) <;> linarith
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [hu,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,add_div,mul_add]
  apply add_le_add
  · have hs : tail p (A+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
    have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (old_cost ht hw hy hc hθ hh) (tpos p _).le).trans
      (div_le_div_of_nonneg_left hn (tpos p _) hs)
  have hb := block_mono (L:=-4.1) hp ha hq hQ
  rw [add_zero,add_zero] at hb
  have hp' := div_le_div_of_nonneg_right (recent_cost ht hw hy hc hθ hh) (tpos p (a+q)).le
  rw [weight_eq p A Q (by norm_num : (-4.1:ℝ) ≤ 0),add_zero]
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  refine hp'.trans ?_
  convert mul_le_mul_of_nonneg_right hb hn using 1 <;> ring

theorem retained_cost (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    Packet.P p.source (Iic (a+q)) T (a+z) *
      (a+θ-Packet.H p.source (Iic (a+q)) T (a+z))^2 ≤ θ^2*envelope p A Q y := by
  apply le_trans (conditional_jensen ht _ _ _)
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,add_div,envelope_sum,mul_add]
  exact add_le_add (past_total ht hp ha hq hQ.1 hw hy hc hθ hh)
    (active_total ht hp ha hq hQ hw hy hc hθ)

theorem sharp_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : 0 < A) (hb : q ≤ B) (hθ : θ = v*B/(A+B))
    (hh : P*(a+θ-H)^2 ≤ θ^2*A) :
    harm P q*(a+v-H)^2 ≤ v^2 * harm A B := by
  have h1 := Packet.square P q H (a+v) (a+θ) hp hq.le
  have h2 := mul_nonneg (add_pos hp hq).le (sq_nonneg (a+θ-mean P q H (a+v)))
  have h3 := mul_le_mul_of_nonneg_right hb (sq_nonneg (v-θ))
  have h4 : θ^2*A+(v-θ)^2*B = v^2*harm A B := by rw [hθ,mixed_square ha (hq.le.trans hb)]
  linarith only [h1,h2,h3,h4,hh]

end Wits.Gaussian.V14.Geo
end
end
