/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.ResolutionMoment
import WitsBenchmark.V14Names
public import WitsBenchmark.PracPrimitive
public import Wits.ResolutionScale


public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.RemoteReflect



/- Source module: PracTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open TableBound

def piece (v : ℝ → ℝ) (z : ℝ) := w z*(v z)^2-2*t*z*v z

theorem crossing : ∃ b ∈ Icc (1.7:ℝ) 2, w b*meanW=t*b := by
  obtain ⟨h1,h2⟩ := mean_bounds
  let F := fun z => w z*meanW-t*z
  have hc : Continuous F := by unfold F w;fun_prop
  have hl : F 1.7 ≤ 0 := by unfold F w t;linarith
  have hu : 0 ≤ F 2 := by unfold F w t;linarith
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (by norm_num : (1.7:ℝ) ≤ 2)
    hc.continuousOn (show (0:ℝ) ∈ Icc (F 1.7) (F 2) from ⟨hl,hu⟩)
  exact ⟨b,hb,sub_eq_zero.mp he⟩

theorem signed_tail {b : ℝ} (hm : Monotone v) (hb : 1.7 ≤ b) (he : w b*meanW=t*b)
    (hz : c ≤ z) :
    w z*(2*meanW*v b-meanW^2) - (2*t*v b)*z ≤ piece v z := by
  have hp : 0 ≤ meanW*(z+b)/2-1 := by
    unfold c at hz
    linarith only [mul_le_mul mean_bounds.1 (show 2.8 ≤ z+b by linarith) (by norm_num)
      (by linarith [mean_bounds.1])]
  have hq : 0 ≤ (z-b)*(v z-v b) := by
    rcases le_total z b with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))
  have ht : (w z*meanW-t*z)*(v z-v b) ≥ 0 := by
    rw [show w z*meanW-t*z=t*(meanW*(z+b)/2-1)*(z-b) by
      unfold w at he ⊢;linarith only [he],mul_assoc]
    exact mul_nonneg (mul_nonneg tpos.le hp) hq
  unfold piece
  linarith only [ht,mul_nonneg (wpos z).le (sq_nonneg (v z-meanW))]

theorem tail_estimate (hm : Monotone v) (hi : Integrable (piece v) noise) :
    -(t*bell c*meanW) ≤ ∫ z in Ici c, piece v z ∂noise := by
  obtain ⟨b,hb,he⟩ := crossing
  have h₁ : Integrable (fun z : ℝ => z^2-1) noise := (Transfer.noise_int 2).sub (integrable_const _)
  have hw : Integrable w noise := (integrable_const 1).add (h₁.const_mul (t/2))
  have hx : (∫ z in Ici c, w z ∂noise) = denW := by
    unfold w denW
    rw [integral_add (integrable_const _) (h₁.integrableOn.const_mul _),setIntegral_const,
      smul_eq_mul,mul_one,integral_const_mul,Resolution.tail_two,mul_assoc]
    rfl
  have hz := Remote.centered_noise.1
  have h1 := hw.mul_const (2*meanW*v b-meanW^2)
  have h2 := hz.const_mul (2*t*v b)
  refine le_trans ?_ (setIntegral_mono_on (h1.sub h2).integrableOn hi.integrableOn
    measurableSet_Ici (fun _ h => signed_tail hm hb.1 he (mem_Ici.mp h)))
  erw [integral_sub h1.integrableOn h2.integrableOn, integral_mul_const, integral_const_mul,hx,
    moment_tail]
  have h3 : meanW*denW = t*bell c := (div_mul_cancel₀ _ denWpos.ne')
  linarith only [congrArg (fun q : ℝ => q*v b) h3,congrArg (fun q : ℝ => q*meanW) h3]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracInside -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open TableBound
theorem inner_integral :
    (∫ z in Ioo 0 c, envelope z ∂noise) = prim c*bell c := by
  have he (x : ℝ) : HasDerivAt (fun z => prim z*bell z) (envelope x*bell x) x := by
    have hx : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [hx]
    convert (prim_deriv x).mul ((WD x 0).const_mul unitFactor) using 1
    unfold envelope;ring
  have hc : Continuous (fun z => envelope z*bell z) := by
    unfold envelope rate prim
    have hh : Continuous bell := by
      rw [show bell = fun t => unitFactor*W t 0 from funext (normalize 0)]
      unfold W;fun_prop
    fun_prop
  rw [← integral_indicator measurableSet_Ioo,(Resolution.unit_pdf _).2]
  have h0 : prim 0 = 0 := by norm_num [prim]
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := c)
    (fun x _ => he x) (hc.intervalIntegrable _ _)
  rw [h0,zero_mul,sub_zero,intervalIntegral.integral_of_le cpos.le,integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Ioo 0 c <;> simp [h]

theorem interior_estimate (hi : Integrable (piece v) noise) :
    -(t^2*(prim c*bell c)) ≤ ∫ z in Ioo 0 c, piece v z ∂noise := by
  have hc : Continuous envelope := by unfold envelope rate prim;fun_prop
  have hg := (hc.integrableOn_Icc (μ := noise) (a := 0) (b := c)).mono_set Ioo_subset_Icc_self
  rw [← inner_integral,← neg_mul,← integral_const_mul]
  apply setIntegral_mono_on (hg.const_mul _) hi.integrableOn measurableSet_Ioo
  intro z hz
  have hw := wpos z
  have hp := mul_le_mul_of_nonneg_left (prim_bound hz.1.le hz.2.le) (sq_nonneg t)
  apply le_of_mul_le_mul_right _ hw
  unfold piece
  linarith only [hp,sq_nonneg (w z*v z-t*z)]

theorem one_side (hm : Monotone v) (hi : Integrable (piece v) noise) :
    -(t^2*(prim c*bell c)) - t*bell c*meanW ≤ ∫ z in Ioi 0, piece v z ∂noise := by
  have hd : Disjoint (Ioo (0:ℝ) c) (Ici c) :=
    disjoint_left.mpr (fun _ h k => (not_le.mpr h.2) k)
  have he : (Ioo (0:ℝ) c) ∪ Ici c = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioo,mem_Ici,mem_Ioi]
    have := cpos
    constructor
    · rintro (⟨a,_⟩|b) <;> linarith
    intro hz
    exact (lt_or_ge z c).imp (fun h => ⟨hz,h⟩) id
  rw [← he,setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn]
  linarith only [tail_estimate hm hi,interior_estimate hi]

theorem residual_const : (0.35040:ℝ) <
    t + 2 * (-(t^2*(prim c*bell c)) - t*bell c*meanW) := by
  obtain ⟨_,_,h1,h2⟩ := knot
  have h3 : 0 ≤ bell c := by linarith
  have h4 := mul_le_mul prim_value.2 h2 h3 (by norm_num)
  have h5 := mul_le_mul h2 mean_bounds.2 (by linarith [mean_bounds.1]) (by norm_num)
  unfold t
  linarith only [h4,h5]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracODE -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open TableBound Central

theorem reflection {f : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f noise) :
    Integrable (fun x => f (-x)) noise ∧
    (∫ x, f x ∂noise) = (∫ x in Ioi 0, f (-x) ∂noise) + ∫ x in Ioi 0, f x ∂noise := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero
    (measure_singleton y)⟩
  have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mp
    (by rwa [hx]),?_⟩
  have he : (∫ x in Ioi 0, f (-x) ∂noise) = ∫ x in Iic 0, f x ∂noise := by
    rw [integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    have he := Remote.reflect_int 1 (hm.indicator (measurableSet_Iio (a := (0:ℝ))))
    apply Eq.trans _ he
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0 < z <;> simp [h]
  have hd : Disjoint (Iic (0:ℝ)) (Ioi 0) := disjoint_left.mpr (fun x h k => (not_lt_of_ge (show x ≤ 0 from h)) k)
  rw [he,← setIntegral_union hd
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  simp

theorem piece_total (hm : Monotone v) (hc : Continuous v) (hi : Integrable (piece v) noise) :
    0.35040 < t+∫ z, piece v z ∂noise := by
  obtain ⟨hi',he⟩ := reflection (f := piece v) (by unfold piece w;fun_prop) hi
  have hh : (fun z => piece v (-z)) = piece (fun z => -v (-z)) := by
    funext z;unfold piece w;ring
  rw [hh] at hi' he
  have hm' : Monotone (fun z => -v (-z)) := fun _ _ h => neg_le_neg (hm (neg_le_neg h))
  linarith only [he,residual_const,one_side hm hi,one_side hm' hi']

theorem ode (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (a : ℝ) :
    0.35040 < R h a+0.765*deriv (deriv (R h)) a/2 := by
  obtain ⟨hi,he⟩ := second_formula hc hb hg a
  have hj : Integrable (fun z => (a-h (a+z))^2) noise := R_integrable hc hb hg a
  let v := fun z => h (a+z)-a
  have hv : Continuous v := by unfold v;fun_prop
  have hm' : Monotone v := fun _ _ h' => sub_le_sub (hm (add_le_add (le_refl a) h')) (le_refl a)
  have heq : piece v = fun z => ((a-h (a+z))^2+t/2*second h a (a+z))-t := by
    funext z
    unfold piece v w second
    ring
  have hx : Integrable (piece v) noise := by
    rw [heq]
    exact (hj.add (hi.const_mul _)).sub (integrable_const _)
  have ht := piece_total hm' hv hx
  erw [heq,integral_sub (hj.add (hi.const_mul _)) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_add hj (hi.const_mul _),
    integral_const_mul] at ht
  rw [he.deriv]
  change 0.35040 < (∫ z, (a-h (a+z))^2 ∂noise) + 0.765*_ / 2
  unfold t at ht
  linarith only [ht]

theorem actual_ode (ht : T ∈ p.canonical) (a : ℝ) :
    0.35040 < R (p.fit T) a + 0.765*deriv (deriv (R (p.fit T))) a/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact ode (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv a

end Wits.Gaussian.Local.Low
end
end
