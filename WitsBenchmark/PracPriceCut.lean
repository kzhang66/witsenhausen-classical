/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracCellPair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import WitsBenchmark.PracTaylor
public import Wits.ResolutionMills









public import WitsBenchmark.PracSides
public import WitsBenchmark.PracStationary
public import WitsBenchmark.PracBridge_M






public import WitsBenchmark.PracTangent




/- Source module: PracColumn -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem quotient_meas (d q : ℝ) : Measurable (quotient d q) := by
  have hl := ladder_meas
  unfold quotient penalty likelihood
  fun_prop

theorem part_meas (d q : ℝ) : Measurable (part d q) :=
  (quotient_meas d q).mul (measurable_gaussianPDFReal ..)

theorem part_nn (hp : 0 < penalty d q z) : 0 ≤ part d q z :=
  mul_nonneg (div_nonneg (sq_nonneg _) hp.le) (gaussianPDFReal_nonneg ..)

theorem paired_meas (d q : ℝ) : Measurable (paired d q) :=
  (part_meas d q).add ((part_meas d q).comp measurable_id.neg)

structure Column (d q x y c : ℝ) : Prop where
  pos : ∀ z ∈ Ico x y, 0 < penalty d q z ∧ 0 < penalty d q (-z)
  int : IntegrableOn (paired d q) (Ico x y)
  cap : (∫ z in Ico x y, paired d q z) ≤ c

theorem column_of (hx : x ≤ y) (he : ∀ z ∈ Ico x y,
    0 < penalty d q z ∧ 0 < penalty d q (-z) ∧ paired d q z ≤ c) :
    Column d q x y ((y-x)*c) := by
  have hi : IntegrableOn (fun _ => c) (Ico x y) volume := integrableOn_const (ne_of_lt (measure_Ico_lt_top))
  have hf : IntegrableOn (paired d q) (Ico x y) := by
    apply hi.mono' (paired_meas d q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    obtain ⟨h1,h2,h3⟩ := he z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ paired d q z from add_nonneg (part_nn h1) (part_nn h2))]
    exact h3
  refine ⟨fun z hz => ⟨(he z hz).1,(he z hz).2.1⟩,hf,?_⟩
  refine le_trans (setIntegral_mono_on hf hi measurableSet_Ico (fun z hz => (he z hz).2.2)) ?_
  rw [setIntegral_const,Real.volume_real_Ico_of_le hx,smul_eq_mul]

theorem Column.join (hx : x ≤ y) (hy : y ≤ z) (h1 : Column d q x y a) (h2 : Column d q y z b) :
    Column d q x z (a+b) := by
  have hd : Disjoint (Ico x y) (Ico y z) :=
    disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hv.1) hu.2
  constructor
  · rw [← Ico_union_Ico_eq_Ico hx hy]
    exact fun z hz => hz.elim (h1.pos z) (h2.pos z)
  · rw [← Ico_union_Ico_eq_Ico hx hy]
    exact h1.int.union h2.int
  rw [← Ico_union_Ico_eq_Ico hx hy,setIntegral_union hd measurableSet_Ico h1.int h2.int]
  exact add_le_add h1.cap h2.cap

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracRemainder -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem slope_exp (x : ℝ) : (1-x)*exp x ≤ 1 := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith

theorem bound_neg (hx : 0 ≤ x) : x-2+(x+2)*exp (-x) ≥ 0 := by
  let f := fun y : ℝ => (y-2)*exp y+(y+2)
  have h (t : ℝ) : HasDerivAt f (1-(1-t)*exp t) t := by
    unfold f
    convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      ((hasDerivAt_id' t).add_const 2)) using 1
    ring
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv];exact sub_nonneg.mpr (slope_exp t))
  have he := hm hx
  simp [f] at he
  apply le_of_mul_le_mul_right _ (Real.exp_pos x)
  rw [zero_mul,add_mul,mul_assoc (x+2),← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [he]

theorem G_floor (x : ℝ) : 1 ≤ (2+|x|)*G x := by
  rcases le_or_gt 0 x with hx|hx
  · have hg := G_mono hx
    rw [G_base] at hg
    nlinarith [abs_nonneg x]
  have h := bound_neg (neg_nonneg.mpr hx.le)
  rw [neg_neg] at h
  rw [abs_of_neg hx]
  apply le_of_mul_le_mul_left _ (sq_pos_of_neg hx)
  linarith only [h,congrArg (fun y : ℝ => (2-x)*y) (G_eq x)]

theorem neg_square (hx : x ≤ 0) : (exp x-1)^2 ≤ 2*(exp x-1-x) := by
  let f := fun t : ℝ => (exp t-1)^2-2*(exp t-1-t)
  have h (t : ℝ) : HasDerivAt f (2*(exp t-1)^2) t := by
    unfold f
    convert ((((Real.hasDerivAt_exp t).sub_const 1).pow 2).sub
      ((((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).const_mul 2)) using 1
    ring
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv];positivity)
  have he := hm hx
  simpa [f,sub_nonpos] using he

theorem pos_square (hx : 0 ≤ x) : (exp x-1)^2 ≤ 2*exp x*(exp x-1-x) := by
  have ht := mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr hx) (Real.exp_pos x).le
  rw [Real.sinh_eq,div_mul_eq_mul_div,sub_mul,← Real.exp_add (-x),neg_add_cancel,Real.exp_zero] at ht
  linarith only [ht]

theorem square_both (x : ℝ) : (exp x-1)^2 ≤ 2*(1+exp x)*(exp x-1-x) := by
  have h : 0 ≤ exp x-1-x := by linarith [Real.add_one_le_exp x]
  rcases le_total 0 x with hx|hx
  · linarith only [pos_square hx,h]
  linarith only [neg_square hx,mul_nonneg (Real.exp_pos x).le h]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracBeyond -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

open TableBound

theorem outer_den (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hz : 6 ≤ |z|) :
    0 < penalty d q z ∧ quotient d q z ≤ 30*(1+likelihood d z) := by
  let x := z-d/2
  have hx : 5.5 ≤ |x| := by
    have h1 := abs_add_le x (d/2)
    rw [abs_of_pos (by positivity : 0 < d/2),show x+d/2=z by unfold x;ring] at h1
    linarith
  have h2 : 4*(2+|d*x|) ≤ x^2 := by
    rw [abs_mul,abs_of_pos hd]
    nlinarith [sq_abs x,mul_le_of_le_one_left (abs_nonneg x) hb,sq_nonneg (|x|-5.5)]
  have hg := mul_le_mul_of_nonneg_right h2 (G_nn (d*x))
  have hx4 : 4 ≤ x^2*G (d*x) := by linarith only [G_floor (d*x),hg]
  have he := G_eq (d*x)
  rw [mul_pow] at he
  have hm : 4*d^2 ≤ exp (d*x)-1-d*x := by
    linarith only [he,mul_le_mul_of_nonneg_left hx4 (sq_nonneg d)]
  have hv : likelihood d z = exp (d*x) := by unfold likelihood x;ring_nf
  have hw : ladder z = 1 := by unfold ladder;split_ifs <;> linarith
  have ht : exp (d*x)-1-d*x ≤ 15*penalty d q z := by
    rw [penalty,hw,hv]
    have hj : d*x=d*z-d^2/2 := by unfold x;ring
    have hu := mul_le_mul_of_nonneg_right hq (sq_nonneg d)
    linear_combination 14*hm + 15*hu + (1/2)*sq_nonneg d - 15*hj
  have hp : 0 < penalty d q z := by linarith only [hm,ht,sq_pos_of_pos hd]
  refine ⟨hp,?_⟩
  rw [quotient,div_le_iff₀ hp,hv]
  linarith only [square_both (d*x),mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1+exp (d*x) by positivity)]

theorem tail_point (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hz : 6 ≤ z) :
    0 < penalty d q z ∧ 0 < penalty d q (-z) ∧
    paired d q z ≤ 30*(2*bell z+gaussianPDFReal d 1 z+gaussianPDFReal (-d) 1 z) := by
  have h1 : 6 ≤ |z| := hz.trans (le_abs_self _)
  obtain ⟨hp,hu⟩ := outer_den hd hb hq h1
  obtain ⟨hn,hv⟩ := outer_den hd hb hq (show 6 ≤ |-z| by rwa [abs_neg])
  have h0 : 0 ≤ bell z := gaussianPDFReal_nonneg ..
  have he : likelihood d (-z)=likelihood (-d) z := by unfold likelihood;ring_nf
  rw [he] at hv
  refine ⟨hp,hn,?_⟩
  rw [paired,part,part,bell_neg,← tilt_pdf,← tilt_pdf]
  linarith only [mul_le_mul_of_nonneg_right hu h0,mul_le_mul_of_nonneg_right hv h0]

theorem tail_cap5 (hy : 5 ≤ y) : TableBound.Q y ≤ 0.000002 := by
  refine le_trans (Resolution.tail_half (by linarith)) ?_
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  have ht := Real.exp_le_exp.mpr (show (12:ℕ)*(1:ℝ)+1/2 ≤ y^2/2 by norm_num;nlinarith)
  rw [Real.exp_add,Real.exp_nat_mul] at ht
  have hu : (2.718:ℝ)^12*1.625 ≤ exp 1^12*exp (1/2) := by
    apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12)
      _ (by norm_num) (by positivity)
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1/2) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith
  linarith only [hu,ht]

theorem tail_cap6 : TableBound.Q 6 ≤ 0.00000002 := by
  refine le_trans (Resolution.tail_half (by norm_num)) ?_
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 18
  rw [← Real.exp_nat_mul,show (18:ℕ)*(1:ℝ) = 6^2/2 by norm_num] at ht
  linarith only [ht]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracTailSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

open TableBound

theorem tail_sum (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) :
    IntegrableOn (paired d q) (Ici 6) ∧ (∫ z in Ici 6, paired d q z) ≤ 0.00014 := by
  have h1 := Resolution.tail_integral 6 0
  have h2 := Resolution.tail_integral 6 d
  have h3 := Resolution.tail_integral 6 (-d)
  let f := fun z => 30*(2*bell z+gaussianPDFReal d 1 z+gaussianPDFReal (-d) 1 z)
  have hi : IntegrableOn f (Ici 6) := (((h1.1.const_mul 2).add h2.1).add h3.1).const_mul 30
  have hf : IntegrableOn (paired d q) (Ici 6) := by
    apply hi.mono' (paired_meas d q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    obtain ⟨hp,hn,hu⟩ := tail_point hd hb hq (mem_Ici.mp hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ paired d q z from
      add_nonneg (part_nn hp) (part_nn hn))]
    exact hu
  refine ⟨hf,le_trans (setIntegral_mono_on hf hi measurableSet_Ici
    (fun z hz => (tail_point hd hb hq (mem_Ici.mp hz)).2.2)) ?_⟩
  unfold f bell
  erw [integral_const_mul,integral_add ((h1.1.const_mul 2).add h2.1) h3.1,
    integral_add (h1.1.const_mul 2) h2.1,integral_const_mul,h1.2,h2.2,h3.2,sub_zero]
  linarith only [tail_cap6,tail_cap5 (by linarith : 5 ≤ 6-d),tail_cap5 (by linarith : 5 ≤ 6- -d)]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracRejoin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem join_line (hp : ∀ z : ℝ, 0 < penalty d q z)
    (hi : IntegrableOn (paired d q) (Ici 0)) :
    Integrable (quotient d q) noise ∧
    (∫ z, quotient d q z ∂noise) = ∫ z in Ici 0, paired d q z := by
  have hm := part_meas d q
  have h1 : IntegrableOn (part d q) (Ici 0) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (part_nn (hp z))]
    exact le_add_of_nonneg_right (part_nn (hp _))
  have h2 : IntegrableOn (fun z => part d q (-z)) (Ici 0) := by
    apply hi.mono' (hm.comp measurable_id.neg).aestronglyMeasurable
    filter_upwards with z
    change ‖part d q (-z)‖ ≤ paired d q z
    rw [Real.norm_eq_abs,abs_of_nonneg (part_nn (hp _))]
    exact le_add_of_nonneg_left (part_nn (hp _))
  have he : (fun z => (Ici (0:ℝ)).indicator (fun x => part d q (-x)) (-z)) =
      (Iic 0).indicator (part d q) := by
    ext z
    simp [indicator]
  have h3 : IntegrableOn (part d q) (Iic 0) := by
    rw [← integrable_indicator_iff measurableSet_Iic,← he]
    have hm' : Measurable (fun z => part d q (-z)) := hm.comp measurable_id.neg
    apply (integrable_map_measure (hm'.indicator measurableSet_Ici).aestronglyMeasurable
      measurable_neg.aemeasurable).mp
    rw [(Measure.measurePreserving_neg volume).map_eq]
    exact h2.integrable_indicator measurableSet_Ici
  have h4 : IntegrableOn (part d q) (Ioi 0) := h1.mono_set Ioi_subset_Ici_self
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2]
  change Integrable (part d q) ∧ (∫ z, part d q z) = _
  refine ⟨integrableOn_univ.mp (by simpa using h3.union h4),?_⟩
  have hj : (∫ z in Ici 0, part d q (-z)) = ∫ z in Iic 0, part d q z := by
    rw [← integral_indicator measurableSet_Iic,← he,integral_neg_eq_self _ volume,integral_indicator measurableSet_Ici]
  unfold paired
  rw [integral_add h1 h2,hj,integral_Ici_eq_integral_Ioi,add_comm,
    ← setIntegral_union (disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy))
      measurableSet_Ioi h3 h4]
  simp

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracRows -/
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

def scalar (d W : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ (∀ z, 0 < penalty d q z) ∧ Integrable (quotient d q) noise ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 3.45/d →
      0.08*t-0.04-(0.04-0.038425-0.003*W)*t^2-0.000004*d^2*t^4 ≤ cq d q+q*W

theorem tilt_of_scalar (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) a=0) (hs : scalar |u-a| (balance h a)) :
    TiltCertificate h a u := by
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, |e| = 1 ∧ a+e*|u-a|=u := by
    rcases le_total a u with h|h
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg (sub_nonneg.mpr h)];ring⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring⟩
  obtain ⟨q,_,hp,hi,hq⟩ := hs
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg he a
  have hh := tilt_lower hv hb' hg' (turn_score hc hb hg he ha) hp hi
  rw [turn_balance hc he,turn_risk hc he,he'] at hh
  exact ⟨_,q,hh,hq⟩

theorem actual_rows (ht : T ∈ p.canonical)
    (hs : ∀ d W : ℝ, 0 < d → d < 0.96 → 0 ≤ W → W ≤ 0.16 → scalar d W) (a : ℝ)
    (ha : Center (R (p.fit T)) a) (ha' : R (p.fit T) a < 0.16) :
    let h := p.fit T
    (∀ u x, u ∈ basin (R h) a ∨ 0.35 ≤ R h u ∧ |u-a| ≤ 4 →
      target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2) ∧
    (rightPart h a < 0.0145 → ∀ u ∈ Icc (a+4) (a+5.2), 0.45 ≤ R h u) ∧
    (leftPart h a < 0.0145 → ∀ u ∈ Icc (a-5.2) (a-4), 0.45 ≤ R h u) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  refine ⟨fun u x hu => all_rows_of_tilt hc hm hb hg ha ha' ?_ hu x,guard hc hb hg a⟩
  intro z _ h0 h1
  have hh := accounted hc hb hg a
  exact tilt_of_scalar hc hb hg ha.2 (hs _ _ h0 h1 hh.1 (hh.2.1.trans ha'.le))

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracJoinedSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem whole (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hc : Column d q 0 6 c) :
    (∀ z, 0 < penalty d q z) ∧ Integrable (quotient d q) noise ∧
    1-c-0.00014 ≤ cq d q := by
  have hp (z : ℝ) : 0 < penalty d q z := by
    rcases lt_or_ge |z| 6 with h|h
    · have he := hc.pos _ (show |z| ∈ Ico (0:ℝ) 6 from ⟨abs_nonneg _,h⟩)
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz] at he;exact he.1
      rw [abs_of_nonpos hz,neg_neg] at he;exact he.2
    exact (outer_den hd hb hq h).1
  obtain ⟨hi,he⟩ := tail_sum hd hb hq
  have hu := hc.int.union hi
  rw [Ico_union_Ici_eq_Ici (by norm_num : (0:ℝ)≤6)] at hu
  obtain ⟨hi',he'⟩ := join_line hp hu
  refine ⟨hp,hi',?_⟩
  have hd' : Disjoint (Ico (0:ℝ) 6) (Ici 6) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ici.mp h2) h1.2
  rw [cq,he',← Ico_union_Ici_eq_Ici (by norm_num : (0:ℝ)≤6),
    setIntegral_union hd' measurableSet_Ici hc.int hi]
  linarith only [he,hc.cap]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem columns {a b q h n : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hn : n*h ≤ 720000) (hc : sum a b q h n < scale*mesh) :
    Column d ((q:ℝ)/100) 0 (((n*h:ℕ):ℝ)/mesh)
      ((h:ℝ)/mesh*((sum a b q h n:ℝ)/scale)) := by
  induction n with
  | zero =>
    simp only [sum,Nat.zero_mul,Nat.cast_zero,zero_div,mul_zero]
    constructor <;> simp
  | succ i ih =>
    have hj := Nat.mul_le_mul_right h (Nat.le_succ i)
    have hv : sum a b q h i < scale*mesh := by rw [sum] at hc;omega
    have hr := ih (hj.trans hn) hv
    have hl : plus a b q (i*h) ((i+1)*h)+minus a b q (i*h) ((i+1)*h) < scale*mesh := by
      rw [sum] at hc;omega
    have hy : ((i*h:ℕ):ℝ)/mesh ≤ (((i+1)*h:ℕ):ℝ)/mesh :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) mesh_pos.le
    have hu := column_of hy (fun z hz =>
      two_charges hd ha hb hb' hh hz.1 hz.2 hn rfl rfl hl)
    convert Column.join (div_nonneg (Nat.cast_nonneg _) mesh_pos.le) hy hr hu using 1
    rw [sum]
    push_cast
    ring

theorem coverage {a b q h n m : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hn : n*h = 720000) (hm : m < 10000000)
    (hc : checkGrid a b q h n m = true) :
    Column d ((q:ℝ)/100) 0 6 ((m:ℝ)/10000000) := by
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro hu;rw [hu,mul_zero] at hn;omega)
  have ht := of_decide_eq_true hc
  have hu : sum a b q h n < scale*mesh := by
    have h1 := (Nat.le_mul_of_pos_right (sum a b q h n) hp).trans ht
    norm_num [mesh,scale] at h1 ⊢
    omega
  have he := columns hd ha hb hb' hh hn.le hu
  rw [hn] at he
  have hj : ((720000:ℕ):ℝ)/mesh=6 := by norm_num [mesh]
  rw [hj] at he
  refine ⟨he.pos,he.int,he.cap.trans ?_⟩
  have hk : (sum a b q h n:ℝ)*h ≤ (m:ℝ)*120000*1000 := by
    exact_mod_cast (show sum a b q h n*h ≤ m*120000*1000 from ht)
  norm_num [mesh,scale]
  linarith only [hk]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracPriceCut -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem checked_price {a q m w y z : ℕ} (hw : w ≤ 1600)
    (hc : tangentCheck a q m w y z)
    (hd : 0 < d) (ha : (a:ℝ)/mesh ≤ d)
    (ht : 0 ≤ t) (hu : t ≤ 3.45/d) :
    price d (w/10000) t ≤ 1-(m:ℝ)/10000000-0.00014+((q:ℝ)/100)*(w/10000) := by
  obtain ⟨hlin,hbudget⟩ := hc
  have h1 : (w:ℝ)/10000 ≤ 0.16 := by
    have h : (w:ℝ) ≤ 1600 := by exact_mod_cast hw
    linarith
  have h2 : (positive a w y:ℝ)*factor*t ≤ (positive a w y:ℝ)*z := by
    rcases hlin with h|h
    · rw [h,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    have hp : 0 < a := Nat.pos_of_ne_zero (by intro he;rw [he] at h;norm_num [mesh,factor] at h)
    have hp' : 0 < (a:ℝ) := by exact_mod_cast hp
    have he : (345:ℝ)*mesh*factor ≤ 100*a*z := by exact_mod_cast h
    rw [le_div_iff₀ hd] at hu
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ hp'
    have hq := (mul_le_mul_of_nonneg_left ha ht).trans hu
    norm_num [mesh,factor] at he hq ⊢
    linarith only [he,hq]
  have hs := (mul_le_mul_of_nonneg_right (slope_cast a w y hw) ht).trans h2
  have h3 : (initial a w y:ℝ)+positive a w y*z+(m:ℝ)*mesh^2*factor^4 ≤
      (10398600+10*(q:ℝ)*w)*mesh^2*factor^4 := by exact_mod_cast hbudget
  rw [intercept_cast _ _ _ hw] at h3
  refine le_trans (tangent h1 (div_nonneg (Nat.cast_nonneg _) mesh_pos.le) ha
    ((y:ℝ)/factor) t) ?_
  apply le_of_mul_le_mul_left _ denR_pos
  unfold denR at *
  linarith only [hs,h3]

def Window (a b l u : ℕ) : Prop :=
  ∀ d w : ℝ, 0 < d → (a:ℝ)/mesh ≤ d → d ≤ (b:ℝ)/mesh →
    (l:ℝ)/10000 ≤ w → w ≤ (u:ℝ)/10000 → scalar d w

theorem check_window {a b q h n m l u : ℕ} (y z y' z' : ℕ)
    (hc : checkGrid a b q h n m = true)
    (ht : b ≤ 115200 ∧ h ∣ 6000 ∧ n*h = 720000 ∧ m < 10000000 ∧ q ≤ 320 ∧
      l ≤ 1600 ∧ u ≤ 1600 ∧ tangentCheck a q m l y z ∧ tangentCheck a q m u y' z') :
    Window a b l u := by
  obtain ⟨hb,hh,hn,hm,hq,hl,hu,h1,h2⟩ := ht
  intro d w hd ha he hw hw'
  have hj := coverage hd ha he hb hh hn hm hc
  have h3 : d ≤ 1 := by
    have h : (b:ℝ) ≤ 115200 := by exact_mod_cast hb
    norm_num [mesh] at he;linarith
  have h4 : (q:ℝ)/100 ≤ 3.2 := by
    have h : (q:ℝ) ≤ 320 := by exact_mod_cast hq
    linarith
  obtain ⟨hp,hi,hk⟩ := whole hd h3 h4 hj
  refine ⟨(q:ℝ)/100,by positivity,hp,hi,?_⟩
  intro t ht ht'
  exact (endpoints hw hw' (checked_price hl h1 hd ha ht ht')
    (checked_price hu h2 hd ha ht ht')).trans (add_le_add hk (le_refl _))

theorem Window.risk {a b l m u : ℕ} (h1 : Window a b l m) (h2 : Window a b m u) :
    Window a b l u := by
  intro d w hd ha hb hl hu
  rcases le_total w ((m:ℝ)/10000) with h|h
  · exact h1 d w hd ha hb hl h
  exact h2 d w hd ha hb h hu

theorem Window.distance {a b c l u : ℕ} (h1 : Window a b l u) (h2 : Window b c l u) :
    Window a c l u := by
  intro d w hd ha hc hl hu
  rcases le_total d ((b:ℝ)/mesh) with h|h
  · exact h1 d w hd ha h hl hu
  exact h2 d w hd h hc hl hu

end Wits.Gaussian.Local.Low.GridBound
end
end
