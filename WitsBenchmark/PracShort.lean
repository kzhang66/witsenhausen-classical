/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracDet_M
public import WitsBenchmark.PracTilt




public import WitsBenchmark.PracCos

public import WitsBenchmark.PracCost_M



public import WitsBenchmark.PracBridge_M

/- Source module: PracShape -/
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

theorem trend_pos (x : ℝ) : 0 < exp x+trend x := by
  unfold trend
  by_cases h : x ≤ 0
  · linarith [Real.exp_pos x]
  linarith [Real.add_one_le_exp x]

theorem major_exp (x : ℝ) :
    (trend x+0.62)^2 ≤ upperPoly x*(exp x+trend x) := by
  rcases le_total x 5 with h|h
  · have hh := det_nn h
    unfold detP at hh
    apply le_of_mul_le_mul_right _ (den_pos x)
    linarith only [hh,mul_le_mul_of_nonneg_left (pade_bound x) (upper_pos x).le]
  linarith only [far_nn h,mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (upper_pos x).le]

def lambda (d : ℝ) := 0.8+0.62*d^2/2
def margin (d z : ℝ) := upperPoly (d*z-d^2/2)

theorem stationary_square (d z v : ℝ) :
    d^2*(trend (d*z-d^2/2)+2*0.62-margin d z) ≤
    (d-v)^2*likelihood d z + lambda d *v^2 - 0.62*d*(z*v^2-2*v) := by
  let x := d*z-d^2/2
  let H := exp x+trend x
  have hp : 0 < H := trend_pos x
  have he : lambda d-0.62*d*z=trend x := by unfold lambda trend x;ring
  have heq : (d-v)^2*likelihood d z + lambda d*v^2 - 0.62*d*(z*v^2-2*v) =
      H*(d-v)^2-2*d*(trend x+0.62)*(d-v)+d^2*(trend x+2*0.62) := by
    rw [show likelihood d z = exp x from rfl]
    unfold H
    linarith only [congrArg (fun k => k*v^2) he]
  rw [heq]
  apply le_of_mul_le_mul_right _ hp
  have hh : (trend x+0.62)^2 ≤ margin d z*H := major_exp x
  change d^2*(trend x+2*0.62-margin d z)*H ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg d),
    sq_nonneg (H*(d-v)-d*(trend x+0.62))]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracCostPos_M -/
@[expose] public section

/-! ### PracCostPos -/
section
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

def costPoly (x : ℝ) :=
    (5303777487658112066498282633/1280000000000000000000000000000)*x^0 +
    (21696986237921254628398472927/64000000000000000000000000000)*x^1 +
    (-4951952925033305770790674931/12800000000000000000000000000)*x^2 +
    (-26811845192402560801918407/80000000000000000000000000)*x^3 +
    (247071867469953773196889/6400000000000000000000000)*x^4 +
    (-243335430857936412180207/1600000000000000000000000)*x^5 +
    (-142946869032256266140627/320000000000000000000000)*x^6 +
    (-8246503556543287900953/8000000000000000000000)*x^7 +
    (-9265642718048789365953/6400000000000000000000)*x^8 +
    (-78685404724155564247/64000000000000000000)*x^9 +
    (-44590497107850917293/64000000000000000000)*x^10 +
    (-226766106305428833/800000000000000000)*x^11 +
    (-27547586628028207/320000000000000000)*x^12 +
    (-317043904562847/16000000000000000)*x^13 +
    (-2236200760011/640000000000000)*x^14 +
    (-38040037167/80000000000000)*x^15 +
    (-6154998591/128000000000000)*x^16 +
    (-21632193/6400000000000)*x^17 +
    (-218507/1280000000000)*x^18
theorem cost_positive (hx : 0 ≤ x) (hy : x ≤ 0.5) : 0 < costPoly x := by
  have hh (n : ℕ) : x^(n+1) ≤ x*0.5^n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy n) hx
  unfold costPoly
  have h1 := hh 1
  have h2 := hh 2
  have h4 := hh 4
  have h5 := hh 5
  have h6 := hh 6
  have h7 := hh 7
  have h8 := hh 8
  have h9 := hh 9
  have h10 := hh 10
  have h11 := hh 11
  have h12 := hh 12
  have h13 := hh 13
  have h14 := hh 14
  have h15 := hh 15
  have h16 := hh 16
  have h17 := hh 17
  norm_num at *
  linarith [sq_nonneg (x^2)]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracMoment -/
section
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

def expected (d : ℝ) :=
    (11363798767/10000000000)*d^0 +
    (293483073/400000000)*d^2 +
    (-133632427/800000000)*d^4 +
    (568120113/10000000000)*d^6 +
    (-806506717/80000000000)*d^8 +
    (-28405429/64000000000)*d^10 +
    (107514969/320000000000)*d^12 +
    (4219557/256000000000)*d^14 +
    (218507/1280000000000)*d^16

def factor1 (d : ℝ) :=
    (-5904246719/5000000000)*d^1 +
    (5323331/40000000)*d^3 +
    (45837347/10000000000)*d^5 +
    (-112611/6250000)*d^7 +
    (233626973/32000000000)*d^9 +
    (-62189511/80000000000)*d^11 +
    (-74266143/640000000000)*d^13 +
    (-218507/80000000000)*d^15

def factor2 (d : ℝ) :=
    (716415053/5000000000)*d^2 +
    (-7924269/39062500)*d^4 +
    (1481698083/20000000000)*d^6 +
    (-81386243/8000000000)*d^8 +
    (-12924423/16000000000)*d^10 +
    (112670901/320000000000)*d^12 +
    (1529549/80000000000)*d^14

def factor3 (d : ℝ) :=
    (345457857/2500000000)*d^3 +
    (-30954257/625000000)*d^5 +
    (-172821887/20000000000)*d^7 +
    (10940259/2000000000)*d^9 +
    (-77657307/160000000000)*d^11 +
    (-1529549/20000000000)*d^13

def factor4 (d : ℝ) :=
    (7355713/5000000000)*d^4 +
    (95837587/4000000000)*d^6 +
    (-32974593/4000000000)*d^8 +
    (847791/16000000000)*d^10 +
    (1529549/8000000000)*d^12

def factor5 (d : ℝ) :=
    (-23292263/2000000000)*d^5 +
    (25592793/5000000000)*d^7 +
    (5784327/8000000000)*d^9 +
    (-1529549/5000000000)*d^11

def factor6 (d : ℝ) :=
    (-1288983/1250000000)*d^6 +
    (-17506797/20000000000)*d^8 +
    (1529549/5000000000)*d^10

def factor7 (d : ℝ) :=
    (3374999/10000000000)*d^7 +
    (-218507/1250000000)*d^9

def factor8 (d : ℝ) :=
    (218507/5000000000)*d^8


def ZeroMean (v : ℝ → ℝ) := Integrable v noise ∧ (∫ z, v z ∂noise) = 0

theorem ZeroMean.add (hf : ZeroMean f) (hg : ZeroMean h) :
    ZeroMean (fun z => f z+h z) := by
  exact ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

theorem ZeroMean.times (hf : ZeroMean f) (a : ℝ) :
    ZeroMean (fun z => a*f z) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2,mul_zero]⟩

def centeredPower (n : ℕ) (z : ℝ) := z^(n+2)-(n+1:ℝ)*z^n

theorem zero_power (n : ℕ) : ZeroMean (centeredPower n) := by
  refine ⟨(Transfer.noise_int _).sub ((Transfer.noise_int _).const_mul _),?_⟩
  unfold centeredPower
  rw [integral_sub (Transfer.noise_int _) ((Transfer.noise_int _).const_mul _),
    integral_const_mul,Transfer.noise_rec,sub_self]

set_option maxRecDepth 14000 in
theorem margin_moment (d : ℝ) : Integrable (margin d) noise ∧
    (∫ z, margin d z ∂noise) = expected d := by
  have hz : ZeroMean (fun z => z) := Remote.centered_noise
  have he : (fun z => margin d z-expected d) =
      (fun z => factor1 d * z +
        factor2 d * centeredPower 0 z +
        factor3 d * centeredPower 1 z +
        factor4 d * centeredPower 2 z +
        factor5 d * centeredPower 3 z +
        factor6 d * centeredPower 4 z +
        factor7 d * centeredPower 5 z +
        factor8 d * centeredPower 6 z) := by
    funext z
    unfold margin upperPoly expected centeredPower factor1 factor2 factor3 factor4 factor5 factor6 factor7 factor8
    norm_num
    ring
  have hi : ZeroMean (fun z => margin d z-expected d) := by
    rw [he]
    exact ((((((((hz.times (factor1 d)).add ((zero_power 0).times (factor2 d))).add ((zero_power 1).times (factor3 d))).add ((zero_power 2).times (factor4 d))).add ((zero_power 3).times (factor5 d))).add ((zero_power 4).times (factor6 d))).add ((zero_power 5).times (factor7 d))).add ((zero_power 6).times (factor8 d)))
  have hj : Integrable (margin d) noise := by
    have ht := hi.1.add (integrable_const (expected d))
    simpa [Pi.add_def] using ht
  have hh := hi.2
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  exact ⟨hj,sub_eq_zero.mp hh⟩

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracMiddle -/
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

theorem expected_gap (hl : 1.1 ≤ d) (hu : d ≤ 1.6) :
    lambda d*0.16+(0.16+0.04*d*(8.4-d)) <
      d^2*(lambda d+2*0.62-expected d) := by
  have h1 := cost_positive (by linarith : 0 ≤ d-1.1) (by linarith)
  rw [← sub_pos]
  apply lt_of_lt_of_eq h1
  unfold costPoly lambda expected
  ring

theorem middle_integral (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0) (d : ℝ) :
    d^2*(lambda d+2*0.62-expected d) ≤ R h d + lambda d*R h 0 := by
  obtain ⟨hi,hi'⟩ := margin_moment d
  obtain ⟨hj,hj'⟩ := tilt_risk hc hb hg d
  obtain ⟨hk,hk'⟩ := score_integral hc hb hg
  have h0 : Integrable (fun z => (h z)^2) noise ∧ (∫ z, (h z)^2 ∂noise)=R h 0 := by
    have h1 := R_integrable hc hb hg 0
    simpa only [zero_add,zero_sub,neg_sq,R,noise] using And.intro h1 (rfl : R h 0=R h 0)
  have h1 := (integrable_const (μ := noise) (lambda d+2*0.62)).sub
    (Remote.centered_noise.1.const_mul (0.62*d))
  have h2 := hj.add (h0.1.const_mul (lambda d))
  have hh : (∫ z, d^2*((lambda d+2*0.62-0.62*d*z)-margin d z) ∂noise) ≤
      ∫ z, ((d-h z)^2*likelihood d z+lambda d*(h z)^2)-0.62*d*score h z ∂noise := by
    apply integral_mono ((h1.sub hi).const_mul _) (h2.sub (hk.const_mul _))
    intro z
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [show lambda d+2*0.62-0.62*d*z=trend (d*z-d^2/2)+2*0.62 by
      unfold trend lambda;ring]
    exact stationary_square d z (h z)
  erw [integral_const_mul,integral_sub h1 hi,integral_sub (integrable_const _)
    (Remote.centered_noise.1.const_mul _),integral_sub h2 (hk.const_mul _),
    integral_add hj (h0.1.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul,
    hi',hj',hk',ha,h0.2,Remote.centered_noise.2] at hh
  simpa only [mul_zero,sub_zero] using hh

theorem middle_exclusion (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) 0) (ha' : R h 0 < 0.16)
    (hl : 1.1 ≤ d) (hu : d ≤ 1.6) : 0.16+0.04*d*(8.4-d) < R h d := by
  have hh : 0 ≤ lambda d := by unfold lambda;positivity
  linarith only [middle_integral hc hb hg ha.2 d,expected_gap hl hu,
    mul_le_mul_of_nonneg_left ha'.le hh]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFar -/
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

theorem end_guard_one :
    EdgeOK 1.5 2.7 0.62 (0.7+2.7*0.16) 1.4142 2.56 ∧
    EdgeOK 1.5 2.7 0.62 (0.7+2.7*0.16) 1.4142 4 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem end_guard_two :
    EdgeOK 2.5 4 0.58 (0.84+4*0.16) 2 4 ∧
    EdgeOK 2.5 4 0.58 (0.84+4*0.16) 2 10.24 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem far_exclusion (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : R h 0 < 0.16) (hl : 1.6 ≤ d) (hu : d ≤ 3.2) :
    0.16+0.04*d*(8.4-d) < R h d := by
  by_cases hh : d ≤ 2
  · have h1 : 2.56 ≤ (d-0)^2 := by nlinarith
    have h2 : (d-0)^2 ≤ 4 := by nlinarith
    have he := by_edges hc hb hg (by norm_num : (0:ℝ)<2.7) (by norm_num : (0:ℝ)<2*1.5-1)
      (by norm_num : (0:ℝ)≤0.7+2.7*0.16)
      (show 1.4142 ≤ sqrt (2*1.5-1) by apply Real.le_sqrt_of_sq_le;norm_num)
      end_guard_one.1 end_guard_one.2 h1 h2
    linarith only [he,ha,mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 6.4-d)]
  have h1 : 4 ≤ (d-0)^2 := by nlinarith
  have h2 : (d-0)^2 ≤ 10.24 := by nlinarith
  have he := by_edges hc hb hg (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<2*2.5-1)
    (by norm_num : (0:ℝ)≤0.84+4*0.16)
    (show 2 ≤ sqrt (2*2.5-1) by apply Real.le_sqrt_of_sq_le;norm_num)
    end_guard_two.1 end_guard_two.2 h1 h2
  linarith only [he,ha,mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 5.2-d)]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracShort -/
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

theorem short_range_impossible (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (ha' : R h a < 0.16) (he : |e|=1)
    (hl : 1.1 ≤ d) (hu : d ≤ 3.2) :
    0.16+0.04*d*(8.4-d) < R h (a+e*d) := by
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg he a
  have hh : R (turn h a e) 0 < 0.16 := by rw [turn_risk hc he,mul_zero,add_zero];exact ha'
  have hz : Center (R (turn h a e)) 0 :=
    ⟨hh.trans (by norm_num),turn_score hc hb hg he ha.2⟩
  rw [← turn_risk hc he]
  rcases le_total d 1.6 with h1|h1
  · exact middle_exclusion hv hb' hg' hz hh hl h1
  exact far_exclusion hv hb' hg' hh h1 hu

theorem short_general (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (ha' : R h a < 0.16)
    (he : |e|=1) (hd : 0 ≤ d) (hu : d ≤ 3.2)
    (hr : R h (a+e*d) ≤ 0.16+0.04*d*(8.4-d))
    (hg' : d ≤ 1.1 → 0.35 ≤ R h (a+e*d) → e*deriv (R h) (a+e*d) ≤ 0.08*(4.2-d)) :
    a+e*d ∈ basin (R h) a ∧ d < 0.972 := by
  have hl : d < 1.1 :=
    lt_of_not_ge (fun h1 => (not_lt.mpr hr) (short_range_impossible hc hb hg ha ha' he h1 hu))
  have hf := forced hc hm hb hg
  have he' : e^2=1 := by rw [← sq_abs,he,one_pow]
  have hs := hf.turn a he'
  have hh : path (R h) a e 0 < 0.16 := by simpa [path] using ha'
  have hm' : R h (a+e*d) < 0.35 := short_exclusion (f := path (R h) a e) (d := d) hs hh hd hl.le hr (by
    rw [path_deriv hf.diff]
    exact hg' hl.le)
  have hdist : |a+e*d-a| = d := by
    rw [show a+e*d-a = e*d by ring,abs_mul,he,one_mul,abs_of_nonneg hd]
  have hx := hf.close ha.1 hm' (by rw [hdist];linarith [reach_bounds.1])
  exact ⟨hx,hdist ▸ ((hf.radius ha hx).trans reach_bounds.2)⟩

theorem lemma_S3_3 (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (ha' : R (p.fit T) a < 0.16)
    (he : |e|=1) (hd : 0 ≤ d) (hu : d ≤ 3.2)
    (hr : R (p.fit T) (a+e*d) ≤ 0.16+0.04*d*(8.4-d))
    (hg : d ≤ 1.1 → 0.35 ≤ R (p.fit T) (a+e*d) →
      e*deriv (R (p.fit T)) (a+e*d) ≤ 0.08*(4.2-d)) :
    a+e*d ∈ basin (R (p.fit T)) a ∧ d < 0.972 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact short_general (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha ha' he hd hu hr hg

end Wits.Gaussian.Local.Low
end
end
