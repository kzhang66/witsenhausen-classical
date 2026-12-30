/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracAvg


/- Source module: PracBasis_M -/
@[expose] public section

/-! ### PracBasis -/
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

set_option maxRecDepth 11000
theorem avg_poly (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ) :
    Avg (fun z => a0*z^0+a1*z^1+a2*z^2+a3*z^3+a4*z^4+a5*z^5+a6*z^6+a7*z^7+a8*z^8+a9*z^9+a10*z^10+a11*z^11+a12*z^12)
      (a0+a2+3*a4+15*a6+105*a8+945*a10+10395*a12) := by
  have m2 : Avg (fun z => z^2) 1 := by
    refine (avg_base.rec_power).congr (fun _ => rfl) (by norm_num)
  have m3 : Avg (fun z => z^3) 0 := by
    refine (avg_one.rec_power).congr (fun _ => rfl) (by norm_num)
  have m4 : Avg (fun z => z^4) 3 := by
    refine (m2.rec_power).congr (fun _ => rfl) (by norm_num)
  have m5 : Avg (fun z => z^5) 0 := by
    refine (m3.rec_power).congr (fun _ => rfl) (by norm_num)
  have m6 : Avg (fun z => z^6) 15 := by
    refine (m4.rec_power).congr (fun _ => rfl) (by norm_num)
  have m7 : Avg (fun z => z^7) 0 := by
    refine (m5.rec_power).congr (fun _ => rfl) (by norm_num)
  have m8 : Avg (fun z => z^8) 105 := by
    refine (m6.rec_power).congr (fun _ => rfl) (by norm_num)
  have m9 : Avg (fun z => z^9) 0 := by
    refine (m7.rec_power).congr (fun _ => rfl) (by norm_num)
  have m10 : Avg (fun z => z^10) 945 := by
    refine (m8.rec_power).congr (fun _ => rfl) (by norm_num)
  have m11 : Avg (fun z => z^11) 0 := by
    refine (m9.rec_power).congr (fun _ => rfl) (by norm_num)
  have m12 : Avg (fun z => z^12) 10395 := by
    refine (m10.rec_power).congr (fun _ => rfl) (by norm_num)
  have ht := (((((((((((((avg_base.scale a0).plus (avg_one.scale a1)).plus (m2.scale a2)).plus (m3.scale a3)).plus (m4.scale a4)).plus (m5.scale a5)).plus (m6.scale a6)).plus (m7.scale a7)).plus (m8.scale a8)).plus (m9.scale a9)).plus (m10.scale a10)).plus (m11.scale a11)).plus (m12.scale a12))
  exact ht.congr (fun _ => rfl) (by ring)

end Wits.Gaussian.Local.Low
end
end

/-! ### PracResidual -/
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

variable {c w t : ℝ}

def val0 (c p A b C : ℝ) := C+A*p^2-2*b*p-(b-A*p)^2/c
def val1 (c p A b D e F : ℝ) := F+D*p^2-2*e*p-2*(b-A*p)*(e-D*p)/c
def val2 (c p D e : ℝ) := (e-D*p)^2/c

theorem quadratic_floor (hc : 0 < c) (ha : c ≤ A) (b C w p : ℝ) :
    val0 c p A b C ≤ C+A*w^2-2*b*w := by
  have he : (C+A*w^2-2*b*w)-val0 c p A b C =
      (A-c)*(w-p)^2+(c*(w-p)-(b-A*p))^2/c := by
    unfold val0
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _)) (by positivity)

theorem residual (hc : 0 < c) (ha : c ≤ A+D*t) (b C w p e F : ℝ) :
    val0 c p A b C + val1 c p A b D e F*t-val2 c p D e*t^2 ≤
      C+F*t+(A+D*t)*w^2-2*(b+e*t)*w := by
  refine le_trans (le_of_eq ?_) (quadratic_floor hc ha (b+e*t) (C+F*t) w p)
  unfold val0 val1 val2
  ring

theorem three_terms {f g h : ℝ → ℝ} (hm : Measurable g) (hm' : Measurable h)
    (h₀ : Avg f A) (h₁ : Avg (fun z => g (d+z)) L) (h₂ : Avg (fun z => h (2*d+z)) H) :
    Avg (fun z => f z+g z*likelihood d z-h z*likelihood d z^2) (A+L-exp (d^2)*H) := by
  exact (h₀.plus (Avg.tilt hm h₁)).minus (Avg.twice hm' h₂)

def expo (x : ℝ) := 1+x+x^2/2+x^3/6+x^4*5/96

theorem expo_le (hx : 0 ≤ x) (hu : x ≤ 1) : exp x ≤ expo x := by
  have hh := Real.exp_bound' hx hu (by decide : 0 < 4)
  convert hh using 1
  norm_num [expo,Finset.sum_range_succ,Nat.factorial]

theorem exp_tangent (x : ℝ) : 0.7*(1.35+x) ≤ exp x := by
  have hh : exp 0.35 ≤ 1/0.7 :=
    le_trans (expo_le (by norm_num) (by norm_num)) (by norm_num [expo])
  have h0 := Real.exp_pos x
  have ht := Real.add_one_le_exp (x+0.35)
  rw [Real.exp_add] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hh h0.le]

end Wits.Gaussian.Local.Low
end
end

/-! ### V14AdjacentChanges -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Low

def change (x z H δ : ℝ) := (z^2-1)/2*(δ^2+2*(H-x)*δ)-2*z*δ

theorem avg_second (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (x : ℝ) :
    Avg (fun z => Central.second h x (x+z)) (deriv (deriv (R h)) x) := by
  obtain ⟨hi,he⟩ := Central.second_formula hc hb hg x
  exact ⟨hi,he.deriv.symm⟩

theorem avg_change (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (fc : Continuous f) (ha : 0 ≤ A)
    (fg : ∀ z, |f z| ≤ 2*|z|+A) (x : ℝ) :
    Avg (fun z => change x z (f (x+z)) (h (x+z)-f (x+z)))
      (deriv (deriv (R h)) x/2 - deriv (deriv (R f)) x/2) := by
  refine (((avg_second hc hb hg x).minus (avg_second fc ha fg x)).scale (1/2)).congr
    (fun z => ?_) (by ring)
  unfold change Central.second
  ring

def augmented (h : ℝ → ℝ) (θ η β z : ℝ) :=
  (1/2)*(Central.second h θ z * likelihood θ z) + η*Local.Low.score h z - β*(h z)^2

def weight (θ η β z : ℝ) := likelihood θ z*((z-θ)^2-1)/2+η*z-β

def cross (θ η z : ℝ) := 2*likelihood θ z*(z-θ+θ*((z-θ)^2-1)/2)+2*η

def diff (θ η β z H δ : ℝ) := weight θ η β z * δ^2 + (2*weight θ η β z*H-cross θ η z)*δ

theorem avg_aug (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (θ η β : ℝ) :
    Avg (augmented h θ η β)
      (deriv (deriv (R h)) θ/2 + η*deriv (R h) 0 - β*R h 0) := by
  have hm : Measurable (Central.second h θ) := by
    apply Continuous.measurable
    unfold Central.second
    fun_prop
  have hv : Avg (fun z => (h z)^2) (R h 0) := by
    have h₁ : Avg (fun z => (0-h (0+z))^2) (R h 0) := ⟨R_integrable hc hb hg 0,rfl⟩
    exact h₁.congr (fun z => by simp) rfl
  refine ((((Avg.tilt hm (avg_second hc hb hg θ)).scale (1/2)).plus
    ((avg_score hc hb hg).scale η)).minus (hv.scale β)).congr (fun _ => rfl) (by ring)

theorem avg_diff (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ z, |h z| ≤ 2*|z|+B)
    (fc : Continuous f) (ha : 0 ≤ A) (fg : ∀ z, |f z| ≤ 2*|z|+A) (θ η β : ℝ) :
    Avg (fun z => diff θ η β z (f z) (h z-f z))
     ((deriv (deriv (R h)) θ/2 + η*deriv (R h) 0 - β*R h 0) -
      (deriv (deriv (R f)) θ/2 + η*deriv (R f) 0 - β*R f 0)) := by
  refine ((avg_aug hc hb hg θ η β).minus (avg_aug fc ha fg θ η β)).congr (fun z => ?_) rfl
  unfold augmented diff weight cross Central.second Local.Low.score
  ring
end Wits.Gaussian.V14.Adjacent
end
end
end

/- Source module: PracBend_M -/
@[expose] public section

/-! ### PracBend -/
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

variable {c w : ℝ}

def bendLoss (h : ℝ → ℝ) (d l e z : ℝ) :=
  bend z (h z)+e*score h z+l*((-d-h z)^2*likelihood (-d) z)

theorem avg_bendLoss (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d l e : ℝ) :
    Avg (bendLoss h d l e)
      (deriv (deriv (R h)) 0/2+e*deriv (R h) 0+l*R h (-d)) := by
  have hi : Avg (fun z => (-d-h z)^2*likelihood (-d) z) (R h (-d)) := tilt_risk hc hb hg _
  exact ((avg_bend hc hb hg).plus ((avg_score hc hb hg).scale e)).plus (hi.scale l)

def rawA (e z : ℝ) := (z^2-1)/2+e*z
def rawB (e d z : ℝ) := z+e+d*rawA e z
def rawC (e d z : ℝ) := 1+2*d*(z+e)+d^2*rawA e z

def baseCap (l e d : ℝ) := (0.7*l)*(1.35-d^2/2)-0.5-(e-0.7*l*d)^2/2

theorem bend_floor (hl : 0 < l) (hd : L ≤ d) (hu : d ≤ U)
    (ha : c ≤ baseCap l e L) (hb : c ≤ baseCap l e U) (z : ℝ) :
    c ≤ rawA e z+l*likelihood (-d) z := by
  have h1 : c ≤ baseCap l e d := by
    have he := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)
    have hh := mul_nonneg (by positivity : 0 ≤ (0.7*l+(0.7*l)^2)/2) he
    by_cases h : L = U
    · exact (le_antisymm hd (hu.trans h.ge)) ▸ ha
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ((hd.trans hu).lt_of_ne h))
    unfold baseCap at *
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr (hd.trans hu)) hh]
  unfold rawA likelihood
  unfold baseCap at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (exp_tangent (-d*z-(-d)^2/2)) hl.le,
    sq_nonneg (z+(e-0.7*l*d))]

theorem bend_lower (hc : 0 < c) (ha : c ≤ rawA e z + l * likelihood (-d) z) (p : ℝ) :
    val0 c p (rawA e z) (rawB e d z) (rawC e d z) +
      val1 c p (rawA e z) (rawB e d z) l 0 0*likelihood (-d) z -
      val2 c p l 0*likelihood (-d) z^2 ≤ bendLoss h d l e z := by
  refine le_trans (residual hc ha (rawB e d z) (rawC e d z) (h z+d) p 0 0) (le_of_eq ?_)
  unfold rawB rawC rawA bendLoss bend score
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracGrad -/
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

def tiltDer (h : ℝ → ℝ) (d z : ℝ) :=
    (2*(d-h z)+(z-d)*(d-h z)^2)*likelihood d z

theorem avg_tiltDer (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d : ℝ) : Avg (tiltDer h d) (deriv (R h) d) := by
  have he (z : ℝ) : tiltDer h d z*TableBound.bell z = unitFactor*riskD h d z := by
    rw [tiltDer,mul_assoc,tilt_pdf,normalize,
      show Gaussian.W z d = Gaussian.W d z by unfold Gaussian.W;rw [sub_sq_comm]]
    unfold riskD
    ring
  rw [Avg,(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2,(risk_derivative hc hb hg d).deriv]
  simp_rw [he]
  rw [integral_const_mul]
  refine ⟨Integrable.const_mul ?_ _,rfl⟩
  apply (riskMaj_int B d).mono' (by apply Continuous.aestronglyMeasurable;unfold riskD Gaussian.W;fun_prop)
  exact .of_forall fun y => riskD_bound hb hg (by simp)

def gradLoss (h : ℝ → ℝ) (z : ℝ) :=
  tiltDer h 0.52 z + 1.93*(h z)^2-0.73*score h z

theorem avg_gradLoss (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Avg (gradLoss h) (deriv (R h) 0.52 + 1.93*R h 0 - 0.73*deriv (R h) 0) := by
  have hi : Avg (fun z => (h z)^2) (R h 0) := by
    simpa only [zero_add,zero_sub,neg_sq,R,noise,Avg] using And.intro (R_integrable hc hb hg 0)
      (rfl : R h 0=R h 0)
  exact ((avg_tiltDer hc hb hg 0.52).plus (hi.scale 1.93)).minus ((avg_score hc hb hg).scale 0.73)

theorem grad_floor (z : ℝ) : 1.3 ≤ (1.93-0.73*z)+(z-0.52)*likelihood 0.52 z := by
  unfold likelihood
  by_cases h1 : 0.52 ≤ z
  · have h2 := Real.add_one_le_exp (0.52*z-0.52^2/2)
    linarith only [h1,mul_le_mul_of_nonneg_left (show 1 ≤ exp (0.52*z-0.52^2/2) by linarith)
      (sub_nonneg.mpr h1)]
  by_cases h2 : 0.02 ≤ z
  · have ht : exp (0.52*z-0.52^2/2) ≤ 1.15 :=
      le_trans (Real.exp_le_exp.mpr (by linarith : 0.52*z-0.52^2/2 ≤ 0.1352))
        (le_trans (expo_le (by norm_num) (by norm_num)) (by norm_num [expo]))
    linarith only [h2,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]
  have hs : exp (0.52*z-0.52^2/2)*(1-(0.52*z-0.52^2/2)) ≤ 1 := by
    rw [sub_eq_add_neg 1,add_comm 1]
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  by_cases h3 : -0.48 ≤ z
  · have ht : exp (0.52*z-0.52^2/2) ≤ 0.90 := by
      nlinarith only [hs, show 0.52*z-0.52^2/2 ≤ -0.1248 by linarith, Real.exp_pos (0.52*z-0.52^2/2)]
    linarith only [h3,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]
  have ht : exp (0.52*z-0.52^2/2) ≤ 0.73 := by
    nlinarith only [hs, show 0.52*z-0.52^2/2 ≤ -0.3848 by linarith, Real.exp_pos (0.52*z-0.52^2/2)]
  linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]

end Wits.Gaussian.Local.Low
end
end
end
