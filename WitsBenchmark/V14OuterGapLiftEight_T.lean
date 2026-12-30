/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterGapLiftExp_M
public import Wits.GainInverse


/- Source module: V14OuterGapLiftBell_M -/
@[expose] public section

/-! ### V14OuterGapLiftBell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

theorem magnitude (hx : x ∈ Icc (q z) (q y)) :
    0 ≤ q (low z y) ∧ q (low z y) ≤ |x| ∧ |x| ≤ q (high z y) := by
  unfold low high q at *
  simp only [Int.cast_max,Int.cast_neg,Int.cast_zero]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),max_le_iff,max_le_iff]
    exact ⟨⟨by linarith only [hx.1,le_abs_self x],by linarith only [hx.2,neg_le_abs x]⟩,
      by positivity⟩
  · rw [le_div_iff₀ (by norm_num),abs_eq_max_neg,max_mul_of_nonneg _ _ (by norm_num)]
    exact max_le (le_max_of_le_right (by linarith only [hx.2]))
      (le_max_of_le_left (by linarith only [hx.1]))

theorem density_low (hx : x ∈ Icc (q z) (q y)) :
    0.39894*ex (e (-(high z y)^2)) ≤ gaussianPDFReal 0 1 x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (magnitude hx).2.2 2
  rw [sq_abs,q] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul normal_low.le ((down _).trans (Real.exp_le_exp.mpr ?_))
    (positive _) (by positivity)
  push_cast;linarith only [hh]

theorem density_high (hx : x ∈ Icc (q z) (q y))
    (hp : 0 ≤ a.price)
    (hb : 39895*10^10*a.f ≤ a.price * e ((low z y)^2)) :
    gaussianPDFReal 0 1 x * amount a.f ≤ amount a.price := by
  have h₀ : 0 ≤ amount a.price := by unfold amount; positivity
  by_cases hf : 0 ≤ amount a.f
  · have hi := magnitude hx
    have hh := pow_le_pow_left₀ hi.1 hi.2.1 2
    rw [sq_abs,q] at hh
    have he : ex (e ((low z y)^2)) ≤ Real.exp (x^2/2) := by
      apply (down _).trans
      apply Real.exp_le_exp.mpr
      push_cast;linarith only [hh]
    have hm : 0.39895 * amount a.f ≤ amount a.price * ex (e ((low z y)^2)) := by
      have hh := Int.cast_le (R:=ℝ) |>.mpr hb
      push_cast at hh
      unfold amount ex
      linarith only [hh]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
    rw [←div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right normal_high.le hf).trans
      (hm.trans (mul_le_mul_of_nonneg_left he h₀))
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg ..)
      (le_of_not_ge hf)) h₀

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterGapLiftEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

def majorant (w b t : ℝ) :=
  1.036 * (0.047*Real.exp (0.241*w) + 0.006*t*Real.exp (w^2/2)) * Real.exp (0.241*b)

def Envelope (v m : ℝ) : Prop :=
  ∀ w b t : ℝ, 0 ≤ w → v ≤ w → 0 ≤ b → -v ≤ b → 0 ≤ t → 1 ≤ 2*t*(t-w) → m ≤ majorant w b t

theorem bandReal {A B C H w b t : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : A ≤ Real.exp (-0.241*w)) (hf : B ≤ Real.exp (-(w^2/2)))
    (hg : C ≤ Real.exp (-0.241*b))
    (hp : 0 < A*B*C)
    (hk : 1.036 * (0.047*B+0.006*t*A) ≤ H*A*B*C) :
    majorant w b t ≤ H := by
  have h₁ : Real.exp (0.241*w)*A ≤ 1 := by
    rw [neg_mul,Real.exp_neg] at he
    exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have h₂ : Real.exp (w^2/2)*B ≤ 1 := by
    rw [Real.exp_neg] at hf
    exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have h₃ : Real.exp (0.241*b)*C ≤ 1 := by
    rw [neg_mul,Real.exp_neg] at hg
    exact (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₃ (by positivity) (by norm_num)) hb
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by norm_num))
    (mul_nonneg ht ha)
  apply le_of_mul_le_mul_right _ hp
  unfold majorant
  linarith only [hh,hi,hk]

theorem bandElement {w b t H : ℤ} (ht : 0 ≤ t)
    (hp : 0 < e (-482*w)*e (-w^2)*e (-482*b))
    (hk : 1036*(47000*e (-w^2)+6*t*e (-482*w))*10^30 ≤
      H*e (-482*w)*e (-w^2)*e (-482*b)) :
    majorant (q w) (q b) (q t) ≤ amount H := by
  apply bandReal (A:=ex (e (-482*w))) (B:=ex (e (-w^2))) (C:=ex (e (-482*b)))
    (by unfold q;positivity) (positive _) (positive _) (positive _)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · have h := Int.cast_lt (R:=ℝ) |>.mpr hp
    push_cast at h
    unfold ex
    linarith only [h]
  · have h := Int.cast_le (R:=ℝ) |>.mpr hk
    push_cast at h
    unfold amount ex q
    linarith only [h]

theorem band_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hh : band l u z y a = true) :
    m ≤ amount a.h := by
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨ht,_⟩,hw⟩,hp⟩,hk⟩ := hh
  refine le_trans (hm _ _ _ ?_ ?_ ?_ ?_ ?_ ?_) (bandElement ht hp hk)
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr (le_max_left (y+u) 0)
    push_cast at h
    unfold q at hd hx ⊢
    push_cast
    linarith only [hd.2,hx.2,h]
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr (le_max_left (-(z+l)) 0)
    push_cast at h
    unfold q at hd hx ⊢
    push_cast
    linarith only [hd.1,hx.1,h]
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr hw
    push_cast at h
    unfold q
    push_cast
    linarith only [h]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V14OuterGapLiftCredit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

theorem credit_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hh : credit l u z y a = true) :
    amount a.price ≤ gaussianPDFReal 0 1 x*(d-m)^2 := by
  simp only [credit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hh|⟨hh,hc⟩
  · rw [amount,hh,Int.cast_zero,zero_div]
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  have he := band_ok hd hx hm hh
  have hv : amount (max (l*10^6-a.h) 0) ≤ |d-m| := by
    unfold amount
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    apply max_le
    · unfold q at hd
      unfold amount at he
      linarith only [hd.1,he,le_abs_self (d-m)]
    · positivity
  have hp := pow_le_pow_left₀ (by unfold amount;positivity) hv 2
  rw [sq_abs] at hp
  apply le_trans _ (mul_le_mul (density_low hx) hp (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hc' := Int.cast_le (R:=ℝ) |>.mpr hc
  push_cast at hc'
  unfold amount ex
  push_cast
  linarith only [hc']

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftLinear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y t : ℤ} {d x : ℝ}

def quad (cv : Bool) (x : ℝ) := if cv then x^2-1 else x
def slope (cv : Bool) (d x : ℝ) := if cv then 2*x+d*(x^2-1) else 1+x*d
def marked (x : ℤ) := (x:ℝ)/1000000
def fixedK (x : ℤ) := (x:ℝ)/1000000000000000000
def boosted (cv : Bool) (t d x : ℝ) := quad cv x + t*Real.exp (-(x*d+d^2/2))

theorem sign_bounds {a b k : ℝ} (h : a ≤ d ∧ d ≤ b) :
    min (a*k) (b*k) ≤ d*k ∧ d*k ≤ max (a*k) (b*k) := by
  rcases le_total 0 k with he|he
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 he),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 he)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 he),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 he)⟩

def topCoeff (z y : ℤ) (cv : Bool) := if cv then coeff z y cv false else y*1000

theorem coeff_range (cv : Bool) (hx : x ∈ Icc (q z) (q y)) :
    marked (coeff z y cv true) ≤ quad cv x ∧ quad cv x ≤ marked (topCoeff z y cv) := by
  have hh := magnitude hx
  have hi := pow_le_pow_left₀ hh.1 hh.2.1 2
  have hj := pow_le_pow_left₀ (abs_nonneg _) hh.2.2 2
  rw [sq_abs] at hi hj
  cases cv <;> simp only [quad,topCoeff,coeff,Bool.false_eq_true,if_false,if_true,marked]
  · unfold q at hx
    push_cast
    constructor <;> linarith only [hx.1,hx.2]
  · unfold q at hi hj
    push_cast
    constructor <;> linarith only [hi,hj]

theorem linear_range (cv : Bool) (hl : 0 ≤ l) (hd : d ∈ Icc (q l) (q u))
    (hx : x ∈ Icc (q z) (q y)) :
    amount (linear l u z (coeff z y cv true) cv true) ≤ slope cv d x ∧
      slope cv d x ≤ amount (linear l u y (coeff z y cv false) cv false) := by
  have hh := coeff_range cv hx
  have hn : 0 ≤ d := le_trans (by unfold q;positivity) hd.1
  let la := coeff z y cv true
  let ua := topCoeff z y cv
  have hm (a : ℤ) :
      (((min (l*a) (u*a):ℤ):ℝ)/1000000000 ≤ d*marked a ∧
        d*marked a ≤ ((max (l*a) (u*a):ℤ):ℝ)/1000000000) := by
    have h₁ : min (q l*marked a) (q u*marked a) ≤ d*marked a ∧
        d*marked a ≤ max (q l*marked a) (q u*marked a) := sign_bounds hd
    unfold q marked at *
    rw [Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_mul]
    simpa only [div_mul_div_comm,show (1000:ℝ)*1000000 = 1000000000 by norm_num,
      min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000),
      max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000)] using h₁
  have h₁ := (hm la).1.trans (mul_le_mul_of_nonneg_left hh.1 hn)
  have h₂ := (mul_le_mul_of_nonneg_left hh.2 hn).trans (hm ua).2
  dsimp only [la,ua] at h₁ h₂
  cases cv <;> simp only [linear,Bool.false_eq_true,if_false,if_true,slope,quad,amount,
    topCoeff,coeff] at h₁ h₂ ⊢
  · push_cast at h₁ h₂ ⊢
    simp only [←mul_assoc,←min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000),
      ←max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000)] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  · unfold q at hx
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hx.1,hx.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftMax -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

def root (w : ℝ) := (w+Real.sqrt (w^2+4))/2

def H (v : ℝ) :=
  let w := max v 0
  (0.047*Real.exp (0.241*w)+0.006*gain (root w) w)/0.994 *
    Real.exp (0.241*max (-v) 0+0.241^2/2)

theorem root_positive {w : ℝ} (hw : 0 ≤ w) : 0 < root w := by unfold root;positivity

theorem root_identity (w : ℝ) : root w*(root w-w) = 1 := by
  unfold root
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ w^2+4)]

theorem optimizer {w : ℝ} (hw : 0 ≤ w) (j : ℝ) :
    gain j w ≤ gain (root w) w := by
  let l := root w
  have hl : 0 < l := root_positive hw
  have he : l^2-l*w=1 := by linarith only [root_identity w]
  have hh : j ≤ l*Real.exp ((l*w-l^2/2)-(j*w-j^2/2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hl.le)
    linarith only [mul_nonneg hl.le (sq_nonneg (l-j)),congrArg (fun x => (l-j)*x) he]
  have hi := mul_le_mul_of_nonneg_right hh (Real.exp_pos (j*w-j^2/2)).le
  rw [mul_assoc,←Real.exp_add,sub_add_cancel] at hi
  exact hi

theorem dominate {w t : ℝ} (ht : 0 ≤ t) (h : 1 ≤ 2*t*(t-w)) (j : ℝ) :
    gain j w ≤ t * Real.exp (w^2/2) := by
  have hp : 0 < t := lt_of_le_of_ne ht (by rintro he;rw [←he] at h;norm_num at h)
  have h₁ : j ≤ t*Real.exp ((j-w)^2/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ht)
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,sq_nonneg (t*(j-w)-1)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (j*w-j^2/2)).le
  rw [mul_assoc,←Real.exp_add,show (j-w)^2/2+(j*w-j^2/2)=w^2/2 by ring] at h₂
  exact h₂

theorem constant : Real.exp (0.241^2/2) ≤ 1.036*0.994 := by
  have hh := down (-58081)
  have hi : 97120 / 100000 < ex (e (-58081)) := by
    have ht : 971200000000000 < e (-58081) := by decide +kernel
    have he := (Int.cast_lt (R:=ℝ)).mpr ht
    push_cast at he
    unfold ex
    linarith only [he]
  rw [show ((-58081:ℤ):ℝ)/2000000 = -(0.241^2/2) by norm_num,Real.exp_neg] at hh
  have hn : 1/(1.036*0.994) ≤ (Real.exp (0.241^2/2))⁻¹ := by linarith only [hi,hh]
  simpa only [one_div,inv_le_inv₀ (by positivity : (0:ℝ) < 1.036*0.994) (Real.exp_pos _)] using hn

theorem envelope {v m : ℝ} (h : m ≤ H v) : Envelope v m := by
  intro w b t hw hv hb hb' ht h₁
  let W := max v 0
  have h₂ : 0 ≤ W := le_max_right _ _
  have h₃ : W ≤ w := max_le hv hw
  have h₄ := root_positive h₂
  have hm : gain (root W) W ≤ gain (root W) w :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_left h₃ h₄.le) le_rfl)) h₄.le
  have he := hm.trans (dominate ht h₁ _)
  have ha := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 0.241))
  have hc := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le hb' hb)
    (by norm_num : (0:ℝ) ≤ 0.241))
  apply h.trans
  unfold H
  dsimp only
  rw [Real.exp_add]
  have hn : 0 ≤ gain (root W) W := mul_nonneg h₄.le (Real.exp_pos _).le
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num)) (mul_le_mul_of_nonneg_left he (by norm_num)))
      (by norm_num)) (mul_le_mul hc constant (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity) (by positivity)) ?_
  exact le_of_eq (by unfold majorant;ring)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftVertex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y K A : ℤ} {a : Entry} {d x m F k α β : ℝ}

theorem unrestricted (hk : 0 < k) (he : α^2 ≤ 2*k*F) :
    α*m-k*m^2/2 ≤ F := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [he,sq_nonneg (k*m-α)]

theorem clipped {H : ℝ} (hm : m ≤ H) (hk : 0 < k) (hh : k*H ≤ α)
    (he : H*(2*α-k*H) ≤ 2*F) :
    α*m-k*m^2/2 ≤ F := by
  linarith only [he,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm),
    mul_nonneg hk.le (sq_nonneg (H-m))]

theorem vertex_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hk : 0 < k) (hK : k = (K:ℝ)/10^18)
    (hw : vertex l u z y K A a = true) (hn : 0 ≤ m) :
    amount A*m-k*m^2/2 ≤ amount a.f := by
  simp only [vertex,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hw
  subst k
  rcases hw with hw | ⟨⟨hb,hc⟩,he⟩
  · have hh := Int.cast_le (R:=ℝ) |>.mpr hw
    have ht : amount A ≤ amount (max A 0) := by
      unfold amount
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) (by norm_num)
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ht hn) le_rfl) (unrestricted hk ?_)
    unfold amount
    push_cast at hh ⊢
    linarith only [hh]
  · have hh := Int.cast_le (R:=ℝ) |>.mpr hc
    have hi := Int.cast_le (R:=ℝ) |>.mpr he
    apply clipped (band_ok hd hx hm hb) hk <;> unfold amount <;> push_cast at hh hi <;>
      linarith only [hh,hi]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftDebit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y t : ℤ} {d x m : ℝ} {a : Entry}

theorem boost_range (cv : Bool) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y)) :
    fixedK (curvature l u z y t cv) ≤ boosted cv (q t) d x := by
  let N := -(2*max (l*y) (u*y) + u^2)
  have h₀ : 0 ≤ d := le_trans (by unfold q;positivity) hd.1
  have hm : x*d ≤ max (q l * q y) (q u * q y) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx.2 h₀).trans (sign_bounds hd).2
  have hs := pow_le_pow_left₀ h₀ hd.2 2
  have he : ex (e N) ≤ Real.exp (-(x*d+d^2/2)) := by
    apply (down _).trans
    apply Real.exp_le_exp.mpr
    unfold N
    unfold q at hm hs
    push_cast
    simp only [div_mul_div_comm,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000*1000)] at hm
    linarith only [hs,hm]
  have h₁ := (coeff_range cv hx).1
  have h₂ := mul_le_mul_of_nonneg_left he (by unfold q;positivity : 0 ≤ q t)
  unfold fixedK curvature boosted q
  unfold marked at h₁
  unfold q ex N at h₂
  push_cast
  linarith only [h₁,h₂]

def charge (cv : Bool) (t d x m : ℝ) :=
  gaussianPDFReal 0 1 x * (slope cv d x*m-boosted cv t d x*m^2/2)

theorem debit_ok (cv : Bool) (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hx : x ∈ Icc (q z) (q y)) (hm : Envelope (d+x) m) (hh : debit l u z y t cv a = true) :
    charge cv (q t) d x m ≤ amount a.price := by
  let K := curvature l u z y t cv
  let L := linear l u z (coeff z y cv true) cv true
  let U := linear l u y (coeff z y cv false) cv false
  simp only [debit,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hk,_⟩,hp⟩,h₁⟩,h₂⟩,hb⟩ := hh
  have hK : 0 < fixedK K := by unfold fixedK K;positivity
  have h₃ := boost_range cv hl ht hd hx
  have h₄ := linear_range cv hl hd hx
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)) (density_high hx hp hb)
  have h₅ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg m)) (by norm_num : (0:ℝ) ≤ 2)
  rcases le_total 0 m with hn | hn
  · exact (sub_le_sub (mul_le_mul_of_nonneg_right h₄.2 hn) h₅).trans
      (vertex_ok hd hx hm hK (by unfold fixedK;norm_num) h₂ hn)
  · have ha : amount (min L 0) ≤ slope cv d x := by
      exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left L 0)) (by norm_num)) h₄.1
    apply (sub_le_sub (mul_le_mul_of_nonpos_right ha hn) h₅).trans
    apply unrestricted hK
    have he := Int.cast_le (R:=ℝ) |>.mpr h₁
    change (amount (min L 0))^2 ≤ 2*fixedK K*amount a.f
    unfold amount fixedK L K
    push_cast at he ⊢
    linarith only [he]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {x d : ℝ}
def test (cv : Bool) (t d : ℝ) (m : ℝ → ℝ) (x : ℝ) :=
  slope cv d x*m x-boosted cv t d x*(m x)^2/2

theorem curvature_tail (hd : d ∈ Icc (0:ℝ) 0.5) (hx : 5 ≤ |x|) (m : ℝ → ℝ) :
    test true 2.8 d m x ≤ x^2-1 := by
  have hi := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at hi
  have hk : x^2-1 ≤ boosted true 2.8 d x := by
    simp only [boosted,quad,if_true]
    exact le_add_of_nonneg_right (by positivity)
  have ha : |slope true d x| ≤ x^2-1 := by
    have hh : 4*|x| ≤ x^2-1 := by
      nlinarith only [sq_abs x,hx,mul_nonneg (by linarith : 0 ≤ |x|-5) (by positivity : 0 ≤ |x|+1)]
    simp only [slope,if_true,abs_le]
    constructor <;> linarith only [hh,hi,neg_le_abs x,le_abs_self x,
      mul_le_mul_of_nonneg_right hd.2 (by linarith : 0 ≤ x^2-1),
      mul_nonneg hd.1 (by linarith : 0 ≤ x^2-1)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  apply unrestricted (by linarith only [hi,hk] : 0 < boosted true 2.8 d x)
  linarith only [hs,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ x^2-1),sq_nonneg (x^2-1)]

theorem tilted_lower (hd : d ∈ Icc (0.5:ℝ) 1) (hx : 5 ≤ |x|) :
    1 ≤ boosted false 0.85 d x := by
  simp only [boosted,quad,Bool.false_eq_true,if_false]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at hx
    linarith only [hx,Real.exp_pos (-(x*d+d^2/2))]
  rw [abs_of_nonpos hp] at hx
  have hh : 2 + (-x/2-2.5) ≤ -(x*d+d^2/2) := by
    linarith only [mul_le_mul_of_nonpos_left hd.1 hp,pow_le_pow_left₀
      (by linarith only [hd.1] : 0 ≤ d) hd.2 2]
  have he : 7.2 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have ha := mul_le_mul he (Real.add_one_le_exp (-x/2-2.5)) (by linarith) (Real.exp_pos _).le
  rw [←Real.exp_add] at ha
  linarith only [ha.trans (Real.exp_le_exp.mpr hh),hx]

theorem slope_tail (hd : d ∈ Icc (0.5:ℝ) 1) (hx : 5 ≤ |x|) (m : ℝ → ℝ) :
    test false 0.85 d m x ≤ x^2-1 := by
  have hi := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at hi
  have hk := tilted_lower hd hx
  have hh : |slope false d x| ≤ 1+|x| := by
    simp only [slope,Bool.false_eq_true,if_false]
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul,abs_of_nonneg (by linarith only [hd.1] : 0 ≤ d)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hd.2)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  apply unrestricted (by linarith only [hk] : 0 < boosted false 0.85 d x)
  linarith only [hs,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ x^2-1),
    sq_abs x,mul_nonneg (by linarith : 0 ≤ |x|-5) (by positivity : 0 ≤ |x|+1),hx]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftCover -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z t : ℤ} {a : Entry} {d : ℝ} {m : ℝ → ℝ}

def weight (d : ℝ) (m : ℝ → ℝ) (x : ℝ) := gaussianPDFReal 0 1 x*(d-m x)^2

def functional (t : ℤ) (d : ℝ) (m : ℝ → ℝ) (x : ℝ) :=
  if t = 0 then -weight d m x else charge (1000 < t) (q t) d x (m x)

def adverse (t : ℤ) (a : ℝ) := if t = 0 then -a else a

theorem continuous_test (t : ℤ) (d : ℝ) (hc : Continuous m) :
    Continuous (functional t d m) := by
  unfold functional weight charge boosted slope quad gaussianPDFReal
  split_ifs <;> fun_prop

theorem integrated (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) (hh : check l u t z a = true) :
    (∫ x in q z..q (z+a.len), functional t d m x) ≤
      adverse t (sumAmount (a.price*a.len)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h₀ := (Int.cast_lt (R:=ℝ)).mpr hh.1
  push_cast at h₀
  have ha : q z ≤ q (z+a.len) := by unfold q; push_cast;linarith
  calc
    _ ≤ ∫ _ in q z..q (z+a.len), adverse t (amount a.price) := by
      refine intervalIntegral.integral_mono_on ha
        ((continuous_test _ _ hc).intervalIntegrable _ _) intervalIntegrable_const ?_
      intro x hx
      by_cases he : t = 0
      · rw [if_pos he] at hh
        rw [functional,adverse,if_pos he,if_pos he]
        exact neg_le_neg (credit_ok hd hx (hm x) hh.2)
      · rw [if_neg he] at hh
        rw [functional,adverse,if_neg he,if_neg he]
        exact debit_ok _ hl ht hd hx (hm x) hh.2
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold q adverse sumAmount amount
      push_cast
      split <;> ring

theorem admissible (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x))
    {L : List Entry} (hh : cover l u t z L = true) :
    (∫ x in q z..5, functional t d m x) ≤ adverse t (sumAmount (total L)) := by
  have hi := continuous_test t d hc
  induction L generalizing z with
  | nil =>
    simp only [cover,beq_iff_eq] at hh
    subst z
    rw [show q 5000 = 5 by norm_num [q]]
    simp [adverse,sumAmount,total]
  | cons a L ih =>
    rw [cover,Bool.and_eq_true] at hh
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable _ (q (z+a.len))) (hi.intervalIntegrable _ _)]
    apply le_trans (add_le_add (integrated hl ht hd hc hm hh.1) (ih hh.2))
    rw [total]
    unfold sumAmount adverse
    push_cast
    exact le_of_eq (by split <;> ring)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftTests -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u t : ℤ} {d : ℝ} {m : ℝ → ℝ} {L : List Entry}

def passing (t : ℤ) (d : ℝ) (m : ℝ → ℝ) :=
  if t = 0 then
    0.22+0.04*d*(12.8-d)+0.0643 < ∫ x in (-5:ℝ)..5, weight d m x
  else ((∫ x in (-5:ℝ)..5, charge (1000 < t) (q t) d x (m x)) + 0.11*q t + 0.0001) <
    if 1000 < t then 1-0.13413 else 1.04*d-0.256-0.0504

theorem approved (ht : 0 ≤ t) (hu : u ≤ 3500) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x))
    (hh : approve l u t L = true) : passing t d m := by
  simp only [approve,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hl,_⟩,ha⟩,he⟩ := hh
  have hi := admissible hl ht hd hc hm ha
  rw [show q (-5000) = -5 by norm_num [q]] at hi
  unfold passing
  by_cases h : t = 0
  · simp only [h,if_true,decide_eq_true_eq] at he
    simp only [h,if_true,adverse,functional,intervalIntegral.integral_neg] at hi ⊢
    have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
    have h₁ : (u:ℝ) ≤ 3500 := by exact_mod_cast hu
    push_cast at h₀
    have h₂ := hd.2
    unfold q at h₂
    have h₃ := mul_nonneg (sub_nonneg.mpr h₂)
      (by linarith only [h₁,h₂] : 0 ≤ 12.8-(u:ℝ)/1000-d)
    unfold sumAmount at hi
    linarith only [h₀,h₃,hi]
  · simp only [h,if_false,adverse,functional] at hi ⊢
    simp only [h,if_false,decide_eq_true_eq] at he
    unfold sumAmount at hi
    by_cases hv : 1000 < t
    · simp only [hv,if_true,decide_eq_true_eq] at he hi ⊢
      have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
      push_cast at h₀
      unfold q at hi ⊢
      linarith only [h₀,hi]
    · simp only [hv,if_false,decide_eq_true_eq] at he hi ⊢
      have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
      push_cast at h₀
      unfold q at hd hi ⊢
      linarith only [h₀,hi,hd.1]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftEight_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open TableBound Local.Low
variable {p : Parameters} {T h : ℝ → ℝ} {r u d z : ℝ}

theorem H_eight : H (-8) < 0.5 := by
  have he : Real.exp 2 < 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hq : Real.exp (0.241*8+0.241^2/2) ≤ 8 :=
    (Real.exp_le_exp.mpr (by norm_num : (0.241:ℝ)*8+0.241^2/2 ≤ 2)).trans he.le
  have hr : root 0 = 1 := by
    have hh : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [root,hh]
  have ha : gain (root 0) 0 ≤ 1 := by
    rw [hr,gain,one_mul,likelihood,Real.exp_le_one_iff]
    norm_num
  unfold H
  simp only [max_eq_right (by norm_num : (-8:ℝ) ≤ 0),neg_neg,max_eq_left (by norm_num : (0:ℝ) ≤ 8),
    mul_zero,Real.exp_zero,mul_one]
  apply lt_of_le_of_lt (mul_le_mul (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))) (by norm_num))
      hq (Real.exp_pos _).le (by norm_num))
  norm_num


theorem eight_bell : 16*bell 8 < 1e-13 := by
  have hh := down 64000000
  rw [show ((64000000:ℤ):ℝ)/2000000 = 8^2/2 by norm_num] at hh
  have hq : 70000000000000 < ex (e 64000000) := by
    have he : 70000000000000000000000000000 < e 64000000 := by decide +kernel
    have hp := (Int.cast_lt (R:=ℝ)).mpr he
    push_cast at hp
    unfold ex
    linarith only [hp]
  unfold bell gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
  rw [←mul_assoc,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [normal_high,hh,hq]

theorem eight_moment :
    (∫ z in (Ioc (-8:ℝ) 8)ᶜ, z^2-1 ∂noise) < 1e-13 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hn : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  have hs : (Ioc (-8:ℝ) 8)ᶜ = Iic (-8) ∪ Ioi 8 := by
    ext x;simp only [mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi];constructor
    · intro h;by_cases h₁ : -8 < x
      · exact Or.inr (lt_of_not_ge (fun h₂ => h ⟨h₁,h₂⟩))
      · exact Or.inl (le_of_not_gt h₁)
    · rintro (h|h) ⟨h₁,h₂⟩ <;> linarith
  have hd : Disjoint (Iic (-8:ℝ)) (Ioi 8) := by
    rw [disjoint_left]; intro x hx hy
    linarith only [show x ≤ -8 from hx,show 8 < x from hy]
  have he := Resolution.centered_left (-8) 0
  simp only [Resolution.centered,zero_mul,sub_zero,zero_sub,neg_neg,bell_neg] at he
  rw [hs,setIntegral_union hd measurableSet_Ioi hn.integrableOn hn.integrableOn,
    integral_Iic_eq_integral_Iio,←integral_Ici_eq_integral_Ioi,he,Resolution.tail_two]
  linarith only [eight_bell]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end
