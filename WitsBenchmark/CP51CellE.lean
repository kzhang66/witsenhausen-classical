/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP51CellC_T


/- Source module: CP51CellD -/
@[expose] public section

-- V14NewGramBernsteinFocal 75a4496ec6cc5efe92453b218248d8ab6e1c8eecb1cde1723c0c74f15c7eb3c1
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {τ z : ℂ}


/-- For a point on the mapped annulus, the power-sum identity
    gives a direct complex Chebyshev bound. -/
theorem identity (w : ℂ) (hw : w ≠ 0) (n : ℕ) :
    Tdisk n (jouk w) = (w^n+(w⁻¹)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Tdisk]
  | one => simp [Tdisk,jouk]
  | more n h₀ h₁ =>
    rw [T_step,h₀,h₁,jouk]
    have hh : w*w⁻¹ = 1 := mul_inv_cancel₀ hw
    rw [pow_add w n 2,pow_add w⁻¹ n 2,pow_succ w n,pow_succ w⁻¹ n]
    linear_combination (w^n+(w⁻¹)^n)/2 * hh

theorem translated_bound {R : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hu : ‖w‖ ≤ R) (hv : ‖w⁻¹‖ ≤ R) (n : ℕ) :
    ‖Tdisk n (jouk w)‖ ≤ R^n := by
  rw [identity w hw,norm_div,Complex.norm_ofNat]
  have he := norm_add_le (w^n) ((w⁻¹)^n)
  rw [norm_pow,norm_pow] at he
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hu n,pow_le_pow_left₀ (norm_nonneg _) hv n]

theorem focal (w : ℂ) (hw : w ≠ 0) :
    (‖jouk w + 1‖+‖jouk w - 1‖)*‖w‖ = ‖w‖^2+1 := by
  have h₀ : (jouk w+1)*w = (w+1)^2/2 := by unfold jouk;field_simp;ring
  have h₁ : (jouk w-1)*w = (w-1)^2/2 := by unfold jouk;field_simp;ring
  rw [add_mul,←norm_mul,←norm_mul,h₀,h₁,norm_div,norm_div,norm_pow,norm_pow,Complex.norm_ofNat]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem onto (τ : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ jouk w = τ := by
  have hr : ∃ s : ℂ, s^2 = τ^2-1 := by
    by_cases h : τ^2-1 = 0
    · exact ⟨0,by simp [h]⟩
    refine ⟨Complex.exp (Complex.log (τ^2-1)/2),?_⟩
    rw [sq,←Complex.exp_add,add_halves,Complex.exp_log h]
  obtain ⟨s,hs⟩ := hr
  have hv : (τ+s)*(τ-s) = 1 := by linear_combination -hs
  refine ⟨τ+s,left_ne_zero_of_mul_eq_one hv,?_⟩
  rw [jouk,inv_eq_of_mul_eq_one_right hv]
  ring

theorem unit_near {x : ℝ} (hx : |x| ≤ 1) (hτ : ‖τ-(x:ℂ)‖ ≤ 1/12) (n : ℕ) :
    ‖Tdisk n τ‖ ≤ (1.5:ℝ)^n := by
  have h₀ : ‖τ+1‖+‖τ-1‖ ≤ 13/6 := by
    have ha := norm_add_le (τ-(x:ℂ)) ((x:ℂ)+1)
    have hb := norm_add_le (τ-(x:ℂ)) ((x:ℂ)-1)
    rw [show τ-(x:ℂ)+((x:ℂ)+1)= τ+1 by ring,←Complex.ofReal_one,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one,
      abs_of_nonneg (by linarith only [(abs_le.mp hx).1] : 0 ≤ x+1)] at ha
    rw [show τ-(x:ℂ)+((x:ℂ)-1)= τ-1 by ring,←Complex.ofReal_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one,
      abs_of_nonpos (by linarith only [(abs_le.mp hx).2] : x-1 ≤ 0)] at hb
    linarith only [ha,hb,hτ]
  obtain ⟨w,hw,rfl⟩ := onto τ
  have hh (v : ℂ) (hv : v ≠ 0) (he : jouk v = jouk w) : ‖v‖ ≤ 1.5 := by
    have hf := focal v hv
    rw [he] at hf
    nlinarith only [hf,mul_le_mul_of_nonneg_right h₀ (norm_nonneg v),sq_nonneg (‖v‖-1.5)]
  exact translated_bound hw (hh _ hw rfl)
    (hh _ (inv_ne_zero hw) (by rw [jouk,jouk,inv_inv,add_comm])) n

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinPhase 796f80cba71dce58964dfdea34cb7ab20efc9e57271ed0fc16438ad7b5672fcc
section
open Set Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option Elab.async false
variable {x y h c a b s v : ℝ} {i j n : ℕ} {C : ℕ → ℝ}

theorem Table.node_read (ht : Table n C) (hn : 0<n) (hj : j ≤ n) :
    |C j-cos (node n j)| ≤ 1e-30 := by
  have he := ht j (by omega)
  rwa [folded,min_eq_left (by omega : j ≤ 2*n-j)] at he

def Location (a h x s : ℝ) :=
  ∃ b r, Fl h b ∧ Fl (b*x) r ∧ Fl (a+r) s

theorem Location.error (hh : Location a h x s) (ha : |a-c| ≤ 1e-32)
    (hc : |c| ≤ 4) (hd : |h| ≤ 1) (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(c+h*y)| ≤ 2e-30 := by
  obtain ⟨b,r,hb,hr,hs⟩ := hh
  have h₁ := hb.err hd
  have h₂ := transport hx hy
  have h₃ := mul_bound (transport h₁ hd) h₂
  have h₄ := hr.err h₃
  have h₅ := hs.err (binary_sum (transport ha hc) (transport h₄ h₃))
  have h₆ := chain h₄ (chain (times_bound h₁ h₂) (bound_times hd hx))
  have h₇ := binary_sum ha h₆
  rw [show a-c+(r-h*y) = a+r-(c+h*y) by ring] at h₇
  exact (chain h₅ h₇).trans (by norm_num)

def ContinuedLocation (x s : ℝ) :=
  ∃ p q a, Fl pin p ∧ Fl 0.035 q ∧ Fl (p+q) a ∧ Location a 0.04375 x s

theorem ContinuedLocation.error (h : ContinuedLocation x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 1e-30) :
    |s-((pin+0.035)+0.04375*y)| ≤ 1e-29 := by
  obtain ⟨p,q,a,hp,hq,ha,h⟩ := h
  have h₁ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₂ : |(0.035:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₃ := hp.err h₁
  have h₄ := hq.err h₂
  have h₅ := ha.err (binary_sum (transport h₃ h₁) (transport h₄ h₂))
  have h₆ := binary_sum h₃ h₄
  rw [show p-pin+(q-0.035) = p+q-(pin+0.035) by ring] at h₆
  have h₇ : |a-(pin+0.035)| ≤ 1e-32 := (chain h₅ h₆).trans (by norm_num)
  exact (h.error h₇ (by rw [abs_le];norm_num [pin]) (by rw [abs_le];norm_num) hy hx).trans
    (by norm_num)

def OriginalLocation (i : ℕ) (x s : ℝ) :=
  ∃ p q a b, Fl pin p ∧ Fl (p/28) q ∧ Fl (0.625*x) a ∧
    Fl ((i:ℝ)+0.5+a) b ∧ Fl (q*b) s

theorem OriginalLocation.error (h : OriginalLocation i x s) (hi : i < 28)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(center12 i+span12*y)| ≤ 1e-29 := by
  obtain ⟨p,q,a,b,hp,hq,ha,hb,hs⟩ := h
  have hi' : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  have h₀ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₁ : |(0.625:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₂ : |(i:ℝ)+0.5| ≤ 28 := by rw [abs_of_nonneg (by positivity)];linarith only [hi']
  have h₃ := hp.err h₀
  have h₄ : |p/28| ≤ 1 := div_bound (transport h₃ h₀) (by norm_num) (by norm_num)
  have h₅ := hq.err h₄
  have h₆ := chain h₅ (quot_bound (B:=1e-34) h₃ (by norm_num) (by norm_num))
  have h₇ := mul_bound h₁ (transport hx hy)
  have h₈ := ha.err h₇
  have h₉ := binary_sum h₂ (transport h₈ h₇)
  have h₁₀ := hb.err h₉
  have h₁₁ := chain h₈ (bound_times h₁ hx)
  have h₁₂ : |(i:ℝ)+0.5+a-(i+0.5+0.625*y)| ≤
      1e-34*(1*(1e-30+1))+1e-40+1*1e-30 := by
    rw [add_sub_add_left_eq_sub]
    exact h₁₁
  have h₁₃ := chain h₁₀ h₁₂
  have h₁₄ := transport h₁₀ h₉
  have h₁₅ := hs.err (mul_bound (transport h₅ h₄) h₁₄)
  have h₁₆ : |pin/28| ≤ 1 := div_bound h₀ (by norm_num) (by norm_num)
  rw [show center12 i+span12*y = pin/28*(i+0.5+0.625*y) by unfold center12 span12;ring]
  exact (chain h₁₅ (chain (times_bound h₆ h₁₄) (bound_times h₁₆ h₁₃))).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinSharper 24cfca3d4639073365d2fe3514255f2ce243bb85816f40ed1bbb31b958cdfd75
section
open Set Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option Elab.async false
variable {x y h c a b s v : ℝ} {i j n : ℕ} {C : ℕ → ℝ}

theorem cosine_sharp (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33) (hs : Cq x y) :
    |y - cos t| < 5e-31 := by
  obtain ⟨s,h₀,rfl,hr⟩ := hs
  have u := propagation ht hx h₀ hr 30 le_rfl
  have e : approxAt s t 30 = Csum 31 t := by
    rw [approxAt,h₀,mul_one,Csum,Csum,sum_range_succ (n:=30)]
  rw [e] at u
  have v := tail_cost ht.1 (ten ht)
  rw [abs_sub_comm] at v
  exact (chain u v).trans_lt (by linarith only [absolute (ten ht) 30 (by decide)])


theorem TableTrace.sharp (ht : TableTrace n C) (hn : 0<n) (hj : j ≤ n) :
    |C j-cos (node n j)| ≤ 5e-31 := by
  obtain ⟨p,hp,hc⟩ := ht
  obtain ⟨u,x,hu,hx,hs⟩ := hc j (by omega)
  have he := folded_le n j
  have hh := (cosine_sharp (node_angle hn he) (quotient hn he hp hu hx) hs).le
  rwa [folded,min_eq_left (by omega : j ≤ 2*n-j)] at hh

theorem Location.sharp {δ : ℝ} (hm : δ ≤ 1e-32) (hh : Location a h x s) (ha : |a-c| ≤ δ)
    (hc : |c| ≤ 4) (hd : |h| ≤ 1) (hy : |y| ≤ 1) (hx : |x-y| ≤ 5e-31) :
    |s-(c+h*y)| ≤ δ + |h| * 5e-31 + 1e-33 := by
  obtain ⟨b,r,hb,hr,hs⟩ := hh
  have h₁ := hb.err hd
  have h₂ := transport hx hy
  have h₃ := mul_bound (transport h₁ hd) h₂
  have h₄ := hr.err h₃
  have h₅ := hs.err (binary_sum (transport ha hc) (transport h₄ h₃))
  have h₆ := chain h₄ (chain (times_bound h₁ h₂) (bound_times (le_refl |h|) hx))
  have h₇ := binary_sum ha h₆
  rw [show a-c+(r-h*y) = a+r-(c+h*y) by ring] at h₇
  exact (chain h₅ h₇).trans (by linarith only [hm])

theorem ContinuedLocation.sharp (h : ContinuedLocation x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 5e-31) :
    |s-((pin+0.035)+0.04375*y)| ≤ 2e-31 := by
  obtain ⟨p,q,a,hp,hq,ha,h⟩ := h
  have h₁ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₂ : |(0.035:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₃ := hp.err h₁
  have h₄ := hq.err h₂
  have h₅ := ha.err (binary_sum (transport h₃ h₁) (transport h₄ h₂))
  have h₆ := binary_sum h₃ h₄
  rw [show p-pin+(q-0.035) = p+q-(pin+0.035) by ring] at h₆
  have h₇ : |a-(pin+0.035)| ≤ 1e-32 := (chain h₅ h₆).trans (by norm_num)
  exact (h.sharp le_rfl h₇ (by rw [abs_le];norm_num [pin]) (by rw [abs_le];norm_num) hy hx).trans
    (by norm_num [abs_div])

theorem OriginalLocation.sharp (h : OriginalLocation i x s) (hi : i < 28)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(center12 i+span12*y)| ≤ 2e-31 := by
  obtain ⟨p,q,a,b,hp,hq,ha,hb,hs⟩ := h
  have hi' : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  have h₀ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₁ : |(0.625:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₂ : |(i:ℝ)+0.5| ≤ 28 := by rw [abs_of_nonneg (by positivity)];linarith only [hi']
  have h₃ := hp.err h₀
  have h₄ : |p/28| ≤ 1 := div_bound (transport h₃ h₀) (by norm_num) (by norm_num)
  have h₅ := hq.err h₄
  have h₆ := chain h₅ (quot_bound (B:=1e-34) h₃ (by norm_num) (by norm_num))
  have h₇ := mul_bound h₁ (transport hx hy)
  have h₈ := ha.err h₇
  have h₉ := binary_sum h₂ (transport h₈ h₇)
  have h₁₀ := hb.err h₉
  have h₁₁ := chain h₈ (bound_times h₁ hx)
  have h₁₂ : |(i:ℝ)+0.5+a-(i+0.5+0.625*y)| ≤
      1e-34*(1*(1e-30+1))+1e-40+1*1e-30 := by
    rw [add_sub_add_left_eq_sub]
    exact h₁₁
  have h₁₃ := chain h₁₀ h₁₂
  have h₁₄ := transport h₁₀ h₉
  have h₁₅ := hs.err (mul_bound (transport h₅ h₄) h₁₄)
  have h₁₆ : |pin/28| ≤ 0.15 := div_bound h₀ (by norm_num) (by norm_num)
  rw [show center12 i+span12*y = pin/28*(i+0.5+0.625*y) by unfold center12 span12;ring]
  exact (chain h₁₅ (chain (times_bound h₆ h₁₄) (bound_times h₁₆ h₁₃))).trans (by norm_num)


theorem local_sharp (hp : Fl 0 a) (hs : Location a 0.004 x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 5e-31) : |s-0.004*y| ≤ 3.1e-33 := by
  have ha : |a-0| ≤ 1e-40 := (hp.err (by norm_num : |(0:ℝ)| ≤ 0)).trans (by norm_num)
  have h₀ := hs.sharp (by norm_num [abs_div]) ha (by norm_num [abs_div]) (by norm_num [abs_div]) hy hx
  rw [zero_add] at h₀
  exact h₀.trans (by norm_num [abs_div])

theorem wide_sharp (hp : Fl c a) (hs : Location a 0.10 x s) (hc : |c| ≤ 0.06)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 5e-31) : |s-(c+0.10*y)| ≤ 6e-32 := by
  have ha : |a-c| ≤ 1e-34 := (hp.err hc).trans (by norm_num [abs_div])
  exact (hs.sharp (by norm_num [abs_div]) ha (hc.trans (by norm_num [abs_div])) (by norm_num [abs_div])
    hy hx).trans (by norm_num [abs_div])

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinCoordinates d190273fa2434b2c0e7838d2c6ed777dca541543a463a6d870db7138dc6b3403
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {s v u a t d D : ℝ} {i : ℕ}

/-- Error budget for the actual division by a rounded phase scale.
    E is the requested final accuracy measured in the normalized variable. -/
theorem argument_div (hd : 0.004 ≤ d) (hD : Fl d D) (hx : |x/d| ≤ 3)
    (he : 1e-32 ≤ E) (hs : |s-x| ≤ 0.9*E*d) (hv : Fl (s/D) v) :
    |v-x/d| ≤ E := by
  have hp : 0 < d := by linarith only [hd]
  have hE : 0 < E := by linarith only [he]
  have h₁ : |D-d| ≤ 1.1e-34*d := (hD.err (abs_of_pos hp).le).trans (by linarith only [hd])
  have h₂ : 0.99*d ≤ D := by linarith only [hd,(abs_le.mp h₁).1]
  have h₃ : 0 < D := by linarith only [hd,h₂]
  have h₄ : |s/D-x/d| ≤ 0.95*E := by
    rw [show s/D-x/d = ((s-x)+(d-D)*(x/d))/D by field_simp;ring]
    rw [abs_sub_comm] at h₁
    exact div_bound (binary_sum hs (mul_bound h₁ hx)) h₃
      (by linarith only [mul_le_mul_of_nonneg_left h₂ hE.le,mul_le_mul_of_nonneg_right he hp.le,hp])
  have h₅ := hv.err (transport h₄ hx)
  exact (Round.chain h₅ h₄).trans (by linarith only [he])

def ArcArgument (s d y : ℝ) := ∃ a v, Fl (2*s) a ∧ Fl (a/d) v ∧ Fl (v-1) y

theorem ArcArgument.error (h : ArcArgument s d y) (hd : Fl pin d)
    (hs : |s-t| ≤ 2e-31) (ht : |t| ≤ 3.4) :
    |y-(2*t/pin-1)| ≤ 1e-30 := by
  obtain ⟨a,v,ha,hv,hy⟩ := h
  have h₁ := ha.err (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) (transport hs ht))
  have h₂ := Round.chain h₁ (bound_times (by norm_num : |(2:ℝ)| ≤ 2) hs)
  have h₃ : |2*t/pin| ≤ 3 := div_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) ht)
    (by norm_num [pin,abs_div]) (by norm_num [pin,abs_div])
  have h₄ := argument_div (E:=9e-31) (by norm_num [pin,abs_div]) hd h₃ (by norm_num)
    (h₂.trans (by norm_num [pin,abs_div])) hv
  have h₅ : |v-1| ≤ 5 := (abs_sub _ _).trans
    ((add_le_add (transport h₄ h₃) (le_refl |(1:ℝ)|)).trans (by norm_num))
  have h₆ : |v-1-(2*t/pin-1)| ≤ 9e-31 := by rw [sub_sub_sub_cancel_right]; exact h₄
  exact (Round.chain (hy.err h₅) h₆).trans (by norm_num)

theorem arc_scale (hd : Fl pin d) (hv : Fl (2/d) u) (hD : Fl (4/d) D) :
    |u-2/pin| ≤ 1e-32 ∧ |D-2*(2/pin)| ≤ 1e-32 := by
  have h₁ := argument_div (x:=2) (E:=1e-32) (by norm_num [pin,abs_div]) hd
    (by norm_num [pin,abs_div]) le_rfl (by norm_num [pin,abs_div]) hv
  have h₂ := argument_div (x:=4) (E:=1e-32) (by norm_num [pin,abs_div]) hd
    (by norm_num [pin,abs_div]) le_rfl (by norm_num [pin,abs_div]) hD
  rw [show 2*(2/pin)=4/pin by ring]
  exact ⟨h₁,h₂⟩

theorem original_domain (hi : i < 28) (hx : |x| ≤ 1) :
    |center12 i+span12*x| ≤ 3.4 ∧ |2*(center12 i+span12*x)/pin-1| ≤ 1.05 := by
  have hh : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  rw [abs_le,abs_le]
  unfold center12 span12 pin
  norm_num
  constructor <;> constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i,
    (abs_le.mp hx).1,(abs_le.mp hx).2]

theorem continued_domain (hx : |x| ≤ 1) :
    |pin+0.035+0.04375*x| ≤ 3.4 ∧ |2*(pin+0.035+0.04375*x)/pin-1| ≤ 1.05 := by
  rw [abs_le,abs_le]
  unfold pin
  norm_num
  constructor <;> constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem wide_argument (ha : Fl t a) (hl : Location a 0.10 x s)
    (ht : |t| ≤ 0.06) (hu : |u| ≤ 1) (hx : |x-u| ≤ 5e-31)
    (hd : Fl 0.16 d) (hy : Fl (s/d) y) :
    |(t+0.10*u)/0.16| ≤ 1 ∧ |y-(t+0.10*u)/0.16| ≤ 1e-30 := by
  have hb : |(t+0.10*u)/0.16| ≤ 1 :=
    div_bound (binary_sum ht (mul_bound (by rw [abs_le];norm_num : |(0.10:ℝ)| ≤ 0.10) hu))
      (by norm_num) (by norm_num)
  exact ⟨hb,argument_div (by norm_num) hd (hb.trans (by norm_num)) (by norm_num)
    ((wide_sharp ha hl ht hu hx).trans (by norm_num)) hy⟩

theorem local_argument (ha : Fl 0 a) (hl : Location a 0.004 x s)
    (hu : |u| ≤ 1) (hx : |x-u| ≤ 5e-31)
    (hy : Fl (s*250) y ∨ ∃ d, Fl 0.004 d ∧ Fl (s/d) y) :
    |y-u| ≤ 1e-30 := by
  have hs := local_sharp ha hl hu hx
  rcases hy with hy|⟨d,hd,hy⟩
  · have hb := mul_bound (by rw [abs_le];norm_num : |(0.004:ℝ)| ≤ 0.004) hu
    have hm : |(250:ℝ)| ≤ 250 := by norm_num
    have he := Round.chain (hy.err (mul_bound (transport hs hb) hm)) (times_bound hs hm)
    rw [show 0.004*u*250=u by ring] at he
    exact he.trans (by norm_num)
  have hb : |0.004*u/0.004| ≤ 3 := by rw [show 0.004*u/0.004=u by ring]; exact hu.trans (by norm_num)
  have he := argument_div le_rfl hd hb (E:=1e-30) (by norm_num) (hs.trans (by norm_num)) hy
  rwa [show 0.004*u/0.004=u by ring] at he

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinDomain c365c6206339dcafec7af258e38f6541a1d1f4885f3ec48782aee2b899a4fe08
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {τ z : ℂ}

open Set
variable {w : ℂ} {R x c : ℝ}

theorem real_basis (x : ℝ) (k : ℕ) : Tdisk k x = (cheb k x:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Tdisk,cheb]
  | one => simp [Tdisk,cheb]
  | more k ha hb =>
    rw [T_step,Recurrence.cheb_step,ha,hb]
    push_cast
    rfl

theorem real_derivative (x : ℝ) (k : ℕ) :
    Ddisk k x = (Recurrence.tangent x 1 k:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Ddisk,Recurrence.tangent]
  | one => simp [Ddisk,Recurrence.tangent]
  | more k ha hb =>
    rw [Ddisk,Recurrence.tangent_step,ha,hb,real_basis]
    push_cast
    ring

theorem real_weights (hx : |x| ≤ 1.05) (j : ℕ) :
    ‖Tdisk j x‖ ≤ ((69:ℕ)/50:ℝ)^j := by
  rw [real_basis,Complex.norm_real,Real.norm_eq_abs]
  convert (Recurrence.certified (hx.trans (by norm_num))).first j using 1
  norm_num

theorem real_cell (hx : |x| ≤ 1.25) (j : ℕ) :
    ‖Ddisk j x‖ ≤ j^2*((10:ℕ)/5:ℝ)^(j-1) := by
  have hr : Recurrence.Region 2 x := ⟨by norm_num,by linarith only [hx]⟩
  rw [real_derivative,Complex.norm_real,Real.norm_eq_abs]
  rw [show ((10:ℕ)/5:ℝ) = 2 by norm_num]
  simpa using hr.tangent_bound 1 j

theorem disk_cell (hz : ‖z‖ ≤ 3.5) (j : ℕ) :
    ‖Ddisk j z‖ ≤ j^2*((36:ℕ)/5:ℝ)^(j-1) := by
  have he := derivative_weights hz j
  rw [(first_T _ _).deriv] at he
  convert he using 1
  norm_num

theorem annulus (hw : ‖w‖ ∈ Set.Icc 1 R) : ‖jouk w‖ ≤ (R+1/R)/2 := by
  have hw' : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw.1
  have hR : 0 < R := hw'.trans_le hw.2
  rw [jouk,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_inv,←one_div]
  have hp : 1 ≤ R*‖w‖ := one_le_mul_of_one_le_of_one_le (hw.1.trans hw.2) hw.1
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hp)]

def arcArg (θ : ℂ) := 2*θ/(pin:ℂ)-1

theorem original_weight (i : ℕ) (hi : i < 28) (hw : ‖w‖ ∈ Set.Icc 1 2.4) (j : ℕ) :
    ‖Tdisk j (arcArg (center12 i + span12*jouk w))‖ ≤ ((75:ℕ)/50:ℝ)^j := by
  have hc : |2*center12 i/pin-1| ≤ 1 := by
    have hh : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
    rw [abs_le]
    norm_num [center12,pin]
    constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i]
  rw [show ((75:ℕ)/50:ℝ) = 1.5 by norm_num]
  refine unit_near hc ?_ j
  rw [show arcArg (center12 i+span12*jouk w)-((2*center12 i/pin-1:ℝ):ℂ) =
    ((2*span12/pin:ℝ):ℂ)*jouk w by unfold arcArg;push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _)).trans
    (by norm_num [span12,pin,abs_div])

theorem continued_weight (hw : ‖w‖ ∈ Set.Icc 1 2.4) (j : ℕ) :
    ‖Tdisk j (arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w))‖ ≤ ((75:ℕ)/50:ℝ)^j := by
  rw [show ((75:ℕ)/50:ℝ) = 1.5 by norm_num]
  refine unit_near (by norm_num : |(1:ℝ)| ≤ 1) ?_ j
  have hp : (pin:ℂ) ≠ 0 := by exact_mod_cast (by norm_num [pin] : pin ≠ 0)
  rw [show arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w)-((1:ℝ):ℂ) =
    ((2/pin:ℝ):ℂ)*(((0.035:ℝ):ℂ)+(0.04375:ℝ)*jouk w)
    by unfold arcArg;push_cast;field_simp;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _))) (abs_nonneg _)).trans ?_
  norm_num [pin,abs_div]

theorem wide_weight (hc : |c| ≤ 0.06) (hw : ‖w‖ ∈ Set.Icc 1 1.9) (j : ℕ) :
    ‖Tdisk j (((c:ℂ)+(0.1:ℝ)*jouk w)/((0.16:ℝ):ℂ))‖ ≤ ((250:ℕ)/50:ℝ)^j := by
  have hs : ‖(c:ℂ)+(0.1:ℝ)*jouk w‖ ≤ 0.20 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add hc (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _))).trans
      (by norm_num [abs_div])
  apply Tweight (by norm_num)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
  norm_num [abs_div] at hs ⊢
  linarith only [hs]

theorem local_weight (hw : ‖w‖ ∈ Set.Icc 1 5) (j : ℕ) :
    ‖Tdisk j (jouk w)‖ ≤ ((250:ℕ)/50:ℝ)^j := by
  have h₀ : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw.1
  rw [show ((250:ℕ)/50:ℝ) = 5 by norm_num]
  refine translated_bound (norm_pos_iff.mp h₀) hw.2 ?_ j
  rw [norm_inv,←one_div,div_le_iff₀ h₀]
  linarith only [hw.1]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinDerivativeData 1ea7b77e96b639553880856e16cc05cf913fd887beee91bbd1680650a0b55cd3
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 18000000
set_option maxRecDepth 27000
set_option Elab.async false
open Outer

/-- Integer majorants. The phase and cell bases are a/50 and b/5.
    Using a fixed denominator makes the comparisons exact. -/
def phaseNum (a k : ℕ) : List ℤ → ℕ
  | [] => 0
  | x::l => x.natAbs*a^k*50^(20-k) + phaseNum a (k+1) l

def slopeNum (a b k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => k^2*b^(k-1)*5^(10-(k-1))*phaseNum a 0 l + slopeNum a b (k+1) p

def slopeDen := 5^10*50^20*Outer.scale

def slopeCheck (a : ℕ) (p : Outer.Polynomial) : Bool :=
  decide (4*slopeNum a 10 0 p < slopeDen) &&
    decide (2*slopeNum 69 36 0 p < slopeDen)

theorem check12 : (List.finRange 12).all (fun i => slopeCheck 75 (Arc.cells i)) = true :=
  by decide +kernel

theorem checkWide : (List.finRange 13).all (fun i => slopeCheck 250 (Wide13.cells i)) = true :=
  by decide +kernel

theorem checkLocal : (List.finRange 13).all (fun i => slopeCheck 250 (Local13.cells i)) = true :=
  by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinSlope e51634e0204ed72e2374011f7a1845fc7cc1d8343ba9eb6e28384a491a3193ff
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {p : Outer.Polynomial} {τ z : ℂ}

def phaseCap (a k : ℕ) (l : List ℤ) :=
  (phaseNum a k l:ℝ)/(50^20 * Outer.scale)
def slopeCap (a b k : ℕ) (p : Outer.Polynomial) :=
  (slopeNum a b k p:ℝ)/slopeDen

theorem phase_pos (a k : ℕ) (l : List ℤ) : 0 ≤ phaseCap a k l :=
  by unfold phaseCap; positivity

theorem phase_cons (a : ℕ) (hk : k ≤ 20) (x : ℤ) (l : List ℤ) :
    phaseCap a k (x::l) = (a/50:ℝ)^k * |Outer.ordinate x| + phaseCap a (k+1) l := by
  have he : (50:ℝ)^(20-k) = 50^20/50^k := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hk]
  rw [phaseCap,phaseCap,phaseNum,Nat.cast_add,add_div,add_left_inj,Outer.ordinate,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Outer.scale),div_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,
    Int.cast_abs,he]
  ring

theorem slope_cons (a b : ℕ) (hk : k ≤ 10) (l : List ℤ) (p : Outer.Polynomial) :
    slopeCap a b k (l::p) = k^2*(b/5:ℝ)^(k-1)*phaseCap a 0 l + slopeCap a b (k+1) p := by
  have he : (5:ℝ)^(10-(k-1)) = 5^10/5^(k-1) := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel (by omega : k-1 ≤ 10)]
  rw [slopeCap,slopeCap,slopeNum,Nat.cast_add,add_div,add_left_inj,phaseCap,slopeDen,div_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,he]
  ring

def phaseDot (τ : ℂ) (k : ℕ) : List ℤ → ℂ
  | [] => 0
  | a::l => Tdisk k τ * (Outer.ordinate a:ℂ) + phaseDot τ (k+1) l

def path (τ : ℂ) (k : ℕ) : Outer.Polynomial → ℂ → ℂ
  | [],_ => 0
  | l::p,z => Tdisk k z * phaseDot τ 0 l + path τ (k+1) p z

def slope (τ : ℂ) (k : ℕ) : Outer.Polynomial → ℂ → ℂ
  | [],_ => 0
  | l::p,z => Ddisk k z * phaseDot τ 0 l + slope τ (k+1) p z

theorem path_deriv (τ : ℂ) (k : ℕ) (p : Outer.Polynomial) (z : ℂ) :
    HasDerivAt (path τ k p) (slope τ k p z) z := by
  induction p generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons l p ih => exact ((first_T k z).mul_const _).add (ih (k+1))

theorem phase_bound (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j) (hl : l.length+k ≤ 21) :
    ‖phaseDot τ k l‖ ≤ phaseCap a k l := by
  induction l generalizing k with
  | nil => simp [phaseDot,phaseCap,phaseNum]
  | cons x l ih =>
    rw [List.length_cons] at hl
    rw [phaseDot,phase_cons a (by omega : k ≤ 20)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ht k) (abs_nonneg _)

theorem slope_bound (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j)
    (hz : ∀ j, ‖Ddisk j z‖ ≤ j^2*(b/5:ℝ)^(j-1))
    (hp : p.length+k ≤ 11) (hc : ∀ l ∈ p, l.length = 21) :
    ‖slope τ k p z‖ ≤ slopeCap a b k p := by
  induction p generalizing k with
  | nil => simp [slope,slopeCap,slopeNum]
  | cons l p ih =>
    rw [List.length_cons] at hp
    rw [slope,slope_cons a b (by omega : k ≤ 10)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)
      (fun x hx => hc _ (List.mem_cons_of_mem _ hx))))
    rw [norm_mul]
    exact mul_le_mul (hz k) (phase_bound ht (by rw [hc l (by simp)]))
      (norm_nonneg _) (by positivity)

theorem checked_slope {n : ℕ} (h : profile n p = true)
    (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j)
    (hz : ∀ j, ‖Ddisk j z‖ ≤ j^2*(b/5:ℝ)^(j-1)) :
    ‖deriv (path τ 0 p) z‖ ≤ slopeCap a b 0 p := by
  obtain ⟨hp,hc,_⟩ := cell_clean h
  rw [(path_deriv _ _ _ _).deriv]
  exact slope_bound ht hz (by omega) (fun l hl => (hc _ hl).1)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinCellDerivative f3b8ae2db60112ffba848ba51bcbe0e06f6b749d85f9714f2b960b807435275e
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x y c : ℝ} {l : List ℤ} {p : Outer.Polynomial} {τ z w : ℂ}


theorem phase_on_real (x : ℝ) (k : ℕ) (l : List ℤ) :
    phaseDot x k l = (Outer.evaluate x Outer.ordinate k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [phaseDot,Outer.evaluate]
  | cons a l ih =>
    rw [phaseDot,Outer.evaluate,ih,same_cheb,real_basis]
    push_cast
    rfl

theorem path_on_real (x y : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    path x k p y = (Outer.evaluate y (Outer.evaluate x Outer.ordinate 0) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [path,Outer.evaluate]
  | cons l p ih =>
    rw [path,Outer.evaluate,ih,same_cheb,real_basis,phase_on_real]
    push_cast
    rfl

theorem trial_real (x y : ℝ) (p : Outer.Polynomial) :
    path x 0 p y = (Outer.trial p x y:ℂ) := path_on_real x y 0 p

def strip (p : Outer.Polynomial) (τ : ℂ) :=
  ∀ y : ℝ, |y| ≤ 1.25 → ‖deriv (path τ 0 p) y‖ < 0.25

def disk (p : Outer.Polynomial) (x : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖deriv (path x 0 p) z‖ < 0.5

def region (a : ℕ) (p : Outer.Polynomial) :=
  (∀ τ : ℂ, (∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j) → strip p τ) ∧
    ∀ x : ℝ, |x| ≤ 1.05 → disk p x

theorem region_of_data {n : ℕ} (hf : profile n p = true) (hc : slopeCheck a p = true) :
    region a p := by
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp : (0:ℝ) < slopeDen := by norm_num [slopeDen,Outer.scale]
  constructor
  · intro τ hτ y hy
    refine (checked_slope hf hτ (real_cell hy)).trans_lt ?_
    rw [slopeCap,div_lt_iff₀ hp]
    have hh : 4*(slopeNum a 10 0 p:ℝ) < slopeDen := by exact_mod_cast hc.1
    linarith only [hh]
  · intro x hx z hz
    refine (checked_slope hf (real_weights hx) (disk_cell hz)).trans_lt ?_
    rw [slopeCap,div_lt_iff₀ hp]
    have hh : 2*(slopeNum 69 36 0 p:ℝ) < slopeDen := by exact_mod_cast hc.2
    linarith only [hh]

theorem region_all {n m : ℕ} {d : Fin (m+1) → List ℤ} {v : Fin m → Outer.Polynomial}
    (hf : checked n d v = true)
    (hc : (List.finRange m).all (fun i => slopeCheck a (v i)) = true) (i : Fin m) :
    region a (v i) := by
  rw [checked,Bool.and_eq_true] at hf
  exact region_of_data (List.all_eq_true.mp hf.2 i (List.mem_finRange i))
    (List.all_eq_true.mp hc i (List.mem_finRange i))

theorem arc_region : ∀ i, region 75 (Outer.Arc.cells i) := region_all twelve check12
theorem wide_region : ∀ i, region 250 (Outer.Wide13.cells i) := region_all wide checkWide
theorem local_region : ∀ i, region 250 (Outer.Local13.cells i) := region_all local13 checkLocal

theorem original_strip (j : ℕ) (hj : j < 28) (hw : ‖w‖ ∈ Set.Icc 1 2.4) (i : Fin 12) :
    strip (Outer.Arc.cells i) (arcArg (center12 j + span12*jouk w)) :=
  (arc_region i).1 _ (original_weight j hj hw)

theorem continued_strip (hw : ‖w‖ ∈ Set.Icc 1 2.4) (i : Fin 12) :
    strip (Outer.Arc.cells i) (arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w)) :=
  (arc_region i).1 _ (continued_weight hw)

theorem wide_strip (hc : |c| ≤ 0.06) (hw : ‖w‖ ∈ Set.Icc 1 1.9) (i : Fin 13) :
    strip (Outer.Wide13.cells i) (((c:ℂ)+(0.1:ℝ)*jouk w)/((0.16:ℝ):ℂ)) :=
  (wide_region i).1 _ (wide_weight hc hw)

theorem local_strip (hw : ‖w‖ ∈ Set.Icc 1 5) (i : Fin 13) :
    strip (Outer.Local13.cells i) (jouk w) :=
  (local_region i).1 _ (local_weight hw)

theorem disk_im (h : disk p x) (hz : ‖z‖ ≤ 3.5) (shift : ℝ) :
    |(path x 0 p z - shift).im| < 1.8 := by
  have hh : ‖path x 0 p z - path x 0 p 0‖ ≤ 0.5*‖z-(0:ℂ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (path_deriv _ _ _ _).differentiableAt)
      (fun t ht => (h t (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht)).le)
      (convex_closedBall (0:ℂ) 3.5) (Metric.mem_closedBall_self (by norm_num))
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
  have h₀ : path x 0 p 0 = (Outer.trial p x 0:ℂ) := by simpa using trial_real x 0 p
  have hi := (Complex.abs_im_le_norm _).trans hh
  simp only [h₀,Complex.sub_im,Complex.ofReal_im,sub_zero] at hi ⊢
  linarith only [hi,hz]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinVelocityExact d62cb0a54fff403e5b0e6b968b19233062efd6b8d50cf324dfa95d84f469f128
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {f g : ℝ → ℝ} {a b : ℝ}

def velocityValue (x z d a : ℝ) (k : ℕ) (l : List ℤ) :=
  cheb k z * exactDot (tangent x d) 0 l -
    (tangent z 1 k * a) * exactDot (valuesAt x) 0 l

theorem tangent_linear (x d : ℝ) (k : ℕ) : tangent x d k = d*tangent x 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tangent]
  | one => simp [tangent]
  | more k ha hb => rw [tangent_step,tangent_step,ha,hb]; ring

theorem phase_deriv (hf : HasDerivAt f d t) (k : ℕ) (l : List ℤ) :
    HasDerivAt (fun u => Outer.evaluate (f u) Outer.ordinate k l)
      (exactDot (tangent (f t) d) k l) t := by
  induction l generalizing k with
  | nil => exact hasDerivAt_const t 0
  | cons a l ih =>
    simp only [Outer.evaluate,exactDot,same_cheb]
    exact ((tangent_deriv hf k).mul_const (Outer.ordinate a)).add (ih _)

theorem velocity_deriv (hf : HasDerivAt f d t) (hg : HasDerivAt g (-a) t)
    (k : ℕ) (p : Outer.Polynomial) :
    HasDerivAt (fun u => Outer.evaluate (g u) (Outer.evaluate (f u) Outer.ordinate 0) k p)
      (total (velocityValue (f t) (g t) d a) k p) t := by
  induction p generalizing k with
  | nil => exact hasDerivAt_const t 0
  | cons l p ih =>
    simp only [Outer.evaluate,total,same_cheb]
    have h₁ := ((tangent_deriv hg k).mul (phase_deriv hf 0 l)).add (ih (k+1))
    rw [tangent_linear (g t) (-a),←real_dot (f t) 0 l] at h₁
    rw [velocityValue]
    unfold valuesAt
    convert h₁ using 1
    ring

theorem fixed_position (hf : HasDerivAt f d t) (hg : HasDerivAt g (-a) t)
    (p : Outer.Polynomial) :
    HasDerivAt (fun u => Outer.trial p (f u) (g u))
      (total (velocityValue (f t) (g t) d a) 0 p) t :=
  velocity_deriv hf hg 0 p

theorem velocity_difference (x z d a b : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    ((total (velocityValue x z d a) k p - total (velocityValue x z d b) k p:ℝ):ℂ) =
      (b-a:ℂ)*slope x k p z := by
  induction p generalizing k with
  | nil => simp [total,slope]
  | cons l p ih =>
    rw [total,total,add_sub_add_comm,Complex.ofReal_add,ih,slope,phase_on_real,real_derivative,
      ←real_dot x 0 l]
    unfold velocityValue
    unfold valuesAt
    push_cast
    ring

theorem velocity_error (h : strip p x) (hz : |z| ≤ 1.25)
    (he : |a-b| ≤ E) (d : ℝ) :
    |total (velocityValue x z d a) 0 p - total (velocityValue x z d b) 0 p| ≤ E*0.25 := by
  have hs := h z hz
  rw [(path_deriv _ _ _ _).deriv] at hs
  rw [←Real.norm_eq_abs,←Complex.norm_real,velocity_difference]
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul he hs.le (norm_nonneg _) ((abs_nonneg _).trans he)

theorem region.real {q : ℕ} (h : region q p) (hq : 69 ≤ q) (hx : |x| ≤ 1.05) : strip p x := by
  refine h.1 _ (fun j => (real_weights hx j).trans ?_)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end
end

/- Source module: CP51CellE -/
@[expose] public section

-- V14NewGramBernsteinAlongData 8c8cebb4561208f1d7a29c4407dc603ec19eee648da500670b6c06d46326b6a1
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option Elab.async false

def alongNum (a b k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => charge (speedWeight a) 0 l * b^k * 5^(10-k) + alongNum a b (k+1) p

def alongDen := 5^10*1000*cutDen

def alongCheck (a : ℕ) (p : Outer.Polynomial) :=
  decide (100*alongNum a 5 0 p < 139*alongDen) &&
    decide (alongNum a 36 0 p < 2*alongDen)

theorem along12 : (List.finRange 12).all
    (fun i => alongCheck 608 (Outer.Arc.cells i)) = true := by decide +kernel

theorem alongWide : (List.finRange 13).all
    (fun i => alongCheck 6250 (Outer.Wide13.cells i)) = true := by decide +kernel

theorem alongLocal : (List.finRange 13).all
    (fun i => alongCheck 250000 (Outer.Local13.cells i)) = true := by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinAlongProof 7e5cdab25445499985564fbe90bdb02cda0b8cdf5695f0b203b0fc2bf7b1a9ff
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

open V13.FixedPath
variable {ξ : ℂ}

def along (x d : ℝ) (k : ℕ) : Outer.Polynomial → ℂ → ℂ
  | [],_ => 0
  | l::p,ξ => Tdisk k ξ * (exactDot (tangent x d) 0 l:ℂ) + along x d (k+1) p ξ

def alongCap (a b k : ℕ) (p : Outer.Polynomial) := (alongNum a b k p:ℝ)/alongDen

theorem along_cons (a b : ℕ) (hk : k ≤ 10) (l : List ℤ) (p : Outer.Polynomial) :
    alongCap a b k (l::p) =
      (b/5:ℝ)^k*((charge (speedWeight a) 0 l:ℝ)/(Nat.cast (1000*200^20)*Outer.scale:ℝ)) +
        alongCap a b (k+1) p := by
  have he : (5:ℝ)^(10-k) = 5^10/5^k := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hk]
  rw [alongCap,alongCap,alongNum,Nat.cast_add,add_div,add_left_inj,alongDen,cutDen,div_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,he]
  ring

theorem along_bound (hx : |x| ≤ 1.05) (hd : |d| ≤ (a:ℝ)/1000)
    (hz : ∀ j, ‖Tdisk j ξ‖ ≤ (b/5:ℝ)^j)
    (hp : p.length+k ≤ 11) (hc : ∀ l ∈ p, l.length=21) :
    ‖along x d k p ξ‖ ≤ alongCap a b k p := by
  induction p generalizing k with
  | nil => simp [along,alongCap,alongNum]
  | cons l p ih =>
    rw [List.length_cons] at hp
    rw [along,along_cons a b (by omega : k ≤ 10)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)
      (fun v hv => hc _ (List.mem_cons_of_mem _ hv))))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hz k) (charge_bound (by rw [hc l (by simp)]) (rate_weight hx hd))
      (abs_nonneg _) (by positivity)

theorem along_real (x z d : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    along x d k p z = (total (velocityValue x z d 0) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [along,total]
  | cons l p ih =>
    rw [along,total,velocityValue,real_basis,ih,mul_zero,zero_mul,sub_zero]
    push_cast
    rfl

def PhaseSpeed (x d : ℝ) (p : Outer.Polynomial) :=
  (∀ z : ℝ, |z| ≤ 1 → |total (velocityValue x z d 0) 0 p| < 1.39) ∧
    ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → ‖along x d 0 p ξ‖ < 2

theorem phase_speed (hx : |x| ≤ 1.05) (hd : |d| ≤ (a:ℝ)/1000)
    (hf : profile n p = true) (hh : alongCheck a p = true) :
    PhaseSpeed x d p := by
  simp only [alongCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hp : (0:ℝ) < alongDen := by norm_num [alongDen,cutDen,Outer.scale]
  obtain ⟨hl,hc,_⟩ := cell_clean hf
  have h₁ : p.length+0 ≤ 11 := by omega
  have h₂ (l) (h : l ∈ p) := (hc l h).1
  constructor
  · intro z hz
    have hr : Region 1 z := ⟨le_rfl,by linarith only [hz]⟩
    have hw (j) : ‖Tdisk j z‖ ≤ ((5:ℕ)/5:ℝ)^j := by
      rw [real_basis,Complex.norm_real,Real.norm_eq_abs,show ((5:ℕ)/5:ℝ) = 1 by norm_num]
      exact hr.first j
    rw [←Real.norm_eq_abs,←Complex.norm_real,←along_real]
    refine (along_bound hx hd hw h₁ h₂).trans_lt ?_
    rw [alongCap,div_lt_iff₀ hp]
    have hs : 100*(alongNum a 5 0 p:ℝ)<139*alongDen := by exact_mod_cast hh.1
    linarith only [hs]
  · intro ξ hξ
    have hw (j) : ‖Tdisk j ξ‖ ≤ ((36:ℕ)/5:ℝ)^j := by
      apply Tweight (by norm_num)
      push_cast
      linarith only [hξ]
    refine (along_bound hx hd hw h₁ h₂).trans_lt ?_
    rw [alongCap,div_lt_iff₀ hp]
    exact_mod_cast hh.2

theorem phase_speed_all {v : Fin (m+1) → List ℤ} {u : Fin m → Outer.Polynomial}
    (ht : checked n v u = true)
    (hc : (List.finRange m).all (fun i => alongCheck a (u i)) = true)
    (hx : |x| ≤ 1.05) (hd : |d| ≤ (a:ℝ)/1000) (i : Fin m) :
    PhaseSpeed x d (u i) := by
  rw [checked,Bool.and_eq_true] at ht
  exact phase_speed hx hd (List.all_eq_true.mp ht.2 i (List.mem_finRange i))
    (List.all_eq_true.mp hc i (List.mem_finRange i))

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinBlendTrace f4512d1c84a45a9dc5ace5b79c39c46747d62a36c1a3ce0b6ce50cc38ee09277
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}
variable {Y Z L V a b c r f g h : ℝ}

def blend (x y z : ℝ) := ((1-z)*x + (1+z)*y)/2

def BlendTrace (X Y Z t : ℝ) := ∃ a b u v s,
  Fl (1-Z) a ∧ Fl (1+Z) b ∧ Fl (a*X) u ∧ Fl (b*Y) v ∧ Fl (u+v) s ∧ Fl (s/2) t

theorem blend_term (hw : |w| ≤ 2.15) (hZ : |Z-w| ≤ 1e-30) (ha : Fl Z a)
    (h : Fl (a*X) u) (hx : |x| ≤ 50) (hX : |X-x| ≤ E) (hE : E ≤ 1) :
    |u-w*x| ≤ 2.2*E+1.2e-28 ∧ |u| ≤ 120 := by
  have h₁ := ha.err (transport hZ hw)
  have h₂ := (Round.chain h₁ hZ).trans (by norm_num : 1e-34*(1e-30+2.15:ℝ)+1e-40+1e-30 ≤ 2e-30)
  have h₃ := (transport h₂ hw).trans (by norm_num : (2e-30:ℝ)+2.15 ≤ 2.2)
  have h₄ := mul_bound h₃ (transport hX hx)
  have h₅ := h.err h₄
  have h₆ := Round.chain h₅ (Round.chain (bound_times h₃ hX) (times_bound h₂ hx))
  exact ⟨by linarith only [h₆,hE],by linarith only [transport h₅ h₄,hE]⟩

theorem BlendTrace.error (h : BlendTrace X Y Z t) (hz : |z| ≤ 1.15) (hZ : |Z-z| ≤ 1e-30)
    (hx : |x| ≤ 50) (hy : |y| ≤ 50)
    (hX : |X-x| ≤ E) (hY : |Y-y| ≤ E) (hE : E ≤ 1) :
    |t-blend x y z| ≤ 3*E+2e-28 := by
  obtain ⟨a,b,u,v,s,ha,hb,hu,hv,hs,ht⟩ := h
  have h₀ : 0 ≤ E := (abs_nonneg _).trans hX
  have h₁ : |1-z| ≤ 2.15 := (abs_sub _ _).trans ((add_le_add le_rfl hz).trans (by norm_num))
  have h₂ : |1+z| ≤ 2.15 := (binary_sum (le_refl |(1:ℝ)|) hz).trans (by norm_num)
  obtain ⟨h₃,h₄⟩ := blend_term h₁
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm];exact hZ) ha hu hx hX hE
  obtain ⟨h₅,h₆⟩ := blend_term h₂
    (by rw [add_sub_add_left_eq_sub];exact hZ) hb hv hy hY hE
  have h₇ := binary_sum h₃ h₅
  rw [sub_add_sub_comm] at h₇
  have h₈ := binary_sum h₄ h₆
  have h₉ := hs.err h₈
  have h₁₀ := ht.err (div_bound (transport h₉ h₈) (B:=121) (by norm_num) (by norm_num))
  have h₁₁ := quot_bound (Round.chain h₉ h₇) (show (0:ℝ)<2 by norm_num)
    (B:=2.3*E+1.3e-28) (by linarith only [h₀])
  exact (Round.chain h₁₀ h₁₁).trans (by linarith only [h₀])

theorem blend_speed (hx : |x| ≤ 1.34) (hy : |y| ≤ 1.34) (hz : |z| ≤ 1.15) :
    |blend x y z| ≤ 2 := by
  have h₀ : |1-z|+|1+z| ≤ 2.3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    rcases le_total 0 (1-z) with hu|hu
    · rw [abs_of_nonneg hu]
      rcases le_total 0 (1+z) with hv|hv
      · rw [abs_of_nonneg hv];linarith only
      rw [abs_of_nonpos hv];linarith only [h₁]
    rw [abs_of_nonpos hu,abs_of_nonneg (by linarith only [hu] : 0 ≤ 1+z)]
    linarith only [h₂]
  exact div_bound (binary_sum (mul_bound (le_refl |1-z|) hx)
    (mul_bound (le_refl |1+z|) hy)) (by norm_num) (by linarith only [h₀])

theorem length_error (hl : Fl (Y-X) L) (hx : |x| ≤ 50) (hy : |y| ≤ 50)
    (hX : |X-x| ≤ 1e-20) (hY : |Y-y| ≤ 1e-20) :
    |L-(y-x)| ≤ 3e-20 := by
  have h₀ := (abs_sub _ _).trans (add_le_add (transport hY hy) (transport hX hx))
  have h₁ : |Y-X-(y-x)| ≤ 1e-20+1e-20 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hY hX)
  exact (Round.chain (hl.err h₀) h₁).trans (by norm_num)

theorem velocity_scale (hd : 3.48 ≤ d) (hv : |v| ≤ 2) (hL : |L-d| ≤ 3e-20)
    (hV : |V-v| ≤ 2e-17) (hA : Fl (2*V) A) (hb : Fl (A/L) b) :
    |b| ≤ 2 ∧ |b-2*v/d| ≤ 1e-13 := by
  have hd₀ : 0 < d := by linarith only [hd]
  have hL₀ : 3.47 ≤ L := by linarith only [(abs_le.mp hL).1,hd]
  have hL₁ : 0 < L := by linarith only [hL₀]
  have h₂ : |(2:ℝ)| ≤ 2 := by norm_num
  have h₃ := hA.err (mul_bound h₂ (transport hV hv))
  have h₄ := Round.chain h₃ (bound_times h₂ hV)
  have h₅ : |2*v/d| ≤ 1.2 :=
    div_bound (mul_bound h₂ hv) hd₀ (by linarith only [hd])
  have h₆ : |A/L-2*v/d| ≤ 1e-15 := by
    have hh := binary_sum h₄ (mul_bound h₅ (by rw [abs_sub_comm];exact hL : |d-L| ≤ 3e-20))
    rw [show A/L-2*v/d=(A-2*v+(2*v/d)*(d-L))/L by field_simp;ring]
    exact div_bound hh hL₁ (by linarith only [hL₀])
  have h₇ := hb.err (transport h₆ h₅)
  exact ⟨(transport h₇ (transport h₆ h₅)).trans (by norm_num),
    (Round.chain h₇ h₆).trans (by norm_num)⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinFixedCell acac98573ee774d3c73205d7ac07d2fef2670d226333b0a7797fc7f92bca5fee
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {f₀ f₁ φ : ℝ → ℝ} {d₀ d₁ x₀ x₁ : ℝ}

def fixedArg (f₀ f₁ : ℝ → ℝ) (t z u : ℝ) :=
  (2*blend (f₀ t) (f₁ t) z - f₀ u - f₁ u)/(f₁ u-f₀ u)

theorem fixedArg_at (h : f₀ t < f₁ t) (z : ℝ) :
    fixedArg f₀ f₁ t z t = z := by
  unfold fixedArg blend
  rw [div_eq_iff (sub_pos.mpr h).ne']
  ring

theorem fixedArg_deriv (h : f₀ t < f₁ t) (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (z : ℝ) :
    HasDerivAt (fixedArg f₀ f₁ t z) (-(2*blend d₀ d₁ z/(f₁ t-f₀ t))) t := by
  have hh := (sub_pos.mpr h).ne'
  have hd := (((hasDerivAt_const t (2*blend (f₀ t) (f₁ t) z)).sub h₀).sub h₁).div
    (h₁.sub h₀) hh
  convert hd using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold blend
  field_simp
  ring

def ell (x d z x₀ x₁ d₀ d₁ : ℝ) (p : Outer.Polynomial) :=
  total (velocityValue x z d (2*blend d₀ d₁ z/(x₁-x₀))) 0 p

theorem ell_derivative (h : f₀ t < f₁ t) (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (hφ : HasDerivAt φ d t) (z : ℝ) (p : Outer.Polynomial) :
    HasDerivAt (fun u => Outer.trial p (φ u) (fixedArg f₀ f₁ t z u))
      (ell (φ t) d z (f₀ t) (f₁ t) d₀ d₁ p) t := by
  have hd := fixed_position hφ (fixedArg_deriv h h₀ h₁ z) p
  rw [fixedArg_at h] at hd
  exact hd

theorem blend_on_cell (hz : |z| ≤ 1) (h₀ : |d₀| ≤ 1.34) (h₁ : |d₁| ≤ 1.34) :
    |blend d₀ d₁ z| ≤ 1.34 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  have ha : |1-z| ≤ 1-z := (abs_of_nonneg (by linarith only [hr])).le
  have hb : |1+z| ≤ 1+z := (abs_of_nonneg (by linarith only [hl])).le
  exact div_bound (binary_sum (mul_bound ha h₀) (mul_bound hb h₁))
    (by norm_num) (by linarith only)

theorem ell_estimate (hs : strip p x) (hd : |total (velocityValue x z d 0) 0 p| < 1.39)
    (hz : |z| ≤ 1) (h₀ : |d₀| ≤ 1.34) (h₁ : |d₁| ≤ 1.34) (hl : 3.48 ≤ x₁-x₀) :
    |ell x d z x₀ x₁ d₀ d₁ p| < 1.65 := by
  have hv : |2*blend d₀ d₁ z/(x₁-x₀)-0| ≤ 0.8 := by
    rw [sub_zero]
    exact div_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) (blend_on_cell hz h₀ h₁))
      (by linarith only [hl]) (by linarith only [hl])
  have he := velocity_error hs (hz.trans (by norm_num)) hv d
  exact (transport he hd.le).trans_lt (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinRealGeometry 8f76b661d0408f13bca7af7a9a59c3ca2aeb5f26bc66046c3e71235ab6801d4c
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

theorem real_arc (hx : |x| ≤ 1.05) : CutGeometry x (2/pin) 1220 panel12 Outer.Arc.cuts :=
  cut_geometry twelve cut12 hx (hx.trans (by norm_num)) (by norm_num [pin,abs_div])

theorem real_target (hx : |x| ≤ 1.045) : CutGeometry x (2/pin) 1220 target12 Outer.Arc.cuts :=
  cut_geometry twelve targetCut12 (hx.trans (by norm_num)) (hx.trans (by norm_num))
    (by norm_num [pin,abs_div])

theorem real_wide (hx : |x| ≤ 1.05) :
    CutGeometry x 6.25 928 (fun _ => 658) Outer.Wide13.cuts :=
  cut_geometry wide cutWide hx (hx.trans (by norm_num [abs_div])) (by norm_num [abs_div])

theorem real_local (hx : |x| ≤ 1.05) :
    CutGeometry x 250 904 (fun _ => 658) Outer.Local13.cuts :=
  cut_geometry local13 cutLocal hx (hx.trans (by norm_num)) (by norm_num)

theorem arc_speed (hx : |x| ≤ 1.05) (i : Fin 12) :
    PhaseSpeed x (2/pin) (Outer.Arc.cells i) :=
  phase_speed_all twelve along12 hx (by norm_num [pin,abs_div]) i

theorem wide_speed (hx : |x| ≤ 1.05) (i : Fin 13) :
    PhaseSpeed x 6.25 (Outer.Wide13.cells i) :=
  phase_speed_all wide alongWide hx (by norm_num [abs_div]) i

theorem local_speed (hx : |x| ≤ 1.05) (i : Fin 13) :
    PhaseSpeed x 250 (Outer.Local13.cells i) :=
  phase_speed_all local13 alongLocal hx (by norm_num) i

def physicalEll (x d z : ℝ) (c e : List ℤ) (p : Outer.Polynomial) :=
  ell x d z (cutPos x c) (cutPos x e) (cutVel x d c) (cutVel x d e) p

theorem physicalEll_eq {φ : ℝ → ℝ} (hφ : HasDerivAt φ d t)
    (hh : cutPos (φ t) c < cutPos (φ t) e) (p : Outer.Polynomial) (z : ℝ) :
    HasDerivAt (fun u => Outer.trial p (φ u)
      (fixedArg (fun s => cutPos (φ s) c) (fun s => cutPos (φ s) e) t z u))
      (physicalEll (φ t) d z c e p) t :=
  ell_derivative (f₀:=fun u => cutPos (φ u) c) (f₁:=fun u => cutPos (φ u) e)
    hh (phase_deriv hφ 0 c) (phase_deriv hφ 0 e) hφ z p

theorem real_ell {lo : Fin m → ℕ} {v : Fin (m+1) → List ℤ}
    (hg : CutGeometry x d h lo v) (i : Fin m)
    (hl : 348 ≤ lo i) (hs : strip p x) (hp : PhaseSpeed x d p) (hz : |z| ≤ 1) :
    |physicalEll x d z (v i.castSucc) (v i.succ) p| < 1.65 := by
  have he : (348:ℝ) ≤ lo i := by exact_mod_cast hl
  exact ell_estimate hs (hp.1 z hz) hz (hg.velocity _).le (hg.velocity _).le
    (by linarith only [(hg.length i).1,he])

theorem arc_ell (hx : |x| ≤ 1.05) (hz : |z| ≤ 1) (i : Fin 12) :
    |physicalEll x (2/pin) z (Outer.Arc.cuts i.castSucc)
      (Outer.Arc.cuts i.succ) (Outer.Arc.cells i)| < 1.65 :=
  real_ell (real_arc hx) i (by unfold panel12;split <;> decide)
    ((arc_region i).real (by decide) hx) (arc_speed hx i) hz

theorem wide_ell (hx : |x| ≤ 1.05) (hz : |z| ≤ 1) (i : Fin 13) :
    |physicalEll x 6.25 z (Outer.Wide13.cuts i.castSucc)
      (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i)| < 1.65 :=
  real_ell (real_wide hx) i (by decide)
    ((wide_region i).real (by decide) hx) (wide_speed hx i) hz

theorem local_ell (hx : |x| ≤ 1.05) (hz : |z| ≤ 1) (i : Fin 13) :
    |physicalEll x 250 z (Outer.Local13.cuts i.castSucc)
      (Outer.Local13.cuts i.succ) (Outer.Local13.cells i)| < 1.65 :=
  real_ell (real_local hx) i (by decide)
    ((local_region i).real (by decide) hx) (local_speed hx i) hz

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinDiskCell 4636a20c8374bc9006b47a1142564e612f8fb0629fa947024efe68ff3e90dcc8
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

def complexBlend (x y : ℝ) (ξ : ℂ) := (x:ℂ)+(1+ξ)*((y:ℂ)-x)/2

theorem complexBlend_real (x y z : ℝ) :
    complexBlend x y z = (blend x y z:ℂ) := by
  unfold complexBlend blend
  push_cast
  ring

theorem complexBlend_im (h : x₀ ≤ x₁) (hd : x₁-x₀ ≤ D) (hz : ‖ξ‖ ≤ 3.5) :
    |(complexBlend x₀ x₁ ξ).im| ≤ 3.5*D/2 := by
  have he : (complexBlend x₀ x₁ ξ).im = ξ.im*(x₁-x₀)/2 := by
    unfold complexBlend
    rw [div_eq_mul_inv]
    simp [Complex.mul_im]
    all_goals ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_bound ((Complex.abs_im_le_norm _).trans hz)
    ((abs_of_nonneg (sub_nonneg.mpr h)).le.trans hd)) (by norm_num)

theorem complexBlend_speed (h₀ : |d₀| ≤ 1.34) (h₁ : |d₁| ≤ 1.34) (hz : ‖ξ‖ ≤ 3.5) :
    ‖complexBlend d₀ d₁ ξ‖ ≤ 8 := by
  have hw := (abs_sub _ _).trans (add_le_add h₁ h₀)
  have hh := (norm_add_le (1:ℂ) ξ).trans (add_le_add le_rfl hz)
  rw [norm_one] at hh
  unfold complexBlend
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_mul,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  exact (add_le_add h₀ (div_le_div_of_nonneg_right
    (mul_le_mul hh hw (abs_nonneg _) (by norm_num)) (by norm_num))).trans (by norm_num)

def complexEll (x d x₀ x₁ d₀ d₁ : ℝ) (p : Outer.Polynomial) (ξ : ℂ) :=
  along x d 0 p ξ - (2*complexBlend d₀ d₁ ξ/((x₁:ℂ)-x₀))*slope x 0 p ξ

theorem complexEll_bound (hs : disk p x) (hp : PhaseSpeed x d p)
    (h₀ : |d₀| ≤ 1.34) (h₁ : |d₁| ≤ 1.34) (hl : 3.48 ≤ x₁-x₀)
    (hz : ‖ξ‖ ≤ 3.5) : ‖complexEll x d x₀ x₁ d₀ d₁ p ξ‖ < 20 := by
  have hv : ‖2*complexBlend d₀ d₁ ξ/((x₁:ℂ)-x₀)‖ ≤ 5 := by
    rw [norm_div,norm_mul,Complex.norm_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [hl]),
      div_le_iff₀ (by linarith only [hl])]
    linarith only [complexBlend_speed h₀ h₁ hz,hl]
  have ht := hs ξ hz
  rw [(path_deriv _ _ _ _).deriv] at ht
  unfold complexEll
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul]
  exact (add_le_add (hp.2 ξ hz).le
    (mul_le_mul hv ht.le (norm_nonneg _) (by norm_num))).trans_lt (by norm_num)

theorem complexEll_real (x d x₀ x₁ d₀ d₁ z : ℝ) (p : Outer.Polynomial) :
    complexEll x d x₀ x₁ d₀ d₁ p z = (ell x d z x₀ x₁ d₀ d₁ p:ℂ) := by
  rw [complexEll,complexBlend_real,along_real,ell]
  have hh := velocity_difference x z d (2*blend d₀ d₁ z/(x₁-x₀)) 0 0 p
  push_cast at hh ⊢
  linear_combination -hh

theorem along_diff (x d : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    Differentiable ℂ (along x d k p) := by
  induction p generalizing k with
  | nil => exact differentiable_const _
  | cons l p ih =>
    have hh : Differentiable ℂ (Tdisk k) := fun z => (first_T _ _).differentiableAt
    exact (hh.mul_const _).add (ih _)

theorem slope_diff (x : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    Differentiable ℂ (slope x k p) := by
  induction p generalizing k with
  | nil => exact differentiable_const _
  | cons l p ih =>
    have hh : Differentiable ℂ (Ddisk k) := fun z => (second_T _ _).differentiableAt
    exact (hh.mul_const _).add (ih _)

theorem complexEll_diff (x d x₀ x₁ d₀ d₁ : ℝ) (p : Outer.Polynomial) :
    Differentiable ℂ (complexEll x d x₀ x₁ d₀ d₁ p) := by
  have hv : Differentiable ℂ (complexBlend d₀ d₁) := by unfold complexBlend;fun_prop
  exact (along_diff _ _ _ _).sub (((hv.const_mul _).div_const _).mul (slope_diff _ _ _))

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinDiskPanel e7a63f12074bffb4fbce23824bb38406c57e8c50c627e402376ef30f0ac5cfd1
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

structure SourceDisk (x d χ R : ℝ) (c e : List ℤ) (p : Outer.Polynomial) : Prop where
  holomorphic : Differentiable ℂ (fun ξ => path x 0 p ξ - χ)
  speed : Differentiable ℂ (complexEll x d (cutPos x c) (cutPos x e)
    (cutVel x d c) (cutVel x d e) p)
  image : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → |(complexBlend (cutPos x c) (cutPos x e) ξ).im| < R
  signal : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → |(path x 0 p ξ - χ).im| < 1.8
  slope : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → ‖deriv (path x 0 p) ξ‖ < 0.5
  phase : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → ‖along x d 0 p ξ‖ < 2
  ell : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → ‖complexEll x d (cutPos x c) (cutPos x e)
    (cutVel x d c) (cutVel x d e) p ξ‖ < 20

theorem source_disk {lo : Fin m → ℕ} {u : Fin (m+1) → List ℤ}
    (hg : CutGeometry x d h lo u) (i : Fin m)
    (hl : 348 ≤ lo i) (hs : disk p x) (hp : PhaseSpeed x d p)
    (hR : 3.5*((h:ℝ)/100)/2 < D) (shift : ℝ) :
    SourceDisk x d shift D (u i.castSucc) (u i.succ) p := by
  have he : (348:ℝ) ≤ lo i := by exact_mod_cast hl
  have h₀ : 3.48 ≤ cutPos x (u i.succ)-cutPos x (u i.castSucc) :=
    by linarith only [(hg.length i).1,he]
  have h₁ : cutPos x (u i.castSucc) ≤ cutPos x (u i.succ) := by linarith only [h₀]
  have hd : Differentiable ℂ (path x 0 p) := fun ξ => (path_deriv _ _ _ _).differentiableAt
  exact ⟨hd.sub_const _,complexEll_diff _ _ _ _ _ _ _,
    fun _ hξ => (complexBlend_im h₁ (hg.length i).2.le hξ).trans_lt hR,
    fun _ hξ => disk_im hs hξ shift,hs,hp.2,fun _ hξ => complexEll_bound hs hp
      (hg.velocity _).le (hg.velocity _).le h₀ hξ⟩

theorem disk_arc (hx : |x| ≤ 1.05) (i : Fin 12) :
    SourceDisk x (2/pin) ((1+x)*pin/2) 21.4 (Outer.Arc.cuts i.castSucc)
      (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) :=
  source_disk (real_arc hx) i (by unfold panel12;split <;> decide)
    ((arc_region i).2 _ hx) (arc_speed hx i) (by norm_num) _

theorem disk_wide (hx : |x| ≤ 1.05) (i : Fin 13) :
    SourceDisk x 6.25 (0.16*x) 16.25 (Outer.Wide13.cuts i.castSucc)
      (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) :=
  source_disk (real_wide hx) i (by decide)
    ((wide_region i).2 _ hx) (wide_speed hx i) (by norm_num) _

theorem disk_local (hx : |x| ≤ 1.05) (i : Fin 13) :
    SourceDisk x 250 (0.004*x) 15.83 (Outer.Local13.cuts i.castSucc)
      (Outer.Local13.cuts i.succ) (Outer.Local13.cells i) :=
  source_disk (real_local hx) i (by decide)
    ((local_region i).2 _ hx) (local_speed hx i) (by norm_num) _

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinRiemann 5e7b495a90298c6ca8ae8a2340e5ff762472dd35a35f3e4c447b45ddd398a41e
section
open Finset Real MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false

/-- An even function split into decreasing and increasing terms. The
    decreasing term controls the left-sum overestimate on every interval. -/
structure Split (f u : ℝ → ℝ) (B C : ℝ) : Prop where
  continuous : Continuous f
  identity : ∀ t, f t = u t + u (-t) - C
  decreasing : Antitone u
  lower : ∀ t, 0 ≤ u t
  upper : ∀ t, u t ≤ B

variable {f u : ℝ → ℝ} {B C a h : ℝ}

theorem Split.segment (s : Split f u B C) (a : ℝ) (hh : 0 ≤ h) :
    h*f a ≤ (∫ x in a..a+h, f x) + h*(u a-u (a+h)) := by
  have h₁ : a ≤ a+h := le_add_of_nonneg_right hh
  have h₂ : ∀ x ∈ Set.Icc a (a+h), f a - (u a-u (a+h)) ≤ f x := by
    intro x hx
    rw [s.identity a,s.identity x]
    linarith only [s.decreasing hx.2,s.decreasing (neg_le_neg hx.1)]
  have h₃ := intervalIntegral.integral_mono_on (μ:=volume) h₁
    (continuous_const.intervalIntegrable _ _) (s.continuous.intervalIntegrable _ _) h₂
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₃
  linarith only [h₃]

theorem Split.finite (s : Split f u B C) (a : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    h*(∑ i ∈ range n, f (a+i*h)) ≤
      (∫ x in a..a+n*h, f x) + h*(u a-u (a+n*h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,Nat.cast_succ,
      show a+((n:ℝ)+1)*h = a+n*h+h by ring]
    have hint := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (s.continuous.intervalIntegrable a (a+n*h))
      (s.continuous.intervalIntegrable (a+n*h) (a+n*h+h))
    rw [← hint]
    exact (add_le_add ih (s.segment (a+n*h) hh)).trans_eq (by ring)

theorem Split.majorize (s : Split f u B C) {I : ℝ}
    (hi : ∀ x y, x ≤ y → (∫ t in x..y, f t) ≤ I)
    (a : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    h*(∑ i ∈ range n, f (a+i*h)) ≤ I+h*B := by
  refine (s.finite a hh n).trans (add_le_add (hi _ _ (le_add_of_nonneg_right
    (by positivity))) (mul_le_mul_of_nonneg_left ?_ hh))
  exact (sub_le_self _ (s.lower _)).trans (s.upper _)

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinMass 69c529ec1e9f34b0f3a58c8f5153a9cc25c3e4b27fa75e548eefef8ae2efd2d4
section
open Finset Real MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1650000
set_option maxRecDepth 9000
set_option Elab.async false
variable {x y : ℝ}

theorem unit_pos : 0 < unit := by unfold unit;positivity

theorem unit_upper : unit ≤ 0.4 := by
  have h₁ : 2.5 ≤ √(2*π) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have h₂ := (abs_le.mp Round.literal_pi).2
    unfold Round.literal at h₂
    linarith only [h₂]
  unfold unit
  exact (div_le_iff₀ (by positivity : 0 < √(2*π))).mpr (by linarith only [h₁])

theorem normal_pos (x : ℝ) : 0 < normal x := mul_pos unit_pos (exp_pos _)

theorem normal_zero : normal 0 = unit := by simp [normal]

theorem normal_even (x : ℝ) : normal (-x) = normal x := by
  unfold normal
  rw [show - -x * -x = -x*x by ring]

theorem normal_decr (hx : 0 ≤ x) (hy : x ≤ y) : normal y ≤ normal x := by
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  apply exp_le_exp.mpr
  nlinarith only [mul_self_le_mul_self hx hy]

theorem normal_deriv (x : ℝ) : HasDerivAt normal (-x * normal x) x := by
  have h := ((((hasDerivAt_id' x).neg.mul (hasDerivAt_id' x)).div_const 2).exp).const_mul unit
  unfold normal
  convert h using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem normal_continuous : Continuous normal :=
  continuous_iff_continuousAt.mpr fun x => (normal_deriv x).continuousAt

theorem normal_int : (∫ t : ℝ, normal t) = 1 := by
  have h : normal = fun t : ℝ => unit * exp (-((1:ℝ)/2)*t^2) := by
    funext t
    unfold normal
    rw [show -t*t/2 = -(1/2)*t^2 by ring]
  rw [h,integral_const_mul,integral_gaussian,show π/(1/2) = 2*π by ring,unit]
  exact one_div_mul_cancel (ne_of_gt (by positivity))

theorem normal_interval (x y : ℝ) (h : x ≤ y) : (∫ t in x..y, normal t) ≤ 1 := by
  have hi : Integrable normal := by
    by_contra hn
    have hh := normal_int
    rw [integral_undef hn] at hh
    norm_num at hh
  rw [intervalIntegral.integral_of_le h]
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t =>
    (normal_pos t).le)).trans_eq normal_int

def side (x : ℝ) := normal (max 0 x)

theorem mass_split : Split normal side 0.4 unit := by
  refine ⟨normal_continuous,?_,?_,fun t => (normal_pos _).le,?_⟩
  · intro t
    unfold side
    rcases le_total 0 t with ht|ht
    · rw [max_eq_right ht,max_eq_left (neg_nonpos.mpr ht),normal_zero]
      ring
    rw [max_eq_left ht,max_eq_right (neg_nonneg.mpr ht),normal_even,normal_zero]
    ring
  · intro x y h
    exact normal_decr (le_max_left _ _) (max_le_max_left _ h)
  intro t
  exact (normal_decr le_rfl (le_max_left 0 t)).trans (normal_zero.le.trans unit_upper)

theorem mesh_mass (a : ℝ) (n : ℕ) (hh : 132 ≤ x) :
    (∑ i ∈ range n, normal (a+i*(1/x))/x) ≤ 1.01 := by
  have hx : 0 < x := by linarith only [hh]
  have h₁ := mass_split.majorize normal_interval a (show 0 ≤ 1/x by positivity) n
  have h₂ : 1/x ≤ 1/132 := one_div_le_one_div_of_le (by norm_num) hh
  rw [← sum_div,div_eq_inv_mul,← one_div]
  exact h₁.trans (by linarith only [h₂])

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinDiskDensity 32900bf7349c43737f37a50b24864fccefa19462d1055424539b4dfeae77ee1a
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

def density (x₀ x₁ z : ℝ) :=
  (x₁-x₀)/10 * Arithmetic.normal (blend x₀ x₁ z/5)

def cDensity (x₀ x₁ : ℝ) (ξ : ℂ) :=
  (((x₁-x₀)/10*Arithmetic.unit:ℝ):ℂ) * Complex.exp (-(complexBlend x₀ x₁ ξ^2/50))

theorem cDensity_real (x₀ x₁ z : ℝ) : cDensity x₀ x₁ z = (density x₀ x₁ z:ℂ) := by
  rw [cDensity,complexBlend_real,density,Arithmetic.normal,←mul_assoc]
  push_cast
  congr 2
  ring

theorem exponent_bound (ξ : ℂ) (he : |ξ.im| ≤ D) :
    (-(ξ^2/50)).re ≤ D^2/50 := by
  have hh := sq_le_sq.mpr (he.trans (le_abs_self D))
  rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two,Complex.mul_re]
  nlinarith only [hh,sq_nonneg ξ.re]

theorem density_disk {k : ℕ}
    (hl : x₀ < x₁) (hu : x₁-x₀ ≤ A)
    (hz : ∀ ξ : ℂ, ‖ξ‖ ≤ 3.5 → |(complexBlend x₀ x₁ ξ).im| < D)
    (hx : D^2/50 ≤ (k:ℝ)*1+δ) (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hB : A/10*0.4*(2.72^k*(1/(1-δ))) ≤ B) :
    DiskBound (density x₀ x₁) (cDensity x₀ x₁) B where
  diff := by unfold cDensity complexBlend;fun_prop
  agrees := by intro z _;rw [cDensity_real,Complex.ofReal_re]
  bound := by
    intro ξ hξ
    have ha : 0 < A := (sub_pos.mpr hl).trans_le hu
    have hp := Arithmetic.unit_pos
    have hd := sub_pos.mpr hl
    rw [cDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Complex.norm_exp]
    have hh := exp_le_exp.mpr ((exponent_bound _ (hz _ hξ).le).trans hx)
    rw [exp_add,exp_nat_mul] at hh
    have he := mul_le_mul
      (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 2.72 from exp_one_lt_d9.le.trans (by norm_num)) k)
      (exp_bound_div_one_sub_of_interval h₀ h₁) (exp_pos _).le (by positivity)
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hu (by norm_num))
      Arithmetic.unit_upper hp.le (by positivity)) (hh.trans he)
      (exp_pos _).le (by positivity)).trans hB

theorem density_arc (hx : |x| ≤ 1.05) (i : Fin 12) :
    let y := cutPos x (Outer.Arc.cuts i.castSucc)
    let w := cutPos x (Outer.Arc.cuts i.succ)
    DiskBound (density y w) (cDensity y w) 5000 := by
  have hL := (real_arc hx).length i
  have hm : (348:ℝ) ≤ panel12 i := by unfold panel12;split <;> norm_num
  exact density_disk (by linarith only [hL.1,hm]) hL.2.le (disk_arc hx i).image
    (k:=9) (δ:=0.16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem density_wide (hx : |x| ≤ 1.05) (i : Fin 13) :
    let y := cutPos x (Outer.Wide13.cuts i.castSucc)
    let w := cutPos x (Outer.Wide13.cuts i.succ)
    DiskBound (density y w) (cDensity y w) 80 := by
  have hL := (real_wide hx).length i
  exact density_disk (by have hh := hL.1;rw [Nat.cast_ofNat] at hh;linarith only [hh])
    hL.2.le (disk_wide hx i).image
    (k:=5) (δ:=0.282) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem density_local (hx : |x| ≤ 1.05) (i : Fin 13) :
    let y := cutPos x (Outer.Local13.cuts i.castSucc)
    let w := cutPos x (Outer.Local13.cuts i.succ)
    DiskBound (density y w) (cDensity y w) 60 := by
  have hL := (real_local hx).length i
  exact density_disk (by have hh := hL.1;rw [Nat.cast_ofNat] at hh;linarith only [hh])
    hL.2.le (disk_local hx i).image
    (k:=5) (δ:=0.012) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem density_rule {y w : ℝ} (h : DiskBound (density y w) (cDensity y w) B) :
    |discreteW (density y w)-referenceW (density y w)| ≤
      B*(2/10^76+6*((3.5:ℝ)⁻¹)^96) := disk_error h

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinControlData 3e8d2112bbbf49ad85a2ed46ec386c7eadea487fe3dc8d93630044f8d3f83e81
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 24000000
set_option maxRecDepth 27000
set_option Elab.async false

def dilate (m : ℤ) (l : List ℤ) := l.map (fun x => m*x)
def link (m n : ℤ) (c e : List ℤ) := difference (dilate (-m) c) (dilate n e)

def magnitude := charge (valueWeight 210) 0
def bulk (f : ℕ → ℕ) (k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => f k*magnitude l+bulk f (k+1) p

def units (_ : ℕ) := 1
def steep (k : ℕ) := k^2*2^(k-1)
def offset12 := [1317849849407312664000,1317849849407312664000] ++ List.replicate 19 (0:ℤ)
def offsetWide := [0,128000000000000000000] ++ List.replicate 19 (0:ℤ)
def offsetLocal := [0,3200000000000000000] ++ List.replicate 19 (0:ℤ)

def clearance (l : List ℤ) (p : Outer.Polynomial) :=
  decide (((magnitude l+2000*bulk steep 2 p:ℕ):ℤ) < 2*l.headD 0*(200:ℤ)^20)

def controlTest (R U q : ℕ) (χ a b : List ℤ) : Outer.Polynomial → Bool
  | l::v::p =>
    let L := difference a b
    let C := link 1 1 a b
    decide (100*(magnitude (difference χ l)+magnitude v+bulk units 2 p) < R*cutDen) &&
      decide (100*(magnitude (link 2 (-1) l C)+magnitude (link 2 (-1) v L)+
        2*bulk units 2 p) < 2*U*cutDen) &&
      clearance (link (q+35) (-2000) L v) p &&
      clearance (link ((q:ℤ)-35) 2000 L v) p
  | _ => false

def controls {n : ℕ} (R U : ℕ) (q : Fin n → ℕ) (χ : List ℤ)
    (c : Fin (n+1) → List ℤ) (v : Fin n → Outer.Polynomial) :=
  (List.finRange n).all
    (fun i => controlTest R U (q i) χ (c i.castSucc) (c i.succ) (v i))

def slope12 (i : Fin 12) := if i=0 ∨ i=11 then 19 else 9

theorem control12 : controls 4152 805 slope12 offset12 Outer.Arc.cuts Outer.Arc.cells = true :=
  by decide +kernel
theorem controlWide : controls 4500 480 (fun _ => 10) offsetWide
    Outer.Wide13.cuts Outer.Wide13.cells = true := by decide +kernel
theorem controlLocal : controls 4500 455 (fun _ => 10) offsetLocal
    Outer.Local13.cuts Outer.Local13.cells = true := by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinControlWeights c9f5c758daec19c586ca407f96276f06ff38089bee35eea89b49465feb0bf636
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

theorem dilate_exact (i : ℤ) (F : ℕ → ℝ) (k : ℕ) (l : List ℤ) :
    exactDot F k (dilate i l) = (i:ℝ)*exactDot F k l := by
  induction l generalizing k with
  | nil => simp [dilate,exactDot]
  | cons a l ih =>
    rw [show dilate i (a::l) = (i*a)::dilate i l by rfl,exactDot,exactDot,ih]
    unfold Outer.ordinate
    push_cast
    ring

theorem link_length (i j : ℤ) (hl : c.length=21) (he : e.length=21) :
    (link i j c e).length=21 := by
  rw [link,difference_size (by simp [dilate,hl,he])]
  simp [dilate,hl]

theorem cut_value (x : ℝ) (l : List ℤ) : exactDot (valuesAt x) 0 l = cutPos x l :=
  real_dot _ _ _

theorem link_value (i j : ℤ) (hl : c.length=21) (he : e.length=21) (x : ℝ) :
    cutPos x (link i j c e) = i*cutPos x c+j*cutPos x e := by
  rw [←cut_value,link,difference_exact _ _ (by simp [dilate,hl,he]),dilate_exact,dilate_exact,
    cut_value,cut_value]
  push_cast
  ring

theorem difference_value (hl : c.length=21) (he : e.length=21) (x : ℝ) :
    cutPos x (difference c e) = cutPos x e-cutPos x c := by
  rw [←cut_value,difference_exact _ _ (hl.trans he.symm),cut_value,cut_value]

theorem magnitude_bound (hx : |x| ≤ 1.05) (hl : l.length=21) :
    |cutPos x l| ≤ (magnitude l:ℝ)/cutDen := by
  rw [←cut_value]
  exact charge_value hl hx (hx.trans (by norm_num))

theorem margin_bound (hx : |x| ≤ 1.05) (hl : l.length=21)
    (hc : clearance l p = true) :
    2000*((bulk steep 2 p:ℝ)/cutDen) < cutPos x l := by
  simp only [clearance,decide_eq_true_eq] at hc
  have hh : (magnitude l:ℝ)+2000*(bulk steep 2 p:ℝ) < 2*(l.headD 0:ℝ)*200^20 :=
    by exact_mod_cast hc
  have hd : (0:ℝ)<cutDen := by norm_num [cutDen,Outer.scale]
  have he : (l.headD 0:ℝ)*200^20 = Outer.ordinate (l.headD 0)*cutDen := by
    unfold Outer.ordinate cutDen
    norm_num [Outer.scale]
    ring
  have hu : ((magnitude l:ℝ)+2000*(bulk steep 2 p:ℝ))/cutDen < 2*Outer.ordinate (l.headD 0) := by
    rw [div_lt_iff₀ hd]
    linarith only [hh,he]
  have hi := charge_lower hl hx (hx.trans (by norm_num : (1.05:ℝ) ≤ ((210:ℕ):ℝ)/200))
  rw [cut_value] at hi
  rw [add_div,mul_div_assoc] at hu
  unfold magnitude at hu
  linarith only [hi,hu]

theorem bulk_bound (hx : |x| ≤ 1.05)
    (hc : ∀ l ∈ p, l.length=21) (hf : ∀ j, |F j| ≤ (f j:ℝ)) :
    |total (productValue (valuesAt x) F) k p| ≤ (bulk f k p:ℝ)/cutDen := by
  induction p generalizing k with
  | nil => simp [total,bulk]
  | cons l p ih =>
    rw [total,bulk,Nat.cast_add,add_div,productValue,cut_value,Nat.cast_mul,mul_div_assoc]
    exact binary_sum (mul_bound (hf _) (magnitude_bound hx (hc _ (by simp))))
      (ih (fun v hv => hc _ (List.mem_cons_of_mem _ hv)))

theorem bulk_values (hx : |x| ≤ 1.05) (hz : |z| ≤ 1)
    (hc : ∀ l ∈ p, l.length=21) (k : ℕ) :
    |total (productValue (valuesAt x) (valuesAt z)) k p| ≤ (bulk units k p:ℝ)/cutDen := by
  have hr : Region 1 z := ⟨le_rfl,by linarith only [hz]⟩
  exact bulk_bound hx hc (fun j => by simpa [valuesAt,units] using hr.first j)

theorem bulk_slopes (hx : |x| ≤ 1.05) (hz : |z| ≤ 1.25)
    (hc : ∀ l ∈ p, l.length=21) (k : ℕ) :
    |total (productValue (valuesAt x) (tangent z 1)) k p| ≤ (bulk steep k p:ℝ)/cutDen := by
  have hr : Region 2 z := ⟨by norm_num,by linarith only [hz]⟩
  exact bulk_bound hx hc (fun j => by simpa [steep] using hr.tangent_bound 1 j)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinControlValues 1c6d1f2ecfeeff0123357516f1482c3a2ff5ea5b214b6527e66db40ef3de7856
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

def tailTrial (x z : ℝ) (p : Outer.Polynomial) :=
  total (productValue (valuesAt x) (valuesAt z)) 2 p

theorem trial_split (x z : ℝ) (l v : List ℤ) (p : Outer.Polynomial) :
    Outer.trial (l::v::p) x z = cutPos x l + (z*cutPos x v + tailTrial x z p) := by
  unfold Outer.trial tailTrial
  rw [←total_trial,total,total,productValue,productValue,cut_value,cut_value]
  simp only [valuesAt,cheb,one_mul]

theorem charges_sum (hx : |x| ≤ 1.05) (hz : |z| ≤ 1) (hv : v.length=21)
    (hl : l.length=21) (hc : ∀ l ∈ p, l.length=21)
    (hm : 100*(magnitude l+magnitude v+b*bulk units 2 p) < R*cutDen) :
    |cutPos x l + (z*cutPos x v + b*tailTrial x z p)| < (R:ℝ)/100 := by
  have hh : 100*((magnitude l:ℝ)+magnitude v+b*(bulk units 2 p:ℝ)) < (R:ℝ)*cutDen :=
    by exact_mod_cast hm
  have hd : (0:ℝ)<cutDen := by norm_num [cutDen,Outer.scale]
  have hs : ((magnitude l:ℝ)+magnitude v+b*(bulk units 2 p:ℝ))/cutDen < (R:ℝ)/100 := by
    rw [div_lt_div_iff₀ hd (by norm_num)]
    linarith only [hh]
  have h₁ := magnitude_bound hx hl
  have h₂ := mul_bound hz (magnitude_bound hx hv)
  have h₃ := mul_bound (abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)).le (bulk_values hx hz hc 2)
  rw [add_div,add_div,mul_div_assoc] at hs
  unfold tailTrial
  exact (binary_sum h₁ (binary_sum h₂ h₃)).trans_lt (by linarith only [hs])

theorem signal_bound (hx : |x| ≤ 1.05) (hz : |z| ≤ 1) (hχ : χ.length=21)
    (hl : l.length=21) (hv : v.length=21) (hp : ∀ w ∈ p, w.length=21)
    (hm : 100*(magnitude (difference χ l)+magnitude v+bulk units 2 p) < R*cutDen) :
    |Outer.trial (l::v::p) x z-cutPos x χ| < (R:ℝ)/100 := by
  have h := charges_sum hx hz hv ((difference_size (hχ.trans hl.symm)).trans hχ) hp
    (R:=R) (b:=1) (by simpa using hm)
  rw [difference_value hχ hl,Nat.cast_one,one_mul] at h
  rw [trial_split,add_sub_right_comm]
  exact h

theorem effort_bound (hx : |x| ≤ 1.05) (hz : |z| ≤ 1)
    (hc : c.length=21) (he : e.length=21)
    (hl : l.length=21) (hv : v.length=21) (hp : ∀ w ∈ p, w.length=21)
    (hm : 100*(magnitude (link 2 (-1) l (link 1 1 c e))+
      magnitude (link 2 (-1) v (difference c e))+2*bulk units 2 p) < 2*U*cutDen) :
    |Outer.trial (l::v::p) x z-blend (cutPos x c) (cutPos x e) z| < (U:ℝ)/100 := by
  have h₀ := (difference_size (hc.trans he.symm)).trans hc
  have h := charges_sum hx hz (link_length 2 (-1) hv h₀)
    (link_length 2 (-1) hl (link_length 1 1 hc he)) hp hm
  rw [link_value _ _ hl (link_length 1 1 hc he),link_value _ _ hc he,link_value _ _ hv h₀,
    difference_value hc he] at h
  push_cast at h
  rw [trial_split]
  unfold blend
  rw [abs_lt] at h ⊢
  constructor <;> linarith only [h.1,h.2]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinControlSlope d2d5744123dff3cea6e4bd745cf86fc24a48444793296213f912f6e3573dac2b
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

def spatial (p : Outer.Polynomial) (x z : ℝ) :=
  total (productValue (valuesAt x) (tangent z 1)) 0 p

def physical (p : Outer.Polynomial) (x c e t : ℝ) :=
  Outer.trial p x ((2*t-c-e)/(e-c))

theorem trial_derivative (k : ℕ) (p : Outer.Polynomial) (x z : ℝ) :
    HasDerivAt (fun t => Outer.evaluate t (Outer.evaluate x Outer.ordinate 0) k p)
      (total (productValue (valuesAt x) (tangent z 1)) k p) z := by
  induction p generalizing k with
  | nil => exact hasDerivAt_const z 0
  | cons l p ih =>
    simp only [Outer.evaluate,same_cheb,total]
    rw [productValue,cut_value]
    exact ((tangent_deriv (hasDerivAt_id' z) k).mul_const (cutPos x l)).add (ih _)

theorem spatial_physical (p : Outer.Polynomial) (x z : ℝ) (hc : y < w) :
    HasDerivAt (physical p x y w) (2*spatial p x z/(w-y)) (blend y w z) := by
  have he : (2*blend y w z-y-w)/(w-y)=z := by
    rw [div_eq_iff (sub_pos.mpr hc).ne']
    unfold blend
    ring
  have h₀ := ((((hasDerivAt_id' (blend y w z)).const_mul 2).sub_const y).sub_const w).div_const (w-y)
  have h₁ := (trial_derivative 0 p x ((2*blend y w z-y-w)/(w-y))).comp (blend y w z) h₀
  rw [he] at h₁
  refine HasDerivAt.congr_deriv (h₁) (Eq.symm ?_)
  unfold spatial
  ring

theorem spatial_split (l v : List ℤ) (p : Outer.Polynomial) (x z : ℝ) :
    spatial (l::v::p) x z =
      cutPos x v+total (productValue (valuesAt x) (tangent z 1)) 2 p := by
  rw [spatial,total,total,productValue,productValue,cut_value,cut_value]
  simp only [tangent,zero_mul,one_mul,zero_add]

theorem signed_slope (hx : |x| ≤ 1.05) (hz : |z| ≤ 1.25)
    (hc : c.length=21) (he : e.length=21) (hv : v.length=21) (hp : ∀ w ∈ p, w.length=21)
    (hL : cutPos x c < cutPos x e)
    (h₀ : clearance (link ((q:ℤ)+35) (-2000) (difference c e) v) p = true)
    (h₁ : clearance (link ((q:ℤ)-35) 2000 (difference c e) v) p = true)
    (l : List ℤ) :
    |deriv (physical (l::v::p) x (cutPos x c) (cutPos x e))
      (blend (cutPos x c) (cutPos x e) z)-0.035| < (q:ℝ)/1000 := by
  have h₂ := (difference_size (hc.trans he.symm)).trans hc
  have h₃ := margin_bound hx (link_length _ _ h₂ hv) h₀
  have h₄ := margin_bound hx (link_length _ _ h₂ hv) h₁
  rw [link_value _ _ h₂ hv,difference_value hc he] at h₃ h₄
  push_cast at h₃ h₄
  have h₅ := bulk_slopes hx hz hp 2
  rw [(spatial_physical _ _ _ hL).deriv,spatial_split]
  have hl := sub_pos.mpr hL
  rw [show ∀ a : ℝ, a/(cutPos x e-cutPos x c)-0.035 =
        (a-0.035*(cutPos x e-cutPos x c))/(cutPos x e-cutPos x c) from
      fun a => by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
    abs_div,abs_of_pos hl,div_lt_iff₀ hl,abs_lt]
  constructor <;> linarith only [h₃,h₄,(abs_le.mp h₅).1,(abs_le.mp h₅).2]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinLinearPin 69d86d3baf412fb305e2788cffbdc228f568ab4829811d92c42406e60648fa52
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Recurrence
variable {k n : ℕ} {a : ℤ} {l : List ℤ} {s t y A E M : ℝ} {p F : ℕ → ℝ}

variable {b : ℤ} {d x : ℝ}

def linearCut (a b : ℤ) := a::b::List.replicate 19 (0:ℤ)

theorem zeros_exact (F : ℕ → ℝ) (k n : ℕ) :
    exactDot F k (List.replicate n 0) = 0 ∧ mass (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => simp [exactDot,mass,column]
  | succ n ih =>
    rw [List.replicate_succ,exactDot,mass_cons,(ih (k+1)).1,(ih (k+1)).2]
    simp [Outer.ordinate]

theorem pin_exact (h : d * Outer.ordinate b = 1) :
    exactDot (tangent x d) 0 (linearCut a b) = 1 := by
  rw [linearCut,exactDot,exactDot,(zeros_exact _ _ _).1]
  simpa [tangent] using h

theorem pin_tail (h : DotTrace p t 2 s (List.replicate 19 0)) (h₀ : p 0 = 0)
    (hs : |s-1| ≤ 1e-31) :
    |t-1| < 1e-30 := by
  have h₁ : degree 0 2 (List.replicate 19 0) := by unfold degree;decide +kernel
  have h₂ := h.cost h₁ (show (1:ℝ) ≤ 1 from le_rfl)
    (show (0:ℝ) ≤ 0 from le_rfl) (by simp)
    (F:=p) (by intro j hj;rw [show j=0 by omega];norm_num [h₀])
  rw [(zeros_exact _ _ _).1,(zeros_exact p 2 19).2,List.length_replicate,add_zero] at h₂
  have h₃ := transport hs (by norm_num : |(1:ℝ)| ≤ 1)
  norm_num at h₂
  linarith only [Round.chain h₂ hs,h₃]

theorem pin_column (h : DotTrace p t 0 0 (linearCut a b)) (h₀ : p 0 = 0)
    (hd : |p 1-d| ≤ 1e-32) (hb : |Outer.ordinate b| ≤ 2) (he : d*Outer.ordinate b=1) :
    |t-exactDot (tangent x d) 0 (linearCut a b)| < 1e-30 := by
  rw [pin_exact he]
  rw [linearCut,DotTrace] at h
  obtain ⟨a',u,s,_,hu,hs,h⟩ := h
  rw [h₀,zero_mul] at hu
  rw [zero_add] at hs
  have hu₀ : |u| ≤ 1e-40 := by simpa using hu.err (by norm_num : |(0:ℝ)| ≤ 0)
  have hs₀ : |s| ≤ 3e-40 := (transport (hs.err hu₀) hu₀).trans (by norm_num)
  rw [DotTrace] at h
  obtain ⟨b',v,r,hb',hv,hr,h⟩ := h
  have h₁ := times_bound hd hb
  rw [he] at h₁
  have h₂ := (transport h₁ (by norm_num : |(1:ℝ)| ≤ 1)).trans
    (by norm_num : (1e-32:ℝ)*2+1 ≤ 1.01)
  have h₃ := bound_times (le_refl |p 1|) (hb'.accuracy (by norm_num [Outer.scale]))
  rw [show |p 1| *(3.1e-32*|Outer.ordinate b|)=3.1e-32*|p 1*Outer.ordinate b|
    by rw [abs_mul];ring] at h₃
  have h₄ : |p 1*b'-1| ≤ 6e-32 := by linarith only [Round.chain h₃ h₁,h₂]
  have h₅ := hv.err (transport h₄ (by norm_num : |(1:ℝ)| ≤ 1))
  have h₆ := Round.chain h₅ h₄
  have h₇ := hr.err (binary_sum hs₀ (transport h₆ (by norm_num : |(1:ℝ)| ≤ 1)))
  have h₈ := binary_sum hs₀ h₆
  rw [←add_sub_assoc] at h₈
  exact pin_tail h h₀ ((Round.chain h₇ h₈).trans (by norm_num))

theorem arc_pin (h : DotTrace p t 0 0 (Outer.Arc.cuts 6)) (h₀ : p 0 = 0)
    (hd : |p 1-2/pin| ≤ 1e-32) (x : ℝ) :
    |t-exactDot (tangent x (2/pin)) 0 (Outer.Arc.cuts 6)| < 1e-30 := by
  have hh : Outer.Arc.cuts 6 = linearCut 1317849849407312664000 1317849849407312664000 := by
    decide +kernel
  rw [hh] at h ⊢
  exact pin_column h h₀ hd (by norm_num [Outer.ordinate,Outer.scale,abs_div])
    (by norm_num [Outer.ordinate,Outer.scale,pin])

theorem wide_pin (h : DotTrace p t 0 0 (Outer.Wide13.cuts 7)) (h₀ : p 0 = 0)
    (hd : |p 1-6.25| ≤ 1e-32) (x : ℝ) :
    |t-exactDot (tangent x 6.25) 0 (Outer.Wide13.cuts 7)| < 1e-30 := by
  have hh : Outer.Wide13.cuts 7 = linearCut 2635699698814625328000 128000000000000000000 := by
    decide +kernel
  rw [hh] at h ⊢
  exact pin_column h h₀ hd (by norm_num [Outer.ordinate,Outer.scale,abs_div])
    (by norm_num [Outer.ordinate,Outer.scale])

theorem local_pin (h : DotTrace p t 0 0 (Outer.Local13.cuts 7)) (h₀ : p 0 = 0)
    (hd : |p 1-250| ≤ 1e-32) (x : ℝ) :
    |t-exactDot (tangent x 250) 0 (Outer.Local13.cuts 7)| < 1e-30 := by
  have hh : Outer.Local13.cuts 7 = linearCut 2635699698814625328000 3200000000000000000 := by
    decide +kernel
  rw [hh] at h ⊢
  exact pin_column h h₀ hd (by norm_num [Outer.ordinate,Outer.scale,abs_div])
    (by norm_num [Outer.ordinate,Outer.scale])

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinRealControl c052b23cc7fafcb154bb4111efc1b47fb15f97a70ecfc7b40710c4bcdb406cb7
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

structure RealCell (x χ R U S : ℝ) (c e : List ℤ) (p : Outer.Polynomial) : Prop where
  signal : ∀ z : ℝ, |z| ≤ 1 → |Outer.trial p x z-χ| < R
  effort : ∀ z : ℝ, |z| ≤ 1 →
    |Outer.trial p x z-blend (cutPos x c) (cutPos x e) z| < U
  slope : ∀ z : ℝ, |z| ≤ 1.25 → |deriv (physical p x (cutPos x c) (cutPos x e))
    (blend (cutPos x c) (cutPos x e) z)-0.035| < S

theorem from_control (hx : |x| ≤ 1.05) (hc : c.length=21) (he : e.length=21)
    (hχ : χ.length=21) (hf : profile n p = true) (hL : cutPos x c < cutPos x e)
    (ht : controlTest R U q χ c e p = true) :
    RealCell x (cutPos x χ) ((R:ℝ)/100) ((U:ℝ)/100) ((q:ℝ)/1000) c e p := by
  obtain ⟨hl,hp,_⟩ := cell_clean hf
  match p with
  | [] | [_] => simp at hl
  | l::v::p =>
    have h₀ := (hp l (by simp)).1
    have h₁ := (hp v (by simp)).1
    have h₂ (w) (hw : w ∈ p) := (hp w (by simp [hw])).1
    simp only [controlTest,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨fun z hz => signal_bound hx hz hχ h₀ h₁ h₂ ht.1.1.1,
      fun z hz => effort_bound hx hz hc he h₀ h₁ h₂ ht.1.1.2,
      fun z hz => signed_slope hx hz hc he h₁ h₂ hL ht.1.2 ht.2 l⟩

theorem all_control {u : Fin (m+1) → List ℤ} {P : Fin m → Outer.Polynomial}
    {q lo : Fin m → ℕ} (hx : |x| ≤ 1.05)
    (ht : checked n u P = true) (hg : CutGeometry x d h lo u)
    (hχ : χ.length=21) (hc : controls R U q χ u P = true) (i : Fin m) :
    RealCell x (cutPos x χ) ((R:ℝ)/100) ((U:ℝ)/100) ((q i:ℝ)/1000)
      (u i.castSucc) (u i.succ) (P i) := by
  have hu (j) := ((certified ht).1 j).1
  rw [checked,Bool.and_eq_true] at ht
  have h₀ : 0 ≤ (lo i:ℝ)/100 := by positivity
  exact from_control hx (hu _) (hu _) hχ (List.all_eq_true.mp ht.2 i (List.mem_finRange i))
    (by linarith only [h₀,(hg.length i).1]) (List.all_eq_true.mp hc i (List.mem_finRange i))

theorem offset_value (a b : ℤ) (x : ℝ) :
    cutPos x ([a,b] ++ List.replicate 19 (0:ℤ)) = Outer.ordinate a+x*Outer.ordinate b := by
  rw [←cut_value]
  change exactDot (valuesAt x) 0 (linearCut a b) = _
  rw [linearCut,exactDot,exactDot,(zeros_exact _ _ _).1]
  simp [valuesAt,cheb]

theorem arc_controls (hx : |x| ≤ 1.05) (i : Fin 12) :
    RealCell x ((1+x)*pin/2) 41.52 8.05 ((slope12 i:ℝ)/1000)
      (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) := by
  have hh := all_control hx twelve (real_arc hx) (by decide +kernel) control12 i
  rw [offset12,offset_value] at hh
  convert hh using 1 <;> norm_num [pin,Outer.ordinate,Outer.scale]
  all_goals ring

theorem wide_controls (hx : |x| ≤ 1.05) (i : Fin 13) :
    RealCell x (0.16*x) 45 4.8 0.010
      (Outer.Wide13.cuts i.castSucc) (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) := by
  have hh := all_control hx wide (real_wide hx) (by decide +kernel) controlWide i
  rw [offsetWide,offset_value] at hh
  convert hh using 1 <;> norm_num [Outer.ordinate,Outer.scale]
  all_goals ring

theorem local_controls (hx : |x| ≤ 1.05) (i : Fin 13) :
    RealCell x (0.004*x) 45 4.55 0.010
      (Outer.Local13.cuts i.castSucc) (Outer.Local13.cuts i.succ) (Outer.Local13.cells i) := by
  have hh := all_control hx local13 (real_local hx) (by decide +kernel) controlLocal i
  rw [offsetLocal,offset_value] at hh
  convert hh using 1 <;> norm_num [Outer.ordinate,Outer.scale]
  all_goals ring

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinEncoderFacts 1166fa91d7b84c3e8ddb2c26eb0b1cbaa1810367572e28b662013b1a799428a6
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {J K C : ℕ → ℝ} {θ α β X' Y J₀ J₁ A₀ A₁ G H W : ℝ} {i j : ℕ}

variable {r₀ u₀ s₀ : ℝ}

structure EncoderFacts (n : ℕ) (x d θ : ℝ) (c e : List ℤ) (p : Outer.Polynomial) : Prop where
  left : clean n c
  right : clean n e
  cell : profile n p = true
  x₀ : |cutPos x c| ≤ 50
  x₁ : |cutPos x e| ≤ 50
  v₀ : |cutVel x d c| ≤ 1.34
  v₁ : |cutVel x d e| ≤ 1.34
  length : 3.48 ≤ cutPos x e-cutPos x c
  spatial : strip p x
  ell : ∀ z, |z| ≤ 1 → |physicalEll x d z c e p| < 1.65
  signal : ∀ z, |z| ≤ 1 → |Outer.trial p x z-θ| < 45
  effort : ∀ z, |z| ≤ 1 → |Outer.trial p x z-blend (cutPos x c) (cutPos x e) z| < 8.05

theorem encoder_facts {u : Fin (m+1) → List ℤ} {v : Fin m → Outer.Polynomial}
    {lo : Fin m → ℕ} (ht : checked n u v = true) (hg : CutGeometry x d h lo u)
    (i : Fin m) (hl : 348 ≤ lo i)
    (hχ : RealCell x θ r₀ u₀ s₀ (u i.castSucc) (u i.succ) (v i))
    (hr : r₀ ≤ 45) (hu : u₀ ≤ 8.05) (hs : strip (v i) x) (hp : PhaseSpeed x d (v i)) :
    EncoderFacts n x d θ (u i.castSucc) (u i.succ) (v i) := by
  have hf := (certified ht).1
  rw [checked,Bool.and_eq_true] at ht
  have he : (348:ℝ) ≤ lo i := by exact_mod_cast hl
  exact ⟨hf _,hf _,List.all_eq_true.mp ht.2 i (List.mem_finRange i),
    (hg.position _).le,(hg.position _).le,(hg.velocity _).le,(hg.velocity _).le,
    by linarith only [he,(hg.length i).1],hs,fun _ hz => real_ell hg i hl hs hp hz,
    fun z hz => (hχ.signal z hz).trans_le hr,fun z hz => (hχ.effort z hz).trans_le hu⟩

theorem arc_facts (hx : |2*θ/pin-1| ≤ 1.05) (i : Fin 12) :
    EncoderFacts 20 (2*θ/pin-1) (2/pin) θ (Outer.Arc.cuts i.castSucc)
      (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) := by
  have hh := arc_controls hx i
  have he : (1+(2*θ/pin-1))*pin/2 = θ := by norm_num [pin]
  rw [he] at hh
  exact encoder_facts twelve (real_arc hx) i (by unfold panel12;split <;> decide)
    hh (by norm_num) le_rfl ((arc_region i).real (by decide) hx) (arc_speed hx i)

theorem wide_facts (hx : |θ/0.16| ≤ 1.05) (i : Fin 13) :
    EncoderFacts 8 (θ/0.16) 6.25 θ (Outer.Wide13.cuts i.castSucc)
      (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) := by
  have hh := wide_controls hx i
  rw [show 0.16*(θ/0.16)=θ by ring] at hh
  exact encoder_facts wide (real_wide hx) i (by decide)
    hh le_rfl (by norm_num) ((wide_region i).real (by decide) hx) (wide_speed hx i)

theorem local_facts (hx : |x| ≤ 1.05) (i : Fin 13) :
    EncoderFacts 4 x 250 (0.004*x) (Outer.Local13.cuts i.castSucc)
      (Outer.Local13.cuts i.succ) (Outer.Local13.cells i) :=
  encoder_facts local13 (real_local hx) i (by decide)
    (local_controls hx i) le_rfl (by norm_num) ((local_region i).real (by decide) hx) (local_speed hx i)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinFixedRows df7cfb71d584dae44ce7472fc2e0b060dedb5e8ec3fd088828add431f0036740
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}

theorem path_limit (hs : SourceDisk x d χ₀ D₀ c e p)
    (hf : EncoderFacts n x d χ₀ c e p)
    (hξ : ‖ξ‖ ≤ 3.5) : ‖path x 0 p ξ-χ₀‖ ≤ 47 := by
  have hh : ‖path x 0 p ξ - path x 0 p 0‖ ≤ 0.5*‖ξ-(0:ℂ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (path_deriv _ _ _ _).differentiableAt)
      (fun t ht => (hs.slope t (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht)).le)
      (convex_closedBall (0:ℂ) 3.5) (Metric.mem_closedBall_self (by norm_num))
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hξ)
  have h₀ : ‖path x 0 p 0-χ₀‖ < 45 := by
    rw [show path x 0 p 0=(Outer.trial p x 0:ℂ) by simpa using trial_real x 0 p,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hf.signal _ (by norm_num)
  rw [sub_zero] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (path x 0 p 0) _).trans
    (by linarith only [hh,h₀,hξ])

theorem disk_node (hf : EncoderFacts n x d χ₀ c e p)
    (hl : cutPos x e-cutPos x c ≤ 12.2) (ht : |χ₀| ≤ 3.4)
    (hξ : ‖ξ‖ ≤ 3.5) :
    ‖complexBlend (cutPos x c) (cutPos x e) ξ-χ₀‖ ≤ 85 := by
  have hh := hξ.trans (by norm_num : (3.5:ℝ) ≤ 3.5)
  have hp : 0 ≤ cutPos x e-cutPos x c := by linarith only [hf.length]
  have hw := (norm_add_le (1:ℂ) ξ).trans (add_le_add le_rfl hh)
  rw [norm_one] at hw
  unfold complexBlend
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_mul,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (add_le_add hf.x₀ (div_le_div_of_nonneg_right
    (mul_le_mul hw hl hp (by norm_num)) (by norm_num))) ht).trans (by norm_num)

theorem response_bound (force : Bool) (hr : ∀ y, |receiver y| ≤ 45)
    {w : ℂ} (hw : ‖w‖ ≤ 85) (hz : ‖ξ‖ ≤ 47) (hi : |ξ.im| ≤ 1.8) :
    ‖responseC force receiver w ξ‖ < 10^5 := by
  have ha := (norm_integral_le_of_norm_le (major_integral ξ.re).1
    (.of_forall fun y => sharp_integrand force (hr y) hz hi)).trans_eq (major_integral ξ.re).2
  have hd : ‖ξ-w‖ ≤ 132 := (norm_sub_le _ _).trans ((add_le_add hz hw).trans (by norm_num))
  have hu : ‖if force then ξ-w else (ξ-w)^2‖ ≤ 132^2 := by
    split
    · exact hd.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hd _
  rw [responseC]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith only [ha,hu]

def givenRow (force : Bool) (receiver : ℝ → ℝ) (x χ₀ : ℝ) (c e : List ℤ)
    (p : Outer.Polynomial) (z : ℝ) :=
  let w := blend (cutPos x c) (cutPos x e) z-χ₀
  let u := Outer.trial p x z-χ₀
  if force then V13.Flow.rowSlope 0.04 receiver w u else V13.Flow.rowPrice 0.04 receiver w u

def holRow (force : Bool) (receiver : ℝ → ℝ) (x χ₀ : ℝ) (c e : List ℤ)
    (p : Outer.Polynomial) (ξ : ℂ) :=
  responseC force receiver (complexBlend (cutPos x c) (cutPos x e) ξ-χ₀) (path x 0 p ξ-χ₀)

theorem holRow_real (force : Bool) (receiver : ℝ → ℝ) (x χ₀ : ℝ) (c e : List ℤ)
    (p : Outer.Polynomial) (z : ℝ) :
    holRow force receiver x χ₀ c e p z = (givenRow force receiver x χ₀ c e p z:ℂ) := by
  rw [holRow,complexBlend_real,trial_real,←Complex.ofReal_sub,←Complex.ofReal_sub]
  cases force
  · exact (response_real _ _ _).2
  · exact (response_real _ _ _).1

theorem row_disk (hs : SourceDisk x d χ₀ D₀ c e p) (hf : EncoderFacts n x d χ₀ c e p)
    (hl : cutPos x e-cutPos x c ≤ 12.2) (ht : |χ₀| ≤ 3.4)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (force : Bool) :
    DiskBound (givenRow force receiver x χ₀ c e p) (holRow force receiver x χ₀ c e p) (10^5) where
  diff := by
    have h₁ := hs.holomorphic
    have h₂ : Differentiable ℂ (fun ξ => complexBlend (cutPos x c) (cutPos x e) ξ-χ₀) := by
      unfold complexBlend
      fun_prop
    apply Differentiable.differentiableOn
    unfold holRow responseC
    apply Differentiable.add
    · cases force <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
    exact (analytic_response force hm hr).comp h₁
  bound := fun _ hξ => (response_bound force hr (disk_node hf hl ht hξ)
    (path_limit hs hf hξ) (hs.signal _ hξ).le).le
  agrees := by intro z _;rw [holRow_real,Complex.ofReal_re]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinFixedCells 6631213590846d5c7178dd878e420a18b12e3441405331a4043514962c9dcd46
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}

structure FixedCell (n : ℕ) (x d χ₀ D₀ B : ℝ) (c e : List ℤ) (p : Outer.Polynomial) : Prop where
  facts : EncoderFacts n x d χ₀ c e p
  shift : |χ₀| ≤ 3.4
  length : cutPos x e-cutPos x c ≤ 12.2
  disk : SourceDisk x d χ₀ D₀ c e p
  source : DiskBound (density (cutPos x c) (cutPos x e)) (cDensity (cutPos x c) (cutPos x e)) B

theorem fixed_arc (hx : |x| ≤ 1.05) (i : Fin 12) :
    FixedCell 20 x (2/pin) ((1+x)*pin/2) 21.4 5000
      (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) := by
  have he : 2*((1+x)*pin/2)/pin-1=x := by norm_num [pin];ring
  have hf := arc_facts (θ:=(1+x)*pin/2) (by rwa [he]) i
  rw [he] at hf
  refine ⟨hf,?_,((real_arc hx).length i).2.le.trans (by norm_num),
    disk_arc hx i,density_arc hx i⟩
  exact div_bound (mul_bound (binary_sum (by norm_num : |(1:ℝ)| ≤ 1) hx)
    (by norm_num [pin,abs_div] : |pin| ≤ 3.295)) (by norm_num) (by norm_num)

theorem fixed_wide (hx : |x| ≤ 1.05) (i : Fin 13) :
    FixedCell 8 x 6.25 (0.16*x) 16.25 80
      (Outer.Wide13.cuts i.castSucc) (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) := by
  have he : 0.16*x/0.16=x := by ring
  have hf := wide_facts (θ:=0.16*x) (by rwa [he]) i
  rw [he] at hf
  exact ⟨hf,(mul_bound (by norm_num [abs_div] : |(0.16:ℝ)| ≤ 0.16) hx).trans (by norm_num),
    ((real_wide hx).length i).2.le.trans (by norm_num),disk_wide hx i,density_wide hx i⟩

theorem fixed_local (hx : |x| ≤ 1.05) (i : Fin 13) :
    FixedCell 4 x 250 (0.004*x) 15.83 60
      (Outer.Local13.cuts i.castSucc) (Outer.Local13.cuts i.succ) (Outer.Local13.cells i) :=
  ⟨local_facts hx i,(mul_bound (by norm_num [abs_div] : |(0.004:ℝ)| ≤ 0.004) hx).trans (by norm_num),
    ((real_local hx).length i).2.le.trans (by norm_num),disk_local hx i,density_local hx i⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end
end
