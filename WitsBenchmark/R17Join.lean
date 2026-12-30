/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17UpCell


public import WitsBenchmark.R17Dat



public import WitsBenchmark.E17RiskTree

/- Source module: R17LoCell -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 4: the paid amount for all gaps between two rows
and all log ratios between two columns, above the bilinear interpolation of four row values. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v a b s x y k l u θ r c t : ℝ} {m : ℕ}

/-! ### The lower chord of the main weight -/
theorem exp_two_up {z : ℝ} (h : |z| ≤ 0.04) : Real.exp z ≤ 1+z+0.51*z^2 := by
  have b := (abs_le.mp (Real.exp_bound (x:=z) (h.trans (by norm_num)) (n:=3) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have : |z|^3 ≤ 0.04*z^2 := by
    rw [pow_succ,sq_abs,mul_comm];exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  linarith only [b,this,sq_nonneg z]
theorem mean_two {L : ℝ} (hL : |L| ≤ 0.0304) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : (1-1.2e-4)*((1-θ)+θ*Real.exp L) ≤ Real.exp (θ*L) := by
  have q₀ := sub_nonneg.mpr h₁
  have a₁ : |-(θ*L)| ≤ 0.04 := by
    rw [abs_neg,abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (hL.trans (by norm_num))
  have a₂ : |(1-θ)*L| ≤ 0.04 := by
    rw [abs_mul,abs_of_nonneg q₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h₀])).trans (hL.trans (by norm_num))
  have e₁ := mul_le_mul_of_nonneg_left (exp_two_up a₁) q₀
  have e₂ := mul_le_mul_of_nonneg_left (exp_two_up a₂) h₀
  have L₂ : L^2 ≤ 0.00092416 := by
    have := pow_le_pow_left₀ (abs_nonneg L) hL 2
    rw [sq_abs] at this;norm_num at this ⊢;exact this
  have q := quarter θ
  have k : (1-θ)*Real.exp (-(θ*L))+θ*Real.exp ((1-θ)*L) ≤ 1+0.51*(1/4*0.00092416) := by
    have := mul_le_mul q L₂ (sq_nonneg L) (by norm_num)
    nlinarith only [e₁,e₂,this]
  have p := Real.exp_pos (θ*L)
  have f₁ : Real.exp (θ*L)*Real.exp (-(θ*L)) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have f₂ : Real.exp (θ*L)*Real.exp ((1-θ)*L) = Real.exp L := by rw [←Real.exp_add];ring_nf
  have := mul_le_mul_of_nonneg_left k p.le
  have e : Real.exp (θ*L)*((1-θ)*Real.exp (-(θ*L))+θ*Real.exp ((1-θ)*L)) = 1-θ+θ*Real.exp L := by linear_combination (1-θ)*f₁+θ*f₂
  rw [e] at this
  linarith only [this,p]

/-- The knot is not far outside `[0,y]`. -/
structure Win (a b s : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  ab : a ≤ b
  bb : b-a ≤ 0.01
  b₁ : b ≤ 12.1
  s₁ : -(a^2/2+1.9*a) ≤ s
  s₂ : s ≤ a^2/2+1.9*a

theorem main_chord (h : Win a b s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (1-1.2e-4)*((1-θ)*(0.4/a*nd (kv s a)*a^2)+θ*(0.4/b*nd (kv s b)*b^2)) ≤
      0.4/((1-θ)*a+θ*b)*nd (kv s ((1-θ)*a+θ*b))*((1-θ)*a+θ*b)^2 := by
  have a₀ := h.a₀
  have ab := h.ab
  have ma := Set.left_mem_Icc.mpr ab
  have mb := Set.right_mem_Icc.mpr ab
  have mx : (1-θ)*a+θ*b ∈ Icc a b := ⟨by nlinarith only [h₀,h₁,ab],by nlinarith only [h₀,h₁,ab]⟩
  have yp (y : ℝ) (hy : y ∈ Icc a b) : 0 < y := by linarith only [hy.1,a₀]
  let φ := fun y : ℝ => Real.log y-kv s y^2/2
  have d₁ (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt φ (1/y-kv s y*(1/2-s/y^2)) y := by
    have := (Real.hasDerivAt_log (yp y hy).ne').fun_sub (((kv_d s (yp y hy)).fun_pow 2).div_const 2)
    refine HasDerivAt.congr_deriv this ?_
    rw [one_div];push_cast;ring
  have d₂ (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt (fun y => 1/y-kv s y*(1/2-s/y^2)) (-(y^2)⁻¹-((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3))) y := by
    have := (hasDerivAt_inv (yp y hy).ne').fun_sub ((kv_d s (yp y hy)).fun_mul (kv_d2 s (yp y hy)))
    simpa only [one_div] using this
  have eg (y : ℝ) (hy : y ∈ Icc a b) : 0.4/y*nd (kv s y)*y^2 = 0.4*(√(2*Real.pi))⁻¹*Real.exp (φ y) := by
    have p := yp y hy
    simp only [φ]
    rw [Real.exp_sub,Real.exp_log p]
    unfold nd
    rw [Real.exp_neg]
    field_simp;(try ring)
  have cc := chord_on (f:=fun y => -φ y) (f':=fun y => -(1/y-kv s y*(1/2-s/y^2))) (f'':=fun y => -(-(y^2)⁻¹-((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3)))) (c:=0) ab
    (fun y hy => (d₁ y hy).fun_neg) (fun y hy => (d₂ y hy).fun_neg) (fun y hy => by
      have p := yp y hy
      have e : (1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3) = 1/4+3*(s/y^2)^2 := by unfold kv;field_simp;(try ring)
      beta_reduce
      rw [e]
      have : 0 < (y^2)⁻¹ := by positivity
      linarith only [this,sq_nonneg (s/y^2)]) h₀ h₁
  have mv : |φ b-φ a| ≤ 0.0304 := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=φ) (C:=3.04) (fun y hy => (d₁ y hy).hasDerivWithinAt) (fun y hy => by
      have p := yp y hy
      have y₁ := hy.2.trans h.b₁
      have y₀ := a₀.trans hy.1
      obtain ⟨w,hw⟩ : ∃ w, s = w*y^2 := ⟨s/y^2,by field_simp⟩
      have aa : a^2/2+1.9*a ≤ y^2/2+1.9*y := by nlinarith only [hy.1,a₀]
      have e : 1/y-kv s y*(1/2-s/y^2) = 1/y-y/4+s^2/y^3 := by unfold kv;field_simp;(try ring)
      rw [e,Real.norm_eq_abs]
      have s₂ : s^2 ≤ (y^2/2+1.9*y)^2 := by
        have : |s| ≤ y^2/2+1.9*y := abs_le.mpr ⟨by linarith only [h.s₁,aa],by linarith only [h.s₂,aa]⟩
        have := pow_le_pow_left₀ (abs_nonneg s) this 2
        rwa [sq_abs] at this
      have i₁ : 1/y ≤ 0.2381 := by rw [div_le_iff₀ p];linarith only [y₀]
      have i₀ : 0 < 1/y := by positivity
      have q : s^2/y^3 ≤ y/4+1.9+3.61*(1/y) := by
        rw [div_le_iff₀ (by positivity)]
        refine s₂.trans (le_of_eq ?_)
        field_simp;(try ring)
      have q₀ : 0 ≤ s^2/y^3 := by positivity
      exact abs_le.mpr ⟨by linarith only [q₀,i₀,y₁],by linarith only [q,i₁]⟩) (convex_Icc a b) ma mb
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] at this
    linarith only [this,h.bb]
  have M := mean_two mv h₀ h₁
  rw [eg a ma,eg b mb,eg _ mx]
  have K : 0 ≤ 0.4*(√(2*Real.pi))⁻¹ := by positivity
  have e₁ : Real.exp (φ b) = Real.exp (φ a)*Real.exp (φ b-φ a) := by rw [←Real.exp_add];ring_nf
  have e₂ : Real.exp (φ a)*Real.exp (θ*(φ b-φ a)) ≤ Real.exp (φ ((1-θ)*a+θ*b)) := by
    rw [←Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    beta_reduce at cc
    clear_value φ
    generalize φ ((1-θ)*a+θ*b) = X at cc ⊢
    generalize φ a = A at cc ⊢
    generalize φ b = B at cc ⊢
    rw [zero_mul,zero_mul,zero_div,add_zero] at cc
    linarith only [cc]
  have e₃ := (mul_le_mul_of_nonneg_left M (Real.exp_pos (φ a)).le).trans e₂
  have e₄ := mul_le_mul_of_nonneg_left e₃ K
  refine le_trans (le_of_eq ?_) e₄
  rw [e₁];ring

/-! ### Upper chords of the subtracted weights -/
def Par.gL (p : Par) (y : ℝ) (n : ℤ) : ℝ := «GL» p.k p.c₀ p.c₁ p.k₀ p.κ y (kx y n)
def Par.eL (p : Par) (y : ℝ) (n : ℤ) : ℝ := EL p.k (kx y n)
def Par.hL (p : Par) (y : ℝ) (n : ℤ) : ℝ := Hx p.k (y-kx y n)
def zL (y : ℝ) (n : ℤ) : ℝ := Zf (kx y n)

theorem kx_flip (y : ℝ) (n : ℤ) : y-kx y n = kx y (-n) := by unfold kx;push_cast;ring
theorem Par.gL_eq (p : Par) (y : ℝ) (n : ℤ) : p.gL y n = p.G y (-n) := by
  unfold Par.gL Par.G «GL» Gx
  rw [←kx_flip,sub_sub_cancel];ring
theorem Par.hL_eq (p : Par) (y : ℝ) (n : ℤ) : p.hL y n = p.H y (-n) := by
  unfold Par.hL Par.H
  rw [kx_flip]
theorem Par.gL_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.gL y n := by rw [Par.gL_eq];exact Par.G_nonneg o hy _
theorem Par.hL_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.hL y n := Hx_nonneg o.k₁.le _
theorem zL_nonneg (y : ℝ) (n : ℤ) : 0 ≤ zL y n := (Zf_pos _).le
theorem Par.eL_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.eL y n := add_nonneg (mul_nonneg o.k₁.le (hC_pos _).le) (Zf_pos _).le

theorem lc_Z (h : Cell a b s) : LC a b (2.56*5e-5) (fun y => Zf (kv s y)) := by
  have e := lc_exp h (c:=-2) (by norm_num) (by norm_num)
  have w := (LC.const (a:=a) (b:=b) (show (0:ℝ) < 0.0315 by norm_num)).mul (e.mul e (fun _ _ _ => (Real.exp_pos _).le)) (fun _ _ _ => by positivity)
  refine (w.mono (by norm_num)).congr fun y => ?_
  unfold Zf
  rw [←Real.exp_add];ring_nf
theorem lc_E (h : Cell a b s) (hk : 0 < k) : LC a b (2.56*5e-5) (fun y => EL k (kv s y)) := by
  have w := (LC.const (a:=a) (b:=b) (show 0 < k*0.65 by positivity)).mul (lc_exp h (c:=-1) (by norm_num) (by norm_num)) (fun _ _ _ => (Real.exp_pos _).le)
  refine ((w.mono (by norm_num)).add (lc_Z h)).congr fun y => ?_
  unfold EL hC
  rw [neg_one_mul];ring

theorem chordsL {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    let y := (1-θ)*a+θ*b
    Pw y n*(y*p.gL y n) ≤ 1.0007*((1-θ)*(Pw a n*(a*p.gL a n))+θ*(Pw b n*(b*p.gL b n))) ∧
    Pw y n*(y*p.eL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*p.eL a n))+θ*(Pw b n*(b*p.eL b n))) ∧
    Pw y n*(y*p.hL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*p.hL a n))+θ*(Pw b n*(b*p.hL b n))) ∧
    Pw y n*(y*zL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*zL a n))+θ*(Pw b n*(b*zL b n))) := by
  have P := lc_P h
  have I := lc_id h
  have h' : Cell a b (0.4*(-n:ℤ)) := by have := h.neg;rwa [show -(0.4*(n:ℝ)) = 0.4*((-n:ℤ):ℝ) by push_cast;ring] at this
  have G : LC a b (42.3*5e-5) (fun y => p.gL y n) := (lc_G o h').congr fun y => Par.gL_eq p y n
  have H : LC a b (8.6*5e-5) (fun y => p.hL y n) := (lc_H h' o.k₁).congr fun y => Par.hL_eq p y n
  have E : LC a b (2.56*5e-5) (fun y => p.eL y n) := lc_E h o.k₁
  have Z : LC a b (2.56*5e-5) (fun y => zL y n) := lc_Z h
  have y₀ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := (h.at (h.pos h₀ h₁)).1
  have y₁ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : 0 ≤ (1-θ)*a+θ*b := by linarith only [y₀ θ h₀ h₁]
  have pG (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.gL_nonneg o (y₀ θ h₀ h₁) n
  have pH (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.hL_nonneg o ((1-θ)*a+θ*b) n
  have pE (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.eL_nonneg o ((1-θ)*a+θ*b) n
  have pZ (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := zL_nonneg ((1-θ)*a+θ*b) n
  refine ⟨?_,?_,?_,?_⟩
  · exact (P.mul (I.mul G pG) (fun θ i j => mul_nonneg (y₁ θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (I.mul E pE) (fun θ i j => mul_nonneg (y₁ θ i j) (pE θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (I.mul H pH) (fun θ i j => mul_nonneg (y₁ θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  exact (P.mul (I.mul Z pZ) (fun θ i j => mul_nonneg (y₁ θ i j) (pZ θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))

/-! ### Tables and row sums -/
structure TabsL (m : ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  t₀ : LoTab 1 (fun _ => 2) (fun _ => 0) (D 0)
  t₁ : UpTab 2 1 (D 1)
  t₂ : UpTab 1 1 (D 2)
  t₃ : UpTab (m+2) 0 (D 3)
  t₄ : UpTab (m+3) 0 (D 4)
  t₅ : UpTab 2 0 (D 5)

def Par.QL (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : ℝ :=
  1.0007*(Pw y n*(y*p.gL y n))*dg D 1 i+1.0002*(Pw y n*(y*p.eL y n))*dg D 2 i+
    1.0002*(Pw y n*(y*p.hL y n))*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+1.0002*(Pw y n*(y*zL y n))*dg D 5 i

theorem termL {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : TabsL p.m D) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1) {i : ℕ} (hi : i < 1700) (ht : t = ((i:ℝ)-1000+u)/10) :
    0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*fvL p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t ≤
      (1-u)*((1-θ)*p.QL D a n i+θ*p.QL D b n i)+u*((1-θ)*p.QL D a n (i+1)+θ*p.QL D b n (i+1)) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := chordsL o h h₀ h₁
  have ya := h.a₀
  have yb : 4.2 ≤ b := h.a₀.trans h.ab
  have pa : 0 ≤ a := by linarith only [ya]
  have pb : 0 ≤ b := by linarith only [yb]
  have h₁' := sub_nonneg.mpr h₁
  have T (i' j' q : ℕ) (hT : UpTab i' j' (D q)) : mono i' j' t ≤ (1-u)*dg D q i+u*dg D q (i+1) := by rw [ht];exact hT i hi u u₀ u₁
  have Pa := Pw_nonneg ya n
  have Pb := Pw_nonneg yb n
  have Ga := Par.gL_nonneg o ya n
  have Gb := Par.gL_nonneg o yb n
  have Ea := Par.eL_nonneg o a n
  have Eb := Par.eL_nonneg o b n
  have Ha := Par.hL_nonneg o a n
  have Hb := Par.hL_nonneg o b n
  have Za := zL_nonneg a n
  have Zb := zL_nonneg b n
  have l₀ := o.l₀
  have l₁ := sub_nonneg.mpr o.l₁
  have X : (1-p.l)*mono (p.m+2) 0 t+p.l*mono (p.m+3) 0 t ≤ (1-u)*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+u*((1-p.l)*dg D 3 (i+1)+p.l*dg D 4 (i+1)) :=
    (add_le_add (mul_le_mul_of_nonneg_left (T _ _ _ hD.t₃) l₁) (mul_le_mul_of_nonneg_left (T _ _ _ hD.t₄) l₀)).trans (le_of_eq (by ring))
  have d₁ := mix_le (T _ _ _ hD.t₁) c₁ (mono_pos _ _ _).le (by positivity)
  have d₂ := mix_le (T _ _ _ hD.t₂) c₂ (mono_pos _ _ _).le (by positivity)
  have d₃ := mix_le X c₃ (by have := mono_pos (p.m+2) 0 t;have := mono_pos (p.m+3) 0 t;positivity) (by positivity)
  have d₄ := mix_le (T _ _ _ hD.t₅) c₄ (mono_pos _ _ _).le (by positivity)
  have e : 0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*fvL p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t =
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.gL ((1-θ)*a+θ*b) n)*mono 2 1 t+Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.eL ((1-θ)*a+θ*b) n)*mono 1 1 t+
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.hL ((1-θ)*a+θ*b) n)*((1-p.l)*mono (p.m+2) 0 t+p.l*mono (p.m+3) 0 t)+
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*zL ((1-θ)*a+θ*b) n)*mono 2 0 t := by
    unfold fvL Pw Par.gL Par.eL Par.hL zL;ring
  rw [e]
  refine (add_le_add (add_le_add (add_le_add d₁ d₂) d₃) d₄).trans (le_of_eq ?_)
  unfold Par.QL
  ring

/-- The two row sums; `i` is the table index of the first knot. -/
def Par.BS (p : Par) (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, p.QL D y (-z+j) (i+4*j))+18*p.QL D y (-z) i+30*p.QL D y (-z+(N-1:ℕ)) (i+4*(N-1))
def AS (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range N, (1-1.2e-4)*(Pw y (-z+j)*y^2)*dg D 0 (i+4*j)
def XL (K : ℕ) (y : ℝ) : ℝ := 0.1996*y*Real.exp (2*(((K:ℝ)-160)/10)-y^2)
/-- The value of a row at one column for the multiplier `c`. -/
def Par.V (p : Par) (D : ℕ → ℕ → ℕ) (z N N' : ℕ) (c : ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  (2*c-c^2)*AS D z N' (K+840-4*z) y-2*c*p.BS D z N (K+840-4*z) y-XL K y-farL y-5e-10

theorem farL_chord (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : farL ((1-θ)*a+θ*b) ≤ (1-θ)*farL a+θ*farL b := by
  have := (convexOn_exp).2 (mem_univ (-5*(a-4.2))) (mem_univ (-5*(b-4.2))) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1-θ)*(-5*(a-4.2))+θ*(-5*(b-4.2)) = -5*((1-θ)*a+θ*b-4.2) by ring] at this
  unfold farL
  linarith only [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 6.7e-7 by norm_num)]

theorem XL_chord {K : ℕ} (h : Cell a b 0) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    0.1994715*((1-θ)*a+θ*b)*Real.exp (2*(((K:ℝ)-160)/10+u/10)-((1-θ)*a+θ*b)^2) ≤
      (1-u)*((1-θ)*XL K a+θ*XL K b)+u*((1-θ)*XL (K+1) a+θ*XL (K+1) b) := by
  have E : LC a b (1e-4) (fun y => Real.exp (-y^2)) := by
    refine LC.expo fun θ h₀ h₁ => ?_
    have := pow_le_pow_left₀ (sub_nonneg.mpr h.ab) h.bb 2
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h₀ (sub_nonneg.mpr h₁))
    norm_num at this ⊢
    linarith only [this]
  have L := ((lc_id h).mul E (fun _ _ _ => (Real.exp_pos _).le)).chord (E:=1.0001) (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  have c := (convexOn_exp).2 (mem_univ (2*(((K:ℝ)-160)/10))) (mem_univ (2*((((K+1:ℕ):ℝ)-160)/10))) (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1-u)*(2*(((K:ℝ)-160)/10))+u*(2*((((K+1:ℕ):ℝ)-160)/10)) = 2*(((K:ℝ)-160)/10+u/10) by push_cast;ring] at c
  have y₀ : 0 ≤ (1-θ)*a+θ*b := by linarith only [(h.at (h.pos h₀ h₁)).1]
  have ya : 0 ≤ a := by linarith only [h.a₀]
  have yb : 0 ≤ b := by linarith only [h.a₀,h.ab]
  have h₁' := sub_nonneg.mpr h₁
  have u₁' := sub_nonneg.mpr u₁
  have m := mul_le_mul L c (Real.exp_pos _).le (by positivity)
  have e (x y : ℝ) : Real.exp (x-y^2) = Real.exp x*Real.exp (-y^2) := by rw [←Real.exp_add];ring_nf
  unfold XL
  simp only [e]
  have m' := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 0.1994715 by norm_num)
  refine le_trans (le_of_eq (by ring)) (m'.trans ?_)
  have q : 0 ≤ ((1-θ)*(a*Real.exp (-a^2))+θ*(b*Real.exp (-b^2)))*((1-u)*Real.exp (2*(((K:ℝ)-160)/10))+u*Real.exp (2*((((K+1:ℕ):ℝ)-160)/10))) := by positivity
  linarith only [q]

theorem low_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : TabsL p.m D) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ p.k)
    {z N N' K : ℕ} (a₀ : 4.2 ≤ a) (hab : a ≤ b) (hb : b-a ≤ 0.01) (hb' : b ≤ 12.1) (hN : 0 < N) (hz : 36 ≤ z) (hz' : 0.4*(z:ℝ) ≤ 1.34*a^2)
    (hz₀ : 4*z ≤ K+840) (hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2) (hi : K+840+4*N ≤ 1700+4*z) (hK : (K:ℝ)+1+80-160 ≤ 4*z) (hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z))
    (hN' : N' ≤ N) (hw : 0.4*(z:ℝ) ≤ a^2/2+1.9*a) (hw' : 0.4*((N':ℝ)-1-z) ≤ a^2/2+1.9*a)
    (hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z)) (hc₀ : p.c₀ ≤ 2^16) (hc₁ : p.c₁*Real.exp (p.κ*b) ≤ 2^19) (hS' : (p.m+p.l)/4+b/2 ≤ p.c₀)
    (hS : ∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x → x ≤ y+1.65 → (p.m+p.l)*hiA x-y*loB x ≤ Sx p.c₀ p.c₁ p.k₀ p.κ x) (d₀ : 0 ≤ c) (d₁ : c ≤ 1)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hy : y = (1-θ)*a+θ*b) (h : sharpPacket v Φ y r) (hr : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r) :
    (1-u)*((1-θ)*p.V D z N N' c K a+θ*p.V D z N N' c K b)+u*((1-θ)*p.V D z N N' c (K+1) a+θ*p.V D z N N' c (K+1) b) ≤ halfPaid Φ := by
  have ym : y ∈ Set.Icc a b := by rw [hy];exact ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have y₀ : 4.2 ≤ y := a₀.trans ym.1
  have yp : 0 < y := by linarith only [y₀]
  have hz1 : (36:ℝ) ≤ z := by exact_mod_cast hz
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have cN : (((-z:ℤ)+N-1:ℤ):ℝ) = N-1-z := by push_cast;ring
  have hc₁' : p.c₁*Real.exp (p.κ*y) ≤ 2^19 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ym.2 o.b₀)) o.c₁.le).trans hc₁
  have s := low_sum (β:=((K:ℝ)-160)/10+u/10) (m:=p.m) h v₀ hv hk o.k₂ y₀ (ym.2.trans hb') hr o.m₃ o.l₀ o.l₁ o.c₀.le o.c₁.le o.a₀ o.a₁ o.b₀ o.b₁ hc₀ hc₁'
    (fun x x₀ x₁ => hS y ym x x₀ (by linarith only [x₁])) (by linarith only [hS',ym.2]) d₀ d₁ (-z) N N' hN
    (by push_cast;linarith only [hK,u₁])
    (by
      unfold kx
      rw [show y/2+0.4*((-z:ℤ):ℝ)/y = (y^2/2-0.4*z)/y by push_cast;field_simp;(try ring),div_le_iff₀ yp]
      nlinarith only [hz1,sq_nonneg (y-6.25)])
    (by rw [cN];linarith only [hK',u₀])
    (by
      unfold kx
      rw [cN,show y/2+0.4*((N:ℝ)-1-z)/y = (y^2/2+0.4*((N:ℝ)-1-z))/y by field_simp;(try ring),le_div_iff₀ yp]
      exact hx y ym)
  have T (j : ℕ) (hj : j < N) : Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j) ≤
      (1-u)*((1-θ)*p.QL D a (-z+j) (K+840-4*z+4*j)+θ*p.QL D b (-z+j) (K+840-4*z+4*j))+
      u*((1-θ)*p.QL D a (-z+j) (K+840-4*z+4*j+1)+θ*p.QL D b (-z+j) (K+840-4*z+4*j+1)) := by
    unfold Tn
    rw [hy]
    have hj' : (j:ℝ) ≤ N-1 := by have : j+1 ≤ N := hj;have : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast this
                                 push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine termL o hD ⟨a₀,hab,hb,?_,?_⟩ h₀ h₁ u₀ u₁ (by omega) ?_
    · push_cast;linarith only [hz',j₀]
    · push_cast;linarith only [hM,hj']
    push_cast [Nat.cast_sub hz₀]
    ring
  have U (j : ℕ) (hj : j < N') : (1-u)*((1-θ)*((1-1.2e-4)*(Pw a (-z+j)*a^2)*dg D 0 (K+840-4*z+4*j))+θ*((1-1.2e-4)*(Pw b (-z+j)*b^2)*dg D 0 (K+840-4*z+4*j)))+
      u*((1-θ)*((1-1.2e-4)*(Pw a (-z+j)*a^2)*dg D 0 (K+840-4*z+4*j+1))+θ*((1-1.2e-4)*(Pw b (-z+j)*b^2)*dg D 0 (K+840-4*z+4*j+1))) ≤
      0.4/y*nd (kx y (-z+j))*y^2*mono 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ)) := by
    have hj' : (j:ℝ) ≤ N'-1 := by have : j+1 ≤ N' := hj;have : ((j+1:ℕ):ℝ) ≤ N' := by exact_mod_cast this
                                  push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have w := main_chord (a:=a) (b:=b) (s:=0.4*(-z+j:ℤ)) ⟨a₀,hab,hb,hb',by push_cast;linarith only [hw,j₀],by push_cast;linarith only [hw',hj']⟩ h₀ h₁
    rw [←hy] at w
    have tt := hD.t₀ (K+840-4*z+4*j) (by omega) u u₀ u₁
    have et : (((K+840-4*z+4*j:ℕ):ℝ)-1000+u)/10 = ((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ) := by push_cast [Nat.cast_sub hz₀];ring
    rw [et] at tt
    unfold psum at tt
    rw [sum_range_one] at tt
    have ya : 0 ≤ a := by linarith only [a₀]
    have yb : 0 ≤ b := by linarith only [a₀,hab]
    have h₁' := sub_nonneg.mpr h₁
    have u₁' := sub_nonneg.mpr u₁
    have M₀ := mono_pos 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ))
    have m₁ := mul_le_mul w tt (by positivity) (by have := nd_pos (kv (0.4*(-z+j:ℤ)) y);positivity)
    refine le_trans (le_of_eq ?_) m₁
    unfold Pw dg
    simp only [kx_kv]
    ring
  have S := sum_le_sum fun j hj => T j (Finset.mem_range.mp hj)
  have S' := sum_le_sum fun j hj => U j (Finset.mem_range.mp hj)
  have T₀ := T 0 hN
  have T₁ := T (N-1) (by omega)
  rw [Nat.cast_zero,add_zero,mul_zero,add_zero] at T₀
  have e₁ : (-z:ℤ)+N-1 = -z+((N-1:ℕ):ℤ) := by omega
  rw [e₁] at s
  have f := farL_chord (a:=a) (b:=b) h₀ h₁
  have g := XL_chord (K:=K) (a:=a) (b:=b) ⟨a₀,hab,hb,by nlinarith only [a₀],by nlinarith only [a₀]⟩ h₀ h₁ u₀ u₁
  rw [←hy] at f g
  simp only [sum_add_distrib,←mul_sum] at S S'
  have i₁ (j : ℕ) : K+840-4*z+4*j+1 = K+840-4*z+1+4*j := by ring
  have i₂ : K+1+840-4*z = K+840-4*z+1 := by omega
  simp only [i₁] at S S' T₁
  have A₀ : 0 ≤ 2*c-c^2 := by nlinarith only [d₀,d₁]
  have B₀ : 0 ≤ 2*c := by positivity
  have W : (∑ j ∈ Finset.range N, Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j))+18*Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z)+
      30*Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+((N-1:ℕ):ℤ)) ≤
      (1-u)*((1-θ)*p.BS D z N (K+840-4*z) a+θ*p.BS D z N (K+840-4*z) b)+u*((1-θ)*p.BS D z N (K+840-4*z+1) a+θ*p.BS D z N (K+840-4*z+1) b) := by
    unfold Par.BS
    linarith only [S,T₀,T₁]
  have W' : (1-u)*((1-θ)*AS D z N' (K+840-4*z) a+θ*AS D z N' (K+840-4*z) b)+u*((1-θ)*AS D z N' (K+840-4*z+1) a+θ*AS D z N' (K+840-4*z+1) b) ≤
      ∑ j ∈ Finset.range N', 0.4/y*nd (kx y (-z+j))*y^2*mono 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ)) := by
    unfold AS
    refine le_trans (le_of_eq ?_) S'
    simp only [mul_assoc,mul_sum]
  have w₁ := mul_le_mul_of_nonneg_left W B₀
  have w₂ := mul_le_mul_of_nonneg_left W' A₀
  unfold Par.V
  rw [i₂]
  linarith only [s,w₁,w₂,f,g]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LoKer -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 5: the weights of one row in the kernel: one lower
weight and five upper weights at each knot. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

def kZ (zc r : ℕ) : ℕ := up zc (up (up (up r r) (up r r)) (up (up r r) (up r r)))
def kE (zc f r : ℕ) : ℕ := Nat.add (up f (up r r)) (kZ zc r)
def kS (g₁ g₂ g₃ E de n e r a b : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add (Nat.add a b) (Nat.mul de n))
  (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul g₁ e) (Nat.mul g₂ (up r r))) (Nat.mul g₃ r)) 60))) E

/-- The constants of a row. -/
structure CL where
  (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ)

/-- The six weights at one knot. -/
def CL.w (o : CL) (n P p e r a b : ℕ) : ℕ → ℕ
  | 0 => Nat.shiftRight p 40
  | 1 => kw 10007 100 P (kS o.g₁ o.g₂ o.g₃ o.E o.de n e r a b)
  | 2 => kw 10002 100 P (kE o.zc o.f r)
  | 3 => kw o.c₃ 104 P (kH o.h₁ o.h₂ o.hL r e)
  | 4 => kw o.c₄ 104 P (kH o.h₁ o.h₂ o.hL r e)
  | _ => kw 10002 100 P (kZ o.zc r)

/-- The pass; in the five upper weights the last knot counts 31 times. -/
def lpL (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ p _ e r a b W₀ W₁ W₂ W₃ W₄ W₅ S => k
      (pk W₀ (Nat.shiftRight p 40))
      (pk W₁ (kw 10007 100 (Nat.mul 31 P) (kS g₁ g₂ g₃ E de 0 e r a b)))
      (pk W₂ (kw 10002 100 (Nat.mul 31 P) (kE zc f r)))
      (pk W₃ (kw c₃ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e)))
      (pk W₄ (kw c₄ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e)))
      (pk W₅ (kw 10002 100 (Nat.mul 31 P) (kZ zc r)))
      (six S (Nat.shiftRight p 40)
        (kw 10007 100 (Nat.mul 31 P) (kS g₁ g₂ g₃ E de 0 e r a b))
        (kw 10002 100 (Nat.mul 31 P) (kE zc f r))
        (kw c₃ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e))
        (kw c₄ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e))
        (kw 10002 100 (Nat.mul 31 P) (kZ zc r))))
    (fun n ih P R p q e r a b W₀ W₁ W₂ W₃ W₄ W₅ S => ih (up P R) (up R e₃) (dn p q) (dn q e₆) (up e e₁) (up r e₂) (up a e₄) (up b e₅)
      (pk W₀ (Nat.shiftRight p 40))
      (pk W₁ (kw 10007 100 P (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b)))
      (pk W₂ (kw 10002 100 P (kE zc f r)))
      (pk W₃ (kw c₃ 104 P (kH h₁ h₂ hL r e)))
      (pk W₄ (kw c₄ 104 P (kH h₁ h₂ hL r e)))
      (pk W₅ (kw 10002 100 P (kZ zc r)))
      (six S (Nat.shiftRight p 40)
        (kw 10007 100 P (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
        (kw 10002 100 P (kE zc f r))
        (kw c₃ 104 P (kH h₁ h₂ hL r e))
        (kw c₄ 104 P (kH h₁ h₂ hL r e))
        (kw 10002 100 P (kZ zc r)))) n

def CL.lp (o : CL) := lpL o.zc o.g₁ o.g₂ o.g₃ o.E o.de o.f o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅ o.e₆
def CL.go (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) : Bool :=
  o.lp k n P R p q e r a b (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) S
theorem CL.go_zero (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k 0 P R p q e r a b W S = k (pk (W 0) (o.w 0 (31*P) p e r a b 0)) (pk (W 1) (o.w 0 (31*P) p e r a b 1)) (pk (W 2) (o.w 0 (31*P) p e r a b 2))
      (pk (W 3) (o.w 0 (31*P) p e r a b 3)) (pk (W 4) (o.w 0 (31*P) p e r a b 4)) (pk (W 5) (o.w 0 (31*P) p e r a b 5))
      (six S (o.w 0 (31*P) p e r a b 0) (o.w 0 (31*P) p e r a b 1) (o.w 0 (31*P) p e r a b 2) (o.w 0 (31*P) p e r a b 3) (o.w 0 (31*P) p e r a b 4) (o.w 0 (31*P) p e r a b 5)) := rfl
theorem CL.go_succ (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k (n+1) P R p q e r a b W S = o.go k n (up P R) (up R o.e₃) (dn p q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅)
      (fun v => pk (W v) (o.w (n+1) P p e r a b v))
      (six S (o.w (n+1) P p e r a b 0) (o.w (n+1) P p e r a b 1) (o.w (n+1) P p e r a b 2) (o.w (n+1) P p e r a b 3) (o.w (n+1) P p e r a b 4) (o.w (n+1) P p e r a b 5)) := rfl

/-- What the constants bound. -/
structure CL.Ok (o : CL) (p : Par) (y z N : ℝ) : Prop where
  zc : 0.0315*2^60 ≤ (o.zc:ℝ)
  g₁ : 3.53*y*p.k*2^60 ≤ o.g₁
  g₂ : 3.5*y*p.k*2^60 ≤ o.g₂
  g₃ : 1.765*p.k*2^60 ≤ o.g₃
  E : (o.E:ℝ) ≤ p.k*(4*y+y^2+2+0.8*(N-1-z))*2^60
  de : 0.8*p.k*2^60 ≤ o.de
  f : 0.65*p.k*2^60 ≤ o.f
  h₁ : 1.765*p.k*Real.exp (y/2)*2^60 ≤ o.h₁
  h₂ : 0.65*p.k*Real.exp (-(y/2))*2^60 ≤ o.h₂
  hL : (o.hL:ℝ) ≤ 2*p.k*2^60
  c₃ : 10002*16*(1-p.l) ≤ o.c₃
  c₄ : 10002*16*p.l ≤ o.c₄
  e₁ : Real.exp (0.2/y)*2^60 ≤ o.e₁
  e₂ : Real.exp (-(0.2/y))*2^60 ≤ o.e₂
  e₃ : Real.exp (-(0.4/y)^2)*2^60 ≤ o.e₃
  e₄ : Real.exp (p.k₀*(0.4/y))*2^60 ≤ o.e₄
  e₅ : Real.exp (-(p.κ*(0.4/y)))*2^60 ≤ o.e₅
  e₆ : (o.e₆:ℝ) ≤ Real.exp (-(0.4/y)^2)*2^60

/-- What the running numbers bound at the knot `n`. -/
structure SL (p : Par) (y : ℝ) (n : ℤ) (P R p' q e r a b : ℕ) : Prop where
  P : 0.4*nd (kx y n)*(2^80/10^4) ≤ P
  R : Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2))*2^60 ≤ R
  pl : (p':ℝ) ≤ 0.99988*(0.4*nd (kx y n)*y)*2^80
  ql : (q:ℝ) ≤ Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2))*2^60
  e : Real.exp (kx y n/2)*2^60 ≤ e
  r : Real.exp (-(kx y n/2))*2^60 ≤ r
  a : p.k*p.c₀*Real.exp (-p.k₀*(y-kx y n))*2^60 ≤ a
  b : p.k*p.c₁*Real.exp (p.κ*(y-kx y n))*2^60 ≤ b

theorem nd_next (y : ℝ) (n : ℤ) : nd (kx y (n+1)) = nd (kx y n)*Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2)) := by
  unfold nd
  rw [kx_next,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem SL.next {o : CL} {p : Par} {y z N : ℝ} (hp : p.Ok) (hy : 4.2 ≤ y) (h : o.Ok p y z N) {n : ℤ} {P R p' q e r a b : ℕ} (s : SL p y n P R p' q e r a b) :
    SL p y (n+1) (up P R) (up R o.e₃) (dn p' q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) := by
  have k₁ := hp.k₁.le
  have c₀ := hp.c₀.le
  have c₁ := hp.c₁.le
  have y₀ : 0 ≤ y := by linarith only [hy]
  have n₀ := (nd_pos (kx y n)).le
  constructor
  · rw [nd_next,←mul_assoc];exact up_ok s.P s.R (by positivity) (by positivity) (Real.exp_pos _).le
  · refine le_trans (le_of_eq ?_) (up_ok s.R h.e₃ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine (dn_ok s.pl s.ql (by positivity)).trans (le_of_eq ?_)
    rw [nd_next];ring
  · refine (dn_ok s.ql h.e₆ (by positivity)).trans (le_of_eq ?_)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.e h.e₁ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.r h.e₂ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.a h.e₄ (by positivity) (by positivity) (Real.exp_pos _).le)
    rw [mul_assoc (p.k*p.c₀) (Real.exp _) (Real.exp _),←Real.exp_add,kx_next];congr 3;ring
  refine le_trans (le_of_eq ?_) (up_ok s.b h.e₅ (by positivity) (by positivity) (Real.exp_pos _).le)
  rw [mul_assoc (p.k*p.c₁) (Real.exp _) (Real.exp _),←Real.exp_add,kx_next];congr 3;ring

/-- The six real weights. -/
def Par.OL (p : Par) (y : ℝ) (n : ℤ) : ℕ → ℝ
  | 0 => (1-1.2e-4)*(Pw y n*y^2)
  | 1 => 1.0007*(Pw y n*(y*p.gL y n))
  | 2 => 1.0002*(Pw y n*(y*p.eL y n))
  | 3 => 1.0002*(Pw y n*(y*p.hL y n))*(1-p.l)
  | 4 => 1.0002*(Pw y n*(y*p.hL y n))*p.l
  | _ => 1.0002*(Pw y n*(y*zL y n))
theorem Par.QL_eq (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : p.QL D y n i = ∑ q ∈ range 5, p.OL y n (q+1)*dg D (q+1) i := by
  simp only [sum_range_succ,sum_range_zero,Par.OL]
  unfold Par.QL
  ring

theorem kZ_ok {y : ℝ} {n : ℤ} {zc r : ℕ} (hz : 0.0315*2^60 ≤ (zc:ℝ)) (s : Real.exp (-(kx y n/2))*2^60 ≤ r) : zL y n*2^60 ≤ kZ zc r := by
  have p := Real.exp_pos (-(kx y n/2))
  have h₁ := up_ok s s p.le (by positivity) p.le
  have h₂ := up_ok h₁ h₁ (by positivity) (by positivity) (by positivity)
  have h₃ := up_ok h₂ h₂ (by positivity) (by positivity) (by positivity)
  have h₄ := up_ok (A:=0.0315) (a:=zc) (K:=2^60) hz h₃ (by norm_num) (by positivity) (by positivity)
  unfold kZ
  refine le_trans (le_of_eq ?_) h₄
  unfold zL Zf
  have : Real.exp (-4*kx y n) = Real.exp (-(kx y n/2))^8 := by rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [this];ring
theorem kE_ok {o : CL} {p : Par} {y z N : ℝ} (hp : p.Ok) (h : o.Ok p y z N) {n : ℤ} {r : ℕ} (s : Real.exp (-(kx y n/2))*2^60 ≤ r) : p.eL y n*2^60 ≤ kE o.zc o.f r := by
  have k₁ := hp.k₁.le
  have h₁ := up_ok h.f (up_ok s s (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le) (by positivity) (by positivity) (by positivity)
  have h₂ := kZ_ok h.zc s
  unfold kE
  rw [Nat.add_eq,Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold Par.eL EL hC zL
  have : Real.exp (-kx y n) = Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  rw [this];ring

theorem kHL_ok {o : CL} {p : Par} {y z N : ℝ} (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {e r : ℕ} (s : Real.exp (kx y n/2)*2^60 ≤ e)
    (s' : Real.exp (-(kx y n/2))*2^60 ≤ r) : p.hL y n*2^60 ≤ kH o.h₁ o.h₂ o.hL r e := by
  have k₁ := hp.k₁.le
  have h₁ := mul_le_mul h.h₁ s' (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.h₂ s (by positivity) (Nat.cast_nonneg _)
  have h₃ : (1.765*p.k*Real.exp (y/2)*Real.exp (-(kx y n/2))+0.65*p.k*Real.exp (-(y/2))*Real.exp (kx y n/2))*2^60 ≤
      (Nat.succ (Nat.shiftRight (Nat.add (Nat.mul o.h₁ r) (Nat.mul o.h₂ e)) 60):ℕ) := by
    refine succ_shr ?_
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    linarith only [h₁,h₂]
  unfold kH
  refine le_trans ?_ (sub_real _ _)
  have e₁ : Real.exp ((y-kx y n)/2) = Real.exp (y/2)*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  have e₃ : Real.exp (-((y-kx y n)/2)) = Real.exp (-(y/2))*Real.exp (kx y n/2) := by rw [←Real.exp_add];congr 1;ring
  unfold Par.hL Hx hA
  rw [e₁,e₃]
  linarith only [h₃,h.hL]

theorem kS_ok {o : CL} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R p' q e r a b j : ℕ} (s : SL p y n P R p' q e r a b)
    (hj : (n:ℝ) = N-1-z-j) : p.gL y n*2^60 ≤ kS o.g₁ o.g₂ o.g₃ o.E o.de j e r a b := by
  have k₁ := hp.k₁.le
  have y₀ : 0 < y := by linarith only [hy]
  have h₁ := mul_le_mul h.g₁ s.e (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.g₂ (up_ok s.r s.r (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le) (by positivity) (Nat.cast_nonneg _)
  have h₃ := mul_le_mul h.g₃ s.r (by positivity) (Nat.cast_nonneg _)
  have h₄ : (3.53*y*p.k*Real.exp (kx y n/2)+3.5*y*p.k*(Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)))+1.765*p.k*Real.exp (-(kx y n/2)))*2^60 ≤
      (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.g₁ e) (Nat.mul o.g₂ (up r r))) (Nat.mul o.g₃ r)) 60):ℕ) := by
    refine succ_shr ?_
    simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul]
    linarith only [h₁,h₂,h₃]
  unfold kS
  refine le_trans ?_ (sub_real _ _)
  have h₅ := mul_le_mul_of_nonneg_right h.de (Nat.cast_nonneg (α:=ℝ) j)
  generalize Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.g₁ e) (Nat.mul o.g₂ (up r r))) (Nat.mul o.g₃ r)) 60) = X at *
  have c₂ : ((Nat.add (Nat.add (Nat.add a b) (Nat.mul o.de j)) X:ℕ):ℝ) = a+b+o.de*j+X := by simp only [Nat.add_eq,Nat.mul_eq];push_cast;rfl
  rw [c₂]
  have e₂ : Real.exp (-kx y n) = Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  have e₄ : 2*y*kx y n = y^2+0.8*n := by unfold kx;field_simp;(try ring)
  have e₅ : p.gL y n = p.k*p.c₀*Real.exp (-p.k₀*(y-kx y n))+p.k*p.c₁*Real.exp (p.κ*(y-kx y n))+
      (3.53*y*p.k*Real.exp (kx y n/2)+3.5*y*p.k*(Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)))+1.765*p.k*Real.exp (-(kx y n/2)))-p.k*(4*y+y^2+2+0.8*n) := by
    unfold Par.gL «GL» Sx hB hD
    rw [e₂]
    linear_combination -p.k*e₄
  rw [e₅,hj]
  linarith only [h₄,h₅,s.a,s.b,h.E]

/-- The direction of the bound of a slot. -/
def Bd (q : ℕ) (x : ℝ) (w : ℕ) : Prop := if q = 0 then (w:ℝ) ≤ x else x ≤ w

theorem weightsL_ok {o : CL} {p : Par} {y z N g : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R p' q e r a b j P' : ℕ} (s : SL p y n P R p' q e r a b)
    (hj : (n:ℝ) = N-1-z-j) (g₀ : 0 ≤ g) (hP : g*P = P') (v : ℕ) : Bd v ((if v = 0 then 1 else g)*p.OL y n v*2^40) (o.w j P' p' e r a b v) := by
  have y₀ : 0 < y := by linarith only [hy]
  have G₀ := Par.gL_nonneg hp hy n
  have H₀ := Par.hL_nonneg hp y n
  have E₀ := Par.eL_nonneg hp y n
  have Z₀ := zL_nonneg y n
  have P₀ := (nd_pos (kx y n)).le
  have l₀ := hp.l₀
  have l₁ := sub_nonneg.mpr hp.l₁
  have hG := kS_ok hy h hp s hj
  have hH := kHL_ok h hp s.e s.r
  have hE := kE_ok hp h s.r
  have hZ := kZ_ok h.zc s.r
  have hP' : g*(0.4*nd (kx y n))*(2^80/10^4) ≤ P' := by
    rw [←hP]
    linarith only [mul_le_mul_of_nonneg_left s.P g₀]
  have pw : Pw y n*y = 0.4*nd (kx y n) := by unfold Pw;field_simp
  have pw' (X : ℝ) : Pw y n*(y*X) = 0.4*nd (kx y n)*X := by rw [←mul_assoc,pw]
  unfold Bd CL.w
  match v with
  | 0 =>
    rw [if_pos rfl,if_pos rfl]
    refine (shr_lo _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine s.pl.trans (le_of_eq ?_)
    simp only [Par.OL]
    rw [pow_two,pw'];ring
  | 1 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok (C:=10007) (by norm_num) hP' hG (by positivity) G₀ (by norm_num) (by rw [←pw];simp only [Par.OL];ring)
  | 2 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok (C:=10002) (by norm_num) hP' hE (by positivity) E₀ (by norm_num) (by rw [←pw];simp only [Par.OL];ring)
  | 3 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok h.c₃ hP' hH (by positivity) H₀ (by positivity) (by rw [←pw];simp only [Par.OL];ring)
  | 4 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok h.c₄ hP' hH (by positivity) H₀ (by positivity) (by rw [←pw];simp only [Par.OL];ring)
  | v+5 =>
    rw [if_neg (by omega),if_neg (by omega)]
    exact kw_ok (C:=10002) (by norm_num) hP' hZ (by positivity) Z₀ (by norm_num) (by change g*(1.0002*(Pw y n*(y*zL y n)))*2^40*2^100 = _;rw [←pw];ring)

/-- The pass gives packed weights. -/
theorem goL_ok {o : CL} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (j : ℕ) {n : ℤ} {P R p' q e r a b : ℕ} (W : ℕ → ℕ) (S : ℕ), SL p y n P R p' q e r a b → (n:ℝ) = N-1-z-j → o.go k j P R p' q e r a b W S = true →
    ∃ w : ℕ → ℕ → ℕ, (∀ v i, i ≤ j → Bd v ((if v = 0 then 1 else if i = j then 31 else 1)*p.OL y (n+i) v*2^40) (w v i)) ∧
      ∃ F : ℕ → ℕ, (∀ v, F v = W v*B96^(j+1)+∑ i ∈ range (j+1), w v i*B96^(j-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (S+∑ v ∈ range 6, ∑ i ∈ range (j+1), w v i) = true
  | 0,n,P,R,p',q,e,r,a,b,W,S,s,hj,H => by
    rw [CL.go_zero,six_eq] at H
    refine ⟨fun v _ => o.w 0 (31*P) p' e r a b v,fun v i hi => ?_,fun v => pk (W v) (o.w 0 (31*P) p' e r a b v),fun v => ?_,?_⟩
    · obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [if_pos (rfl : 0 = 0),Nat.cast_zero,add_zero]
      exact weightsL_ok hy h hp s hj (by norm_num) (by push_cast;ring) v
    · simp [pk_eq]
    simpa only [sum_range_one] using! H
  | j+1,n,P,R,p',q,e,r,a,b,W,S,s,hj,H => by
    rw [CL.go_succ,six_eq] at H
    obtain ⟨w,hw,F,hF,hk⟩ := goL_ok hy h hp j _ _ (s.next hp hy h) (by push_cast at hj ⊢;linarith only [hj]) H
    refine ⟨fun v i => Nat.casesOn i (o.w (j+1) P p' e r a b v) (fun i => w v i),fun v i hi => ?_,F,fun v => ?_,?_⟩
    · cases i with
      | zero =>
        rw [if_neg (show ¬(0 = j+1) by omega),Nat.cast_zero,add_zero]
        exact weightsL_ok hy h hp s hj zero_le_one (one_mul _) v
      | succ i =>
        have := hw v i (by omega)
        have e : n+1+(i:ℤ) = n+((i+1:ℕ):ℤ) := by push_cast;ring
        rw [e] at this
        simp only [Nat.succ_eq_add_one,Nat.add_right_cancel_iff] at this ⊢
        exact this
    · rw [hF v,pk_eq,sum_range_succ' _ (j+1)]
      simp only [Nat.sub_zero,Nat.add_sub_add_right]
      change _ = _+(_+o.w (j+1) P p' e r a b v*_)
      ring
    have e : ∑ v ∈ range 6, ∑ i ∈ range (j+1+1), (Nat.casesOn i (o.w (j+1) P p' e r a b v) (fun i => w v i):ℕ) =
        ∑ v ∈ range 6, o.w (j+1) P p' e r a b v+∑ v ∈ range 6, ∑ i ∈ range (j+1), w v i := by
      rw [←sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_range_succ' _ (j+1)]
      exact add_comm _ _
    rw [e,←add_assoc]
    exact hk

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LoRow -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 6: the test of one row of lower prices. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

/-! ### Digits -/
theorem digit_gen {Q : ℕ} {T : ℕ → ℕ} (h₁ : ∀ q, T q < B96^426) (h₂ : ∀ q j, dig (T q) j ≤ 2^45) {N s : ℕ} {F : ℕ → ℕ} {w : ℕ → ℕ → ℕ} (hN : 0 < N) (hs : s+N ≤ 426)
    (hF : ∀ q, F q = ∑ i ∈ range N, w q i*B96^(N-1-i)) (hw : ∑ q ∈ range Q, ∑ i ∈ range N, w q i ≤ 2^48) :
    dig (∑ q ∈ range Q, T q*F q) (N-1+s) = ∑ q ∈ range Q, ∑ i ∈ range N, w q i*dig (T q) (i+s) := by
  have k := corr_all (b:=B96) (A:=2^45) Q (fun q j => dig (T q) j) w 426 N s hN hs (fun q j => h₂ q j)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) (by rw [B96_eq];norm_num))
  have e (q : ℕ) : T q = ∑ j ∈ range 426, dig (T q) j*B96^j := by
    have := digits_eq (b:=B96) (by rw [B96_eq];positivity) 426 (T q) (h₁ q)
    simp only [dig_eq]
    exact this
  have e₂ : ∑ q ∈ range Q, T q*F q = ∑ q ∈ range Q, (∑ j ∈ range 426, dig (T q) j*B96^j)*(∑ i ∈ range N, w q i*B96^(N-1-i)) :=
    sum_congr rfl fun q _ => by rw [hF q,←e q]
  rw [dig_eq,e₂]
  exact k

theorem tail_lt {b : ℕ} (d : ℕ → ℕ) : ∀ J : ℕ, (∀ i, i < J → d i < b) → ∑ i ∈ range J, d i*b^(J-1-i) < b^J
  | 0,_ => by simp
  | J+1,h => by
    have ih := tail_lt d J (fun i hi => h i (by omega))
    have e : ∑ i ∈ range (J+1), d i*b^(J+1-1-i) = b*∑ i ∈ range J, d i*b^(J-1-i)+d J := by
      rw [sum_range_succ,mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [show J+1-1-i = J-1-i+1 by omega,pow_succ];ring
      simp
    rw [e]
    have h₁ := h J (by omega)
    have h₂ : b*(∑ i ∈ range J, d i*b^(J-1-i)+1) ≤ b*b^J := Nat.mul_le_mul_left b ih
    rw [pow_succ,mul_comm (b^J) b]
    linarith only [h₁,h₂]
/-- The last knots of a packed row are cut off. -/
theorem cut_row {w : ℕ → ℕ} {N J : ℕ} (hJ : J ≤ N) (hw : ∀ i, i < N → w i < B96) :
    Nat.shiftRight (∑ i ∈ range N, w i*B96^(N-1-i)) (Nat.mul 96 J) = ∑ i ∈ range (N-J), w i*B96^(N-J-1-i) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hJ
  rw [Nat.add_sub_cancel]
  have e : ∑ i ∈ range (M+J), w i*B96^(M+J-1-i) = B96^J*∑ i ∈ range M, w i*B96^(M-1-i)+∑ i ∈ range J, w (M+i)*B96^(J-1-i) := by
    rw [sum_range_add,mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show M+J-1-i = J+(M-1-i) by omega,pow_add];ring
    refine sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show M+J-1-(M+i) = J-1-i by omega]
  have t := tail_lt (b:=B96) (fun i => w (M+i)) J (fun i hi => hw _ (by omega))
  have s : Nat.shiftRight (∑ i ∈ range (M+J), w i*B96^(M+J-1-i)) (Nat.mul 96 J) = (∑ i ∈ range (M+J), w i*B96^(M+J-1-i))/B96^J := by
    rw [B96_eq,←pow_mul]
    exact Nat.shiftRight_eq_div_pow _ _
  have b₀ : 0 < B96^J := by rw [B96_eq];positivity
  rw [s,e,Nat.mul_add_div b₀,Nat.div_eq_of_lt t,add_zero]

/-! ### Prices -/
/-- Eight bits. -/
def g8 (G K : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.mul 8 K)) 255
theorem g8_le (G K : ℕ) : g8 G K ≤ 255 := Nat.and_le_right
/-- One price for one multiplier. -/
def tsL (A B C T g : ℕ) : Bool := Nat.ble (Nat.add (Nat.shiftLeft T 76) (Nat.mul 125 (Nat.add (Nat.mul (Nat.mul 512 g) B) (Nat.mul 65536 C))))
  (Nat.add (Nat.mul (Nat.mul 125 A) (Nat.mul g (Nat.sub 512 g))) (Bool.rec 0 340282366920938463463374607431768211456 (Nat.beq T 0)))
/-- The part of a price that depends on the column. -/
def cX (Cc Xh ex tp K : ℕ) : ℕ := Nat.add Cc (Nat.succ (Nat.shiftRight (Nat.mul Xh (atE ex (Nat.mul 2 (Nat.sub tp K)))) 100))
/-- One leaf, for the multipliers of the two pairs of columns. -/
def prL (X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ DA DB Cc Xh ex G tp i K s m N : ℕ) : Bool := also
  (tsL (dig (px X₀ X₁ X₂ X₃ K) (Nat.add DA (Nat.shiftRight K 2))) (dig (px Y₀ Y₁ Y₂ Y₃ K) (Nat.add DB (Nat.shiftRight K 2))) (cX Cc Xh ex tp K) (leafLo s m N i) (g8 G K))
  (tsL (dig (px X₀ X₁ X₂ X₃ K) (Nat.add DA (Nat.shiftRight K 2))) (dig (px Y₀ Y₁ Y₂ Y₃ K) (Nat.add DB (Nat.shiftRight K 2))) (cX Cc Xh ex tp K) (leafLo s m N i) (g8 G (Nat.pred K)))
def mix5 (L : ℕ → ℕ → ℕ) (r F₁ F₂ F₃ F₄ F₅ : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (L 1 r) F₁) (Nat.mul (L 2 r) F₂))
  (Nat.add (Nat.mul (L 3 r) F₃) (Nat.mul (L 4 r) F₄))) (Nat.mul (L 5 r) F₅)
theorem mix5_eq (L : ℕ → ℕ → ℕ) (r : ℕ) (F : ℕ → ℕ) : mix5 L r (F 1) (F 2) (F 3) (F 4) (F 5) = ∑ q ∈ range 5, L (q+1) r*F (q+1) := by
  simp only [sum_range_succ,sum_range_zero]
  change L 1 r*F 1+L 2 r*F 2+(L 3 r*F 3+L 4 r*F 4)+L 5 r*F 5 = _
  ring
/-- All prices of the columns `lo ≤ K ≤ tp`. -/
def finL (L : ℕ → ℕ → ℕ) (DA DB J Cc Xh ex G : ℕ) (t : RT) (i lo tp F₀ F₁ F₂ F₃ F₄ F₅ S : ℕ) : Bool :=
  also (Nat.ble S 281474976710656) (
    force (Nat.shiftRight F₀ (Nat.mul 96 J)) fun H =>
    force (Nat.mul (L 0 0) H) fun X₀ => force (Nat.mul (L 0 1) H) fun X₁ => force (Nat.mul (L 0 2) H) fun X₂ => force (Nat.mul (L 0 3) H) fun X₃ =>
    force (mix5 L 0 F₁ F₂ F₃ F₄ F₅) fun Y₀ => force (mix5 L 1 F₁ F₂ F₃ F₄ F₅) fun Y₁ =>
    force (mix5 L 2 F₁ F₂ F₃ F₄ F₅) fun Y₂ => force (mix5 L 3 F₁ F₂ F₃ F₄ F₅) fun Y₃ =>
    tw lo (Nat.succ tp) (prL X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ DA DB Cc Xh ex G tp i) t 0 320)

theorem dLo_nat (T : ℕ) : (dLo T:ℝ)*2^76 = T*2^76-(Bool.rec 0 340282366920938463463374607431768211456 (Nat.beq T 0):ℕ) := by
  cases T with
  | zero =>
    change (((-4503599627370496:ℤ)):ℝ)*2^76 = ((0:ℕ):ℝ)*2^76-((340282366920938463463374607431768211456:ℕ):ℝ)
    norm_num
  | succ T =>
    have h₁ : dLo (T+1) = Int.ofNat (T+1) := by
      unfold dLo
      rw [Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le T))]
      rfl
    have h₂ : Nat.beq (T+1) 0 = false := rfl
    rw [h₁,h₂]
    change _ = _-((0:ℕ):ℝ)
    rw [Nat.cast_zero,sub_zero]
    simp

theorem tsL_ok {A B C T g : ℕ} {a b c : ℝ} (hg : g ≤ 255) (h : tsL A B C T g = true) (hA : (A:ℝ) ≤ a*2^84) (hB : b*2^84 ≤ B) (hC : c*2^84 ≤ C) :
    (dLo T:ℝ)/2097152000 ≤ (2*((g:ℝ)/256)-((g:ℝ)/256)^2)*a-2*((g:ℝ)/256)*b-c := by
  have h := le_of_ble h
  have d := dLo_nat T
  generalize (Bool.rec (motive := fun _ => ℕ) 0 340282366920938463463374607431768211456 (Nat.beq T 0) : ℕ) = z at h d
  have h : ((_:ℕ):ℝ) ≤ _ := Nat.cast_le.mpr h
  rw [Nat.add_eq,Nat.cast_add,shl_eq,Nat.add_eq] at h
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show g ≤ 512 by omega)] at h
  push_cast at h
  have g₀ : (0:ℝ) ≤ g := Nat.cast_nonneg g
  have g₁ : (g:ℝ) ≤ 255 := by exact_mod_cast hg
  have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ (g:ℝ)*(512-g) by nlinarith only [g₀,g₁])
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 512*(g:ℝ) by positivity)
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^76 by positivity)
  rw [d]
  norm_num at h h₁ h₂ hC ⊢
  linarith only [h,h₁,h₂,hC]

theorem cX_ok {Cc Xh ex tp K : ℕ} {y e : ℝ} (hE : EOK ex) (h₁ : K ≤ tp) (h₂ : tp ≤ 320) (hX : XL tp y*2^84 ≤ Xh) (y₀ : 0 ≤ y) (hc : e*2^84 ≤ Cc) :
    (XL K y+e)*2^84 ≤ cX Cc Xh ex tp K := by
  have a := (hE (2*(tp-K)) (by omega)).1
  have X₀ : 0 ≤ XL tp y := by unfold XL;positivity
  have m := mul_le_mul hX a (by positivity) (Nat.cast_nonneg _)
  have q : XL K y = XL tp y*Real.exp (-(((2*(tp-K):ℕ):ℝ)/10)) := by
    unfold XL
    rw [mul_assoc (0.1996*y),←Real.exp_add,Nat.cast_mul,Nat.cast_sub h₁]
    congr 2
    push_cast;ring
  have s : XL K y*2^84 ≤ (Nat.succ (Nat.shiftRight (Nat.mul Xh (atE ex (Nat.mul 2 (Nat.sub tp K)))) 100):ℕ) := by
    refine succ_shr ?_
    rw [Nat.mul_eq,Nat.cast_mul,q]
    refine le_trans (le_of_eq ?_) m
    ring
  unfold cX
  rw [Nat.add_eq,Nat.cast_add]
  linarith only [s,hc]

/-- First knot apart, counted 19 times in the upper weights. -/
def fstL (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) : Bool :=
  lpL zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ k n (up P R) (up R e₃) (dn p q) (dn q e₆) (up e e₁) (up r e₂) (up a e₄) (up b e₅)
      (Nat.shiftRight p 40)
      (kw 10007 100 (Nat.mul 19 P) (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
      (kw 10002 100 (Nat.mul 19 P) (kE zc f r))
      (kw c₃ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
      (kw c₄ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
      (kw 10002 100 (Nat.mul 19 P) (kZ zc r))
      (six 0 (Nat.shiftRight p 40)
        (kw 10007 100 (Nat.mul 19 P) (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
        (kw 10002 100 (Nat.mul 19 P) (kE zc f r))
        (kw c₃ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
        (kw c₄ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
        (kw 10002 100 (Nat.mul 19 P) (kZ zc r)))
def CL.fst (o : CL) := fstL o.zc o.g₁ o.g₂ o.g₃ o.E o.de o.f o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅ o.e₆
theorem CL.fst_eq (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) :
    o.fst k n P R p q e r a b = o.go k n (up P R) (up R o.e₃) (dn p q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) (o.w (n+1) (19*P) p e r a b)
      (six 0 (o.w (n+1) (19*P) p e r a b 0) (o.w (n+1) (19*P) p e r a b 1) (o.w (n+1) (19*P) p e r a b 2) (o.w (n+1) (19*P) p e r a b 3) (o.w (n+1) (19*P) p e r a b 4) (o.w (n+1) (19*P) p e r a b 5)) := rfl

theorem fstL_ok {o : CL} {p : Par} {y : ℝ} {z N : ℕ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hN : 2 ≤ N)
    {P R p' q e r a b : ℕ} (s : SL p y (-z) P R p' q e r a b) (H : o.fst k (N-2) P R p' q e r a b = true) :
    ∃ w : ℕ → ℕ → ℕ, (∀ v i, i < N → Bd v ((if v = 0 then 1 else mu N i)*p.OL y (-z+i) v*2^40) (w v i)) ∧
      ∃ F : ℕ → ℕ, (∀ v, F v = ∑ i ∈ range N, w v i*B96^(N-1-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (∑ v ∈ range 6, ∑ i ∈ range N, w v i) = true := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel,CL.fst_eq,six_eq,zero_add] at H
  have hj : (((-z:ℤ)):ℝ) = ((N+2:ℕ):ℝ)-1-z-((N+1:ℕ):ℝ) := by push_cast;ring
  obtain ⟨w,hw,F,hF,hk⟩ := goL_ok hy h hp N _ _ (s.next hp hy h) (by push_cast;ring) H
  refine ⟨fun v i => Nat.casesOn i (o.w (N+1) (19*P) p' e r a b v) (fun i => w v i),fun v i hi => ?_,F,fun v => ?_,?_⟩
  · cases i with
    | zero =>
      rw [mu,if_pos (rfl : 0 = 0),Nat.cast_zero,add_zero]
      exact weightsL_ok hy h hp s hj (by norm_num) (by push_cast;ring) v
    | succ i =>
      have := hw v i (by omega)
      have e : (-z:ℤ)+1+(i:ℤ) = -z+((i+1:ℕ):ℤ) := by push_cast;ring
      have e' : mu (N+2) (i+1) = if i = N then 31 else 1 := by
        unfold mu
        rw [if_neg (Nat.succ_ne_zero i)]
        congr 1
        exact propext (by omega)
      rw [e] at this
      rw [e']
      exact this
  · rw [hF v,sum_range_succ' _ (N+1)]
    simp only [Nat.sub_zero]
    change _ = _+o.w (N+1) (19*P) p' e r a b v*B96^(N+1)
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 2
    omega
  have e : ∑ v ∈ range 6, ∑ i ∈ range (N+2), (Nat.casesOn i (o.w (N+1) (19*P) p' e r a b v) (fun i => w v i):ℕ) =
      ∑ v ∈ range 6, o.w (N+1) (19*P) p' e r a b v+∑ v ∈ range 6, ∑ i ∈ range (N+1), w v i := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_range_succ' _ (N+1)]
    exact add_comm _ _
  rw [e]
  exact hk

/-- The prices of a row are below the row values, for the multipliers of both pairs. -/
theorem pricesL_ok {o : CL} {p : Par} {y : ℝ} {z N J lo tp i Cc Xh ex G : ℕ} {L : ℕ → ℕ → ℕ} {t : RT} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) (hN : 2 ≤ N)
    (hJ : J < N) (hL : Lit L) (hE : EOK ex) {P R p' q e r a b : ℕ} (s : SL p y (-z) P R p' q e r a b) (hz : z ≤ 210) (hM : tp/4+210-z+N ≤ 426)
    (h1 : 1 ≤ i) (hs : sgl t 0 320 = true) (h3 : tp < 320)
    (hC : (farL y+5e-10)*2^84 ≤ Cc) (hX : XL tp y*2^84 ≤ Xh)
    (H : o.fst (finL L (N-J-1+(210-z)) (N-1+(210-z)) J Cc Xh ex G t i lo tp) (N-2) P R p' q e r a b = true) :
    ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K i):ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K y ∧
      (dLo (t.at leafLo K i):ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K y := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  obtain ⟨w,hw,F,hF,hk⟩ := fstL_ok hy h hp hN s H
  unfold finL at hk
  simp only [force_eq] at hk
  obtain ⟨hS,hk⟩ := also_true hk
  have hS : ∑ v ∈ range 6, ∑ i ∈ range N, w v i ≤ 2^48 := (le_of_ble hS).trans (by norm_num)
  have hS₀ : ∑ i ∈ range N, w 0 i ≤ 2^48 := (single_le_sum (f:=fun v => ∑ i ∈ range N, w v i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < 6 by norm_num))).trans hS
  have hS₅ : ∑ v ∈ range 5, ∑ i ∈ range N, w (v+1) i ≤ 2^48 := by
    rw [sum_range_succ'] at hS
    exact (Nat.le_add_right _ _).trans hS
  have hw₀ (i : ℕ) (hi : i < N) : w 0 i < B96 := by
    refine lt_of_le_of_lt ((single_le_sum (f:=fun i => w 0 i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans hS₀) ?_
    rw [B96_eq];norm_num
  have cF := cut_row (w:=w 0) hJ.le hw₀
  rw [←hF 0] at cF
  intro K h₁ h₂
  have h₂' : K/4 ≤ tp/4 := Nat.div_le_div_right h₂
  refine tw_ok (P:=fun K x => K ≤ tp → (dLo x:ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K y ∧
      (dLo x:ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K y) leafLo i (lo0 h1) ?_ hs hk K (Nat.zero_le K) (by omega) h₁ (by omega) h₂
  intro K s m M k₁ _ hh k₂
  have k₃ : K/4 ≤ tp/4 := Nat.div_le_div_right k₂
  unfold prL at hh
  rw [px_eq (fun r => Nat.mul (L 0 r) (Nat.shiftRight (F 0) (Nat.mul 96 J))),px_eq (fun r => mix5 L r (F 1) (F 2) (F 3) (F 4) (F 5)),shr2,mix5_eq,
    show Nat.mul (L 0 (K%4)) (Nat.shiftRight (F 0) (Nat.mul 96 J)) = L 0 (K%4)*Nat.shiftRight (F 0) (Nat.mul 96 J) from rfl,cF] at hh
  have dB := digit_gen (Q:=5) (T:=fun q => L (q+1) (K%4)) (N:=N) (s:=210-z+K/4) (F:=fun q => F (q+1)) (w:=fun q => w (q+1)) (fun q => hL.size _ _) (fun q j => hL.le _ _ _)
    (by omega) (by omega) (fun q => hF (q+1)) hS₅
  have dA := digit_gen (Q:=1) (T:=fun _ => L 0 (K%4)) (N:=N-J) (s:=210-z+K/4) (F:=fun _ => ∑ i ∈ range (N-J), w 0 i*B96^(N-J-1-i)) (w:=fun _ => w 0) (fun q => hL.size _ _) (fun q j => hL.le _ _ _)
    (by omega) (by omega) (fun q => rfl) (by
      rw [sum_range_one]
      exact (sum_le_sum_of_subset (range_mono (Nat.sub_le N J))).trans hS₀)
  rw [sum_range_one,sum_range_one] at dA
  have ea : Nat.add (N-J-1+(210-z)) (K/4) = N-J-1+(210-z+K/4) := by rw [Nat.add_eq];ring
  have eb : Nat.add (N-1+(210-z)) (K/4) = N-1+(210-z+K/4) := by rw [Nat.add_eq];ring
  rw [ea,eb,dA,dB] at hh
  obtain ⟨t₁,t₂⟩ := also_true hh
  have ed (q i : ℕ) : Dl L q (K+840-4*z+4*i) = dig (L q (K%4)) (i+(210-z+K/4)) := by
    unfold Dl
    congr 2 <;> omega
  have hA : ((∑ i ∈ range (N-J), w 0 i*dig (L 0 (K%4)) (i+(210-z+K/4)):ℕ):ℝ) ≤ AS (Dl L) z (N-J) (K+840-4*z) y*2^84 := by
    unfold AS
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have := hw 0 i (by have := Finset.mem_range.mp hi;omega)
    rw [Bd,if_pos rfl,if_pos rfl] at this
    unfold dg
    rw [ed,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    simp only [Par.OL];ring
  have hB : p.BS (Dl L) z N (K+840-4*z) y*2^84 ≤ ((∑ q ∈ range 5, ∑ i ∈ range N, w (q+1) i*dig (L (q+1) (K%4)) (i+(210-z+K/4)):ℕ):ℝ) := by
    have e : p.BS (Dl L) z N (K+840-4*z) y = ∑ i ∈ range N, mu N i*p.QL (Dl L) y (-z+i) (K+840-4*z+4*i) := by
      rw [mu_sum hN]
      unfold Par.BS
      simp only [Nat.cast_zero,add_zero,mul_zero]
    rw [e,sum_comm,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Par.QL_eq,mul_sum,sum_mul,Nat.cast_sum]
    refine sum_le_sum fun q _ => ?_
    have := hw (q+1) i (Finset.mem_range.mp hi)
    rw [Bd,if_neg (Nat.succ_ne_zero q),if_neg (Nat.succ_ne_zero q)] at this
    unfold dg
    rw [ed,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
    ring
  have hC' := cX_ok (y:=y) (e:=farL y+5e-10) hE k₂ h3.le hX y₀ hC
  have e (g : ℝ) : p.V (Dl L) z N (N-J) g K y = (2*g-g^2)*AS (Dl L) z (N-J) (K+840-4*z) y-2*g*p.BS (Dl L) z N (K+840-4*z) y-(XL K y+(farL y+5e-10)) := by
    unfold Par.V;ring
  rw [e,e]
  exact ⟨tsL_ok (g8_le _ _) t₁ hA hB hC',tsL_ok (g8_le _ _) t₂ hA hB hC'⟩

/-! ### Constants of a row -/
def dL (e a d : ℕ) : ℕ := Nat.div (Nat.mul e a) d
theorem dL_ok {Y V : ℝ} {e a d : ℕ} (hd : 0 < d) (h : (e:ℝ) ≤ Y*2^160) (hV : V*d = Y*2^160*a) : (dL e a d:ℝ) ≤ V := by
  have h₁ := div_lo (Nat.mul e a) d
  have d₀ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold dL
  refine h₁.trans ?_
  rw [div_le_iff₀ d₀,hV,Nat.mul_eq,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

variable {kn C₀ C₁ kk ke lq m z N lo tp i : ℕ}
/-- All constants of a row, then the pass. `iT` is the row of the prices. -/
def rowLo (L : ℕ → ℕ → ℕ) (ex : ℕ) (t : RT) (kn C₀ C₁ kk ke lq z N J G lo tp iT i : ℕ) : Bool :=
  force (dc kn (Nat.mul 370147328 i) 10000) fun g₁ =>
  force (dc kn (Nat.mul 36700160 i) 1000) fun g₂ =>
  force (dc kn 1850736640 1000) fun g₃ =>
  force (Nat.div (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 8000 (Nat.sub N (Nat.succ z)))) (Nat.mul 1048576 kn)) 10000) fun E =>
  force (dc kn 8388608 10) fun de =>
  force (dc kn 68157440 100) fun f =>
  force (dc (exHi i 0 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140)) fun h₁ =>
  force (dc (exHi 0 i 200) (Nat.mul 65 kn) (Nat.mul 100 P140)) fun h₂ =>
  force (Nat.mul 2097152 kn) fun hL =>
  force (dc (exHi 20 0 i) 1 S100) fun e₁ =>
  force (dc (exHi 0 20 i) 1 S100) fun e₂ =>
  force (dc (exHi 0 1600 (Nat.mul i i)) 1 S100) fun e₃ =>
  force (dc (exHi (Nat.mul 10 kk) 0 i) 1 S100) fun e₄ =>
  force (dc (exHi 0 (Nat.mul 10 ke) i) 1 S100) fun e₅ =>
  force (dL (exLo 0 1600 (Nat.mul i i)) 1 S100) fun e₆ =>
  force (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
    1595772 120892581961462917470617600000000000) fun P =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100) fun R =>
  force (dL (exLo (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
    (Nat.mul 159557650784 i) 120892581961462917470617600000000000000) fun p =>
  force (dL (exLo (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100) fun q =>
  force (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100) fun e =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100) fun r =>
  force (dc (exHi 0 (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160) fun a =>
  force (dc (exHi (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) ke) 0 (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) fun b =>
  force (Nat.add 9671406556917034 (dc (exHi 2100 (Nat.mul 5 i) 100) 67 7555786372591432341913600000000)) fun Cc =>
  force (dc (exHi (Nat.mul 2000 tp) (Nat.add 320000 (Nat.mul i i)) 10000) (Nat.mul 1996 i) 75557863725914323419136000000) fun Xh =>
  fstL 36317027395115680 g₁ g₂ g₃ E de f h₁ h₂ hL (Nat.mul 10002 (Nat.sub 16 lq)) (Nat.mul 10002 lq) e₁ e₂ e₃ e₄ e₅ e₆
    (finL L (Nat.add (Nat.pred (Nat.sub N J)) (Nat.sub 210 z)) (Nat.add (Nat.pred N) (Nat.sub 210 z)) J Cc Xh ex G t iT lo tp) (Nat.sub N 2) P R p q e r a b

def cl (kn kk ke lq z N i : ℕ) : CL := ⟨36317027395115680,dc kn (Nat.mul 370147328 i) 10000,dc kn (Nat.mul 36700160 i) 1000,dc kn 1850736640 1000,
  Nat.div (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 8000 (Nat.sub N (Nat.succ z)))) (Nat.mul 1048576 kn)) 10000,
  dc kn 8388608 10,dc kn 68157440 100,dc (exHi i 0 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140),dc (exHi 0 i 200) (Nat.mul 65 kn) (Nat.mul 100 P140),Nat.mul 2097152 kn,
  Nat.mul 10002 (Nat.sub 16 lq),Nat.mul 10002 lq,dc (exHi 20 0 i) 1 S100,dc (exHi 0 20 i) 1 S100,dc (exHi 0 1600 (Nat.mul i i)) 1 S100,
  dc (exHi (Nat.mul 10 kk) 0 i) 1 S100,dc (exHi 0 (Nat.mul 10 ke) i) 1 S100,dL (exLo 0 1600 (Nat.mul i i)) 1 S100⟩

theorem exl_one {a b q : ℕ} (hq : 0 < q) (hp : b ≤ 1000*q+a) : (dL (exLo a b q) 1 S100:ℝ) ≤ Real.exp (((a:ℝ)-b)/q)*2^60 :=
  dL_ok S_pos (exLo_ok hq hp) (by rw [S100_eq];push_cast;ring)

theorem cl_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z+1 ≤ N) : (cl kn kk ke lq z N i).Ok (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) z N := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have p₁ : 0 < P140 := by unfold P140;norm_num
  have r₁ : (P140:ℝ) = 2^140 := by unfold P140;norm_num
  have a₃ := h.lq
  have l₁ : ((16-lq:ℕ):ℝ) = 16-lq := by rw [Nat.cast_sub a₃];rfl
  have kk' := h.kk
  have ke' := h.ke
  unfold pz
  constructor <;> dsimp only [cl]
  · norm_num
  · refine dc_one (by norm_num) ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine dc_one (by norm_num) ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · exact dc_one (by norm_num) (by push_cast;ring)
  · refine (div_lo _ _).trans (le_of_eq ?_)
    have : ((Nat.sub N (Nat.succ z):ℕ):ℝ) = N-(z+1) := by rw [show Nat.sub N (Nat.succ z) = N-(z+1) from rfl,Nat.cast_sub hz];push_cast;ring
    simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,this];push_cast;ring
  · exact dc_one (by norm_num) (by push_cast;ring)
  · exact dc_one (by norm_num) (by push_cast;ring)
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=(i:ℝ)/100/2) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=-((i:ℝ)/100/2)) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,l₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos i₀ i₀) (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  refine (exl_one (Nat.mul_pos i₀ i₀) (show 1600 ≤ 1000*(i*i)+0 by nlinarith only [hi])).trans (le_of_eq ?_)
  congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)

theorem sl_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) : SL (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) (-z)
    (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
      1595772 120892581961462917470617600000000000)
    (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100)
    (dL (exLo (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
      (Nat.mul 159557650784 i) 120892581961462917470617600000000000000)
    (dL (exLo (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100)
    (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100)
    (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100)
    (dc (exHi 0 (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160)
    (dc (exHi (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) ke) 0 (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have v₀ : 0 < V160 := by unfold V160;norm_num
  have hx : kx ((i:ℝ)/100) (-z) = ((i:ℝ)^2-8000*z)/(200*i) := by unfold kx;push_cast;field_simp;(try ring)
  have k₁ := h.kk
  have k₂ := h.ke
  have z₃ : i*i ≤ i*1210 := Nat.mul_le_mul_left i hi'
  have z₄ : 420*i ≤ i*i := Nat.mul_le_mul_right i hi
  have e' : (((Nat.mul 16000 (Nat.mul z (Nat.mul i i)):ℕ):ℝ)-(Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z)):ℕ))/(Nat.mul 80000 (Nat.mul i i):ℕ) =
      -((((i:ℝ)^2-8000*z)/(200*i))^2/2) := by
    simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  have q₀ : 0 < Nat.mul 80000 (Nat.mul i i) := Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)
  constructor
  · unfold nd
    rw [hx]
    have e := exHi_ok (a:=Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (b:=Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) q₀ (by
        have := Nat.mul_le_mul_right (i*i) hz
        simp only [Nat.mul_eq,Nat.add_eq];omega)
    rw [e'] at e
    have r := mul_le_mul_of_nonneg_right root_range.2 (Real.exp_pos (-((((i:ℝ)^2-8000*z)/(200*i))^2/2))).le
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 0.4 by norm_num)) (by positivity)) ?_
    exact dc_ok (by norm_num) e (by push_cast;ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [hz,hi]))
    congr 2;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  · unfold nd
    rw [hx]
    have e := exLo_ok (a:=Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (b:=Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) q₀ (by
        have h₁ := Nat.mul_le_mul hz hz
        have h₂ := Nat.mul_le_mul hi hi
        have h₃ := Nat.mul_le_mul_right (i*i) (Nat.mul_le_mul hi' hi')
        simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [h₁,h₂,h₃])
    rw [e'] at e
    have r := mul_le_mul_of_nonneg_right root_range.1 (Real.exp_pos (-((((i:ℝ)^2-8000*z)/(200*i))^2/2))).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 0.4 by norm_num))
      (show 0 ≤ (i:ℝ)/100 by positivity)) (show (0:ℝ) ≤ 0.99988 by norm_num)) (by positivity))
    refine dL_ok (by norm_num) e ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · rw [hx]
    refine (exl_one (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [hz,hi])).trans (le_of_eq ?_)
    congr 2;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine dc_ok v₀ (ex_at (Nat.mul_pos (by norm_num) i₀) (Nat.zero_le _)
      (show _ = -(pz kn C₀ C₁ kk ke lq m).k₀*((i:ℝ)/100-((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
    · unfold pz;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
    rw [V160_eq];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring
  rw [hx]
  refine dc_ok (Nat.mul_pos (by norm_num) v₀) (ex_at (Nat.mul_pos (by norm_num) i₀) (by
      have h₁ : (i*i+8000*z)*ke ≤ (i*1210+8000*100)*12 := Nat.mul_le_mul (by omega) k₂
      simp only [Nat.mul_eq,Nat.add_eq];omega)
    (show _ = (pz kn C₀ C₁ kk ke lq m).κ*((i:ℝ)/100-((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
  · unfold pz;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  rw [show ((Nat.mul 1024 V160:ℕ):ℝ) = 1024*2^160 by rw [Nat.mul_eq,Nat.cast_mul,V160_eq];norm_num];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring

theorem rowLo_ok {L : ℕ → ℕ → ℕ} {t : RT} {ex J G iT : ℕ} (h : PR kn C₀ C₁ kk ke lq m) (hL : Lit L) (hE : EOK ex) (hi₀ : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) (hN : 2 ≤ N)
    (hz₁ : z+1 ≤ N) (hJ : J < N) (hM : tp/4+210-z+N ≤ 426) (h1 : 1 ≤ iT) (hs : sgl t 0 320 = true) (h3 : tp < 320)
    (H : rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp iT i = true) :
    ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K iT):ℝ)/2097152000 ≤ (pz kn C₀ C₁ kk ke lq m).V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K ((i:ℝ)/100) ∧
      (dLo (t.at leafLo K iT):ℝ)/2097152000 ≤ (pz kn C₀ C₁ kk ke lq m).V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K ((i:ℝ)/100) := by
  unfold rowLo at H
  simp only [force_eq] at H
  have hy : 4.2 ≤ (i:ℝ)/100 := by
    have : (420:ℝ) ≤ i := by exact_mod_cast hi₀
    linarith only [this]
  refine pricesL_ok hy (cl_ok h hi₀ hi' hz₁) h.ok hN hJ hL hE (sl_ok h hi₀ hi' hz) (by omega) hM h1 hs h3 ?_ ?_ H
  · have h₁ : farL ((i:ℝ)/100)*2^84 ≤ dc (exHi 2100 (Nat.mul 5 i) 100) 67 7555786372591432341913600000000 := by
      refine dc_ok (Y:=Real.exp (-5*((i:ℝ)/100-4.2))) (by norm_num) (ex_at (by norm_num) (by omega) (by rw [Nat.mul_eq,Nat.cast_mul];push_cast;ring)) ?_
      unfold farL;push_cast;ring
    rw [Nat.add_eq,Nat.cast_add]
    have h₂ : (5e-10:ℝ)*2^84 ≤ (9671406556917034:ℕ) := by norm_num
    linarith only [h₁,h₂]
  refine dc_ok (Y:=Real.exp (2*(((tp:ℝ)-160)/10)-((i:ℝ)/100)^2)) (by norm_num) (ex_at (by norm_num) (by simp only [Nat.mul_eq,Nat.add_eq];omega) ?_) ?_
  · simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;ring
  unfold XL;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring

/-! ### Lower tables from literals -/
/-- A cell of a lower table; zeros need no test. -/
def tsZ (E F i j n D₀ D₁ : ℕ) : Bool := Bool.rec (testDn E F 1 (fun _ => i) (fun _ => j) n D₀ D₁) true (Nat.beq (Nat.add D₀ D₁) 0)
theorem tsZ_ok {E i j n D₀ D₁ : ℕ} {u : ℝ} (hT : EOK E) (hn : n < 1001) (h : tsZ E (Nat.mul 64 (Nat.add i j)) i j n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*(D₀/2^44)+u*(D₁/2^44) ≤ psum 1 (fun _ => i) (fun _ => j) (((n:ℝ)+u)/10) := by
  unfold tsZ at h
  rcases c : Nat.beq (Nat.add D₀ D₁) 0 with _|_
  · rw [c] at h
    exact testDn_ok hT (fun _ _ => le_rfl) hn h u₀ u₁
  have e : D₀+D₁ = 0 := Nat.eq_of_beq_eq_true c
  obtain rfl : D₀ = 0 := by omega
  obtain rfl : D₁ = 0 := by omega
  unfold psum
  rw [sum_range_one]
  have := mono_pos i j (((n:ℝ)+u)/10)
  simp only [Nat.cast_zero,zero_div,mul_zero,add_zero]
  exact this.le
def loTest (E i j : ℕ) (T : ℕ → ℕ) : Bool := also
  (allB 700 fun n => tsZ E (Nat.mul 64 (Nat.add i j)) i j n (Dt T (Nat.add 1000 n)) (Dt T (Nat.add 1001 n)))
  (allB 1000 fun n => tsZ E (Nat.mul 64 (Nat.add j i)) j i n (Dt T (Nat.sub 1000 n)) (Dt T (Nat.sub 999 n)))
theorem loTest_ok {E i j : ℕ} {T : ℕ → ℕ} (hE : EOK E) (h : loTest E i j T = true) : LoTab 1 (fun _ => i) (fun _ => j) (fun i => dig (T (i%4)) (i/4)) := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have h₁ := allB_ok h₁
  have h₂ := allB_ok h₂
  have e : (fun i => dig (T (i%4)) (i/4)) = Dt T := funext fun i => (Dt_eq T i).symm
  rw [e]
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := tsZ_ok hE (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,psum_neg]
    rw [show Nat.sub 1000 (999-m) = m+1 by rw [Nat.sub_eq];omega,show Nat.sub 999 (999-m) = m by rw [Nat.sub_eq];omega] at k
    linarith only [k]
  have k := tsZ_ok hE (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show Nat.add 1000 (m-1000) = m by rw [Nat.add_eq];omega,show Nat.add 1001 (m-1000) = m+1 by rw [Nat.add_eq];omega,Nat.cast_sub h] at k
  push_cast at k
  exact k
theorem packL_ok {m : ℕ} {a b c d e f : ℕ → ℕ} (ha : LoTab 1 (fun _ => 2) (fun _ => 0) (fun i => dig (a (i%4)) (i/4))) (hb : UpTab 2 1 (fun i => dig (b (i%4)) (i/4)))
    (hc : UpTab 1 1 (fun i => dig (c (i%4)) (i/4))) (hd : UpTab (m+2) 0 (fun i => dig (d (i%4)) (i/4)))
    (he : UpTab (m+3) 0 (fun i => dig (e (i%4)) (i/4))) (hf : UpTab 2 0 (fun i => dig (f (i%4)) (i/4))) : TabsL m (Dl (pack6 a b c d e f)) :=
  ⟨ha,hb,hc,hd,he,hf⟩

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Band -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh: from the tests of a band of gaps to the tables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

/-! ### Trees -/
theorem atHi_lt : ∀ (t : RT) (k i : ℕ), t.at leafHi k i ≤ 1099511627775
  | .nil,_,_ => Nat.zero_le _
  | .leaf s m N,_,i => by
    change leafHi s m N i ≤ _
    unfold leafHi
    cases Nat.ble s i
    · exact Nat.zero_le _
    exact ent_le _ _
  | .node p l r,k,i => by
    change cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i) ≤ _
    cases Nat.ble p k
    · exact atHi_lt l k i
    exact atHi_lt r k i
theorem dHi_pos {x : ℕ} (h : x ≠ 0) : dHi x = x := by
  unfold dHi
  rw [Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr h)]
  rfl
theorem dLo_pos {x : ℕ} (h : x ≠ 0) : (dLo x:ℝ) = x := by
  unfold dLo
  rw [Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr h)]
  simp
theorem zero_below {t : RT} (hg : t.good = true) {k i b : ℕ} (hib : i ≤ b) (h : t.at leafHi k b = 0) : t.at leafHi k i = 0 := by
  by_contra c
  have a := atHi_anti hg k hib
  rw [h,dHi_pos c] at a
  have := a.trans (atHi_lt t k i)
  exact absurd this (by decide)

/-- Shape of a tree: leaves stand for exactly one column and fulfil `q`. -/
def shp (q : ℕ → ℕ → Bool) (t : RT) : ℕ → ℕ → Bool := RT.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
  (fun s m _ a b => also (Nat.beq b (Nat.succ a)) (q s m)) (fun p _ _ l r a b => also (also (Nat.ble a p) (Nat.ble p b)) (also (l a p) (r p b))) t

theorem cols_of {P : ℕ → ℕ → ℕ → Prop} {q : ℕ → ℕ → Bool} {T : RT}
    (h : ∀ K s m N, q s m = true → rowTest s m N = true → K < 320 → (∀ g i, T.at g K i = g s m N i) → P K s m) :
    ∀ {t : RT} {a b : ℕ}, b ≤ 320 → shp q t a b = true → t.good = true → (∀ g K i, a ≤ K → K < b → T.at g K i = t.at g K i) → Cols P a b t
  | .nil,_,_,_,_,_,_ => .nil
  | .leaf s m N,a,b,hb,hs,hg,e => by
    obtain ⟨h₁,h₂⟩ := also_true hs
    obtain rfl : b = a+1 := Nat.eq_of_beq_eq_true h₁
    exact .leaf (h a s m N h₂ hg (by omega) (fun g i => e g a i le_rfl (Nat.lt_succ_self a)))
  | .node p l r,a,b,hb,hs,hg,e => by
    obtain ⟨h₁,h₂⟩ := also_true hs
    obtain ⟨h₃,h₄⟩ := also_true h₁
    obtain ⟨h₅,h₆⟩ := also_true h₂
    obtain ⟨g₁,g₂⟩ := also_true (show also l.good r.good = true from hg)
    have h₃ := le_of_ble h₃
    have h₄ := le_of_ble h₄
    refine .node (cols_of h (h₄.trans hb) h₅ g₁ fun g K i k₁ k₂ => ?_) (cols_of h hb h₆ g₂ fun g K i k₁ k₂ => ?_)
    · rw [e g K i k₁ (by omega)]
      change cond (Nat.ble p K) _ _ = _
      rcases c : Nat.ble p K with _|_
      · rfl
      exact absurd (le_of_ble c) (by omega)
    rw [e g K i (by omega) k₂]
    change cond (Nat.ble p K) _ _ = _
    rw [Nat.ble_eq_true_of_le k₁]
    rfl

/-! ### Upper bands -/
/-- The table is an upper bound for the gaps of one cell `[i,i+1]/100`. -/
def CellHi (t : RT) (c i : ℕ) : Prop := ∀ (K : ℕ) (Φ : Measure ℝ) (y r u : ℝ), K < 320 → t.at leafHi K i ≠ 0 → sharpPacket (vR c) Φ y r →
  (i:ℝ)/100 ≤ y → y ≤ ((i+1:ℕ):ℝ)/100 → 0 ≤ u → u ≤ 1 → r ≤ Real.exp (((K:ℝ)-160)/10+u/10) →
    halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000)

def pars (C₀ C₁ kk ke lq m : ℕ) : Bool := also (also (Nat.ble 1 C₀) (Nat.ble 1 C₁)) (also (also (Nat.ble kk 12) (Nat.ble ke 12)) (also (Nat.ble lq 16) (Nat.ble m 3)))
theorem kz_range (c : ℕ) : 0 < kz c ∧ kz c ≤ 11300000000 := by
  unfold kz
  cases Nat.ble 2 c
  · cases Nat.ble 1 c <;> exact ⟨by norm_num,by norm_num⟩
  exact ⟨by norm_num,by norm_num⟩
variable {C₀ C₁ kk ke lq m z N lo hi a b c n : ℕ} {t : RT} {L : ℕ → ℕ → ℕ}
theorem pars_ok (h : pars C₀ C₁ kk ke lq m = true) (c : ℕ) : PR (kz c) C₀ C₁ kk ke lq m := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h₂
  obtain ⟨a₁,a₂⟩ := also_true h₁
  obtain ⟨a₃,a₄⟩ := also_true h₂
  obtain ⟨a₅,a₆⟩ := also_true h₃
  exact ⟨(kz_range c).1,(kz_range c).2,le_of_ble a₁,le_of_ble a₂,le_of_ble a₃,le_of_ble a₄,le_of_ble a₅,le_of_ble a₆⟩

/-- The geometry of a mesh for the columns `lo ≤ K < hi`; `M = N-1-z`. -/
def geo (z M lo hi a b : ℕ) : Bool :=
  also (also (also (Nat.ble 420 a) (Nat.ble b 1210)) (also (Nat.ble 36 z) (Nat.ble z 100)))
  (also (also (also (Nat.ble (Nat.mul 400000 z) (Nat.mul 134 (Nat.mul a a))) (Nat.ble (Nat.mul 400000 M) (Nat.mul 134 (Nat.mul a a))))
    (also (Nat.ble (Nat.add hi (Nat.mul 4 M)) 857) (Nat.ble hi (Nat.add 80 (Nat.mul 4 z)))))
  (also (also (Nat.ble 190 (Nat.add lo (Nat.mul 4 M))) (Nat.ble hi 319))
    (also (Nat.ble (Nat.add (Nat.mul 1400 a) (Nat.mul (Nat.mul 2 (Nat.sub 700 a)) (Nat.sub b a))) (Nat.add (Nat.mul 8000 M) (Nat.mul a a)))
      (Nat.ble (Nat.add (Nat.shiftRight hi 2) (Nat.succ M)) 216))))

structure Geo (z M lo hi a b : ℕ) : Prop where
  a₀ : 420 ≤ a
  b₀ : b ≤ 1210
  z₁ : 36 ≤ z
  z₂ : z ≤ 100
  z₃ : 400000*z ≤ 134*(a*a)
  M₁ : 400000*M ≤ 134*(a*a)
  M₂ : hi+4*M ≤ 857
  h₁ : hi ≤ 80+4*z
  l₁ : 190 ≤ lo+4*M
  h₂ : hi ≤ 319
  x : 1400*a+2*(700-a)*(b-a) ≤ 8000*M+a*a
  h₃ : hi/4+(M+1) ≤ 216
theorem geo_ok {M : ℕ} (h : geo z M lo hi a b = true) : Geo z M lo hi a b := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h₂
  obtain ⟨a₁,a₂⟩ := also_true h₁
  obtain ⟨a₁,b₁⟩ := also_true a₁
  obtain ⟨a₂,b₂⟩ := also_true a₂
  obtain ⟨a₃,a₄⟩ := also_true h₂
  obtain ⟨a₃,b₃⟩ := also_true a₃
  obtain ⟨a₄,b₄⟩ := also_true a₄
  obtain ⟨a₅,a₆⟩ := also_true h₃
  obtain ⟨a₅,b₅⟩ := also_true a₅
  obtain ⟨a₆,b₆⟩ := also_true a₆
  have b₆ := le_of_ble b₆
  rw [shr2] at b₆
  exact ⟨le_of_ble a₁,le_of_ble b₁,le_of_ble a₂,le_of_ble b₂,le_of_ble a₃,le_of_ble b₃,le_of_ble a₄,le_of_ble b₄,le_of_ble a₅,le_of_ble b₅,le_of_ble a₆,b₆⟩

/-- Real consequences for one cell of the band and one pair of columns. -/
structure RG (z N K : ℕ) (a b : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  hab : a ≤ b
  hb : b-a ≤ 0.01
  hb' : b ≤ 12.1
  hz' : 0.4*(z:ℝ) ≤ 1.34*a^2
  hz₀ : 4*z ≤ K+840
  hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2
  hi : K+840+4*N ≤ 1700+4*z
  hK : (K:ℝ)+1+80-160 ≤ 4*z
  hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z)
  hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z)

theorem Geo.real {M : ℕ} (g : Geo z M lo hi a b) {i K : ℕ} (h₁ : a ≤ i) (h₂ : i < b) (k₁ : lo ≤ K) (k₂ : K < hi) :
    RG z (z+M+1) K ((i:ℝ)/100) (((i+1:ℕ):ℝ)/100) := by
  have a₀ : (420:ℝ) ≤ a := by exact_mod_cast g.a₀
  have i₀ : (a:ℝ) ≤ i := by exact_mod_cast h₁
  have i₁ : (i:ℝ)+1 ≤ b := by exact_mod_cast h₂
  have b₁ : (b:ℝ) ≤ 1210 := by exact_mod_cast g.b₀
  have eN : (((z+M+1:ℕ):ℝ)-1-z) = M := by push_cast;ring
  have sq : (a:ℝ)*a ≤ i*i := mul_le_mul i₀ i₀ (by positivity) (by positivity)
  have z₃ : 400000*(z:ℝ) ≤ 134*(a*a) := by exact_mod_cast g.z₃
  have M₁ : 400000*(M:ℝ) ≤ 134*(a*a) := by exact_mod_cast g.M₁
  have l₁ : (190:ℝ) ≤ lo+4*M := by exact_mod_cast g.l₁
  have h₁' : ((hi:ℕ):ℝ) ≤ 80+4*z := by exact_mod_cast g.h₁
  have k₁' : (lo:ℝ) ≤ K := by exact_mod_cast k₁
  have k₂' : (K:ℝ)+1 ≤ hi := by exact_mod_cast k₂
  have m₂ := g.M₂
  have hh := g.h₂
  have z₁ := g.z₁
  have z₂ := g.z₂
  constructor
  · linarith only [a₀,i₀]
  · push_cast;linarith only
  · push_cast;linarith only
  · push_cast;linarith only [i₁,b₁]
  · rw [div_pow,pow_two];linarith only [z₃,sq]
  · omega
  · rw [eN,div_pow,pow_two];linarith only [M₁,sq]
  · omega
  · linarith only [h₁',k₂']
  · rw [eN];linarith only [l₁,k₁']
  intro y hy
  rw [eN]
  have x := g.x
  have y₀ : (a:ℝ)/100 ≤ y := le_trans (by linarith only [i₀]) hy.1
  have y₁ : y ≤ (b:ℝ)/100 := hy.2.trans (by push_cast;linarith only [i₁])
  have x' : 1400*(a:ℝ)+2*((700-a:ℕ):ℝ)*((b-a:ℕ):ℝ) ≤ 8000*M+a*a := by exact_mod_cast x
  have e₁ : ((b-a:ℕ):ℝ) = b-a := Nat.cast_sub (by omega)
  have e₂ : (700:ℝ)-a ≤ ((700-a:ℕ):ℝ) := by
    rcases le_total a 700 with q|q
    · rw [Nat.cast_sub q];push_cast;exact le_rfl
    rw [Nat.sub_eq_zero_of_le q];have : (700:ℝ) ≤ a := by exact_mod_cast q
    push_cast;linarith only [this]
  rw [e₁] at x'
  have p : (7-(a:ℝ)/100)*(y-(a:ℝ)/100) ≤ ((700-a:ℕ):ℝ)/100*(((b:ℝ)-a)/100) := by
    refine (mul_le_mul_of_nonneg_right (show 7-(a:ℝ)/100 ≤ ((700-a:ℕ):ℝ)/100 by linarith only [e₂]) (sub_nonneg.mpr y₀)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [y₁]) (by positivity)
  nlinarith only [p,x',sq_nonneg (y-(a:ℝ)/100)]

/-- No value outside the window at the last row. -/
def covU (t : RT) (lo hi b : ℕ) : Bool := also (tw 0 lo (fun _ s m N => Nat.beq (leafHi s m N b) 0) t 0 320) (tw hi 320 (fun _ s m N => Nat.beq (leafHi s m N b) 0) t 0 320)
theorem covU_ok (hs : sgl t 0 320 = true) (hg : t.good = true) (h : covU t lo hi b = true) (hb : 1 ≤ b) {K i : ℕ} (hK : K < 320) (hib : i ≤ b)
    (hn : t.at leafHi K i ≠ 0) : lo ≤ K ∧ K < hi := by
  obtain ⟨h₁,h₂⟩ := also_true h
  constructor
  · by_contra q
    exact hn (zero_below hg hib (tw_ok (P:=fun _ x => x = 0) leafHi b (hi0 hb) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h₁ K (Nat.zero_le K) hK (Nat.zero_le K) (not_le.mp q)))
  by_contra q
  exact hn (zero_below hg hib (tw_ok (P:=fun _ x => x = 0) leafHi b (hi0 hb) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h₂ K (Nat.zero_le K) hK (not_lt.mp q) hK))

theorem k_ok (c C₀ C₁ kk ke lq m : ℕ) : vR c/(1-vR c/2) ≤ (pz (kz c) C₀ C₁ kk ke lq m).k := by
  obtain ⟨_,_,h⟩ := class_ok c
  unfold pz
  rw [le_div_iff₀ (by positivity)]
  exact h

theorem band_hi {M : ℕ} (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hT : Tabs m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo hi a b = true) (hF : fit (Nat.add (Nat.mul 16 m) lq) a b C₀ C₁ kk ke n = true) (hC : covU t lo hi b = true)
    (hR : ∀ i, a ≤ i → i ≤ b → rowUp L t (kz c) C₀ C₁ kk ke lq z (z+M+1) lo hi i = true) : ∀ i, a ≤ i → i < b → CellHi t c i := by
  intro i ha hb K Φ y r u hK hn hp y₀ y₁ u₀ u₁ hr
  have P := pars_ok hP c
  have G := geo_ok hG
  have ga := G.a₀
  have gb := G.b₀
  have gz := G.z₁
  have gz' := G.z₂
  have g3 := G.h₃
  have gh := G.h₂
  obtain ⟨k₁,k₂⟩ := covU_ok hs hg hC (by omega) hK hb.le hn
  have g := G.real ha hb k₁ k₂
  obtain ⟨v₀,v₁,_⟩ := class_ok c
  have ho (j : ℕ) (hj : j ≤ b) : t.at leafHi hi j = 0 := by
    by_contra q
    exact absurd (covU_ok hs hg hC (by omega) (by omega) hj q).2 (lt_irrefl _)
  have row (j : ℕ) (h₁ : a ≤ j) (h₂ : j ≤ b) := rowUp_ok (m:=m) P hL (by omega) (by omega) gz' (by omega) (by omega) (by omega) hs (by omega) (ho j h₂) (hR j h₁ h₂)
  have hS : ∀ y ∈ Set.Icc ((i:ℝ)/100) (((i+1:ℕ):ℝ)/100), ∀ x, 0 ≤ x → x ≤ y+1.65 →
      ((pz (kz c) C₀ C₁ kk ke lq m).m+(pz (kz c) C₀ C₁ kk ke lq m).l)*hiA x-y*loB x ≤
        Sx (pz (kz c) C₀ C₁ kk ke lq m).c₀ (pz (kz c) C₀ C₁ kk ke lq m).c₁ (pz (kz c) C₀ C₁ kk ke lq m).k₀ (pz (kz c) C₀ C₁ kk ke lq m).κ x := by
    intro y hy x x₀ x₁
    have := fit_ok P.kk hF y ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)).trans hy.1,hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num))⟩ x x₀ x₁
    have e : ((Nat.add (Nat.mul 16 m) lq:ℕ):ℝ)/16 = m+lq/16 := by rw [Nat.add_eq,Nat.mul_eq];push_cast;ring
    rw [e] at this
    exact this
  have θ₀ : 0 ≤ 100*y-i := by linarith only [y₀]
  have θ₁ : 100*y-i ≤ 1 := by push_cast at y₁;linarith only [y₁]
  have key := up_cell P.ok hT v₀ v₁ (k_ok c C₀ C₁ kk ke lq m) g.a₀ g.hab g.hb g.hb' (by omega) gz g.hz' g.hz₀ g.hM g.hi g.hK g.hK' g.hx hS θ₀ θ₁ u₀ u₁
    (show y = _ by push_cast;ring) hp hr
  have s₁ := row i ha hb.le K k₁ k₂.le
  have s₂ := row (i+1) (by omega) hb K k₁ k₂.le
  have s₃ := row i ha hb.le (K+1) (by omega) k₂
  have s₄ := row (i+1) (by omega) hb (K+1) (by omega) k₂
  have A (K : ℕ) : (dHi (t.at leafHi K (i+1)):ℝ)/2097152000 ≤ (dHi (t.at leafHi K i):ℝ)/2097152000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast atHi_anti hg K (Nat.le_succ i)) (by norm_num)
  have s₂ := s₂.trans (A K)
  have s₄ := s₄.trans (A (K+1))
  have ek : K+1+840-4*z = K+840-4*z+1 := by have := g.hz₀;omega
  rw [ek] at s₃ s₄
  refine key.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr u₁)) (mul_le_mul_of_nonneg_left ?_ u₀))
  · have h₁ := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr θ₁)
    have h₂ := mul_le_mul_of_nonneg_left s₂ θ₀
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_left s₃ (sub_nonneg.mpr θ₁)
  have h₂ := mul_le_mul_of_nonneg_left s₄ θ₀
  linarith only [h₁,h₂]

theorem leafHi_ne {s m N i : ℕ} (h : rowTest s m N = true) (hi : s ≤ i) : leafHi s m N i ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv : leafHi s m N i = ent N (min i m-s) := by
    rw [leafHi,Nat.ble_eq_true_of_le hi]
    rcases hb : Nat.ble i m with _|_
    · rw [min_eq_right (not_ble hb)];rfl
    rw [min_eq_left (le_of_ble hb)];rfl
  rw [hv]
  have := h₃ (min i m-s) (m-s) (by omega) le_rfl
  omega
theorem leafHi_top {s m N : ℕ} (hs : s ≤ 1209) (hm : m ≤ 1209) : leafHi s m N 1210 = leafHi s m N 1209 := by
  rw [leafHi,leafHi,Nat.ble_eq_true_of_le hs,Nat.ble_eq_true_of_le (show s ≤ 1210 by omega)]
  have e : Nat.ble 1210 m = false := by
    rcases h : Nat.ble 1210 m with _|_
    · rfl
    exact absurd (le_of_ble h) (by omega)
  rw [e]
  rcases h : Nat.ble 1209 m with _|_
  · rfl
  have := le_of_ble h
  obtain rfl : m = 1209 := by omega
  rfl

def shH (s m : ℕ) : Bool := also (Nat.ble 420 s) (also (Nat.ble s 1209) (Nat.ble m 1209))
theorem atHi_top : ∀ {t : RT} {a b : ℕ}, shp shH t a b = true → ∀ K, t.at leafHi K 1209 = t.at leafHi K 1210
  | .nil,_,_,_,_ => rfl
  | .leaf s m N,_,_,h,_ => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨_,h₂⟩ := also_true h₂
    obtain ⟨h₁,h₂⟩ := also_true h₂
    exact (leafHi_top (le_of_ble h₁) (le_of_ble h₂)).symm
  | .node p l r,_,_,h,K => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    change cond (Nat.ble p K) (r.at leafHi K 1209) (l.at leafHi K 1209) = cond (Nat.ble p K) (r.at leafHi K 1210) (l.at leafHi K 1210)
    cases Nat.ble p K
    · exact atHi_top h₁ K
    exact atHi_top h₂ K
theorem hiOK (hg : t.good = true) (hs : shp shH t 0 320 = true) (h0 : ∀ i, t.at leafHi 0 i = 0) (h : ∀ i, 420 ≤ i → i < 1210 → CellHi t c i) : HiOK t c := by
  refine ⟨hg,cols_of (fun K s m N hq hr hK e => ?_) le_rfl hs hg fun _ _ _ _ _ => rfl,h0⟩
  obtain ⟨q₁,q₂⟩ := also_true hq
  obtain ⟨q₂,q₃⟩ := also_true q₂
  have q₃ := le_of_ble q₃
  have q₁ := le_of_ble q₁
  have q₂ := le_of_ble q₂
  intro Φ y r u hp hy hy' u0 u1 hre i hi
  have y₀ : 0 ≤ y := le_trans (by positivity) hy
  have hre : r ≤ Real.exp (((K:ℝ)-160)/10+u/10) := by exact_mod_cast hre
  have fin (j : ℕ) (hj : i ≤ j) (X : halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K j):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) j):ℝ)/2097152000)) :
      halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000) :=
    X.trans (mixR u0 u1 (by exact_mod_cast atHi_anti hg K hj) (by exact_mod_cast atHi_anti hg (K+1) hj))
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j = ⌊100*y⌋₊ := ⟨_,rfl⟩
  have j₀ : (j:ℝ) ≤ 100*y := by rw [hj];exact Nat.floor_le (by positivity)
  have j₁ : 100*y < j+1 := by rw [hj];exact Nat.lt_floor_add_one _
  have j₂ : s ≤ j := by rw [hj];exact Nat.le_floor (by linarith only [hy])
  have j₃ : i ≤ j := by rw [hj];exact Nat.le_floor (by linarith only [hi])
  have j₄ : j ≤ 1210 := by
    have : (j:ℝ) ≤ 1210 := by linarith only [j₀,hy']
    exact_mod_cast this
  rcases Nat.lt_or_eq_of_le j₄ with k|rfl
  · exact fin j j₃ (h j (by omega) k K Φ y r u hK (by rw [e];exact leafHi_ne hr j₂) hp (by linarith only [j₀]) (by push_cast;linarith only [j₁]) u0 u1 hre)
  have key := h 1209 (by norm_num) (by norm_num) K Φ y r u hK (by rw [e];exact leafHi_ne hr (by omega)) hp (by push_cast at j₀ ⊢;linarith only [j₀]) (by push_cast;linarith only [hy']) u0 u1 hre
  rw [atHi_top hs K,atHi_top hs (K+1)] at key
  exact fin 1210 j₃ key

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17BandLo -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side: from the tests of a band of gaps to the tables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000
variable {C₀ C₁ kk ke lq m z N lo tp a b c n ex J G : ℕ} {t : RT} {L : ℕ → ℕ → ℕ}

/-- The table is a lower bound for the gaps of one cell `[i-1,i]/100`. -/
def CellLo (t : RT) (c i : ℕ) : Prop := ∀ (K : ℕ) (Φ : Measure ℝ) (y r u : ℝ), K < 320 → t.at leafLo K i ≠ 0 → sharpPacket (vR c) Φ y r →
  (i:ℝ)/100-1/100 ≤ y → y ≤ (i:ℝ)/100 → 0 ≤ u → u ≤ 1 → Real.exp (((K:ℝ)-160)/10+u/10) ≤ r →
    (1-u)*((dLo (t.at leafLo K i):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) i):ℝ)/2097152000) ≤ halfPaid Φ

/-- Further conditions on the lower side. -/
def geL (C₀ C₁ ke M16 z M J a b : ℕ) : Bool := also (also (also (Nat.ble J M) (Nat.ble (Nat.mul 8000 z) (Nat.add (Nat.mul a a) (Nat.mul 380 a))))
  (Nat.ble (Nat.mul 8000 M) (Nat.add (Nat.add (Nat.mul a a) (Nat.mul 380 a)) (Nat.mul 8000 J))))
  (also (also (Nat.ble C₀ 68719476736) (Nat.ble (Nat.mul (exHi (Nat.mul ke b) 0 400) C₁) 822752278660603021077484591278675252491367932816789931674304512))
    (Nat.ble (Nat.mul 1048576 (Nat.add (Nat.mul 50 M16) (Nat.mul 16 b))) (Nat.mul 3200 C₀)))

structure GL' (C₀ C₁ ke M16 z M J a b : ℕ) : Prop where
  j : J ≤ M
  w₁ : 8000*z ≤ a*a+380*a
  w₂ : 8000*M ≤ a*a+380*a+8000*J
  c₀ : C₀ ≤ 68719476736
  c₁ : exHi (ke*b) 0 400*C₁ ≤ 2^209
  s : 1048576*(50*M16+16*b) ≤ 3200*C₀
theorem geL_ok {M16 M : ℕ} (h : geL C₀ C₁ ke M16 z M J a b = true) : GL' C₀ C₁ ke M16 z M J a b := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₁,h₃⟩ := also_true h₁
  obtain ⟨h₁,h₄⟩ := also_true h₁
  obtain ⟨h₂,h₅⟩ := also_true h₂
  obtain ⟨h₂,h₆⟩ := also_true h₂
  exact ⟨le_of_ble h₁,le_of_ble h₄,le_of_ble h₃,le_of_ble h₂,(le_of_ble h₆).trans (by norm_num),le_of_ble h₅⟩

/-- No value below the window at the first row above `a`. -/
def covL (t : RT) (lo a : ℕ) : Bool := tw 0 lo (fun _ s m N => Nat.beq (leafLo s m N (Nat.succ a)) 0) t 0 320
/-- Above the window the values are at most the value of the last column. -/
def domL (t : RT) (tp i : ℕ) : Bool := force (t.at leafLo tp i) fun T => tw (Nat.succ tp) 320 (fun _ s m N => Nat.ble (leafLo s m N i) T) t 0 320

theorem band_lo {M : ℕ} (h9 : ∀ i, t.at leafLo 320 i = 0) (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hE : EOK ex) (hT : TabsL m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo tp a b = true) (hH : geL C₀ C₁ ke (Nat.add (Nat.mul 16 m) lq) z M J a b = true) (hlt : Nat.ble (Nat.succ lo) tp = true)
    (hF : fit (Nat.add (Nat.mul 16 m) lq) a b C₀ C₁ kk ke n = true) (hC : covL t lo a = true)
    (hD : ∀ i, a < i → i ≤ b → domL t tp i = true)
    (hR₀ : rowLo L ex t (kz c) C₀ C₁ kk ke lq z (z+M+1) J G lo tp (a+1) a = true)
    (hR : ∀ i, a < i → i ≤ b → rowLo L ex t (kz c) C₀ C₁ kk ke lq z (z+M+1) J G lo tp i i = true) : ∀ i, a < i → i ≤ b → CellLo t c i := by
  intro i ha hb
  have P := pars_ok hP c
  have Ge := geo_ok hG
  have Hh := geL_ok hH
  have ga := Ge.a₀
  have gb := Ge.b₀
  have gz := Ge.z₁
  have gz' := Ge.z₂
  have g3 := Ge.h₃
  have gh := Ge.h₂
  have jM := Hh.j
  have hlt : lo+1 ≤ tp := le_of_ble hlt
  obtain ⟨v₀,v₁,_⟩ := class_ok c
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have row₁ := rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) (hR (j+1) ha hb)
  have row₀ : ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (pz (kz c) C₀ C₁ kk ke lq m).V (Dl L) z (z+M+1) (z+M+1-J) ((g8 G K:ℝ)/256) K ((j:ℝ)/100) ∧
      (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (pz (kz c) C₀ C₁ kk ke lq m).V (Dl L) z (z+M+1) (z+M+1-J) ((g8 G (Nat.pred K):ℝ)/256) K ((j:ℝ)/100) := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with q|rfl
    · have R := rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) (hR j q (by omega))
      intro K k₁ k₂
      obtain ⟨r₁,r₂⟩ := R K k₁ k₂
      have A : (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (dLo (t.at leafLo K j):ℝ)/2097152000 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        have := atLo_anti hg K (Nat.le_succ j)
        by_cases z : t.at leafLo K j = 0
        · rw [z] at this ⊢
          rw [Nat.le_zero.mp this]
        rw [dLo_pos z]
        exact dLo_le this
      exact ⟨A.trans r₁,A.trans r₂⟩
    exact rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) hR₀
  have cell (K : ℕ) (k₁ : lo ≤ K) (k₂ : K < tp) (Φ : Measure ℝ) (y r u : ℝ) (hp : sharpPacket (vR c) Φ y r)
      (y₀ : ((j+1:ℕ):ℝ)/100-1/100 ≤ y) (y₁ : y ≤ ((j+1:ℕ):ℝ)/100) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hr : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r) :
      (1-u)*((dLo (t.at leafLo K (j+1)):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) (j+1)):ℝ)/2097152000) ≤ halfPaid Φ := by
    have ja : a ≤ j := by omega
    have jb : j < b := by omega
    have g := Ge.real ja jb k₁ k₂
    have aj : (a:ℝ) ≤ j := by exact_mod_cast ja
    have bj : (j:ℝ)+1 ≤ b := by exact_mod_cast jb
    have a₀ : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have b₁ : (b:ℝ) ≤ 1210 := by exact_mod_cast gb
    have hS : ∀ y ∈ Set.Icc ((j:ℝ)/100) (((j+1:ℕ):ℝ)/100), ∀ x, 0 ≤ x → x ≤ y+1.65 →
        ((pz (kz c) C₀ C₁ kk ke lq m).m+(pz (kz c) C₀ C₁ kk ke lq m).l)*hiA x-y*loB x ≤
          Sx (pz (kz c) C₀ C₁ kk ke lq m).c₀ (pz (kz c) C₀ C₁ kk ke lq m).c₁ (pz (kz c) C₀ C₁ kk ke lq m).k₀ (pz (kz c) C₀ C₁ kk ke lq m).κ x := by
      intro y hy x x₀ x₁
      have := fit_ok P.kk hF y ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ja) (by norm_num)).trans hy.1,hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast jb) (by norm_num))⟩ x x₀ x₁
      have e : ((Nat.add (Nat.mul 16 m) lq:ℕ):ℝ)/16 = m+lq/16 := by rw [Nat.add_eq,Nat.mul_eq];push_cast;ring
      rw [e] at this
      exact this
    have y₀ : (j:ℝ)/100 ≤ y := by push_cast at y₀;linarith only [y₀]
    have θ₀ : 0 ≤ 100*y-j := by linarith only [y₀]
    have θ₁ : 100*y-j ≤ 1 := by push_cast at y₁;linarith only [y₁]
    have g₀ : (0:ℝ) ≤ (g8 G K:ℝ)/256 := by positivity
    have g₁ : (g8 G K:ℝ)/256 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      have : ((g8 G K:ℕ):ℝ) ≤ 255 := by exact_mod_cast g8_le G K
      linarith only [this]
    have sq : (a:ℝ)*a+380*a ≤ j*j+380*j := by nlinarith only [aj,a₀]
    have w₁ : 0.4*(z:ℝ) ≤ ((j:ℝ)/100)^2/2+1.9*((j:ℝ)/100) := by
      have : 8000*(z:ℝ) ≤ a*a+380*a := by exact_mod_cast Hh.w₁
      rw [div_pow,pow_two];linarith only [this,sq]
    have w₂ : 0.4*(((z+M+1-J:ℕ):ℝ)-1-z) ≤ ((j:ℝ)/100)^2/2+1.9*((j:ℝ)/100) := by
      have : 8000*(M:ℝ) ≤ a*a+380*a+8000*J := by exact_mod_cast Hh.w₂
      rw [Nat.cast_sub (by omega),div_pow,pow_two];push_cast;linarith only [this,sq]
    have hc₀ : (C₀:ℝ)/2^20 ≤ 2^16 := by
      have : (C₀:ℝ) ≤ 68719476736 := by exact_mod_cast Hh.c₀
      rw [div_le_iff₀ (by positivity)];norm_num at this ⊢;exact_mod_cast this
    have hc₁ : (C₁:ℝ)/2^30*Real.exp ((ke:ℝ)/4*(((j+1:ℕ):ℝ)/100)) ≤ 2^19 := by
      have h₁ : ((exHi (ke*b) 0 400:ℕ):ℝ)*C₁ ≤ 2^209 := by exact_mod_cast Hh.c₁
      have h₂ := exHi_ok (a:=ke*b) (b:=0) (q:=400) (by norm_num) (by have := Nat.mul_le_mul P.ke gb;omega)
      have h₃ : Real.exp ((ke:ℝ)/4*(((j+1:ℕ):ℝ)/100)) ≤ Real.exp ((((ke*b:ℕ):ℝ)-(0:ℕ))/(400:ℕ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left bj (Nat.cast_nonneg (α:=ℝ) ke)
        push_cast;linarith only [this]
      have h₄ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ 2^160 by positivity)).trans h₂) (Nat.cast_nonneg (α:=ℝ) C₁)
      have h₅ := h₄.trans h₁
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^160 by positivity)
      norm_num at h₅ ⊢
      linarith only [h₅]
    have hs' : ((m:ℝ)+(lq:ℝ)/16)/4+((j+1:ℕ):ℝ)/100/2 ≤ (C₀:ℝ)/2^20 := by
      have : 1048576*(50*(16*(m:ℝ)+lq)+16*b) ≤ 3200*C₀ := by exact_mod_cast Hh.s
      rw [le_div_iff₀ (by positivity)];push_cast;norm_num;linarith only [this,bj]
    have key := low_cell P.ok hT v₀ v₁ (k_ok c C₀ C₁ kk ke lq m) (N':=z+M+1-J) g.a₀ g.hab g.hb g.hb' (by omega) gz g.hz' g.hz₀ g.hM g.hi g.hK g.hK' (Nat.sub_le _ _)
      w₁ w₂ g.hx hc₀ hc₁ hs' hS g₀ g₁ θ₀ θ₁ u₀ u₁ (show y = _ by push_cast;ring) hp hr
    have s₁ := (row₀ K k₁ k₂.le).1
    have s₂ := (row₁ K k₁ k₂.le).1
    have s₃ := (row₀ (K+1) (by omega) k₂).2
    have s₄ := (row₁ (K+1) (by omega) k₂).2
    rw [show Nat.pred (K+1) = K from rfl] at s₃ s₄
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr u₁)) (mul_le_mul_of_nonneg_left ?_ u₀)) key
    · have h₁ := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr θ₁)
      have h₂ := mul_le_mul_of_nonneg_left s₂ θ₀
      linarith only [h₁,h₂]
    have h₁ := mul_le_mul_of_nonneg_left s₃ (sub_nonneg.mpr θ₁)
    have h₂ := mul_le_mul_of_nonneg_left s₄ θ₀
    linarith only [h₁,h₂]
  intro K Φ y r u hK hn hp y₀ y₁ u₀ u₁ hr
  have k₁ : lo ≤ K := by
    refine Nat.le_of_not_gt fun q => ?_
    have z₀ := tw_ok (P:=fun _ x => x = 0) leafLo (Nat.succ a) (lo0 (Nat.succ_pos a)) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs hC K (Nat.zero_le K) hK (Nat.zero_le K) q
    have := atLo_anti hg K (show Nat.succ a ≤ j+1 from ha)
    rw [z₀] at this
    exact hn (Nat.le_zero.mp this)
  rcases Nat.lt_or_ge K tp with k₂|k₂
  · exact cell K k₁ k₂ Φ y r u hp y₀ y₁ u₀ u₁ hr
  have dm (K' : ℕ) (h₁ : tp ≤ K') (h₂ : K' ≤ 320) : t.at leafLo K' (j+1) ≤ t.at leafLo tp (j+1) := by
    rcases Nat.lt_or_eq_of_le h₂ with q|rfl
    · rcases Nat.lt_or_eq_of_le h₁ with q'|rfl
      · have d := hD (j+1) ha hb
        rw [domL,force_eq] at d
        exact tw_ok (P:=fun _ x => x ≤ t.at leafLo tp (j+1)) leafLo (j+1) (lo0 (Nat.succ_pos j)) (fun _ _ _ _ _ _ h => le_of_ble h) hs d K' (Nat.zero_le K') q q' q
      exact le_rfl
    rw [h9]
    exact Nat.zero_le _
  have q₁ := dm K k₂ hK.le
  have q₂ := dm (K+1) (by omega) hK
  have ne : t.at leafLo tp (j+1) ≠ 0 := by
    intro e
    rw [e] at q₁
    exact hn (Nat.le_zero.mp q₁)
  have kr : (tp:ℝ) ≤ K := by exact_mod_cast k₂
  have e₁ : ((tp-1:ℕ):ℝ) = tp-1 := by rw [Nat.cast_sub (by omega)];norm_num
  have cl := cell (tp-1) (by omega) (by omega) Φ y r 1 hp y₀ y₁ zero_le_one le_rfl ((Real.exp_le_exp.mpr (by rw [e₁];linarith only [kr,u₀])).trans hr)
  rw [Nat.sub_add_cancel (by omega),dLo_pos ne] at cl
  have p₁ := dLo_le q₁
  have p₂ := dLo_le q₂
  refine le_trans ?_ cl
  have := mul_le_mul_of_nonneg_left p₁ (sub_nonneg.mpr u₁)
  have := mul_le_mul_of_nonneg_left p₂ u₀
  linarith only [this,‹(1-u)*_ ≤ _›]

theorem leafLo_ne {s m N i : ℕ} (h : rowTest s m N = true) (hi : i ≤ m) : leafLo s m N i ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv : leafLo s m N i = ent N (i-s) := by
    rw [leafLo,Nat.ble_eq_true_of_le hi];rfl
  rw [hv]
  have := h₃ (i-s) (m-s) (by omega) le_rfl
  omega
theorem leafLo_bot {s m N : ℕ} (hs : 421 ≤ s) (hm : 421 ≤ m) : leafLo s m N 420 = leafLo s m N 421 := by
  rw [leafLo,leafLo,Nat.ble_eq_true_of_le hm,Nat.ble_eq_true_of_le (show 420 ≤ m by omega)]
  rw [Nat.sub_eq,Nat.sub_eq,Nat.sub_eq_zero_of_le hs,Nat.sub_eq_zero_of_le (show 420 ≤ s by omega)]
def shL (s m : ℕ) : Bool := also (Nat.ble 421 s) (also (Nat.ble 421 m) (Nat.ble m 1210))
theorem atLo_bot : ∀ {t : RT} {a b : ℕ}, shp shL t a b = true → ∀ K, t.at leafLo K 420 = t.at leafLo K 421
  | .nil,_,_,_,_ => rfl
  | .leaf s m N,_,_,h,_ => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    obtain ⟨h₂,_⟩ := also_true h₂
    exact leafLo_bot (le_of_ble h₁) (le_of_ble h₂)
  | .node p l r,_,_,h,K => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    change cond (Nat.ble p K) (r.at leafLo K 420) (l.at leafLo K 420) = cond (Nat.ble p K) (r.at leafLo K 421) (l.at leafLo K 421)
    cases Nat.ble p K
    · exact atLo_bot h₁ K
    exact atLo_bot h₂ K

theorem loOK (hg : t.good = true) (hs : shp shL t 0 320 = true) (h0 : ∀ i, t.at leafLo 0 i = 0) (h : ∀ i, 420 < i → i ≤ 1210 → CellLo t c i) : LoOK t c := by
  refine ⟨hg,cols_of (fun K s m N hq hr hK e => ?_) le_rfl hs hg fun _ _ _ _ _ => rfl,h0⟩
  obtain ⟨q₁,q₂⟩ := also_true hq
  obtain ⟨q₂,q₃⟩ := also_true q₂
  have q₂ := le_of_ble q₂
  have q₃ := le_of_ble q₃
  intro Φ y r u hp hy hy' u0 u1 hre i hi
  have hre : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r := by exact_mod_cast hre
  have mono (K j : ℕ) (hj : j ≤ i) : (dLo (t.at leafLo K i):ℝ) ≤ dLo (t.at leafLo K j) := by
    have := atLo_anti hg K hj
    by_cases z : t.at leafLo K j = 0
    · rw [z] at this ⊢
      rw [Nat.le_zero.mp this]
    rw [dLo_pos z]
    exact dLo_le this
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j = ⌈100*y⌉₊ := ⟨_,rfl⟩
  have j₀ : 100*y ≤ j := by rw [hj];exact Nat.le_ceil _
  have j₁ : (j:ℝ) < 100*y+1 := by rw [hj];exact Nat.ceil_lt_add_one (by linarith only [hy])
  have j₂ : j ≤ m := by rw [hj];exact Nat.ceil_le.mpr (by linarith only [hy'])
  have j₃ : j ≤ i := by rw [hj];exact Nat.ceil_le.mpr (by linarith only [hi])
  have j₄ : 420 ≤ j := by
    have : (420:ℝ) ≤ j := by linarith only [j₀,hy]
    exact_mod_cast this
  refine (mixR u0 u1 (mono K j j₃) (mono (K+1) j j₃)).trans ?_
  rcases Nat.lt_or_eq_of_le j₄ with k|rfl
  · exact h j k (by omega) K Φ y r u hK (by rw [e];exact leafLo_ne hr j₂) hp (by linarith only [j₁]) (by linarith only [j₀]) u0 u1 hre
  rw [atLo_bot hs K,atLo_bot hs (K+1)]
  exact h 421 (by norm_num) (by norm_num) K Φ y r u hK (by rw [e];exact leafLo_ne hr q₂) hp (by push_cast;linarith only [hy]) (by push_cast at j₀ ⊢;linarith only [j₀]) u0 u1 hre

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Join -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh: joining rows and bands; shape of the six tables. -/
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option autoImplicit false

theorem rcons {P : ℕ → Prop} {a b : ℕ} (h : P a) (t : ∀ i, Nat.succ a ≤ i → i ≤ b → P i) : ∀ i, a ≤ i → i ≤ b → P i := by
  intro i h₁ h₂
  rcases Nat.lt_or_eq_of_le h₁ with k|rfl
  · exact t i k h₂
  exact h
theorem rnil {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ i, a ≤ i → i ≤ a → P i := fun i h₁ h₂ => by
  obtain rfl : i = a := Nat.le_antisymm h₂ h₁
  exact h
theorem jnH {t : RT} {c a b d : ℕ} (h : ∀ i, a ≤ i → i < b → CellHi t c i) (k : ∀ i, b ≤ i → i < d → CellHi t c i) : ∀ i, a ≤ i → i < d → CellHi t c i := by
  intro i h₁ h₂
  rcases Nat.lt_or_ge i b with q|q
  · exact h i h₁ q
  exact k i q h₂
theorem jnL {t : RT} {c a b d : ℕ} (h : ∀ i, a < i → i ≤ b → CellLo t c i) (k : ∀ i, b < i → i ≤ d → CellLo t c i) : ∀ i, a < i → i ≤ d → CellLo t c i := by
  intro i h₁ h₂
  rcases Nat.lt_or_ge b i with q|q
  · exact k i q h₂
  exact h i h₁ q
theorem bdH (t : RT) (c : ℕ) (L : ℕ → ℕ → ℕ) (m M N Q kn C₀ C₁ kk ke lq z lo hi a b n : ℕ) (hN : N = z+M+1) (hQ : Q = Nat.add (Nat.mul 16 m) lq) (hk : kn = kz c)
    (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hT : Tabs m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo hi a b = true) (hF : fit Q a b C₀ C₁ kk ke n = true) (hC : covU t lo hi b = true)
    (hR : ∀ i, a ≤ i → i ≤ b → rowUp L t kn C₀ C₁ kk ke lq z N lo hi i = true) : ∀ i, a ≤ i → i < b → CellHi t c i := by
  subst hN hQ hk
  exact band_hi hs hg hL hT hP hG hF hC hR
/-- Domination for all rows of a band. -/
def domA (t : RT) (tp a n : ℕ) : Bool := allB n fun j => domL t tp (Nat.add (Nat.succ a) j)
theorem domA_ok {t : RT} {tp a n b : ℕ} (h : domA t tp a n = true) (hb : b = a+n) : ∀ i, a < i → i ≤ b → domL t tp i = true := by
  intro i h₁ h₂
  have := allB_ok h (i-(a+1)) (by omega)
  rwa [show Nat.add (Nat.succ a) (i-(a+1)) = i by rw [Nat.add_eq];omega] at this
theorem bdL (t : RT) (c : ℕ) (L : ℕ → ℕ → ℕ) (m M N Q kn C₀ C₁ kk ke lq z J G lo tp a b n d ex : ℕ) (hN : N = z+M+1) (hQ : Q = Nat.add (Nat.mul 16 m) lq) (hk : kn = kz c) (hb : b = a+d)
    (h9 : ∀ i, t.at leafLo 320 i = 0) (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hE : EOK ex) (hT : TabsL m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo tp a b = true) (hH : geL C₀ C₁ ke Q z M J a b = true) (hlt : Nat.ble (Nat.succ lo) tp = true)
    (hF : fit Q a b C₀ C₁ kk ke n = true) (hC : covL t lo a = true) (hD : domA t tp a d = true)
    (hR₀ : rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp (Nat.succ a) a = true)
    (hR : ∀ i, Nat.succ a ≤ i → i ≤ b → rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp i i = true) : ∀ i, a < i → i ≤ b → CellLo t c i := by
  subst hN hQ hk
  exact band_lo h9 hs hg hL hE hT hP hG hH hlt hF hC (domA_ok hD hb) hR₀ hR
/-- No values from a row on. -/
theorem none_lo {t : RT} {c b d : ℕ} (hs : sgl t 0 320 = true) (hg : t.good = true) (h : tw 0 320 (fun _ s m N => Nat.beq (leafLo s m N (Nat.succ b)) 0) t 0 320 = true) :
    ∀ i, b < i → i ≤ d → CellLo t c i := by
  intro i h₁ _ K Φ y r u hK hn
  have z₀ := tw_ok (P:=fun _ x => x = 0) leafLo (Nat.succ b) (lo0 (Nat.succ_pos b)) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h K (Nat.zero_le K) hK (Nat.zero_le K) hK
  have := atLo_anti hg K (show Nat.succ b ≤ i from h₁)
  rw [z₀] at this
  exact absurd (Nat.le_zero.mp this) hn

theorem H0_sgl : sgl H0 0 320 = true := by decide +kernel
theorem H1_sgl : sgl H1 0 320 = true := by decide +kernel
theorem H2_sgl : sgl H2 0 320 = true := by decide +kernel
theorem L0_sgl : sgl L0 0 320 = true := by decide +kernel
theorem L1_sgl : sgl L1 0 320 = true := by decide +kernel
theorem L2_sgl : sgl L2 0 320 = true := by decide +kernel
theorem H0_shp : shp shH H0 0 320 = true := by decide +kernel
theorem H1_shp : shp shH H1 0 320 = true := by decide +kernel
theorem H2_shp : shp shH H2 0 320 = true := by decide +kernel
theorem L0_shp : shp shL L0 0 320 = true := by decide +kernel
theorem L1_shp : shp shL L1 0 320 = true := by decide +kernel
theorem L2_shp : shp shL L2 0 320 = true := by decide +kernel
theorem L0_top : ∀ i, L0.at leafLo 320 i = 0 := fun _ => rfl
theorem L1_top : ∀ i, L1.at leafLo 320 i = 0 := fun _ => rfl
theorem L2_top : ∀ i, L2.at leafLo 320 i = 0 := fun _ => rfl
end Wits.Gaussian.V14.R17
end
end
