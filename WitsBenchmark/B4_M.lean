/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import WitsBenchmark.V14Names
public import WitsBenchmark.E18Tail


public import WitsBenchmark.E18Terms

















public import WitsBenchmark.PanStatements


public import WitsBenchmark.LEWeight

/- Source module: E18Moment -/
@[expose] public section

/-! Claim E.18. Gradient and cost rows at one policy value: Gaussian bound, tail of
the observations, and holomorphic dependence. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Shape

theorem quarter (c : ℝ) : Integrable (fun y : ℝ => Real.exp (-((y-c)^2/4))) ∧
    ∫ y : ℝ, Real.exp (-((y-c)^2/4)) ≤ 3.55 := by
  have he : (fun y : ℝ => Real.exp (-((y-c)^2/4))) =
      fun y => (fun u : ℝ => Real.exp (-(1/4)*u^2)) (y-c) := by
    funext y; simp only; congr 1; ring
  rw [he]
  refine ⟨(integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).comp_sub_right c,?_⟩
  rw [integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1/4)*u^2)) c,integral_gaussian]
  rw [Real.sqrt_le_left (by norm_num)]
  have := Real.pi_lt_d2
  norm_num
  linarith only [this]

theorem linear_exp (a : ℝ) : 1 ≤ Real.exp (a^2/4) ∧ |a| ≤ Real.exp (a^2/4) := by
  have h := Real.add_one_le_exp (a^2/4)
  have h₁ : 0 ≤ (|a|/2-1)^2 := sq_nonneg _
  have h₂ := sq_abs a
  constructor <;> nlinarith only [h,h₁,h₂,sq_nonneg a]

theorem bell_wide {t : ℂ} (hi : |t.im| ≤ 0.8) :
    ‖bell t‖*Real.exp (t.re^2/4) ≤ 0.5512*Real.exp (-(t.re^2/4)) := by
  have h₀ : Real.exp 0.32 ≤ 1.378 := by
    have h := Real.exp_bound' (x := 0.32) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : t.im^2/2 ≤ 0.32 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at this
    linarith only [this]
  have h₂ : -(t.re^2/2)+t.im^2/2+t.re^2/4 ≤ 0.32+-(t.re^2/4) := by linarith only [h₁]
  rw [bell_norm,mul_assoc,←Real.exp_add]
  have h₃ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_add 0.32] at h₃
  have h₄ := Real.exp_pos (-(t.re^2/4))
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right h₀ h₄.le)
  refine (mul_le_mul root_upper h₅ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₄]

theorem slopeK_quarter {e t : ℂ} (he : ‖e‖ ≤ 202) (hi : |t.im| ≤ 0.8) :
    ‖slopeK e t‖ ≤ 20400*Real.exp (-(t.re^2/4)) := by
  obtain ⟨h₁,h₂⟩ := linear_exp t.re
  have h₃ := bell_wide hi
  have h₄ : ‖(1:ℂ)+e*t/2‖ ≤ 182.8*Real.exp (t.re^2/4) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
    have h₅ := Complex.norm_le_abs_re_add_abs_im t
    have h₆ := mul_le_mul he (h₅.trans (add_le_add h₂ hi)) (norm_nonneg _) (by norm_num)
    linarith only [h₁,h₆]
  rw [slopeK,norm_mul,norm_mul]
  have h₅ := mul_le_mul he h₄ (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)).trans ?_
  have h₆ := Real.exp_pos (-(t.re^2/4))
  linarith only [h₃,h₆]

theorem costK_quarter {e t : ℂ} (he : ‖e‖ ≤ 202) (hi : |t.im| ≤ 0.8) :
    ‖costK e t‖ ≤ 22500*Real.exp (-(t.re^2/4)) := by
  obtain ⟨h₁,-⟩ := linear_exp t.re
  have h₃ := bell_wide hi
  have h₄ : ‖bell t‖ ≤ ‖bell t‖*Real.exp (t.re^2/4) := le_mul_of_one_le_right (norm_nonneg _) h₁
  rw [costK,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (norm_nonneg _)).trans ?_
  have h₆ := Real.exp_pos (-(t.re^2/4))
  linarith only [h₃,h₄,h₆]

/-- A truncated gradient or cost row at the policy value `s` and the input `X`. -/
def rowP (φ : ℝ → ℂ) (B : ℝ) (X s : ℂ) : ℂ :=
  0.04*(s-X)+∫ y in (-B)..B, slopeK (s-φ y) (y-s)
def costP (φ : ℝ → ℂ) (B : ℝ) (X s : ℂ) : ℂ :=
  0.04*(s-X)^2+∫ y in (-B)..B, costK (s-φ y) (y-s)

theorem window_bound {f : ℝ → ℂ} {B c C : ℝ} (h0 : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ y ∈ Icc (-B) B, ‖f y‖ ≤ C*Real.exp (-((y-c)^2/4))) :
    ‖∫ y in (-B)..B, f y‖ ≤ C*3.55 := by
  obtain ⟨h₁,h₂⟩ := quarter c
  rw [intervalIntegral.integral_of_le (by linarith only [h0])]
  refine (norm_integral_le_of_norm_le (h₁.const_mul C).integrableOn
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy =>
      hf y (Ioc_subset_Icc_self hy)))).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h₂) hC
  exact setIntegral_le_integral h₁ (ae_of_all _ fun y => (Real.exp_pos _).le)

section size
variable {φ : ℝ → ℂ} {B : ℝ} {X s : ℂ}

theorem policy_size (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47) (hi : |s.im| ≤ 0.8)
    {y : ℝ} (hy : y ∈ Icc (-B) B) : ‖s-φ y‖ ≤ 202 ∧ |((y:ℂ)-s).im| ≤ 0.8 ∧
      ((y:ℂ)-s).re = y-s.re := by
  refine ⟨?_,?_,by rw [Complex.sub_re,Complex.ofReal_re]⟩
  · have h := Complex.norm_le_abs_re_add_abs_im s
    exact (norm_sub_le _ _).trans (by linarith only [h,hr,hi,hφ y hy])
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]

theorem rowP_bound (h0 : 0 ≤ B) (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47)
    (hi : |s.im| ≤ 0.8) (hX : ‖X‖ ≤ 230) : ‖rowP φ B X s‖ ≤ 7.3e4 := by
  have h₁ : ‖∫ y in (-B)..B, slopeK (s-φ y) (y-s)‖ ≤ 20400*3.55 :=
    window_bound (c := s.re) h0 (by norm_num) fun y hy => by
      obtain ⟨ha,hb,hc⟩ := policy_size hφ hr hi hy
      have := slopeK_quarter ha hb
      rwa [hc] at this
  have h₂ : ‖s-X‖ ≤ 278 := (norm_sub_le _ _).trans (by
    linarith only [Complex.norm_le_abs_re_add_abs_im s,hr,hi,hX])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith only [h₁,h₂]

theorem costP_bound (h0 : 0 ≤ B) (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47)
    (hi : |s.im| ≤ 0.8) (hX : ‖X‖ ≤ 60) : ‖costP φ B X s‖ ≤ 8.1e4 := by
  have h₁ : ‖∫ y in (-B)..B, costK (s-φ y) (y-s)‖ ≤ 22500*3.55 :=
    window_bound (c := s.re) h0 (by norm_num) fun y hy => by
      obtain ⟨ha,hb,hc⟩ := policy_size hφ hr hi hy
      have := costK_quarter ha hb
      rwa [hc] at this
  have h₂ : ‖s-X‖ ≤ 108 := (norm_sub_le _ _).trans (by
    linarith only [Complex.norm_le_abs_re_add_abs_im s,hr,hi,hX])
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith only [h₁,h₃]

/-! ### Omitted observations -/

theorem remote_slope (h0 : 56 ≤ B) (hB : B ≤ 60) (hφ : ∀ y, ‖φ y‖ ≤ 154)
    (hr : |s.re|+14.4 ≤ B) (hi : |s.im| ≤ 0.03) {y : ℝ} (hy : B < |y|) :
    ‖slopeK (s-φ y) (y-s)‖ ≤ 4e-38*Real.exp (B-|y|) ∧
      ‖costK (s-φ y) (y-s)‖ ≤ 4e-38*Real.exp (B-|y|) := by
  have hs := Complex.norm_le_abs_re_add_abs_im s
  have he : ‖s-φ y‖ ≤ 201 := (norm_sub_le _ _).trans (by linarith only [hs,hr,hi,hφ y,hB])
  have ht : ‖(y:ℂ)-s‖ ≤ |y|+47 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hr,hi,hB]
  have hb : ‖bell ((y:ℂ)-s)‖ ≤ 0.401*Real.exp (-((|y|-B+14.4)^2/2)) := by
    have h₁ : s.im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.03)])
    have h₂ : |y|-B+14.4 ≤ |y-s.re| := by
      linarith only [abs_sub_abs_le_abs_sub y s.re,hr]
    have h₃ : (|y|-B+14.4)^2 ≤ (y-s.re)^2 := by
      rw [←sq_abs (y-_)]
      exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
    rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
    have h₄ : Real.exp (-((y-s.re)^2/2)+s.im^2/2) ≤ 1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
      rw [add_comm,Real.exp_add]
      exact mul_le_mul (small_exp (by linarith only [h₁]))
        (Real.exp_le_exp.mpr (by linarith only [h₃])) (Real.exp_pos _).le (by norm_num)
    have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
    refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
    linarith only [h₅]
  have hf := far_point hy (by linarith only [h0]) hB
  have hp : 0 ≤ (|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
  have h₁ := slopeK_bound he ht hb
  have h₂ := costK_bound he hb
  have hE := Real.exp_pos (B-|y|)
  have hE' := Real.exp_pos (-((|y|-B+14.4)^2/2))
  generalize 0.401*Real.exp (-((|y|-B+14.4)^2/2)) = β at hf hp h₁ h₂
  generalize Real.exp (B-|y|) = ρ at hf hE ⊢
  have h₃ : 408*(7e6*((|y|+47)*β)) ≤ 4e-33*ρ := by
    refine le_trans ?_ hf
    have h₄ : 408 ≤ 4*(|y|+46) := by linarith only [hy,h0]
    have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 7e6*((|y|+47)*β) by positivity)
    linarith only [h₅]
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_right hp (by positivity)
  have h₄ : 103*β ≤ (|y|+47)*β := mul_le_mul_of_nonneg_right (by linarith only [hy,h0]) hβ
  constructor
  · refine h₁.trans ?_
    linarith only [h₃,h₄,hE,hβ]
  refine h₂.trans ?_
  linarith only [h₃,h₄,hE,hβ]

theorem window_split {f : ℝ → ℂ} {c : ℝ} (h0 : 0 ≤ B) (hc : Continuous f)
    (hf : ∀ y, B < |y| → ‖f y‖ ≤ c*Real.exp (B-|y|)) :
    Integrable f ∧ ‖(∫ y, f y)-∫ y in (-B)..B, f y‖ ≤ c*2 := by
  have hr : IntegrableOn f (remote B) := by
    refine ((remote_exp h0).1.const_mul c).mono' hc.aestronglyMeasurable ?_
    exact (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy =>
      hf y ((remote_mem h0).mp hy))
  have hi : Integrable f := by
    rw [←integrableOn_univ,←union_compl_self (remote B),remote_compl h0]
    exact hr.union hc.continuousOn.integrableOn_Icc
  refine ⟨hi,?_⟩
  have h₁ := integral_add_compl (remote_measurable B) hi
  rw [remote_compl h0,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith only [h0])] at h₁
  rw [←h₁,add_sub_cancel_right]
  exact remote_norm h0 fun y hy => hf y ((remote_mem h0).mp hy)

/-- Rows with all observations differ from the truncated ones by less than 1e-37. -/
theorem row_tail (h0 : 56 ≤ B) (hB : B ≤ 60) (hc : Continuous φ) (hφ : ∀ y, ‖φ y‖ ≤ 154)
    (hr : |s.re|+14.4 ≤ B) (hi : |s.im| ≤ 0.03) :
    ‖(0.04*(s-X)+∫ y : ℝ, slopeK (s-φ y) (y-s))-rowP φ B X s‖ ≤ 1e-37 ∧
      ‖(0.04*(s-X)^2+∫ y : ℝ, costK (s-φ y) (y-s))-costP φ B X s‖ ≤ 1e-37 := by
  have hb : Continuous bell := by unfold bell; fun_prop
  have h₁ : Continuous (fun y : ℝ => slopeK (s-φ y) (y-s)) := by
    unfold slopeK
    have := hb.comp (show Continuous (fun y : ℝ => (y:ℂ)-s) by fun_prop)
    exact ((continuous_const.sub hc).mul (by fun_prop)).mul this
  have h₂ : Continuous (fun y : ℝ => costK (s-φ y) (y-s)) := by
    unfold costK
    have := hb.comp (show Continuous (fun y : ℝ => (y:ℂ)-s) by fun_prop)
    exact ((continuous_const.sub hc).pow 2).mul this
  constructor
  · rw [rowP,add_sub_add_left_eq_sub]
    exact (window_split (by linarith only [h0]) h₁ fun y hy =>
      (remote_slope h0 hB hφ hr hi hy).1).2.trans (by norm_num)
  rw [costP,add_sub_add_left_eq_sub]
  exact (window_split (by linarith only [h0]) h₂ fun y hy =>
    (remote_slope h0 hB hφ hr hi hy).2).2.trans (by norm_num)
end size

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Square -/
@[expose] public section

/-! Claim E.18. The squared gradient norm and the squared jumps extend
holomorphically, with the size 1e15 and an omitted part below 1e-30. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

def clamp (B y : ℝ) : ℝ := max (-B) (min B y)
theorem clamp_cont (B : ℝ) : Continuous (clamp B) := by unfold clamp; fun_prop
theorem clamp_abs {B : ℝ} (h : 0 ≤ B) (y : ℝ) : |clamp B y| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [h]) (min_le_left _ _)⟩
theorem clamp_same {B y : ℝ} (h : y ∈ Icc (-B) B) : clamp B y = y := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ} {I : Set ℝ}

/-- The truncated rows of a cell. -/
def rowT (S : Shape m) (B : ℝ) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  rowP (S.fit x) B (S.input i x z-S.shift x) (S.signal i x z)
def costT (S : Shape m) (B : ℝ) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  costP (S.fit x) B (S.input i x z-S.shift x) (S.signal i x z)

/-- The squared gradient, and the squared jumps away from the cut `p`. -/
def squareT (S : Shape m) (B : ℝ) (x : ℂ) : ℂ :=
  ∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*S.rowT B i x z^2
def jumpT (S : Shape m) (B : ℝ) (p : Fin m) (x : ℂ) : ℂ :=
  ∑ k : Fin m, if k = p then 0 else
    S.cutMass k x*(S.costT B k.castSucc x 1-S.costT B k.succ x (-1))^2
def squareC (S : Shape m) (x : ℂ) : ℂ :=
  ∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*S.rowC i x z^2
def jumpC (S : Shape m) (p : Fin m) (x : ℂ) : ℂ :=
  ∑ k : Fin m, if k = p then 0 else
    S.cutMass k x*(S.costC k.castSucc x 1-S.costC k.succ x (-1))^2

theorem Good.fit_clamp (h : S.Good U B) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ U ×ˢ (univ : Set ℝ)}
      (fun x p => S.fit x (clamp B p.2)) :=
  (h.fit_holo.comp (u := fun p : ℝ × ℝ => clamp B p.2)
    ((clamp_cont B).comp continuous_snd)).mono fun q hq =>
      ⟨hq.1,Or.inl (lt_of_le_of_lt (clamp_abs h.low _) (by linarith))⟩

theorem Good.signal_first (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ U ×ˢ (univ : Set ℝ)} (fun x p => S.signal i x p.1) :=
  (h.holoR i).comp (u := (Prod.fst : ℝ × ℝ → ℝ)) continuous_fst

theorem clamp_param (B : ℝ) {V : Set (ℂ × (ℝ × ℝ))} :
    Holo V (fun _ p => ((clamp B p.2:ℝ):ℂ)) :=
  Holo.param (Complex.continuous_ofReal.comp ((clamp_cont B).comp continuous_snd))

theorem Good.gap_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (fun x z => S.signal i x z-(S.input i x z-S.shift x)) :=
  (h.holoR i).sub ((h.holoX i).sub (h.flat h.holoS fun _ hq => hq.1))

theorem Good.rowT_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.rowT B i) := by
  have h₁ := Holo.integral (h.isOpen.prod isOpen_univ)
    (slopeK_holo ((h.signal_first i).sub h.fit_clamp)
      ((clamp_param B).sub (h.signal_first i))) (-B) B
  refine (((Holo.const 0.04).mul (h.gap_holo i)).add h₁).congr fun x z _ => ?_
  rw [rowT,rowP]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith only [h.low])] at hy
  simp only
  rw [clamp_same hy]

theorem Good.costT_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.costT B i) := by
  have h₁ := Holo.integral (h.isOpen.prod isOpen_univ)
    (costK_holo ((h.signal_first i).sub h.fit_clamp)
      ((clamp_param B).sub (h.signal_first i))) (-B) B
  refine (((Holo.const 0.04).mul ((h.gap_holo i).pow 2)).add h₁).congr fun x z _ => ?_
  rw [costT,costP]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith only [h.low])] at hy
  simp only
  rw [clamp_same hy]

theorem Good.squareT_diff (h : S.Good U B) : DifferentiableOn ℂ (S.squareT B) U := by
  have hp : IsOpen {q : ℂ × Unit | q.1 ∈ U} := h.isOpen.preimage continuous_fst
  have up {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) :
      Holo {q : ℂ × (Unit × ℝ) | (q.1,q.2.1) ∈ {q : ℂ × Unit | q.1 ∈ U}}
        (fun x p => f x p.2) :=
    (hf.comp (u := (Prod.snd : Unit × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq,mem_univ _⟩
  exact DifferentiableOn.fun_sum fun i _ => (Holo.integral hp
    ((up (h.dens_holo i)).mul ((up (h.rowT_holo i)).pow 2)) (-1) 1).2 ()

theorem Good.jumpT_diff (h : S.Good U B) (p : Fin m) : DifferentiableOn ℂ (S.jumpT B p) U := by
  refine DifferentiableOn.fun_sum fun k _ => ?_
  by_cases hk : k = p
  · simp only [if_pos hk]; exact differentiableOn_const 0
  simp only [if_neg hk]
  exact (h.cutMass_diff k).mul (((h.at_point (h.costT_holo _) 1).sub
    (h.at_point (h.costT_holo _) (-1))).pow 2)

theorem Good.input_size (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.input i x z-S.shift x‖ ≤ 60 := by
  refine (norm_sub_le _ _).trans ?_
  have h₁ := Complex.norm_le_abs_re_add_abs_im (S.input i x z)
  linarith only [h₁,h.inputRe i x hx z hz,h.inputIm i x hx z hz,h.shiftUp x hx]

theorem Good.fit_window (h : S.Good U B) {x : ℂ} (hx : x ∈ U) (y : ℝ) (hy : y ∈ Icc (-B) B) :
    ‖S.fit x y‖ ≤ 154 :=
  h.fit_bound ⟨hx,Or.inl (lt_of_le_of_lt (abs_le.mpr hy) (by linarith))⟩

theorem Good.rowT_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.rowT B i x z‖ ≤ 7.3e4 ∧ ‖S.costT B i x z‖ ≤ 8.1e4 := by
  have hr := (h.signalRe i x hx z hz).trans (by norm_num : (46:ℝ) ≤ 47)
  have hi := (h.signalIm i x hx z hz).trans (by norm_num : (0.03:ℝ) ≤ 0.8)
  have hX := h.input_size i hx hz
  exact ⟨rowP_bound h.low (h.fit_window hx) hr hi (hX.trans (by norm_num)),
    costP_bound h.low (h.fit_window hx) hr hi hX⟩

theorem Good.squareT_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.squareT B x‖ ≤ 1e15 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have h₁ : ‖S.squareT B x‖ ≤ ((m+1:ℕ):ℝ)*(2*(0.51*7.3e4^2)) := by
    refine cells_bound fun i z hz => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul (h.dens_bound i hx hz)
      (pow_le_pow_left₀ (norm_nonneg _) (h.rowT_bound i hx hz).1 2) (by positivity) (by norm_num)
  refine h₁.trans ((mul_le_mul_of_nonneg_right hn (by norm_num)).trans (by norm_num))

theorem Good.jumpT_bound (h : S.Good U B) (p : Fin m) {x : ℂ} (hx : x ∈ U) :
    ‖S.jumpT B p x‖ ≤ 1e15 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h₁ : ‖S.jumpT B p x‖ ≤ m*(0.081*(2*8.1e4)^2) := by
    refine cut_bound fun k => ?_
    split
    · rw [norm_zero]; norm_num
    rw [norm_mul,norm_pow]
    refine mul_le_mul (h.cutMass_bound k hx) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (by positivity) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    linarith only [(h.rowT_bound k.castSucc hx h1).2,(h.rowT_bound k.succ hx h2).2]
  refine h₁.trans ((mul_le_mul_of_nonneg_right hm (by norm_num)).trans (by norm_num))

/-! ### Real phases -/

theorem Good.Inner.fit_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Continuous (S.fit x) :=
  h.fit_holo.1.comp_continuous (f := fun y : ℝ => ((x:ℂ),y)) (by fun_prop) (hi.real_region hx)

theorem Good.Inner.row_close {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖S.rowC i x z-S.rowT B i x z‖ ≤ 1e-37 ∧ ‖S.costC i x z-S.costT B i x z‖ ≤ 1e-37 :=
  row_tail hi.wide h.high (hi.fit_cont hx) (fun y => h.fit_bound (hi.real_region hx y))
    (hi.edge i x (hi.mem hx) z hz) (h.signalIm i x (hi.mem hx) z hz)

theorem square_close {a b M e : ℝ} {u v : ℂ} (h : ‖u-v‖ ≤ e) (hv : ‖v‖ ≤ M) (he : e ≤ 1)
    (hc : a = ‖u^2-v^2‖) (hb : b = e*(2*M+1)) : a ≤ b := by
  have h₀ : u^2-v^2 = (u-v)*(u-v+2*v) := by ring
  rw [hc,hb,h₀,norm_mul]
  refine mul_le_mul h ?_ (norm_nonneg _) ((norm_nonneg _).trans h)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [h,hv,he]

theorem Good.Inner.rowC_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : ContinuousOn (S.rowC i x) (Icc (-1) 1) := by
  have hc := hi.pair_cont hx (h.slope_holo i)
  have h₁ : ContinuousOn (fun z : ℝ => ∫ y : ℝ,
      slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)) (Icc (-1) 1) := by
    refine continuousOn_of_dominated (bound := fun y => 1e6*Real.exp (B-|y|)) (fun z hz => ?_)
      (fun z hz => ae_of_all _ fun y => (hi.cell_dom hx y i hz).1)
      ((dom_integrable h.low).const_mul 1e6) (ae_of_all _ fun y => ?_)
    · exact (hc.comp (g := _) (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable
    exact (hc.comp (g := _) (f := fun z : ℝ => (y,z)) (by fun_prop)).continuousOn
  have h₂ : Continuous (fun z : ℝ => 0.04*S.gapC i x z) :=
    continuous_const.mul ((h.gap_holo i).1.comp_continuous (f := fun z : ℝ => ((x:ℂ),z))
      (by fun_prop) fun _ => ⟨hi.mem hx,mem_univ _⟩)
  exact h₂.continuousOn.add h₁

theorem Good.dens_cont (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (S.dens i x) :=
  (h.dens_holo i).1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩

theorem Good.rowT_cont (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (S.rowT B i x) :=
  (h.rowT_holo i).1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩

theorem Good.Inner.square_omitted {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    ‖S.squareC x-S.squareT B x‖ ≤ 1e-30 := by
  have hU := hi.mem hx
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hd (i) := h.dens_cont i hU
  have h₁ : S.squareC x-S.squareT B x = ∑ i, ∫ z in (-1:ℝ)..1,
      S.dens i x z*(S.rowC i x z^2-S.rowT B i x z^2) := by
    rw [squareC,squareT,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
    rw [←intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun z _ => (mul_sub _ _ _).symm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      exact (hd i).continuousOn.mul ((hi.rowC_cont hx i).pow 2)
    exact ((hd i).mul ((h.rowT_cont i hU).pow 2)).intervalIntegrable _ _
  rw [h₁]
  refine (cells_bound (C := 0.51*(1e-37*(2*7.3e4+1))) fun i z hz => ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (h.dens_bound i hU hz) (square_close (hi.row_close hx i hz).1
      (h.rowT_bound i hU hz).1 (by norm_num) rfl rfl) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hn (by norm_num)).trans (by norm_num)

theorem Good.Inner.jump_omitted {h : S.Good U B} (hi : h.Inner I) (p : Fin m) {x : ℝ} (hx : x ∈ I) :
    ‖S.jumpC p x-S.jumpT B p x‖ ≤ 1e-30 := by
  have hU := hi.mem hx
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  rw [jumpC,jumpT,←Finset.sum_sub_distrib]
  refine (cut_bound (C := 0.081*(2e-37*(2*(2*8.1e4)+1))) fun k => ?_).trans ?_
  · split
    · rw [sub_zero,norm_zero]; norm_num
    rw [←mul_sub,norm_mul]
    refine mul_le_mul (h.cutMass_bound k hU) (square_close (u := S.costC k.castSucc x 1-S.costC k.succ x (-1))
      (v := S.costT B k.castSucc x 1-S.costT B k.succ x (-1)) ?_ ?_ (by norm_num) rfl rfl)
      (norm_nonneg _) (by norm_num)
    · rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith only [(hi.row_close hx k.castSucc h1).2,(hi.row_close hx k.succ h2).2]
    refine (norm_sub_le _ _).trans ?_
    linarith only [(h.rowT_bound k.castSucc hU h1).2,(h.rowT_bound k.succ hU h2).2]
  exact (mul_le_mul_of_nonneg_right hm (by norm_num)).trans (by norm_num)

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Strip -/
@[expose] public section

/-! Claim E.18. The gradient rows on the enlarged source strips: complex phases with a
real cell coordinate up to 1.15, and real phases with a complex cell coordinate in the
ellipse of parameter 5.8. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

/-- A norm certificate with complex cell functions. -/
theorem poly_size {F G : ℕ → ℂ} {A : ℕ} {g : ℕ → ℕ}
    (hF : ∀ k, ‖F k‖*10^6 ≤ 1*((mark A k).t₀:ℝ)) (hG : ∀ k, ‖G k‖*10^6 ≤ g k) (k : ℕ)
    (p : Outer.Polynomial) :
    ‖polyC F G k p‖*(10^6*grain) ≤ wide Mark.t₀ A g k p := by
  induction p generalizing k with
  | nil => simp [polyC,wide]
  | cons l p ih =>
    have h₁ := ih (k+1)
    have h₂ := norm_add_le (G k*dotC F 0 l) (polyC F G (k+1) p)
    rw [norm_mul] at h₂
    have h₃ := gauge_norm.dot hF 0 l
    rw [one_mul,←grain_cast] at h₃
    have h₄ : 0 ≤ ‖dotC F 0 l‖*(grain:ℝ) := by positivity
    have h₅ := mul_le_mul (hG k) h₃ h₄ (Nat.cast_nonneg _)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 10^6*(grain:ℝ) by positivity)
    rw [polyC,wide]
    push_cast
    linarith only [h₁,h₅,h₆]

def withoutFirst : Outer.Polynomial → Outer.Polynomial
  | _::p => []::p
  | [] => []

/-- The certificate of a tracked strip. `R` is ten times the size of the signal. -/
def stripCheck (a b : ℤ) (A R : ℕ) (p : Outer.Polynomial) : Bool :=
  formed p &&
    decide (10*(10^12*(centre a p).natAbs+
      wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (centered b p)) ≤ R*(10^6*grain)) &&
    decide (wide Mark.d₀ A (fun k => (mark 115 k).t₀) 0 (centered b p) ≤ 10^6*grain) &&
    decide (10*wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p) ≤ 8*(10^6*grain))

theorem unit_pos : (0:ℝ) < 10^6*grain := by have := grain_pos; positivity

theorem grain_down {N c : ℝ} {n : ℕ} {e : ℝ} (h : N*(10^6*(grain:ℝ)) ≤ c*n)
    (hc : 0 ≤ c) (hn : (n:ℝ) ≤ e*(10^6*grain)) : N ≤ c*e := by
  have hp := unit_pos
  refine le_of_mul_le_mul_right (h.trans ?_) hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hc

section certificate
variable {a b : ℤ} {A R : ℕ} {p : Outer.Polynomial} {x ζ : ℂ}

theorem T_size' {A : ℕ} (hζ : ‖ζ‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖T k ζ‖*10^6 ≤ (mark A k).t₀ :=
  (mark_ok hζ k).1

theorem strip_size (h : stripCheck a b A R p = true) (hx : ‖x‖ ≤ (A:ℝ)/100) (hζ : ‖ζ‖ ≤ 3.44) :
    ‖polyC (fun k => T k x) (fun k => T k ζ) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))‖ ≤ (R:ℝ)/10 := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,-⟩,-⟩ := h
  rw [signal_split a b x _ (by simp [T]) h₁]
  have h₃ := poly_size (T_size hx) (T_size' (A := 344) (hζ.trans (by norm_num))) 0 (centered b p)
  have h₄ : ‖(Outer.ordinate (centre a p):ℂ)‖*(10^6*grain) = 10^12*((centre a p).natAbs:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,grain_cast,←ordinate_abs]
    ring
  have h₅ : 10*(10^12*((centre a p).natAbs:ℝ)+
      (wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (centered b p):ℝ)) ≤ R*(10^6*(grain:ℝ)) := by
    have h₆ := (Nat.cast_le (α := ℝ)).mpr h₂
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h₆
    exact h₆
  have hp := unit_pos
  refine le_of_mul_le_mul_right ?_ hp
  have h₆ := mul_le_mul_of_nonneg_right (norm_add_le (Outer.ordinate (centre a p):ℂ)
    (polyC (fun k => T k x) (fun k => T k ζ) 0 (centered b p))) hp.le
  linarith only [h₃,h₄,h₅,h₆]

/-- Complex phase and real cell coordinate. -/
theorem strip_im_phase (h : stripCheck a b A R p = true) (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ}
    (hz : |z| ≤ 1.15) : |(polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))).im| ≤ |x.im| := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,-⟩,h₂⟩,-⟩ := h
  rw [signal_split a b x _ (by simp [T]) h₁,Complex.add_im,Complex.ofReal_im,zero_add,T_fun]
  have hγ (k : ℕ) : |Outer.cheb k z| * 10^6 ≤ ((mark 115 k).t₀:ℝ) := by
    have h₃ : ‖(z:ℂ)‖ ≤ ((115:ℕ):ℝ)/100 := by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
    have h₄ := T_size' h₃ k
    rwa [T_real,Complex.norm_real,Real.norm_eq_abs] at h₄
  have h₃ := gauge_im.poly (T_imag hx) hγ (by norm_num) 0 (centered b p)
  rw [←grain_cast] at h₃
  have h₄ : ((wide Mark.d₀ A (fun k => (mark 115 k).t₀) 0 (centered b p):ℕ):ℝ) ≤
      1*(10^6*(grain:ℝ)) := by rw [one_mul]; exact_mod_cast h₂
  simpa using grain_down h₃ (abs_nonneg _) h₄

theorem dot_real_im (x : ℝ) (k : ℕ) (l : List ℤ) : (dotC (fun k => T k x) k l).im = 0 := by
  rw [dot_real,Complex.ofReal_im]

/-- Real phase and complex cell coordinate. -/
theorem strip_im_cell (h : stripCheck a b A R p = true) {x : ℝ} (hx : ‖(x:ℂ)‖ ≤ (A:ℝ)/100)
    (hζ : ‖ζ‖ ≤ 3.44) : |(polyC (fun k => T k x) (fun k => T k ζ) 0 p-
      ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ))).im| ≤ 0.8 := by
  simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨-,h₂⟩ := h
  have h₃ := poly_size (T_size hx) (T_size' (A := 344) (hζ.trans (by norm_num))) 0 (withoutFirst p)
  have h₄ : ((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ)).im = 0 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_im]
  have h₅ : (polyC (fun k => T k x) (fun k => T k ζ) 0 p).im =
      (polyC (fun k => T k x) (fun k => T k ζ) 0 (withoutFirst p)).im := by
    cases p with
    | nil => rfl
    | cons l p =>
      have h₆ : T 0 ζ = 1 := by simp [T]
      simp only [withoutFirst,polyC,h₆,one_mul,Complex.add_im,dot_real_im]
  rw [Complex.sub_im,h₄,sub_zero,h₅]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h₆ : ((wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p):ℕ):ℝ) ≤
      0.8*(10^6*(grain:ℝ)) := by
    have h₇ : (10:ℝ)*(wide Mark.t₀ A (fun k => (mark 344 k).t₀) 0 (withoutFirst p):ℕ) ≤
        8*(10^6*(grain:ℝ)) := by exact_mod_cast h₂
    linarith only [h₇]
  simpa using grain_down (c := 1) (by rw [one_mul]; exact h₃) zero_le_one h₆
end certificate

namespace Trial
variable {m : ℕ} {t : Trial m} {A E K L V R : ℕ} {p q B : ℝ} {I : Set ℝ}

/-- The signal and the translated input at a complex cell coordinate. -/
def signalZ (t : Trial m) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  polyC (fun k => T k x) (fun k => T k ζ) 0 (t.cells i)-t.shape.shift x
def inputZ (t : Trial m) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  ((1-ζ)*dotC (fun k => T k x) 0 (t.cuts i.castSucc)+
    (1+ζ)*dotC (fun k => T k x) 0 (t.cuts i.succ))/2-t.shape.shift x
def rowZ (t : Trial m) (B : ℝ) (i : Fin (m+1)) (x ζ : ℂ) : ℂ :=
  rowP (t.shape.fit x) B (t.inputZ i x ζ) (t.signalZ i x ζ)

theorem rowZ_real (i : Fin (m+1)) (x : ℂ) (z : ℝ) : t.rowZ B i x z = t.shape.rowT B i x z := rfl

theorem inputZ_size (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) {x ζ : ℂ}
    (hx : x ∈ box p q) (hζ : ‖ζ‖ ≤ 3.44) (i : Fin (m+1)) : ‖t.inputZ i x ζ‖ ≤ 230 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hg := grain_pos
  have hcut (j) : ‖dotC (fun k => T k x) 0 (t.cuts j)‖ ≤ 50 := by
    have h := (unpack h).2.1 j
    simp only [cutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine (dot_norm hn h.1).trans_eq ?_
    push_cast
    field_simp
  have hsh : ‖t.shape.shift x‖ ≤ 5 := by
    change ‖(Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)‖ ≤ 5
    refine (norm_add_le _ _).trans (le_trans ?_ hs.shift)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  have h₁ : ‖1-ζ‖ ≤ 4.44 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hζ])
  have h₂ : ‖1+ζ‖ ≤ 4.44 := (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hζ])
  have h₃ := mul_le_mul h₁ (hcut i.castSucc) (norm_nonneg _) (by norm_num)
  have h₄ := mul_le_mul h₂ (hcut i.succ) (norm_nonneg _) (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  have h₅ := norm_add_le ((1-ζ)*dotC (fun k => T k x) 0 (t.cuts i.castSucc))
    ((1+ζ)*dotC (fun k => T k x) 0 (t.cuts i.succ))
  rw [norm_mul,norm_mul] at h₅
  linarith only [h₃,h₄,h₅,hsh]

section strip
variable (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
  (hg : t.shape.Good (box p q) B) {i : Fin (m+1)}
  (hi : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B) (hq : q ≤ 0.8)
include h hs hg hi hR hq

theorem strip_real_size : (R:ℝ)/10 ≤ 47 := by linarith only [hR,hg.high]

/-- Bound on a strip row at complex phases. -/
theorem strip_phase_bound {x : ℂ} (hx : x ∈ box p q) {z : ℝ} (hz : |z| ≤ 1.15) :
    ‖t.shape.rowT B i x z‖ ≤ 1e5 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hζ : ‖(z:ℂ)‖ ≤ 3.44 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
  rw [←rowZ_real]
  refine (rowP_bound hg.low (hg.fit_window hx) ?_ ?_ (inputZ_size h hs hx hζ i)).trans (by norm_num)
  · exact ((Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)).trans
      (strip_real_size h hs hg hi hR hq)
  exact (strip_im_phase hi hn hz).trans (hx.2.le.trans hq)

/-- Bound on a strip row at a real phase and complex cell coordinates. -/
theorem strip_cell_bound {x : ℝ} (hx : (x:ℂ) ∈ box p q) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 3.44) :
    ‖t.rowZ B i x ζ‖ ≤ 1e5 := by
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  refine (rowP_bound hg.low (hg.fit_window hx) ?_ ?_ (inputZ_size h hs hx hζ i)).trans (by norm_num)
  · exact ((Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)).trans
      (strip_real_size h hs hg hi hR hq)
  exact strip_im_cell hi hn hζ

/-- The omitted observations of a strip row at a real phase. -/
theorem strip_omitted (hi' : hg.Inner I) {x : ℝ} (hx : x ∈ I) {z : ℝ} (hz : |z| ≤ 1.15) :
    ‖t.shape.rowC i x z-t.shape.rowT B i x z‖ ≤ 1e-37 := by
  have hU := hi'.mem hx
  have hn := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hU
  have hζ : ‖(z:ℂ)‖ ≤ 3.44 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hz.trans (by norm_num)
  refine (row_tail hi'.wide hg.high (hi'.fit_cont hx) (fun y => hg.fit_bound (hi'.real_region hx y))
    ?_ ?_).1
  · have := (Complex.abs_re_le_norm _).trans (strip_size hi hn hζ)
    exact (add_le_add this le_rfl).trans hR
  refine (strip_im_phase hi hn hz).trans ?_
  rw [Complex.ofReal_im,abs_zero]
  norm_num
end strip

/-- A strip row is entire in the cell coordinate. -/
theorem rowZ_diff (hg : t.shape.Good (box p q) B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ box p q) :
    Differentiable ℂ (t.rowZ B i x) := by
  have hT (k : ℕ) : Differentiable ℂ (T k) := fun z => (T_deriv k z).differentiableAt
  have hG : Holo (univ : Set (ℂ × ℝ)) (fun ζ _ => t.signalZ i x ζ) := by
    refine (Holo.sub (V := univ) (poly_holo (F := fun k _ _ => T k x) (G := fun k ζ _ => T k ζ)
      (fun k => Holo.const _) (fun k => Holo.entire (hT k)) 0 (t.cells i)) (Holo.const _))
  have hS : Differentiable ℂ (t.signalZ i x) := fun ζ =>
    ((hG.2 0) ζ (mem_univ _)).differentiableAt (by simp)
  have hX : Differentiable ℂ (t.inputZ i x) := by unfold inputZ; fun_prop
  have hf : Continuous (fun y : ℝ => t.shape.fit x (clamp B y)) :=
    hg.fit_holo.1.comp_continuous (f := fun y : ℝ => (x,clamp B y))
      (continuous_const.prodMk (clamp_cont B)) fun y =>
        ⟨hx,Or.inl (lt_of_le_of_lt (clamp_abs hg.low _) (by linarith))⟩
  have hK : Holo (univ : Set (ℂ × ℝ)) (fun ζ y =>
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ)) :=
    Shape.slopeK_holo (hG.sub (Holo.param hf)) ((Holo.param
      (Complex.continuous_ofReal.comp (clamp_cont B))).sub hG)
  have hI : Differentiable ℂ (fun ζ => ∫ y in (-B)..B,
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ)) :=
    fun ζ => holo_integral_at isOpen_univ (hK.1.mono (subset_univ _))
      (fun y _ => (hK.2 y).mono fun _ _ => mem_univ _) (mem_univ ζ)
  have he : t.rowZ B i x = fun ζ => 0.04*(t.signalZ i x ζ-t.inputZ i x ζ)+∫ y in (-B)..B,
      Shape.slopeK (t.signalZ i x ζ-t.shape.fit x (clamp B y)) ((clamp B y:ℝ)-t.signalZ i x ζ) := by
    funext ζ
    rw [rowZ,rowP]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith only [hg.low])] at hy
    beta_reduce
    rw [clamp_same hy]
  rw [he]
  exact ((hS.sub hX).const_mul _).add hI

end Trial

theorem arc_strips (i : Fin 12) (h : i ≠ 0 ∧ i ≠ 11) :
    stripCheck arcTrial.a arcTrial.b 107 416 (arcTrial.cells i) = true := by
  have hh : ∀ i : Fin 12, i ≠ 0 ∧ i ≠ 11 →
      stripCheck arcTrial.a arcTrial.b 107 416 (arcTrial.cells i) = true := by decide +kernel
  exact hh i h
theorem wide_strips (i : Fin 13) :
    stripCheck wideTrial.a wideTrial.b 122 454 (wideTrial.cells i) = true := by
  have hh : ∀ i : Fin 13,
      stripCheck wideTrial.a wideTrial.b 122 454 (wideTrial.cells i) = true := by decide +kernel
  exact hh i

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Norms -/
@[expose] public section

/-! Claim E.18. At real phases the squares are the functionals of the evaluator. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables V13.FixedPath
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Trial
variable {m : ℕ} (t : Trial m) {x : ℝ}

/-- The full squared gradient is `etaSq` of the evaluator. -/
theorem square_real : t.shape.squareC x = ((t.family x).etaSq:ℂ) := by
  rw [Shape.squareC,Family.etaSq,Family.exactMaterial,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [dens_real,row_real,←Complex.ofReal_pow,←Complex.ofReal_mul]
  rfl

/-- The full squared jumps are `zetaSq` of the evaluator. -/
theorem jumps_real (p : Fin m) : t.shape.jumpC p x = ((t.family x).zetaSq p:ℂ) := by
  rw [Shape.jumpC,Family.zetaSq,Family.boundary,Family.freeCuts,Finset.sum_filter,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = p
  · rw [if_pos hk,if_neg (not_not.mpr hk),Complex.ofReal_zero]
  rw [if_neg hk,if_pos hk,mass_real,costRow_real,costRow_real,Family.edgeTerm,if_pos rfl,
    Family.jump]
  push_cast
  rfl

theorem rowT_real (B : ℝ) (i : Fin (m+1)) (z : ℝ) : ∃ r : ℝ, t.shape.rowT B i x z = (r:ℂ) := by
  refine ⟨0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))+
    ∫ y in (-B)..B, (((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-
      (t.family x).fit y)*(y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z)),?_⟩
  rw [Shape.rowT,rowP,cast_interval _ _ _ _ fun y => t.slope_point i y z,signal_real,input_real,
    shift_real]
  push_cast
  norm_num

theorem costT_real (B : ℝ) (i : Fin (m+1)) (z : ℝ) : ∃ r : ℝ, t.shape.costT B i x z = (r:ℂ) := by
  refine ⟨0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))^2+
    ∫ y in (-B)..B, (((t.family x).r i z-(t.family x).fit y)^2*
      V13.Flow.gauss (y-(t.family x).r i z)),?_⟩
  have h : ∀ y : ℝ, Shape.costK (t.shape.signal i x z-t.shape.fit x y) (y-t.shape.signal i x z) =
      ((((t.family x).r i z-(t.family x).fit y)^2*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) :=
    fun y => t.cost_point i y z
  rw [Shape.costT,costP,cast_interval _ _ _ _ h,signal_real,input_real,shift_real]
  push_cast
  norm_num

/-- The truncated squares are nonnegative real numbers at real phases. -/
theorem squareT_real (B : ℝ) (h : ∀ i : Fin (m+1), cutPos x (t.cuts i.castSucc) ≤
    cutPos x (t.cuts i.succ)) : ∃ r : ℝ, 0 ≤ r ∧ t.shape.squareT B x = (r:ℂ) := by
  choose g hg using t.rowT_real (x := x) B
  refine ⟨∑ i, ∫ z in (-1:ℝ)..1, Bernstein.Tables.density (cutPos x (t.cuts i.castSucc))
    (cutPos x (t.cuts i.succ)) z*g i z^2,?_,?_⟩
  · refine Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (by norm_num) fun z _ =>
      mul_nonneg ?_ (sq_nonneg _)
    rw [density_dens]
    exact mul_nonneg (by linarith only [h i]) (ProbabilityTheory.gaussianPDFReal_nonneg ..)
  rw [Shape.squareT,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [dens_real,hg,←Complex.ofReal_pow,←Complex.ofReal_mul]

theorem jumpT_real (B : ℝ) (p : Fin m) : ∃ r : ℝ, 0 ≤ r ∧ t.shape.jumpT B p x = (r:ℂ) := by
  choose g hg using t.costT_real (x := x) B
  refine ⟨∑ k : Fin m, if k = p then 0 else
    (t.family x).cutWeight k*(g k.castSucc 1-g k.succ (-1))^2,?_,?_⟩
  · refine Finset.sum_nonneg fun k _ => ?_
    split
    · exact le_rfl
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Family.cutWeight,←dens_classical]
    exact ProbabilityTheory.gaussianPDFReal_nonneg ..
  rw [Shape.jumpT,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [Complex.ofReal_zero]
  rw [mass_real,hg,hg]
  push_cast
  rfl

end Trial

/-- Square roots of nearby numbers. -/
theorem root_near {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a-b| ≤ 1e-30) :
    |√a-√b| ≤ 1e-15 := by
  have h₁ : |√a-√b|^2 ≤ |a-b| := by
    have h₂ : |a-b| = |√a-√b| * (√a+√b) := by
      rw [←abs_of_nonneg (show 0 ≤ √a+√b by positivity),←abs_mul]
      congr 1
      rw [show (√a-√b)*(√a+√b) = √a^2-√b^2 by ring,Real.sq_sqrt ha,Real.sq_sqrt hb]
    rw [h₂,sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  have h₃ : |√a-√b|^2 ≤ (1e-15:ℝ)^2 := h₁.trans (h.trans (by norm_num))
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp h₃

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Score -/
@[expose] public section

/-! Claim E.18. The squared score, the jump sum and the static slope of the two trial
families are the functionals of the evaluator. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A source integral, cell by cell, for a function given separately on every cell. -/
theorem source_cells {m : ℕ} {a : Fin (m+2) → ℝ} {L : ℝ} (h0 : a 0 = -L)
    (hL : a (Fin.last (m+1)) = L) (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ)
    {H : ℝ → ℝ} {G : Fin (m+1) → ℝ → ℝ}
    (hH : ∀ i, ∀ s ∈ Ioc (a i.castSucc) (a i.succ), H s = G i s)
    (hG : ∀ i, ContinuousOn (G i) (Icc (a i.castSucc) (a i.succ))) :
    ∫ s, H s ∂(mu Reference.classical L) = ∑ i : Fin (m+1), ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (a i.castSucc) (a i.succ) z*G i (blend (a i.castSucc) (a i.succ) z) := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  let J : ℝ → ℝ := fun s => H s*Central.dens Reference.classical s
  have hv : ((⟨Reference.classical.σ^2,sq_nonneg _⟩ : NNReal)) ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (5:ℝ)^2 = 0 at h'
    norm_num at h'
  have h₁ : ∫ s, H s ∂(mu Reference.classical L) = ∫ s in (-L)..L, J s := by
    have hle : -L ≤ L := by
      rw [←h0,←hL]; exact hm.monotone (Fin.zero_le _)
    rw [mu,←integral_indicator measurableSet_Icc,Parameters.source,
      integral_gaussianReal_eq_integral_smul hv,intervalIntegral.integral_of_le hle,
      ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (-L) L
    · simp only [indicator_of_mem hs,smul_eq_mul,J,Central.dens]
      ring
    simp only [indicator_of_notMem hs,smul_zero]
  have hi (i : Fin (m+1)) : IntervalIntegrable J volume (a i.castSucc) (a i.succ) ∧
      ∫ s in a i.castSucc..a i.succ, J s = ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*G i (blend (a i.castSucc) (a i.succ) z) := by
    have he : ∀ s ∈ Ioc (a i.castSucc) (a i.succ), G i s*
        Central.dens Reference.classical s = J s := fun s hs => by
      simp only [J]; rw [hH i s hs]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha i).le]
      exact ((((hG i).mul dens_cont.continuousOn).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).congr_fun he measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (ha i).le,←setIntegral_congr_fun measurableSet_Ioc he,
      ←intervalIntegral.integral_of_le (ha i).le,cell_integral (ha i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [density_dens]
    ring
  let b : ℕ → ℝ := fun k => if h : k < m+2 then a ⟨k,h⟩ else 0
  have hb (i : Fin (m+1)) : b i.val = a i.castSucc ∧ b (i.val+1) = a i.succ := by
    constructor
    · exact dif_pos (show i.val < m+2 by omega)
    · exact dif_pos (show i.val+1 < m+2 by omega)
  have h₂ := intervalIntegral.sum_integral_adjacent_intervals (f := J) (μ := volume) (a := b)
    (n := m+1) fun k hk => by
      have h := (hi ⟨k,hk⟩).1
      rw [←(hb ⟨k,hk⟩).1,←(hb ⟨k,hk⟩).2] at h
      exact h
  have hb0 : b 0 = -L := by rw [←h0]; exact dif_pos (by omega)
  have hbn : b (m+1) = L := by rw [←hL]; exact dif_pos (by omega)
  rw [h₁,←hb0,←hbn,←h₂,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hb i).1,(hb i).2]
  exact (hi i).2

/-- The nominal policy on one cell. -/
theorem basic_cell {m : ℕ} {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {x : ℝ}
    (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ) (i : Fin (m+1)) {s : ℝ}
    (hs : s ∈ Ioc (a i.castSucc) (a i.succ)) : basic a P x s = u a P x i s := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  unfold basic assemble
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hs _
  · intro j _ hj
    refine indicator_of_notMem (fun hc => ?_) _
    rcases lt_or_gt_of_ne hj with hj|hj
    · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show j.castSucc < i.castSucc from hj))
      linarith only [this,hc.2,hs.1]
    · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show i.castSucc < j.castSucc from hj))
      linarith only [this,hc.1,hs.2]
  · intro hn
    exact absurd (Finset.mem_univ i) hn

namespace Match
variable {m : ℕ} {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {U : Set ℂ} {B θ : ℝ} {I : Set ℝ}

/-- The static slope is the row of the evaluator, for every real cell coordinate. -/
theorem slope_row (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    ((q.slope θ i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z):ℝ):ℂ) =
      t.shape.rowC i (X θ) z := by
  rw [hq.slope hi hx,t.row_real]

theorem slope_cont (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) :
    ContinuousOn (q.slope θ i) (Icc (q.nodes θ i.castSucc) (q.nodes θ i.succ)) := by
  have hw := hq.width h (hi.mem hx) i
  set l := q.nodes θ i.castSucc
  set r := q.nodes θ i.succ
  have hp : 0 < r-l := by linarith only [hw]
  let e : ℝ → ℝ := fun s => 2*(s-l)/(r-l)-1
  have he : Continuous e := by unfold e; fun_prop
  have hb (s : ℝ) : blend l r (e s) = s := by
    simp only [e,blend]
    field_simp
    ring
  have hm : MapsTo e (Icc l r) (Icc (-1) 1) := fun s hs => by
    have h₁ : 0 ≤ 2*(s-l)/(r-l) := div_nonneg (by linarith only [hs.1]) hp.le
    have h₂ : 2*(s-l)/(r-l) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [hs.2])
    constructor <;> simp only [e] <;> linarith only [h₁,h₂]
  refine (Complex.continuous_re.comp_continuousOn ((hi.rowC_cont hx i).comp he.continuousOn
    hm)).congr fun s _ => ?_
  have h₁ := hq.slope_row hi hx i (e s)
  change ((q.slope θ i (blend l r (e s)):ℝ):ℂ) = _ at h₁
  rw [hb] at h₁
  simp only [Function.comp_apply]
  rw [←h₁,Complex.ofReal_re]

/-- The squared score. -/
theorem score (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) :
    Outer.Debit.TrialCost.score Reference.classical q.level
      (basic (q.nodes θ) q.coeff (q.arg θ))^2 = (t.family (X θ)).etaSq := by
  have hw := hq.width h (hi.mem hx)
  rw [Outer.Debit.TrialCost.score,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  change ∫ s, (gradient (mu Reference.classical q.level) id
    (basic (q.nodes θ) q.coeff (q.arg θ)) 0 0.04 s)^2 ∂(mu Reference.classical q.level) = _
  rw [source_cells (G := fun i s => (q.slope θ i s)^2) (q.ends θ).1 (q.ends θ).2 hw ?_
    fun i => (hq.slope_cont hi hx i).pow 2]
  · rw [Family.etaSq,Family.exactMaterial]
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [hq.slope hi hx,hq.nodes,hq.nodes]
    rfl
  intro i s hs
  have h₁ := basic_cell (P := q.coeff) (x := q.arg θ) hw i hs
  simp only [gradient,h₁]
  rfl

theorem jump (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (k : Fin m) : q.jump θ k = (t.family (X θ)).jump (t.family (X θ)).fit k := by
  have h₁ : blend (q.nodes θ k.castSucc.castSucc) (q.nodes θ k.castSucc.succ) 1 =
      q.nodes θ k.succ.castSucc := by
    rw [blend,Fin.succ_castSucc]; ring
  have h₂ : blend (q.nodes θ k.succ.castSucc) (q.nodes θ k.succ.succ) (-1) =
      q.nodes θ k.succ.castSucc := by rw [blend]; ring
  have h₃ := hq.price hi hx k.castSucc 1
  have h₄ := hq.price hi hx k.succ (-1)
  rw [h₁] at h₃
  rw [h₂] at h₄
  rw [Family.jump,←h₃,←h₄]
  rfl

/-- The weighted jumps away from the pinned cut. -/
theorem jumps (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (p : Fin m) :
    InnerPaper.Near.TrialGrid.Static.jumpSum q.level q.nodes q.coeff q.arg p θ =
      (t.family (X θ)).zetaSq p := by
  rw [InnerPaper.Near.TrialGrid.Static.jumpSum,Family.zetaSq,Family.boundary,Family.freeCuts,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = p
  · rw [if_pos hk,if_neg (not_not.mpr hk)]
  rw [if_neg hk,if_pos hk]
  change Central.dens Reference.classical (q.nodes θ k.succ.castSucc)*q.jump θ k^2 = _
  rw [hq.jump hi hx,hq.nodes,dens_classical,Family.edgeTerm,if_pos rfl]
  rfl

end Match

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Samples -/
@[expose] public section

/-! Claim E.18. Square and strip tests of the static tables, reduced to finite node
values of the evaluator family. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
open InnerPaper.Near.TrialGrid.Static
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-- Existing producer: `fun _ _ _ h => h.expands` (`Ellipse.expands`, V14NewGramEllipse). -/
def Expands : Prop := ∀ (M r : ℝ) (F : ℂ → ℂ), Ellipse M r F →
  Expansion M r (fun t => (F (Real.cos t)).re)

/-- A panel of phases in complex coordinates. -/
structure Chart (X : ℝ → ℝ) (U : Set ℂ) (I : Set ℝ) (r c h : ℝ) (pt : ℂ → ℂ) : Prop where
  radius : 1 < r
  smooth : Differentiable ℂ pt
  inside : ∀ z : ℂ, ‖z‖ ∈ Icc 1 r → pt (jouk z) ∈ U
  real : ∀ τ : ℝ, pt τ = (X (c+h*τ):ℂ)
  range : ∀ τ ∈ Icc (-1:ℝ) 1, X (c+h*τ) ∈ I

theorem Chart.ellipse {X : ℝ → ℝ} {U : Set ℂ} {I : Set ℝ} {r c h M : ℝ} {pt F : ℂ → ℂ}
    (ch : Chart X U I r c h pt) (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hM : ∀ x ∈ U, ‖F x‖ ≤ M) : Ellipse M r (fun τ => F (pt τ)) :=
  ⟨ch.radius,fun z hz => (hF.differentiableAt (hU.mem_nhds (ch.inside z hz))).comp (jouk z)
    (ch.smooth _),fun z hz => hM _ (ch.inside z ⟨by rw [hz]; exact ch.radius.le,hz.le⟩)⟩

theorem jouk_cell {z : ℂ} {q : ℝ} (hq : |q| ≤ 1.15) (hz : ‖z‖ ∈ Icc (1:ℝ) 5.8) :
    ‖(q:ℂ)*jouk z‖ ≤ 3.44 := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 5.973 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.1]
  have hb : ‖jouk z‖ ≤ 2.9865 := by
    rw [jouk,norm_div,Complex.norm_ofNat]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    linarith only [hs,h]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hq hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The finite node table of one static panel, in terms of the evaluator family. -/
structure StaticNodes {m : ℕ} (g : ℝ → Family (m+1)) (n l : ℕ) (c h q A B v : ℝ) (p : Fin m)
    (track : Fin (m+1) → Prop) : Prop where
  eta : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ A ∧ |√(g (panel c h (node n j))).etaSq-y| ≤ 2.9e-13
  zeta : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ B ∧ |√((g (panel c h (node n j))).zetaSq p)-y| ≤ 1.09e-12
  rows : ∀ i, track i → ∀ j : ℕ, j ≤ l → ∀ k : ℕ, k ≤ 24 → ∃ y : ℝ, |y| ≤ v ∧
    |givenRow true (g (panel c h (node l j))).fit (g (panel c h (node l j))).phase
      (g (panel c h (node l j))).shift ((g (panel c h (node l j))).cuts i.castSucc)
      ((g (panel c h (node l j))).cuts i.succ) ((g (panel c h (node l j))).cells i)
      (q*Real.cos (node 24 k))-y| ≤ 2.9e-13

theorem cos_unit (t : ℝ) : Real.cos t ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩

theorem place_blend (a b q z : ℝ) : place a b q z = blend a b (q*Real.cos z) := by
  rw [place,blend]; ring

section tests
variable {m : ℕ} {w : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {I : Set ℝ} {pt : ℂ → ℂ}
  {u₁ u₂ B r c h : ℝ} {n l : ℕ}
  (E : Expands) (hq : Match w t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I)
  (ch : Chart X (box u₁ u₂) I r c h pt)
include E hq hi ch

theorem gradient_test {v : ℝ} (hN : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧
      |√(t.family (X (panel c h (node n j)))).etaSq-y| ≤ 2.9e-13) :
    SquareTest n r c h v 3e-13 (fun s => Outer.Debit.TrialCost.score Reference.classical w.level
      (basic (w.nodes s) w.coeff (w.arg s))^2) := by
  let f : ℝ → ℝ := fun s => (t.shape.squareT B (pt (Real.cos s))).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hf (s : ℝ) : 0 ≤ f s := by
    obtain ⟨a,ha,he⟩ := t.squareT_real (x := X (panel c h s)) B fun i => by
      have := hq.width hg (hi.mem (hx s)) i
      rw [hq.nodes,hq.nodes] at this
      exact this.le
    simp only [f]
    rw [hp,he,Complex.ofReal_re]
    exact ha
  have hd (s : ℝ) : |(t.family (X (panel c h s))).etaSq-f s| ≤ 1e-30 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (hi.square_omitted (hx s))
    rw [t.square_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨f,fun s => √(f s),E _ _ _ (ch.ellipse (box_open _ _) hg.squareT_diff
    fun x hx => hg.squareT_bound hx),fun j hj => ?_,fun j _ => (Real.sq_sqrt (hf _)).symm,
    fun s _ => ?_⟩
  · obtain ⟨y,hy,he⟩ := hN j hj
    refine ⟨y,hy,?_⟩
    have h₀ : 0 ≤ (t.family (X (panel c h (node n j)))).etaSq := by
      rw [←hq.score hi (hx _)]; exact sq_nonneg _
    have h₁ := root_near h₀ (hf (node n j)) (hd _)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  beta_reduce
  rw [hq.score hi (hx s)]
  exact hd s

theorem jump_test {v : ℝ} (p : Fin m) (hN : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧
      |√((t.family (X (panel c h (node n j)))).zetaSq p)-y| ≤ 1.09e-12) :
    SquareTest n r c h v 1.1e-12 (jumpSum w.level w.nodes w.coeff w.arg p) := by
  let f : ℝ → ℝ := fun s => (t.shape.jumpT B p (pt (Real.cos s))).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hf (s : ℝ) : 0 ≤ f s := by
    obtain ⟨a,ha,he⟩ := t.jumpT_real (x := X (panel c h s)) B p
    simp only [f]
    rw [hp,he,Complex.ofReal_re]
    exact ha
  have hd (s : ℝ) : |(t.family (X (panel c h s))).zetaSq p-f s| ≤ 1e-30 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (hi.jump_omitted p (hx s))
    rw [t.jumps_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨f,fun s => √(f s),E _ _ _ (ch.ellipse (box_open _ _) (hg.jumpT_diff p)
    fun x hx => hg.jumpT_bound p hx),fun j hj => ?_,fun j _ => (Real.sq_sqrt (hf _)).symm,
    fun s _ => ?_⟩
  · obtain ⟨y,hy,he⟩ := hN j hj
    refine ⟨y,hy,?_⟩
    have h₀ : 0 ≤ (t.family (X (panel c h (node n j)))).zetaSq p := by
      rw [←hq.jumps hi (hx _),jumpSum]
      refine Finset.sum_nonneg fun k _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg ..) (sq_nonneg _)
    have h₁ := root_near h₀ (hf (node n j)) (hd _)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  rw [hq.jumps hi (hx s)]
  exact hd s

variable {A E' K L V R : ℕ}

theorem strip_test (hc : t.check A E' K L V = true) (hs : Scale t A E' K L V u₁ u₂ B)
    {i : Fin (m+1)} (hk : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B)
    (hu : u₂ ≤ 0.8) {q v : ℝ} (hw : |q| ≤ 1.15)
    (hN : ∀ j : ℕ, j ≤ l → ∀ k : ℕ, k ≤ 24 → ∃ y : ℝ, |y| ≤ v ∧
      |givenRow true (t.family (X (panel c h (node l j)))).fit (X (panel c h (node l j)))
        (t.family (X (panel c h (node l j)))).shift (t.cuts i.castSucc) (t.cuts i.succ)
        (t.cells i) (q*Real.cos (node 24 k))-y| ≤ 2.9e-13) :
    StripTest l r c h q v (fun s => w.nodes s i.castSucc) (fun s => w.nodes s i.succ)
      (fun s => w.slope s i) := by
  let g : ℝ → ℝ → ℝ := fun s z => (t.shape.rowT B i (pt (Real.cos s)) (q*Real.cos z)).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hz (z : ℝ) : |q*Real.cos z| ≤ 1.15 := by
    rw [abs_mul]
    exact (mul_le_mul hw (Real.abs_cos_le_one z) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hd (s z : ℝ) : |givenRow true (t.family (X (panel c h s))).fit (X (panel c h s))
      (t.family (X (panel c h s))).shift (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i) (q*Real.cos z)-g s z| ≤ 1e-37 := by
    have h₁ := (Complex.abs_re_le_norm _).trans
      (Trial.strip_omitted hc hs hg hk hR hu hi (hx s) (hz z))
    rw [t.row_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨g,fun z _ => ?_,fun j _ => ?_,fun j hj k hk' => ?_,fun s _ z _ => ?_⟩
  · refine E _ _ (fun τ => t.shape.rowT B i (pt τ) (q*Real.cos z)) (ch.ellipse
      (F := fun x => t.shape.rowT B i x (q*Real.cos z)) (box_open _ _) ?_ fun x hx => ?_)
    · have h₁ := (hg.rowT_holo i).2 (q*Real.cos z)
      exact h₁.mono fun x hx => ⟨hx,mem_univ _⟩
    exact Trial.strip_phase_bound hc hs hg hk hR hu hx (hz z)
  · set x : ℝ := X (panel c h (node l j)) with hx'
    have hU : (x:ℂ) ∈ box u₁ u₂ := hi.mem (hx _)
    have h₁ : Ellipse 1e5 5.8 (fun ζ => t.rowZ B i x (q*ζ)) := by
      refine ⟨by norm_num,fun z _ => ?_,fun z hz => ?_⟩
      · exact ((Trial.rowZ_diff hg i hU).comp ((differentiable_const _).mul differentiable_id))
          (jouk z)
      exact Trial.strip_cell_bound hc hs hg hk hR hu hU
        (jouk_cell hw ⟨by rw [hz]; norm_num,hz.le⟩)
    have h₂ := E _ _ _ h₁
    refine Eq.mp (congrArg _ (funext fun z => ?_)) h₂
    simp only [g]
    rw [hp,←Complex.ofReal_mul,t.rowZ_real]
  · obtain ⟨y,hy,he⟩ := hN j hj k hk'
    refine ⟨y,hy,?_⟩
    have h₁ := hd (node l j) (node 24 k)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  have h₁ := hq.slope hi (hx s) i (q*Real.cos z)
  rw [place_blend]
  beta_reduce
  rw [h₁]
  exact (hd s z).trans (by norm_num)

end tests

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Static -/
@[expose] public section

/-! Claim E.18. The static tables of the arc and of the wide family from finitely many
values of the evaluator families. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
open InnerPaper.Near.TrialGrid.Static
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem arc_chart {c h : ℝ} (hh : 0 ≤ h) (h₁ : |arcX c|+2*h/pin*1.40834 < 1.06)
    (h₂ : 2*h/pin*0.99167 < 0.0445) (h₃ : |arcX c|+2*h/pin < 1.05) :
    Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 c h (arcPoint c h) where
  radius := by norm_num
  smooth := by unfold arcPoint; fun_prop
  inside := fun z hz => jouk_box hz (div_nonneg (by linarith only [hh]) pin_pos.le)
    (by norm_num) (by norm_num) h₁ h₂
  real := arc_point_real c h
  range := fun τ hτ => by
    have hb : 0 ≤ 2*h/pin := div_nonneg (by linarith only [hh]) pin_pos.le
    have he : arcX (c+h*τ) = arcX c+2*h/pin*τ := by unfold arcX; ring
    change |arcX (c+h*τ)| < 1.05
    rw [he]
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) h₃)
    rw [abs_mul,abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) hb).trans_eq (mul_one _)

theorem original_chart {i : ℕ} (hi : i < 28) :
    Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 (center12 i) span12
      (arcPoint (center12 i) span12) := by
  have hv : (i:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hp := pin_pos.ne'
  have h₁ : arcX (center12 i) = (i+1/2)/14-1 := by
    rw [arcX,center12]
    field_simp
    ring
  have h₂ : 2*span12/pin = 0.625/14 := by
    rw [span12]
    field_simp
    ring
  have h₃ : |((i:ℝ)+1/2)/14-1| ≤ 27/28 := by
    rw [abs_le]
    constructor <;> linarith only [hv,Nat.cast_nonneg (α := ℝ) i]
  refine arc_chart (by norm_num [span12,pin]) ?_ (by rw [h₂]; norm_num) ?_
  all_goals
    rw [h₁,h₂]
    norm_num at h₃ ⊢
    linarith only [h₃]

theorem extended_chart : Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 (pin+0.035) 0.04375
    (arcPoint (pin+0.035) 0.04375) := by
  refine arc_chart (by norm_num) ?_ (by norm_num [pin]) ?_
  all_goals
    rw [arcX,abs_of_pos (by norm_num [pin])]
    norm_num [pin]

theorem wide_chart {c : ℝ} (hc : |c-pin| ≤ 0.06) :
    Chart wideX (box 1.134 0.43) {x | |x| < 1.13} 1.9 c 0.10 (widePoint c) where
  radius := by norm_num
  smooth := by unfold widePoint; fun_prop
  inside := fun z hz => by
    have hx : |wideX c| ≤ 0.375 := by
      rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
      exact hc.trans (by norm_num)
    exact jouk_box (P := 1.21316) (Q := 0.68685) hz (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hx]) (by norm_num)
  real := wide_point_real c
  range := fun τ hτ => by
    refine wide_range ?_
    have h₁ := abs_le.mp hc
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,hτ.1,hτ.2]

def arcTrack (i : Fin 12) : Prop := i ≠ 0 ∧ i ≠ 11

theorem arc_match {w : Force.Family 11} (h₁ : w.nodes = short) (h₂ : w.coeff = Outer.Arc.cells)
    (h₃ : w.arg = Outer.Arc.argument) : Match w arcTrial arcX := by
  refine ⟨fun θ j => ?_,h₂,h₃,arcX_rate⟩
  rw [h₁]
  rfl
theorem wide_match {w : Force.Family 12} (h₁ : w.nodes = Outer.Debit.Moving.Trial.wide)
    (h₂ : w.coeff = Outer.Wide13.cells) (h₃ : w.arg = Outer.Wide13.argument) :
    Match w wideTrial wideX := by
  refine ⟨fun θ j => ?_,h₂,h₃,wideX_rate⟩
  rw [h₁]
  rfl

/-- One arc panel of the static tables. -/
theorem arc_samples (E : Expands) {w : Force.Family 11} (h₀ : w.level = 44) (h₁ : w.nodes = short)
    (h₂ : w.coeff = Outer.Arc.cells) (h₃ : w.arg = Outer.Arc.argument) {c h A B : ℝ}
    (ch : Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 c h (arcPoint c h))
    (hN : StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 c h 1.14 A B 2.1e-12 5 arcTrack) :
    Samples 110 55 2.4 c h 1.14 A B 2.1e-12 44 short Outer.Arc.cells Outer.Arc.argument 5
      (fun i => i ≠ 0 ∧ i ≠ 11) := by
  have hq := arc_match h₁ h₂ h₃
  have hf (θ : ℝ) := arc_family (arcX θ)
  have a₁ := gradient_test E hq arc_inner ch (n := 110) (v := A) fun j hj => by
    rw [hf]; exact hN.eta j hj
  have a₂ := jump_test E hq arc_inner ch (n := 110) (v := B) 5 fun j hj => by
    rw [hf]; exact hN.zeta j hj
  rw [h₀,h₁,h₂,h₃] at a₁ a₂
  refine ⟨a₁,a₂,fun i hi => ?_⟩
  have a₃ := strip_test E hq arc_inner ch (l := 55) (q := 1.14) (v := 2.1e-12) arc_check arc_scale
    (arc_strips i hi) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num) fun j hj k hk => by
      rw [hf]; exact hN.rows i hi j hj k hk
  unfold Force.Family.slope at a₃
  rw [h₀,h₁,h₂,h₃] at a₃
  exact a₃

/-- One wide panel of the static tables. -/
theorem wide_samples (E : Expands) {w : Force.Family 12} (h₀ : w.level = 49.4)
    (h₁ : w.nodes = Outer.Debit.Moving.Trial.wide)
    (h₂ : w.coeff = Outer.Wide13.cells) (h₃ : w.arg = Outer.Wide13.argument) {c : ℝ}
    (hc : |c-pin| ≤ 0.06)
    (hN : StaticNodes (fun θ => wideFamily (wideX θ)) 240 120 c 0.10 1.15 4e-30 2e-31 1.2e-12 6
      (fun _ => True)) : wideSamples c := by
  have hq := wide_match h₁ h₂ h₃
  have hf (θ : ℝ) := wide_family (wideX θ)
  have a₁ := gradient_test E hq wide_inner (wide_chart hc) (n := 240) (v := 4e-30) fun j hj => by
    rw [hf]; exact hN.eta j hj
  have a₂ := jump_test E hq wide_inner (wide_chart hc) (n := 240) (v := 2e-31) 6 fun j hj => by
    rw [hf]; exact hN.zeta j hj
  rw [h₀,h₁,h₂,h₃] at a₁ a₂
  refine ⟨a₁,a₂,fun i _ => ?_⟩
  have a₃ := strip_test E hq wide_inner (wide_chart hc) (l := 120) (q := 1.15) (v := 1.2e-12)
    wide_check wide_scale (wide_strips i) (by norm_num) (by norm_num)
    (by rw [abs_of_pos] <;> norm_num) fun j hj k hk => by
      rw [hf]; exact hN.rows i trivial j hj k hk
  unfold Force.Family.slope at a₃
  rw [h₀,h₁,h₂,h₃] at a₃
  exact a₃

/-- The whole static table, from finitely many values of the two evaluator families. -/
theorem static_tables (E : Expands)
    {w : Force.Family 11} (h₀ : w.level = 44) (h₁ : w.nodes = short)
    (h₂ : w.coeff = Outer.Arc.cells) (h₃ : w.arg = Outer.Arc.argument)
    {v : Force.Family 12} (k₀ : v.level = 49.4) (k₁ : v.nodes = Outer.Debit.Moving.Trial.wide)
    (k₂ : v.coeff = Outer.Wide13.cells) (k₃ : v.arg = Outer.Wide13.argument)
    (hO : ∀ i : ℕ, i < 28 → StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 (center12 i) span12
      1.14 1e-26 1e-23 2.1e-12 5 arcTrack)
    (hE : StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 (pin+0.035) 0.04375
      1.14 1e-24 5e-26 2.1e-12 5 arcTrack)
    (hW : ∀ c ∈ ({pin-0.06,pin+0.06} : Set ℝ), StaticNodes (fun θ => wideFamily (wideX θ))
      240 120 c 0.10 1.15 4e-30 2e-31 1.2e-12 6 (fun _ => True)) : Tables where
  first := fun i hi => arc_samples E h₀ h₁ h₂ h₃ (original_chart hi) (hO i hi)
  next := arc_samples E h₀ h₁ h₂ h₃ extended_chart hE
  wide := fun c hc => wide_samples E k₀ k₁ k₂ k₃ (by
    rcases hc with rfl|rfl <;> norm_num [abs_of_pos,abs_of_neg]) (hW c hc)

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Join_T -/
@[expose] public section

/-! Claim E.18: from the node certificates to the interpolation statements `Original`, `Extended` and `WideThirteen` for
the actual costs `arcCost` and `wideCost`. -/
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension.Assembly
open Bernstein.Tables
open InnerPaper.Near.TrialGrid (arcCost wideCost)
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ### The derivatives of the two costs -/

theorem arc_deriv {θ : ℝ} (hθ : θ ∈ Icc 0 (pin+0.07)) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt arcCost (arcFamily (arcX t)).continuousForce t := by
  have h₀ : θ ∈ Icc (0:ℝ) (Outer.Debit.phase+0.070) := by
    refine ⟨hθ.1,hθ.2.trans (le_of_eq ?_)⟩
    norm_num [pin,Outer.Debit.phase]
  have h := Outer.Arc.Endpoint.Right.inside_open.mem_nhds (Outer.Arc.Endpoint.Right.arc_interior h₀)
  filter_upwards [h] with t ht
  have h₁ : |arcX t| < 1.05 := ht.2
  rw [←arc_terms (q := Outer.Arc.Endpoint.Right.model) rfl rfl rfl h₁]
  exact Outer.Arc.Endpoint.Right.variation_actual ht

theorem wide_deriv {θ : ℝ} (hθ : |θ-pin| ≤ 0.12) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt wideCost (wideFamily (wideX t)).continuousForce t := by
  have h₀ : |θ-Outer.Debit.phase| ≤ 0.12 := hθ
  have h := Outer.Wide13.Decoder.inside_open.mem_nhds (Outer.Wide13.Decoder.wide_interior h₀)
  filter_upwards [h] with t ht
  have h₁ : |wideX t| < 1.05 := ht.2
  rw [←wide_terms (q := Outer.Wide13.Decoder.model) rfl rfl rfl (h₁.trans (by norm_num))]
  exact Outer.Wide13.Decoder.variation_actual ht

/-! ### The nodes -/





/-! ### The three interpolation statements -/





end Wits.Gaussian.V14.Interpolation.Extension.Assembly
end
end

/- Source module: B4_M -/
@[expose] public section

/-! ### B4 -/
section
/-! Lane B, part 4: the error of the sums of one cell at one mesh point. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Finset Real

theorem exp_tail {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : exp y-∑ m ∈ Finset.range n, y^m/m.factorial ≤ y^n/n.factorial*exp y := by
  have hs := Real.summable_pow_div_factorial y
  have he : exp y = ∑' m : ℕ, y^m/m.factorial := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have h₁ : exp y-∑ m ∈ Finset.range n, y^m/m.factorial = ∑' m : ℕ, y^(m+n)/(m+n).factorial := by
    rw [he,←hs.sum_add_tsum_nat_add n]; ring
  have hs' := (summable_nat_add_iff n).mpr hs
  rw [h₁]
  conv_rhs => rw [he,←tsum_mul_left]
  refine hs'.tsum_le_tsum (fun m => ?_) (hs.mul_left _)
  have h₂ : (m.factorial*n.factorial:ℝ) ≤ (m+n).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  have h₃ : (0:ℝ) < m.factorial*n.factorial := by positivity
  calc y^(m+n)/(m+n).factorial ≤ y^(m+n)/(m.factorial*n.factorial) := div_le_div_of_nonneg_left (by positivity) h₃ h₂
    _ = _ := by rw [pow_add]; field_simp; (try ring)
theorem exp_rem (u : ℝ) (n : ℕ) : |exp u-∑ m ∈ Finset.range n, u^m/m.factorial| ≤ |u|^n/n.factorial*exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (u:ℂ) n
  have e : Complex.exp (u:ℂ)-∑ m ∈ Finset.range n, (u:ℂ)^m/m.factorial = ((exp u-∑ m ∈ Finset.range n, u^m/m.factorial:ℝ):ℂ) := by push_cast; rfl
  rw [e,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans (exp_tail (abs_nonneg _) n)

section
variable {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x : ℝ}
/-- moment `n` and the two exact sums; `L = l/135` is the distance to the centre, `x = l/540` -/
def mom (K : ℝ) (m o : ι → ℝ) (n : ℕ) : ℝ := K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^n
def wex (K : ℝ) (m o : ι → ℝ) (L : ℝ) (q : ℕ) : ℝ := K*∑ j, m j*exp (-((L-o j)^2/2))*(4*o j)^q

theorem mom_even (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) {n : ℕ} (hn : Even n) : 0 ≤ mom K m o n :=
  mul_nonneg hK (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hm j) (exp_pos _).le) (hn.pow_nonneg _))
theorem mom_abs (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (n : ℕ) : |mom K m o n| ≤ (4*S)^n*mom K m o 0 := by
  rw [mom,mom,abs_mul,abs_of_nonneg hK,mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) hK
  have h₀ : 0 ≤ m j*exp (-(o j^2/2)) := mul_nonneg (hm j) (exp_pos _).le
  rw [abs_mul,abs_of_nonneg h₀,pow_zero,mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [ho j]) n
/-- Taylor sum of the exact sum -/
theorem wex_taylor (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x) (q : ℕ) :
    |wex K m o L q-exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q)| ≤
      exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 := by
  have e₁ : exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q) =
      K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2))*∑ n ∈ Finset.range 20, (x*(4*o j))^n/n.factorial := by
    simp only [mom,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
    rw [mul_pow,pow_add]; ring
  have e₂ : wex K m o L q = K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2))*exp (x*(4*o j)) := by
    rw [wex]; congr 1
    refine sum_congr rfl fun j _ => ?_
    have : exp (-((L-o j)^2/2)) = exp (-(o j^2/2))*exp (-(L^2/2))*exp (x*(4*o j)) := by
      rw [←exp_add,←exp_add]; congr 1; rw [hx]; ring
    rw [this]; ring
  have e₃ : exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 =
      K*∑ j, m j*exp (-(o j^2/2))*exp (-(L^2/2))*((4*S)^q*(|x|^20/Nat.factorial 20*(4*o j)^20*exp (4*S*|x|))) := by
    rw [mom]; simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e₁,e₂,e₃,←mul_sub,←sum_sub_distrib,abs_mul,abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) hK
  have h₀ : 0 ≤ m j*exp (-(o j^2/2))*exp (-(L^2/2)) := mul_nonneg (mul_nonneg (hm j) (exp_pos _).le) (exp_pos _).le
  have hS : 0 ≤ S := (abs_nonneg _).trans (ho j)
  have h₄ : |4*o j| ≤ 4*S := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [ho j]
  rw [←mul_sub,show m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2)) = m j*exp (-(o j^2/2))*exp (-(L^2/2))*(4*o j)^q by ring,abs_mul,abs_mul,abs_of_nonneg h₀,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  rw [abs_pow]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₄ q) ((exp_rem _ 20).trans ?_) (abs_nonneg _) (by positivity)
  have h₅ : |x*(4*o j)|^20 = |x|^20*(4*o j)^20 := by rw [abs_mul,mul_pow,Even.pow_abs (by decide : Even 20) (4*o j)]
  have h₆ : exp |x*(4*o j)| ≤ exp (4*S*|x|) := exp_le_exp.mpr (by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right h₄ (abs_nonneg _))
  rw [h₅,show |x|^20*(4*o j)^20/(Nat.factorial 20:ℝ) = |x|^20/Nat.factorial 20*(4*o j)^20 by ring]
  exact mul_le_mul_of_nonneg_left h₆ (mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _))
end

/-- the errors of the literal moments in a sum -/
def Pm (x : ℝ) (q : ℕ) : ℝ := ∑ n ∈ Finset.range 20, x^n/n.factorial*momErr (n+q)
theorem momErr_nonneg (n : ℕ) : 0 ≤ momErr n := by
  unfold momErr; split_ifs with h
  · positivity
  · have : (8:ℝ) ≤ n := by exact_mod_cast (not_le.mp h).le
    exact div_nonneg (by linarith) (by positivity)
theorem momErr_le {n : ℕ} (hn : n ≤ 20) : momErr n ≤ 1/2^57 := by
  unfold momErr; interval_cases n <;> norm_num

/-- the computed sums: digits `d` of the table row, moments `a` -/
theorem cell_error {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x Λ θ : ℝ} (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x)
    {d a : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hxs : x = s*|x|)
    (hd : ∑ n ∈ Finset.range 20, |d n-exp (-(L^2/2))*|x|^n/n.factorial| ≤ θ) (ha : ∀ n ≤ 20, |mom K m o n-a n| ≤ momErr n)
    (hΛ : ∀ n ≤ 20, (4*S)^n ≤ Λ) {q : ℕ} (hq : q ≤ 1) :
    |∑ n ∈ Finset.range 20, s^n*d n*a (n+q)-wex K m o L q| ≤ exp (-(L^2/2))*Pm |x| q+θ*(Λ*mom K m o 0+1/2^57)+
      exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 := by
  have h₀ := mom_even (o:=o) hK hm (n:=0) (by decide)
  have hsn : ∀ n : ℕ, |s^n| = 1 := fun n => by rcases hs with rfl | rfl <;> simp
  have hxn : ∀ n : ℕ, x^n = s^n*|x|^n := fun n => by rw [←mul_pow,←hxs]
  have hA : ∀ n ≤ 20, |a n| ≤ Λ*mom K m o 0+1/2^57 := fun n hn => by
    have h₁ := (mom_abs hK hm ho n).trans (mul_le_mul_of_nonneg_right (hΛ n hn) h₀)
    have h₂ := (ha n hn).trans (momErr_le hn)
    have := abs_sub_abs_le_abs_sub (a n) (mom K m o n)
    rw [abs_sub_comm] at h₂
    linarith
  have h₁ : |∑ n ∈ Finset.range 20, s^n*d n*a (n+q)-exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q)| ≤
      exp (-(L^2/2))*Pm |x| q+θ*(Λ*mom K m o 0+1/2^57) := by
    have hB : 0 ≤ Λ*mom K m o 0+1/2^57 := (abs_nonneg _).trans (hA 0 (by norm_num))
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hd hB) _)
    rw [Pm,mul_sum,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    have hn : n+q ≤ 20 := by have := Finset.mem_range.mp hn; omega
    have e : s^n*d n*a (n+q)-exp (-(L^2/2))*(x^n/n.factorial*mom K m o (n+q)) =
        s^n*(exp (-(L^2/2))*(|x|^n/n.factorial)*(a (n+q)-mom K m o (n+q))+(d n-exp (-(L^2/2))*|x|^n/n.factorial)*a (n+q)) := by rw [hxn]; ring
    rw [e,abs_mul,hsn,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity),mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (exp_pos _).le
      rw [abs_sub_comm]; exact ha _ hn
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _ hn) (abs_nonneg _)
  have h₂ := wex_taylor (q:=q) hK hm ho hx
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
end PanPlan
end
end

/-! ### CS2 -/
section
/-! Lane C, analytic part: the mass at a mesh point, its size in terms of the nearest cell, and the error of one receiver value. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian (unitFactor)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW nodes_checked)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family)

/-! ### Numbers -/
def K5 : ℝ := 5*√(2*π)
theorem sq2pi : √(2*π)*√(2*π) = 2*π := Real.mul_self_sqrt (by positivity)
theorem K5_pos : 0 < K5 := by unfold K5; positivity
theorem root_bd : 2.5066 ≤ √(2*π) ∧ √(2*π) ≤ 2.5067 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d6])
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
theorem K5_bd : 12.533 ≤ K5 ∧ K5 ≤ 12.5335 := by unfold K5; constructor <;> linarith [root_bd.1, root_bd.2]
theorem uf_eq : unitFactor = 1/√(2*π) := by unfold unitFactor; simp
theorem uf_K5 : 10*π*unitFactor = K5 := by
  have h : 0 < √(2*π) := by positivity
  rw [uf_eq, K5, mul_one_div, div_eq_iff h.ne', mul_assoc, sq2pi]; ring
theorem uf_pos : 0 < unitFactor := by rw [uf_eq]; positivity
theorem uf_le : unitFactor ≤ 0.39895 := by
  rw [uf_eq, div_le_iff₀ (by positivity)]; linarith [root_bd.1]

theorem exp_nat_le (n : ℕ) : exp n ≤ 2.7182818286^n := by
  rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le n
theorem exp_neg_nat_le (n : ℕ) : exp (-n) ≤ (1/2.7182818283)^n := by
  rw [Real.exp_neg, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le) n
theorem exp_small {x : ℝ} (hx : x < 1) : exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  rw [le_div_iff₀ (by linarith)]
  have h0 := exp_pos x
  have h2 : exp x*(-x+1) ≤ exp x*(exp x)⁻¹ := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_inv_cancel₀ h0.ne'] at h2; linarith
theorem e42 : exp (-42) ≤ 5.76e-19 := (exp_neg_nat_le 42).trans (by norm_num)
theorem e626 : exp 6.2664 ≤ 550 := by
  rw [show (6.2664:ℝ) = ((6:ℕ):ℝ)+0.2664 by norm_num, Real.exp_add]
  exact (mul_le_mul (exp_nat_le 6) (exp_small (by norm_num)) (exp_pos _).le (by positivity)).trans (by norm_num)
theorem e54 : exp 5.4832 ≤ 243 := by
  rw [show (5.4832:ℝ) = ((5:ℕ):ℝ)+((16:ℕ):ℝ)*0.0302 by norm_num, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (exp_nat_le 5) (pow_le_pow_left₀ (exp_pos _).le (exp_small (by norm_num)) 16) (by positivity) (by positivity)).trans (by norm_num)
theorem e65 : exp 6.5632 ≤ 730 := by
  rw [show (6.5632:ℝ) = ((6:ℕ):ℝ)+((8:ℕ):ℝ)*0.0704 by norm_num, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (exp_nat_le 6) (pow_le_pow_left₀ (exp_pos _).le (exp_small (by norm_num)) 8) (by positivity) (by positivity)).trans (by norm_num)
theorem e24 : exp 2.41 ≤ 20.1 := (exp_le_exp.mpr (by norm_num : (2.41:ℝ) ≤ ((3:ℕ):ℝ))).trans ((exp_nat_le 3).trans (by norm_num))
theorem e53 : (1:ℝ)/2^76*(1/5) ≤ exp (-53.55) := by
  have h1 : (0.35:ℝ) ≤ exp (-0.55+1)*exp (-1) := by
    rw [← Real.exp_add]; have := Real.add_one_le_exp (-0.55:ℝ); norm_num at this ⊢; linarith
  have h2 : exp (-53.55) = exp (-0.55)*(exp ((53:ℕ):ℝ))⁻¹ := by rw [← Real.exp_neg, ← Real.exp_add]; norm_num
  have h3 : (1/2.7182818286^53:ℝ) ≤ (exp ((53:ℕ):ℝ))⁻¹ := by rw [one_div]; exact inv_anti₀ (exp_pos _) (exp_nat_le 53)
  have h4 : (0.45:ℝ) ≤ exp (-0.55) := by have := Real.add_one_le_exp (-0.55:ℝ); linarith
  rw [h2]; exact le_trans (by norm_num) (mul_le_mul h4 h3 (by positivity) (exp_pos _).le)

/-! ### Contributions of the cells -/
variable {m : ℕ} (D : Desc m)
def ctr (i : Fin (m+1)) : ℝ := ((D.C i:ℝ)-8100)/135
/-- contribution of a cell to the mass, up to a constant -/
def part (i : Fin (m+1)) (y v : ℝ) : ℝ := ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))
def tot (y v : ℝ) : ℝ := ∑ i, part D i y v
def p0 (i : Fin (m+1)) (v : ℝ) : ℝ := ∑ j, (D.F v).nodeMass i j*exp (-(D.off i (ruleNode j) v^2/2))

theorem r_off (i : Fin (m+1)) (y z v : ℝ) : y-(D.F v).r i z = (y-ctr D i)-D.off i z v := by unfold Desc.off ctr; ring
theorem total_eq (y v : ℝ) : (D.F v).gridTotal y = unitFactor*tot D y v := by
  rw [Family.gridTotal, tot, mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [discreteW, part, mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [Family.joint, Family.nodeMass, gauss]; ring
theorem moment_eq (y v : ℝ) : (D.F v).gridMoment y-y*(D.F v).gridTotal y =
    unitFactor*∑ i, ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y) := by
  rw [Family.gridMoment, Family.gridTotal, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [discreteW, discreteW, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
  rw [Family.joint, Family.nodeMass, gauss]; ring
theorem massAt_eq (hm : ℕ) (y v : ℝ) : massAt D hm y v = 2^hm/2^16*K5*tot D y v := by
  rw [massAt, total_eq, ← uf_K5]; ring
theorem amp_eq (i : Fin (m+1)) (v : ℝ) : D.amp i 0 v = 2^(D.sh i)/2^16*K5*p0 D i v := by
  rw [Desc.amp, K5, p0]; simp

variable {D}
/-- what is used of `Good` at a phase of the panel -/
structure At (D : Desc m) (v : ℝ) : Prop where
  pos : ∀ i j, 0 < (D.F v).nodeMass i j
  lim : ∀ i j, |(D.F v).r i (ruleNode j)| ≤ 45
  total : ∑ i, ∑ j, (D.F v).nodeMass i j ≤ 1.01
theorem at_of (h : D.Good) {v : ℝ} (hv : |v| ≤ 1) : At D v :=
  ⟨fun i j => (h.cloud _ (h.range v hv)).positive (i,j), fun i j => (h.cloud _ (h.range v hv)).limits (i,j), h.total _ (h.range v hv)⟩
theorem off_le (hs : Sizes D) (i : Fin (m+1)) {z v : ℝ} (hz : |z| ≤ 1.15) (hv : |v| ≤ 1) : |D.off i z v| ≤ 0.2701 := (hs.off i z v hz hv).1
theorem node_le (j : Fin 48) : |ruleNode j| ≤ 1.15 := (nodes_checked j).2.le.trans (by norm_num)

theorem part_pos {v : ℝ} (h : At D v) (i : Fin (m+1)) (y : ℝ) : 0 < part D i y v :=
  sum_pos (fun j _ => mul_pos (h.pos i j) (exp_pos _)) univ_nonempty
theorem tot_pos {v : ℝ} (h : At D v) (y : ℝ) : 0 < tot D y v := sum_pos (fun i _ => part_pos h i y) univ_nonempty
theorem part_le_tot {v : ℝ} (h : At D v) (i : Fin (m+1)) (y : ℝ) : part D i y v ≤ tot D y v :=
  single_le_sum (f := fun i => part D i y v) (fun i _ => (part_pos h i y).le) (mem_univ i)

theorem exp_two {x o : ℝ} (ho : |o| ≤ 0.2701) : exp (-(x^2/2)-0.2701*|x|)*exp (-(o^2/2)) ≤ exp (-((x-o)^2/2)) ∧
    exp (-((x-o)^2/2)) ≤ exp (-(x^2/2)+0.2701*|x|)*exp (-(o^2/2)) := by
  have h1 : |x*o| ≤ |x| * 0.2701 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ho (abs_nonneg _)
  have h2 := abs_le.mp h1
  rw [← Real.exp_add, ← Real.exp_add]
  constructor <;> refine exp_le_exp.mpr ?_ <;> nlinarith [h2.1, h2.2]

theorem part_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) :
    exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|)*p0 D i v ≤ part D i y v ∧ part D i y v ≤ exp (-((y-ctr D i)^2/2)+0.2701*|y-ctr D i|)*p0 D i v := by
  rw [p0, part, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun j _ => ?_ <;> rw [r_off, mul_left_comm]
  · exact mul_le_mul_of_nonneg_left (exp_two (off_le hs i (node_le j) hv)).1 (h.pos i j).le
  · exact mul_le_mul_of_nonneg_left (exp_two (off_le hs i (node_le j) hv)).2 (h.pos i j).le

theorem p0_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) : 0.187/(2^(D.sh i)*K5) ≤ p0 D i v ∧ p0 D i v ≤ 8.001/(2^(D.sh i)*K5) := by
  have h := hs.mass i v hv
  rw [amp_eq] at h
  have hK : (0:ℝ) < 2^(D.sh i)*K5 := mul_pos (by positivity) K5_pos
  have e : 2^(D.sh i)/2^16*K5*p0 D i v = p0 D i v*(2^(D.sh i)*K5)/2^16 := by ring
  rw [e] at h
  constructor
  · rw [div_le_iff₀ hK]; exact (div_le_div_iff_of_pos_right (by positivity)).mp h.1
  · rw [le_div_iff₀ hK]; exact (div_le_div_iff_of_pos_right (by positivity)).mp h.2

/-- `n` is the cell whose centre is nearest to `y`; far cells are much farther -/
structure Near (D : Desc m) (y : ℝ) (n : Fin (m+1)) : Prop where
  dist : |y-ctr D n| ≤ 1361/135
  all : ∀ i, |y-ctr D n| ≤ |y-ctr D i|+0.0075 ∧ (11.6 < |y-ctr D i| → |y-ctr D n|+6.29 ≤ |y-ctr D i|)
  ex : D.sh n ≤ 48

theorem dist_lo (hs : Sizes D) {v z y : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (i : Fin (m+1)) : |y-ctr D i|-0.2701 ≤ |y-(D.F v).r i z| := by
  rw [r_off]; have := abs_sub_abs_le_abs_sub (y-ctr D i) (D.off i z v); linarith [off_le hs i hz hv]
theorem dist_hi (hs : Sizes D) {v z y : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (i : Fin (m+1)) : |y-(D.F v).r i z| ≤ |y-ctr D i|+0.2701 := by
  rw [r_off]; have := abs_sub (y-ctr D i) (D.off i z v); linarith [off_le hs i hz hv]

/-- signals of far cells -/
theorem far_term {u d : ℝ} (hu : 0 ≤ u) (h1 : 11.3299 ≤ d) (h2 : u+5.7498 ≤ d) : exp (-(d^2/2))*(1+d) ≤ 2*exp (-42)*exp (-(u^2/2)) := by
  have h3 : 1+d ≤ 2*exp (d/2) := by linarith [Real.add_one_le_exp (d/2)]
  have h4 : u^2 ≤ (d-5.7498)^2 := pow_le_pow_left₀ hu (by linarith) 2
  calc exp (-(d^2/2))*(1+d) ≤ exp (-(d^2/2))*(2*exp (d/2)) := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = 2*exp (-(d^2/2)+d/2) := by rw [Real.exp_add]; ring
    _ ≤ 2*exp (-42+-(u^2/2)) := by refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num); nlinarith
    _ = _ := by rw [Real.exp_add]; ring

theorem far_sum (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) :
    ∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) ≤ 0.03*part D n y v := by
  set u := |y-ctr D n|+0.2701 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : ∀ i, (if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) ≤
      (∑ j, (D.F v).nodeMass i j)*(2*exp (-42)*exp (-(u^2/2))) := by
    intro i
    split_ifs with hi
    · exact mul_nonneg (sum_nonneg fun j _ => (h.pos i j).le) (by positivity)
    · rw [sum_mul]; refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
      have h2 := dist_lo hs hv (node_le j) i (y := y)
      have h3 := (hn.all i).2 (not_le.mp hi)
      rw [← sq_abs (y-(D.F v).r i (ruleNode j))]
      exact far_term hu0 (by linarith [not_le.mp hi]) (by rw [hu]; linarith)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_mul]
  have h2 := (part_two hs hv h n y).1
  have h3 := (p0_two hs hv n).1
  have h4 : 0.187/(2^48*K5) ≤ p0 D n v := le_trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) K5_pos)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn.ex) K5_pos.le)) h3
  have h5 : exp (-(u^2/2)) ≤ exp (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|) := by
    refine exp_le_exp.mpr ?_; rw [hu]; nlinarith [sq_abs (y-ctr D n)]
  have h6 : (5.2e-17:ℝ) ≤ 0.187/(2^48*K5) := by
    rw [le_div_iff₀ (mul_pos (by positivity) K5_pos)]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left K5_bd.2 (by positivity)) (by norm_num)) (by norm_num)
  have h7 : exp (-(u^2/2))*5.2e-17 ≤ part D n y v :=
    (mul_le_mul h5 (h6.trans h4) (by norm_num) (exp_pos _).le).trans h2
  have h8 := exp_pos (-(u^2/2))
  calc (∑ i, ∑ j, (D.F v).nodeMass i j)*(2*exp (-42)*exp (-(u^2/2))) ≤ 1.01*(2*5.76e-19*exp (-(u^2/2))) := by
        refine mul_le_mul h.total ?_ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e42 (by norm_num)) h8.le
    _ ≤ 0.03*(exp (-(u^2/2))*5.2e-17) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by norm_num)

theorem far_part (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) :
    ∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else part D i y v) ≤ 0.03*part D n y v := by
  refine (sum_le_sum fun i _ => ?_).trans (far_sum hs hv h hn)
  split_ifs
  · exact le_rfl
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith [abs_nonneg (y-(D.F v).r i (ruleNode j))])

/-- the mass at the centre of the panel is not much larger than at any other phase -/
theorem tot_ratio (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) (h0 : At D 0) {n : Fin (m+1)} (hn : Near D y n) : tot D y 0 ≤ 2^15*tot D y v := by
  have hv0 : |(0:ℝ)| ≤ 1 := by norm_num
  have key : ∀ i, |y-ctr D i| ≤ 11.6 → part D i y 0 ≤ 23540*part D i y v := by
    intro i hi
    have a1 := (part_two hs hv0 h0 i y).2
    have a2 := (part_two hs hv h i y).1
    have a3 := (p0_two hs hv0 i).2
    have a4 := (p0_two hs hv i).1
    have hK : (0:ℝ) < 2^(D.sh i)*K5 := mul_pos (by positivity) K5_pos
    have a5 : p0 D i 0 ≤ 42.8*p0 D i v := by
      refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a4 (by norm_num)))
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hK.le
    have hp : 0 ≤ p0 D i v := le_trans (by positivity) a4
    have a6 : exp (-((y-ctr D i)^2/2)+0.2701*|y-ctr D i|) ≤ 550*exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|) := by
      rw [show -((y-ctr D i)^2/2)+0.2701*|y-ctr D i| = 0.5402*|y-ctr D i|+(-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans e626) (exp_pos _).le
    calc part D i y 0 ≤ _ := a1
      _ ≤ (550*exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|))*(42.8*p0 D i v) := mul_le_mul a6 a5 (le_trans (by positivity) (p0_two hs hv0 i).1) (by positivity)
      _ = 23540*(exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|)*p0 D i v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by norm_num)
  have hf := far_part hs hv0 h0 hn
  have hn1 := key n (hn.dist.trans (by norm_num))
  have hsum : tot D y 0 = ∑ i, (if |y-ctr D i| ≤ 11.6 then part D i y 0 else 0)+∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else part D i y 0) := by
    rw [tot, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have h1 : ∑ i, (if |y-ctr D i| ≤ 11.6 then part D i y 0 else 0) ≤ 23540*tot D y v := by
    rw [tot, mul_sum]; refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact key i hi
    · exact mul_nonneg (by norm_num) (part_pos h i y).le
  have h2 := part_le_tot h n y
  rw [hsum]; linarith [tot_pos h y]

/-- the receiver is within 12 of the mesh point -/
theorem grid_close (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) : |(D.F v).grid y-y| ≤ 12 := by
  have hp : 0 < (D.F v).gridTotal y := by rw [total_eq]; exact mul_pos uf_pos (tot_pos h y)
  have e : (D.F v).grid y-y = ((D.F v).gridMoment y-y*(D.F v).gridTotal y)/(D.F v).gridTotal y := by rw [Family.grid]; field_simp; (try ring)
  rw [e, moment_eq, total_eq, mul_div_mul_left _ _ uf_pos.ne', abs_div, abs_of_pos (tot_pos h y), div_le_iff₀ (tot_pos h y)]
  have h1 : ∀ i, |∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)| ≤
      11.8701*part D i y v+(if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) := by
    intro i
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ j, |(D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)| =
        (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*|y-(D.F v).r i (ruleNode j)| := fun j => by
      rw [abs_mul, abs_of_pos (mul_pos (h.pos i j) (exp_pos _)), abs_sub_comm]
    simp only [h2]
    split_ifs with hi
    · rw [add_zero, part, mul_sum]; refine sum_le_sum fun j _ => ?_
      rw [mul_comm (11.8701:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [dist_hi hs hv (node_le j) i (y := y)]) (mul_pos (h.pos i j) (exp_pos _)).le
    · refine le_trans (sum_le_sum fun j _ => ?_) (le_add_of_nonneg_left (mul_nonneg (by norm_num) (part_pos h i y).le))
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) (h.pos i j).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h1 i).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  have h3 := far_sum hs hv h hn
  have h4 := part_le_tot h n y
  have h5 := tot_pos h y
  show 11.8701*tot D y v+_ ≤ _
  linarith

/-- from one mesh point to the next -/
theorem tot_step {v y : ℝ} (h : At D v) (hy : |y| ≤ 56) : 1/4*tot D y v ≤ tot D (y+1/135) v := by
  rw [tot, tot, mul_sum]; refine sum_le_sum fun i _ => ?_
  rw [part, part, mul_sum]; refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
  set d := y-(D.F v).r i (ruleNode j) with hd
  have h1 : |d| ≤ 101 := (abs_sub _ _).trans (by linarith [h.lim i j])
  rw [show y+1/135-(D.F v).r i (ruleNode j) = d+1/135 by rw [hd]; ring]
  have h2 : (1/4:ℝ) ≤ exp (-0.75) := by have := Real.add_one_le_exp (-0.75:ℝ); linarith
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
  rw [← Real.exp_add]; refine exp_le_exp.mpr ?_
  nlinarith [(abs_le.mp h1).2]

/-! ### The size of the density against the mass -/
theorem expo_end {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1361/135) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2 ≤ 5.4832 := by
  by_cases hc : 0.2776 ≤ x
  · have : (x-0.2776)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · nlinarith [sq_nonneg d]
theorem expo_in {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 40/9) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2+d ≤ 6.5632 := by
  by_cases hc : 1.2776 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d+(x-0.2776)-2 by linarith)]
  · nlinarith [sq_nonneg (d-1)]
theorem expo_in' {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 40/9) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2 ≤ 2.41 := by
  by_cases hc : 0.2776 ≤ x
  · have : (x-0.2776)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · nlinarith [sq_nonneg d]

/-- the mass of the block at a point from its nearest cell -/
theorem mass_lo (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) (n : Fin (m+1)) (hm : ℕ) :
    2^hm/2^16*0.187/2^(D.sh n)*exp (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|) ≤ massAt D hm y v := by
  have h1 := (part_two hs hv h n y).1.trans (part_le_tot h n y)
  have h2 := (p0_two hs hv n).1
  have h3 := (mul_le_mul_of_nonneg_left h2 (exp_pos (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|)).le).trans h1
  rw [massAt_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^hm/2^16*K5 from mul_nonneg (by positivity) K5_pos.le))
  have := K5_pos; field_simp; (try ring)

/-- density times tolerance against the mass: `X` bounds the exponent -/
theorem dens_le (hs : Sizes D) {v y z X w : ℝ} (hv : |v| ≤ 1) (h : At D v) {n i : Fin (m+1)} {hm t0 τ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ)
    (hX : |y-ctr D n|^2/2+0.2701*|y-ctr D n|-|y-(D.F v).r i z|^2/2+w ≤ X) :
    gauss (y-(D.F v).r i z)*(48*2^t0*2^20/2^208/540) ≤ 0.1897*2^τ/2^172*exp X*exp (-w)*massAt D hm y v := by
  have h1 := mass_lo hs hv h n hm (y := y)
  have h2 : (2:ℝ)^t0 ≤ 2^hm*2^τ/2^(D.sh n) := by
    rw [le_div_iff₀ (by positivity), ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) ht
  set x := y-ctr D n
  set d := y-(D.F v).r i z
  have h3 : exp (-(d^2/2)) ≤ exp X*exp (-w)*exp (-(x^2/2)-0.2701*|x|) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine exp_le_exp.mpr ?_
    rw [sq_abs, sq_abs] at hX; linarith
  have h4 : 0 ≤ massAt D hm y v := le_trans (by positivity) h1
  set A := (2:ℝ)^hm/2^(D.sh n)*exp (-(x^2/2)-0.2701*|x|) with hA
  have hA0 : 0 ≤ A := by positivity
  have h5 : A*(0.187/2^16) ≤ massAt D hm y v := by refine le_trans (le_of_eq ?_) h1; rw [hA]; ring
  have h6 : exp (-(d^2/2))*2^t0 ≤ exp X*exp (-w)*2^τ*A := by
    refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans (le_of_eq ?_); rw [hA]; ring
  have hE : 0 ≤ exp X*exp (-w)*2^τ := by positivity
  rw [gauss]
  calc unitFactor*exp (-(d^2/2))*(48*2^t0*2^20/2^208/540) = unitFactor*(48*2^20/2^208/540)*(exp (-(d^2/2))*2^t0) := by ring
    _ ≤ 0.39895*(48*2^20/2^208/540)*(exp X*exp (-w)*2^τ*A) := mul_le_mul (mul_le_mul_of_nonneg_right uf_le (by positivity)) h6 (by positivity) (by positivity)
    _ = exp X*exp (-w)*2^τ*(A*(0.187/2^16))*(0.39895*48/540/0.187/2^172) := by ring
    _ ≤ exp X*exp (-w)*2^τ*massAt D hm y v*(0.1897/2^172) := mul_le_mul (mul_le_mul_of_nonneg_left h5 hE) (by norm_num) (by positivity) (mul_nonneg hE h4)
    _ = _ := by ring

/-- the four admitted cases -/
inductive Tol (x : ℝ) (τ : ℕ) (κ : ℝ) : Prop
  | endC : x ≤ 1361/135 → τ ≤ 117 → κ = 2e-15 → Tol x τ κ
  | endF : x ≤ 1361/135 → τ ≤ 103 → κ = 8e-20 → Tol x τ κ
  | inC : x ≤ 40/9 → τ ≤ 120 → κ = 2e-15 → Tol x τ κ
  | inF : x ≤ 40/9 → τ ≤ 110 → κ = 8e-20 → Tol x τ κ

theorem resid_le (hs : Sizes D) {v y z κ : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (h : At D v) {n i : Fin (m+1)} (hn : Near D y n) {hm t0 τ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ) (hc : Tol |y-ctr D n| τ κ) :
    gauss (y-(D.F v).r i z)*(48*2^t0*2^20/2^208/540) ≤ (0.9e-16*exp (-|y-(D.F v).r i z|)+0.99*κ)*massAt D hm y v := by
  have hM : 0 ≤ massAt D hm y v := le_trans (by positivity) (mass_lo hs hv h n hm (y := y))
  have hx := abs_nonneg (y-ctr D n)
  have hxd : |y-ctr D n|-0.2776 ≤ |y-(D.F v).r i z| := by linarith [(hn.all i).1, dist_lo hs hv hz i (y := y)]
  have pw : ∀ {a b : ℕ}, a ≤ b → (2:ℝ)^a ≤ 2^b := fun h => pow_le_pow_right₀ (by norm_num) h
  have hE := exp_pos (-|y-(D.F v).r i z|)
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine (dens_le hs hv h ht (X := 5.4832) (w := 0) (by linarith [expo_end hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e54 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 5.4832) (w := 0) (by linarith [expo_end hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e54 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 2.41) (w := 0) (by linarith [expo_in' hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e24 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 6.5632) (w := |y-(D.F v).r i z|) (by linarith [expo_in hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e65 (exp_pos _).le (by positivity)) hE.le) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (show _ ≤ (0.9e-16:ℝ) by norm_num) hE.le) (le_add_of_nonneg_right (by norm_num))

theorem gauss_le (x : ℝ) : 0 ≤ gauss x ∧ gauss x ≤ 0.39895 := by
  rw [gauss]; refine ⟨mul_nonneg uf_pos.le (exp_pos _).le, ?_⟩
  refine (mul_le_mul uf_le (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])) (exp_pos _).le (by norm_num)).trans (by norm_num)

/-- **error of one receiver value**; `θ`, `ν` mass and moment, `β = 540 (b+60)` -/
theorem point_near (hs : Sizes D) {v y z κ θ ν β : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (h : At D v) (h0 : At D 0) {n i : Fin (m+1)} (hn : Near D y n) {hm t0 τ μ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ) (hc : Tol |y-ctr D n| τ κ)
    (h1 : |θ-massAt D hm y v| ≤ 1e-3*massAt D hm y v)
    (h2 : gauss (y-(D.F v).r i z)*|ν/540-(60+(D.F v).grid y)*θ| ≤ 1.5e-15*exp (-|y-(D.F v).r i z|)*massAt D hm y v)
    (h3 : |θ*2^μ/2^20*β-ν*2^μ/2^20| ≤ 48*2^(t0+μ)/2^208+24/2^104*(|β|+1))
    (h4 : 0.49 ≤ 2^(hm+μ)/2^20*massAt D 0 y 0) (h5 : |β| ≤ 66560) :
    gauss (y-(D.F v).r i z)*|(β/540-60)-(D.F v).grid y| ≤ 1.6e-15*exp (-|y-(D.F v).r i z|)+κ := by
  have hr := resid_le hs hv hz h hn ht hc (i := i)
  have hg := gauss_le (y-(D.F v).r i z)
  set g := gauss (y-(D.F v).r i z)
  set E := exp (-|y-(D.F v).r i z|)
  have hE : 0 < E := exp_pos _
  set M := massAt D hm y v with hMd
  set G := (D.F v).grid y
  have hκ : 0 ≤ κ := by rcases hc with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> norm_num
  have hκ' : 8e-20 ≤ κ := by rcases hc with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> norm_num
  have hM : 0 < M := by rw [hMd, massAt_eq]; exact mul_pos (mul_pos (by positivity) K5_pos) (tot_pos h y)
  have hμ : (0:ℝ) < 2^μ := by positivity
  -- the mass after the shift is not small
  have k1 : 15 ≤ 2^μ*M := by
    have a1 : massAt D 0 y 0 ≤ 2^15*massAt D 0 y v := by
      rw [massAt_eq, massAt_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tot_ratio hs hv h h0 hn) (mul_nonneg (by positivity) K5_pos.le)
    have a2 : M = 2^hm*massAt D 0 y v := by rw [hMd, massAt_eq, massAt_eq]; ring
    have a3 := h4.trans (mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 2^(hm+μ)/2^20 by positivity))
    have a4 : (2:ℝ)^(hm+μ)/2^20*(2^15*massAt D 0 y v) = 2^μ*M/32 := by rw [a2, pow_add]; ring
    rw [a4] at a3; linarith
  have k2 : |θ*β-ν| ≤ 48*2^t0*2^20/2^208+24/2^104*66561*2^20/2^μ := by
    have a1 : θ*2^μ/2^20*β-ν*2^μ/2^20 = (θ*β-ν)*(2^μ/2^20) := by ring
    rw [a1, abs_mul, abs_of_pos (show (0:ℝ) < 2^μ/2^20 by positivity), ← le_div_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have a2 : (48*2^(t0+μ)/2^208+24/2^104*(|β|+1))/(2^μ/2^20) = 48*2^t0*2^20/2^208+24/2^104*(|β|+1)*2^20/2^μ := by rw [pow_add]; field_simp; (try ring)
    rw [a2]; gcongr; linarith
  have k3 : 24/2^104*66561*2^20/2^μ ≤ (1.1e-20:ℝ)*M := by
    rw [div_le_iff₀ hμ]
    refine le_trans (show _ ≤ (1.1e-20:ℝ)*15 by norm_num) ?_
    nlinarith
  have k4 : θ*((β/540-60)-G) = (θ*β-ν)/540+(ν/540-(60+G)*θ) := by ring
  have hθ : (1-1e-3)*M ≤ θ := by linarith [(abs_le.mp h1).1]
  have hθ0 : 0 < θ := lt_of_lt_of_le (by nlinarith) hθ
  have k5 : g*|(β/540-60)-G| * θ ≤ (1.59e-15*E+0.99*κ+1e-23)*M := by
    have a1 : |(β/540-60)-G| * θ = |(θ*β-ν)/540+(ν/540-(60+G)*θ)| := by rw [← k4, abs_mul, abs_of_pos hθ0, mul_comm]
    rw [mul_assoc, a1]
    have a2 : |(θ*β-ν)/540| ≤ 48*2^t0*2^20/2^208/540+1.1e-20*M/540 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 540 by norm_num), ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    calc _ ≤ g*(|(θ*β-ν)/540|+|ν/540-(60+G)*θ|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hg.1
      _ ≤ g*(48*2^t0*2^20/2^208/540+1.1e-20*M/540)+g*|ν/540-(60+G)*θ| := by rw [mul_add]; exact add_le_add_left (mul_le_mul_of_nonneg_left a2 hg.1) _
      _ = g*(48*2^t0*2^20/2^208/540)+g*(1.1e-20*M/540)+g*|ν/540-(60+G)*θ| := by ring
      _ ≤ (0.9e-16*E+0.99*κ)*M+0.39895*(1.1e-20*M/540)+1.5e-15*E*M := add_le_add (add_le_add hr (mul_le_mul_of_nonneg_right hg.2 (by positivity))) h2
      _ ≤ _ := by nlinarith
  have k6 : g*|(β/540-60)-G| * ((1-1e-3)*M) ≤ (1.59e-15*E+0.99*κ+1e-23)*M :=
    (mul_le_mul_of_nonneg_left hθ (mul_nonneg hg.1 (abs_nonneg _))).trans k5
  have k7 : g*|(β/540-60)-G| * (1-1e-3) ≤ 1.59e-15*E+0.99*κ+1e-23 := by
    refine le_of_mul_le_mul_right ?_ hM; rw [mul_assoc]; exact k6
  have k8 : 0 ≤ g*|(β/540-60)-G| := mul_nonneg hg.1 (abs_nonneg _)
  by_contra hh
  have hh' := not_le.mp hh
  have hκ2 : 1e-23 ≤ 0.009*κ := by linarith
  nlinarith [hE]

/-- the arithmetic of `hbig` in lane C's `step_ok` with 1e-3 -/
theorem big_of {T X Y hmW : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hT : |T-hmW| ≤ 1e-3*hmW) (hW : 0 < hmW)
    (p1 : T*X ≤ (1+1e-3)*(hmW*X)) (hI : 1/32 ≤ hmW*Y) (hex : min 1 (16*(T*Y)) ≤ T*X) : 0.49 ≤ hmW*X := by
  have h₁ := abs_le.mp hT
  have h₂ : (1-1e-3)*hmW ≤ T := by linarith
  have h₃ : (1-1e-3)*(1/32) ≤ T*Y := by nlinarith
  rcases min_le_iff.mp hex with q | q <;> nlinarith
end PanPlan
end
end

/-! ### CSa -/
section
/-! Lane C, packed part: digits, the shift to the common scale, the range test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 200000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

variable {w : ℕ}
theorem c_pf_add {n : ℕ} : ∀ {f g : ℕ → ℕ}, pf w n f + pf w n g = pf w n (fun k => f k + g k) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g; simp only [pf]; rw [← ih (f := fun k => f (k+1)) (g := fun k => g (k+1))]; ring
theorem c_pf_lt {n : ℕ} : ∀ {f : ℕ → ℕ}, (∀ k < n, f k < 2^w) → pf w n f < 2^(w*n) := by
  induction n with
  | zero => intros; simp [pf]
  | succ n ih =>
    intro f h; simp only [pf]
    have h1 := ih (f := fun k => f (k+1)) fun k hk => h (k+1) (by omega)
    have h0 := h 0 (by omega)
    have h2 : 2^w * pf w n (fun k => f (k+1)) + 2^w ≤ 2^w * 2^(w*n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [show w*(n+1) = w+w*n by ring, pow_add]; omega
theorem pf_dig {n : ℕ} : ∀ x : ℕ, x % 2^(w*n) = pf w n (fun k => x/2^(w*k)%2^w) := by
  induction n with
  | zero => intro x; simp [pf, Nat.mod_one]
  | succ n ih =>
    intro x; simp only [pf]
    rw [show w*(n+1) = w+w*n by ring, pow_add, Nat.mod_mul, ih (x/2^w)]
    congr 1
    · simp
    · congr 1; refine pf_congr fun k _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w+w*k = w*(k+1) by ring]

theorem Bs_eq : Bs = pf 256 24 (fun _ => 2^254) := by decide +kernel
theorem R24_eq : R24 = pf 256 24 (fun _ => 1) := by decide +kernel
theorem RF24_eq : RF24 = pf 256 24 (fun _ => 2^256) := by decide +kernel
theorem M0_eq : M0 = pf 256 24 (fun _ => 2^125-1) := by decide +kernel
theorem R48_eq : R48 = pf 256 48 (fun _ => 1) := by decide +kernel
theorem RF_eq : RF = pf 256 48 (fun _ => 2^256) := by decide +kernel
theorem Nsq_eq : Nsq = N0*N0+PP := by decide +kernel
theorem N8_eq : N8 = N0*2^104 := by decide +kernel
def bbd (k : ℕ) : ℕ := if k = 0 then 2^255-2^124 else 2^255-2^124+2^(114-k)
def tbd (k : ℕ) : ℕ := if k = 0 then 2^256-2^120 else 2^256-2^(115-k)
theorem Bb_eq : Bb = pf 256 24 bbd := by decide +kernel
theorem Tbb_eq : Tbb = pf 256 24 tbd := by decide +kernel
theorem Pbb_eq : Pbb = pf 256 24 (fun _ => 2^255) := by decide +kernel

/-- digits of a number with bias -/
theorem of_digits {n : ℕ} {f : ℕ → ℤ} {x : ℕ} (h0 : ∀ k < n, 0 ≤ f k) (hx : (x:ℤ) = ∑ k ∈ Finset.range n, f k*2^(256*k)) : x = pf 256 n (fun k => (f k).toNat) := by
  have h := pf_int (w := 256) n f h0
  have : (x:ℤ) = (pf 256 n (fun k => (f k).toNat) : ℕ) := by
    rw [h, hx]; exact sum_congr rfl fun k _ => by rw [pow_mul]
  exact_mod_cast this

theorem wide_digits {a : ℕ} {T : ℤ[X]} (h : Wide a T) : a = pf 256 24 (fun k => (T.coeff k+2^255).toNat) :=
  of_digits (fun k _ => by have := abs_le.mp (h.2.1 k); norm_num at *; linarith) h.2.2

/-- **shift to the common scale** -/
theorem lift_ok {s a : ℕ} {T : ℤ[X]} {k : ℕ → St} (hs : s ≤ 124) (hT : Wide a T) :
    lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) a k = .bad ∨
    ∃ U p, lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) a k = k U ∧
      Pol U p ∧ ∀ k < 24, p.coeff k = T.coeff k / 2^s := by
  have hs1 : (2:ℕ)^(s+124) ≤ 2^248 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs0 : (0:ℕ) < 2^(s+124) := by positivity
  have hr : Nat.shiftLeft R24 (Nat.add s 124) = pf 256 24 (fun _ => 2^(s+124)) := by
    show R24 <<< (s+124) = _
    rw [Nat.shiftLeft_eq, R24_eq, mul_comm, ← pf_mul]; exact pf_congr fun _ _ => mul_one _
  have hMk : Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1) = pf 256 24 (fun _ => 2^256-2^(s+125)) := by
    rw [hr]; show RF24 - (pf 256 24 (fun _ => 2^(s+124))) <<< 1 = _
    rw [Nat.shiftLeft_eq, mul_comm, ← pf_mul]
    refine Nat.sub_eq_of_eq_add ?_
    rw [c_pf_add, RF24_eq]; refine pf_congr fun _ _ => ?_
    have : (2:ℕ)^(s+125) = 2^1*2^(s+124) := by rw [← pow_add]; congr 1; omega
    omega
  have hMe : Nat.shiftLeft M0 s = pf 256 24 (fun _ => 2^s*(2^125-1)) := by
    show M0 <<< s = _; rw [Nat.shiftLeft_eq, M0_eq, mul_comm, ← pf_mul]
  have hb := fun k => abs_le.mp (hT.2.1 k)
  set e : ℕ → ℕ := fun k => (T.coeff k + ((2^(s+124)+2^254 : ℕ):ℤ)).toNat with he
  have hee : ∀ k, (e k : ℤ) = T.coeff k + ((2^(s+124)+2^254 : ℕ):ℤ) := fun k => by
    refine Int.toNat_of_nonneg ?_
    have h1 := (hb k).1; have h2 : (0:ℤ) ≤ 2^(s+124) := by positivity
    push_cast; linarith
  have hs1' : (2:ℤ)^(s+124) ≤ 2^248 := by exact_mod_cast hs1
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hee k; have h2 := (hb k).2
    have : (e k : ℤ) < 2^256 := by rw [h1]; push_cast; norm_num at h2 hs1' ⊢; linarith
    exact_mod_cast this
  have hE : Nat.sub (Nat.add a (Nat.shiftLeft R24 (Nat.add s 124))) Bs = pf 256 24 e := by
    rw [hr]; show a + pf 256 24 (fun _ => 2^(s+124)) - Bs = _
    refine Nat.sub_eq_of_eq_add ?_
    rw [wide_digits hT, Bs_eq, c_pf_add, c_pf_add]; refine pf_congr fun k _ => ?_
    have h1 := hee k; have h2 : ((T.coeff k+2^255).toNat:ℤ) = T.coeff k+2^255 := Int.toNat_of_nonneg (by have h0 := (hb k).1; norm_num at h0 ⊢; linarith)
    zify; rw [h1, h2]; push_cast; ring
  clear_value e
  rw [lift, fc_eq, gd_eq, hE, hMk, hMe]
  by_cases hc : Nat.beq (Nat.land (pf 256 24 e) (pf 256 24 (fun _ => 2^256-2^(s+125)))) Bs = true
  swap
  · left; rw [if_neg hc]
  right; rw [if_pos hc, fc_eq]
  have hdig : ∀ k < 24, 2^254 ≤ e k ∧ e k < 2^254+2^(s+125) := by
    intro k hk
    have h1 : pf 256 24 e &&& pf 256 24 (fun _ => 2^256-2^(s+125)) = Bs := Nat.eq_of_beq_eq_true hc
    rw [Bs_eq, pf_land (fun k _ => hlt k) (fun _ _ => Nat.sub_lt (by positivity) (by positivity))] at h1
    exact digit_test (by omega) (hlt k) (pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) h1 k hk)
  have hU : Nat.shiftRight (Nat.land (pf 256 24 e) (pf 256 24 (fun _ => 2^s*(2^125-1)))) s = pf 256 24 (fun k => e k / 2^s % 2^125) := by
    have h1 : pf 256 24 e &&& pf 256 24 (fun _ => 2^s*(2^125-1)) = 2^s * pf 256 24 (fun k => e k / 2^s % 2^125) := by
      rw [pf_land (fun k _ => hlt k), ← pf_mul]
      · exact pf_congr fun k hk => mask_mid
      · intro k _
        calc 2^s*(2^125-1) < 2^s*2^125 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
          _ = 2^(s+125) := (pow_add _ _ _).symm
          _ ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    show (_ &&& _) >>> s = _
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  set p : ℤ[X] := ∑ k ∈ Finset.range 24, C (T.coeff k / 2^s) * X^k with hp
  have hpc : ∀ k, p.coeff k = if k < 24 then T.coeff k / 2^s else 0 := by
    intro k; simp [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  clear_value p
  have hspos : (0:ℤ) < 2^s := by positivity
  have hqb : ∀ k < 24, -2^(s+124) ≤ T.coeff k ∧ T.coeff k < 2^(s+124) := by
    intro k hk; have h1 := hdig k hk; have h2 := hee k; push_cast at h2
    have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
    have h4 : (e k:ℤ) < 2^254+2^(s+125) := by exact_mod_cast h1.2
    have h5 : (2:ℤ)^(s+125) = 2*2^(s+124) := by ring
    constructor <;> linarith
  have hpb : ∀ k, -2^124 ≤ p.coeff k ∧ p.coeff k < 2^124 := by
    intro k; rw [hpc]; split_ifs with hk
    · have h := hqb k hk; rw [pow_add] at h
      exact ⟨(Int.le_ediv_iff_mul_le hspos).mpr (by linarith [h.1]), Int.ediv_lt_of_lt_mul hspos (by linarith [h.2])⟩
    · norm_num
  refine ⟨_, p, rfl, ⟨fun k hk => by rw [hpc, if_neg (by omega)], fun k => (hpb k).1, fun k => (hpb k).2, ?_⟩, fun k hk => by rw [hpc, if_pos hk]⟩
  rw [hU, N0_eq, ← pk_eq (n := 24) (by norm_num) (fun k hk => by rw [hpc, if_neg (by omega)]) (fun k _ => by push_cast; linarith [(hpb k).1])]
  refine congrArg (Nat.cast : ℕ → ℤ) (pf_congr fun k hk => ?_)
  have h1 := hdig k hk
  have h3 := dig_res (by omega) h1.1 h1.2 (hee k)
  have h4 : ((e k / 2^s % 2^125 : ℕ) : ℤ) = p.coeff k + ((2^124 : ℕ) : ℤ) := by rw [h3, hpc, if_pos hk, Nat.cast_pow, Nat.cast_ofNat]
  beta_reduce
  exact toNat_res h4

/-- values after the shift -/
theorem lift_val {s : ℕ} {T p : ℤ[X]} (hT : ∀ k, 24 ≤ k → T.coeff k = 0) (hp : ∀ k, 24 ≤ k → p.coeff k = 0) (h : ∀ k < 24, p.coeff k = T.coeff k / 2^s)
    {v : ℝ} (hv : |v| ≤ 1) : |aeval v T/2^s-aeval v p| ≤ 24 := by
  rw [aeval_eq (n := 24) (by norm_num) hT, aeval_eq (n := 24) (by norm_num) hp, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1) fun k hk => ?_).trans (by simp))
  rw [h k (mem_range.mp hk)]
  have hs : (0:ℤ) < 2^s := by positivity
  have e1 := Int.emod_add_mul_ediv (T.coeff k) (2^s)
  have e2 := Int.emod_nonneg (T.coeff k) hs.ne'
  have e3 := Int.emod_lt_of_pos (T.coeff k) hs
  set m := T.coeff k % 2^s
  set d := T.coeff k / 2^s
  have e4 : (T.coeff k : ℝ) = m + 2^s * d := by rw [← e1]; push_cast; ring
  have e5 : (0:ℝ) ≤ m := by exact_mod_cast e2
  have e6 : (m:ℝ) ≤ 2^s := by exact_mod_cast e3.le
  have : (T.coeff k : ℝ) * v^k / 2^s - (d:ℝ) * v^k = (m / 2^s) * v^k := by rw [e4]; field_simp; (try ring)
  rw [this, abs_mul, abs_of_nonneg (div_nonneg e5 (by positivity)), abs_pow]
  exact mul_le_one₀ ((div_le_one (by positivity)).mpr e6) (by positivity) (pow_le_one₀ (abs_nonneg _) hv)

/-- a masked number is a polynomial with bias -/
theorem pol_mask (x : ℕ) : ∃ B, Pol (Nat.land x M0) B := by
  set d : ℕ → ℕ := fun k => x/2^(256*k)%2^256 with hd
  have hdl : ∀ k, d k < 2^256 := fun k => Nat.mod_lt _ (by positivity)
  have h1 : Nat.land x M0 = pf 256 24 (fun k => d k % 2^125) := by
    show x &&& M0 = _
    have hM : M0 < 2^(256*24) := by rw [M0_eq]; exact c_pf_lt fun _ _ => by norm_num
    have h2 : x &&& M0 = (x % 2^(256*24)) &&& M0 := by
      have h3 := land_step (i := 256*24) (a := x % 2^(256*24)) (b := x / 2^(256*24)) (c := M0) (d := 0) (Nat.mod_lt _ (by positivity)) hM
      rw [Nat.mod_add_div, mul_zero, add_zero, Nat.and_zero, mul_zero, add_zero] at h3; exact h3
    rw [h2, pf_dig, M0_eq, pf_land (fun k _ => hdl k) (fun _ _ => by norm_num)]
    exact pf_congr fun k _ => Nat.and_two_pow_sub_one_eq_mod _ _
  set p : ℤ[X] := ∑ k ∈ Finset.range 24, C (((d k % 2^125 : ℕ):ℤ)-2^124) * X^k with hp
  have hpc : ∀ k, p.coeff k = if k < 24 then ((d k % 2^125 : ℕ):ℤ)-2^124 else 0 := by
    intro k; simp only [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range]
  clear_value p
  have hb : ∀ k, (0:ℤ) ≤ ((d k % 2^125 : ℕ):ℤ) ∧ ((d k % 2^125 : ℕ):ℤ) < 2^125 := fun k =>
    ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt (d k) (show 0 < 2^125 by positivity)⟩
  have hpb : ∀ k, -2^124 ≤ p.coeff k ∧ p.coeff k < 2^124 := by
    intro k; rw [hpc]; split_ifs
    · have := hb k; norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · norm_num
  refine ⟨p, fun k hk => by rw [hpc, if_neg (by omega)], fun k => (hpb k).1, fun k => (hpb k).2, ?_⟩
  rw [h1, N0_eq, ← pk_eq (n := 24) (by norm_num) (fun k hk => by rw [hpc, if_neg (by omega)]) (fun k _ => by push_cast; linarith [(hpb k).1])]
  refine congrArg (Nat.cast : ℕ → ℤ) (pf_congr fun k hk => ?_)
  beta_reduce
  exact toNat_res (by rw [hpc, if_pos hk]; push_cast; ring)

theorem Pol.digits {U : ℕ} {p : ℤ[X]} (h : Pol U p) : U = pf 256 24 (fun k => (p.coeff k+2^124).toNat) := by
  have h1 := pk_eq (n := 24) (by norm_num) h.deg (b := fun _ => 2^124) (fun k _ => by push_cast; linarith [h.lo k])
  rw [← N0_eq, ← h.eq] at h1; push_cast at h1; exact (by exact_mod_cast h1.symm)

/-- the range test -/
theorem range_ok {b : ℕ} {B : ℤ[X]} (hB : Pol b B) (h : range b = true) : (0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) ∧ ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k) := by
  set e : ℕ → ℕ := fun k => (B.coeff k+2^124).toNat + bbd k with he
  have hd : ∀ k, ((B.coeff k+2^124).toNat:ℤ) = B.coeff k+2^124 := fun k => Int.toNat_of_nonneg (by linarith [hB.lo k])
  have hbb : ∀ k, bbd k ≤ 2^255 := by
    intro k; unfold bbd; split_ifs
    · exact Nat.sub_le _ _
    · have : (2:ℕ)^(114-k) ≤ 2^114 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2:ℕ)^114 ≤ 2^124 := by norm_num
      have h3 : (2:ℕ)^124 ≤ 2^255 := by norm_num
      omega
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hd k; have h2 := hB.hi k; have h3 := hbb k
    have h4 : ((B.coeff k+2^124).toNat:ℤ) < 2^125 := by rw [h1]; norm_num at *; linarith
    have h5 : (B.coeff k+2^124).toNat < 2^125 := by exact_mod_cast h4
    have h6 : (2:ℕ)^125 ≤ 2^255 := by norm_num
    have h7 : (2:ℕ)^256 = 2*2^255 := by norm_num
    show (B.coeff k+2^124).toNat + bbd k < _
    omega
  have hE : pf 256 24 e &&& pf 256 24 tbd = pf 256 24 (fun _ => 2^255) := by
    have := Nat.eq_of_beq_eq_true h
    rw [← Pbb_eq, ← this, ← Tbb_eq]; show _ = (b+Bb) &&& Tbb
    conv_rhs => rw [hB.digits, Bb_eq, c_pf_add]
  have htl : ∀ k, tbd k < 2^256 := by intro k; unfold tbd; split_ifs <;> exact Nat.sub_lt (by positivity) (by positivity)
  rw [pf_land (fun k _ => hlt k) (fun k _ => htl k)] at hE
  have hg := pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) hE
  have key : ∀ {d j : ℕ}, j ≤ 255 → d < 2^256 → d &&& (2^256-2^j) = 2^255 → 2^255 ≤ d ∧ d < 2^255+2^j := by
    intro d j hj hd h
    rw [mask_high (by omega) hd] at h
    have h1 := Nat.mod_add_div d (2^j)
    have h2 := Nat.mod_lt d (show 0 < 2^j by positivity)
    omega
  clear_value e
  constructor
  · have h1 := hg 0 (by norm_num); beta_reduce at h1; rw [tbd, if_pos rfl] at h1
    have h2 := key (by norm_num) (hlt 0) h1
    have h3 := hd 0
    have h4 := congrFun he 0; beta_reduce at h4; rw [bbd, if_pos rfl] at h4
    have h5 : (2:ℕ)^124 ≤ 2^255 := by norm_num
    constructor
    · have : 2^124 ≤ (B.coeff 0+2^124).toNat := by omega
      have : (2^124:ℤ) ≤ ((B.coeff 0+2^124).toNat:ℤ) := by exact_mod_cast this
      linarith
    · have : (B.coeff 0+2^124).toNat ≤ 2^124+2^120 := by omega
      have : ((B.coeff 0+2^124).toNat:ℤ) ≤ 2^124+2^120 := by exact_mod_cast this
      linarith
  · intro k hk hk'
    have hk0 : ¬ k = 0 := Nat.one_le_iff_ne_zero.mp hk
    have hk1 : 115-k ≤ 255 := le_trans (Nat.sub_le _ _) (by norm_num)
    have h6 : (2:ℤ)^(115-k) = 2*2^(114-k) := by
      have h0 : 115-k = (114-k)+1 := by clear * - hk'; omega
      rw [h0, pow_succ']
    have h7 : ((bbd k:ℕ):ℤ) = 2^255-2^124+2^(114-k) := by
      rw [bbd, if_neg hk0, Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]; simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h1 := hg k hk'; beta_reduce at h1; rw [tbd, if_neg hk0] at h1
    have h2 := key hk1 (hlt k) h1
    have h4 := congrFun he k; beta_reduce at h4
    have h5 : (e k:ℤ) = B.coeff k+2^124+(2^255-2^124+2^(114-k)) := by rw [h4, Nat.cast_add, hd k, h7]
    have h8 : (2^255:ℤ) ≤ e k := by exact_mod_cast h2.1
    have h9 : (e k:ℤ) < 2^255+2^(115-k) := by exact_mod_cast h2.2
    rw [h6] at h9
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Pan
end

/-! ### FO -/
section
/-! Lane D: the force of a panel from its rows (`ForceLayer`). -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family physicalEll cutPos)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW)

theorem material_term {m : ℕ} (g : Family (m+1)) (h : ℝ → ℝ) (i : Fin (m+1)) (j : Fin 48) :
    ruleCoeff j*g.trialTest false h i (ruleNode j) = g.nodeMass i j*(2*(g.pointG h i (ruleNode j)*
      physicalEll g.phase g.rate (ruleNode j) (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i))) := by
  have e : g.trialTest false h i (ruleNode j) = Wits.Gaussian.V14.Interpolation.Bernstein.Tables.density (cutPos g.phase (g.cuts i.castSucc))
      (cutPos g.phase (g.cuts i.succ)) (ruleNode j)*(2*g.pointG h i (ruleNode j)*
        physicalEll g.phase g.rate (ruleNode j) (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)) := rfl
  rw [e,Family.nodeMass]
  ring

/-- **Layer 6** -/
theorem force_layer : ForceLayer := by
  intro m D v W U hD hR hv hW
  have hx := hD.range v hv
  obtain ⟨n,E,B,hok⟩ := hD.ok _ hx
  have hF := (hD.charges _ hx).force
  have hn := hR.nodes v hv
  have hj := hR.jump v hv
  have hf := hR.free v hv
  change |(D.F v).continuousForce-(D.F v).gridForce| < 1e-31 at hF
  change (D.F v).ok n E B at hok
  generalize D.F v = g at *
  have hm : ∀ i j, 0 ≤ g.nodeMass i j := fun i j => (hok.mass_bound i j).1.le
  have hc : ∀ i, 0 ≤ g.cutWeight i := fun i => by
    have h := g.edge_limits i.castSucc 1
    rw [(g.common_weight i).1] at h
    exact h.1.le
  have h₁ : |g.material false g.grid| ≤ ∑ i, W i*(D.eN i+D.δ) := by
    rw [Family.material]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h₀ : 0 ≤ D.eN i+D.δ := (abs_nonneg _).trans (hn i ⟨0,by norm_num⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hW.1 i) h₀)
    rw [discreteW,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [material_term,abs_mul,abs_of_nonneg (hm i j),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hm i j)
    rw [abs_mul,abs_mul,abs_two,mul_comm (|g.pointG _ _ _|),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn i j) (abs_nonneg _)) (by norm_num)
  have h₂ : |g.boundary false univ g.grid-val D.G v| ≤ ∑ i, (if i = D.k then 0 else U i*(D.eJ i+2*D.δ))+(D.eF+D.δ/3) := by
    rw [Family.boundary,←sum_erase_add _ _ (mem_univ D.k),←sum_erase_add (f:=fun i => if i = D.k then (0:ℝ) else _) _ (mem_univ D.k),if_pos rfl,add_zero,add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)) hf)
    have hi := (mem_erase.mp hi).1
    rw [if_neg hi,Family.edgeTerm,if_neg (by simp),←mul_assoc,abs_mul,abs_mul,abs_of_nonneg (hc i)]
    have h₀ : 0 ≤ D.eJ i+2*D.δ := (abs_nonneg _).trans (hj i hi)
    exact mul_le_mul (hW.2 i) (hj i hi) (abs_nonneg _) ((mul_nonneg (hc i) (abs_nonneg _)).trans (hW.2 i))
  have e : g.continuousForce-val D.G v = (g.continuousForce-g.gridForce)+(g.material false g.grid+(g.boundary false univ g.grid-val D.G v)) := by
    rw [Family.gridForce]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hF.le ((abs_add_le _ _).trans (add_le_add h₁ h₂))).trans (le_of_eq ?_))
  ring
end PanPlan
end
end

/-! ### LECurve -/
section
/-! Lane E, layer 8 (`CurveLayer`): second derivatives from bounds of the force on one interval of phases, by interpolation of the difference
between the force and the measured polynomial `val G` on an ellipse. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Filter Topology
open Wits.Gaussian.V14.Interpolation
open Wits.Gaussian.V14.Interpolation.Extension (jouk_parts jouk_box box box_open arcX wideX pin_pos arcTrial wideTrial arc_good wide_good arc_omitted
  wide_omitted arcX_rate wideX_rate arc_range wide_range)
open Wits.Gaussian.V14.Interpolation.Extension.Assembly (arc_deriv wide_deriv)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (arcFamily wideFamily)

/-- the polynomial `val G` at a complex argument -/
def valC (G : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range 24, (dig G n:ℂ)*w^n
theorem valC_real (G : ℕ) (v : ℝ) : valC G v = (val G v:ℂ) := by simp [valC,val]
theorem valC_diff (G : ℕ) : Differentiable ℂ (valC G) := by unfold valC; fun_prop
theorem val_diff (G : ℕ) : Differentiable ℝ (val G) := by unfold val; fun_prop
theorem valC_bound {G : ℕ} (hG : ∀ n < 24, |dig G n| ≤ 1e-6) {w : ℂ} (hw : ‖w‖ ≤ 3) : ‖valC G w‖ ≤ 1e9 := by
  have h (n : ℕ) (hn : n ∈ range 24) : ‖(dig G n:ℂ)*w^n‖ ≤ 1e-6*3^23 := by
    have hn' := Finset.mem_range.mp hn
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul (hG n hn') ((pow_le_pow_left₀ (norm_nonneg _) hw n).trans ?_) (by positivity) (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [sum_const,card_range]
  norm_num

theorem jouk_norm {z : ℂ} {r : ℝ} (hz : ‖z‖ ∈ Set.Icc 1 r) : ‖jouk z‖ ≤ (r+1)/2 := by
  rw [jouk,norm_div,Complex.norm_ofNat]
  have h := norm_add_le z z⁻¹
  rw [norm_inv] at h
  have := inv_le_one_of_one_le₀ hz.1
  linarith [hz.2]

theorem weighted_zero (n : ℕ) (h : ℝ) : weighted n h 0 = 0 := by simp [weighted,coeff]

/-- **The interpolation step**: `Φ` is the truncated force at complex phases, `f` the real force. -/
theorem curve_core {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ U) (hb : ∀ x ∈ U, ‖Φ x‖ ≤ 1e12) {f : ℝ → ℝ}
    {G n : ℕ} {c H r x₀ h E L x : ℝ} (hG : ∀ n < 24, |dig G n| ≤ 1e-6) (hn : 0 < n) (hH : 0 < H) (hh : 0 < h) (hr : 1 < r) (hE : 0 ≤ E)
    (hL : ∀ t ∈ Set.Icc (0:ℝ) π, lebesgue n t ≤ L)
    (hin : ∀ z : ℂ, ‖z‖ ∈ Set.Icc 1 r → (c:ℂ)+H*jouk z ∈ U) (hw : |c-x₀|+H*((r+1)/2) ≤ 3*h) (hl : x₀-h ≤ c-H) (hu : c+H ≤ x₀+h)
    (hf : ∀ v, |v| ≤ 1 → |f (x₀+h*v)-val G v| ≤ E) (hc : ∀ y, |y-c| ≤ H → |f y-(Φ y).re| ≤ 1e-32)
    (hx : |x-c| ≤ 0.8*H) (he : ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => f t-(Φ t).re) e x) :
    ∃ D, HasDerivAt f D x ∧ |D-deriv (val G) ((x-x₀)/h)/h| ≤ L*(E+1e-32)*n/(0.6*H)+diffTail 1.001e12 r n H+1e-32 := by
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let F : ℂ → ℂ := fun τ => Φ (c+H*τ)-valC G ((c+H*τ-x₀)/h)
  let g : ℝ → ℝ := fun y => (Φ y).re-val G ((y-x₀)/h)
  have hFg (t : ℝ) : (F (cos t:ℝ)).re = g (c+H*cos t) := by
    have e : ((c:ℂ)+H*((cos t:ℝ):ℂ)-x₀)/h = (((c+H*cos t-x₀)/h:ℝ):ℂ) := by push_cast; rfl
    simp only [F,g]
    rw [e,valC_real,Complex.sub_re,Complex.ofReal_re]
    push_cast
    rfl
  have hEl : Ellipse 1.001e12 r F := by
    refine ⟨hr,fun z hz => ?_,fun z hz => ?_⟩
    · refine DifferentiableAt.sub ?_ ?_
      · exact (hd.differentiableAt (hU.mem_nhds (hin z hz))).comp (jouk z) (f := fun τ : ℂ => (c:ℂ)+H*τ) (by fun_prop)
      · exact ((valC_diff G) _).comp (jouk z) (f := fun τ : ℂ => ((c:ℂ)+H*τ-x₀)/h) (by fun_prop)
    · have hz' : ‖z‖ ∈ Set.Icc 1 r := ⟨by rw [hz]; exact hr.le,hz.le⟩
      have h₁ := hb _ (hin z hz')
      have h₂ : ‖((c:ℂ)+H*jouk z-x₀)/h‖ ≤ 3 := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
        refine le_trans ?_ hw
        rw [show (c:ℂ)+H*jouk z-x₀ = ((c-x₀:ℝ):ℂ)+(H:ℂ)*jouk z by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hH]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jouk_norm hz') hH.le)
      refine (norm_sub_le _ _).trans ((add_le_add h₁ (valC_bound hG h₂)).trans (by norm_num))
  have hX : Expansion 1.001e12 r (fun t => g (c+H*cos t)) := by
    have := hEl.expands
    simp only [hFg,←Complex.ofReal_cos] at this
    exact this
  have hx' : x ∈ Set.Icc (c-H) (c+H) := by
    have := abs_le.mp hx
    constructor <;> linarith
  -- the real function is differentiable
  obtain ⟨e,he₁,he₂⟩ := he
  have hxU : (x:ℂ) ∈ U := by
    have hz : ‖circleMap 0 1 (arccos ((x-c)/H))‖ ∈ Set.Icc (1:ℝ) r := by
      rw [norm_circleMap_zero,abs_one]; exact ⟨le_rfl,hr.le⟩
    have := hin _ hz
    rw [jouk_angle,to_phase hH hx'] at this
    convert this using 1
    push_cast
    have : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    field_simp; (try ring)
  have hΦ : HasDerivAt (fun t : ℝ => (Φ t).re) (deriv Φ x).re x := (hd.differentiableAt (hU.mem_nhds hxU)).hasDerivAt.real_of_complex
  have hv : HasDerivAt (fun y => val G ((y-x₀)/h)) (deriv (val G) ((x-x₀)/h)/h) x := by
    have := ((val_diff G) ((x-x₀)/h)).hasDerivAt.comp x (((hasDerivAt_id' x).sub_const x₀).div_const h)
    simpa [Function.comp_def,div_eq_mul_inv] using this
  have hg : HasDerivAt g ((deriv Φ x).re-deriv (val G) ((x-x₀)/h)/h) x := hΦ.sub hv
  have hs := (analytic_samples (z := 0) (W := 0) (E := E+1e-32) hn (by norm_num) hr hH hX hx' hg hL (by positivity) (fun j hj => ?_)
    (weighted_zero n H).le).1 (by rw [abs_div,abs_of_pos hH,div_le_iff₀ hH]; exact hx)
  · refine ⟨e+(deriv Φ x).re,?_,?_⟩
    · have := he₂.add hΦ
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp
    · rw [zero_add] at hs
      have h₁ := abs_le.mp hs
      have h₂ := abs_le.mp he₁
      rw [abs_le]
      constructor <;> linarith
  · set y := c+H*cos (node n j) with hy
    have k := abs_le.mp (abs_cos_le_one (node n j))
    have h₁ : |y-c| ≤ H := by
      rw [hy,add_sub_cancel_left,abs_mul,abs_of_pos hH]
      exact mul_le_of_le_one_right hH.le (abs_cos_le_one _)
    have h₂ := abs_le.mp h₁
    have h₃ : |(y-x₀)/h| ≤ 1 := by
      rw [abs_div,abs_of_pos hh,div_le_one hh,abs_le]
      constructor <;> linarith
    have h₄ := hf _ h₃
    rw [show x₀+h*((y-x₀)/h) = y by field_simp; (try ring)] at h₄
    have h₅ := hc y h₁
    have h₆ : values g n c H j-(0:ℕ → ℝ) j = (Φ y).re-val G ((y-x₀)/h) := by simp [values,g,hy]
    rw [h₆]
    rw [abs_le] at *
    constructor <;> linarith

/-! ### The two families -/
theorem arc_real_close {y : ℝ} (hy : |y| < 1.05) : |(arcFamily y).continuousForce-(arcTrial.shape.force 56 y).re| ≤ 1e-32 := by
  have h := (Complex.abs_re_le_norm _).trans (arc_omitted hy).1
  rwa [Complex.sub_re,Complex.ofReal_re] at h
theorem arc_real_deriv {y : ℝ} (hy : |y| < 1.05) :
    ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => (arcFamily t).continuousForce-(arcTrial.shape.force 56 t).re) e y := by
  obtain ⟨-,e,he,hd⟩ := arc_omitted hy
  refine ⟨e.re,(Complex.abs_re_le_norm e).trans he,?_⟩
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp
theorem wide_real_close {y : ℝ} (hy : |y| < 1.13) : |(wideFamily y).continuousForce-(wideTrial.shape.force 60 y).re| ≤ 1e-32 := by
  have h := (Complex.abs_re_le_norm _).trans (wide_omitted hy).1
  rwa [Complex.sub_re,Complex.ofReal_re] at h
theorem wide_real_deriv {y : ℝ} (hy : |y| < 1.13) :
    ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => (wideFamily t).continuousForce-(wideTrial.shape.force 60 t).re) e y := by
  obtain ⟨-,e,he,hd⟩ := wide_omitted hy
  refine ⟨e.re,(Complex.abs_re_le_norm e).trans he,?_⟩
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp

theorem phase_angle (t : ℝ) : π/2*(1+arcX t) = Wits.Gaussian.V14.PhasePrices.ω*t := by
  have e : Wits.Gaussian.V14.PhasePrices.ω = π/pin := rfl
  have hp : pin ≠ 0 := pin_pos.ne'
  rw [e,arcX]
  field_simp
  (try ring)

open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid (arcCost wideCost)
/-- from the derivative of the force in `x` to the test of the cost in `t` -/
theorem arc_to_test {t D R Q ρ : ℝ} (ht : t ∈ Set.Icc 0 (pin+0.07)) (hD : HasDerivAt (fun x => (arcFamily x).continuousForce) D (arcX t))
    (h₁ : |D-Q| ≤ R) (h₂ : |Q*(2/pin)+2.24e-7*cos (π/2*(1+arcX t))*(π/pin)| ≤ 1e-9) (h₃ : R*(2/pin)+1e-9 ≤ ρ) :
    Wits.Gaussian.V14.PhasePrices.Test arcCost t ρ := by
  have hd := arc_deriv ht
  have hs : HasDerivAt (deriv arcCost) (D*(2/pin)) t := by
    refine (hD.comp t (arcX_rate t)).congr_of_eventuallyEq ?_
    filter_upwards [hd] with s hs
    exact hs.deriv
  refine ⟨hd.self_of_nhds.differentiableAt,hs.differentiableAt,?_⟩
  rw [hs.deriv]
  rw [phase_angle] at h₂
  have e : Wits.Gaussian.V14.PhasePrices.ω = π/pin := rfl
  have hp : 0 < 2/pin := div_pos (by norm_num) pin_pos
  have h₄ : |(D-Q)*(2/pin)| ≤ R*(2/pin) := by
    rw [abs_mul,abs_of_pos hp]; exact mul_le_mul_of_nonneg_right h₁ hp.le
  rw [←e] at h₂
  rw [show D*(2/pin)+2.24e-7*cos (Wits.Gaussian.V14.PhasePrices.ω*t)*Wits.Gaussian.V14.PhasePrices.ω =
    (D-Q)*(2/pin)+(Q*(2/pin)+2.24e-7*cos (Wits.Gaussian.V14.PhasePrices.ω*t)*Wits.Gaussian.V14.PhasePrices.ω) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h₄ h₂)).trans h₃

theorem curve_first (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(arcFamily (239/250+153/2000*v)).continuousForce-val G v| ≤ 1.6e-12)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(153/2000)*(2/pin)+2.24e-7*cos (π/2*(1+(239/250+153/2000*v)))*(π/pin)| ≤ 1e-9) :
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Split.cut Wits.Gaussian.V14.Outer.Debit.phase, Wits.Gaussian.V14.PhasePrices.Test arcCost t 1.7e-8 := by
  intro t ht
  have hc : Wits.Gaussian.V14.Split.cut = 3.177 := rfl
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  have hp : pin = 3.29462462351828166 := rfl
  rw [hc,hq] at ht
  have hX : 0.9285 ≤ arcX t ∧ arcX t ≤ 1 := by
    unfold arcX
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ pin_pos,hp]; linarith [ht.1]
    · rw [sub_le_iff_le_add,div_le_iff₀ pin_pos]; linarith [ht.2]
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.06 0.0445) (Φ := arcTrial.shape.force 56) (f := fun x => (arcFamily x).continuousForce)
    (c := 0.9643) (H := 0.06) (r := 1.95) (x₀ := 239/250) (h := 153/2000) (E := 1.6e-12) (L := 4.1) (n := 110) (x := arcX t) (box_open _ _)
    arc_good.force_diff (fun x hx => arc_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm110 ht).le) (fun z hz => jouk_box (P := 1.2315) (Q := 0.7186) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num))
    (by norm_num [abs_of_pos]) (by norm_num) (by norm_num) hf
    (fun y hy => arc_real_close (by rw [abs_le] at hy; rw [abs_lt]; constructor <;> linarith [hy.1,hy.2]))
    (by rw [abs_le]; constructor <;> linarith [hX.1,hX.2]) (arc_real_deriv (by rw [abs_lt]; constructor <;> linarith [hX.1,hX.2]))
  have hv : |(arcX t-239/250)/(153/2000)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 153/2000),div_le_one (by norm_num),abs_le]; constructor <;> linarith [hX.1,hX.2]
  have h₂ := hs _ hv
  rw [show 239/250+153/2000*((arcX t-239/250)/(153/2000)) = arcX t by ring] at h₂
  refine arc_to_test ⟨by linarith [ht.1],by linarith [ht.2]⟩ hD hB h₂ ?_
  have hT := diff_le (r := 1.95) (M := 1.001e12) (h := 0.06) (n := 110) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 1.95 110 0.06 ≤ 1e-13 := hT.trans (by norm_num)
  have hp' : 0 < 2/pin := div_pos (by norm_num) pin_pos
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hT') le_rfl) hp'.le) le_rfl).trans ?_
  rw [hp]; norm_num

theorem curve_next (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(arcFamily (39/40+187/2500*v)).continuousForce-val G v| ≤ 3.1e-12)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(187/2500)*(2/pin)+2.24e-7*cos (π/2*(1+(39/40+187/2500*v)))*(π/pin)| ≤ 1e-9) :
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Outer.Debit.phase 3.348, Wits.Gaussian.V14.PhasePrices.Test arcCost t 2.8e-8 := by
  intro t ht
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  have hp : pin = 3.29462462351828166 := rfl
  rw [hq] at ht
  have hX : 1 ≤ arcX t ∧ arcX t ≤ 1.0325 := by
    unfold arcX
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ pin_pos]; linarith [ht.1]
    · rw [sub_le_iff_le_add,div_le_iff₀ pin_pos,hp]; linarith [ht.2]
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.06 0.0445) (Φ := arcTrial.shape.force 56) (f := fun x => (arcFamily x).continuousForce)
    (c := 0.994) (H := 0.0548) (r := 1.87) (x₀ := 39/40) (h := 187/2500) (E := 3.1e-12) (L := 4.1) (n := 110) (x := arcX t) (box_open _ _)
    arc_good.force_diff (fun x hx => arc_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm110 ht).le) (fun z hz => jouk_box (P := 1.2024) (Q := 0.6677) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num))
    (by norm_num [abs_of_pos]) (by norm_num) (by norm_num) hf
    (fun y hy => arc_real_close (by rw [abs_le] at hy; rw [abs_lt]; constructor <;> linarith [hy.1,hy.2]))
    (by rw [abs_le]; constructor <;> linarith [hX.1,hX.2]) (arc_real_deriv (by rw [abs_lt]; constructor <;> linarith [hX.1,hX.2]))
  have hv : |(arcX t-39/40)/(187/2500)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 187/2500),div_le_one (by norm_num),abs_le]; constructor <;> linarith [hX.1,hX.2]
  have h₂ := hs _ hv
  rw [show 39/40+187/2500*((arcX t-39/40)/(187/2500)) = arcX t by ring] at h₂
  refine arc_to_test ⟨pin_pos.le.trans ht.1,ht.2.trans (by rw [hp]; norm_num)⟩ hD hB h₂ ?_
  have hT := diff_le (r := 1.87) (M := 1.001e12) (h := 0.0548) (n := 110) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 1.87 110 0.0548 ≤ 1e-11 := hT.trans (by norm_num)
  have hp' : 0 < 2/pin := div_pos (by norm_num) pin_pos
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hT') le_rfl) hp'.le) le_rfl).trans ?_
  rw [hp]; norm_num

theorem curve_wide (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(wideFamily (0+1/5*v)).continuousForce-val G v| ≤ 6e-13)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10) :
    ∀ t, |t-Wits.Gaussian.V14.Outer.Debit.phase| ≤ 0.021 → DifferentiableAt ℝ wideCost t ∧
      DifferentiableAt ℝ (deriv wideCost) t ∧ |deriv (deriv wideCost) t-2.1275e-7| ≤ 9e-9 := by
  intro t ht
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  rw [hq] at ht
  have hX : |wideX t| ≤ 0.14 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact ht.trans (by norm_num)
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.134 0.43) (Φ := wideTrial.shape.force 60) (f := fun x => (wideFamily x).continuousForce)
    (c := 0) (H := 0.2) (r := 4) (x₀ := 0) (h := 1/5) (E := 6e-13) (L := 3.6) (n := 55) (x := wideX t) (box_open _ _)
    wide_good.force_diff (fun x hx => wide_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm55 ht).le) (fun z hz => jouk_box (P := 2.125) (Q := 1.875) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hf
    (fun y hy => wide_real_close (by rw [sub_zero] at hy; linarith))
    (by rw [sub_zero]; linarith) (wide_real_deriv (by linarith))
  have hv : |(wideX t-0)/(1/5)| ≤ 1 := by
    rw [sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1/5),div_le_one (by norm_num)]; linarith
  have h₂ := hs _ hv
  have hd := wide_deriv (θ := t) (ht.trans (by norm_num))
  have hd' : HasDerivAt (deriv wideCost) (D*wideTrial.rate) t := by
    refine (hD.comp t (wideX_rate t)).congr_of_eventuallyEq ?_
    filter_upwards [hd] with s hs
    exact hs.deriv
  refine ⟨hd.self_of_nhds.differentiableAt,hd'.differentiableAt,?_⟩
  rw [hd'.deriv,show wideTrial.rate = 6.25 from rfl]
  have hT := diff_le (r := 4) (M := 1.001e12) (h := 0.2) (n := 55) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 4 55 0.2 ≤ 1e-13 := hT.trans (by norm_num)
  have h₃ := hB.trans (add_le_add (add_le_add le_rfl hT') le_rfl)
  norm_num at h₃ h₂ ⊢
  rw [abs_le] at *
  constructor <;> linarith [h₃.1,h₃.2,h₂.1,h₂.2]

/-- **Layer 8** -/
theorem curveLayer : CurveLayer := ⟨curve_first,curve_next,curve_wide⟩
end PanPlan
end
end

/-! ### LEScore -/
section
/-! Lane E, layer 9 (`ScoreLayer`): squared score, jumps and the slope on the enlarged cells, from bounds at one phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open Wits.Gaussian Wits.Gaussian.V14 Wits.Gaussian.V14.Interpolation Wits.Gaussian.V14.Interpolation.Extension
open Wits.Gaussian.V14.Outer.Debit
open Wits.Gaussian.V14.Interpolation.Bernstein (Arithmetic.normal_pos Arithmetic.normal_cap)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family (Charges extensionError freeCuts boundary edgeTerm material exactMaterial etaSq zetaSq
  arc_charges wide_charges arc_extension_error wide_extension_error arc_total wide_total arc_minimum wide_minimum)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW)
open Wits.Gaussian.V14.Outer.Debit.Moving Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Static (jumpSum place inside arc_length wide_length)
open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

variable {m : ℕ}
theorem material_eq (g : Family (m+1)) (h : ℝ → ℝ) : g.material true h = ∑ i, ∑ j, g.nodeMass i j*(g.pointG h i (ruleNode j))^2 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  show ruleCoeff j*(_*_) = ruleCoeff j*_*_
  rw [←mul_assoc]
  rfl

theorem eta_bound {g : Family (m+1)} {e : ℝ} (he : 0 ≤ e) (hc : g.Charges 1e-26) (ht : ∑ i, ∑ j, g.nodeMass i j ≤ 1.01)
    (hm : ∀ i j, 0 ≤ g.nodeMass i j) (h : ∀ i j, |g.pointG g.grid i (ruleNode j)| ≤ e) : g.etaSq ≤ (1.01*e+1e-12)^2 := by
  have h₁ : g.material true g.grid ≤ 1.01*e^2 := by
    rw [material_eq]
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (show _ ≤ e^2 by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2) (hm i j)).trans ?_
    simp only [←sum_mul]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have h₂ := (abs_lt.mp hc.eta).2
  have h₃ : g.etaSq = g.exactMaterial true g.fit := rfl
  rw [h₃]
  nlinarith only [h₁,h₂,he,sq_nonneg e]

theorem zeta_bound {g : Family (m+1)} {k : Fin m} {J : ℝ} (hJ : 0 ≤ J) (hm : m ≤ 12) (hc : g.Charges 1e-26)
    (h : ∀ i, i ≠ k → |g.jump g.grid i| ≤ J) : g.zetaSq k ≤ (J+1e-12)^2 := by
  have h₀ (i : Fin m) : 0 ≤ g.cutWeight i ∧ g.cutWeight i ≤ 0.08 := by
    unfold Family.cutWeight
    have a := Arithmetic.normal_pos (cutPos g.phase (g.cuts i.castSucc.succ)/5)
    have b := Arithmetic.normal_cap (cutPos g.phase (g.cuts i.castSucc.succ)/5)
    constructor <;> linarith
  have h₁ : g.boundary true (freeCuts k) g.grid ≤ J^2 := by
    have : g.boundary true (freeCuts k) g.grid ≤ ∑ i ∈ freeCuts k, 0.08*J^2 := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≠ k := (mem_filter.mp hi).2
      show g.cutWeight i*(g.jump g.grid i)^2 ≤ _
      exact mul_le_mul (h₀ i).2 (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i hi') 2) (sq_nonneg _) (by norm_num)
    refine this.trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hs : ((freeCuts k).card:ℝ) ≤ 12 := by
      have : (freeCuts k).card ≤ m := by simpa using card_le_univ (freeCuts k)
      exact_mod_cast this.trans hm
    nlinarith only [hs,sq_nonneg J]
  have h₂ := (abs_lt.mp (hc.zeta (freeCuts k))).2
  have h₃ : g.zetaSq k = g.boundary true (freeCuts k) g.fit := rfl
  rw [h₃]
  nlinarith only [h₁,h₂,hJ]

section rows
variable {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {I : Set ℝ} {u₁ u₂ B θ : ℝ} {A E K L V R : ℕ}

/-- the slope at one point of an enlarged cell, from 25 points of the cell coordinate -/
theorem strip_core (hq : Match q t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I) (hx : X θ ∈ I)
    (hc : t.check A E K L V = true) (hs : Scale t A E K L V u₁ u₂ B) {i : Fin (m+1)}
    (hk : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B) (hu : u₂ ≤ 0.8) {p S : ℝ} (hp : 1.14 ≤ p) (hp' : p ≤ 1.15)
    (hS : 0 ≤ S) (he : (t.family (X θ)).extensionError)
    (h : ∀ l : ℕ, l ≤ 24 → |(t.family (X θ)).pointG (t.family (X θ)).grid i (p*cos (node 24 l))| ≤ S)
    (hw : 6.5 < q.nodes θ i.succ-q.nodes θ i.castSucc) {x : ℝ}
    (hxx : x ∈ Set.Icc (q.nodes θ i.castSucc-0.45) (q.nodes θ i.succ+0.45)) : |q.slope θ i x| ≤ 3.1*S+1e-12 := by
  obtain ⟨z,hz,rfl⟩ := inside hw hp hxx
  rw [place_blend,hq.slope hi hx]
  have hpa : |p| ≤ 1.15 := by rw [abs_of_nonneg (by linarith)]; exact hp'
  have hz' (z : ℝ) : |p*cos z| ≤ 1.15 := by
    rw [abs_mul]
    exact (mul_le_mul hpa (abs_cos_le_one z) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  let ρ : ℝ → ℝ := fun z => givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i) (p*cos z)
  let g : ℝ → ℝ := fun z => (t.shape.rowT B i (X θ) (p*cos z)).re
  have hd (z : ℝ) : |ρ z-g z| ≤ 1e-37 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (Trial.strip_omitted hc hs hg hk hR hu hi hx (hz' z))
    rw [t.row_real,Complex.sub_re,Complex.ofReal_re] at h₁
    exact h₁
  have hU : ((X θ:ℝ):ℂ) ∈ box u₁ u₂ := hi.mem hx
  have hX : Expansion 1e5 5.8 g := by
    have h₁ : Ellipse 1e5 5.8 (fun ζ => t.rowZ B i (X θ) (p*ζ)) := by
      refine ⟨by norm_num,fun z _ => ?_,fun z hz => ?_⟩
      · exact ((Trial.rowZ_diff hg i hU).comp ((differentiable_const _).mul differentiable_id)) (jouk z)
      exact Trial.strip_cell_bound hc hs hg hk hR hu hU (jouk_cell hpa ⟨by rw [hz]; norm_num,hz.le⟩)
    refine Eq.mp (congrArg _ (funext fun z => ?_)) h₁.expands
    simp only [g]
    rw [←Complex.ofReal_mul,t.rowZ_real]
  have hn (j : ℕ) (hj : j ≤ 24) : |g (node 24 j)| ≤ S+5e-14 := by
    have a := abs_le.mp (h j hj)
    have b := abs_lt.mp (he i _ (hz' (node 24 j)))
    have c := abs_le.mp (hd (node 24 j))
    have d : ρ (node 24 j) = (t.family (X θ)).pointG (t.family (X θ)).fit i (p*cos (node 24 j)) := rfl
    rw [d] at c
    rw [abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
  have hT := transfer (norm24 hz) (by linarith) hn (error_from_modes (by norm_num) hz (by norm_num) (by norm_num) hX) (hd z)
  exact hT.trans (by linarith [remainder5_24])

/-- all three rows at one phase, in the form with every cut -/
theorem rows_core (hq : Match q t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I) (hx : X θ ∈ I) (hm : m ≤ 12) {k : Fin m} {e J : ℝ}
    (he : 0 ≤ e) (hJ : 0 ≤ J) (hc : (t.family (X θ)).Charges 1e-26) (ht : ∑ i, ∑ j, (t.family (X θ)).nodeMass i j ≤ 1.01)
    (hp : ∀ i j, 0 ≤ (t.family (X θ)).nodeMass i j) (h₁ : ∀ i j, |(t.family (X θ)).pointG (t.family (X θ)).grid i (ruleNode j)| ≤ e)
    (h₂ : ∀ i, i ≠ k → |(t.family (X θ)).jump (t.family (X θ)).grid i| ≤ J) :
    Outer.Debit.TrialCost.score Reference.classical q.level (basic (q.nodes θ) q.coeff (q.arg θ)) ≤ 1.01*e+1e-12 ∧
      jumpSum q.level q.nodes q.coeff q.arg k θ ≤ (J+1e-12)^2 := by
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hq.score hi hx]
    exact eta_bound he hc ht hp h₁
  · rw [hq.jumps hi hx]
    exact zeta_bound hJ hm hc h₂
end rows

/-- the cuts that are free are among all cuts but one -/
theorem select_sum {m n : ℕ} {L J : ℝ} {a : ℝ → Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {u : ℝ → ℝ} {k : Fin m}
    {θ : ℝ} {sel : Fin n → Fin m} {c : Fin n → ℝ} (hi : Function.Injective sel) (hp : ∀ j, sel j ≠ k)
    (hc : ∀ j, c j = a θ (idx sel j)) (h : jumpSum L a P u k θ ≤ J) :
    (∑ i, Central.dens Reference.classical (c i)*(staticJump Reference.classical L (a θ) P (u θ) (sel i))^2) ≤ J := by
  let f (i : Fin m) := if i = k then 0 else
    Central.dens Reference.classical (a θ i.succ.castSucc)*staticJump Reference.classical L (a θ) P (u θ) i^2
  have hh : (∑ i ∈ univ.image sel, f i) ≤ ∑ i, f i := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
    unfold f
    split
    · exact le_rfl
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  rw [sum_image hi.injOn] at hh
  refine le_trans (sum_le_sum fun j _ => ?_) (hh.trans h)
  unfold f
  rw [if_neg (hp j),hc j]
  exact le_rfl

/-- `Small` with the 25 strip points only (in `Small` the binder `l ≤ 24` of the strip runs over the reals) -/
structure SmallN {m : ℕ} (g : Family (m+1)) (k : Fin m) (track : Fin (m+1) → Prop) (q e J S : ℝ) : Prop where
  nodes : ∀ i j, |g.pointG g.grid i (ruleNode j)| ≤ e
  jump : ∀ i, i ≠ k → |g.jump g.grid i| ≤ J
  strip : ∀ i, track i → ∀ l : ℕ, l ≤ 24 → |g.pointG g.grid i (q*cos (node 24 l))| ≤ S
theorem Small.nat {m : ℕ} {g : Family (m+1)} {k : Fin m} {track : Fin (m+1) → Prop} {q e J S : ℝ} (h : Small g k track q e J S) :
    SmallN g k track q e J S := ⟨h.nodes,h.jump,fun i hi l hl => h.strip i hi l (by exact_mod_cast hl)⟩

theorem score_arc (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (pin+0.07)) (e J S : ℝ) (he : 0 ≤ e) (hJ : 0 ≤ J) (hS : 0 ≤ S)
    (h : SmallN (arcFamily (arcX t)) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 e J S) : Split.Rows t (1.01*e+1e-12) (J+1e-12) (3.1*S+1e-12) := by
  have hx : |arcX t| < 1.05 := arc_range ht
  have hq := arc_match (w := Outer.Arc.Endpoint.Right.model) rfl rfl rfl
  have hc := arc_charges hx.le
  have hE := arc_extension_error hx.le
  have hT := arc_total hx.le
  have hM (i : Fin 12) (j : Fin 48) : 0 ≤ (arcFamily (arcX t)).nodeMass i j := le_trans (by norm_num) (arc_minimum hx.le i j).le
  have h₁ := h.nodes
  have h₂ := h.jump
  have h₃ := h.strip
  rw [←arc_family] at hc hE hT hM h₁ h₂ h₃
  obtain ⟨r₁,r₂⟩ := rows_core hq arc_inner (θ := t) hx (by norm_num) he hJ hc hT hM h₁ h₂
  refine ⟨r₁,?_,fun i hi x hxx => ?_⟩
  · have hi : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    have hj : ∀ i, Outer.Rows.Twelve.free i = idx shortSel i := by decide +kernel
    exact select_sum (a := short) (sel := shortSel) (c := shortCuts t) (fun i j => hi i j) (by decide +kernel) (fun i => congrArg (short t) (hj i)) r₂
  · have hi' := (short_mobile i).mp hi
    exact strip_core hq arc_inner (θ := t) hx arc_check arc_scale (arc_strips i hi') (by norm_num) (by norm_num) le_rfl (by norm_num) hS hE
      (h₃ i hi') (arc_length (show t ∈ Set.Icc (0:ℝ) (Outer.Debit.phase+0.070) from ⟨ht.1,ht.2.trans (by norm_num [pin,Outer.Debit.phase])⟩) i hi') hxx

theorem score_wide (t : ℝ) (ht : |t-Outer.Debit.phase| ≤ 0.032) (e J S : ℝ) (he : 0 ≤ e) (hJ : 0 ≤ J) (hS : 0 ≤ S) (hS' : 3.1*S+1e-12 ≤ 5e-11)
    (h : SmallN (wideFamily (wideX t)) 6 (fun _ => True) 1.15 e J S) :
    StaticChecks Reference.classical 49.4 (Outer.Debit.Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t) longSel (wideCuts t)
      (1.01*e+1e-12) (J+1e-12) := by
  have hy : |wideX t| ≤ 1.05 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact (show |t-pin| ≤ 0.032 from ht).trans (by norm_num)
  have hx : |wideX t| < 1.13 := hy.trans_lt (by norm_num)
  have hq := wide_match (w := Outer.Wide13.Decoder.model) rfl rfl rfl
  have hc := wide_charges hy
  have hE := wide_extension_error hy
  have hT := wide_total hy
  have hM (i : Fin 13) (j : Fin 48) : 0 ≤ (wideFamily (wideX t)).nodeMass i j := le_trans (by norm_num) (wide_minimum hy i j).le
  have h₁ := h.nodes
  have h₂ := h.jump
  have h₃ := h.strip
  rw [←wide_family] at hc hE hT hM h₁ h₂ h₃
  obtain ⟨r₁,r₂⟩ := rows_core hq wide_inner (θ := t) hx (by norm_num) he hJ hc hT hM h₁ h₂
  refine ⟨r₁,?_,fun i _ x hxx => ?_⟩
  · exact select_sum (a := Outer.Debit.Moving.Trial.wide) (sel := longSel) (c := wideCuts t) long_inj (by decide +kernel)
      (fun i => congrArg (Outer.Debit.Moving.Trial.wide t) (long_indices i)) r₂
  · refine le_trans ?_ hS'
    exact strip_core hq wide_inner (θ := t) hx wide_check wide_scale (wide_strips i) (by norm_num) (by norm_num) (by norm_num) le_rfl hS hE
      (h₃ i trivial) (wide_length (ht.trans (by norm_num)) i) hxx

/-- **Layer 9** -/
theorem scoreLayer : ScoreLayer := ⟨fun t ht e J S he hJ hS h => score_arc t ht e J S he hJ hS h.nat,fun t ht e J S he hJ hS hS' h => score_wide t ht e J S he hJ hS hS' h.nat⟩
end PanPlan
end
end
end
