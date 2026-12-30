/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import WitsBenchmark.V14Names
public import Mathlib.Analysis.Real.Pi.Bounds


public import WitsBenchmark.E18Holo


public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals



/- Source module: E18Sector -/
@[expose] public section

/-! Claim E.18. The posterior weights at a complex phase stay in a fixed sector,
up to weights which are far below the retained mass. The denominator is therefore
bounded below by a fixed part of the total variation. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Weights in one sector, and a smaller exceptional part. -/
theorem sector_lower {n : ℕ} {W : Fin n → ℝ → ℂ} {s κ m : ℝ}
    (hc : ∀ i, ContinuousOn (W i) (Icc (-1) 1)) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hr : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, s*‖W i z‖-κ ≤ (W i z).re)
    (hi : ∃ i, ∀ z ∈ Icc (-1:ℝ) 1, m ≤ ‖W i z‖) (hκ : 2*n*κ ≤ s*m) :
    s/2*(∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖) ≤ ‖∑ i, ∫ z in (-1:ℝ)..1, W i z‖ ∧
      2*m ≤ ∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
  have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hI (i) : IntervalIntegrable (W i) volume (-1) 1 :=
    (hu.symm ▸ hc i : ContinuousOn (W i) (uIcc (-1) 1)).intervalIntegrable
  have hN (i) : IntervalIntegrable (fun z => ‖W i z‖) volume (-1) 1 := (hI i).norm
  have hR (i) : IntervalIntegrable (fun z => (W i z).re) volume (-1) 1 :=
    (hu.symm ▸ Complex.continuous_re.comp_continuousOn (hc i) :
      ContinuousOn (fun z => (W i z).re) (uIcc (-1) 1)).intervalIntegrable
  have h₁ (i) : s*(∫ z in (-1:ℝ)..1, ‖W i z‖)-2*κ ≤ ∫ z in (-1:ℝ)..1, (W i z).re := by
    have h := intervalIntegral.integral_mono_on (by norm_num)
      (((hN i).const_mul s).sub intervalIntegrable_const) (hR i) (hr i)
    rw [intervalIntegral.integral_sub ((hN i).const_mul s) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
    norm_num at h ⊢
    linarith only [h]
  have h₂ (i) : (∫ z in (-1:ℝ)..1, W i z).re = ∫ z in (-1:ℝ)..1, (W i z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hI i)).symm
  have h₃ (i) : 0 ≤ ∫ z in (-1:ℝ)..1, ‖W i z‖ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  have h₄ : 2*m ≤ ∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
    obtain ⟨i,h⟩ := hi
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => h₃ i) (Finset.mem_univ i))
    have h := intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (c := m)) (hN i) h
    rw [intervalIntegral.integral_const] at h
    norm_num at h
    linarith only [h]
  refine ⟨?_,h₄⟩
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum,Finset.sum_congr rfl fun i _ => h₂ i]
  have h₅ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₁ i
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₅
  nlinarith only [h₅,hκ,h₄,hs]

theorem mean_upper {n : ℕ} {W R : Fin n → ℝ → ℂ} {ρ : ℝ}
    (hc : ∀ i, ContinuousOn (W i) (Icc (-1) 1))
    (hR : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖R i z‖ ≤ ρ) :
    ‖∑ i, ∫ z in (-1:ℝ)..1, W i z*R i z‖ ≤ ρ*∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
  have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hI : IntervalIntegrable (W i) volume (-1) 1 :=
    (hu.symm ▸ hc i : ContinuousOn (W i) (uIcc (-1) 1)).intervalIntegrable
  rw [←intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num)]
  refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num)).mp (hI.norm.const_mul ρ)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz => ?_)
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hR i z (Ioc_subset_Icc_self hz)) (norm_nonneg _)

theorem cells_bound {n : ℕ} {W : Fin n → ℝ → ℂ} {C : ℝ}
    (h : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖W i z‖ ≤ C) :
    ‖∑ i, ∫ z in (-1:ℝ)..1, W i z‖ ≤ n*(2*C) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (b := ∑ _i : Fin n, 2*C) (by simp))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := W i) (C := C)
    (a := -1) (b := 1) fun z hz => h i z (by
      rw [uIoc_of_le (by norm_num)] at hz
      exact Ioc_subset_Icc_self hz)
  norm_num at h
  linarith only [h]

theorem cut_bound {n : ℕ} {W : Fin n → ℂ} {C : ℝ} (h : ∀ i, ‖W i‖ ≤ C) :
    ‖∑ i, W i‖ ≤ n*C :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

/-- One weight with phase at most 0.83. -/
theorem sector_point {L E : ℂ} (hL : 3.4 ≤ L.re) (hi : |L.im| ≤ 0.1) (ha : |E.im| ≤ 0.83) :
    0.6*‖L*Complex.exp E‖ ≤ (L*Complex.exp E).re := by
  have hc : 0.6555 ≤ Real.cos E.im := by
    have h := Real.one_sub_sq_div_two_le_cos (x := E.im)
    have h' : E.im^2 ≤ 0.83^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.83)]; exact ha)
    norm_num at h'
    linarith only [h,h']
  have hn : ‖L‖ ≤ L.re+0.1 := by
    refine (Complex.norm_le_abs_re_add_abs_im L).trans ?_
    rw [abs_of_nonneg (by linarith only [hL])]
    linarith only [hi]
  have hs : L.im*Real.sin E.im ≤ 0.1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hi (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hp := Real.exp_pos E.re
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.exp_re,Complex.exp_im]
  have h₁ : L.re*0.6555 ≤ L.re*Real.cos E.im :=
    mul_le_mul_of_nonneg_left hc (by linarith only [hL])
  have h₂ : 0.6*‖L‖ ≤ L.re*Real.cos E.im-L.im*Real.sin E.im := by linarith only [h₁,hn,hs,hL]
  calc 0.6*(‖L‖*Real.exp E.re) = (0.6*‖L‖)*Real.exp E.re := by ring
    _ ≤ (L.re*Real.cos E.im-L.im*Real.sin E.im)*Real.exp E.re :=
      mul_le_mul_of_nonneg_right h₂ hp.le
    _ = _ := by ring

/-- Exponent of one source and observation weight. -/
def expo (X r : ℂ) (y : ℝ) : ℂ := -(X^2/50)+-(((y:ℂ)-r)^2/2)

theorem expo_re (X r : ℂ) (y : ℝ) :
    (expo X r y).re = -((X.re^2-X.im^2)/50)-((y-r.re)^2-r.im^2)/2 := by
  unfold expo
  rw [show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.add_re,
    Complex.neg_re,Complex.neg_re,Complex.div_ofReal_re,Complex.div_ofReal_re,pow_two,pow_two,
    Complex.mul_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem expo_im (X r : ℂ) (y : ℝ) :
    (expo X r y).im = -(X.re*X.im/25)+(y-r.re)*r.im := by
  unfold expo
  rw [show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.add_im,
    Complex.neg_im,Complex.neg_im,Complex.div_ofReal_im,Complex.div_ofReal_im,pow_two,pow_two,
    Complex.mul_im,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem expo_angle {X r : ℂ} {y : ℝ} (hX : |X.re| ≤ 50) (hX' : |X.im| ≤ 0.1)
    (hr : |y-r.re| * |r.im| ≤ 0.63) : |(expo X r y).im| ≤ 0.83 := by
  rw [expo_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 25)]
  have h := mul_le_mul hX hX' (abs_nonneg _) (by norm_num)
  linarith only [h,hr]

theorem expo_upper {X r : ℂ} {y : ℝ} (hX : |X.im| ≤ 0.1) (hr : |r.im| ≤ 0.03) :
    (expo X r y).re ≤ 0.001-(y-r.re)^2/2 := by
  rw [expo_re]
  have h₁ : X.im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact hX)
  have h₂ : r.im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact hr)
  nlinarith only [h₁,h₂,sq_nonneg X.re]

theorem expo_lower {X r : ℂ} {y d : ℝ} (hX : |X.re| ≤ 50) (hr : |y-r.re| ≤ d) :
    -50-d^2/2 ≤ (expo X r y).re := by
  rw [expo_re]
  have h₁ : X.re^2 ≤ 50^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 50)]; exact hX)
  have h₂ : (y-r.re)^2 ≤ d^2 := sq_le_sq.mpr (hr.trans (le_abs_self d))
  nlinarith only [h₁,h₂,sq_nonneg X.im,sq_nonneg r.im]

/-- The exceptional weights are negligible against one retained cell. -/
theorem gap_exp : 1000*Real.exp (0.001-21^2/2) ≤ Real.exp (-50-17^2/2) := by
  have h : 1000 ≤ Real.exp 25 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have h' : (2:ℝ)^25 ≤ Real.exp 1^25 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [←Real.exp_nat_mul] at h'
    norm_num at h'
    linarith only [h']
  calc _ ≤ Real.exp 25*Real.exp (0.001-21^2/2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)

end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Shape -/
@[expose] public section

/-! Claim E.18. One family of cells with a complex phase. The posterior has a
nonzero denominator on the whole phase region for every retained observation, and
for every observation on a thin neighborhood of the real phases. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

def rootTwo : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem root_pos : 0 < rootTwo := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem root_upper : rootTwo ≤ 0.4 := by
  have h : (2.5:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [Real.pi_gt_d2]
  unfold rootTwo
  rw [inv_le_comm₀ (by linarith only [h]) (by norm_num)]
  exact le_trans (by norm_num) h

/-- Complex data of a trial: inputs, signals and signal velocities on each cell,
cell lengths, the translation, and the velocities of the interior cuts. -/
structure Shape (m : ℕ) where
  input : Fin (m+1) → ℂ → ℝ → ℂ
  signal : Fin (m+1) → ℂ → ℝ → ℂ
  ell : Fin (m+1) → ℂ → ℝ → ℂ
  length : Fin (m+1) → ℂ → ℂ
  shift : ℂ → ℂ
  speed : Fin m → ℂ → ℂ

variable {m : ℕ}

/-- The geometric facts on an open set of complex phases. -/
structure Shape.Good (S : Shape m) (U : Set ℂ) (B : ℝ) : Prop where
  isOpen : IsOpen U
  size : m+1 ≤ 14
  holoX : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.input i)
  holoR : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.signal i)
  holoE : ∀ i, Holo (U ×ˢ (univ : Set ℝ)) (S.ell i)
  holoL : ∀ i, DifferentiableOn ℂ (S.length i) U
  holoS : DifferentiableOn ℂ S.shift U
  holoV : ∀ i, DifferentiableOn ℂ (S.speed i) U
  inputRe : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.input i x z).re| ≤ 50
  inputIm : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.input i x z).im| ≤ 0.1
  signalRe : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).re| ≤ 46
  signalIm : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).im| ≤ 0.03
  signalNear : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).im| ≤ 0.7*|x.im|
  lengthRe : ∀ i, ∀ x ∈ U, 3.4 ≤ (S.length i x).re
  lengthIm : ∀ i, ∀ x ∈ U, |(S.length i x).im| ≤ 0.1
  lengthUp : ∀ i, ∀ x ∈ U, ‖S.length i x‖ ≤ 12.6
  ellUp : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, ‖S.ell i x z‖ ≤ 10
  shiftUp : ∀ x ∈ U, ‖S.shift x‖ ≤ 5
  speedUp : ∀ i, ∀ x ∈ U, ‖S.speed i x‖ ≤ 10
  high : B ≤ 60
  low : 0 ≤ B
  cover : ∀ y : ℝ, |y| ≤ B+1/20 → ∃ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1,
    |y-(S.signal i x z).re| ≤ 17

/-- Phases and observations at which the complex posterior is controlled. -/
def region (U : Set ℂ) (B : ℝ) : Set (ℂ × ℝ) :=
  {q | q.1 ∈ U ∧ (|q.2| < B+1/20 ∨ |q.1.im| * (|q.2|+46) < 1/2)}

theorem region_open {U : Set ℂ} (hU : IsOpen U) (B : ℝ) : IsOpen (region U B) := by
  refine IsOpen.inter (hU.preimage continuous_fst)
    (IsOpen.union (?_ : IsOpen {q : ℂ × ℝ | |q.2| < B+1/20}) (?_ : IsOpen {q : ℂ × ℝ | |q.1.im| * (|q.2|+46) < 1/2}))
  · exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  exact isOpen_lt ((continuous_abs.comp (Complex.continuous_im.comp continuous_fst)).mul
    ((continuous_abs.comp continuous_snd).add continuous_const)) continuous_const

namespace Shape
variable (S : Shape m)

def bell (z : ℂ) : ℂ := (rootTwo:ℂ)*Complex.exp (-(z^2/2))
def dens (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  S.length i x/10*((rootTwo:ℂ)*Complex.exp (-(S.input i x z^2/50)))
def weight (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ := S.dens i x z*bell (y-S.signal i x z)
def total (x : ℂ) (y : ℝ) : ℂ := ∑ i, ∫ z in (-1:ℝ)..1, S.weight i x y z
def moment (x : ℂ) (y : ℝ) : ℂ := ∑ i, ∫ z in (-1:ℝ)..1, S.weight i x y z*S.signal i x z
def fit (x : ℂ) (y : ℝ) : ℂ := S.moment x y/S.total x y

theorem weight_eq (i : Fin (m+1)) (x : ℂ) (y z : ℝ) :
    S.weight i x y z = ((rootTwo^2/10:ℝ):ℂ)*
      (S.length i x*Complex.exp (expo (S.input i x z) (S.signal i x z) y)) := by
  unfold weight dens bell expo
  rw [Complex.exp_add]
  push_cast
  ring

theorem weight_norm (i : Fin (m+1)) (x : ℂ) (y z : ℝ) :
    ‖S.weight i x y z‖ = rootTwo^2/10*
      (‖S.length i x‖*Real.exp (expo (S.input i x z) (S.signal i x z) y).re) := by
  have hp := root_pos
  rw [weight_eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    abs_of_pos (by positivity)]

variable {S} {U : Set ℂ} {B : ℝ}

theorem Good.lift (_ : S.Good U B) {f : ℂ → ℝ → ℂ} (h : Holo (U ×ˢ (univ : Set ℝ)) f) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => f x p.2) :=
  (h.comp (u := (Prod.snd : ℝ × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq.1,mem_univ _⟩

theorem Good.flat (_ : S.Good U B) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f U)
    {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} (hV : ∀ q ∈ V, q.1 ∈ U) :
    Holo V (fun x _ => f x) :=
  ⟨h.continuousOn.comp continuous_fst.continuousOn hV,fun p => h.mono fun x hx => hV (x,p) hx⟩

theorem bell_holo {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} {f : ℂ → P → ℂ}
    (h : Holo V f) : Holo V (fun x p => bell (f x p)) := by
  have h' := ((h.pow 2).mul (Holo.const (2:ℂ)⁻¹)).neg.exp
  refine ((Holo.const (rootTwo:ℂ)).mul h').congr fun x p _ => ?_
  rw [bell,div_eq_mul_inv]

theorem Good.dens_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo (U ×ˢ (univ : Set ℝ)) (S.dens i) := by
  have h₁ := h.flat (h.holoL i) (V := U ×ˢ (univ : Set ℝ)) (fun q hq => hq.1)
  have h₂ := (((h.holoX i).pow 2).mul (Holo.const (50:ℂ)⁻¹)).neg.exp
  refine ((h₁.mul (Holo.const (10:ℂ)⁻¹)).mul ((Holo.const (rootTwo:ℂ)).mul h₂)).congr
    fun x p _ => ?_
  rw [dens,div_eq_mul_inv,div_eq_mul_inv]

theorem Good.weight_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.weight i x p.1 p.2) := by
  have hy : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
      (fun _ p => ((p.1:ℝ):ℂ)) :=
    Holo.param (Complex.continuous_ofReal.comp continuous_fst)
  exact (h.lift (h.dens_holo i)).mul (bell_holo (hy.sub (h.lift (h.holoR i))))

theorem Good.total_holo (h : S.Good U B) : Holo (region U B) S.total :=
  Holo.sum fun i _ => Holo.integral (region_open h.isOpen B) (h.weight_holo i) (-1) 1

theorem Good.moment_holo (h : S.Good U B) : Holo (region U B) S.moment :=
  Holo.sum fun i _ => Holo.integral (region_open h.isOpen B)
    ((h.weight_holo i).mul (h.lift (h.holoR i))) (-1) 1

theorem Good.weight_cont (h : S.Good U B) {x : ℂ} (hx : x ∈ U) (y : ℝ) (i : Fin (m+1)) :
    Continuous (S.weight i x y) := by
  have h₀ {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) : Continuous (f x) :=
    hf.1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩
  have h₁ := h₀ (h.dens_holo i)
  have h₂ := h₀ (h.holoR i)
  unfold weight bell
  fun_prop

theorem Good.posterior (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    0 < ‖S.total x y‖ ∧
      ‖S.moment x y‖ ≤ 154*‖S.total x y‖ := by
  obtain ⟨hU,hy⟩ := hx
  have hR (i) (z) (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.signal i x z‖ ≤ 46.03 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith only [h.signalRe i x hU z hz,h.signalIm i x hU z hz]
  have hκ₀ : 0 < rootTwo^2/10 := by have := root_pos; positivity
  have hp (i z) := S.weight_norm i x y z
  -- a retained mass and the size of the exceptional weights
  have key : ∃ s κ q : ℝ, 0 ≤ κ ∧ 0 < q ∧ s = 0.6 ∧ 2*((m+1:ℕ):ℝ)*κ ≤ 0.6*q ∧
      (∃ i, ∀ z ∈ Icc (-1:ℝ) 1, q ≤ ‖S.weight i x y z‖) ∧
      ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, |y-(S.signal i x z).re| * |(S.signal i x z).im| ≤ 0.63 ∨
        1.6*‖S.weight i x y z‖ ≤ κ := by
    rcases hy with hy|hy
    · obtain ⟨i₀,hi₀⟩ := h.cover y hy.le
      refine ⟨0.6,rootTwo^2/10*(1.6*(12.6*Real.exp (0.001-21^2/2))),
        rootTwo^2/10*(3.4*Real.exp (-50-17^2/2)),by positivity,by positivity,rfl,?_,
        ⟨i₀,fun z hz => ?_⟩,fun i z hz => ?_⟩
      · have hg := gap_exp
        have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
        have he := Real.exp_pos (0.001-21^2/2)
        have h₁ : 2*((m+1:ℕ):ℝ)*(1.6*(12.6*Real.exp (0.001-21^2/2))) ≤
            0.6*(3.4*Real.exp (-50-17^2/2)) := by
          generalize Real.exp (0.001-21^2/2) = a at he hg ⊢
          generalize Real.exp (-50-17^2/2) = b at hg ⊢
          generalize ((m+1:ℕ):ℝ) = n at hn ⊢
          have h₂ := mul_le_mul_of_nonneg_right hn he.le
          linarith only [h₂,hg,he]
        calc _ = rootTwo^2/10*(2*((m+1:ℕ):ℝ)*(1.6*(12.6*Real.exp (0.001-21^2/2)))) := by ring
          _ ≤ rootTwo^2/10*(0.6*(3.4*Real.exp (-50-17^2/2))) :=
            mul_le_mul_of_nonneg_left h₁ hκ₀.le
          _ = _ := by ring
      · rw [hp]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.exp_pos _).le
          (norm_nonneg _)) hκ₀.le
        · exact (h.lengthRe i₀ x hU).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        exact Real.exp_le_exp.mpr (expo_lower (h.inputRe i₀ x hU z hz) (hi₀ x hU z hz))
      rcases le_or_gt |y-(S.signal i x z).re| 21 with hc|hc
      · left
        exact (mul_le_mul hc (h.signalIm i x hU z hz) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      right
      rw [hp]
      have hs : (21:ℝ)^2 ≤ (y-(S.signal i x z).re)^2 := by
        rw [←sq_abs (y-_)]
        exact pow_le_pow_left₀ (by norm_num) hc.le 2
      have he : Real.exp (expo (S.input i x z) (S.signal i x z) y).re ≤
          Real.exp (0.001-21^2/2) :=
        Real.exp_le_exp.mpr ((expo_upper (h.inputIm i x hU z hz) (h.signalIm i x hU z hz)).trans
          (by linarith only [hs]))
      have h₁ := mul_le_mul (h.lengthUp i x hU) he (Real.exp_pos _).le (by norm_num)
      calc _ = rootTwo^2/10*(1.6*(‖S.length i x‖*
            Real.exp (expo (S.input i x z) (S.signal i x z) y).re)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hκ₀.le
    -- thin neighborhood of the real phases
    let i₀ : Fin (m+1) := 0
    have hc : ContinuousOn (fun z => ‖S.weight i₀ x y z‖) (Icc (-1) 1) :=
      (h.weight_cont hU y i₀).norm.continuousOn
    obtain ⟨z₀,hz₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
    have hq : 0 < ‖S.weight i₀ x y z₀‖ := by
      rw [hp]
      have := h.lengthRe i₀ x hU
      have h' : 0 < ‖S.length i₀ x‖ := by
        linarith only [this,(le_abs_self _).trans (Complex.abs_re_le_norm (S.length i₀ x))]
      exact mul_pos hκ₀ (mul_pos h' (Real.exp_pos _))
    refine ⟨0.6,0,_,le_rfl,hq,rfl,by simp only [mul_zero]; positivity,
      ⟨i₀,fun z hz => hmin hz⟩,fun i z hz => Or.inl ?_⟩
    have h₁ : |y-(S.signal i x z).re| ≤ |y|+46 :=
      (abs_sub _ _).trans (by linarith only [h.signalRe i x hU z hz])
    refine (mul_le_mul h₁ (h.signalNear i x hU z hz) (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hy]
  obtain ⟨s,κ,q,hκ,hq,hs,hg,hi,hpt⟩ := key
  have hc (i) : ContinuousOn (S.weight i x y) (Icc (-1) 1) := (h.weight_cont hU y i).continuousOn
  have hr (i) (z) (hz : z ∈ Icc (-1:ℝ) 1) :
      0.6*‖S.weight i x y z‖-κ ≤ (S.weight i x y z).re := by
    rcases hpt i z hz with hh|hh
    · rw [weight_eq,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hκ₀]
      have := sector_point (h.lengthRe i x hU) (h.lengthIm i x hU)
        (expo_angle (h.inputRe i x hU z hz) (h.inputIm i x hU z hz) hh)
      have := mul_le_mul_of_nonneg_left this hκ₀.le
      linarith only [this,hκ]
    have := (abs_le.mp (Complex.abs_re_le_norm (S.weight i x y z))).1
    linarith only [this,hh]
  have h₁ := sector_lower hc (by norm_num : (0:ℝ) ≤ 0.6) hq.le hr hi (by exact_mod_cast hg)
  have h₂ := mean_upper (R := fun i z => S.signal i x z) hc (fun i z hz => hR i z hz)
  constructor
  · unfold total
    linarith only [h₁.1,h₁.2,hq]
  unfold total moment
  linarith only [h₁.1,h₂,h₁.2,hq]

theorem Good.total_ne (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    S.total x y ≠ 0 := norm_pos_iff.mp (h.posterior hx).1

theorem Good.fit_bound (h : S.Good U B) {x : ℂ} {y : ℝ} (hx : (x,y) ∈ region U B) :
    ‖S.fit x y‖ ≤ 154 := by
  rw [fit,norm_div,div_le_iff₀ (h.posterior hx).1]
  exact (h.posterior hx).2

theorem Good.fit_holo (h : S.Good U B) : Holo (region U B) S.fit :=
  h.moment_holo.div h.total_holo fun _ _ hq => h.total_ne hq

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Force -/
@[expose] public section

/-! Claim E.18. The force with a complex phase and a truncated observation line. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Shape
variable {m : ℕ} (S : Shape m) {U : Set ℂ} {B : ℝ}

def slopeK (e t : ℂ) : ℂ := e*(1+e*t/2)*bell t
def costK (e t : ℂ) : ℂ := e^2*bell t

/-- Cell part and cut part of the force at one observation. -/
def cellRow (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ :=
  S.dens i x z*(2*S.ell i x z)*slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def cutRow (i : Fin (m+1)) (x : ℂ) (y z : ℝ) : ℂ :=
  costK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def cutMass (k : Fin m) (x : ℂ) : ℂ :=
  (rootTwo:ℂ)/5*Complex.exp (-(S.input k.castSucc x 1^2/50))
def line (x : ℂ) (y : ℝ) : ℂ :=
  (∑ i, ∫ z in (-1:ℝ)..1, S.cellRow i x y z) +
    ∑ k : Fin m, S.cutMass k x*S.speed k x*(S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))

/-- Quadratic effort part of the force. -/
def gapC (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ := S.signal i x z-(S.input i x z-S.shift x)
def effort (x : ℂ) : ℂ :=
  (∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) +
    ∑ k : Fin m, S.cutMass k x*S.speed k x*
      (0.04*S.gapC k.castSucc x 1^2-0.04*S.gapC k.succ x (-1)^2)

/-- The truncated force. -/
def force (B : ℝ) (x : ℂ) : ℂ := S.effort x+∫ y in (-B)..B, S.line x y

variable {S}

section holo
variable {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)} {f g : ℂ → P → ℂ}

theorem slopeK_holo (hf : Holo V f) (hg : Holo V g) :
    Holo V (fun x p => slopeK (f x p) (g x p)) := by
  refine ((hf.mul ((Holo.const 1).add ((hf.mul hg).mul (Holo.const (2:ℂ)⁻¹)))).mul
    (bell_holo hg)).congr fun x p _ => ?_
  rw [slopeK,div_eq_mul_inv]

theorem costK_holo (hf : Holo V f) (hg : Holo V g) :
    Holo V (fun x p => costK (f x p) (g x p)) := (hf.pow 2).mul (bell_holo hg)
end holo

theorem Good.fit_lift (h : S.Good U B) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.fit x p.1) :=
  h.fit_holo.comp (u := (Prod.fst : ℝ × ℝ → ℝ)) continuous_fst

theorem Good.obs (_ : S.Good U B) : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
    (fun _ p => ((p.1:ℝ):ℂ)) :=
  Holo.param (Complex.continuous_ofReal.comp continuous_fst)

theorem Good.cellRow_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.cellRow i x p.1 p.2) :=
  ((h.lift (h.dens_holo i)).mul ((Holo.const 2).mul (h.lift (h.holoE i)))).mul
    (slopeK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i))))

theorem Good.cutRow_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} (fun x p => S.cutRow i x p.1 p.2) :=
  costK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i)))

theorem Good.cutRow_at (h : S.Good U B) (i : Fin (m+1)) (z : ℝ) :
    Holo (region U B) (fun x y => S.cutRow i x y z) :=
  (h.cutRow_holo i).comp (u := fun y : ℝ => (y,z)) (by fun_prop)

theorem Good.at_point (_ : S.Good U B) {f : ℂ → ℝ → ℂ}
    (hf : Holo (U ×ˢ (univ : Set ℝ)) f) (z : ℝ) : DifferentiableOn ℂ (fun x => f x z) U :=
  (hf.2 z).mono fun _ hx => ⟨hx,mem_univ _⟩

theorem Good.cutMass_diff (h : S.Good U B) (k : Fin m) : DifferentiableOn ℂ (S.cutMass k) U :=
  (((h.at_point (h.holoX k.castSucc) 1).pow 2).div_const 50).neg.cexp.const_mul _

theorem Good.line_holo (h : S.Good U B) : Holo (region U B) S.line := by
  refine Holo.add (Holo.sum fun i _ => Holo.integral (region_open h.isOpen B)
    (h.cellRow_holo i) (-1) 1) (Holo.sum fun k _ => ?_)
  have h₁ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
      Holo (region U B) (fun x _ => f x) := h.flat hf fun _ hq => hq.1
  exact ((h₁ (h.cutMass_diff k)).mul (h₁ (h.holoV k))).mul
    ((h.cutRow_at _ 1).sub (h.cutRow_at _ (-1)))

theorem Good.effort_diff (h : S.Good U B) : DifferentiableOn ℂ S.effort U := by
  have hp : IsOpen {q : ℂ × Unit | q.1 ∈ U} := h.isOpen.preimage continuous_fst
  have up {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) :
      Holo {q : ℂ × (Unit × ℝ) | (q.1,q.2.1) ∈ {q : ℂ × Unit | q.1 ∈ U}}
        (fun x p => f x p.2) :=
    (hf.comp (u := (Prod.snd : Unit × ℝ → ℝ)) continuous_snd).mono fun _ hq => ⟨hq,mem_univ _⟩
  have hg (i) : Holo (U ×ˢ (univ : Set ℝ)) (S.gapC i) :=
    (h.holoR i).sub ((h.holoX i).sub (h.flat h.holoS fun _ hq => hq.1))
  have h₁ (i) : DifferentiableOn ℂ
      (fun x => ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) U :=
    (Holo.integral hp (F := fun x p => S.dens i x p.2*(2*S.ell i x p.2)*(0.04*S.gapC i x p.2))
      (((up (h.dens_holo i)).mul ((Holo.const 2).mul (up (h.holoE i)))).mul
        ((Holo.const 0.04).mul (up (hg i)))) (-1) 1).2 ()
  refine (DifferentiableOn.fun_sum fun i _ => h₁ i).add (DifferentiableOn.fun_sum fun k _ => ?_)
  exact ((h.cutMass_diff k).mul (h.holoV k)).mul
    ((((h.at_point (hg _) 1).pow 2).const_mul _).sub (((h.at_point (hg _) (-1)).pow 2).const_mul _))

theorem Good.force_diff (h : S.Good U B) : DifferentiableOn ℂ (S.force B) U := by
  refine h.effort_diff.add fun x hx => DifferentiableAt.differentiableWithinAt ?_
  have hs (y : ℝ) (hy : y ∈ uIcc (-B) B) (x) (hx : x ∈ U) : (x,y) ∈ region U B := by
    rw [uIcc_of_le (by linarith [h.low])] at hy
    exact ⟨hx,Or.inl (lt_of_le_of_lt (abs_le.mpr hy) (by linarith))⟩
  refine holo_integral_at h.isOpen (h.line_holo.1.mono fun q hq => hs q.2 hq.2 q.1 hq.1)
    (fun y hy => (h.line_holo.2 y).mono fun x hx => hs y hy x hx) hx

/-! Bounds. -/

theorem bell_norm (z : ℂ) : ‖bell z‖ = rootTwo*Real.exp (-(z.re^2/2)+z.im^2/2) := by
  rw [bell,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,Complex.norm_exp]
  congr 2
  rw [Complex.neg_re,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,Complex.mul_re]
  ring

theorem small_exp {t : ℝ} (ht : t ≤ 0.001) : Real.exp t ≤ 1.002 := by
  refine (Real.exp_le_exp.mpr ht).trans ?_
  have h := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.001 by norm_num) (by norm_num)
  exact h.trans (by norm_num)

theorem Good.dens_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.dens i x z‖ ≤ 0.51 := by
  have he : ‖Complex.exp (-(S.input i x z^2/50))‖ ≤ 1.002 := by
    rw [Complex.norm_exp]
    apply small_exp
    rw [Complex.neg_re,show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,
      Complex.mul_re]
    have h₁ : (S.input i x z).im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact h.inputIm i x hx z hz)
    nlinarith only [h₁,sq_nonneg (S.input i x z).re]
  rw [dens,norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,
    Complex.norm_ofNat]
  have h₂ := mul_le_mul root_upper he (norm_nonneg _) (by norm_num)
  refine (mul_le_mul (div_le_div_of_nonneg_right (h.lengthUp i x hx) (by norm_num)) h₂
    (mul_nonneg root_pos.le (norm_nonneg _)) (by norm_num)).trans (by norm_num)

theorem Good.cutMass_bound (h : S.Good U B) (k : Fin m) {x : ℂ} (hx : x ∈ U) :
    ‖S.cutMass k x‖ ≤ 0.081 := by
  have hz : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have he : ‖Complex.exp (-(S.input k.castSucc x 1^2/50))‖ ≤ 1.002 := by
    rw [Complex.norm_exp]
    apply small_exp
    rw [Complex.neg_re,show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,pow_two,
      Complex.mul_re]
    have h₁ : (S.input k.castSucc x 1).im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact h.inputIm _ x hx 1 hz)
    nlinarith only [h₁,sq_nonneg (S.input k.castSucc x 1).re]
  rw [cutMass,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos root_pos,
    Complex.norm_ofNat]
  refine (mul_le_mul (div_le_div_of_nonneg_right root_upper (by norm_num)) he (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem Good.signal_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.signal i x z‖ ≤ 46.03 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith only [h.signalRe i x hx z hz,h.signalIm i x hx z hz]

theorem Good.error_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} {y : ℝ}
    (hx : (x,y) ∈ region U B) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖S.signal i x z-S.fit x y‖ ≤ 201 := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [h.signal_bound i hx.1 hz,h.fit_bound hx]

theorem Good.distance (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (y : ℝ)
    (hx : x ∈ U) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖(y:ℂ)-S.signal i x z‖ ≤ |y|+46.03 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [h.signal_bound i hx hz]

theorem slopeK_bound {e t : ℂ} {a β : ℝ} (he : ‖e‖ ≤ 201) (ht : ‖t‖ ≤ a)
    (hβ : ‖bell t‖ ≤ β) : ‖slopeK e t‖ ≤ 201*(1+201*a/2)*β := by
  have ha : 0 ≤ a := (norm_nonneg t).trans ht
  rw [slopeK,norm_mul,norm_mul]
  have h₁ : ‖1+e*t/2‖ ≤ 1+201*a/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul he ht (norm_nonneg _) (by norm_num)]
  exact mul_le_mul (mul_le_mul he h₁ (norm_nonneg _) (by norm_num)) hβ (norm_nonneg _)
    (by positivity)

theorem costK_bound {e t : ℂ} {β : ℝ} (he : ‖e‖ ≤ 201) (hβ : ‖bell t‖ ≤ β) :
    ‖costK e t‖ ≤ 201^2*β := by
  rw [costK,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 2) hβ (norm_nonneg _) (by norm_num)

/-- One observation contributes at most a polynomial times the largest density. -/
theorem Good.line_bound (h : S.Good U B) {x : ℂ} {y β : ℝ} (hx : (x,y) ∈ region U B)
    (hβ : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖bell (y-S.signal i x z)‖ ≤ β) :
    ‖S.line x y‖ ≤ 7e6*(|y|+47)*β := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have hy := abs_nonneg y
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hb : 0 ≤ β := (norm_nonneg _).trans (hβ 0 1 h1)
  have h₁ : ‖∑ i, ∫ z in (-1:ℝ)..1, S.cellRow i x y z‖ ≤
      ((m+1:ℕ):ℝ)*(2*(0.51*20*(201*(1+201*(|y|+46.03)/2)*β))) := by
    refine cells_bound fun i z hz => ?_
    rw [cellRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    refine mul_le_mul (mul_le_mul (h.dens_bound i hx.1 hz) ?_ (by positivity) (by norm_num))
      (slopeK_bound (h.error_bound i hx hz) (h.distance i y hx.1 hz) (hβ i z hz))
      (norm_nonneg _) (by norm_num)
    linarith only [h.ellUp i x hx.1 z hz]
  have h₂ : ‖∑ k : Fin m, S.cutMass k x*S.speed k x*
      (S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))‖ ≤ m*(0.081*10*(2*(201^2*β))) := by
    refine cut_bound fun k => ?_
    rw [norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (h.cutMass_bound k hx.1) (h.speedUp k x hx.1) (norm_nonneg _)
      (by norm_num)) ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    have ha := costK_bound (h.error_bound k.castSucc hx h1) (hβ k.castSucc 1 h1)
    have hc := costK_bound (h.error_bound k.succ hx h2) (hβ k.succ (-1) h2)
    unfold cutRow
    linarith only [ha,hc]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 2*(0.51*20*(201*(1+201*(|y|+46.03)/2)*β)) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 0.081*10*(2*(201^2*β)) by positivity)
  refine (add_le_add h₃ h₄).trans ?_
  have h₅ := mul_nonneg hy hb
  linarith only [h₅,hb]

theorem Good.bell_flat (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (y : ℝ) (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖bell (y-S.signal i x z)‖ ≤ 0.401 := by
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₁ : (S.signal i x z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i x hx z hz)
  have he : Real.exp (-((y-(S.signal i x z).re)^2/2)+(S.signal i x z).im^2/2) ≤ 1.002 :=
    small_exp (by nlinarith only [h₁,sq_nonneg (y-(S.signal i x z).re)])
  exact (mul_le_mul root_upper he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem Good.gap_bound (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) {z : ℝ}
    (hz : z ∈ Icc (-1:ℝ) 1) : ‖S.gapC i x z‖ ≤ 102 := by
  have h₁ : ‖S.input i x z‖ ≤ 50.1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith only [h.inputRe i x hx z hz,h.inputIm i x hx z hz]
  refine (norm_sub_le _ _).trans ?_
  have h₂ := norm_sub_le (S.input i x z) (S.shift x)
  linarith only [h.signal_bound i hx hz,h₁,h₂,h.shiftUp x hx]

theorem Good.effort_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.effort x‖ ≤ 1e6 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 14 := by exact_mod_cast h.size
  have hm : (m:ℝ) ≤ 13 := by push_cast at hn; linarith only [hn]
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h₁ : ‖∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)‖ ≤
      ((m+1:ℕ):ℝ)*(2*(0.51*20*(0.04*102))) := by
    refine cells_bound fun i z hz => ?_
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,
      show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
    exact mul_le_mul (mul_le_mul (h.dens_bound i hx hz)
      (by linarith only [h.ellUp i x hx z hz]) (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left (h.gap_bound i hx hz) (by norm_num)) (by positivity) (by norm_num)
  have h₂ : ‖∑ k : Fin m, S.cutMass k x*S.speed k x*
      (0.04*S.gapC k.castSucc x 1^2-0.04*S.gapC k.succ x (-1)^2)‖ ≤
      m*(0.081*10*(2*(0.04*102^2))) := by
    refine cut_bound fun k => ?_
    rw [norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (h.cutMass_bound k hx) (h.speedUp k x hx) (norm_nonneg _)
      (by norm_num)) ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,norm_pow,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
    have ha := pow_le_pow_left₀ (norm_nonneg _) (h.gap_bound k.castSucc hx h1) 2
    have hc := pow_le_pow_left₀ (norm_nonneg _) (h.gap_bound k.succ hx h2) 2
    linarith only [ha,hc]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  norm_num at hn ⊢
  linarith only [hn,hm]

/-- The truncated complex force is small compared with the allowance 1e15. -/
theorem Good.force_bound (h : S.Good U B) {x : ℂ} (hx : x ∈ U) : ‖S.force B x‖ ≤ 1e12 := by
  have hB := h.high
  have h0 := h.low
  have h₁ : ‖∫ y in (-B)..B, S.line x y‖ ≤ 7e6*107*0.401*|B-(-B)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le (by linarith only [h0])] at hy
    have hy' : |y| ≤ B := abs_le.mpr ⟨hy.1.le,hy.2⟩
    have hr : (x,y) ∈ region U B := ⟨hx,Or.inl (by simp only; linarith only [hy'])⟩
    refine (h.line_bound hr fun i z hz => h.bell_flat i y hx hz).trans ?_
    linarith only [hy',hB]
  rw [abs_of_nonneg (by linarith only [h0])] at h₁
  refine (norm_add_le _ _).trans ((add_le_add (h.effort_bound hx) h₁).trans ?_)
  linarith only [hB]

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
end
end

/- Source module: E18Tail -/
@[expose] public section

/-! Claim E.18. The omitted observations. For a remote observation the posterior
is analytic on a disk whose radius decreases like the inverse of the observation.
This gives the size and the phase derivative of the omitted part of the force. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem far_exp : Real.exp (-103) ≤ 1e-44 := by
  have h : (1e44:ℝ) ≤ Real.exp 103 := by
    have h' : (2.7182818283:ℝ)^103 ≤ Real.exp 1^103 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    rw [←Real.exp_nat_mul] at h'
    refine le_trans (by norm_num) (h'.trans_eq (by norm_num))
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) h

theorem far_point {a B : ℝ} (ha : B < a) (h0 : 0 ≤ B) (hB : B ≤ 60) :
    4*(a+46)*(7e6*(a+47)*(0.401*Real.exp (-((a-B+14.4)^2/2)))) ≤ 4e-33*Real.exp (B-a) := by
  obtain ⟨s,rfl⟩ : ∃ s, a = B+s := ⟨a-B,by ring⟩
  have hs : 0 < s := by linarith only [ha]
  have h₁ : (B+s+46)*(B+s+47) ≤ 107^2*Real.exp s := by
    have h₂ : 1+s/107 ≤ Real.exp (s/107) := by linarith only [Real.add_one_le_exp (s/107)]
    have h₃ : (1+s/107)^2 ≤ Real.exp s := by
      refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
      rw [←Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith only [hs])
    nlinarith only [h₃,hs,hB,h0]
  have h₄ : Real.exp (-((B+s-B+14.4)^2/2)) ≤ 1e-44*Real.exp (-(2*s)) := by
    calc _ ≤ Real.exp (-103+-(2*s)) := Real.exp_le_exp.mpr (by nlinarith only [hs])
      _ = Real.exp (-103)*Real.exp (-(2*s)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right far_exp (Real.exp_pos _).le
  have h₅ : Real.exp s*Real.exp (-(2*s)) = Real.exp (B-(B+s)) := by
    rw [←Real.exp_add]; congr 1; ring
  have h₆ := mul_le_mul h₁ h₄ (Real.exp_pos _).le (by positivity)
  have h₇ := Real.exp_pos (B-(B+s))
  have h₈ : 107^2*Real.exp s*(1e-44*Real.exp (-(2*s))) = 107^2*1e-44*Real.exp (B-(B+s)) := by
    rw [←h₅]; ring
  rw [h₈] at h₆
  generalize Real.exp (-((B+s-B+14.4)^2/2)) = u at h₆ ⊢
  generalize Real.exp (B-(B+s)) = v at h₆ h₇ ⊢
  nlinarith only [h₆,h₇]

def remote (B : ℝ) : Set ℝ := Iio (-B) ∪ Ioi B

theorem remote_mem {B y : ℝ} (h0 : 0 ≤ B) : y ∈ remote B ↔ B < |y| := by
  unfold remote
  rw [lt_abs,mem_union,mem_Iio,mem_Ioi]
  constructor
  · rintro (h|h)
    · exact Or.inr (by linarith)
    exact Or.inl h
  rintro (h|h)
  · exact Or.inr h
  exact Or.inl (by linarith)

theorem remote_measurable (B : ℝ) : MeasurableSet (remote B) :=
  measurableSet_Iio.union measurableSet_Ioi

theorem remote_exp {B : ℝ} (h0 : 0 ≤ B) :
    IntegrableOn (fun y => Real.exp (B-|y|)) (remote B) ∧
      ∫ y in remote B, Real.exp (B-|y|) = 2 := by
  have h₁ : IntegrableOn (fun y => Real.exp (B-|y|)) (Ioi B) ∧
      ∫ y in Ioi B, Real.exp (B-|y|) = 1 := by
    have he : ∀ y ∈ Ioi B, Real.exp B*Real.exp (-y) = Real.exp (B-|y|) := fun y hy => by
      rw [←Real.exp_add,abs_of_pos (lt_of_le_of_lt h0 hy),sub_eq_add_neg]
    have hj : IntegrableOn (fun y => Real.exp B*Real.exp (-y)) (Ioi B) :=
      (integrableOn_exp_neg_Ioi B).const_mul (Real.exp B)
    refine ⟨hj.congr_fun he measurableSet_Ioi,?_⟩
    rw [←setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,integral_exp_neg_Ioi,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h₂ : IntegrableOn (fun y => Real.exp (B-|y|)) (Iio (-B)) ∧
      ∫ y in Iio (-B), Real.exp (B-|y|) = 1 := by
    have he : ∀ y ∈ Iio (-B), Real.exp B*Real.exp y = Real.exp (B-|y|) := fun y hy => by
      rw [←Real.exp_add,abs_of_neg (by linarith [mem_Iio.mp hy]),sub_neg_eq_add]
    have hj : IntegrableOn (fun y => Real.exp B*Real.exp y) (Iio (-B)) :=
      ((integrableOn_exp_Iic (-B)).mono_set Iio_subset_Iic_self).const_mul (Real.exp B)
    refine ⟨hj.congr_fun he measurableSet_Iio,?_⟩
    rw [←setIntegral_congr_fun measurableSet_Iio he,integral_const_mul,←integral_Iic_eq_integral_Iio,
      integral_exp_Iic,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  refine ⟨h₂.1.union h₁.1,?_⟩
  rw [remote,setIntegral_union ?_ measurableSet_Ioi h₂.1 h₁.1,h₁.2,h₂.2]
  · norm_num
  exact disjoint_left.mpr fun y hy hy' => by
    rw [mem_Iio] at hy
    rw [mem_Ioi] at hy'
    linarith

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ}

/-- The force with all observations. -/
def full (S : Shape m) (x : ℂ) : ℂ := S.effort x+∫ y, S.line x y

/-- Real phases with a fixed complex neighborhood, and the observation cutoff. -/
structure Good.Inner (_ : S.Good U B) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  disk : ∀ x ∈ I, closedBall (x:ℂ) (1/400) ⊆ U
  wide : 56 ≤ B
  edge : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).re|+14.4 ≤ B

variable {I : Set ℝ}

theorem Good.Inner.mem {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) : (x:ℂ) ∈ U :=
  hi.disk x hx (mem_closedBall_self (by norm_num))

theorem Good.Inner.real_region {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ) :
    ((x:ℂ),y) ∈ region U B := by
  refine ⟨hi.mem hx,Or.inr ?_⟩
  simp

theorem Good.Inner.disk_region {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) {w : ℂ} (hw : w ∈ closedBall (x:ℂ) (1/(4*(|y|+46)))) :
    (w,y) ∈ region U B := by
  have hB := hi.wide
  have hp : 0 < |y|+46 := by linarith only [hB,hy]
  have hr : 1/(4*(|y|+46)) ≤ 1/400 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hB,hy])
  refine ⟨hi.disk x hx (closedBall_subset_closedBall hr hw),Or.inr ?_⟩
  have h₁ : |w.im| ≤ 1/(4*(|y|+46)) := by
    have := Complex.abs_im_le_norm (w-x)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at this
    exact this.trans (mem_closedBall_iff_norm.mp hw)
  simp only
  calc |w.im| * (|y|+46) ≤ 1/(4*(|y|+46))*(|y|+46) := mul_le_mul_of_nonneg_right h₁ hp.le
    _ = 1/4 := by field_simp
    _ < 1/2 := by norm_num

theorem Good.Inner.line_far {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) {w : ℂ} (hw : w ∈ closedBall (x:ℂ) (1/(4*(|y|+46)))) :
    ‖S.line w y‖ ≤ 7e6*(|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by
  have hr := hi.disk_region hx hy hw
  refine h.line_bound hr fun i z hz => ?_
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₁ : (S.signal i w z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i w hr.1 z hz)
  have h₂ : |y|-B+14.4 ≤ |y-(S.signal i w z).re| := by
    have := abs_sub_abs_le_abs_sub y (S.signal i w z).re
    linarith only [this,hi.edge i w hr.1 z hz]
  have h₃ : (|y|-B+14.4)^2 ≤ (y-(S.signal i w z).re)^2 := by
    rw [←sq_abs (y-_)]
    exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
  have h₄ : Real.exp (-((y-(S.signal i w z).re)^2/2)+(S.signal i w z).im^2/2) ≤
      1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
    rw [add_comm,Real.exp_add]
    exact mul_le_mul (small_exp (by linarith only [h₁])) (Real.exp_le_exp.mpr (by linarith only [h₃]))
      (Real.exp_pos _).le (by norm_num)
  have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
  refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₅]

theorem Good.Inner.line_small {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) : ‖S.line x y‖ ≤ 4e-33*Real.exp (B-|y|) ∧
      ‖deriv (fun w => S.line w y) x‖ ≤ 4e-33*Real.exp (B-|y|) ∧
      DifferentiableAt ℂ (fun w => S.line w y) x := by
  have hB := hi.wide
  have hp : 0 < |y|+46 := by linarith only [hB,hy]
  have hδ : 0 < 1/(4*(|y|+46)) := by positivity
  have hf := far_point hy h.low h.high
  have hd : DifferentiableOn ℂ (fun w => S.line w y) {w | (w,y) ∈ region U B} := h.line_holo.2 y
  have ho := slice_open (region_open h.isOpen B) y
  have hc := fun w hw => hi.line_far hx hy (w := w) hw
  have hP : 0 ≤ 7e6*(|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
  refine ⟨?_,?_,hd.differentiableAt (ho.mem_nhds (hi.real_region hx y))⟩
  · refine (hc x (mem_closedBall_self hδ.le)).trans (le_trans ?_ hf)
    exact le_mul_of_one_le_left hP (by linarith only [hB,hy])
  rw [←Complex.cderiv_eq_deriv ho hd hδ fun w hw => hi.disk_region hx hy hw]
  refine (Complex.norm_cderiv_le hδ fun w hw => hc w (sphere_subset_closedBall hw)).trans ?_
  rw [div_div_eq_mul_div,div_one,mul_comm]
  exact hf

theorem Good.Inner.line_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Continuous (S.line x) :=
  h.line_holo.1.comp_continuous (f := fun y : ℝ => ((x:ℂ),y)) (by fun_prop) (hi.real_region hx)

theorem Good.Inner.line_remote {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (S.line x) (remote B) := by
  refine ((remote_exp h.low).1.const_mul 4e-33).mono' (hi.line_cont hx).aestronglyMeasurable ?_
  exact (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy =>
    (hi.line_small hx ((remote_mem h.low).mp hy)).1)

theorem remote_compl {B : ℝ} (h0 : 0 ≤ B) : (remote B)ᶜ = Icc (-B) B := by
  ext y
  rw [mem_compl_iff,remote_mem h0,not_lt,abs_le,mem_Icc]

theorem Good.Inner.line_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Integrable (S.line x) := by
  rw [←integrableOn_univ,←union_compl_self (remote B),remote_compl h.low]
  exact (hi.line_remote hx).union (hi.line_cont hx).continuousOn.integrableOn_Icc

theorem Good.Inner.full_sub {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    S.full x-S.force B x = ∫ y in remote B, S.line x y := by
  have h₁ := integral_add_compl (remote_measurable B) (hi.line_integrable hx)
  rw [remote_compl h.low,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith [h.low])] at h₁
  rw [full,force,←h₁]
  ring

theorem remote_norm {f : ℝ → ℂ} {B c : ℝ} (h0 : 0 ≤ B)
    (hf : ∀ y ∈ remote B, ‖f y‖ ≤ c*Real.exp (B-|y|)) : ‖∫ y in remote B, f y‖ ≤ c*2 := by
  have h := norm_integral_le_of_norm_le ((remote_exp h0).1.const_mul c)
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ hf))
  rwa [integral_const_mul,(remote_exp h0).2] at h

/-- Size and phase derivative of the omitted observations. -/
theorem Good.Inner.omitted {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    ‖S.full x-S.force B x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => S.full t-S.force B t) e x := by
  have hs {t : ℝ} (ht : t ∈ I) (y) (hy : y ∈ remote B) :=
    hi.line_small ht ((remote_mem h.low).mp hy)
  constructor
  · rw [hi.full_sub hx]
    exact (remote_norm h.low fun y hy => (hs hx y hy).1).trans (by norm_num)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hi.isOpen x hx
  refine ⟨∫ y in remote B, deriv (fun w => S.line w y) x,
    (remote_norm h.low fun y hy => (hs hx y hy).2.1).trans (by norm_num),?_⟩
  have hm : AEStronglyMeasurable (fun y => deriv (fun w => S.line w y) (x:ℂ))
      (volume.restrict (remote B)) := by
    let t : ℕ → ℝ := fun n => ε/2/((n:ℝ)+1)
    have ht0 (n) : 0 < t n := by simp only [t]; positivity
    have hts (n) : x+t n ∈ I := by
      apply hb
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos (ht0 n)]
      exact (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans_lt
        (by linarith)
    have hlim : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (ht0 n).ne'⟩
      exact tendsto_const_div_atTop_nhds_zero_nat (ε/2) |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp [t]
    have hq (n : ℕ) : AEStronglyMeasurable (fun y => ((t n:ℝ):ℂ)⁻¹ *
        (S.line ((x+t n:ℝ):ℂ) y-S.line x y)) (volume.restrict (remote B)) :=
      ((continuous_const).mul ((hi.line_cont (hts n)).sub (hi.line_cont hx))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hq ?_
    refine (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy => ?_)
    have hd := ((hs hx y hy).2.2).hasDerivAt.comp_ofReal
    have h₁ := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hlim
    refine h₁.congr fun n => ?_
    simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_inv]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) y => S.line t y) (F' := fun (t : ℝ) y => deriv (fun w => S.line w y) (t:ℂ))
    (μ := volume.restrict (remote B)) (x₀ := x) (bound := fun y => 4e-33*Real.exp (B-|y|)) (Metric.ball_mem_nhds _ hε)
    (eventually_of_mem (hi.isOpen.mem_nhds hx) fun t ht => (hi.line_cont ht).aestronglyMeasurable)
    (hi.line_remote hx) hm
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy t ht =>
      (hs (hb ht) y hy).2.1))
    ((remote_exp h.low).1.const_mul _)
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy t ht =>
      ((hs (hb ht) y hy).2.2).hasDerivAt.comp_ofReal))
  refine hd.2.congr_of_eventuallyEq ?_
  exact eventually_of_mem (hi.isOpen.mem_nhds hx) fun t ht => hi.full_sub ht

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
end
end
