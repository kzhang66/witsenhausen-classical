/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracMass_M
public import WitsBenchmark.PracCubic


/- Source module: V14AdjacentCubic -/
@[expose] public section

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

open Local.Scatter
theorem Strip.post_second (hs : Strip μ w b) (y : ℝ) :
    HasDerivAt (deriv (post μ))
      (third μ y/Z μ y-3*post μ y*(Q μ y/Z μ y)+2*(post μ y)^3) y := by
  have hz := Zpos μ y
  rw [var_formula]
  convert ((hs.q_deriv y).div (Zderiv μ y) hz.ne').sub ((posterior_variance μ y).pow 2) using 1
  rw [loss_eq]
  unfold post
  grind

theorem Strip.raw_stats (hs : Strip μ w b) (y : ℝ) :
    Wits.Gaussian.M μ y = Z μ y*post μ y ∧
    Q μ y = Z μ y*(deriv (post μ) y + post μ y^2) ∧
    third μ y = Z μ y*(deriv (deriv (post μ)) y+3*post μ y*deriv (post μ) y+post μ y^3) := by
  have hz := Zpos μ y
  rw [(hs.post_second y).deriv,var_formula]
  refine ⟨by unfold post;field_simp,?_,?_⟩ <;> field_simp <;> ring


theorem Strip.raw_poly (hs : Strip μ w b) (y A B C E : ℝ) :
    let f := fun u => moments A B C E u*Wits.Gaussian.W y u
    Integrable f μ ∧ (∫ u, f u ∂μ) = A*third μ y+B*Q μ y+C*Wits.Gaussian.M μ y+E*Z μ y := by
  have h1 := (hs.third_int y).const_mul A
  have h2 := (Qint μ y).const_mul B
  have h3 := (Mint μ y).const_mul C
  have h4 := (Zint μ y).const_mul E
  have he : (fun u => moments A B C E u*Wits.Gaussian.W y u) = (fun u =>
      A*(u^3*Wits.Gaussian.W y u)+B*(u^2*Wits.Gaussian.W y u)+C*(u*Wits.Gaussian.W y u)+E*Wits.Gaussian.W y u) := by
    funext u;unfold moments;ring
  dsimp only
  rw [he]
  refine ⟨((h1.add h2).add h3).add h4,?_⟩
  erw [integral_add ((h1.add h2).add h3) h4,integral_add (h1.add h2) h3,integral_add h1 h2,
       integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

theorem Strip.cubic (hs : Strip μ w b) (y A B C E : ℝ)
    (ha : ∀ᵐ u ∂μ, 0 ≤ moments A B C E (u-post μ y)) :
    0 ≤ A*deriv (deriv (post μ)) y+B*deriv (post μ) y+E := by
  let p := post μ y
  have he (u : ℝ) : moments A B C E (u-p) =
      moments A (B-3*A*p) (3*A*p^2-2*B*p+C) (-A*p^3+B*p^2-C*p+E) u := by
    unfold moments;ring
  have hi : 0 ≤ (∫ u, moments A B C E (u-p)*Wits.Gaussian.W y u ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with u hu using mul_nonneg hu (Wpos y u).le
  simp_rw [he] at hi
  rw [(hs.raw_poly y _ _ _ _).2] at hi
  obtain ⟨h1,h2,h3⟩ := hs.raw_stats y
  rw [h1,h2,h3] at hi
  unfold p at hi
  apply nonneg_of_mul_nonneg_right _ (Zpos μ y)
  linarith only [hi]
end Wits.Gaussian.V14.Adjacent
end
end

/- Source module: V14AdjacentStats -/
@[expose] public section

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

open Local.Scatter
theorem Strip.var_bounds (hs : Strip μ w b) (y : ℝ) :
    0 ≤ deriv (post μ) y ∧
    deriv (post μ) y ≤ (post μ y+b)*(2*w-b-post μ y) ∧ deriv (post μ) y ≤ w^2 := by
  have h0 : 0 ≤ deriv (post μ) y := by
    rw [(posterior_variance μ y).deriv]
    exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le
  have he := hs.cubic y 0 (-1) (2*w-2*b-2*post μ y) ((post μ y+b)*(2*w-b-post μ y)) (by
    filter_upwards [hs.span] with u hu
    have h1 := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    unfold moments
    linarith only [h1])
  refine ⟨h0,by linarith only [he],?_⟩
  linarith only [he,sq_nonneg (post μ y+b-w)]

theorem Strip.third_bounds (hs : Strip μ w b) (y : ℝ) :
    |deriv (deriv (post μ)) y| ≤ 2*w*deriv (post μ) y := by
  have h2 (u : ℝ) (hu : -b ≤ u ∧ u ≤ 2*w-b) : |u-post μ y| ≤ 2*w := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,(hs.mean y).1,(hs.mean y).2]
  rw [abs_le]
  constructor
  · have he := hs.cubic y 1 (2*w) 0 0 (by
      filter_upwards [hs.span] with u hu
      unfold moments
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).1 (sq_nonneg (u-post μ y))])
    linarith only [he]
  have he := hs.cubic y (-1) (2*w) 0 0 (by
    filter_upwards [hs.span] with u hu
    unfold moments
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).2 (sq_nonneg (u-post μ y))])
  linarith only [he]
end Wits.Gaussian.V14.Adjacent
end
end

/- Source module: V14AdjacentStripDeriv -/
@[expose] public section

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

def fixedSlope (μ : Measure ℝ) (x z : ℝ) := 2*(x-post μ (x+z))*(1-deriv (post μ) (x+z))
def fixedCurve (μ : Measure ℝ) (x z : ℝ) :=
  (1-deriv (post μ) (x+z))^2 + (post μ (x+z)-x)*deriv (deriv (post μ)) (x+z)

theorem fixed_first (μ : Measure ℝ) [IsProbabilityMeasure μ] (x z : ℝ) :
    HasDerivAt (fun x => (x-post μ (x+z))^2) (fixedSlope μ x z) x := by
  have h := (posterior_variance μ (x+z)).differentiableAt.hasDerivAt
  have h₁ := h.comp x ((hasDerivAt_id' x).add_const z)
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' x).sub h₁).pow 2) (Eq.symm ?_)
  unfold fixedSlope
  simp [Function.comp_def]

theorem Strip.fixed_second (hs : Strip μ w b) (x z : ℝ) :
    HasDerivAt (fun x => fixedSlope μ x z) (2*fixedCurve μ x z) x := by
  have h₁ := (posterior_variance μ (x+z)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const z)
  have h₂ := (hs.post_second (x+z)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const z)
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).fun_sub h₁).const_mul 2).fun_mul (h₂.const_sub 1)) (Eq.symm ?_)
  unfold fixedCurve
  simp only [Function.comp_apply]
  ring

theorem Strip.dom (hs : Strip μ w b) (x : ℝ) :
    ∃ K : ℝ, ∀ t, |t-x| ≤ 1 → ∀ z, |fixedSlope μ t z| ≤ K ∧ |2*fixedCurve μ t z| ≤ K := by
  let C := |x|+1+2*w
  let B := 1+w^2
  have hw := hs.pos
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨2*C*B+2*(B^2+C*(2*w*w^2)),?_⟩
  intro t ht z
  have hp : |t-post μ (t+z)| ≤ C := by
    unfold C
    linarith only [abs_sub t (post μ (t+z)),hs.abs_mean (t+z),
      abs_sub_le t x 0,show |t-0|=|t| by simp,show |x-0|=|x| by simp,ht]
  have hv := (hs.var_bounds (t+z))
  have hd : |1-deriv (post μ) (t+z)| ≤ B := by
    unfold B
    apply abs_le.mpr
    constructor <;> linarith only [hv.1,hv.2.2,sq_nonneg w]
  have h3 := (hs.third_bounds (t+z)).trans (mul_le_mul_of_nonneg_left hv.2.2
    (show 0 ≤ 2*w by positivity))
  constructor
  · rw [fixedSlope,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),fixedCurve]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_pow,abs_mul,abs_sub_comm (post μ (t+z))]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hd 2)
    (mul_le_mul hp h3 (abs_nonneg _) hc)
end Wits.Gaussian.V14.Adjacent
end
end
