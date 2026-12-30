/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.BoxPrice
public import Wits.BoxRounding
public import Wits.CentralCurvature
public import Wits.CentralDensity
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.TraceRisk
import WitsBenchmark.V14Names
public import WitsBenchmark.V11WeightedNoise_T

public import WitsBenchmark.V14GeoWeights
public import WitsBenchmark.V14OuterExcess

/- Source module: V11TailFourth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
open TableBound

theorem tail_milles (r : ℝ) : r*TableBound.Q r ≤ bell r := by
  rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn measurableSet_Ici
  intro x hx
  exact hx

theorem tail_formula (r : ℝ) :
    (∫ z in Ioi r, z^4*bell z) = (r^3+3*r)*bell r + 3*TableBound.Q r := by
  have h2 (x : ℝ) : HasDerivAt (fun z => -((z^3+3*z)*bell z)) ((x^4-3)*bell x) x := by
    have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [he]
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).fun_pow 3).fun_add ((hasDerivAt_id' x).const_mul 3)).fun_mul
      ((WD x 0).const_mul unitFactor)).fun_neg) (Eq.symm ?_)
    ring
  have hf : Integrable (fun z => -((z^3+3*z)*bell z)) := by
    apply ((normal_int 3).add ((normal_int 1).const_mul 3)).neg.congr
    filter_upwards with z
    simp only [bell,Pi.add_apply,Pi.neg_apply]
    ring
  have h3 : Integrable (fun z => 3*bell z) := (integrable_gaussianPDFReal 0 1).const_mul _
  have hi : Integrable (fun z => (z^4-3)*bell z) := by
    simp_rw [sub_mul]
    exact (normal_int 4).sub h3
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := r)
    (fun x _ => h2 x) hi.integrableOn hf.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (fun x _ => h2 x) hi.integrableOn ht
  have h4 : IntegrableOn (fun z => z^4*bell z) (Ioi r) := (normal_int 4).integrableOn
  have hq : (∫ z in Ioi r, bell z) = TableBound.Q r := by
    rw [← integral_Ici_eq_integral_Ioi]
    simpa only [bell,sub_zero] using (Resolution.tail_integral r 0).2
  simp_rw [sub_mul] at he
  rw [integral_sub h4 h3.integrableOn,integral_const_mul,hq] at he
  linarith

theorem fourth_tail (hr : 0 < r) :
    (∫ z, high r z ∂noise) ≤ 2*bell r*(r^3+3*r+3/r) := by
  let F := (Ioi r).indicator (fun z => z^4*bell z)
  have hi : Integrable F := (normal_int 4).indicator measurableSet_Ioi
  have hj : Integrable (fun z => F (-z)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, high r z ∂noise) = ∫ z, F z + F (-z) := by
    rw [noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    change bell z • high r z = _
    simp only [smul_eq_mul,high,outside,F,indicator,mem_setOf,mem_Ioi,bell_neg,
      Even.neg_pow (by decide : Even 4)]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h,if_neg (by linarith : ¬r < -z)]
      split <;> ring
    rw [abs_of_nonpos h,if_neg (by linarith : ¬r < z)]
    split <;> ring
  have hh : (∫ z, F z) = (r^3+3*r)*bell r + 3*TableBound.Q r := by
    unfold F
    rw [integral_indicator measurableSet_Ioi,tail_formula]
  rw [he,integral_add hi hj,integral_neg_eq_self _ volume,hh]
  apply le_of_mul_le_mul_left _ hr
  field_simp
  linarith [tail_milles r]
end Swap

end Wits.Gaussian.V11
end
end

/- Source module: V14AdjacentWindow -/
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

variable {Q : ℝ}

def zone (p : Parameters) (a L q : ℝ) := ProbabilityTheory.cond p.source (Ioc (a-L) (a+q))
def window (p : Parameters) (a L q : ℝ) (f : ℝ → ℝ) := ∫ x, f (x-a) ∂zone p a L q
def pdf (p : Parameters) (a L q : ℝ) :=
  (Ioc (-L) q).indicator fun x => dens p (a+x)/p.source.real (Ioc (a-L) (a+q))

theorem zone_mass (p : Parameters) (a : ℝ) (hl : -L < q) :
    0 < p.source.real (Ioc (a-L) (a+q)) := Outer.interval_mass_pos p (by linarith)

theorem pdf_pos (p : Parameters) (a : ℝ) (hl : -L < q) (x : ℝ) :
    0 ≤ pdf p a L q x :=
  indicator_nonneg (fun _ _ => (div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (zone_mass p a hl)).le) x

theorem window_pdf (hp : p.σ = 5) (hf : Continuous f) (a L q : ℝ) :
    Integrable (fun x => f x*pdf p a L q x) ∧
    (∫ x, f x*pdf p a L q x) = window p a L q f := by
  let g (x : ℝ) := f x * dens p (a+x)
  have hg : Continuous g := hf.mul ((Outer.continuous_dens hp).comp (continuous_const.add continuous_id))
  have he : (fun x => f x*pdf p a L q x) =
      (Ioc (-L) q).indicator (fun x => g x/p.source.real (Ioc (a-L) (a+q))) := by
    ext x
    by_cases hx : x ∈ Ioc (-L) q <;> simp [pdf,indicator,hx,g,mul_div_assoc]
  rw [he]
  constructor
  · exact integrable_indicator_iff measurableSet_Ioc |>.mpr
      (((hg.div_const _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  rw [integral_indicator measurableSet_Ioc,integral_div,window,zone,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  congr 1
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,source,
      integral_gaussianReal_eq_integral_smul p.Vpos]
  symm
  rw [← integral_add_left_eq_self _ a]
  apply integral_congr_ae
  filter_upwards with z
  have hz : a+z ∈ Ioc (a-L) (a+q) ↔ z ∈ Ioc (-L) q := by simp [sub_eq_add_neg]
  by_cases h : z ∈ Ioc (-L) q <;> simp [indicator,hz,h,g,dens,mul_comm]

theorem pdf_cross (hp : p.σ = 5) (ha : a ≤ A) (hl : ℓ ≤ L) (hu : q ≤ Q)
    (hL : -L < q) (hℓ : -ℓ < Q) (hxy : x ≤ y) :
    pdf p a ℓ Q x * pdf p A L q y ≤ pdf p A L q x * pdf p a ℓ Q y := by
  have h := mul_nonneg (pdf_pos p A hL x) (pdf_pos p a hℓ y)
  by_cases hx : x ∈ Ioc (-ℓ) Q
  · by_cases hy : y ∈ Ioc (-L) q
    · have hx' : x ∈ Ioc (-L) q := ⟨lt_of_le_of_lt (neg_le_neg hl) hx.1,hxy.trans hy.2⟩
      have hy' : y ∈ Ioc (-ℓ) Q := ⟨hx.1.trans_le hxy,hy.2.trans hu⟩
      simp only [pdf,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hx',
        indicator_of_mem hy',div_mul_div_comm,mul_comm (p.source.real (Ioc (a-ℓ) (a+Q)))]
      exact div_le_div_of_nonneg_right (Geo.product_order hp ha hxy)
        (mul_nonneg (zone_mass p A hL).le (zone_mass p a hℓ).le)
    rw [show pdf p A L q y=0 by simp [pdf,indicator,hy],mul_zero]
    exact h
  rw [show pdf p a ℓ Q x=0 by simp [pdf,indicator,hx],zero_mul]
  exact h
end Wits.Gaussian.V14.Adjacent
end
end
