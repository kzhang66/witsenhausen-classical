/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names

public import WitsBenchmark.V14RefPrice_T
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Wits.V11Growth



public import WitsBenchmark.V14GeoArithmetic_M

public import WitsBenchmark.V14GeoMix


/- Source module: V11InlineNorm -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
theorem effort_minkowski (ha : Admissible p.source T h) :
    Real.sqrt (∫ u, u^2 ∂p.source.map T) ≤ Real.sqrt (∫ x, (T x-x)^2 ∂p.source) + p.σ := by
  obtain ⟨hi,_,_⟩ := signal_moment p.source_moment.1 ha
  rw [integral_map ha.sig.aemeasurable (by apply Measurable.aestronglyMeasurable;fun_prop)]
  let c := Real.sqrt (∫ x, (T x)^2 ∂p.source)
  let a := c-p.σ
  have h1 : c^2 = (∫ x, (T x)^2 ∂p.source) :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hσ := p.hs
  by_contra! he
  have he' : Real.sqrt (∫ x, (T x-x)^2 ∂p.source) < a := by
    unfold a c
    linarith
  have ha' := lt_of_le_of_lt (Real.sqrt_nonneg _) he'
  have hc : a+p.σ = c := sub_add_cancel _ _
  have hc' : 0 < c := by linarith
  have hh : (∫ x, (T x-x)^2 ∂p.source) < a^2 := (Real.sqrt_lt' ha').mp he'
  let b := p.σ
  have hm : (∫ x, a*b*(T x)^2 ∂p.source) ≤
      ∫ x, b*c*(T x-x)^2 + a*c*x^2 ∂p.source := by
    apply integral_mono (hi.const_mul _) ((ha.effort.const_mul _).add (p.source_moment.1.const_mul _))
    intro x
    simp only [Pi.add_apply,a,b]
    linarith only [sq_nonneg (p.σ*T x-c*x)]
  rw [integral_const_mul,integral_add (ha.effort.const_mul _) (p.source_moment.1.const_mul _),
    integral_const_mul,integral_const_mul,p.source_moment.2,← h1] at hm
  unfold b at hm
  linarith only [hm,mul_lt_mul_of_pos_left hh (mul_pos hσ hc'),
    congrArg (fun t => a*p.σ*c*t) hc]

theorem effort_bound (ha : Admissible p.source T h) (hc : p.cost T h ≤ p.k^2*p.σ^2) :
    Real.sqrt (∫ u, u^2 ∂p.source.map T) ≤ Real.sqrt (∫ x, (T x-x)^2 ∂p.source)+p.σ ∧
    Real.sqrt (∫ x, (T x-x)^2 ∂p.source)+p.σ ≤ 2*p.σ := by
  have hb : (∫ x, (T x-x)^2 ∂p.source) ≤ p.σ^2 := by
    apply le_of_mul_le_mul_left _ p.Kpos
    exact (le_add_of_nonneg_right (integral_nonneg (μ := p.source.prod noise)
      (f := squareErr T h) fun _ => sq_nonneg _)).trans hc
  have hn := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq p.hs.le] at hn
  exact ⟨effort_minkowski ha,by linarith⟩
end Inline

end Wits.Gaussian.V11
end
end

/- Source module: BConv -/
@[expose] public section

set_option autoImplicit false
/-! The only consequence of the V14Conv family used later is the upper bound below. It follows from
the closed benchmark price, so the whole family (series, packed products and bills) is not needed. -/
noncomputable section
namespace Wits.Gaussian.V14.Red
open Parameters Reference
theorem optimum_eq {p : Parameters} (hk : p.k = 0.2) (hs : p.σ = 5) : p.optimum = classical.optimum := by
  obtain ⟨k,σ,h₁,h₂,x⟩ := p
  have hk' : k = 1/5 := by rw [show k = 0.2 from hk]; norm_num
  have hs' : σ = 5 := hs
  subst hk'; subst hs'
  rfl
/-- takes the place of Packed.classical_upper -/
theorem classical_upper {p : Parameters} (hk : p.k = 0.2) (hs : p.σ = 5) : p.optimum ≤ 0.166922311 := by
  rw [optimum_eq hk hs]
  exact Reference.Rule.Block.Half.eq_6_6_right.le.trans (by norm_num)
end Wits.Gaussian.V14.Red
end
end

/- Source module: V14GeoNorm_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem retained_mass (hp : p.σ=5) (hr : 5.5 ≤ r) : 0.8 < p.source.real (Iic r) := by
  have h1 : unitFactor ≤ 0.4 := by
    have hu := TableBound.normal_box.2
    norm_num only [TableBound.prec,TableBound.cHigh] at hu
    linarith
  have h2 : 1.82 ≤ exp (5.5^2/50) := by
    have hh := pow_le_pow_left₀ (by norm_num)
      (Real.add_one_le_exp (5.5^2/50/40)) 40
    rw [← exp_nat_mul,show ((40:ℕ):ℝ)*(5.5^2/50/40)=5.5^2/50 by norm_num] at hh
    exact le_trans (by norm_num) hh
  have h3 := strict_revenue hp 5.5
  have h4 : dens p 5.5 ≤ 0.044 := by
    rw [Numbers.source_density hp,div_le_iff₀ (exp_pos _)]
    linarith only [h1,h2]
  have h5 : tail p r ≤ tail p 5.5 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  change 0.8 < 1-tail p r
  linarith only [h3,h4,h5]

theorem effort_budget (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    (∫ x, (T x-x)^2 ∂p.source) ≤ 0.167/0.04 := by
  have hb : p.k^2*(∫ x, (T x-x)^2 ∂p.source) ≤ p.optimum :=
    (le_add_of_nonneg_right (integral_nonneg (μ := p.source.prod noise)
      (f := squareErr T (p.fit T)) fun _ => sq_nonneg _)).trans ht.2.1.le
  rw [hk] at hb
  linarith only [hb,Wits.Gaussian.V14.Red.classical_upper hk hp]

theorem conditional_norm (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) :
    let μ := kept p.source (Iic r) T
    Integrable (fun u => u^2) μ ∧
    Real.sqrt (∫ u, u^2 ∂μ) ≤
      (5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) := by
  have ha := (source_halves p r).1
  have hs := (signal_moment p.source_moment.1 ht.1).1
  have hi : Integrable (fun u => u^2) (kept p.source (Iic r) T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) ht.1.sig.aemeasurable).mpr (cond_integrable ha hs)
  refine ⟨hi,?_⟩
  have hh := V11.Inline.effort_minkowski ht.1
  rw [hp,integral_map ht.1.sig.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)] at hh
  have h1 := Real.sqrt_le_sqrt (effort_budget ht hk hp)
  have h2 := setIntegral_le_integral (s:=Iic r) hs (.of_forall fun x => sq_nonneg (T x))
  have h3 : p.source.real (Iic 5.5) ≤ p.source.real (Iic r) :=
    measureReal_mono (Iic_subset_Iic.mpr hr)
  have h4 := retained_mass hp (le_refl (5.5:ℝ))
  rw [kept,integral_map ht.1.sig.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop),
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← div_eq_inv_mul,← Measure.real_def,Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
  apply le_trans (div_le_div_of_nonneg_right (show Real.sqrt (∫ x, (T x)^2 ∂p.source) ≤
    5+Real.sqrt (0.167/0.04) by linarith only [h1,hh]) (Real.sqrt_nonneg _))
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos_of_pos (by linarith))
    (Real.sqrt_le_sqrt h3)

theorem norm_number (hp : p.σ=5) :
    11.4+(5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) < 20 := by
  have h1 : Real.sqrt (0.167/0.04) ≤ 2.1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2 : 0.89 < Real.sqrt (p.source.real (Iic 5.5)) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by linarith [retained_mass hp (le_refl (5.5:ℝ))])
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by linarith)]
  linarith

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTailBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

theorem remaining_growth (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (y : ℝ) :
    let μ := kept p.source (Iic r) T
    Real.sqrt (∫ u, (u-a)^2 ∂μ) ≤
      11.4+(5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) ∧
    |Packet.H p.source (Iic r) T (a+y)-a| ≤ 2*|y|+20 := by
  have hs := ht.1.sig
  letI := cond_isProbabilityMeasure (source_halves p r).1
  let μ := kept p.source (Iic r) T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  obtain ⟨hi,hn⟩ := conditional_norm ht hk hp hr
  have hv : Integrable (fun u => u) μ :=
    ((memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  constructor
  · apply le_trans (Real.sqrt_le_sqrt (prior_bound hv hi a))
    rw [Real.sqrt_sq (by positivity)]
    exact add_le_add ha hn
  have h0 := norm_number hp
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi (a+y)
  have h4 := le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have h5 := abs_add_le (post μ (a+y)-(a+y)) y
  rw [show post μ (a+y)-(a+y)+y = post μ (a+y)-a by ring] at h5
  change |post μ (a+y)-a| ≤ _
  change |post μ (a+y)-(a+y)| ≤ _ at h4
  linarith only [h4,h5,h0,hn,ha,abs_add_le a y]

theorem projected_decay (hl : 0 ≤ l) (hs : 0 ≤ s)
    (he : |y-v|=l+s) : φ (a+v) (a+y) ≤ bell l * exp (-(l*s)) := by
  have h1 := displaced_pdf (a:=a) (add_nonneg hl hs) he.ge
  apply le_trans h1
  rw [bell,bell,normalize,normalize,mul_assoc]
  unfold W
  rw [← exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [exp_le_exp]
  linarith only [sq_nonneg s]

def observation_loss (p : Parameters) (T : ℝ → ℝ) (r a v y : ℝ) :=
    harm (Packet.P p.source (Iic r) T (a+y)) (φ (a+v) (a+y)) *
      (a+v-Packet.H p.source (Iic r) T (a+y))^2

theorem loss_nonnegative (ht : T ∈ p.canonical) (r a v y : ℝ) :
    0 ≤ observation_loss p T r a v y :=
  mul_nonneg (sum_harm ((density_data ht r).2 (a+y)) (phi_pos _ _).le).1 (sq_nonneg _)

theorem tail_point (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (hv : v ∈ Icc (6.19:ℝ) 7.4)
    (hy : |y| ≤ 14+s) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : |y-v|=l+s) :
    observation_loss p T r a v y ≤ bell l * ((60+2*s)^2*exp (-(l*s))) := by
  have hb := (remaining_growth ht hk hp hr ha y).2
  have h1 := (sum_harm ((density_data ht r).2 (a+y)) (phi_pos (a+v) (a+y)).le).2
  have h2 := h1.trans (projected_decay hl hs he)
  have h3 : |a+v-Packet.H p.source (Iic r) T (a+y)| ≤ 60+2*s := by
    rw [abs_le]
    constructor <;> linarith [hv.1,hv.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  unfold observation_loss
  rw [← sq_abs,mul_comm _ (exp _),← mul_assoc]
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) h3 _) (sq_nonneg _)
    (mul_nonneg (phi_pos 0 _).le (exp_pos _).le)

end Wits.Gaussian.V14.Geo
end
end
