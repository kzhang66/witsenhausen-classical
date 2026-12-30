/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.BoxMoment
import WitsBenchmark.V14Names



/- Source module: V14Inline1136Moment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inline1136
open Parameters TableBound
set_option maxHeartbeats 1450000

theorem tail_vanish (n : ℕ) :
    Tendsto (fun z : ℝ => z^n*bell z) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul unitFactor
  rw [mul_zero] at ht
  have hp : 0 < unitFactor := by unfold unitFactor;positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    rw [bell_eq,Quad.shape];positivity
  filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
  rw [bell_eq,mul_left_comm]
  have he : -(z^2/2) ≤ -z := by nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (pow_nonneg (by linarith) _)) hp.le

theorem tail_eq (n : ℕ) (c : ℝ) :
    (∫ z in Ici c, z^n ∂noise) = ∫ z in Ioi c, z^n*bell z := by
  rw [← integral_indicator measurableSet_Ici,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ici c <;> simp [hz,bell,mul_comm]

theorem moment_rec (n : ℕ) (c : ℝ) :
    (∫ z in Ici c, z^(n+2) ∂noise) =
      c^(n+1)*bell c+((n:ℝ)+1)*(∫ z in Ici c, z^n ∂noise) := by
  have hv (z : ℝ) : HasDerivAt bell (-z * bell z) z := by
    have he : bell = (fun x => unitFactor * W x 0) := funext (normalize 0)
    rw [he]
    convert (WD z 0).const_mul unitFactor using 1
    ring
  have hu (z : ℝ) : HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*z^n) z := by
    simpa using (hasDerivAt_id' z).fun_pow (n+1)
  have hd (z : ℝ) : HasDerivAt (fun x => x^(n+1)*bell x)
      (((n:ℝ)+1)*(z^n*bell z)-z^(n+2)*bell z) z := by
    convert (hu z).mul (hv z) using 1
    ring
  have h₁ : Integrable (fun z : ℝ => (n+1:ℝ)*(z^n*bell z)) :=
    (Transfer.normal_int n).const_mul _
  have h₂ : Integrable (fun z : ℝ => z^(n+2)*bell z) := Transfer.normal_int _
  have h₃ : Integrable (fun z : ℝ => (n+1:ℝ)*(z^n*bell z)-z^(n+2)*bell z) := h₁.sub h₂
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun z _ => hd z)
    h₃.integrableOn (tail_vanish _)
  rw [integral_sub h₁.integrableOn h₂.integrableOn,integral_const_mul] at he
  rw [tail_eq,tail_eq]
  linarith

end Wits.Gaussian.V14.Inline1136
end
end

/- Source module: V14InlineTransferMills -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open TableBound

def rem (n : ℕ) (c : ℝ) := ∫ x in Ioi c, bell x / x^n

theorem rem₀ (c : ℝ) : rem 0 c = TableBound.Q c := by
  have hh := Inline1136.tail_eq 0 c
  simpa [rem,TableBound.Q] using hh.symm

theorem rem_nn (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ rem n c := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  have hp := hc.trans hx
  exact div_nonneg (gaussianPDFReal_nonneg ..) (by positivity)

theorem rem_int (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x => bell x / x^n) (Ioi c) := by
  have hi : Integrable bell := integrable_gaussianPDFReal _ _
  apply (hi.div_const (c^n)).integrableOn.mono'
  · apply Measurable.aestronglyMeasurable
    unfold bell gaussianPDFReal
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := hc.trans hx
  have hn : 0 ≤ bell x := gaussianPDFReal_nonneg ..
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ hc.le hx.le n)

theorem rem_step (n : ℕ) {c : ℝ} (hc : 0 < c) :
    rem n c = bell c/c^(n+1) - ((n:ℝ)+1)*rem (n+2) c := by
  have hv (z : ℝ) : HasDerivAt bell (-z * bell z) z := by
    have he : bell = (fun x => unitFactor * W x 0) := funext (normalize 0)
    rw [he]
    convert (WD z 0).const_mul unitFactor using 1
    ring
  have hu (z : ℝ) : HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*z^n) z := by
    exact HasDerivAt.congr_deriv ((hasDerivAt_id' z).pow (n+1)) (by simp [])
  have hd (z : ℝ) (hz : z ∈ Ici c) : HasDerivAt (fun x => bell x/x^(n+1))
      (-(bell z/z^n)-((n:ℝ)+1)*(bell z/z^(n+2))) z := by
    have hp := hc.trans_le hz
    convert (hv z).div (hu z) (by positivity) using 1
    rw [pow_succ z n,pow_succ z (n+1),pow_succ z n]
    (simp only [div_pow,mul_pow]; field_simp)
  have h₁ : IntegrableOn (fun z => -(bell z/z^n)) (Ioi c) := (rem_int n hc).neg
  have h₂ := (rem_int (n+2) hc).const_mul ((n:ℝ)+1)
  have hb : Tendsto bell atTop (𝓝 0) := by simpa using Inline1136.tail_vanish 0
  have ht : Tendsto (fun x => bell x/x^(n+1)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using hb.mul ((tendsto_pow_atTop (by omega : n+1 ≠ 0)).inv_tendsto_atTop)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=c) hd (h₁.sub h₂) ht
  rw [integral_sub h₁ h₂,integral_neg,integral_const_mul] at he
  unfold rem
  linarith only [he]

end Wits.Gaussian.V14.InlineTransfer
end
end
