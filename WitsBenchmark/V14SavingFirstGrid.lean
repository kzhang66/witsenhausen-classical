/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingRows
public import WitsBenchmark.PracBridge_M


/- Source module: V14SavingODE -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open scoped Real

theorem sine_range (hd : 0 < d) (hd' : d ≤ 1.94) : 0 < sin (freq*d) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos freq_pos hd)
  linarith only [reach_eq,mul_lt_mul_of_pos_left
    (show d < 2*reach by linarith only [reach_bounds.1,hd']) freq_pos]

theorem half : (0.971:ℝ) < π/(2*freq) ∧ (1.94:ℝ) < π/freq := by
  have hf := freq_pos
  have hh := (lt_div_iff₀ hf).mp (show 0.971 < π/2/freq from reach_bounds.1)
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith only [hh]),
    (lt_div_iff₀ hf).mpr (by linarith only [hh,hf])⟩

theorem shifted (hf : Forced f) (x : ℝ) (he : e^2=1) (hd : 0 ≤ d) (hu : d ≤ 1.94) :
    freq*(f x-0.35)*cos (freq*d)+e*deriv f x*sin (freq*d) ≤ freq*(f (x+e*d)-0.35) := by
  have h := (hf.turn x he).long_sine hd (by linarith only [reach_bounds.1,hu])
  simp only [path_deriv hf.diff,path,mul_zero,add_zero] at h
  linarith only [h]

def first (V D e : ℝ) :=
  (0.35-V)*(1-cos (freq*e))+0.08*D*(e-sin (freq*e)/freq)+0.04*e^2

theorem first_price (hf : Forced f) (ho : Wits.Opt 0.04 f r u)
    (he : 0 ≤ e) (he' : e ≤ 1.94) :
    first (f u) (u-r) e ≤ C f r u e := by
  have hp := shifted hf u (by norm_num : (1:ℝ)^2=1) he he'
  rw [one_mul,one_mul] at hp
  have hh := Wits.stationary ho (hf.diff _).hasDerivAt
  apply le_of_mul_le_mul_left _ freq_pos
  unfold first C
  have hj : freq*(sin (freq*e)/freq) = sin (freq*e) := by field_simp [freq_pos.ne']
  linarith only [hp,congrArg (fun x => x*sin (freq*e)) hh,
    congrArg (fun x => (u-r)*x) hj]

theorem cosine_distance (hf : Forced f) (hb : deriv f b = 0)
    (hx : |x-b| ≤ 1.94) :
    0.35-(0.35-f b)*cos (freq*|x-b|) ≤ f x := by
  suffices ∃ v : ℝ, v^2=1 ∧ x=b+v*|x-b| by
    obtain ⟨v,hv,he⟩ := this
    have hh := shifted hf b hv (abs_nonneg _) hx
    rw [hb,←he] at hh
    apply le_of_mul_le_mul_left _ freq_pos
    linarith only [hh]
  rcases le_total b x with h|h
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg (sub_nonneg.mpr h)];ring⟩
  exact ⟨-1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring⟩

theorem cos_monotone (ha : 0 ≤ a) (hb : b ≤ 1.94) (hab : a ≤ b) :
    cos (freq*b) ≤ cos (freq*a) := by
  have h := mul_le_mul_of_nonneg_left hab freq_pos.le
  have hp : freq*b ≤ π := by
    linarith only [mul_le_mul_of_nonneg_left hb freq_pos.le,
      (lt_div_iff₀ freq_pos).mp half.2]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg freq_pos.le ha) hp h

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingFirstGrid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem sine_discrepancy : Monotone (fun e => e-sin (freq*e)/freq) := by
  apply monotone_of_hasDerivAt_nonneg (f':=fun e => 1-cos (freq*e))
  · intro e
    have he := (((hasDerivAt_id' e).const_mul freq).sin.div_const freq)
    simpa only [mul_one,mul_div_cancel_right₀ _ freq_pos.ne'] using (hasDerivAt_id' e).fun_sub he
  exact fun x => sub_nonneg.mpr (Real.cos_le_one _)

def firstGrid (v d a b : ℝ) :=
  (0.35-v)*(1-cos (freq*(if v ≤ 0.35 then a else b)))+
    0.08*d*(a-sin (freq*a)/freq)+0.04*a^2

theorem first_grid (hV : V ≤ v) (hd : 0 ≤ d) (hD : d ≤ D)
    (ha : 0 ≤ a) (he : a ≤ e) (he' : e ≤ b) (hb : b ≤ 1.94) :
    firstGrid v d a b ≤ first V D e := by
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hV 0.35)
    (sub_nonneg.mpr (Real.cos_le_one (freq*e)))
  have h₂ : 0 ≤ a-sin (freq*a)/freq := by simpa using sine_discrepancy ha
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 0.08))
    (sine_discrepancy he) h₂ (by have := hd.trans hD; positivity)
  unfold firstGrid first
  apply add_le_add _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha he 2) (by norm_num))
  apply add_le_add _ h₃
  apply le_trans _ h₁
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cos_monotone ha (he'.trans hb) he) _)
      (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left (cos_monotone (ha.trans he) hb he') _)
    (sub_nonpos.mpr (le_of_not_ge h))

theorem lower_grid (hf : Forced f) (ho : Wits.Opt 0.04 f r u)
    (hV : f u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r)
    (ha : 0 ≤ a) (he : a ≤ e) (he' : e ≤ b) (hb : b ≤ 1.94) :
    max 0 (firstGrid v d a b) ≤ C f r u e :=
  max_le (C_sign ho e) ((first_grid hV hd hD ha he he' hb).trans
    (first_price hf ho (ha.trans he) (he'.trans hb)))

end Wits.Gaussian.V14.Saving
end
end
