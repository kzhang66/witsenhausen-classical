/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.Main81Regular

public import Wits.BoxConclusions
public import Wits.SharpContact
public import Wits.V13FiniteLog


public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.P94Bare
public import WitsBenchmark.V14CP98SlabSound

/- Source module: Main81Secants -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y : ℝ}

/-- No jump is allowed strictly between the two evaluation points.
Either endpoint may itself be a jump. -/
theorem span_lt_eight (hc : ClosedCensus p S) (hx : -6.15 ≤ x) (hy : y ≤ 6.15)
    (hn : ∀ z ∈ Ioo x y, ¬ Irremovable p S z) : y-x < 8 := by
  obtain ⟨u,v,l,r,_,hv,hl,_,_,_,hL,hR,hw⟩ := hc
  have outside {z : ℝ} (hz : Irremovable p S z) : z ≤ x ∨ y ≤ z := by
    rcases le_or_gt z x with h|h
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun h' => hn z ⟨h,h'⟩ hz)
  rcases outside (window_cuts hL).2 with h₁|h₁
  · rcases outside (window_cuts hR).1 with h₂|h₂
    · linarith only [h₂,hy,hl.1]
    rcases hw with ⟨_,hs⟩|⟨q,_,ha,hb,hj,_⟩
    · linarith only [h₁,h₂,hs.2]
    have hi : Irremovable p S q := fun V he => (hj V he).1
    rcases outside hi with h|h
    · linarith only [h,h₂,hb.2]
    linarith only [h,h₁,ha.2]
  linarith only [h₁,hx,hv.2]

theorem trace_secant (ht : T ∈ p.canonical) (hxy : x < y)
    (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    0 < leftSignal T y - T x ∧ leftSignal T y - T x < 0.042*(y-x) := by
  let F := fun t => if t = y then leftSignal T y else T t
  have ey : F y = leftSignal T y := if_pos rfl
  have ex : F x = T x := if_neg hxy.ne
  have eq {z : ℝ} (hz : z < y) : T =ᶠ[𝓝 z] F := by
    filter_upwards [gt_mem_nhds hz] with t ht'
    exact (if_neg (show t ≠ y from (show t < y from ht').ne)).symm
  have hc : ContinuousOn F (Icc x y) := by
    intro z hz
    rcases hz.2.eq_or_lt with e|hlt
    · subst z
      have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
      have h : ContinuousWithinAt F (Iio y) y := by
        unfold ContinuousWithinAt
        rw [ey]
        apply (show Tendsto T (𝓝[<] y) (𝓝 (leftSignal T y)) from hm.tendsto_nhdsLT y).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht'
        exact (if_neg (show t ≠ y from (show t < y from ht').ne)).symm
      exact (continuousWithinAt_Iio_iff_Iic.mp h).mono (fun _ hh => hh.2)
    rcases hz.1.eq_or_lt with e|hgt
    · subst z
      have h : ContinuousWithinAt T (Ioi x) x := ht.2.2 x
      have h' : ContinuousWithinAt T (Icc x y) x :=
        (continuousWithinAt_Ioi_iff_Ici.mp h).mono (fun _ hh => hh.1)
      unfold ContinuousWithinAt at *
      rw [ex]
      exact h'.congr' ((eq hxy).filter_mono nhdsWithin_le_nhds)
    exact ((hg z ⟨hgt,hlt⟩).1.congr (eq hlt)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F (deriv T) hxy hc
    (fun z hz => (hg z hz).1.differentiableAt.hasDerivAt.congr_of_eventuallyEq (eq hz.2).symm)
  have hd := (hg z hz).2
  rw [he,ex,ey] at hd
  exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hd.1,
    (div_lt_iff₀ (sub_pos.mpr hxy)).mp hd.2⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main82Mean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y : ℝ}

/-- Mean of the signal on a branch under the conditional source law. -/
def arcMean (p : Parameters) (S : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z, S z ∂ProbabilityTheory.cond p.source (Ioo x y)

theorem strict_average {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ z ∂μ, f z < g z) :
    (∫ z, f z ∂μ) < ∫ z, g z ∂μ := by
  have hn : 0 ≤ᵐ[μ] g - f := by
    filter_upwards [h] with z hz using sub_nonneg.mpr hz.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg (h.mono fun _ hz => hz.le)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp
    (by simp only [Pi.sub_apply,integral_sub hg hf, he, sub_self])
  obtain ⟨z,hl,hr⟩ := (h.and hz).exists
  exact (sub_pos.mpr hl).ne' hr

theorem arc_strict (ht : T ∈ p.canonical) (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    ∀ z ∈ Ioo x y, T x < T z ∧ T z < leftSignal T y := by
  intro z hz
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hl := (trace_secant ht hz.1 (fun a ha => hg a ⟨ha.1,ha.2.trans hz.2⟩)).1
  have hr := (trace_secant ht hz.2 (fun a ha => hg a ⟨hz.1.trans ha.1,ha.2⟩)).1
  have hb : leftSignal T z ≤ T z := by
    apply csSup_le ((show (Iio z).Nonempty from nonempty_Iio).image T)
    rintro _ ⟨w,hw,rfl⟩
    exact hm (le_of_lt hw)
  exact ⟨(sub_pos.mp hl).trans_le hb,sub_pos.mp hr⟩

theorem arc_mean_inside (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hxy : x < y) (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    T x < arcMean p S x y ∧ arcMean p S x y < leftSignal T y := by
  have hp : p.source (Ioo x y) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact (not_le.mpr (sub_pos.mpr hxy)) h'
  let ν := ProbabilityTheory.cond p.source (Ioo x y)
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hp
  have eh : S =ᵐ[ν] T := he.filter_mono cond_absolutelyContinuous.ae_le
  have h : ∀ᵐ z ∂ν, T x < T z ∧ T z < leftSignal T y := by
    filter_upwards [ae_cond_mem (μ:=p.source) (measurableSet_Ioo (a:=x) (b:=y))] with z hz
    exact arc_strict ht hg z hz
  have hi : Integrable T ν := by
    apply (integrable_const (μ:=ν) (|T x| + |leftSignal T y|)).mono' ht.1.sig.aestronglyMeasurable
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (T x),abs_nonneg (leftSignal T y),hz.1],
      by linarith [le_abs_self (leftSignal T y),abs_nonneg (T x),hz.2]⟩
  have h₁ := strict_average (integrable_const (T x)) hi (h.mono fun _ hz => hz.1)
  have h₂ := strict_average hi (integrable_const (leftSignal T y)) (h.mono fun _ hz => hz.2)
  change T x < (∫ z, S z ∂ν) ∧ (∫ z, S z ∂ν) < leftSignal T y
  rw [integral_congr_ae eh]
  simpa only [integral_const,probReal_univ,one_smul] using And.intro h₁ h₂

end Wits.Gaussian.V14.Staircase.Central77
end
end
