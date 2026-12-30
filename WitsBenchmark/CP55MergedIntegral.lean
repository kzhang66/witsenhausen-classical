/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP55LaterCommon


/- Source module: CP55MergedStages -/
@[expose] public section

-- V14AdjacentIBP.lean
section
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

theorem Blend.growth (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a) (z : ℝ) :
    |post μ z| ≤ 2*|z|+12 ∧ 0 ≤ deriv (post μ) z ∧ deriv (post μ) z ≤ (|z|+12)^2 := by
  have hh := strip_loss hs hw ha (h.major z).1
  rw [projection μ z z] at hh
  have hz := Zpos μ z
  have hl : (post μ z-z)^2 ≤ (|z|+12)^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hh,loss_nonneg μ z (post μ z)]
  have ht : |post μ z-z| ≤ |z|+12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs]
  rw [(posterior_variance μ z).deriv]
  refine ⟨?_,div_nonneg (loss_nonneg _ _ _) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  · linarith only [ht,
      show |post μ z| ≤ |post μ z-z|+|z| from by simpa using abs_add_le (post μ z-z) z]
  linarith only [hh,mul_nonneg (sq_nonneg (z-post μ z)) hz.le]


theorem Blend.tail_zero (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a) :
    Avg (edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable hs.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (hs.var_bounds _).1]
    exact (hs.var_bounds _).2.2
  have h3 : Nice (post μ) := (((nice_const 2).mul nice_id.abs).add (nice_const 12)).le
    (post_cont μ).measurable (fun z => (h.growth hs hw ha z).1)
  have h4 : Nice (deriv (post μ)) := by
    apply (nice_id.abs.add (nice_const 12)).sq.le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.growth hs hw ha _).2.1]
    exact (h.growth hs hw ha _).2.2
  exact avg_edge (C_nice.mul (h3.sub h1))
    ((nice_id.mul (h3.sub h1)).add (C_nice.mul (h4.sub h2)))
    (tail_deriv (fun z => (posterior_variance ν z).differentiableAt)
      (fun z => (posterior_variance μ z).differentiableAt))
    (by norm_num [tail,C]) (by norm_num [tail,C])


def reduced (μ ν : Measure ℝ) (z : ℝ) :=
  change 0 z (post ν z) (post μ z-post ν z) +
    edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν)) z

theorem Blend.avg_reduced (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (ha : exp (-40) ≤ a) :
    Avg (reduced μ ν) (deriv (deriv (R (post μ))) 0/2 - deriv (deriv (R (post ν))) 0/2) := by
  have hi := avg_change (post_cont μ) (show (0:ℝ) ≤ 12 by norm_num)
    (fun z => (h.growth hs hw ha z).1) (post_cont ν) (show 0 ≤ 2*w by linarith [hs.pos])
    (fun z => (hs.abs_mean z).trans (le_add_of_nonneg_left (by positivity))) 0
  simp only [zero_add] at hi
  exact (hi.plus (h.tail_zero hs hw ha)).congr (fun _ => rfl) (add_zero _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_meas (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable (reduced μ ν) := by
  have h1 := (post_cont μ).measurable
  have h2 := (post_cont ν).measurable
  have h3 := measurable_deriv (post μ)
  have h4 := measurable_deriv (post ν)
  have h5 : Measurable (fluxD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) := by
    unfold fluxD tail tailRate C
    fun_prop
  have h6 : Measurable (fun z => change 0 z (post ν z) (post μ z-post ν z)) := by
    unfold change
    fun_prop
  exact h6.add (h5.sub (h5.indicator measurableSet_Ioo))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentRestore.lean
section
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

def sideCost (w D e G : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  if z < 1 then (2*z+2*|C z| *(2*w))*(f z+f (-z))+|C z| *(f z^2+f (-z)^2)
  else amount w D e G z (f z)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_formula (hz : 0 ≤ z) :
    reduced μ ν z =
      C z*((post μ z-post ν z)^2+2*post ν z*(post μ z-post ν z))-2*z*(post μ z-post ν z)+
      (if z<1 then 0 else z*(post μ z-post ν z)+C z*(deriv (post μ) z-deriv (post ν) z)-
      z*C z*(post μ z-post ν z)) := by
  rw [reduced,change,sub_zero]
  by_cases h : z < 1
  · rw [edge_inside (by rwa [abs_of_nonneg hz]),if_pos h]; rfl
  rw [edge_outside (by rw [abs_of_nonneg hz];exact le_of_not_gt h),if_neg h,tailRate,tail,C]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_reverse (hz : 0 ≤ z) :
    reduced μ ν (-z) =
      C z*((-(post μ (-z)-post ν (-z)))^2+2*(-post ν (-z))*(-(post μ (-z)-post ν (-z))))-
        2*z*(-(post μ (-z)-post ν (-z)))+
      (if z<1 then 0 else z*(-(post μ (-z)-post ν (-z)))+
        C z*(deriv (post μ) (-z)-deriv (post ν) (-z))-
        z*C z*(-(post μ (-z)-post ν (-z)))) := by
  rw [reduced,change,sub_zero]
  by_cases h : z < 1
  · rw [edge_inside (by rwa [abs_neg,abs_of_nonneg hz]),if_pos h,C]
    ring
  rw [edge_outside (by rw [abs_neg,abs_of_nonneg hz];exact le_of_not_gt h),if_neg h,tailRate,tail]
  unfold C
  ring

theorem Blend.pair (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hD₁ : 4.2 ≤ D₁) (hD₂ : 4.2 ≤ D₂) (hG₁ : 4.2 ≤ G₁) (hG₂ : 4.2 ≤ G₂)
    (hb : b ≤ 1) (hm : (∫ x, x ∂ν) ≤ e)
    (hP : ∀ y, pull μ ν ρ m 1 y ≤ f y) (hQ : ∀ y, pull μ ν ξ n (-1) (-y) ≤ g y)
    (hz : 0 ≤ z) :
    -(sideCost w D₁ b G₁ f z+sideCost w D₂ e G₂ g z) ≤ reduced μ ν (-z)+reduced μ ν z := by
  have h₁ := oriented_cost hs.pos hw (hf.pull_nn h.pos z) (hr.pull_nn h.neg z) (h.delta z)
    hz (hs.abs_mean z) (fun _ => (hs.mean z).1) (hP z)
    (show pull μ ν ξ n (-1) z ≤ g (-z) by simpa using hQ (-z)) hD₂ hG₂ (h.variance hs hf hr z)
  have he : -(post μ (-z)-post ν (-z)) = pull μ ν ξ n (-1) (-z)-pull μ ν ρ m 1 (-z) := by
    rw [h.delta,neg_sub]
  have h₂ := oriented_cost (r:=deriv (post μ) (-z)-deriv (post ν) (-z)) (D₁:=D₂) (G₁:=G₂) hs.pos hw (hr.pull_nn h.neg (-z))
    (hf.pull_nn h.pos (-z)) he hz (show |-post ν (-z)| ≤ 2*w by
      rw [abs_neg]; exact hs.abs_mean _) (show 1 ≤ z → -e ≤ -post ν (-z) from
      fun hh => neg_le_neg ((hs.reverse (by linarith)).trans hm)) (hQ z) (hP (-z))
    hD₁ hG₁ (by linarith only [h.variance hs hf hr (-z)])
  rw [reduced_formula hz,reduced_reverse hz]
  unfold sideCost
  by_cases hh : z < 1
  · simp only [if_pos hh,fee] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  simp only [if_neg hh] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentLower.lean
section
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

theorem side_integrable (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2*|z|+14) (w D e G : ℝ) :
    IntegrableOn (sideCost w D e G f) (Ioi 0) noise := by
  have h₁ := ((nice_const 2).mul nice_id.abs).add (nice_const 14)
  have h₂ := h₁.le hf hb
  have h₃ : Nice (fun z => f (-z)) := h₁.le (hf.comp measurable_neg)
    (fun z => by simpa using hb (-z))
  have hk := nice_const (D-e-w^2/G)
  have h₄ : Nice (sideCost w D e G f) :=
    Nice.cases (s:=fun z => z < 1) measurableSet_Iio
      ((((nice_const 2).mul nice_id).add (((nice_const 2).mul C_nice.abs).mul
        (nice_const (2*w)))).mul (h₂.add h₃) |>.add (C_nice.abs.mul (h₂.sq.add h₃.sq)))
      ((nice_id.sub (C_nice.mul (hk.sub nice_id))).positive.mul h₂)
  exact h₄.int.integrableOn

theorem Blend.restoration (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (ha : exp (-40) ≤ a)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hD₁ : 4.2 ≤ D₁) (hD₂ : 4.2 ≤ D₂) (hG₁ : 4.2 ≤ G₁) (hG₂ : 4.2 ≤ G₂)
    (hb : b ≤ 1) (hm : (∫ x, x ∂ν) ≤ e)
    (hP : ∀ y, pull μ ν ρ m 1 y ≤ f y) (hQ : ∀ y, pull μ ν ξ n (-1) (-y) ≤ g y)
    (hF : Measurable f) (hB : ∀ z, |f z| ≤ 2*|z|+14)
    (hR : Measurable g) (hA : ∀ z, |g z| ≤ 2*|z|+14) :
    1-(2+2*w*max (2*w-b) b)*(∫ z, deriv (post ν) z ∂noise) -
      ((∫ z in Ioi 0, sideCost w D₁ b G₁ f z ∂noise)+
       (∫ z in Ioi 0, sideCost w D₂ e G₂ g z ∂noise)) ≤
      deriv (deriv (R (post μ))) 0/2 := by
  have h₁ := h.avg_reduced hs hw ha
  have h₂ := reflection (reduced_meas μ ν) h₁.1
  have h₃ := side_integrable hF hB w D₁ b G₁
  have h₄ := side_integrable hR hA w D₂ e G₂
  have h₅ : -(∫ z in Ioi 0, sideCost w D₁ b G₁ f z+sideCost w D₂ e G₂ g z ∂noise) ≤
      ∫ z, reduced μ ν z ∂noise := by
    rw [h₂.2,← integral_add h₂.1.integrableOn h₁.1.integrableOn,← integral_neg]
    apply integral_mono_ae (h₃.add h₄).neg (h₂.1.integrableOn.add h₁.1.integrableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
      h.pair hs hw hf hr hD₁ hD₂ hG₁ hG₂ hb hm hP hQ (le_of_lt hz)
  rw [h₁.2,integral_add h₃ h₄] at h₅
  have h₆ := hs.curve_lower (x:=0) ⟨neg_nonpos.mpr hs.back,sub_nonneg.mpr hs.front⟩
  simp only [sub_zero,add_zero,zero_add] at h₆
  linarith only [h₅,h₆]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14StableMixture.lean
section

/-! E.16. Translate by the tested signal rather than an imposed
incoming endpoint. This keeps both outer gaps in the physical
source coordinates before making any improved slope estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 7000000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r : ℝ} {A : Set ℝ}

def law (p : Parameters) (T : ℝ → ℝ) (u : ℝ) := p.source.map (fun w => T w-u)
def part (p : Parameters) (T : ℝ → ℝ) (u : ℝ) (A : Set ℝ) :=
  (ProbabilityTheory.cond p.source A).map (fun w => T w-u)

theorem part_probability (ht : T ∈ p.canonical) (h : p.source A ≠ 0) (u : ℝ) :
    IsProbabilityMeasure (part p T u A) := by
  letI := cond_isProbabilityMeasure h
  exact (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance

theorem part_rescale (T : ℝ → ℝ) (u : ℝ) (h : p.source A ≠ 0) (hm : Measurable T) :
    ENNReal.ofReal (p.source.real A) • part p T u A =
      (p.source.restrict A).map (fun w => T w-u) := by
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),part,ProbabilityTheory.cond,
    Measure.map_smul _ (show AEMeasurable (fun w => T w-u) _ from (hm.sub measurable_const).aemeasurable),smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem part_middle (p : Parameters) (h : ℓ < r) : p.source (Ioc ℓ r) ≠ 0 := by
  intro he
  have hh := interval_mass_pos p h
  rw [Measure.real,he,ENNReal.toReal_zero] at hh
  exact lt_irrefl _ hh

theorem part_right (p : Parameters) (r : ℝ) : p.source (Ioi r) ≠ 0 := by
  simpa only [compl_Iic] using (Saving.split_mass p r).2

theorem part_blend (ht : T ∈ p.canonical) (h : ℓ < r) (u : ℝ) :
    Blend (law p T u) (part p T u (Ioc ℓ r)) (part p T u (Ioi r))
      (part p T u (Iic ℓ)) (p.source.real (Ioc ℓ r))
      (p.source.real (Ioi r)) (p.source.real (Iic ℓ)) := by
  have hs : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  refine ⟨interval_mass_pos p h,measureReal_nonneg,measureReal_nonneg,?_⟩
  rw [part_rescale T u (part_middle p h) ht.1.sig,part_rescale T u (part_right p r) ht.1.sig,
    part_rescale T u (Saving.split_mass p ℓ).1 ht.1.sig,
    ←Measure.map_add _ _ hs,←Measure.map_add _ _ hs,
    ←Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi h.le,←compl_Ioi,Measure.restrict_add_restrict_compl measurableSet_Ioi]
  rfl

theorem law_post (ht : T ∈ p.canonical) (u : ℝ) :
    post (law p T u) = fun z => p.fit T (u+z)-u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  funext z
  have h := translate_receiver (p.source.map T) u z
  rw [Measure.map_map (show Measurable (fun v => v-u) by fun_prop) ht.1.sig] at h
  exact h

theorem law_half (ht : T ∈ p.canonical) (u : ℝ) :
    deriv (deriv (R (post (law p T u)))) 0 = deriv (deriv (R (p.fit T))) u := by
  have he : R (post (law p T u)) = fun x => R (p.fit T) (u+x) := by
    rw [law_post ht]
    funext x
    unfold R
    apply integral_congr_ae
    filter_upwards with z
    rw [←add_assoc,show x-(p.fit T (u+x+z)-u)=u+x-p.fit T (u+x+z) by ring]
  have hd : deriv (R (post (law p T u))) = centeredGrad (p.fit T) u := by
    rw [he]
    funext x
    simpa only [mul_one,centeredGrad,Function.comp_def] using
      (((Local.Low.actual ht).diff (u+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add u)).deriv
  rw [hd,(grad_deriv ht u 0).deriv,add_zero]

def halfWidth (T : ℝ → ℝ) (ℓ r : ℝ) := (leftSignal T r-T ℓ)/2

theorem strip_at (ht : T ∈ p.canonical) (hw : T ℓ < leftSignal T r)
    (hu : u ∈ Icc (T ℓ) (leftSignal T r)) :
    Strip (part p T u (Ioc ℓ r)) (halfWidth T ℓ r) (u-T ℓ) := by
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hs : Measurable (fun w => T w-u) := ht.1.sig.sub measurable_const
  refine ⟨half_pos (sub_pos.mpr hw),sub_nonneg.mpr hu.1,
    by unfold halfWidth; linarith only [hu.2],?_⟩
  apply (ae_map_iff hs.aemeasurable measurableSet_Icc).mpr
  have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [ae_cond_mem measurableSet_Ioc,he.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he'
  have h₁ := hm (le_of_lt hx.1)
  have h₂ : T x ≤ leftSignal T r := le_csSup (hm.map_bddAbove bddAbove_Iio)
    (mem_image_of_mem T (lt_of_le_of_ne hx.2 he'))
  unfold halfWidth
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem outer_parts (ht : T ∈ p.canonical) (hw : T ℓ < leftSignal T r)
    (hu : u ∈ Icc (T ℓ) (leftSignal T r))
    (hl : 4.2 < T ℓ-leftSignal T ℓ) (hr : 4.2 < T r-leftSignal T r)
    (h : ℓ < r) :
    Separated (part p T u (Ioi r)) (part p T u (Ioc ℓ r)) 1 (T r-u) 4.2 ∧
    Separated (part p T u (Iic ℓ)) (part p T u (Ioc ℓ r)) (-1) (u-leftSignal T ℓ) 4.2 := by
  letI := part_probability ht (part_middle p h) u
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hs : Measurable (fun w => T w-u) := ht.1.sig.sub measurable_const
  have hb := strip_at ht hw hu
  constructor
  · refine hb.right_gap (by norm_num) ?_
    apply (ae_map_iff hs.aemeasurable (measurableSet_Ici.inter measurableSet_Ici)).mpr
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    have h₁ := hm (le_of_lt hx)
    change T r-u ≤ T x-u ∧ 4.2+(2*halfWidth T ℓ r-(u-T ℓ)) ≤ T x-u
    unfold halfWidth
    exact ⟨by linarith only [h₁],by linarith only [h₁,hr]⟩
  refine hb.left_gap (by norm_num) ?_
  apply (ae_map_iff hs.aemeasurable (measurableSet_Iic.inter measurableSet_Iic)).mpr
  have he : ∀ᵐ x ∂p.source, x ≠ ℓ := by simp [ae_iff]
  filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he'
  have h₂ : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
    (mem_image_of_mem T (lt_of_le_of_ne hx he'))
  change T x-u ≤ -(u-leftSignal T ℓ) ∧ T x-u ≤ -4.2-(u-T ℓ)
  exact ⟨by linarith only [h₂],by linarith only [h₂,hl]⟩

theorem branch_data (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    ℓ < a+q ∧ T ℓ < leftSignal T (a+q) ∧ 2 * halfWidth T ℓ (a+q) ≤ 2 ∧
    Real.exp (-40) ≤ p.source.real (Ioc ℓ (a+q)) := by
  have hq : 0 ≤ q := by linarith only [hs.advance.1]
  have hl := (limits a).1.trans hi.length.1
  have h := hs.reached.slab q ⟨hq,le_rfl⟩
  simp [sideValue] at h
  have hm := (mass_ranges hp (L:=a-ℓ) (q:=q) ⟨by linarith only [hi.first],ha⟩
    (by linarith only [hl]) hq).1
  rw [sub_sub_cancel] at hm
  exact ⟨by linarith only [hl,hq],by linarith only [h.2.1,hi.offset.1],
    by unfold halfWidth; linarith only [h.2.2.1,hi.offset.2],hm.le⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StablePrices.lean
section

/-! Lower curvature from the three conditional laws, with both
exterior contributions retained at the actual tested signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9500000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r : ℝ} {A : Set ℝ}

theorem pull_measurable (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (m e : ℝ) :
    Measurable (pull μ ν ρ m e) := by
  have h₁ : Continuous (Z μ) := continuous_iff_continuousAt.mpr fun y => (Zderiv μ y).continuousAt
  have h₂ : Continuous (Z ρ) := continuous_iff_continuousAt.mpr fun y => (Zderiv ρ y).continuousAt
  have h₃ : Continuous (Wits.Gaussian.M ρ) :=
    continuous_iff_continuousAt.mpr fun y => (Mderiv ρ y).continuousAt
  exact (measurable_const.mul (measurable_const.mul
    (h₃.measurable.sub ((post_cont ν).measurable.mul h₂.measurable)))).div h₁.measurable

def price (p : Parameters) (T : ℝ → ℝ) (ℓ r u : ℝ) :=
  let w := halfWidth T ℓ r
  let h := u-T ℓ
  let ν := part p T u (Ioc ℓ r)
  let μ := law p T u
  let f := pull μ ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1
  let g := pull μ ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1)
  1-(2+2*w*max (2*w-h) h)*(∫ z, deriv (post ν) z ∂noise) -
    ((∫ z in Ioi 0, sideCost w (T r-u) h 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost w (u-leftSignal T ℓ) (∫ x, x ∂ν) 4.2 (fun y => g (-y)) z ∂noise))

theorem price_floor (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hx : u-a ≤ 0.45) :
    price p T ℓ (a+q) u ≤ deriv (deriv (R (p.fit T))) u / 2 := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  let r := a+q
  let μ := law p T u
  let ν := part p T u (Ioc ℓ r)
  let ρ := part p T u (Ioi r)
  let ξ := part p T u (Iic ℓ)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ν := part_probability ht (part_middle p hl) u
  letI : IsProbabilityMeasure ρ := part_probability ht (part_right p r) u
  letI : IsProbabilityMeasure ξ := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have h₁ : 4.2 ≤ T r-u := by unfold r; linarith only [hu.2,hs.incoming.jump]
  have h₂ : 4.2 ≤ u-leftSignal T ℓ := by linarith only [hu.1,hi.jump]
  have h₃ : u-T ℓ ≤ 1 := by linarith only [hx,hi.offset.2]
  rw [←law_half ht u]
  refine hb.restoration hs' hw' hm hf hg h₁ h₂ le_rfl le_rfl h₃ le_rfl
    (fun _ => le_rfl) (fun _ => le_rfl) (pull_measurable μ ν ρ _ _) ?_
    ((pull_measurable μ ν ξ _ _).comp measurable_neg) ?_
  · intro z
    obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
    rw [abs_of_nonneg (hf.pull_nn hb.pos z)]
    exact tall_pull hs' hw' hm hZ hb.pos hL hP hf.unit
  intro z
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  change |pull μ ν ξ (p.source.real (Iic ℓ)) (-1) (-z)| ≤ _
  rw [abs_of_nonneg (hg.pull_nn hb.neg (-z))]
  simpa only [abs_neg] using tall_pull hs' hw' hm hZ hb.neg hL hP hg.unit

theorem centered_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : x ∈ Icc (T ℓ-a) (leftSignal T (a+q)-a)) (hx : x ≤ 0.45) :
    price p T ℓ (a+q) (a+x) ≤ deriv (centeredGrad (p.fit T) a) x / 2 := by
  rw [(grad_deriv ht _ _).deriv]
  exact price_floor ht hp ha hi hs ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    (by linarith only [hx])

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableStage.lean
section

/-! The outward cut uses an additive lower sum. Each later row
requires comparisons only on the realized signal interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Trace Saving.Near
set_option maxHeartbeats 7500000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L s θ w W t : ℝ}

def knots (p : Parameters) (T : ℝ → ℝ) (ℓ r x y m : ℝ) :=
  ∀ u ∈ peaks (R (p.fit T)) x y, m < price p T ℓ r u

theorem price_min (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hl : T ℓ ≤ x) (hr : y ≤ leftSignal T (a+q)) (hx : y-a ≤ 0.45)
    (h : knots p T ℓ (a+q) x y m) (hu : u ∈ Icc x y) :
    m < deriv (deriv (R (p.fit T))) u / 2 := by
  apply min_test ht _ hu
  intro z hz
  exact (h z hz).trans_le (price_floor ht hp ha hi hs ⟨hl.trans hz.1.1,hz.1.2.trans hr⟩
    (by linarith only [hx,hz.1.2]))

inductive Costs (p : Parameters) (T : ℝ → ℝ) (ℓ r : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y) (bound : knots p T ℓ r x y m) : Costs p T ℓ r x y (m*(y-x))
  | add {x y z v w : ℝ} (left : Costs p T ℓ r x y v) (right : Costs p T ℓ r y z w) :
      Costs p T ℓ r x z (v+w)

theorem Costs.order (h : Costs p T ℓ r x y v) : x < y := by
  induction h with
  | one h _ => exact h
  | add _ _ hl hr => exact hl.trans hr

theorem Costs.derivative (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Costs p T ℓ (a+q) x y v)
    (hl : T ℓ ≤ x) (hr : y ≤ leftSignal T (a+q)) (hx : y-a ≤ 0.45) :
    2*v < deriv (R (p.fit T)) y - deriv (R (p.fit T)) x := by
  induction h with
  | @one x y m hxy h =>
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
      (Local.Low.actual ht).diff₂.continuous.continuousOn
      (fun z _ => ((Local.Low.actual ht).diff₂ z).hasDerivAt)
    have ht' := price_min ht hp ha hi hs hl hr hx h (Ioo_subset_Icc_self hz)
    have hd : 0 < y-x := sub_pos.mpr hxy
    rw [he] at ht'
    have hf := (lt_div_iff₀ hd).mp (show
      2*m < (deriv (R (p.fit T)) y-deriv (R (p.fit T)) x)/(y-x) by linarith only [ht'])
    linarith only [hf]
  | add h₁ h₂ ih jh =>
    have hh₁ := ih hl (h₂.order.le.trans hr) (by linarith only [h₂.order,hx])
    have hh₂ := jh (hl.trans h₁.order.le) hr hx
    linarith only [hh₁,hh₂]

def stage (p : Parameters) (T : ℝ → ℝ) (ℓ a q w W s θ m : ℝ) :=
  Slopes (centeredArc T a q) (min s (boundSlope a)) θ w W (a-ℓ) q →
    knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m

structure Stages (p : Parameters) (T : ℝ → ℝ) (ℓ a q : ℝ) : Prop where
  start : a+0.45 ≤ leftSignal T (a+q) →
    ∃ v, Costs p T ℓ (a+q) a (a+0.45) v ∧ 0.4934*0.45 ≤ v
  one : stage p T ℓ a q 0.46 0.45 0.093 0.20 0.4830
  two : stage p T ℓ a q 0.46 0.45 0.080 0.080 0.6157
  three : stage p T ℓ a q 0.38 0.36 0.062 0.062 0.8090
  four : stage p T ℓ a q 0.305 0.29 0.050 0.050 0.8916
  five : stage p T ℓ a q 0.275 0.26 0.045 0.045 0.9139
  six : stage p T ℓ a q 0.265 0.25 0.043 0.043 0.92068

theorem first_cut (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    Slopes (centeredArc T a q) (min 0.093 (boundSlope a)) 0.20 0.46 0.45 (a-ℓ) q := by
  apply (input_bound ht hk hi hs.reached).cut (centered_row ht hk hi hs.reached)
    hs.reached.upper
  intro hh
  rw [centeredArc,arc,if_pos rfl] at hh
  have hr : a+0.45 ≤ leftSignal T (a+q) := by linarith only [hh]
  obtain ⟨v,hv,hv'⟩ := h.start hr
  have hh' := hv.derivative ht hp ha hi hs (by linarith only [hi.offset.1]) hr (by linarith)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2*0.45),centeredGrad,centeredGrad,add_zero]
  linarith only [hh',hv']

theorem row_at (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q)
    (hv : knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m)
    (hx : x ∈ Icc (-(a-ℓ)) q) :
    m < deriv (centeredGrad (p.fit T) a) (centeredArc T a q x) / 2 := by
  have hh := ((first_cut ht hp hk ha hi hs h).span q
    ⟨by linarith only [hi.length.1,(limits a).1,hs.advance.1],le_rfl⟩).2
  rw [centeredArc,arc,if_pos rfl] at hh
  have hy : a+x ∈ Icc ℓ (a+q) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hz := (Set.ext_iff.mp (arc_range ht hk hi hs) _).mp (mem_image_of_mem _ hy)
  rw [(grad_deriv ht _ _).deriv,centeredArc,show a+(arc T a q (a+x)-a)=arc T a q (a+x) by ring]
  exact price_min ht hp ha hi hs le_rfl le_rfl hh hv hz

theorem active_step (h : RowCurve f g L q)
    (hg : ∀ x ∈ Icc (-L) q, m < deriv g (f x)/2) (hm : 0 ≤ m)
    (ht : 0.04 < t*(0.04+m)) :
    ∀ x ∈ Ioo (-L) q, HasDerivAt f (deriv f x) x ∧ deriv f x < t := by
  intro x hx
  have hl := hg _ (Ioo_subset_Icc_self hx)
  have hp : 0 < 0.04+deriv g (f x)/2 := by linarith only [hl,hm]
  have h₁ := h.gradient hx hp
  have hn : 0 < t := pos_of_mul_pos_left (lt_trans (by norm_num) ht) (by linarith)
  refine ⟨h₁.differentiableAt.hasDerivAt,?_⟩
  rw [h₁.deriv,div_lt_iff₀ hp]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hl]) hn.le)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableIterated.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate Inward.Reach.Joint.LateCheck
set_option maxHeartbeats 9900000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b q ℓ r : ℝ}

theorem stages_iterate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    Slopes (centeredArc T a q) (min 0.04164 (boundSlope a)) 0.04164 0.265 0.25 (a-ℓ) q ∧
    ∀ u ∈ Icc (T ℓ) (leftSignal T (a+q)), 0.92068 < deriv (deriv (R (p.fit T))) u / 2 := by
  have hc := centered_row ht hk hi hs.reached
  have hL := hi.length.2.trans (limits a).2.1
  have hq := hs.reached.upper
  have hl (m : ℝ) (hv : knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m) :=
    fun x (hx : x ∈ Icc (-(a-ℓ)) q) => row_at ht hp hk ha hi hs h hv hx
  have h₀ := first_cut ht hp hk ha hi hs h
  have h₁ := h₀.update hc.cont (active_step (t:=0.080) hc (hl _ (h.one h₀))
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl)
  have h₂ := h₁.update hc.cont (active_step (t:=0.062) hc (hl _ (h.two h₁))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.062*(a-ℓ) ≤ 0.38)) (Or.inr (by linarith only [hq] : 0.062*q ≤ 0.36))
  have h₃ := h₂.update hc.cont (active_step (t:=0.050) hc (hl _ (h.three h₂))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.050*(a-ℓ) ≤ 0.305)) (Or.inr (by linarith only [hq] : 0.050*q ≤ 0.29))
  have h₄ := h₃.update hc.cont (active_step (t:=0.045) hc (hl _ (h.four h₃))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.045*(a-ℓ) ≤ 0.275)) (Or.inr (by linarith only [hq] : 0.045*q ≤ 0.26))
  have h₅ := h₄.update hc.cont (active_step (t:=0.043) hc (hl _ (h.five h₄))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.043*(a-ℓ) ≤ 0.265)) (Or.inr (by linarith only [hq] : 0.043*q ≤ 0.25))
  refine ⟨h₅.update hc.cont (active_step (t:=0.04164) hc (hl _ (h.six h₅))
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl),?_⟩
  have hr := (h₀.span q ⟨by linarith only [hi.length.1,(limits a).1,hs.advance.1],le_rfl⟩).2
  rw [centeredArc,arc,if_pos rfl] at hr
  exact fun _ hu => price_min ht hp ha hi hs le_rfl le_rfl hr (h.six h₅) hu

theorem stages_low (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) : LowBound (p.fit T) (arc T a q) ℓ (a+q) := by
  intro x hx
  exact lt_trans (by norm_num : (23959:ℝ)/26025 < 0.92068)
    ((stages_iterate ht hp hk ha hi hs h).2 _ ((Set.ext_iff.mp (arc_range ht hk hi hs) _).mp
      (mem_image_of_mem _ hx)))

theorem stages_branch (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (he : Preceded T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ (a+q) ∧
    4.6 < T (a+q)-leftSignal T (a+q) ∧ 4.6 < b-a ∧
    Preceded T (R (p.fit T)) (a+q) b :=
  complete_step ht hk hp hl ha hi he hs (stages_low ht hp hk ha hi hs h)

theorem later_by_prices (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : ∀ {l a q b}, 6.45 ≤ l → a ≤ 41 →
      IncomingData T (R (classical.fit T)) l a →
      Preceded T (R (classical.fit T)) l a → Step T (R (classical.fit T)) a q b →
      Stages classical T l a q) : LaterOnly classical T := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  apply (later_iff_critical ht h).mpr
  apply (carry_iff ht hk).mp
  intro l a q b hl ha hi he hs
  exact stages_low ht rfl hk ha hi hs (hc hl ha hi he hs)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: CP55MergedBoxes -/
@[expose] public section

-- V14AdjacentRight.lean
section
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

def rise (P D B V v z : ℝ) :=
  (1-P)/P*(max D (z+1)+B)*exp (((|z|+v)^2+V-(max (D-z) 0)^2)/2)

theorem center_bound {m₁ m₂ : ℝ} (hm : m ∈ Icc (-m₁) m₂) (x : ℝ) :
    |m-x| ≤ max |x+m₁| |x-m₂| := by
  apply abs_le.mpr
  constructor
  · linarith [hm.1,le_max_left |x+m₁| |x-m₂|,le_abs_self (x+m₁)]
  linarith [hm.2,le_max_right |x+m₁| |x-m₂|,neg_le_abs (x-m₂)]

theorem Separated.peak (he : Separated ρ ν 1 D G) (hs : Strip ν w b) (hD : 4.2 ≤ D) (z : ℝ) :
    distance ρ 1 z (post ν z) ≤
      (max D (z+1)+2*w)*exp (-((max (D-z) 0)^2)/2) := by
  rw [distance_id]
  refine le_trans (integral_mono_ae (distance_int _ _ _ _)
    (integrable_const (μ := ρ) ((max D (z+1)+2*w)*exp (-((max (D-z) 0)^2)/2))) ?_)
      (le_of_eq (by simp))
  filter_upwards [he.outside] with u hu
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Wpos _ _).le)
    (kernel_peak hs.pos hD (show D ≤ u by simpa using hu.1) z)
  linarith only [(abs_le.mp (hs.abs_mean z)).1]

theorem Strip.density_floor (hs : Strip ν w b) (hm : t = ∫ x, x ∂ν)
    (hv : (∫ x, (x-t)^2 ∂ν) ≤ V) (ht : |t| ≤ v) (z : ℝ) :
    exp (-((|z|+v)^2+V)/2) ≤ Z ν z := by
  refine le_trans ?_ (hs.density hm hv z)
  rw [Wits.Gaussian.W,← Real.exp_add,Real.exp_le_exp]
  have hh := pow_le_pow_left₀ (abs_nonneg (t-z)) (show |t-z| ≤ |z|+v by
    linarith [abs_sub t z]) 2
  rw [sq_abs] at hh
  linarith

theorem Blend.right (h : Blend μ ν ρ ξ a m n)
    (he : Separated ρ ν 1 D G) (hs : Strip ν w b) (hD : 4.2 ≤ D)
    (hm : t = ∫ x, x ∂ν) (hv : (∫ x, (x-t)^2 ∂ν) ≤ V) (ht : |t| ≤ v)
    (hp : 0 < P) (hq : P ≤ 1) (hr : m ≤ (1-P)/P*a) (z : ℝ) :
    pull μ ν ρ m 1 z ≤ rise P D (2*w) V v z := by
  let B := max D (z+1)+2*w
  have hB : 0 ≤ B := by unfold B; linarith [hs.pos,le_max_left D (z+1)]
  have hr' : 0 ≤ rise P D (2*w) V v z :=
    mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hq) hp.le) hB) (Real.exp_pos _).le
  rw [pull,div_le_iff₀ (Zpos μ z)]
  refine le_trans (mul_le_mul_of_nonneg_left (he.peak hs hD z) h.pos) ?_
  refine (mul_le_mul_of_nonneg_right hr (mul_nonneg hB (Real.exp_pos _).le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hs.density_floor hm hv ht z) h.mass.le).trans (h.major z).1) hr')
  rw [rise,mul_mul_mul_comm _ (exp _) a (exp _),← Real.exp_add]
  unfold B
  ring_nf
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StableTraceLaw.lean
section

/-! E.16. In physical coordinates the common denominator is the
suffix probability at the incoming cut, for every tested signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9600000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}

def retainedFraction (a : ℝ) : ℝ :=
  if a < 13 then 0.865 else if a < 20 then 0.914 else 0.971

theorem fraction_range (a : ℝ) : 0 < retainedFraction a ∧ retainedFraction a ≤ 1 := by
  unfold retainedFraction
  split_ifs <;> norm_num

theorem fraction_actual (hp : p.σ=5) (hi : IncomingData T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b) :
    retainedFraction a * Geo.tail p ℓ ≤ p.source.real (Ioc ℓ (a+q)) ∧
    p.source.real (Ioi (a+q)) ≤ (1-retainedFraction a)/retainedFraction a *
      p.source.real (Ioc ℓ (a+q)) := by
  have hl := (limits a).1.trans hi.length.1
  have hq : 2.3 ≤ q := by linarith only [hs.advance.1]
  obtain ⟨h₁,h₂,h₃⟩ := fractions (a:=a) hp hl hq
  have hr : retainedFraction a ≤ 1-ratio p a (a-ℓ) q := by
    unfold retainedFraction
    split_ifs
    · exact h₁ (by linarith only [hi.first])
    · exact h₂ (by linarith)
    exact h₃ (by linarith)
  rw [ratio,sub_sub_cancel] at hr
  have h₄ := (div_le_iff₀ (Geo.tpos p ℓ)).mp
    (show Geo.tail p (a+q)/Geo.tail p ℓ ≤ 1-retainedFraction a by linarith only [hr])
  rw [Geo.span p (by linarith only [hl,hq] : ℓ ≤ a+q)]
  change _ ∧ Geo.tail p (a+q) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (fraction_range a).1]
  constructor <;> linarith only [h₄]

theorem law_risk (ht : T ∈ p.canonical) (u x : ℝ) :
    R (post (law p T u)) (x-u) = R (p.fit T) x := by
  rw [law_post ht]
  unfold R
  apply integral_congr_ae
  filter_upwards with z
  rw [show u+(x-u+z)=x+z by ring,sub_sub_sub_cancel_right]

theorem law_second (ht : T ∈ p.canonical) (u : ℝ) :
    Integrable (fun x => x^2) (law p T u) := by
  have hm : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  have hi := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.1).1
  have hs := hi.sub (memLp_const u)
  apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
  exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs

theorem law_prefix (ht : T ∈ p.canonical) (hi : IncomingData T (R (p.fit T)) ℓ a)
    (u : ℝ) :
    (∀ᵐ x ∂(law p T u).restrict (Iio (T ℓ-u)), 4.2 ≤ T ℓ-u-x) ∧
    (law p T u).real (Ici (T ℓ-u)) = Geo.tail p ℓ := by
  let g := fun x => T x-u
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hg : Measurable g := ht.1.sig.sub measurable_const
  have h₁ (x : ℝ) (hx : x < ℓ) : g x ≤ T ℓ-u-4.2 := by
    have hh : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
      (mem_image_of_mem T hx)
    unfold g
    linarith only [hh,hi.jump]
  have h₂ (x : ℝ) (hx : ℓ ≤ x) : T ℓ-u ≤ g x := sub_le_sub_right (hm hx) _
  have he : g ⁻¹' Ici (T ℓ-u) = Ici ℓ := by
    ext x
    exact ⟨fun hx => le_of_not_gt (fun he => by
      have hh : T ℓ-u ≤ g x := hx
      exact not_le.mpr (sub_lt_self _ (by norm_num : (0:ℝ)<4.2)) (hh.trans (h₁ x he))),h₂ x⟩
  constructor
  · have hs : ∀ᵐ x ∂p.source.map g, x ∈ Iic (T ℓ-u-4.2) ∪ Ici (T ℓ-u) := by
      apply (ae_map_iff hg.aemeasurable (measurableSet_Iic.union measurableSet_Ici)).mpr
      filter_upwards with x
      exact (lt_or_ge x ℓ).imp (h₁ x) (h₂ x)
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Iio] with x hx hx'
    have hn : x ∉ Ici (T ℓ-u) := not_le.mpr (mem_Iio.mp hx')
    have hv : x ≤ T ℓ-u-4.2 := hx.resolve_right hn
    linarith only [hv]
  change (p.source.map g).real (Ici (T ℓ-u)) = p.source.real (Ioi ℓ)
  rw [measureReal_congr Ioi_ae_eq_Ici (μ:=p.source)]
  simp only [Measure.real,Measure.map_apply hg measurableSet_Ici,he]

def mean (ν : Measure ℝ) := ∫ x, x ∂ν
def variance (ν : Measure ℝ) := ∫ x, (x-mean ν)^2 ∂ν
def flux (ν : Measure ℝ) (c : ℝ) :=
  Real.exp (variance ν / 2) *
    ∫ x, (x-c)^2*Real.exp ((x-mean ν)*(0-mean ν)) ∂ν

theorem flux_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : Strip ν x y) (c : ℝ) : (∫ z, deriv (post ν) z ∂noise) ≤ flux ν c := by
  simpa only [zero_add] using! hs.prior (m:=mean ν) (V:=variance ν) rfl le_rfl c 0

theorem mean_of_offset {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : Strip ν x y) (t : ℝ) : (∫ z, z-t ∂ν) = mean ν - t := by
  rw [integral_sub (hs.int continuous_id') (integrable_const _),integral_const,
    probReal_univ,one_smul,mean]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableEnvelopes.lean
section

/-! E.16. Only the prior on the current branch enters the two real
functions below. The mass ratio is computed from the source. Both
exterior laws disappear after these estimates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}

def rightCost (P D B V v z : ℝ) := min (2*|z|+14) (rise P D B V v z)
def leftCost (P B U t z : ℝ) :=
  if z ≤ 1.9+t then min (2*|z|+14) (fallBound P B U t z) else 2*|z|+14

theorem right_meas (P D B V v : ℝ) : Measurable (rightCost P D B V v) := by
  unfold rightCost rise
  fun_prop

theorem left_meas (P B U t : ℝ) : Measurable (leftCost P B U t) := by
  unfold leftCost
  apply Measurable.ite (show MeasurableSet (Iic (1.9+t)) from measurableSet_Iic)
  · unfold fallBound
    fun_prop
  fun_prop

theorem side_mono {f g : ℝ → ℝ} {w D e G : ℝ}
    (hw : 0 ≤ w) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hx : 0 ≤ x) :
    sideCost w D e G f x ≤ sideCost w D e G g x := by
  unfold sideCost
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hg _) (hg _)) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (hf _) (hg _) 2) (pow_le_pow_left₀ (hf _) (hg _) 2)) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (hg _) (le_max_right _ _)

theorem price_mono {f g : ℝ → ℝ} {w D e G : ℝ}
    (hw : 0 ≤ w) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hu : ∀ z, g z ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e G f z ∂noise) ≤
      ∫ z in Ioi 0, sideCost w D e G g z ∂noise := by
  apply integral_mono_ae
    (side_integrable hm (fun z => by rw [abs_of_nonneg (hf z)];exact (hg z).trans (hu z)) _ _ _ _)
    (side_integrable hn (fun z => by rw [abs_of_nonneg ((hf z).trans (hg z))]; exact hu z) _ _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
    side_mono hw hf hg (le_of_lt hz)

def branchPrice (p : Parameters) (T : ℝ → ℝ) (ℓ a q u c : ℝ) :=
  let r := a+q
  let w := halfWidth T ℓ r
  let h := u-T ℓ
  let ν := part p T u (Ioc ℓ r)
  let P := retainedFraction a
  let f := rightCost P (T r-u) (2*w) (variance ν) |mean ν|
  let g := leftCost P (2*w) (mean ν-(T ℓ-u)) h
  1-(2+2*w*max (2*w-h) h)*flux ν c -
    ((∫ z in Ioi 0, sideCost w (T r-u) h 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost w (u-leftSignal T ℓ) (mean ν) 4.2 g z ∂noise))

theorem right_pull (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1 z ≤
      rightCost (retainedFraction a) (T r-u) (2*halfWidth T ℓ r) (variance ν) |mean ν| z := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hf := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).1
  have hD : 4.2 ≤ T (a+q)-u := by linarith only [hu.2,hs.incoming.jump]
  obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
  exact le_min (tall_pull hs' hw' hm hZ hb.pos hL hP hf.unit)
    (hb.right hf hs' hD (t:=mean _) rfl le_rfl le_rfl (fraction_range a).1
      (fraction_range a).2 (fraction_actual hp hi hs).2 z)

theorem left_pull (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1) (-z) ≤
      leftCost (retainedFraction a) (2*halfWidth T ℓ r) (mean ν-(T ℓ-u)) (u-T ℓ) z := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hg := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).2
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  have h₁ := tall_pull hs' hw' hm hZ hb.neg hL hP hg.unit
  rw [abs_neg] at h₁
  dsimp only [leftCost]
  split
  · rename_i hz
    obtain ⟨hlaw,he⟩ := law_prefix ht hi u
    have h₂ : ∀ᵐ x ∂part p T u (Iic ℓ), 4.2 ≤ T ℓ-u-x := by
      filter_upwards [hg.outside] with x hx
      linarith only [hx.1,hi.jump]
    have h₃ : ∀ᵐ x ∂part p T u (Ioc ℓ (a+q)),
        x ∈ Icc (T ℓ-u) (T ℓ-u+2*halfWidth T ℓ (a+q)) := by
      filter_upwards [hs'.span] with x hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact le_min h₁ (hb.left hs' (law_second ht u) hlaw h₂ h₃
      (show u-T ℓ ≤ -(T ℓ-u) by linarith) (mean_of_offset hs' _).le
      (by rw [he]; exact Geo.tpos _ _) (by rw [law_risk ht]; exact hi.traceRisk.le)
      (fraction_range a).1 (by rw [he];exact (fraction_actual hp hi hs).1) hz)
  exact h₁

theorem source_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (c : ℝ) :
    branchPrice p T ℓ a q u c ≤ price p T ℓ (a+q) u := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have hw' := hs'.pos.le
  have hh : 0 ≤ max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) :=
    hs'.back.trans (le_max_right _ _)
  refine sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left (flux_bound hs' c)
    (by positivity)) _) (add_le_add ?_ ?_)
  · exact price_mono hw' (pull_measurable _ _ _ _ _) (right_meas _ _ _ _ _)
      (fun z => hf.pull_nn hb.pos z) (right_pull ht hp ha hi hs hu) (fun _ => min_le_left _ _)
  refine price_mono hw' ((pull_measurable _ _ _ _ _).comp measurable_neg) (left_meas _ _ _ _)
      (fun z => hg.pull_nn hb.neg (-z)) (left_pull ht hp ha hi hs hu) ?_
  intro z
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14AdjacentBracket.lean
section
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

theorem window_mono (hp : p.σ=5) (hl : -L < q) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ Icc (-L) q, f x ≤ g x) :
    window p a L q f ≤ window p a L q g := by
  rw [← (window_pdf hp hf a L q).2,← (window_pdf hp hg a L q).2]
  apply integral_mono (window_pdf hp hf a L q).1 (window_pdf hp hg a L q).1
  intro x
  by_cases hx : x ∈ Ioc (-L) q
  · exact mul_le_mul_of_nonneg_right (h x (Ioc_subset_Icc_self hx)) (pdf_pos p a hl _)
  simp [pdf,indicator,hx]

theorem window_plus (hp : p.σ=5) (hf : Continuous f) (hg : Continuous g) :
    window p a L q (fun ξ => f ξ+g ξ) = window p a L q f+window p a L q g := by
  rw [← (window_pdf hp (hf.fun_add hg) a L q).2,← (window_pdf hp hf a L q).2,
    ← (window_pdf hp hg a L q).2]
  simp_rw [add_mul]
  rw [integral_add (window_pdf hp hf a L q).1 (window_pdf hp hg a L q).1]

theorem window_neg (p : Parameters) (a L q : ℝ) (f : ℝ → ℝ) :
    window p a L q (fun ξ => -f ξ) = -window p a L q f := integral_neg _

theorem window_mul (p : Parameters) (a L q c : ℝ) (f : ℝ → ℝ) :
    window p a L q (fun ξ => c*f ξ) = c*window p a L q f := integral_const_mul _ _

structure Cell (p : Parameters) (a L q A ℓ α β : ℝ) : Prop where
  std : p.σ=5
  pos : 0 ≤ L
  left : 0 ≤ ℓ
  cap : a ≤ A
  floor : α ≤ a
  capL : L ≤ β
  floorL : ℓ ≤ L
  len : 2.3 ≤ q
  upper : q ≤ 5.75

theorem Cell.low (h : Cell p a L q A ℓ α β) (hm : Antitone f) (hf : Continuous f) :
    window p a L q f ≤ window p A β 2.3 f := by
  have hs := stochastic h.std h.cap h.capL h.len (by linarith [h.pos,h.capL])
    (by linarith [h.pos,h.len]) (f:=fun x => -f x) (fun _ _ he => neg_le_neg (hm he)) hf.neg
  rwa [window_neg,window_neg,neg_le_neg_iff] at hs

theorem Cell.high (h : Cell p a L q A ℓ α β) (hm : Monotone f) (hf : Continuous f) :
    window p a L q f ≤ window p α ℓ 5.75 f :=
  stochastic h.std h.floor h.floorL h.upper (by linarith [h.pos,h.len])
    (by linarith [h.left]) hm hf

theorem Cell.len_pos (h : Cell p a L q A ℓ α β) : -L < q := by linarith [h.pos,h.len]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSplit.lean
section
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

variable {m₁ m₂ : ℝ}
def negative (s θ W x : ℝ) := max (-displacement s θ W x) 0
def positive (s θ W x : ℝ) := max (displacement s θ W x) 0
def sqL (s θ W d x : ℝ) := (max (-displacement s θ W x-d) 0)^2
def sqR (s θ W d x : ℝ) := (max (displacement s θ W x+d) 0)^2
def upsilon (s θ W w b U m₁ m₂ d x : ℝ) :=
  exp (capY w b U m₁ m₂ (displacement s θ W x)) * sqR s θ W d x

theorem Cell.mean (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) :
    window p a L q f ∈ Icc
      (-min w (window p A β 2.3 (negative s θ W)))
      (min W (window p α ℓ 5.75 (positive s θ W))) := by
  have hY := displacement_mono hs.s_pos.le hs.right W
  have hN : Antitone (negative s θ W) := fun _ _ he => max_le_max (neg_le_neg (hY he)) le_rfl
  have hP : Monotone (positive s θ W) := fun _ _ he => max_le_max (hY he) le_rfl
  have hcN : Continuous (negative s θ W) := (displacement_cont s θ W).neg.max continuous_const
  have hcP : Continuous (positive s θ W) := (displacement_cont s θ W).max continuous_const
  constructor
  · rw [neg_le,le_min_iff]
    constructor
    · have h1 := window_mono (a:=a) h.std h.len_pos (continuous_const (y:=-w)) hf
        (fun x hx => (hs.span x hx).1)
      rw [window_one p a h.len_pos] at h1
      exact neg_le.mp h1
    have h1 := window_mono (a:=a) h.std h.len_pos (f:=fun x => -negative s θ W x) hcN.neg hf
      (fun x hx => (hs.parts hx).1)
    rw [window_neg] at h1
    exact (neg_le.mp h1).trans (h.low hN hcN)
  exact le_min ((window_mono h.std h.len_pos hf continuous_const
    (fun x hx => (hs.span x hx).2)).trans_eq (window_one p a h.len_pos W))
    ((window_mono h.std h.len_pos hf hcP (fun x hx => (hs.parts hx).2)).trans (h.high hP hcP))

theorem Slopes.squares (h : Slopes f s θ w W L q) (hd : d ∈ Icc 0 (s*L))
    (hx : x ∈ Icc (-L) q) :
    (f x-f (-d/s))^2 ≤ sqL s θ W d x + sqR s θ W d x := by
  have he := sq_le_sq.mpr (h.center hd hx)
  unfold sqL sqR
  rcases le_total (displacement s θ W x+d) 0 with h1|h1
  · rw [max_eq_right h1,max_eq_left (show 0 ≤ -displacement s θ W x-d by linarith)]
    linarith
  rw [max_eq_left h1,max_eq_right (show -displacement s θ W x-d ≤ 0 by linarith)]
  linarith

theorem Slopes.tilted (h : Slopes f s θ w W L q) (hd : d ∈ Icc 0 (s*L))
    (hm : m ∈ Icc (-m₁) m₂) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hw : 0 ≤ w) (hb : 0 ≤ b+m₁) (hx : x ∈ Icc (-U) b) (ht : t ∈ Icc (-L) q) :
    (f t-f (-d/s))^2*exp ((f t-m)*(x-m)) ≤
      exp (cap0 w b U m₁ m₂)*sqL s θ W d t + upsilon s θ W w b U m₁ m₂ d t := by
  have hY := cap_bound hm h₁ h₂ hw hb ⟨(h.span t ht).1,(h.parts ht).2⟩ hx
  refine (mul_le_mul (h.squares hd ht) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
    (by unfold sqL sqR; positivity)).trans ?_
  rw [add_mul,upsilon,mul_comm (sqR ..),mul_comm (sqL ..)]
  rcases le_total (displacement s θ W t) 0 with he|he
  · rw [cap_neg hb he]
  simp [sqL,max_eq_right (show -displacement s θ W t-d ≤ 0 by linarith [hd.1])]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPriorGrid.lean
section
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

variable {m₁ m₂ : ℝ}

def varianceEnvelope (p : Parameters) (A ℓ α β s θ W d : ℝ) :=
  window p A β 2.3 (sqL s θ W d)+window p α ℓ 5.75 (sqR s θ W d)

def fluxEnvelope (p : Parameters) (A ℓ α β s θ W w b U m₁ m₂ d : ℝ) :=
  exp (cap0 w b U m₁ m₂)*window p A β 2.3 (sqL s θ W d)+
    window p α ℓ 5.75 (upsilon s θ W w b U m₁ m₂ d)

theorem sqL_cont (s θ W d : ℝ) : Continuous (sqL s θ W d) := by
  unfold sqL displacement
  fun_prop

theorem sqR_cont (s θ W d : ℝ) : Continuous (sqR s θ W d) := by
  unfold sqR displacement
  fun_prop

theorem upsilon_cont (s θ W w b U m₁ m₂ d : ℝ) : Continuous (upsilon s θ W w b U m₁ m₂ d) := by
  unfold upsilon capY sqR displacement
  fun_prop

theorem sqL_anti (hs : Slopes f s θ w W L q) (d : ℝ) : Antitone (sqL s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub
    (neg_le_neg (displacement_mono hs.s_pos.le hs.right W he)) le_rfl) le_rfl) 2

theorem sqR_mono (hs : Slopes f s θ w W L q) (d : ℝ) : Monotone (sqR s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (add_le_add
    (displacement_mono hs.s_pos.le hs.right W he) le_rfl) le_rfl) 2

theorem upsilon_mono (hs : Slopes f s θ w W L q) (hb : 0 ≤ b+m₁) (U m₂ d : ℝ) :
    Monotone (upsilon s θ W w b U m₁ m₂ d) := by
  intro x y he
  have hv := cap_mono hb w U m₂ (displacement_mono hs.s_pos.le hs.right W he)
  exact mul_le_mul (Real.exp_le_exp.mpr hv) (sqR_mono hs d he)
    (sq_nonneg _) (Real.exp_pos _).le

theorem Cell.variance (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) (hd : d ∈ Icc 0 (s*L)) :
    window p a L q (fun t => (f t-f (-d/s))^2) ≤ varianceEnvelope p A ℓ α β s θ W d := by
  have h1 := window_mono (a:=a) h.std h.len_pos ((hf.sub continuous_const).pow 2)
    ((sqL_cont s θ W d).add (sqR_cont s θ W d)) (fun x hx => hs.squares hd hx)
  erw [window_plus h.std (sqL_cont ..) (sqR_cont ..)] at h1
  exact h1.trans (add_le_add (h.low (sqL_anti hs d) (sqL_cont ..))
    (h.high (sqR_mono hs d) (sqR_cont ..)))

theorem Cell.flux (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) (hd : d ∈ Icc 0 (s*L)) (hm : m ∈ Icc (-m₁) m₂)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hw : 0 ≤ w) (hb : 0 ≤ b+m₁)
    (hx : x ∈ Icc (-U) b) :
    window p a L q (fun t => (f t-f (-d/s))^2*exp ((f t-m)*(x-m))) ≤
      fluxEnvelope p A ℓ α β s θ W w b U m₁ m₂ d := by
  have hN := (continuous_const (y:=exp (cap0 w b U m₁ m₂))).mul (sqL_cont s θ W d)
  have hP := upsilon_cont s θ W w b U m₁ m₂ d
  have h1 := window_mono (a:=a) h.std h.len_pos
    (show Continuous (fun t => (f t-f (-d/s))^2*exp ((f t-m)*(x-m))) by fun_prop)
    (hN.add hP) (fun t ht => hs.tilted hd hm h₁ h₂ hw hb hx ht)
  erw [window_plus h.std hN hP,window_mul] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (h.low (sqL_anti hs d) (sqL_cont ..))
    (Real.exp_pos _).le) (h.high (upsilon_mono hs hb U m₂ d) hP))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StablePriorMoments.lean
section

/-! Replace the actual conditional signal moments by the scalar
source windows of the E.16 arithmetic proof. The extension of the arc
is constant outside the closed interval and uses the left trace at
the outgoing cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9900000
set_option maxRecDepth 49000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A α β l s θ w W d U t m₁ m₂ : ℝ}

def closedArc (T : ℝ → ℝ) (ℓ a q x : ℝ) :=
  centeredArc T a q (max (-(a-ℓ)) (min q x))

theorem closedArc_eq (T : ℝ → ℝ) (hx : x ∈ Icc (-(a-ℓ)) q) :
    closedArc T ℓ a q x = centeredArc T a q x := by
  rw [closedArc,min_eq_right hx.2,max_eq_right hx.1]

theorem closedArc_cont (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    Continuous (closedArc T ℓ a q) := by
  have hl : -(a-ℓ) ≤ q := by linarith only [hi.length.1,(limits a).1,hs.advance.1]
  have hc := (centered_row ht hk hi hs.reached).cont
  unfold closedArc
  exact hc.comp_continuous (by fun_prop) (fun x => ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩)

theorem closedArc_slopes (h : Slopes (centeredArc T a q) s θ w W (a-ℓ) q) :
    Slopes (closedArc T ℓ a q) s θ w W (a-ℓ) q := by
  have hl := neg_nonpos.mpr h.hL
  have hx (x : ℝ) (hh : x ∈ Icc (-(a-ℓ)) 0) : x ∈ Icc (-(a-ℓ)) q :=
    ⟨hh.1,hh.2.trans h.hq⟩
  refine ⟨h.s_pos,h.right,h.hW,h.hL,h.hq,(closedArc_eq _ ⟨hl,h.hq⟩).trans h.zero,
    fun x hh y hy he => ?_,fun x hh y hy => ?_,fun x hh => ?_,fun x hh => ?_⟩
  · rw [closedArc_eq _ hh,closedArc_eq _ hy]
    exact h.mono hh hy he
  · rw [closedArc_eq _ (hx _ hh),closedArc_eq _ (hx _ hy)]
    exact h.left _ hh _ hy
  · rw [closedArc_eq _ hh]
    exact h.span _ hh
  rw [closedArc_eq _ (show x ∈ Icc (-(a-ℓ)) q from ⟨hl.trans hh.1,hh.2⟩)]
  exact h.slope _ hh

theorem window_part (ht : T ∈ p.canonical) (ℓ a q u : ℝ) (hg : Continuous g) :
    window p a (a-ℓ) q (fun x => g (closedArc T ℓ a q x)) =
      ∫ z, g (z-(a-u)) ∂part p T u (Ioc ℓ (a+q)) := by
  have hs : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  rw [window,zone,sub_sub_cancel,part,
    integral_map hs.aemeasurable (show Continuous (fun z => g (z-(a-u))) by fun_prop).aestronglyMeasurable]
  have hn : ∀ᵐ x ∂p.source, x ≠ a+q := by simp [ae_iff]
  apply integral_congr_ae
  filter_upwards [ae_cond_mem measurableSet_Ioc,hn.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he
  have hy : x-a ∈ Icc (-(a-ℓ)) q :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [closedArc_eq _ hy,centeredArc,show a+(x-a)=x by ring,arc,if_neg he,
    sub_sub_sub_cancel_right]

theorem variance_min {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Strip ν w b) (c : ℝ) :
    variance ν ≤ ∫ z, (z-c)^2 ∂ν := by
  let k := mean ν
  have hi := h.int (show Continuous (fun z => (z-k)^2) by fun_prop)
  have hj := h.int (show Continuous (fun z => z-k) by fun_prop)
  have he : (fun z => (z-c)^2) =
      fun z => (z-k)^2+2*(k-c)*(z-k)+(k-c)^2 := by funext;ring
  have ih : Integrable (fun z => (z-k)^2+2*(k-c)*(z-k)) ν := hi.add (hj.const_mul (2*(k-c)))
  rw [he,integral_add ih (integrable_const _),
    integral_add hi (hj.const_mul _),integral_const_mul,mean_of_offset h,
    integral_const,probReal_univ,one_smul]
  unfold k variance
  rw [sub_self,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem prior_mean (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (ha : a ≤ 41) :
    mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc
      (-min w (window p A β 2.3 (negative s θ W)))
      (min W (window p α l 5.75 (positive s θ W))) := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have h := hc.mean (closedArc_slopes hh) (closedArc_cont ht hk hi hs)
  have he := window_part ht ℓ a q u continuous_id'
  rw [mean_of_offset (strip_at ht hw hu)] at he
  exact he ▸ h

theorem prior_variance (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (ha : a ≤ 41)
    (hd : d ∈ Icc 0 (s*(a-ℓ))) :
    variance (part p T u (Ioc ℓ (a+q))) ≤ varianceEnvelope p A l α β s θ W d := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have h := hc.variance (closedArc_slopes hh) (closedArc_cont ht hk hi hs) hd
  let c := closedArc T ℓ a q (-d/s)
  have he := window_part ht ℓ a q u (show Continuous (fun z => (z-c)^2) by fun_prop)
  refine (variance_min (strip_at ht hw hu) (a-u+c)).trans ?_
  rw [show (fun z => (z-(a-u)-c)^2)=(fun z => (z-(a-u+c))^2) by funext;ring] at he
  exact he.ge.trans h

theorem prior_flux (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hd : d ∈ Icc 0 (s*(a-ℓ)))
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hw : 0 ≤ w) (hb : 0 ≤ t+m₁)
    (hx : u-a ∈ Icc (-U) t)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V) :
    flux (part p T u (Ioc ℓ (a+q))) (a-u+closedArc T ℓ a q (-d/s)) ≤
      Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d := by
  let ν := part p T u (Ioc ℓ (a+q))
  let c := closedArc T ℓ a q (-d/s)
  let m := mean ν-(a-u)
  have h := hc.flux (closedArc_slopes hh) (closedArc_cont ht hk hi hs) hd hm h₁ h₂ hw hb hx
  have he := window_part ht ℓ a q u
    (show Continuous (fun z => (z-c)^2*Real.exp ((z-m)*(u-a-m))) by fun_prop)
  have hfun : (fun z => (z-(a-u)-c)^2*Real.exp ((z-(a-u)-m)*(u-a-m))) =
      (fun z => (z-(a-u+c))^2*Real.exp ((z-mean ν)*(0-mean ν))) := by
    funext z
    unfold m
    ring_nf
  rw [hfun] at he
  unfold flux
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hv]))
    (he.ge.trans h) (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    (Real.exp_pos _).le

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableScalar.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 11500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

theorem side_raise {D' e e' : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ W) (hD : D' ≤ D) (he : e ≤ e')
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hx : 0 ≤ x) :
    sideCost w D e 4.2 f x ≤ sideCost W D' e' 4.2 g x := by
  refine le_trans (side_mono hw hf hg hx) ?_
  have hn (z : ℝ) := (hf z).trans (hg z)
  unfold sideCost
  split
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity)))
      (add_nonneg (hn _) (hn _))) le_rfl
  rename_i hh
  have hc : 0 ≤ C x := by unfold C; nlinarith only [le_of_not_gt hh]
  have ht : D'-e'-W^2/4.2-x ≤ D-e-w^2/4.2-x := by
    exact sub_le_sub (sub_le_sub (sub_le_sub hD he)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hw' 2) (by norm_num))) le_rfl
  exact mul_le_mul_of_nonneg_right
    (max_le_max (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ht hc)) le_rfl) (hn _)

theorem side_integral_raise {D' e e' : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ W) (hD : D' ≤ D) (he : e ≤ e')
    (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hu : ∀ z, g z ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise) ≤
      ∫ z in Ioi 0, sideCost W D' e' 4.2 g z ∂noise := by
  apply integral_mono_ae
    (side_integrable hm (fun z => by rw [abs_of_nonneg (hf z)];exact (hg z).trans (hu z)) _ _ _ _)
    (side_integrable hn (fun z => by rw [abs_of_nonneg ((hf z).trans (hg z))];exact hu z) _ _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
    side_raise hw hw' hD he hf hg (le_of_lt hz)

theorem fraction_rise {P B B' D V V' v v' z : ℝ} (hp : 0 < P) (hq : P ≤ 1)
    (hD : 4.2 ≤ D) (hB : 0 ≤ B) (hB' : B ≤ B') (hV : V ≤ V')
    (hv : 0 ≤ v) (hv' : v ≤ v') :
    rise P D B V v z ≤ rise P D B' V' v' z := by
  have ht : 0 ≤ (1-P)/P := div_nonneg (sub_nonneg.mpr hq) hp.le
  have hmax : 0 ≤ max D (z+1) := le_max_of_le_left (by linarith)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hB') ht
  · exact Real.exp_le_exp.mpr (by
      linarith only [hV,pow_le_pow_left₀ (add_nonneg (abs_nonneg z) hv)
        (add_le_add (le_refl |z|) hv') 2])
  · exact (Real.exp_pos _).le
  exact mul_nonneg ht (add_nonneg hmax (hB.trans hB'))

theorem fraction_fall {P B B' U U' t z : ℝ} (hp : 0 < P)
    (hB : 0 ≤ B) (hB' : B ≤ B') (hU : 0 ≤ U) (hU' : U ≤ U') :
    fallBound P B U t z ≤ fallBound P B' U' t z := by
  have hB'' := hB.trans hB'
  unfold fallBound
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hB' (by norm_num))) (by norm_num)) hp.le
  · exact Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul hU' (max_le_max (by linarith only [hB']) le_rfl)
        (le_max_right _ _) (hU.trans hU')))
  · exact (Real.exp_pos _).le
  positivity

def outerGap (a : ℝ) : ℝ := if a < 13 then 5.05 else 4.2

def panel (a w W x m₁ m₂ V F D : ℝ) :=
  let P := retainedFraction a
  let B := w+W
  let U := w+m₂
  let τ := max x 0
  let v := max |x+m₁| |x-m₂|
  let f := rightCost P D B V v
  let g := leftCost P B U τ
  1-(2+B*max (W-x) (x+w))*F -
    ((∫ z in Ioi 0, sideCost (B/2) D (x+w) 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost (B/2) (outerGap a+τ) (m₂-x) 4.2 g z ∂noise))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableActiveBounds.lean
section

/-! The active prior branch can be bounded by a rectangular scalar
cell. The abstract width bounds enter only through endpoint
differences. The same formula applies in the initial average. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 13000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

theorem left_entry_gap (he : Preceded T (R (p.fit T)) ℓ a)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hu : T ℓ ≤ u) :
    outerGap a + max (u-a) 0 ≤ u-leftSignal T ℓ := by
  have hm : max (u-a) 0 ≤ u-T ℓ :=
    max_le (by linarith only [hi.offset.1]) (sub_nonneg.mpr hu)
  unfold outerGap
  split
  · rename_i h
    linarith only [he.gap.2 (by linarith only [h]),hm]
  linarith only [he.gap.1,hm]

theorem cut_width (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hq : 0 < q) : a-T ℓ ≤ w ∧ leftSignal T (a+q)-a ≤ W := by
  have he : -(a-ℓ) ≤ q := (neg_nonpos.mpr hh.hL).trans hh.hq
  have hl := (hh.span _ (left_mem_Icc.mpr he)).1
  have hr := (hh.span _ (right_mem_Icc.mpr he)).2
  rw [centeredArc,show a+ -(a-ℓ)=ℓ by ring,
    arc_left hq (show ℓ ≤ a by linarith only [hh.hL])] at hl
  rw [centeredArc,arc,if_pos rfl] at hr
  exact ⟨by linarith only [hl],hr⟩

theorem active_right (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hh : 2*halfWidth T ℓ (a+q) ≤ B)
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V)
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1 z ≤
      rightCost (retainedFraction a) D B V (max |u-a+m₁| |u-a-m₂|) z := by
  obtain ⟨hl,hw,hw',hM⟩ := branch_data hp ha hi hs
  let ν := part p T u (Ioc ℓ (a+q))
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hf := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).1
  have hf' : Separated (part p T u (Ioi (a+q))) ν 1 D 4.2 := by
    refine ⟨hf.unit,hf.gap,?_⟩
    filter_upwards [hf.outside] with x hx
    exact ⟨hD'.trans hx.1,hx.2⟩
  have hξ := center_bound hm (u-a)
  rw [show mean ν-(a-u)-(u-a) = mean ν by ring] at hξ
  obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
  have h₀ := hb.right hf' hs' hD (t:=mean ν) rfl hv hξ (fraction_range a).1
    (fraction_range a).2 (fraction_actual hp hi hs).2 z
  exact le_min (tall_pull hs' hw' hM hZ hb.pos hL hP hf.unit)
    (h₀.trans (fraction_rise (fraction_range a).1 (fraction_range a).2 hD
      (by linarith only [hs'.pos]) hh le_rfl ((abs_nonneg _).trans (le_max_left _ _)) le_rfl))

theorem active_left (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hh : 2*halfWidth T ℓ (a+q) ≤ B)
    (hℓ : a-T ℓ ≤ w) (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ≤ m₂)
    (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1) (-z) ≤
      leftCost (retainedFraction a) B (w+m₂) (max (u-a) 0) z := by
  obtain ⟨hl,hw,hw',hM⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hg := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).2
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  have h₁ := tall_pull hs' hw' hM hZ hb.neg hL hP hg.unit
  rw [abs_neg] at h₁
  dsimp only [leftCost]
  split
  · rename_i hz
    obtain ⟨hlaw,he⟩ := law_prefix ht hi u
    have h₂ : ∀ᵐ x ∂part p T u (Iic ℓ), 4.2 ≤ T ℓ-u-x := by
      filter_upwards [hg.outside] with x hx
      linarith only [hx.1,hi.jump]
    have h₃ : ∀ᵐ x ∂part p T u (Ioc ℓ (a+q)),
        x ∈ Icc (T ℓ-u) (T ℓ-u+2*halfWidth T ℓ (a+q)) := by
      filter_upwards [hs'.span] with x hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have ht' : max (u-a) 0 ≤ -(T ℓ-u) :=
      max_le (by linarith only [hi.offset.1]) (by linarith only [hu.1])
    have h₄ : (∫ x, x-(T ℓ-u) ∂part p T u (Ioc ℓ (a+q))) ≤ w+m₂ := by
      rw [mean_of_offset hs']
      linarith only [hℓ,hm]
    have h₅ : 0 ≤ w+m₂ := (integral_nonneg_of_ae (h₃.mono
      (fun _ hx => sub_nonneg.mpr hx.1))).trans h₄
    have h₆ := hb.left hs' (law_second ht u) hlaw h₂ h₃ ht' h₄
      (by rw [he];exact Geo.tpos _ _) (by rw [law_risk ht];exact hi.traceRisk.le)
      (fraction_range a).1 (by rw [he];exact (fraction_actual hp hi hs).1) hz
    exact le_min h₁ (h₆.trans (fraction_fall (fraction_range a).1
      (by linarith only [hs'.pos]) hh h₅ le_rfl))
  exact h₁

theorem panel_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hℓ : a-T ℓ ≤ w) (hr : leftSignal T (a+q)-a ≤ W)
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V)
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂)
    (hf' : (∫ z, deriv (post (part p T u (Ioc ℓ (a+q)))) z ∂noise) ≤ F) :
    panel a w W (u-a) m₁ m₂ V F D ≤ price p T ℓ (a+q) u := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have h₀ := hs'.pos.le
  have h₁ : 2*halfWidth T ℓ (a+q) ≤ w+W := by unfold halfWidth; linarith only [hℓ,hr]
  have h₂ : halfWidth T ℓ (a+q) ≤ (w+W)/2 := by linarith only [h₁]
  have h₃ : u-T ℓ ≤ u-a+w := by linarith only [hℓ]
  have h₄ : (∫ z, z ∂part p T u (Ioc ℓ (a+q))) ≤ m₂-(u-a) := by
    change mean _ ≤ _
    linarith only [hm.2]
  have h₅ : 0 ≤ max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) :=
    hs'.back.trans (le_max_right _ _)
  have h₆ : max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) ≤ max (W-(u-a)) (u-a+w) :=
    max_le_max (by unfold halfWidth;linarith only [hr]) h₃
  have h₇ := mul_le_mul h₁ h₆ h₅ (by linarith only [h₀,h₁])
  refine sub_le_sub (sub_le_sub_left (mul_le_mul
      (add_le_add (le_refl (2:ℝ)) h₇) hf'
      (integral_nonneg (fun _ => (hs'.var_bounds _).1))
      (by linarith only [h₇,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀) h₅]))
    _) (add_le_add ?_ ?_)
  · exact side_integral_raise h₀ h₂ hD' h₃ (pull_measurable _ _ _ _ _) (right_meas _ _ _ _ _)
      (fun z => hf.pull_nn hb.pos z) (active_right ht hp ha hi hs hu h₁ hD hD' hv hm)
      (fun _ => min_le_left _ _)
  refine side_integral_raise h₀ h₂ (left_entry_gap he hi hu.1) h₄
    ((pull_measurable _ _ _ _ _).comp measurable_neg) (left_meas _ _ _ _)
    (fun z => hg.pull_nn hb.neg (-z)) (active_left ht hp ha hi hs hu h₁ hℓ hm.2) ?_
  intro z
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem panel_from_cell (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hb : 0 ≤ t+m₁)
    (hx : u-a ∈ Icc (-U) t) (hv : v ∈ Icc 0 (s*(a-ℓ))) (hd : d ∈ Icc 0 (s*(a-ℓ)))
    (hm₁ : min w (window p A β 2.3 (negative s θ W)) ≤ m₁)
    (hm₂ : min W (window p α l 5.75 (positive s θ W)) ≤ m₂)
    (hV : varianceEnvelope p A l α β s θ W v ≤ V)
    (hF : Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d ≤ F) :
    panel a w W (u-a) m₁ m₂ V F D ≤ price p T ℓ (a+q) u := by
  obtain ⟨hℓ,hr⟩ := cut_width hh (by linarith only [hs.advance.1])
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have hm := prior_mean ht hk hi hs hh hc hu ha
  have hm' : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂ :=
    ⟨(neg_le_neg hm₁).trans hm.1,hm.2.trans hm₂⟩
  have hv' := (prior_variance ht hk hi hs hh hc hu ha hv).trans hV
  have hf' := prior_flux ht hk hi hs hh hc hd hm' h₁ h₂
    (by linarith only [hi.offset.1,hℓ]) hb hx hv'
  exact panel_price ht hc.std ha hi he hs hu hℓ hr hD hD' hv' hm'
    ((flux_bound (strip_at ht hw hu) _).trans (hf'.trans hF))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableScalarStages.lean
section

/-! E.16 scalar tests. The price comparisons in this file have
no argument for a signal law, receiver, posterior or optimizer.
The only integrals concern the scalar Gaussian source and noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 13500000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

def scalarPoint (p : Parameters) (a L q w W s θ x D m : ℝ) : Prop :=
  ∃ A l α β m₁ m₂ U t v d V F,
    Cell p a L q A l α β ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    x ∈ Icc (-U) t ∧ v ∈ Icc 0 (s*L) ∧ d ∈ Icc 0 (s*L) ∧
    min w (window p A β 2.3 (negative s θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d ≤ F ∧
    m < panel a w W x m₁ m₂ V F D

def scalarRow (p : Parameters) (a L q w W s θ m : ℝ) :=
  ∀ x ∈ Icc (-w) W, scalarPoint p a L q w W (min s (boundSlope a)) θ x 4.2 m

inductive scalarSum (p : Parameters) (a L q : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y)
      (estimate : ∀ z ∈ Icc x y,
        scalarPoint p a L q 0.46 0.90 (min 0.093 (boundSlope a)) 0.20
          (z-a) (4.65-(z-a)) m) : scalarSum p a L q x y (m*(y-x))
  | add {x y z v w : ℝ} (left : scalarSum p a L q x y v) (right : scalarSum p a L q y z w) :
      scalarSum p a L q x z (v+w)

structure ScalarStages (p : Parameters) (a L q : ℝ) : Prop where
  start : ∃ v, scalarSum p a L q a (a+0.45) v ∧ 0.4934*0.45 ≤ v
  one : scalarRow p a L q 0.46 0.45 0.093 0.20 0.4830
  two : scalarRow p a L q 0.46 0.45 0.080 0.080 0.6157
  three : scalarRow p a L q 0.38 0.36 0.062 0.062 0.8090
  four : scalarRow p a L q 0.305 0.29 0.050 0.050 0.8916
  five : scalarRow p a L q 0.275 0.26 0.045 0.045 0.9139
  six : scalarRow p a L q 0.265 0.25 0.043 0.043 0.92068

def Arithmetic (p : Parameters) : Prop :=
  ∀ a ∈ Icc (10:ℝ) 41, ∀ L ∈ Icc (minLength a) (maxLength a),
    ∀ q ∈ Icc (2.3:ℝ) 5.75, ScalarStages p a L q

theorem point_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (h : scalarPoint p a (a-ℓ) q w W s θ (u-a) D m) :
    m < price p T ℓ (a+q) u := by
  obtain ⟨A,l,α,β,m₁,m₂,U,t,v,d,V,F,hc,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,h⟩ := h
  exact h.trans_le (panel_from_cell ht hk ha hi he hs hh hc hu hD hD'
    h₁ h₂ hb hx hv hd hm₁ hm₂ hV hF)

theorem scalarSum.order (h : scalarSum p a L q x y v) : x < y := by
  induction h with
  | one h _ => exact h
  | add _ _ hl hr => exact hl.trans hr

theorem scalarSum.sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : scalarSum p a (a-ℓ) q x y v)
    (hl : a ≤ x) (hr : y ≤ a+0.45) (hh : a+0.45 ≤ leftSignal T (a+q)) :
    Costs p T ℓ (a+q) x y v := by
  induction h with
  | @one x y m hxy h =>
    refine .one hxy ?_
    intro z hz
    exact point_sound ht hk ha hi he hs (input_bound ht hk hi hs.reached)
      ⟨by linarith only [hz.1.1,hl,hi.offset.1],hz.1.2.trans (hr.trans hh)⟩
      (by linarith only [hz.1.2,hr]) (by linarith only [hs.incoming.jump,hh]) (h z hz.1)
  | add h₁ h₂ ih jh =>
    exact .add (ih hl (h₂.order.le.trans hr)) (jh (hl.trans h₁.order.le) hr)

theorem row_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : scalarRow p a (a-ℓ) q w W s θ m) : stage p T ℓ a q w W s θ m := by
  intro hh z hz
  obtain ⟨hℓ,hr⟩ := cut_width hh (by linarith only [hs.advance.1])
  have hx : z-a ∈ Icc (-w) W :=
    ⟨by linarith only [hz.1.1,hℓ],by linarith only [hz.1.2,hr]⟩
  exact point_sound ht hk ha hi he hs hh hz.1 le_rfl
    (by linarith only [hz.1.2,hs.incoming.jump]) (h _ hx)

theorem scalar_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : ScalarStages p a (a-ℓ) q) : Stages p T ℓ a q := by
  refine ⟨?_,row_sound ht hk ha hi he hs h.one,row_sound ht hk ha hi he hs h.two,
    row_sound ht hk ha hi he hs h.three,row_sound ht hk ha hi he hs h.four,
    row_sound ht hk ha hi he hs h.five,row_sound ht hk ha hi he hs h.six⟩
  intro hh
  obtain ⟨v,hv,hv'⟩ := h.start
  exact ⟨v,hv.sound ht hk ha hi he hs le_rfl le_rfl hh,hv'⟩

theorem later_from_arithmetic (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : Arithmetic classical) : LaterOnly classical T := by
  refine later_by_prices ht h ?_
  intro ℓ a q b _ ha hi he hs
  exact scalar_sound ht (by norm_num [classical]) ha hi he hs
    (hc a ⟨by linarith only [hi.first],ha⟩ _ hi.length q
      ⟨by linarith only [hs.advance.1],hs.advance.2.le⟩)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableBoxes.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v a b q ℓ r m L P D V s θ w W : ℝ}

inductive CenterRange
  | early
  | middle
  | late

def CenterRange.start : CenterRange → ℝ
  | .early => 10
  | .middle => 13
  | .late => 20

def CenterRange.columns : CenterRange → ℕ
  | .early => 3
  | .middle => 7
  | .late => 21

def CenterRange.rows : CenterRange → ℕ
  | .early | .middle => 15
  | .late => 21

def CenterRange.col (k : CenterRange) (i : ℕ) : ℝ := k.start+i
def rowLength (j : ℕ) : ℝ := 1.9+0.2*j

structure Box (k : CenterRange) (i j : ℕ) (a L : ℝ) : Prop where
  center : a ∈ Icc (k.col i) (k.col i+1)
  size : L ∈ Icc (rowLength j) (rowLength j+0.2)
  slope : boundSlope a = boundSlope k.start
  fraction : retainedFraction a = retainedFraction k.start
  gap : outerGap a = outerGap k.start

theorem mesh_cover (x a t : ℝ) (n : ℕ) (hn : 0 < n) (hx : a ≤ x) (hu : x ≤ a+t*n) :
    ∃ i < n, x ∈ Icc (a+t*i) (a+t*i+t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one] at hu
    by_cases h : a+t*n ≤ x
    · exact ⟨n,Nat.lt_succ_self _,h,by linarith only [hu]⟩
    have h₀ : 0 < n := by
      by_contra! h'
      have he : n=0 := Nat.eq_zero_of_le_zero h'
      subst n
      simp only [Nat.cast_zero,mul_zero,add_zero] at h
      exact h hx
    obtain ⟨i,hi,hx'⟩ := ih h₀ (le_of_not_ge h)
    exact ⟨i,by omega,hx'⟩

theorem choose_range (ha : a ∈ Icc (10:ℝ) 41)
    (hL : L ∈ Icc (minLength a) (maxLength a)) :
    ∃ k : CenterRange,
      k.start ≤ a ∧ a ≤ k.start+1*k.columns ∧ L ≤ 1.9+0.2*k.rows ∧
      boundSlope a = boundSlope k.start ∧
      retainedFraction a = retainedFraction k.start ∧
      outerGap a = outerGap k.start := by
  rcases lt_or_ge a 13 with h|h
  · have h' : a < 20 := by linarith only [h]
    have h₁ : L ≤ 4.78 := by simpa only [maxLength,if_pos h'.le] using hL.2
    refine ⟨.early,?_⟩
    norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
      retainedFraction,outerGap,h,h']
    constructor <;> first | constructor <;> linarith only [ha.1,h,h₁] | linarith only [ha.1,h,h₁]
  rcases lt_or_ge a 20 with h'|h'
  · have h₁ : L ≤ 4.78 := by simpa only [maxLength,if_pos h'.le] using hL.2
    refine ⟨.middle,?_⟩
    norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
      retainedFraction,outerGap,not_lt.mpr h,h']
    constructor <;> first | constructor <;> linarith only [h,h',h₁] | linarith only [h,h',h₁]
  have h₁ := hL.2.trans (limits a).2.1
  refine ⟨.late,?_⟩
  norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
    retainedFraction,outerGap,not_lt.mpr h,not_lt.mpr h']
  constructor <;> first | constructor <;> linarith only [h',ha.2,h₁] | linarith only [h',ha.2,h₁]

theorem choose_box (ha : a ∈ Icc (10:ℝ) 41)
    (hL : L ∈ Icc (minLength a) (maxLength a)) :
    ∃ (k : CenterRange) (i j : ℕ), i < k.columns ∧ j < k.rows ∧ Box k i j a L := by
  obtain ⟨k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := choose_range ha hL
  obtain ⟨i,hi,he⟩ := mesh_cover a k.start 1 k.columns (by cases k <;> decide) h₁ h₂
  obtain ⟨j,hj,hf⟩ := mesh_cover L 1.9 0.2 k.rows (by cases k <;> decide)
    ((limits a).1.trans hL.1) h₃
  exact ⟨k,i,j,hi,hj,by simpa only [one_mul,CenterRange.col] using he,hf,h₄,h₅,h₆⟩

theorem Box.cell {k : CenterRange} {i j : ℕ} (h : Box k i j a L) (hp : p.σ=5)
    (hq : q ∈ Icc (2.3:ℝ) 5.75) :
    Cell p a L q (k.col i+1) (rowLength j) (k.col i) (rowLength j+0.2) := by
  have hn : 0 ≤ rowLength j := by unfold rowLength; positivity
  exact ⟨hp,hn.trans h.size.1,hn,h.center.2,h.center.1,h.size.2,h.size.1,hq.1,hq.2⟩

theorem Box.panel_eq {k : CenterRange} {i j : ℕ} (h : Box k i j a L)
    (w W x m₁ m₂ V F D : ℝ) : panel a w W x m₁ m₂ V F D = panel k.start w W x m₁ m₂ V F D := by
  unfold panel
  rw [h.fraction,h.gap]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFiniteBands.lean
section

/-! The source comparisons need only be performed at these fixed
corner windows. The displacement arithmetic remains a one-variable
estimate on each row. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12500000
set_option maxRecDepth 54000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v a b q ℓ r m L P D V s θ w W : ℝ}
variable {k : CenterRange} {i j : ℕ}

def cornerPoint (p : Parameters) (k : CenterRange) (i j : ℕ)
    (w W s θ x D m : ℝ) : Prop :=
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ U t v d V F,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    x ∈ Icc (-U) t ∧ v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    min w (window p A β 2.3 (negative s' θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s' θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s' θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s' θ W w t U m₁ m₂ d ≤ F ∧
    m < panel k.start w W x m₁ m₂ V F D

theorem corner_sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hs : 0 ≤ s) (hc : cornerPoint p k i j w W s θ x D m) :
    scalarPoint p a L q w W (min s (boundSlope a)) θ x D m := by
  rw [h.slope]
  have ht := mul_le_mul_of_nonneg_left h.size.1 (le_min hs (limits k.start).2.2.2.le)
  obtain ⟨m₁,m₂,U,t,v,d,V,F,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,hm⟩ := hc
  exact ⟨_,_,_,_,m₁,m₂,U,t,v,d,V,F,h.cell hp hq,h₁,h₂,hb,hx,
    ⟨hv.1,hv.2.trans ht⟩,⟨hd.1,hd.2.trans ht⟩,hm₁,hm₂,hV,hF,
    by rw [h.panel_eq];exact hm⟩

inductive OffsetSum (p : Parameters) (k : CenterRange) (i j : ℕ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y)
      (estimate : ∀ z ∈ Icc x y, cornerPoint p k i j 0.46 0.90 0.093 0.20 z (4.65-z) m) :
      OffsetSum p k i j x y (m*(y-x))
  | add {x y z v w : ℝ} (left : OffsetSum p k i j x y v) (right : OffsetSum p k i j y z w) :
      OffsetSum p k i j x z (v+w)

theorem OffsetSum.sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hc : OffsetSum p k i j x y v) : scalarSum p a L q (a+x) (a+y) v := by
  induction hc with
  | @one x y m hxy hh =>
    rw [show y-x=(a+y)-(a+x) by ring]
    refine .one (by linarith only [hxy]) ?_
    intro z hz
    exact corner_sound h hp hq (by norm_num)
      (hh (z-a) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  | add _ _ ih jh => exact .add ih jh

def cornerRow (p : Parameters) (k : CenterRange) (i j : ℕ) (w W s θ m : ℝ) :=
  ∀ x ∈ Icc (-w) W, cornerPoint p k i j w W s θ x 4.2 m

theorem corner_row_sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hs : 0 ≤ s) (hc : cornerRow p k i j w W s θ m) : scalarRow p a L q w W s θ m :=
  fun _ hx => corner_sound h hp hq hs (hc _ hx)

structure CornerStages (p : Parameters) (k : CenterRange) (i j : ℕ) : Prop where
  start : ∃ v, OffsetSum p k i j 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : cornerRow p k i j 0.46 0.45 0.093 0.20 0.4830
  two : cornerRow p k i j 0.46 0.45 0.080 0.080 0.6157
  three : cornerRow p k i j 0.38 0.36 0.062 0.062 0.8090
  four : cornerRow p k i j 0.305 0.29 0.050 0.050 0.8916
  five : cornerRow p k i j 0.275 0.26 0.045 0.045 0.9139
  six : cornerRow p k i j 0.265 0.25 0.043 0.043 0.92068

def Tables (p : Parameters) :=
  ∀ k : CenterRange, ∀ i < k.columns, ∀ j < k.rows, CornerStages p k i j

theorem tables_sound (hp : p.σ=5) (hc : Tables p) : Arithmetic p := by
  intro a ha L hL q hq
  obtain ⟨k,i,j,hi,hj,h⟩ := choose_box ha hL
  have H := hc k i hi j hj
  refine ⟨?_,corner_row_sound h hp hq (by norm_num) H.one,
    corner_row_sound h hp hq (by norm_num) H.two,corner_row_sound h hp hq (by norm_num) H.three,
    corner_row_sound h hp hq (by norm_num) H.four,corner_row_sound h hp hq (by norm_num) H.five,
    corner_row_sound h hp hq (by norm_num) H.six⟩
  obtain ⟨v,hv,hv'⟩ := H.start
  exact ⟨v,by simpa only [add_zero] using hv.sound h hp hq,hv'⟩

theorem source_count : CenterRange.early.columns*CenterRange.early.rows+
    CenterRange.middle.columns*CenterRange.middle.rows+
    CenterRange.late.columns*CenterRange.late.rows = 591 := by decide

theorem later_from_tables {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : Tables classical) : LaterOnly classical T :=
  later_from_arithmetic ht h (tables_sound rfl hc)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: CP55MergedIntegral -/
@[expose] public section

-- V14AdjacentPeak.lean
section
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

def extremum (y b c : ℝ) := (y+c-b+Real.sqrt ((y-c+b)^2+4))/2

theorem extremum_eq (y b c : ℝ) :
    0 < extremum y b c-y ∧ 0 < extremum y b c+b-c ∧
    (extremum y b c-y)*(extremum y b c+b-c) = 1 := by
  have h1 := Real.sq_sqrt (show 0 ≤ (y-c+b)^2+4 by positivity)
  have h2 : |y-c+b| < Real.sqrt ((y-c+b)^2+4) := by
    apply (Real.lt_sqrt (abs_nonneg _)).mpr
    rw [sq_abs]
    linarith
  unfold extremum
  obtain ⟨h3,h4⟩ := abs_lt.mp h2
  exact ⟨by linarith,by linarith,by linarith only [h1]⟩

theorem far_peak (hj : G ≤ j) (hJ : t = max G (extremum y b c)) :
    max (j+b-c) 0*exp (j*y-j^2/2) ≤ (t+b-c)*exp (t*y-t^2/2) := by
  obtain ⟨h0,h1,h2⟩ := extremum_eq y b c
  have h3 : extremum y b c ≤ t := by rw [hJ]; exact le_max_right _ _
  have h4 : 0 < t+b-c := by linarith
  have h5 : 1 ≤ (t-y)*(t+b-c) := by
    rw [← h2]
    exact mul_le_mul (by linarith) (by linarith) h1.le (by linarith)
  have h6 : j-t ≤ (t-y)*(t+b-c)*(j-t) := by
    rcases le_total G (extremum y b c) with h|h
    · rw [hJ,max_eq_right h,h2,one_mul]
    exact le_mul_of_one_le_left (by rw [hJ,max_eq_left h]; linarith) h5
  have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (t*y-t^2/2-(j*y-j^2/2))) h4.le
  rw [Real.exp_sub,← mul_div_assoc] at h7
  rw [← le_div_iff₀ (Real.exp_pos _)]
  exact max_le (by linarith only [h7,h6,mul_nonneg h4.le (sq_nonneg (j-t))]) (by positivity)

theorem check_peak (hG : 0 ≤ G) (hM : 0 ≤ M) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hy : y ≤ U) (hz : L ≤ z) (hJ : t = max G (extremum U b c))
    (ht : M*(t+b-c)*exp (t*U-t^2/2) ≤ c*foot B L) :
    ∀ j ≥ G, M*max (j+b-c) 0*exp (j*y-j^2/2) ≤ c*foot B z := by
  intro j hj
  have h₁ := Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hy (hG.trans hj)) (j^2/2))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (le_max_right (j+b-c) 0)).trans (far_peak hj hJ)
  rw [mul_assoc]
  rw [mul_assoc] at ht
  refine ((mul_le_mul_of_nonneg_left h₂ hM).trans ht).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) hB))) hc

theorem rise_anti (hw : 0 < w) (hp : 0 < P) (hq : P ≤ 1) (hD : 4.2 ≤ D)
    (hd : D ≤ d) (V v z : ℝ) : rise P d (2*w) V v z ≤ rise P D (2*w) V v z := by
  let g (x : ℝ) := (max x (z+1)+2*w)*exp (-((max (x-z) 0)^2)/2)
  have h : g d ≤ g D := by
    rcases le_total d (z+1) with h|h
    · unfold g
      rw [max_eq_right h,max_eq_right (hd.trans h)]
      have h1 := pow_le_pow_left₀ (le_max_right (D-z) 0)
        (max_le_max (sub_le_sub_right hd z) le_rfl) 2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    have he : g d = (d+2*w)*Wits.Gaussian.W z d := by
      rw [Wits.Gaussian.W]
      unfold g
      rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ d-z)]
    rw [he]
    exact Local.Scatter.kernel_peak hw hD hd z
  have he (x : ℝ) : rise P x (2*w) V v z =
      ((1-P)/P*exp (((|z|+v)^2+V)/2))*g x := by
    unfold g rise
    rw [mul_mul_mul_comm ((1-P)/P) (exp _) _ (exp _),← Real.exp_add]
    ring_nf
  rw [he,he]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hq) hp.le) (Real.exp_pos _).le)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentGridPrior.lean
section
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

open Geo

def sourceWeight (a x : ℝ) := exp (-x*(2*a+x)/50)
def node (L : ℝ) (n : ℕ) := -L+n/100

theorem sourceWeight_decreases (ha : -a ≤ x) (hx : x ≤ y) :
    sourceWeight a y ≤ sourceWeight a x := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 2*a+x+y)]

theorem window_value (hp : p.σ=5) (hf : Continuous f) (a L q : ℝ) :
    window p a L q f = (∫ x in Ioc (-L) q, f x*sourceWeight a x)*
      (dens p a/p.source.real (Ioc (a-L) (a+q))) := by
  rw [← (window_pdf hp hf a L q).2, ←integral_mul_const,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (-L) q
  · rw [pdf,indicator_of_mem hx,indicator_of_mem hx,shift_density hp,sourceWeight,
      show -a*x/25-x^2/50= -x*(2*a+x)/50 by ring];ring
  simp [pdf,indicator,hx]

theorem grid_partition (hf : Continuous f) (L : ℝ) (n : ℕ) :
    (∫ x in Ioc (-L) (node L n), f x) =
      ∑ i ∈ Finset.range n, ∫ x in Ioc (node L i) (node L (i+1)), f x := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have ha : -L ≤ node L n := le_add_of_nonneg_right (by positivity)
    have hb : node L n ≤ node L (n+1) := by unfold node;push_cast;linarith
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self),Finset.sum_range_succ,ih]

theorem prior_cell (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (ha : L ≤ a)
    (i : ℕ) (hm : ∀ t ∈ Ioc (node L i) (node L (i+1)), f t ≤ U) :
    (∫ x in Ioc (node L i) (node L (i+1)), f x*sourceWeight a x) ≤
      0.01*(U*sourceWeight a (node L i)) := by
  have he : node L (i+1)-node L i = 0.01 := by unfold node; push_cast;ring
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hi : IntegrableOn (fun x => f x*sourceWeight a x) (Ioc (node L i) (node L (i+1))) :=
    ((hf.mul hc).integrableOn_Icc (a:=node L i)
    (b:=node L (i+1))).mono_set Ioc_subset_Icc_self
  have hl : -a ≤ node L i := le_trans (neg_le_neg ha) (le_add_of_nonneg_right (by positivity))
  have hh : (∫ x in Ioc (node L i) (node L (i+1)), f x*sourceWeight a x) ≤
      ∫ _ : ℝ in Ioc (node L i) (node L (i+1)), U*sourceWeight a (node L i) := by
    apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioc
    intro x hx
    exact mul_le_mul (hm x hx) (sourceWeight_decreases hl hx.1.le)
      (Real.exp_pos _).le ((hn x).trans (hm x hx))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith),he] at hh
  exact hh

theorem prior_base_cell (ha : L ≤ a) (i : ℕ) :
    0.01*sourceWeight a (node L (i+1)) ≤
    ∫ x in Ioc (node L i) (node L (i+1)), sourceWeight a x := by
  have he : node L (i+1)-node L i = 0.01 := by unfold node; push_cast;ring
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hl : -a ≤ node L i := le_trans (neg_le_neg ha) (le_add_of_nonneg_right (by positivity))
  have hh : (∫ _ : ℝ in Ioc (node L i) (node L (i+1)), sourceWeight a (node L (i+1))) ≤
      ∫ x in Ioc (node L i) (node L (i+1)), sourceWeight a x := by
    apply setIntegral_mono_on (integrable_const _)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    intro x hx
    exact sourceWeight_decreases (hl.trans hx.1.le) hx.2
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith),he] at hh
  exact hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentWindowGrid.lean
section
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

open Geo
theorem prior_grid (hp : p.σ=5) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ha : L ≤ a) (hL : -L < q) (n : ℕ) (he : node L n=q) (u : ℕ → ℝ)
    (hm : ∀ i ∈ Finset.range n, ∀ t ∈ Ioc (node L i) (node L (i+1)), f t ≤ u i)
    (hU : 0 ≤ U) (h : (∑ i ∈ Finset.range n, u i*sourceWeight a (node L i)) ≤
        U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))) :
    window p a L q f ≤ U := by
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hi : (∫ x in Ioc (-L) q, f x*sourceWeight a x) ≤
      U*(∫ x in Ioc (-L) q, sourceWeight a x) := by
    erw [←he,grid_partition (hf.mul hc),grid_partition hc]
    refine le_trans (Finset.sum_le_sum fun i hi => prior_cell hf hn ha i (hm i hi)) ?_
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.01)) ?_
    rw [mul_left_comm,Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => prior_base_cell ha i) hU
  have hj := window_value hp (continuous_const (y:=(1:ℝ))) a L q
  simp only [one_mul,window_one p a hL] at hj
  rw [window_value hp hf]
  refine (mul_le_mul_of_nonneg_right hi (div_nonneg (gaussianPDFReal_nonneg ..)
    (zone_mass p a hL).le)).trans_eq ?_
  rw [mul_assoc]
  exact (congrArg (U * ·) hj.symm).trans (mul_one U)

def getEdge (L : ℝ) (left : Bool) (i : ℕ) := if left then node L i else node L (i+1)

theorem prior_edge (hp : p.σ=5) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ha : L ≤ a) (hL : -L < q) (n : ℕ) (he : node L n=q) (left : Bool)
    (hm : if left then Antitone f else Monotone f)
    (hU : 0 ≤ U) (h : (∑ i ∈ Finset.range n, f (getEdge L left i)*sourceWeight a (node L i)) ≤
        U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))) :
    window p a L q f ≤ U := by
  refine prior_grid hp hf hn ha hL n he (fun i => f (getEdge L left i)) ?_ hU h
  intro i _ t ht
  cases left
  · exact (show Monotone f from hm) ht.2
  exact (show Antitone f from hm) ht.1.le
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StableCostTail.lean
section

/-! A positive-width outer interval past 10 is covered once for both
noise directions. All prices below use the full Gaussian law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open V11.Swap
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}

theorem cost_large (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hf : ∀ z, f z ≤ 2*|z|+14) (hz : 10 ≤ z) :
    sideCost w D e 4.2 f z ≤ (2*z+14)*(z+z^2/2*(z+3)) := by
  have hz' : 0 ≤ z := by linarith only [hz]
  have h₁ : w^2/4.2 ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ)<4.2)).mpr
    (by linarith only [pow_le_pow_left₀ hw hw' 2])
  have h₂ : 0 ≤ C z := by unfold C; nlinarith only [hz]
  have h₃ : C z ≤ z^2/2 := by unfold C;linarith
  have h₄ : -(z+3) ≤ D-e-w^2/4.2-z := by linarith only [h₁,hD,he]
  have h₅ : max (z-C z*(D-e-w^2/4.2-z)) 0 ≤ z+z^2/2*(z+3) := by
    apply max_le _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₄ h₂,
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ z+3 by positivity)]
  have h₆ := hf z
  rw [abs_of_nonneg hz'] at h₆
  rw [sideCost,if_neg (by linarith only [hz] : ¬z<1),amount,mul_comm]
  exact mul_le_mul h₆ h₅ (le_max_right _ _) (by positivity)

theorem costs_tail (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14) :
    (∫ z in Ioi 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise) < 10^(-12:ℤ) := by
  have hx : Ioi (10:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hi := ((side_integrable hm hf w D e 4.2).mono_set hx).add
    ((side_integrable hn hg w G E 4.2).mono_set hx)
  have h : (∫ z in Ioi 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise) ≤
      ∫ z, 8*V11.Swap.high 9.5 z ∂noise := by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_mono ((integrable_indicator_iff measurableSet_Ioi).mpr hi) ((high_int _).const_mul _)
    intro z
    by_cases hz : z ∈ Ioi (10:ℝ)
    · rw [indicator_of_mem hz]
      have h₁ := cost_large hw hw' hD he (fun z => (le_abs_self _).trans (hf z)) (le_of_lt hz)
      have h₂ := cost_large hw hw' hG hE (fun z => (le_abs_self _).trans (hg z)) (le_of_lt hz)
      change sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ≤ 8*V11.Swap.high 9.5 z
      linarith only [h₁,h₂,lower_debit_point (le_of_lt hz)]
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (high_nn _ _)
  rw [integral_const_mul] at h
  have h' := fourth_small
  norm_num at h' ⊢
  linarith only [h,h']

theorem truncate_costs (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise)+
      (∫ z in Ioi 0, sideCost w G E 4.2 g z ∂noise) <
    (∫ z in Ioc 0 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise)+10^(-12:ℤ) := by
  have hi := side_integrable hm hf w D e 4.2
  have hj := side_integrable hn hg w G E 4.2
  have ha : IntegrableOn (fun z => sideCost w D e 4.2 f z+sideCost w G E 4.2 g z) (Ioi 0) noise := hi.add hj
  rw [←integral_add hi hj,←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 10),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (ha.mono_set (fun _ h => h.1))
      (ha.mono_set (Ioi_subset_Ioi (by norm_num)))]
  exact add_lt_add_right (costs_tail hw hw' hD he hG hE hm hn hf hg) _

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableQuadrature.lean
section

/-! Composite upper sums for both outer debit terms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}

theorem positive_mass (hx : 0 ≤ x) (hy : x ≤ y) :
    noise.real (Ioc x y) ≤ (y-x)*TableBound.bell x := by
  have h : noise.real (Ioc x y) = ∫ z in Ioc x y, TableBound.bell z := by
    have hh : noise.real (Ioc x y) = ∫ _ in Ioc x y, (1:ℝ) ∂noise := by
      rw [setIntegral_const,smul_eq_mul,mul_one]
    rw [hh,←integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ioc x y <;> simp [hz,TableBound.bell]
  rw [h]
  have h₁ := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (show IntegrableOn (fun _ : ℝ => TableBound.bell x) (Ioc x y) volume from
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun _ hz => Geo.bell_order hx hz.1.le)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hy] at h₁
  exact h₁

def noiseNode (δ : ℝ) (i : ℕ) := δ*i

theorem noise_sum (hi : IntegrableOn f (Ioi 0) noise) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i ∈ Finset.range n, 0 ≤ c i ∧
      ∀ z ∈ Ioc (noiseNode δ i) (noiseNode δ (i+1)), f z ≤ c i) :
    (∫ z in Ioc 0 (noiseNode δ n), f z ∂noise) ≤
      ∑ i ∈ Finset.range n, δ*TableBound.bell (noiseNode δ i)*c i := by
  induction n with
  | zero => simp [noiseNode]
  | succ n ih =>
    have h₀ : 0 ≤ noiseNode δ n := by unfold noiseNode;positivity
    have h₁ : noiseNode δ n ≤ noiseNode δ (n+1) := by
      unfold noiseNode
      rw [Nat.cast_succ,mul_add,mul_one]
      linarith only [hδ]
    have h₂ : Ioc (noiseNode δ n) (noiseNode δ (n+1)) ⊆ Ioi 0 :=
      fun _ hz => h₀.trans_lt hz.1
    have h₃ := hc n (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have h₄ := setIntegral_mono_on (hi.mono_set h₂) (integrable_const (c n))
      measurableSet_Ioc h₃.2
    rw [setIntegral_const,smul_eq_mul] at h₄
    rw [Finset.sum_range_succ,←Ioc_union_Ioc_eq_Ioc h₀ h₁,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (fun _ hz => hz.1)) (hi.mono_set h₂)]
    refine add_le_add (ih (fun i h => hc i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp h))))) (h₄.trans ?_)
    have h₅ := positive_mass h₀ h₁
    rw [show noiseNode δ (n+1)-noiseNode δ n=δ by unfold noiseNode;push_cast;ring] at h₅
    exact mul_le_mul_of_nonneg_right h₅ h₃.1

theorem costs_grid (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hN : noiseNode δ n = 10) (c : ℕ → ℝ)
    (hc : ∀ i ∈ Finset.range n, 0 ≤ c i ∧
      ∀ z ∈ Ioc (noiseNode δ i) (noiseNode δ (i+1)),
        sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ≤ c i) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise)+
      (∫ z in Ioi 0, sideCost w G E 4.2 g z ∂noise) <
      (∑ i ∈ Finset.range n, δ*TableBound.bell (noiseNode δ i)*c i)+10^(-12:ℤ) := by
  have hi : IntegrableOn
      (fun z => sideCost w D e 4.2 f z+sideCost w G E 4.2 g z) (Ioi 0) noise :=
    (side_integrable hm hf _ _ _ _).add (side_integrable hn hg _ _ _ _)
  have h := noise_sum hi hδ n c hc
  rw [hN] at h
  exact (truncate_costs hw hw' hD he hG hE hm hn hf hg).trans_le (add_le_add h le_rfl)

theorem debit_nodes : noiseNode 0.002 5000 = 10 := by norm_num [noiseNode]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRangePrices.lean
section

/-! The exterior debit in one of the three center ranges is paid
at common upper bounds on the four prior statistics. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9700000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' : ℝ}

theorem right_nn (hP : 0 < P) (hP' : P ≤ 1) (hD : 4.2 ≤ D) (hB : 0 ≤ B) (V v z : ℝ) :
    0 ≤ rightCost P D B V v z := by
  have hn := sub_nonneg.mpr hP'
  have ht : 0 ≤ max D (z+1) := le_max_of_le_left (by linarith only [hD])
  unfold rightCost rise
  exact le_min (by positivity)
    (mul_nonneg (mul_nonneg (div_nonneg hn hP.le) (add_nonneg ht hB)) (Real.exp_pos _).le)

theorem left_nn (hP : 0 < P) (hB : 0 ≤ B) (U t z : ℝ) :
    0 ≤ leftCost P B U t z := by
  unfold leftCost fallBound
  split
  · exact le_min (by positivity) (by positivity)
  positivity

theorem right_lin (P D B V v z : ℝ) : rightCost P D B V v z ≤ 2*|z|+14 :=
  min_le_left _ _

theorem left_lin (P B U t z : ℝ) : leftCost P B U t z ≤ 2*|z|+14 := by
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem radius_le (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₁' : m₁ ≤ n₁) (h₂' : m₂ ≤ n₂)
    (x : ℝ) : max |x+m₁| |x-m₂| ≤ max |x+n₁| |x-n₂| := by
  have hL : -m₁ ∈ Icc (-n₁) n₂ := ⟨neg_le_neg h₁',by linarith only [h₁,h₂,h₂']⟩
  have hR : m₂ ∈ Icc (-n₁) n₂ := ⟨by linarith only [h₂,h₁,h₁'],h₂'⟩
  rw [←sub_neg_eq_add,abs_sub_comm x (-m₁),abs_sub_comm x m₂]
  exact max_le (center_bound hL x) (center_bound hR x)

theorem panel_anti (hD : 4.2 ≤ D) (hw : 0 ≤ w) (hW : 0 ≤ W) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (h₁' : m₁ ≤ n₁) (h₂' : m₂ ≤ n₂) (hV : V ≤ V') (hF : F ≤ F') (a x : ℝ) :
    panel a w W x n₁ n₂ V' F' D ≤ panel a w W x m₁ m₂ V F D := by
  have hB := add_nonneg hw hW
  have hB' : 0 ≤ (w+W)/2 := by positivity
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hx : 0 ≤ max (W-x) (x+w) := by
    rcases le_total x 0 with h|h
    · exact le_max_of_le_left (sub_nonneg.mpr (h.trans hW))
    exact le_max_of_le_right (add_nonneg h hw)
  have hR (z : ℝ) :=
    fraction_rise (z:=z) hP hP' hD hB le_rfl hV
      ((abs_nonneg _).trans (le_max_left _ _)) (radius_le h₁ h₂ h₁' h₂' x)
  have hL (z : ℝ) := fraction_fall (z:=z) (t:=max x 0) hP hB le_rfl
    (add_nonneg hw h₂) (add_le_add (le_refl w) h₂')
  refine sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hF (by positivity)) _)
    (add_le_add ?_ ?_)
  · exact side_integral_raise hB' le_rfl le_rfl le_rfl (right_meas _ _ _ _ _)
      (right_meas _ _ _ _ _) (right_nn hP hP' hD hB _ _)
      (fun z => min_le_min le_rfl (hR z)) (right_lin _ _ _ _ _)
  refine side_integral_raise hB' le_rfl le_rfl (sub_le_sub_right h₂' x)
      (left_meas _ _ _ _) (left_meas _ _ _ _) (left_nn hP hB _ _) ?_ (left_lin _ _ _ _)
  intro z
  unfold leftCost
  split
  · exact min_le_min le_rfl (hL z)
  exact le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StablePanels.lean
section

/-! For each center range the same four nonnegative ceilings may
be used in the debit comparisons of a given row. The source witnesses
need only be checked at the corresponding fixed corner windows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

def Sources (p : Parameters) (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ v d V F,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    min w (window p A β 2.3 (negative s' θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s' θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s' θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s' θ W w t U m₁ m₂ d ≤ F

theorem Sources.point (h : Sources p k w W s θ U t n₁ n₂ V' F')
    (hi : i < k.columns) (hj : j < k.rows) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (hx : x ∈ Icc (-U) t) (hD : 4.2 ≤ D)
    (hm : m < panel k.start w W x n₁ n₂ V' F' D) : cornerPoint p k i j w W s θ x D m := by
  obtain ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,h₁',h₂',hV',hF',hv,hd,hm₁,hm₂,hV,hF⟩ := h i hi j hj
  exact ⟨m₁,m₂,U,t,v,d,V,F,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,
    hm.trans_le (panel_anti hD hw hW h₁ h₂ h₁' h₂' hV' hF' k.start x)⟩

inductive OutwardSum (k : CenterRange) (n₁ n₂ V F : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y) (hx : 0 ≤ x) (hy : y ≤ 0.45)
      (estimate : ∀ z ∈ Icc x y,
        m < panel k.start 0.46 0.90 z n₁ n₂ V F (4.65-z)) :
      OutwardSum k n₁ n₂ V F x y (m*(y-x))
  | add {x y z v w : ℝ} (left : OutwardSum k n₁ n₂ V F x y v)
      (right : OutwardSum k n₁ n₂ V F y z w) : OutwardSum k n₁ n₂ V F x z (v+w)

theorem OutwardSum.sound (h : OutwardSum k n₁ n₂ V F x y v)
    (hs : Sources p k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F)
    (hi : i < k.columns) (hj : j < k.rows) : OffsetSum p k i j x y v := by
  induction h with
  | one xy hx hy estimate =>
    refine .one xy ?_
    intro z hz
    exact hs.point hi hj (by norm_num) (by norm_num)
      ⟨by linarith only [hx,hz.1],hz.2.trans hy⟩ (by linarith only [hz.2,hy]) (estimate z hz)
  | add _ _ ih jh => exact .add ih jh

def RangeCase (p : Parameters) (k : CenterRange) (w W s θ m : ℝ) :=
  ∃ n₁ n₂ V F, Sources p k w W s θ w W n₁ n₂ V F ∧
    ∀ x ∈ Icc (-w) W, m < panel k.start w W x n₁ n₂ V F 4.2

theorem RangeCase.sound (h : RangeCase p k w W s θ m)
    (hi : i < k.columns) (hj : j < k.rows) (hw : 0 ≤ w) (hW : 0 ≤ W) :
    cornerRow p k i j w W s θ m := by
  obtain ⟨n₁,n₂,V,F,hs,hp⟩ := h
  exact fun x hx => hs.point hi hj hw hW hx le_rfl (hp x hx)

structure Seven (p : Parameters) (k : CenterRange) : Prop where
  start : ∃ n₁ n₂ V F v, Sources p k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    OutwardSum k n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : RangeCase p k 0.46 0.45 0.093 0.20 0.4830
  two : RangeCase p k 0.46 0.45 0.080 0.080 0.6157
  three : RangeCase p k 0.38 0.36 0.062 0.062 0.8090
  four : RangeCase p k 0.305 0.29 0.050 0.050 0.8916
  five : RangeCase p k 0.275 0.26 0.045 0.045 0.9139
  six : RangeCase p k 0.265 0.25 0.043 0.043 0.92068

theorem three_ranges (h : ∀ k : CenterRange, Seven p k) : Tables p := by
  intro k i hi j hj
  have H := h k
  refine ⟨?_,H.one.sound hi hj (by norm_num) (by norm_num),
    H.two.sound hi hj (by norm_num) (by norm_num),H.three.sound hi hj (by norm_num) (by norm_num),
    H.four.sound hi hj (by norm_num) (by norm_num),H.five.sound hi hj (by norm_num) (by norm_num),
    H.six.sound hi hj (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,hs,hv,hv'⟩ := H.start
  exact ⟨v,hv.sound hs hi hj,hv'⟩

theorem later_from_seven {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, Seven classical k) :
    LaterOnly classical T := later_from_tables ht h (three_ranges hc)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRiemann.lean
section

/-! Fixed-source upper sums with the original 1/100 mesh. All
denominator weights are taken at the right-hand rectangle endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t d : ℝ} {k : CenterRange} {i j : ℕ}
variable {f : ℝ → ℝ} {left : Bool}

def MeshBound (a L q : ℝ) (left : Bool) (f : ℝ → ℝ) (U : ℝ) : Prop :=
  ∃ n : ℕ, node L n=q ∧ 0 ≤ U ∧
    (∑ i ∈ Finset.range n, f (getEdge L left i)*sourceWeight a (node L i)) ≤
    U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))

theorem MeshBound.sound (h : MeshBound a L q left f U) (hp : p.σ=5)
    (ha : L ≤ a) (hL : -L < q) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hm : if left then Antitone f else Monotone f) :
    window p a L q f ≤ U := by
  obtain ⟨n,he,hU,hf'⟩ := h
  exact prior_edge hp hf hn ha hL n he left hm hU hf'

theorem MeshBound.mean_lower (h : MeshBound a L q true (negative s θ W) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (negative s θ W) ≤ U :=
  h.sound hp ha hL ((displacement_cont s θ W).neg.max continuous_const) (fun _ => le_max_right _ _)
    (show Antitone (negative s θ W) from
      fun _ _ he => max_le_max (neg_le_neg (displacement_mono hs ht _ he)) le_rfl)

theorem MeshBound.mean_upper (h : MeshBound a L q false (positive s θ W) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (positive s θ W) ≤ U :=
  h.sound hp ha hL ((displacement_cont s θ W).max continuous_const) (fun _ => le_max_right _ _)
    (show Monotone (positive s θ W) from
      fun _ _ he => max_le_max (displacement_mono hs ht _ he) le_rfl)

theorem MeshBound.square_lower (h : MeshBound a L q true (sqL s θ W d) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (sqL s θ W d) ≤ U := by
  apply h.sound hp ha hL (sqL_cont ..) (fun _ => sq_nonneg _)
  change Antitone (sqL s θ W d)
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub (neg_le_neg (displacement_mono hs ht W he)) le_rfl) le_rfl) 2

theorem sqR_increases (hs : 0 ≤ s) (ht : 0 ≤ θ) (W d : ℝ) : Monotone (sqR s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (add_le_add (displacement_mono hs ht W he) le_rfl) le_rfl) 2

theorem MeshBound.square_upper (h : MeshBound a L q false (sqR s θ W d) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (sqR s θ W d) ≤ U :=
  h.sound hp ha hL (sqR_cont ..) (fun _ => sq_nonneg _) (sqR_increases hs ht _ _)

theorem MeshBound.exp_upper (h : MeshBound a L q false (upsilon s θ W w t U m₁ m₂ d) U')
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hb : 0 ≤ t+m₁) :
    window p a L q (upsilon s θ W w t U m₁ m₂ d) ≤ U' := by
  apply h.sound hp ha hL (upsilon_cont ..)
    (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  change Monotone (upsilon s θ W w t U m₁ m₂ d)
  intro x y he
  have hv := cap_mono hb w U m₂ (displacement_mono hs ht W he)
  exact mul_le_mul (Real.exp_le_exp.mpr hv) (sqR_increases hs ht W d he)
    (sq_nonneg _) (Real.exp_pos _).le

def Rectangles (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ v d V F lo hi vl vr fl fr,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    MeshBound A β 2.3 true (negative s' θ W) lo ∧ min w lo ≤ m₁ ∧
    MeshBound α l 5.75 false (positive s' θ W) hi ∧ min W hi ≤ m₂ ∧
    MeshBound A β 2.3 true (sqL s' θ W v) vl ∧
    MeshBound α l 5.75 false (sqR s' θ W v) vr ∧ vl+vr ≤ V ∧
    MeshBound A β 2.3 true (sqL s' θ W d) fl ∧
    MeshBound α l 5.75 false (upsilon s' θ W w t U m₁ m₂ d) fr ∧
    Real.exp (V/2)*(Real.exp (cap0 w t U m₁ m₂)*fl+fr) ≤ F

theorem Rectangles.sound (h : Rectangles k w W s θ U t n₁ n₂ V' F')
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) : Sources p k w W s θ U t n₁ n₂ V' F' := by
  intro i hi j hj
  obtain ⟨m₁,m₂,v,d,V,F,lo,up,vl,vr,fl,fr,h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,
    hlo,hm₁,hup,hm₂,hvl,hvr,hv',hfl,hfr,hf'⟩ := h i hi j hj
  have hL : 0 ≤ rowLength j := by unfold rowLength;positivity
  have hA : 10 ≤ k.col i := by
    have hk : 10 ≤ k.start := by cases k <;> norm_num [CenterRange.start]
    exact hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hJ : j < 21 := hj.trans_le (by cases k <;> decide)
  have hJ' : (j:ℝ) < 21 := by exact_mod_cast hJ
  have hα : rowLength j ≤ k.col i := by unfold rowLength;linarith only [hA,hJ']
  have hβ : rowLength j+0.2 ≤ k.col i+1 := by linarith only [hα]
  have hx : -(rowLength j+0.2) < 2.3 := by linarith only [hL]
  have hy : -rowLength j < 5.75 := by linarith only [hL]
  have hs' := le_min hs (limits k.start).2.2.2.le
  refine ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,
    (min_le_min le_rfl (hlo.mean_lower hp hβ hx hs' ht)).trans hm₁,
    (min_le_min le_rfl (hup.mean_upper hp hα hy hs' ht)).trans hm₂,
    (add_le_add (hvl.square_lower hp hβ hx hs' ht) (hvr.square_upper hp hα hy hs' ht)).trans hv',?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hfl.square_lower hp hβ hx hs' ht) (Real.exp_pos _).le)
    (hfr.exp_upper hp hα hy hs' ht hb)) (Real.exp_pos _).le).trans hf'

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableNoiseEnvelope.lean
section

/-! A rectangle bound for each of the two oriented pulls at both
signs of the noise. In the negative direction z₁ may be negative,
whereas H always bounds the absolute value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 55000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {U t t₀ l h D₀ D₁ e₀ z₁ H v₀ X Y m₁ m₂ : ℝ}

def rightRect (P D B V v z H : ℝ) :=
  min (2*H+14) ((1-P)/P*(max D (z+1)+B)*Real.exp (((H+v)^2+V-(max (D-z) 0)^2)/2))

def leftRect (P B U t z H : ℝ) :=
  if z ≤ 1.9+t then min (2*H+14) (fallBound P B U t z) else 2*H+14

theorem right_rect (hP : 0 < P) (hP' : P ≤ 1) (hB : 0 < B)
    (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (hv : 0 ≤ v) (hv' : v ≤ v₀) (hz : z ≤ z₁) (hz' : |z| ≤ H) :
    rightCost P D B V v z ≤ rightRect P D₀ B V v₀ z₁ H := by
  have h₁ := rise_anti (half_pos hB) hP hP' hD hD' V v z
  rw [show 2*(B/2)=B by ring] at h₁
  have h₂ : 0 ≤ (1-P)/P := div_nonneg (sub_nonneg.mpr hP') hP.le
  have h₃ : 0 ≤ max D₀ (z₁+1)+B :=
    add_nonneg (le_max_of_le_left (by linarith only [hD])) hB.le
  refine min_le_min (by linarith only [hz']) (h₁.trans ?_)
  unfold rise
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (max_le_max le_rfl (add_le_add hz le_rfl)) le_rfl) h₂
  · have hs := pow_le_pow_left₀ (add_nonneg (abs_nonneg z) hv) (add_le_add hz' hv') 2
    have ht := pow_le_pow_left₀ (le_max_right (D₀-z₁) 0)
      (max_le_max (sub_le_sub le_rfl hz) le_rfl) 2
    exact Real.exp_le_exp.mpr (by linarith only [hs,ht])
  · exact (Real.exp_pos _).le
  exact mul_nonneg h₂ h₃

theorem left_rect (hP : 0 < P) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ht : t₀ ≤ t) (hz : z ≤ z₁) (hz' : |z| ≤ H) :
    leftCost P B U t z ≤ leftRect P B U t₀ z₁ H := by
  unfold leftRect
  split
  · rename_i h
    rw [leftCost,if_pos (show z ≤ 1.9+t by linarith only [hz,h,ht])]
    refine min_le_min (by linarith only [hz']) ?_
    unfold fallBound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (add_le_add (by linarith only [hz,ht])
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hz,ht]) le_rfl) hU))
  exact (left_lin ..).trans (by linarith only [hz'])

theorem v_bound (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hx : x ∈ Icc X Y) :
    max |x+m₁| |x-m₂| ≤ max |Y+m₁| |X-m₂| := by
  have hh : x+m₁ ≤ max |Y+m₁| |X-m₂| := (add_le_add hx.2 le_rfl).trans
    ((le_abs_self _).trans (le_max_left _ _))
  have hl : -(x-m₂) ≤ max |Y+m₁| |X-m₂| := (neg_le_neg (sub_le_sub hx.1 le_rfl)).trans
    ((neg_le_abs _).trans (le_max_right _ _))
  exact max_le (abs_le.mpr ⟨by linarith only [hl,h₁,h₂],hh⟩)
    (abs_le.mpr ⟨by linarith only [hl],by linarith only [hh,h₁,h₂]⟩)

theorem c_inc (hl : 0 ≤ l) (hz : z ∈ Ioc l h) :
    C l ≤ C z ∧ C z ≤ C h := by
  have hn := hl.trans hz.1.le
  unfold C
  exact ⟨by linarith only [pow_le_pow_left₀ hl hz.1.le 2],
    by linarith only [pow_le_pow_left₀ hn hz.2 2]⟩

def lowRect (w l h u v : ℝ) :=
  (2*h+2*|C l| *(2*w))*(u+v)+|C l| *(u^2+v^2)

def tallRect (w D e l h u : ℝ) :=
  let t := D-e-w^2/4.2-h
  max (h-min (C l*t) (C h*t)) 0 * u

theorem low_rect (hw : 0 ≤ w) (hl : 0 ≤ l) (hh : h ≤ 1)
    (hz : z ∈ Ioc l h) (hf : ∀ z, 0 ≤ f z) (hu : f z ≤ u) (hv : f (-z) ≤ v) :
    sideCost w D e 4.2 f z ≤ lowRect w l h u v := by
  have hn := hl.trans hz.1.le
  have hn' := hn.trans hz.2
  have h₁ : |C z| ≤ |C l| := by
    have hz' := hz.2.trans hh
    have h₂ : C z ≤ 0 := by unfold C; nlinarith only [hn,hz']
    rw [abs_of_nonpos h₂,abs_of_nonpos ((c_inc hl hz).1.trans h₂)]
    exact neg_le_neg (c_inc hl hz).1
  have h₂ := (hf z).trans hu
  have h₃ := (hf (-z)).trans hv
  have h₄ : (2*z+2*|C z| *(2*w))*(f z+f (-z))+|C z| *(f z^2+f (-z)^2) ≤ lowRect w l h u v := by
    apply add_le_add
    · exact mul_le_mul (add_le_add (by linarith only [hz.2])
        (mul_le_mul_of_nonneg_right (by linarith only [h₁]) (by positivity)))
        (add_le_add hu hv) (add_nonneg (hf _) (hf _)) (by positivity)
    exact mul_le_mul h₁ (add_le_add (pow_le_pow_left₀ (hf _) hu 2)
      (pow_le_pow_left₀ (hf _) hv 2)) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)
  unfold sideCost
  split
  · exact h₄
  rename_i hh'
  have he : z=1 := by linarith only [hh,hh',hz.2]
  refine le_trans ?_ h₄
  rw [he,amount,show C 1=0 by norm_num [C]]
  norm_num
  linarith only [hf 1,hf (-1)]

theorem tall_rect (hl : 1 ≤ l) (hz : z ∈ Ioc l h) (hD : D₀ ≤ D) (he : e ≤ e₀)
    (hf : 0 ≤ f z) (hu : f z ≤ u) :
    sideCost w D e 4.2 f z ≤ tallRect w D₀ e₀ l h u := by
  let t := D₀-e₀-w^2/4.2-h
  have hn := hl.trans hz.1.le
  have hc : 0 ≤ C z := by unfold C; nlinarith only [hn]
  have hi := c_inc (by linarith only [hl]) hz
  have hm : min (C l*t) (C h*t) ≤ C z*t := by
    rcases le_total 0 t with ht|ht
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hi.1 ht)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hi.2 ht)
  have hv := hm.trans (mul_le_mul_of_nonneg_left
    (show t ≤ D-e-w^2/4.2-z by unfold t; linarith only [hD,he,hz.2]) hc)
  rw [sideCost,if_neg (not_lt_of_ge hn)]
  exact mul_le_mul (max_le_max (sub_le_sub hz.2 hv) le_rfl) hu hf (le_max_right _ _)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableDebitRows.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 55000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {U t t₀ l h D₀ D₁ e₀ z₁ H v₀ X Y m₁ m₂ : ℝ}

variable {F : ℝ}

/-- A joint bound both below and above the change of sign at unit noise. -/
def sideRect (w D e l h u v : ℝ) :=
  if h ≤ 1 then lowRect w l h u v else tallRect w D e l h u

theorem side_cell (hw : 0 ≤ w) (hl : 0 ≤ l) (hh : h ≤ 1 ∨ 1 ≤ l)
    (hz : z ∈ Ioc l h) (hD : D₀ ≤ D) (he : e ≤ e₀) (hf : ∀ z, 0 ≤ f z)
    (hu : f z ≤ u) (hv : f (-z) ≤ v) :
    sideCost w D e 4.2 f z ≤ sideRect w D₀ e₀ l h u v := by
  unfold sideRect
  split
  · rename_i ht
    exact low_rect hw hl ht hz hf hu hv
  rename_i ht
  exact tall_rect (hh.resolve_left ht) hz hD he (hf z) hu

def cellUpper (a w W X Y m₁ m₂ V D₀ l h : ℝ) :=
  let P := retainedFraction a
  let B := w+W
  let v₀ := max |Y+m₁| |X-m₂|
  let τ := max X 0
  let ru := rightRect P D₀ B V v₀ h h
  let rv := rightRect P D₀ B V v₀ (-l) h
  let lu := leftRect P B (w+m₂) τ h h
  let lv := leftRect P B (w+m₂) τ (-l) h
  sideRect (B/2) D₀ (Y+w) l h ru rv + sideRect (B/2) (outerGap a+τ) (m₂-X) l h lu lv

theorem cell_bound (hw : 0 < w) (hW : 0 ≤ W) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hx : x ∈ Icc X Y) (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (hl : 0 ≤ l) (hh : h ≤ 1 ∨ 1 ≤ l) (hz : z ∈ Ioc l h) :
    sideCost ((w+W)/2) D (x+w) 4.2
        (rightCost (retainedFraction a) D (w+W) V (max |x+m₁| |x-m₂|)) z+
      sideCost ((w+W)/2) (outerGap a+max x 0) (m₂-x) 4.2
        (leftCost (retainedFraction a) (w+W) (w+m₂) (max x 0)) z ≤
    cellUpper a w W X Y m₁ m₂ V D₀ l h := by
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hB := add_pos_of_pos_of_nonneg hw hW
  have hB' := (half_pos hB).le
  have hv := v_bound h₁ h₂ hx
  have hv' : 0 ≤ max |x+m₁| |x-m₂| := le_max_of_le_left (abs_nonneg _)
  have hU := add_nonneg hw.le h₂
  have ht := max_le_max hx.1 (le_refl (0:ℝ))
  have hz₀ : |z| ≤ h := (abs_of_nonneg (hl.trans hz.1.le)).le.trans hz.2
  have hz₁ : |-z| ≤ h := (abs_neg z).le.trans hz₀
  exact add_le_add
    (side_cell hB' hl hh hz hD' (add_le_add hx.2 le_rfl)
      (right_nn hP hP' (hD.trans hD') hB.le _ _)
      (right_rect hP hP' hB hD hD' hv' hv hz.2 hz₀)
      (right_rect hP hP' hB hD hD' hv' hv (neg_le_neg hz.1.le) hz₁))
    (side_cell hB' hl hh hz (add_le_add le_rfl ht) (sub_le_sub le_rfl hx.1)
      (left_nn hP hB.le _ _)
      (left_rect hP hB.le hU ht hz.2 hz₀)
      (left_rect hP hB.le hU ht (neg_le_neg hz.1.le) hz₁))

theorem node_split (i : ℕ) :
    noiseNode 0.002 (i+1) ≤ 1 ∨ 1 ≤ noiseNode 0.002 i := by
  unfold noiseNode
  rcases lt_or_ge i 500 with h|h
  · left
    have hi : ((i+1:ℕ):ℝ) ≤ 500 := by exact_mod_cast (show i+1 ≤ 500 by omega)
    linarith only [hi]
  right
  have hi : (500:ℝ) ≤ i := by exact_mod_cast h
  linarith only [hi]

def cellPrice (a w W X Y m₁ m₂ V D₀ : ℝ) (i : ℕ) :=
  max (cellUpper a w W X Y m₁ m₂ V D₀ (noiseNode 0.002 i) (noiseNode 0.002 (i+1))) 0

def debit (a w W X Y m₁ m₂ V F D₀ : ℝ) :=
  1-(2+(w+W)*max (W-X) (Y+w))*F -
  ((∑ i ∈ Finset.range 5000, 0.002*TableBound.bell (noiseNode 0.002 i)*
      cellPrice a w W X Y m₁ m₂ V D₀ i)+10^(-12:ℤ))

theorem bounded_panel (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hF : 0 ≤ F)
    (hx : x ∈ Icc X Y) (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (he : Y+w ≤ 2) (hE : m₂-X ≤ 2) :
    debit a w W X Y m₁ m₂ V F D₀ < panel a w W x m₁ m₂ V F D := by
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hB' := add_pos_of_pos_of_nonneg hw hW
  have hG : 4.2 ≤ outerGap a+max x 0 := le_add_of_le_of_nonneg
    (by unfold outerGap;split <;> norm_num) (le_max_right _ _)
  have hsub {A B C D : ℝ} (ab : A ≤ B) (cd : C < D) : A-D < B-C := by linarith only [ab,cd]
  refine hsub
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub le_rfl hx.1)
        (add_le_add hx.2 le_rfl)) hB'.le)) hF) _) ?_
  refine costs_grid (half_pos hB').le (by linarith only [hB]) (hD.trans hD')
    ((add_le_add hx.2 le_rfl).trans he) hG ((sub_le_sub le_rfl hx.1).trans hE)
    (right_meas _ _ _ _ _) (left_meas _ _ _ _) ?_ ?_ (by norm_num : (0:ℝ)<0.002) 5000
    debit_nodes (cellPrice a w W X Y m₁ m₂ V D₀) ?_
  · intro z
    rw [abs_of_nonneg (right_nn hP hP' (hD.trans hD') hB'.le _ _ _)]
    exact right_lin ..
  · intro z
    rw [abs_of_nonneg (left_nn hP hB'.le _ _ _)]
    exact left_lin ..
  intro i _
  exact ⟨le_max_right _ _,fun _ hz => (cell_bound hw hW h₁ h₂ hx hD hD'
    (by unfold noiseNode; positivity) (node_split i) hz).trans (le_max_left _ _)⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFiniteSeven.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

/-- Static prices. The seven rows below share the four upper bounds
over all source windows in a center range. -/
def StaticMesh (k : CenterRange) (w W s θ m : ℝ) (n : ℕ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂+w ≤ 2 ∧ 0 ≤ F ∧
    Rectangles k w W s θ w W n₁ n₂ V F ∧
    ∀ i < n,
      let X := -w+0.005*i
      m ≤ debit k.start w W X (X+0.005) n₁ n₂ V F 4.2

theorem StaticMesh.sound {n : ℕ} (hc : StaticMesh k w W s θ m n)
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hw : 0 < w) (hW : 0 ≤ W)
    (hB : w+W ≤ 2) (hn : 0 < n) (he : W = -w+0.005*n) :
    RangeCase p k w W s θ m := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hL,hF,hR,hc⟩ := hc
  refine ⟨n₁,n₂,V,F,hR.sound hp hs ht,?_⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mesh_cover x (-w) 0.005 n hn hx.1 (hx.2.trans_eq he)
  have hi' : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
  have he' : -w+0.005*i+0.005+w ≤ 2 := by linarith only [hi',he,hB]
  have hL' : n₂-(-w+0.005*i) ≤ 2 := by linarith only [Nat.cast_nonneg (α:=ℝ) i,hL]
  exact (hc i hi).trans_lt (bounded_panel hw hW hB h₁ h₂ hF hx' le_rfl le_rfl he' hL')

def startNode (i : ℕ) : ℝ := 0.005*i

def outgoing (k : CenterRange) (n₁ n₂ V F : ℝ) (i : ℕ) :=
  debit k.start 0.46 0.90 (startNode i) (startNode (i+1)) n₁ n₂ V F (4.65-startNode (i+1))

def StartMesh (k : CenterRange) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    Rectangles k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    0.4934*0.45 ≤ ∑ i ∈ Finset.range 90, outgoing k n₁ n₂ V F i*0.005

theorem start_cell (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hL : n₂ ≤ 2) (hF : 0 ≤ F)
    (k : CenterRange) (V : ℝ) (hi : i < 90) :
    OutwardSum k n₁ n₂ V F (startNode i) (startNode (i+1))
      (outgoing k n₁ n₂ V F i*0.005) := by
  have h₀ : 0 ≤ startNode i := by unfold startNode; positivity
  have hinc : startNode (i+1)-startNode i=0.005 := by unfold startNode; push_cast; ring
  have h₉ : startNode (i+1) ≤ 0.45 := by
    have hi' : ((i+1:ℕ):ℝ) ≤ 90 := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
    unfold startNode
    linarith only [hi']
  rw [←hinc]
  apply OutwardSum.one (by linarith only [hinc]) h₀ h₉
  intro z hz
  exact bounded_panel (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hF hz
    (by linarith only [h₉]) (sub_le_sub le_rfl hz.2)
    (by linarith only [h₉]) (by linarith only [hL,h₀])

theorem start_sum {n : ℕ} (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hL : n₂ ≤ 2) (hF : 0 ≤ F)
    (k : CenterRange) (V : ℝ) (hn : n < 90) :
    OutwardSum k n₁ n₂ V F 0 (startNode (n+1))
      (∑ i ∈ Finset.range (n+1), outgoing k n₁ n₂ V F i*0.005) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,zero_add]
    simpa only [show startNode 0 = 0 by norm_num [startNode]] using start_cell h₁ h₂ hL hF k V hn
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact .add (ih (by omega)) (start_cell h₁ h₂ hL hF k V hn)

structure FiniteSeven (k : CenterRange) : Prop where
  start : StartMesh k
  one : StaticMesh k 0.46 0.45 0.093 0.20 0.4830 182
  two : StaticMesh k 0.46 0.45 0.080 0.080 0.6157 182
  three : StaticMesh k 0.38 0.36 0.062 0.062 0.8090 148
  four : StaticMesh k 0.305 0.29 0.050 0.050 0.8916 119
  five : StaticMesh k 0.275 0.26 0.045 0.045 0.9139 107
  six : StaticMesh k 0.265 0.25 0.043 0.043 0.92068 103

theorem FiniteSeven.sound (h : FiniteSeven k) (hp : p.σ=5) : Seven p k := by
  refine ⟨?_,h.one.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.two.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.three.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.four.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.five.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.six.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hL,hF,hR,havg⟩ := h.start
  have hsum := start_sum (n:=89) h₁ h₂ hL hF k V (by decide)
  rw [show startNode (89+1)=0.45 by norm_num [startNode]] at hsum
  exact ⟨n₁,n₂,V,F,_,hR.sound hp (by norm_num) (by norm_num),hsum,havg⟩

theorem later_from_finite {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, FiniteSeven k) :
    LaterOnly classical T := later_from_seven ht h (fun k => (hc k).sound rfl)

theorem debit_count : (3:ℕ)*(90+182+182+148+119+107+103)*5000 = 13965000 := by decide

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableWideSources.lean
section

/-! Reuse a source estimate at every covered smaller source window.
The comparisons use the same fixed likelihood weights as the base grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t d : ℝ} {k : CenterRange} {i j : ℕ}
variable {f : ℝ → ℝ} {left : Bool}

def WideSource (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  ∃ A α l β, α ≤ k.col i ∧ k.col i+1 ≤ A ∧
    0 ≤ l ∧ l ≤ rowLength j ∧ rowLength j+0.2 ≤ β ∧ β ≤ A ∧ l ≤ α ∧
  ∃ m₁ m₂ v d V F lo hi vl vr fl fr,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    MeshBound A β 2.3 true (negative s' θ W) lo ∧ min w lo ≤ m₁ ∧
    MeshBound α l 5.75 false (positive s' θ W) hi ∧ min W hi ≤ m₂ ∧
    MeshBound A β 2.3 true (sqL s' θ W v) vl ∧
    MeshBound α l 5.75 false (sqR s' θ W v) vr ∧ vl+vr ≤ V ∧
    MeshBound A β 2.3 true (sqL s' θ W d) fl ∧
    MeshBound α l 5.75 false (upsilon s' θ W w t U m₁ m₂ d) fr ∧
    Real.exp (V/2)*(Real.exp (cap0 w t U m₁ m₂)*fl+fr) ≤ F

theorem WideSource.sound (h : WideSource k w W s θ U t n₁ n₂ V' F')
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) : Sources p k w W s θ U t n₁ n₂ V' F' := by
  intro i hi j hj
  obtain ⟨A,α,l,β,ha,hA,hl,hL,hM,hβ,hα,m₁,m₂,v,d,V,F,lo,up,vl,vr,fl,fr,
    h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,hlo,hm₁,hup,hm₂,hvl,hvr,hv',hfl,hfr,hf'⟩ := h i hi j hj
  let s' := min s (boundSlope k.start)
  have hs' : 0 ≤ s' := le_min hs (limits k.start).2.2.2.le
  have hx : -β < 2.3 := by linarith only [hl,hL,hM]
  have hy : -l < 5.75 := by linarith only [hl]
  have hleft : Cell p (k.col i+1) (rowLength j+0.2) 2.3 A l α β :=
    ⟨hp,by linarith only [hl,hL],hl,hA,by linarith only [ha],hM,
      by linarith only [hL],le_rfl,by norm_num⟩
  have hright : Cell p (k.col i) (rowLength j) 5.75 A l α β :=
    ⟨hp,hl.trans hL,hl,by linarith only [hA],ha,by linarith only [hM],hL,by norm_num,le_rfl⟩
  have hneg : Antitone (negative s' θ W) :=
    fun _ _ he => max_le_max (neg_le_neg (displacement_mono hs' ht W he)) le_rfl
  have hpos : Monotone (positive s' θ W) :=
    fun _ _ he => max_le_max (displacement_mono hs' ht W he) le_rfl
  have hsL (v : ℝ) : Antitone (sqL s' θ W v) :=
    fun _ _ he => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub (neg_le_neg (displacement_mono hs' ht W he)) le_rfl) le_rfl) 2
  have hUp : Monotone (upsilon s' θ W w t U m₁ m₂ d) := by
    intro x y he
    have hu := cap_mono hb w U m₂ (displacement_mono hs' ht W he)
    exact mul_le_mul (Real.exp_le_exp.mpr hu) (sqR_increases hs' ht W d he)
      (sq_nonneg _) (Real.exp_pos _).le
  have hsl := mul_le_mul_of_nonneg_left hL hs'
  refine ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,hn₁,hn₂,hV,hF,
    ⟨hv.1,hv.2.trans hsl⟩,⟨hd.1,hd.2.trans hsl⟩,?_,?_,?_,?_⟩
  · exact (min_le_min le_rfl ((hleft.low hneg
      ((displacement_cont s' θ W).neg.max continuous_const)).trans
      (hlo.mean_lower hp hβ hx hs' ht))).trans hm₁
  · exact (min_le_min le_rfl ((hright.high hpos
      ((displacement_cont s' θ W).max continuous_const)).trans
      (hup.mean_upper hp hα hy hs' ht))).trans hm₂
  · exact (add_le_add
      ((hleft.low (hsL v) (sqL_cont ..)).trans (hvl.square_lower hp hβ hx hs' ht))
      ((hright.high (sqR_increases hs' ht W v) (sqR_cont ..)).trans
        (hvr.square_upper hp hα hy hs' ht))).trans hv'
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((hleft.low (hsL d) (sqL_cont ..)).trans
      (hfl.square_lower hp hβ hx hs' ht)) (Real.exp_pos _).le)
    ((hright.high hUp (upsilon_cont ..)).trans (hfr.exp_upper hp hα hy hs' ht hb)))
    (Real.exp_pos _).le).trans hf'

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableAdaptive.lean
section

/-! Unequal displacement intervals. The same finite debit estimates may
be used on large windows when the distance to the threshold allows it. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

inductive PriceTree (k : CenterRange) (w W m n₁ n₂ V F : ℝ) : ℝ → ℝ → Prop
  | leaf {x y : ℝ} (e : y+w ≤ 2) (E : n₂-x ≤ 2)
      (h : m ≤ debit k.start w W x y n₁ n₂ V F 4.2) :
      PriceTree k w W m n₁ n₂ V F x y
  | join {x y z : ℝ} (l : PriceTree k w W m n₁ n₂ V F x y)
      (r : PriceTree k w W m n₁ n₂ V F y z) : PriceTree k w W m n₁ n₂ V F x z

theorem PriceTree.sound (h : PriceTree k w W m n₁ n₂ V F x y)
    (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2)
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hF : 0 ≤ F) (hz : z ∈ Icc x y) :
    m < panel k.start w W z n₁ n₂ V F 4.2 := by
  induction h with
  | leaf e E h => exact h.trans_lt (bounded_panel hw hW hB h₁ h₂ hF hz le_rfl le_rfl e E)
  | @join x y t l r ih jh =>
    rcases le_total z y with hy|hy
    · exact ih ⟨hz.1,hy⟩
    exact jh ⟨hy,hz.2⟩

inductive AverageTree (k : CenterRange) (n₁ n₂ V F : ℝ) : ℝ → ℝ → ℝ → Prop
  | leaf {x y m : ℝ} (xy : x < y) (hx : 0 ≤ x) (hy : y ≤ 0.45)
      (h : m ≤ debit k.start 0.46 0.90 x y n₁ n₂ V F (4.65-y)) :
      AverageTree k n₁ n₂ V F x y (m*(y-x))
  | join {x y z v w : ℝ} (l : AverageTree k n₁ n₂ V F x y v)
      (r : AverageTree k n₁ n₂ V F y z w) : AverageTree k n₁ n₂ V F x z (v+w)

theorem AverageTree.sound (h : AverageTree k n₁ n₂ V F x y v)
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (he : n₂ ≤ 2) (hF : 0 ≤ F) :
    OutwardSum k n₁ n₂ V F x y v := by
  induction h with
  | leaf xy hx hy h =>
    refine .one xy hx hy ?_
    intro z hz
    exact h.trans_lt (bounded_panel (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hF hz
      (by linarith only [hy]) (sub_le_sub le_rfl hz.2)
      (by linarith only [hy]) (by linarith only [he,hx]))
  | join _ _ ih jh => exact .add ih jh

def BranchTest (k : CenterRange) (w W s θ m : ℝ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ F ∧
    WideSource k w W s θ w W n₁ n₂ V F ∧ PriceTree k w W m n₁ n₂ V F (-w) W

theorem BranchTest.sound (hc : BranchTest k w W s θ m)
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2) :
    RangeCase p k w W s θ m := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hF,hR,hc⟩ := hc
  exact ⟨n₁,n₂,V,F,hR.sound hp hs ht,fun _ hx => hc.sound hw hW hB h₁ h₂ hF hx⟩

structure Adaptive (k : CenterRange) : Prop where
  start : ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    WideSource k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    AverageTree k n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : BranchTest k 0.46 0.45 0.093 0.20 0.4830
  two : BranchTest k 0.46 0.45 0.080 0.080 0.6157
  three : BranchTest k 0.38 0.36 0.062 0.062 0.8090
  four : BranchTest k 0.305 0.29 0.050 0.050 0.8916
  five : BranchTest k 0.275 0.26 0.045 0.045 0.9139
  six : BranchTest k 0.265 0.25 0.043 0.043 0.92068

theorem Adaptive.sound (h : Adaptive k) (hp : p.σ=5) : Seven p k := by
  refine ⟨?_,h.one.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.two.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.three.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.four.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.five.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.six.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,h₁,h₂,he,hF,hR,ha,havg⟩ := h.start
  exact ⟨n₁,n₂,V,F,v,hR.sound hp (by norm_num) (by norm_num),ha.sound h₁ h₂ he hF,havg⟩

theorem later_from_adaptive {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, Adaptive k) :
    LaterOnly classical T := later_from_seven ht h (fun k => (hc k).sound rfl)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end
