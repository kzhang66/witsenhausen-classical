/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14InlineTransferRow

public import WitsBenchmark.V13ActTriangle_T_M

public import WitsBenchmark.V14InlineTransferTilt






/- Source module: V14InlineTransferRadii -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Fine

theorem packet_rate {b F M r k : ℝ} (h₁ : rad b ≤ r) (hk : 0 ≤ k)
    (h₂ : 0.16/F+1/M ≤ k^2) :
    packetError b F M ≤ 1.2e-7+r*k := by
  exact add_le_add le_rfl (mul_le_mul h₁ (Real.sqrt_le_iff.mpr ⟨hk,h₂⟩) (Real.sqrt_nonneg _)
    ((show 0 ≤ rad b by unfold rad;positivity).trans h₁))

theorem pass_radii :
    rad 0 ≤ 4.8203e-11 ∧ rad 2.1503250588 ≤ 3.833e-12 ∧ rad 2.1557988283 ≤ 2.807e-12 := by
  unfold rad
  refine ⟨?_,?_,?_⟩ <;>
    rw [add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff] <;> norm_num

theorem packet_rates :
    packetError 0 1.05e-10 8.05e-11 ≤ 6e-6 ∧
    packetError 0 5.55e-16 3.378e-16 ≤ 0.002748 ∧
    packetError 2.1503250588 5.55e-16 3.378e-16 ≤ 0.000219 ∧
    packetError 2.1557988283 5.55e-16 3.378e-16 ≤ 0.000161 := by
  obtain ⟨h₀,h₁,h₂⟩ := pass_radii
  refine ⟨?_,?_,?_,?_⟩
  · exact (packet_rate (k:=118094) h₀ (by norm_num) (by norm_num)).trans (by norm_num)
  · exact (packet_rate (k:=56996666) h₀ (by norm_num) (by norm_num)).trans (by norm_num)
  · exact (packet_rate (k:=56996666) h₁ (by norm_num) (by norm_num)).trans (by norm_num)
  exact (packet_rate (k:=56996666) h₂ (by norm_num) (by norm_num)).trans (by norm_num)

theorem start_bounds :
    5.1e-8+rad 0/sqrt 1.05e-10 ≤ 4.76e-6 ∧
    5.1e-8+rad 0/sqrt 5.55e-16 ≤ 0.002047 := by
  have h₁ : 1.024e-5 ≤ sqrt 1.05e-10 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : 2.355e-8 ≤ sqrt 5.55e-16 := Real.le_sqrt_of_sq_le (by norm_num)
  constructor <;> rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)] <;>
    linarith only [h₁,h₂,pass_radii.1]

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferJensen -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {V W : Ω → ℝ}

theorem product_bound (hv : MemLp V 2 ν) (hw : MemLp W 2 ν) :
    |∫ x, V x*W x ∂ν| ≤ sqrt (∫ x, V x^2 ∂ν)*sqrt (∫ x, W x^2 ∂ν) := by
  have he : ⟪hv.toLp V,hw.toLp W⟫ = ∫ x, V x*W x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,hw.coeFn_toLp] with x hx hy
    rw [hx,hy,mul_comm]
    exact RCLike.inner_apply _ _
  rw [← he,← Real.norm_eq_abs,← V13.Tail.norm_any hv,← V13.Tail.norm_any hw,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

variable [IsProbabilityMeasure ν]

theorem mean_sq (hv : MemLp V 2 ν) :
    |∫ x, V x ∂ν| ≤ sqrt (∫ x, V x^2 ∂ν) := by
  simpa using product_bound hv (memLp_const (1:ℝ))

theorem exp_lower (hv : Integrable V ν) (he : Integrable (fun x => exp (V x)) ν) :
    exp (∫ x, V x ∂ν) ≤ ∫ x, exp (V x) ∂ν := by
  let a := ∫ x, V x ∂ν
  have hi : Integrable (fun x => V x-a+1) ν := (hv.sub (integrable_const a)).add (integrable_const 1)
  have hh := integral_mono (hi.const_mul (exp a)) he (fun x => by
    show exp a*(V x-a+1) ≤ exp (V x)
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos a).le)
    rw [← exp_add,add_sub_cancel])
  have hu : Integrable (fun x => V x-a) ν := hv.sub (integrable_const a)
  rw [integral_const_mul,integral_add hu (integrable_const 1),
    integral_sub hv (integrable_const a)] at hh
  simpa [a] using hh

theorem mean_error {e : ℝ} (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e) :
    |(∫ x, V x ∂ν)-(∫ x, W x ∂ν)| ≤ e ∧
    sqrt (∫ x, V x^2 ∂ν) ≤ sqrt (∫ x, W x^2 ∂ν)+e := by
  constructor
  · rw [← integral_sub (hv.integrable (by norm_num)) (hw.integrable (by norm_num))]
    exact (mean_sq (hv.sub hw)).trans hd
  have h := V13.Tail.rms_triangle (f:=V) (g:=W) (h:=fun _ => 0)
    (hv.sub hw) (hw.sub (memLp_const 0))
  simpa only [sub_zero] using h.trans ((add_le_add hd le_rfl).trans_eq (add_comm ..))

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferPosterior_M -/
@[expose] public section

/-! ### V14InlineTransferPosterior -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {V W : Ω → ℝ} {z e : ℝ}

theorem avg_A (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e) (hz : 0 ≤ z)
    (ha : Integrable (fun x => A z (V x)) ν) :
    exp (z*((∫ x, W x ∂ν)-e)-(sqrt (∫ x, W x^2 ∂ν)+e)^2/2) ≤
      ∫ x, A z (V x) ∂ν := by
  have hs := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hf := hv.integrable (by norm_num)
  have hh := mean_error hv hw hd
  refine le_trans ?_ (exp_lower ((hf.const_mul z).sub (hs.div_const 2)) ha)
  rw [Real.exp_le_exp]
  rw [integral_sub (hf.const_mul _) (hs.div_const _),integral_const_mul,integral_div]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh.1).1 hz,(Real.sqrt_le_iff.mp hh.2).2]

theorem ratio_eq (ν : Measure Ω) (V : Ω → ℝ) (z α : ℝ)
    (ha : Integrable (fun x => A z (V x)) ν)
    (hn : Integrable (fun x => N z (V x)) ν)
    (hv : 0 < ∫ x, A z (V x) ∂ν) :
    (∫ x, (α+V x)*Gaussian.W (α+z) (α+V x) ∂ν) /
      (∫ x, Gaussian.W (α+z) (α+V x) ∂ν) =
      α + (∫ x, N z (V x) ∂ν) / (∫ x, A z (V x) ∂ν) := by
  have he (x : Ω) :
      Gaussian.W (α+z) (α+V x) = exp (-(z^2)/2)*A z (V x) := by
    unfold Gaussian.W A
    rw [← exp_add]
    congr 1
    ring
  have hf (x : Ω) : (α+V x)*(exp (-(z^2)/2)*A z (V x)) =
      exp (-(z^2)/2)*(α*A z (V x)+N z (V x)) := by unfold N;ring
  simp_rw [he,hf]
  rw [integral_const_mul,integral_const_mul,
    integral_add (ha.const_mul α) hn,integral_const_mul]
  field_simp [hv.ne']

theorem mix_lower {m : ℝ} (hv : MemLp V 2 ν) (hm : (∫ x, V x ∂ν)=m) (y : ℝ)
    (ha : Integrable (fun x => Gaussian.W y (V x)) ν) :
    exp (-(∫ x, (V x-m)^2 ∂ν)/2)*Gaussian.W y m ≤ ∫ x, Gaussian.W y (V x) ∂ν := by
  have hf := hv.integrable (by norm_num)
  have ht := hv.sub (memLp_const m)
  have hi : Integrable (fun x => (V x-m)^2) ν :=
    (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hr : Integrable (fun x => (m-y)*(V x-m)) ν :=
    (hf.sub (integrable_const m)).const_mul _
  let F := fun x => (V x-m)^2 + 2*((m-y)*(V x-m)) + (y-m)^2
  have hF : Integrable F ν := (hi.add (hr.const_mul 2)).add (integrable_const _)
  have he (x : Ω) : Gaussian.W y (V x) = exp (-(F x)/2) := by
    unfold Gaussian.W F; congr 1; ring
  simp_rw [he] at ha ⊢
  refine le_trans ?_ (exp_lower (hF.neg.div_const 2) ha)
  rw [Gaussian.W,← exp_add,Real.exp_le_exp]
  have hi' : Integrable (fun x => (V x-m)^2 + 2*((m-y)*(V x-m))) ν :=
    hi.add (hr.const_mul 2)
  simp only [F,Pi.neg_apply]
  rw [integral_div,integral_neg,integral_add hi' (integrable_const _),
    integral_add hi (hr.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hf (integrable_const _),hm]
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero]
  apply le_of_eq;ring

end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferTaylor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {V W : Ω → ℝ} {z v w l u M e : ℝ}

theorem taylor_N (hv : v ∈ Icc l u) (hw : w ∈ Icc l u)
    (hh : ∀ y ∈ Icc l u, |N₂ z y| ≤ M) :
    N z v ≤ N z w + |N₁ z w| * |v-w| + M/2*(v-w)^2 := by
  let f := fun x => -N z x
  have hf (x : ℝ) : HasDerivAt f (-N₁ z x) x := (N_deriv z x).neg
  have he : deriv f = fun x => -N₁ z x := funext fun x => (hf x).deriv
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w+t*(v-w) ∈ Icc l u := by
    constructor
    · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hv.1),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hw.1)]
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hv.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hw.2)]
  have h := Variation.phase (j:=f) (d:=w) (s:=v) (c:= -M) (e:= |N₁ z w|)
    (by
      intro t h
      have hd := (N₁_deriv z (w+t*(v-w))).neg
      erw [he,hd.deriv]
      exact ⟨(hf _).differentiableAt,hd.differentiableAt,
        neg_le_neg ((le_abs_self _).trans (hh _ (ht t h)))⟩)
    (by rw [he,abs_neg])
  unfold f at h
  rw [sq_abs] at h
  linarith only [h]

theorem avg_N (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e)
    (hi : Integrable (fun x => N z (V x)) ν) (hj : Integrable (fun x => N z (W x)) ν)
    (hm : MemLp (fun x => N₁ z (W x)) 2 ν)
    (hh : ∀ y ∈ Icc l u, |N₂ z y| ≤ M) (hn : 0 ≤ M)
    (hs : ∀ᵐ x ∂ν, V x ∈ Icc l u ∧ W x ∈ Icc l u) :
    (∫ x, N z (V x) ∂ν) ≤ (∫ x, N z (W x) ∂ν) +
      e*sqrt (∫ x, N₁ z (W x)^2 ∂ν) + M/2*e^2 := by
  have h₁ : MemLp (fun x => |N₁ z (W x)|) 2 ν := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have h₂ : MemLp (fun x => |V x - W x|) 2 ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hv.sub hw).norm
  have h₃ : Integrable (fun x => |N₁ z (W x)| * |V x-W x|) ν := h₁.integrable_mul h₂
  have h₄ : Integrable (fun x => (V x-W x)^2) ν :=
    (memLp_two_iff_integrable_sq (hv.sub hw).aestronglyMeasurable).mp (hv.sub hw)
  have h₅ := integral_mono_ae hi ((hj.add h₃).add (h₄.const_mul (M/2))) (by
    filter_upwards [hs] with x hx
    exact taylor_N hx.1 hx.2 hh)
  simp only [Pi.add_apply] at h₅
  have h₆ : Integrable (fun x => N z (W x)+|N₁ z (W x)| * |V x-W x|) ν := hj.add h₃
  rw [integral_add h₆ (h₄.const_mul _),integral_add hj h₃,integral_const_mul] at h₅
  refine h₅.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · have hm' := product_bound h₁ h₂
    simp only [sq_abs] at hm'
    exact (le_abs_self _).trans (hm'.trans (by rw [mul_comm e];gcongr))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hd).2 (by positivity)

end Wits.Gaussian.V14.InlineTransfer
end
end
end

/- Source module: V14InlineTransferPacketData -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V W : Ω → ℝ} {z l u e m s n d H a k : ℝ}

structure PacketData (ν : Measure Ω) (V W : Ω → ℝ) (l u e : ℝ) : Prop where
  v : Measurable V
  w : Measurable W
  range : ∀ᵐ x ∂ν, V x ∈ Icc l u ∧ W x ∈ Icc l u
  err : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e

theorem compose_sq {f : ℝ → ℝ} (hc : Continuous f) (hv : Measurable V)
    (hr : ∀ᵐ x ∂ν, V x ∈ Icc l u) : MemLp (fun x => f (V x)) 2 ν := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn hc.continuousOn
  apply (memLp_const C).mono (hc.measurable.comp hv).aestronglyMeasurable
  filter_upwards [hr] with x hx
  exact (hC _ hx).trans (le_abs_self _)

theorem PacketData.moments (h : PacketData ν V W l u e) :
    MemLp V 2 ν ∧ MemLp W 2 ν := by
  refine ⟨compose_sq (l:=l) (u:=u) continuous_id h.v ?_, compose_sq (l:=l) (u:=u) continuous_id h.w ?_⟩
  · exact h.range.mono (fun _ hx => hx.1)
  exact h.range.mono (fun _ hx => hx.2)

def posterior (ν : Measure Ω) (V : Ω → ℝ) (α y : ℝ) :=
  (∫ x, (α+V x)*Gaussian.W y (α+V x) ∂ν) /
    (∫ x, Gaussian.W y (α+V x) ∂ν)

def tiltPrice (z m s n d H e : ℝ) :=
  (n+e*d+H/2*e^2) * exp (z*(e-m)+(s+e)^2/2)

theorem posterior_bound (hp : PacketData ν V W l u e)
    (hm : m ≤ ∫ x, W x ∂ν) (hs : sqrt (∫ x, W x^2 ∂ν) ≤ s)
    (hn : (∫ x, N z (W x) ∂ν) ≤ n) (hd : sqrt (∫ x, N₁ z (W x)^2 ∂ν) ≤ d)
    (hh : ∀ w ∈ Icc l u, |N₂ z w| ≤ H)
    (hz : 0 ≤ z) (hn₀ : 0 ≤ n) (hH : 0 ≤ H) (ha : a+z = k) :
    posterior ν V a k ≤ a + tiltPrice z m s n d H e := by
  have hr : ∀ᵐ x ∂ν, V x ∈ Icc l u := hp.range.mono (fun _ hx => hx.1)
  have ht : ∀ᵐ x ∂ν, W x ∈ Icc l u := hp.range.mono (fun _ hx => hx.2)
  have hi : Integrable (fun x => A z (V x)) ν :=
    (compose_sq (f:=A z) (by unfold A;fun_prop) hp.v hr).integrable (by norm_num)
  have hj : Integrable (fun x => N z (V x)) ν :=
    (compose_sq (f:=N z) (by unfold N A;fun_prop) hp.v hr).integrable (by norm_num)
  have hk : Integrable (fun x => N z (W x)) ν :=
    (compose_sq (f:=N z) (by unfold N A;fun_prop) hp.w ht).integrable (by norm_num)
  have hw : MemLp (fun x => N₁ z (W x)) 2 ν :=
    compose_sq (f:=N₁ z) (by unfold N₁ A;fun_prop) hp.w ht
  have hV := hp.moments.1
  have hW := hp.moments.2
  have he := (Real.sqrt_nonneg _).trans hp.err
  have hd₀ := (Real.sqrt_nonneg _).trans hd
  have hl : exp (-(z*(e-m)+(s+e)^2/2)) ≤ ∫ x, A z (V x) ∂ν := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (avg_A hV hW hp.err hz hi)
    linarith only [mul_le_mul_of_nonneg_left hm hz,
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) he) (add_le_add hs le_rfl) 2]
  have h₀ := (exp_pos _).trans_le hl
  unfold posterior
  rw [← ha,ratio_eq ν V z a hi hj h₀,tiltPrice]
  apply add_le_add le_rfl
  have hu : (∫ x, N z (V x) ∂ν) ≤ n+e*d+H/2*e^2 :=
    (avg_N hV hW hp.err hj hk hw hh hH hp.range).trans
      (add_le_add (add_le_add hn (mul_le_mul_of_nonneg_left hd he)) le_rfl)
  apply le_trans (div_le_div_of_nonneg_right hu h₀.le)
  rw [← inv_inv (exp _),← div_eq_mul_inv,← exp_neg]
  exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) hl

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

def ceiling₁ (e : ℝ) := 44.609 + tiltPrice (47-44.609) (-0.000422) 0.01704 0.00044 1.008 32 e
def ceiling₂ (e : ℝ) := 44.609 + tiltPrice (53-44.609) (-0.000422) 0.01704 0.002551 1.098 7300 e

theorem table_6 :
    ceiling₁ 0.002748 ≤ 44.6124 ∧ ceiling₂ 0.002748 ≤ 44.6431 ∧
    ceiling₁ 0.000219 ≤ 44.6097 ∧ ceiling₂ 0.000219 ≤ 44.6120 ∧
    ceiling₁ 0.000161 ≤ 44.6097 ∧ ceiling₂ 0.000161 ≤ 44.6119 := by
  unfold ceiling₁ ceiling₂ tiltPrice
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [exp_bound (x:= (47-44.609)*(0.002748-(-0.000422))+
      (0.01704+0.002748)^2/2) 7776 100781 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (53-44.609)*(0.002748-(-0.000422))+
      (0.01704+0.002748)^2/2) 26796 102716 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (47-44.609)*(0.000219-(-0.000422))+
      (0.01704+0.000219)^2/2) 1682 100169 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (53-44.609)*(0.000219-(-0.000422))+
      (0.01704+0.000219)^2/2) 5528 100555 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (47-44.609)*(0.000161-(-0.000422))+
      (0.01704+0.000161)^2/2) 1542 100155 100000 (by decide) (by norm_num) (by decide +kernel)]
  linarith only [exp_bound (x:= (53-44.609)*(0.000161-(-0.000422))+
    (0.01704+0.000161)^2/2) 5040 100506 100000 (by decide) (by norm_num) (by decide +kernel)]

theorem table_5 :
    35.90+tiltPrice (44.59-35.90) (-0.000265) 0.022 0.00489 1.20 13000 6e-6 < 35.96 ∧
    (0.022+6e-6:ℝ)^2 < 0.0006 ∧ (0.000476:ℝ) ≤ 0.022^2 := by
  refine ⟨?_,by norm_num,by norm_num⟩
  unfold tiltPrice
  linarith only [exp_bound (x:= (44.59-35.90)*(6e-6-(-0.000265))+
    (0.022+6e-6)^2/2) 3000 101 100 (by decide) (by norm_num) (by decide +kernel)]

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferDensity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {y α r m c l u : ℝ}

def density (ν : Measure Ω) (V : Ω → ℝ) (m y : ℝ) :=
  m*unitFactor*(∫ x, Gaussian.W y (V x) ∂ν)

omit [IsProbabilityMeasure ν] in
theorem posterior_eq (hv : Measurable V) (α : ℝ) :
    posterior ν V α = post (ν.map (fun x => α+V x)) := by
  have h : Measurable (fun x => α+V x) := by fun_prop
  funext y
  have hm : Measurable (fun u => u * Gaussian.W y u) := measurable_id.mul (Wcont y).measurable
  rw [posterior,post,M,Z,integral_map h.aemeasurable hm.aestronglyMeasurable,
    integral_map h.aemeasurable (Wcont y).aestronglyMeasurable]

theorem posterior_mono (hv : Measurable V) (α : ℝ) :
    Monotone (posterior ν V α) := by
  have h : Measurable (fun x => α+V x) := by fun_prop
  letI : IsProbabilityMeasure (ν.map (fun x => α+V x)) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  rw [posterior_eq hv]
  exact post_mono _

theorem variance_bound (hv : MemLp V 2 ν) :
    (∫ x, ((α+V x)-(α+∫ x, V x ∂ν))^2 ∂ν) ≤ ∫ x, V x^2 ∂ν := by
  have hh := hv.integrable (by norm_num)
  have hf := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  let a := ∫ x, V x ∂ν
  have h₁ (x : Ω) : ((α+V x)-(α+a))^2 = V x^2 - 2*a*V x + a^2 := by ring
  change (∫ x, ((α+V x)-(α+a))^2 ∂ν) ≤ _
  simp_rw [h₁]
  have ht : Integrable (fun x => V x^2 - 2*a*V x) ν := hf.sub (hh.const_mul _)
  rw [integral_add ht (integrable_const _),integral_sub hf (hh.const_mul _),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  unfold a
  linarith only [sq_nonneg (∫ x, V x ∂ν)]

theorem density_lower (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hr : (∫ x, V x ∂ν)=r)
    (hc : (∫ x, (V x-r)^2 ∂ν) ≤ c) (y : ℝ) :
    m*(1-c/2)*unitFactor*Gaussian.W y r ≤ density ν V m y := by
  have hi : Integrable (fun x => Gaussian.W y (V x)) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Wcont y).comp_aestronglyMeasurable hv.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Wpos _ _)]
      exact Wle _ _
  have hh : 1-c/2 ≤ exp (-(∫ x, (V x-r)^2 ∂ν)/2) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [hc]
  unfold density
  rw [show m*(1-c/2)*unitFactor*Gaussian.W y r = m*unitFactor*((1-c/2)*Gaussian.W y r) by ring]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh (Wpos _ _).le).trans
    (mix_lower hv hr y hi)) (mul_nonneg hm norm_pos.le)

theorem density5 (hv : MemLp V 2 ν) (hm : 8.05e-11 ≤ m) (hy : 38 ≤ y)
    (hr : 35.90+(∫ x, V x ∂ν) ∈ Icc (35.898:ℝ) 35.901)
    (hc : (∫ x, V x^2 ∂ν) < 0.0006) :
    0.9997*8.04e-11*unitFactor*Gaussian.W y 35.898 ≤ density ν (fun x => 35.90+V x) m y := by
  have h₀ := hv.integrable (by norm_num)
  have hi : (∫ x, 35.90+V x ∂ν) = 35.90+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) h₀];simp
  refine le_trans ?_ (density_lower ((memLp_const 35.90).add hv) (by linarith only [hm])
    hi ((variance_bound (α:=35.90) hv).trans hc.le) y)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hm]) norm_pos.le)
    ?_ (Wpos _ _).le (mul_nonneg (by linarith only [hm]) norm_pos.le)
  unfold Gaussian.W
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (show 0 ≤ y-(35.90+∫ x, V x ∂ν) by linarith only [hy,hr.2])
    (sub_le_sub le_rfl hr.1) 2]

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V W : Ω → ℝ} {e b l u r s : ℝ}

structure Row6 (ν : Measure Ω) (W : Ω → ℝ) : Prop where
  mean : (∫ x, W x ∂ν) ∈ Icc (-0.000422:ℝ) (-0.000269)
  variance : (∫ x, W x^2 ∂ν) ≤ 0.01704^2
  n₁ : (∫ x, N (47-44.609) (W x) ∂ν) ≤ 0.00044
  n₂ : (∫ x, N (53-44.609) (W x) ∂ν) ≤ 0.002551
  d₁ : sqrt (∫ x, N₁ (47-44.609) (W x)^2 ∂ν) ≤ 1.008
  d₂ : sqrt (∫ x, N₁ (53-44.609) (W x)^2 ∂ν) ≤ 1.098

def row6Checks (b e l u r s : ℝ) :=
  packetError b 5.55e-16 3.378e-16 ≤ e ∧
  l ≤ 44.608578-e ∧ 44.608731+e ≤ u ∧
  ceiling₁ e ≤ r ∧ ceiling₂ e ≤ s

theorem passes :
    row6Checks 0 0.002748 44.6058 44.6115 44.6124 44.6431 ∧
    row6Checks 2.1503250588 0.000219 44.6083 44.6090 44.6097 44.6120 ∧
    row6Checks 2.1557988283 0.000161 44.6084 44.6089 44.6097 44.6119 := by
  obtain ⟨_,a,b,c⟩ := packet_rates
  obtain ⟨u,v,w,x,y,z⟩ := table_6
  exact ⟨⟨a,by norm_num,by norm_num,u,v⟩,⟨b,by norm_num,by norm_num,w,x⟩,
    ⟨c,by norm_num,by norm_num,y,z⟩⟩

theorem row_6 (hp : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h : Row6 ν W) (hr : row6Checks b e l u r s) :
    44.609+(∫ x, V x ∂ν) ∈ Icc l u ∧ (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2 ∧
    posterior ν V 44.609 47 ≤ r ∧ posterior ν V 44.609 53 ≤ s := by
  obtain ⟨he,hl,hu,hr,hs⟩ := hr
  have hd : PacketData ν V W (-0.119) 0.591 e := ⟨hp.v,hp.w,hp.range,hp.err.trans he⟩
  have ht := mean_error hp.moments.1 hp.moments.2 hd.err
  have hm : sqrt (∫ x, W x^2 ∂ν) ≤ 0.01704 := Real.sqrt_le_iff.mpr ⟨by norm_num,h.variance⟩
  refine ⟨?_,(Real.sqrt_le_iff.mp (ht.2.trans (add_le_add hm le_rfl))).2,?_,?_⟩
  · constructor <;> linarith only [hl,hu,(abs_le.mp ht.1).1,(abs_le.mp ht.1).2,h.mean.1,h.mean.2]
  · exact le_trans (posterior_bound hd h.mean.1 hm h.n₁ h.d₁
      (fun _ hw => (N_bound6 hw).1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hr
  exact le_trans (posterior_bound hd h.mean.1 hm h.n₂ h.d₂
    (fun _ hw => (N_bound6 hw).2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hs

theorem row_5 (hp : PacketData ν V W (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (hm : (∫ x, W x ∂ν) ∈ Icc (-0.000265:ℝ) (-0.000229))
    (hv : (∫ x, W x^2 ∂ν) ≤ 0.000476)
    (hn : (∫ x, N (44.59-35.90) (W x) ∂ν) ≤ 0.00489)
    (hk : sqrt (∫ x, N₁ (44.59-35.90) (W x)^2 ∂ν) ≤ 1.20) :
    35.90+(∫ x, V x ∂ν) ∈ Icc (35.898:ℝ) 35.901 ∧
    (∫ x, V x^2 ∂ν) < 0.0006 ∧ posterior ν V 35.90 44.59 < 35.96 := by
  have hd : PacketData ν V W (-0.60) 0.60 6e-6 := ⟨hp.v,hp.w,hp.range,hp.err.trans packet_rates.1⟩
  have ht := mean_error hp.moments.1 hp.moments.2 hd.err
  have hs : sqrt (∫ x, W x^2 ∂ν) ≤ 0.022 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hv.trans table_5.2.2⟩
  refine ⟨?_,(Real.sqrt_le_iff.mp (ht.2.trans (add_le_add hs le_rfl))).2.trans_lt table_5.2.1,?_⟩
  · constructor <;> linarith only [(abs_le.mp ht.1).1,(abs_le.mp ht.1).2,hm.1,hm.2]
  exact lt_of_le_of_lt (posterior_bound hd hm.1 hs hn hk (fun _ hw => N_bound5 hw)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) table_5.1

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZEnvFifth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V W : ℝ → ℝ} {m y z : ℝ}

structure Row5 (ν : Measure ℝ) (W : ℝ → ℝ) : Prop where
  mean : (∫ x, W x ∂ν) ∈ Icc (-0.000265:ℝ) (-0.000229)
  variance : (∫ x, W x^2 ∂ν) ≤ 0.000476
  n : (∫ x, N (44.59-35.90) (W x) ∂ν) ≤ 0.00489
  d : sqrt (∫ x, N₁ (44.59-35.90) (W x)^2 ∂ν) ≤ 1.20

def P (z : ℝ) := if z ≤ 47 then 0.9997*8.04e-11*unitFactor*Gaussian.W z 35.898 else 0

theorem P_pos (hz : z ≤ 47) : 0 < P z := by
  rw [P,if_pos hz]
  exact mul_pos (mul_pos (by norm_num) norm_pos) (Wpos _ _)

theorem P_step (hy : 38 ≤ y) (hyz : y ≤ z) (hz : z ≤ 47) : P z ≤ P y := by
  rw [P,P,if_pos hz,if_pos (hyz.trans hz)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) norm_pos.le)
  unfold Gaussian.W
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (show 0 ≤ y-35.898 by linarith only [hy])
    (sub_le_sub hyz le_rfl) 2]

theorem fifth (hp : PacketData ν V W (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (h : Row5 ν W) (hm : 8.05e-11 ≤ m) (hy : 38 ≤ y) (hyz : y ≤ z) :
    let f := density ν (fun x => 35.9 + V x) m y
    let g := posterior ν V 35.9 y
    (35.9+(∫ x, V x ∂ν) ≤ 35.901) ∧
      0 < f ∧ P z ≤ f ∧ g ≤ 36.5 ∧ (z < 44.59 → g ≤ 35.96) := by
  intro f g
  obtain ⟨hr,hc,ht⟩ := row_5 hp h.mean h.variance h.n h.d
  have hh := density5 hp.moments.1 hm hy hr hc
  rw [show (35.90:ℝ)=35.9 by norm_num] at hh hr ht
  have hf : 0 < f := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 0.9997 * 8.04e-11) norm_pos) (Wpos y 35.898)) hh
  refine ⟨hr.2,hf,?_,?_,fun hz =>
    ((posterior_mono hp.v _ (by linarith only [hyz,hz] : y ≤ 44.59)).trans ht.le)⟩
  · by_cases hz : z ≤ 47
    · have hp' := P_step hy hyz hz
      conv_rhs at hp' => rw [P,if_pos (hyz.trans hz)]
      exact hp'.trans hh
    rw [P,if_neg hz]
    exact hf.le
  have hs : Measurable (fun x => 35.9 + V x) := measurable_const.add hp.v
  letI : IsProbabilityMeasure (ν.map (fun x => 35.9 + V x)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  unfold g
  rw [posterior_eq hp.v]
  apply Packet.post_upper
  apply (ae_map_iff hs.aemeasurable measurableSet_Iic).mpr
  filter_upwards [hp.range] with x hx
  linarith only [hx.1.2]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferMix_M -/
@[expose] public section

/-! ### V14InlineTransferMix -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {a y r m c l u : ℝ}

theorem gaussian_min (hr : r ∈ Icc l u) (y : ℝ) :
    min (Gaussian.W y l) (Gaussian.W y u) ≤ Gaussian.W y r := by
  unfold Gaussian.W
  rcases le_total y r with h|h
  · apply (min_le_right ..).trans
    rw [Real.exp_le_exp]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_sub hr.2 (le_refl y)) 2]
  apply (min_le_left ..).trans
  rw [Real.exp_le_exp]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub (le_refl y) hr.1) 2]

theorem density6 (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hc : c ≤ 2)
    (hr : a+(∫ x, V x ∂ν) ∈ Icc l u) (hs : (∫ x, V x^2 ∂ν) ≤ c) (y : ℝ) :
    m*(1-c/2)*unitFactor*min (Gaussian.W y l) (Gaussian.W y u) ≤
      density ν (fun x => a+V x) m y := by
  have h₀ := hv.integrable (by norm_num)
  have hi : (∫ x, a+V x ∂ν) = a+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) h₀];simp
  refine le_trans ?_ (density_lower ((memLp_const a).add hv) hm
    hi ((variance_bound (α:=a) hv).trans hs) y)
  exact mul_le_mul_of_nonneg_left (gaussian_min hr y)
    (mul_nonneg (mul_nonneg hm (by linarith only [hc])) norm_pos.le)

theorem mixture {P B f g t h k i H L : ℝ}
    (hP : 0 < P) (hf : P ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) (hB : g ≤ B)
    (hh : h ≤ L) (hi : i ≤ L) (hk : k ≤ H) (hL : L ≤ H) :
    (f*h+g*k+t*i)/(f+g+t) ≤ H-(H-L)*P/(P+B) := by
  have hb : 0 ≤ B := hg.trans hB
  have hu : 0 < f+g+t := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hP.trans_le hf) hg) ht
  have hs : P*g ≤ (f+t)*B := mul_le_mul (hf.trans (le_add_of_nonneg_right ht))
    hB hg (by linarith only [ht,hf,hP])
  have hv : f*h+g*k+t*i ≤ f*L+g*H+t*L := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hh (hP.le.trans hf)) (mul_le_mul_of_nonneg_left hk hg))
    (mul_le_mul_of_nonneg_left hi ht)
  refine le_trans (div_le_div_of_nonneg_right hv hu.le) ?_
  rw [div_le_iff₀ hu,sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity : 0 < P+B)]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hL)]

theorem mixture_simple {f g t h k i H : ℝ}
    (hf : 0 < f) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hh : h ≤ H) (hi : i ≤ H) (hk : k ≤ H) :
    (f*h+g*k+t*i)/(f+g+t) ≤ H := by
  rw [div_le_iff₀ (by positivity : 0 < f+g+t)]
  linarith only [mul_le_mul_of_nonneg_left hh hf.le,
    mul_le_mul_of_nonneg_left hi ht,mul_le_mul_of_nonneg_left hk hg]

end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferUpper -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {y α r m c l u : ℝ}

theorem exp_second {z B : ℝ} (hb : 0 ≤ B) (hz : z ≤ B) :
    exp z ≤ 1+z+exp B/2*z^2 := by
  let f := fun x => x-exp x
  have he : deriv f = fun x => 1-exp x := by
    funext x
    exact ((hasDerivAt_id' x).sub (Real.hasDerivAt_exp x)).deriv
  have h := Variation.phase (j:=f) (d:=0) (s:=z) (c:= -exp B) (e:=0)
    (by
      intro t ht
      have hp := (Real.hasDerivAt_exp (0+t*(z-0))).const_sub 1
      rw [he,hp.deriv]
      refine ⟨((hasDerivAt_id' _).sub (Real.hasDerivAt_exp _)).differentiableAt,
        hp.differentiableAt,neg_le_neg (exp_le_exp.mpr ?_)⟩
      linarith only [mul_le_mul_of_nonneg_left hz ht.1,mul_le_mul_of_nonneg_right ht.2 hb])
    (by simp [he])
  simp only [f,sub_zero,exp_zero,sq_abs] at h
  linarith only [h]

def allowance : ℝ := 6.62^2*exp (0.123*6.62)/2

theorem envelope {x : ℝ} (hx : -0.123 ≤ x-r) (hr : r-y ∈ Icc (0:ℝ) 6.62) :
    Gaussian.W y x ≤ Gaussian.W y r*(1+(y-r)*(x-r)+allowance*(x-r)^2) := by
  have hb : (y-r)*(x-r) ≤ 0.123*6.62 := by
    linarith only [mul_le_mul_of_nonneg_left hx hr.1,hr.2]
  have hh := exp_second (by norm_num : (0:ℝ) ≤ 0.123*6.62) hb
  have ht := pow_le_pow_left₀ hr.1 hr.2 2
  refine le_trans (b:=Gaussian.W y r * exp ((y-r)*(x-r))) ?_
    (mul_le_mul_of_nonneg_left (hh.trans ?_) (Wpos _ _).le)
  · unfold Gaussian.W
    rw [← exp_add,exp_le_exp]
    linarith only [sq_nonneg (x-r)]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right ht
    (mul_nonneg (exp_pos (0.123*6.62)).le (sq_nonneg (x-r)))]

theorem density_upper (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hr : (∫ x, V x ∂ν)=r)
    (hc : (∫ x, (V x-r)^2 ∂ν) ≤ c) (hx : ∀ᵐ x ∂ν, -0.123 ≤ V x-r)
    (hy : r-y ∈ Icc (0:ℝ) 6.62) :
    density ν V m y ≤ m*unitFactor*Gaussian.W y r*(1+c*allowance) := by
  have hi : Integrable (fun x => Gaussian.W y (V x)) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Wcont y).comp_aestronglyMeasurable hv.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Wpos _ _)]
      exact Wle _ _
  have ht := hv.sub (memLp_const r)
  have hs : Integrable (fun x => (V x-r)^2) ν :=
    (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hf := hv.integrable (by norm_num)
  have hl : Integrable (fun x => (y-r)*(V x-r)) ν := (hf.sub (integrable_const r)).const_mul _
  have hq : Integrable (fun x => 1+(y-r)*(V x-r)) ν := (integrable_const 1).add hl
  have hh := integral_mono_ae hi ((hq.add (hs.const_mul allowance)).const_mul (Gaussian.W y r))
    (hx.mono fun _ h => envelope h hy)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hq (hs.const_mul _),integral_add (integrable_const _) hl,
    integral_const_mul,integral_const_mul,integral_sub hf (integrable_const _),hr] at hh
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero] at hh
  unfold density
  rw [mul_assoc (m*unitFactor)]
  apply mul_le_mul_of_nonneg_left (hh.trans ?_) (mul_nonneg hm norm_pos.le)
  apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
  rw [mul_comm c]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by unfold allowance; positivity))

end Wits.Gaussian.V14.InlineTransfer
end
end
end

/- Source module: V14InlineTransferZEnvSixth_M -/
@[expose] public section

/-! ### V14InlineTransferZEnvSixth -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V W : ℝ → ℝ}
variable {a b e l u r s m p q y z t : ℝ}

structure Valid (b e l u r s : ℝ) : Prop where
  check : row6Checks b e l u r s
  min : 44.59 ≤ l
  max : u ≤ 44.612
  error : (0.01704+e)^2 ≤ 2
  mean₁ : 36.5 ≤ r
  mean₂ : 36.5 ≤ s

theorem mesh :
    Valid 0 0.002748 44.6058 44.6115 44.6124 44.6431 ∧
    Valid 2.1503250588 0.000219 44.6083 44.6090 44.6097 44.6120 ∧
    Valid 2.1557988283 0.000161 44.6084 44.6089 44.6097 44.6119 := by
  refine ⟨⟨passes.1,?_,?_,?_,?_,?_⟩,⟨passes.2.1,?_,?_,?_,?_,?_⟩,
    ⟨passes.2.2,?_,?_,?_,?_,?_⟩⟩ <;> norm_num

def B (q e l z : ℝ) := q*unitFactor*Gaussian.W z l*(1+(0.01704+e)^2*allowance)
def D (p e l u a z : ℝ) :=
  p*(1-(0.01704+e)^2/2)*unitFactor*min (Gaussian.W a u) (Gaussian.W z l)

theorem minimum (ht : t ∈ Icc l u) (hy : y ∈ Icc a z) :
    min (Gaussian.W a u) (Gaussian.W z l) ≤ Gaussian.W y t := by
  unfold Gaussian.W
  rcases le_total y t with h|h
  · apply (min_le_left ..).trans
    rw [exp_le_exp]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub ht.2 hy.1) 2]
  apply (min_le_right ..).trans
  rw [exp_le_exp]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hy.2 ht.1) 2]

theorem sixth_D (hv : MemLp V 2 ν) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (hc : (0.01704+e)^2 ≤ 2) (hr : 44.609+(∫ x, V x ∂ν) ∈ Icc l u)
    (hs : (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2) (hy : y ∈ Icc a z) :
    D p e l u a z ≤ density ν (fun x => 44.609+V x) m y := by
  have hi : (∫ x, 44.609+V x ∂ν) = 44.609+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) (hv.integrable (by norm_num))];simp
  refine le_trans ?_ (density_lower ((memLp_const 44.609).add hv) (hp.trans hm.1)
    hi ((variance_bound (α:=44.609) hv).trans hs) y)
  have hn : 0 ≤ 1-(0.01704+e)^2/2 := by linarith only [hc]
  have hh := mul_le_mul_of_nonneg_right hm.1 hn
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh norm_pos.le) (minimum hr hy)
    (le_min (Wpos _ _).le (Wpos _ _).le)
    (mul_nonneg (mul_nonneg (hp.trans hm.1) hn) norm_pos.le)

theorem sixth_B (hv : MemLp V 2 ν) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (hl : 44.59 ≤ l) (hu : u ≤ 44.612) (hr : 44.609+(∫ x, V x ∂ν) ∈ Icc l u)
    (hs : (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2) (hx : ∀ᵐ x ∂ν, -0.119 ≤ V x)
    (hy : 38 ≤ y) (hyz : y ≤ z) (hz : z < 44.59) :
    density ν (fun x => 44.609+V x) m y ≤ B q e l z := by
  have hi : (∫ x, 44.609+V x ∂ν) = 44.609+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) (hv.integrable (by norm_num))];simp
  have h₁ : (∀ᵐ x ∂ν, -0.123 ≤ (44.609+V x)-(44.609+∫ x, V x ∂ν)) := by
    filter_upwards [hx] with x h
    linarith only [h,hr.2,hu]
  have h₂ : (44.609+∫ x, V x ∂ν)-y ∈ Icc (0:ℝ) 6.62 := by
    constructor <;> linarith only [hy,hyz,hz,hr.1,hl,hr.2,hu]
  refine le_trans (density_upper ((memLp_const 44.609).add hv) (hp.trans hm.1) hi
    ((variance_bound (α:=44.609) hv).trans hs) h₁ h₂) ?_
  have h₃ : Gaussian.W y (44.609+∫ x, V x ∂ν) ≤ Gaussian.W z l := by
    unfold Gaussian.W
    apply exp_le_exp.mpr
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (hz.le.trans hl)) (sub_le_sub hr.1 hyz) 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hm.2 norm_pos.le) h₃ (Wpos _ _).le
    (mul_nonneg ((hp.trans hm.1).trans hm.2) norm_pos.le)) (by unfold allowance;positivity)

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZEnvSource -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {T : ℝ → ℝ} {A : Set ℝ} {a b y : ℝ}

def group (A : Set ℝ) := ProbabilityTheory.cond classical.source A
def estimate (A : Set ℝ) (T : ℝ → ℝ) := post ((group A).map T)
def weight (A : Set ℝ) (T : ℝ → ℝ) := density (group A) T (classical.source.real A)

theorem normal (hA : classical.source A ≠ 0) (f : ℝ → ℝ) :
    classical.source.real A*unitFactor*(∫ x, f x ∂group A) =
      ∫ x in A, unitFactor*f x ∂classical.source := by
  have hp := ENNReal.toReal_pos hA (measure_ne_top _ _)
  rw [group,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,Measure.real,
    ENNReal.toReal_inv,integral_const_mul,mul_comm (classical.source A).toReal,
    ←mul_assoc,mul_assoc unitFactor,mul_inv_cancel₀ hp.ne',mul_one]

theorem weight_eq (hA : classical.source A ≠ 0) (T : ℝ → ℝ) (y : ℝ) :
    weight A T y = ∫ x in A, unitFactor*Gaussian.W y (T x) ∂classical.source :=
  normal hA _

theorem weighted (hA : classical.source A ≠ 0) (hm : Measurable T) (y : ℝ) :
    0 < weight A T y ∧ weight A T y*estimate A T y =
      ∫ x in A, unitFactor*(T x*Gaussian.W y (T x)) ∂classical.source := by
  letI : IsProbabilityMeasure (group A) := cond_isProbabilityMeasure hA
  letI : IsProbabilityMeasure ((group A).map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : Measurable (fun v => v*Gaussian.W y v) := measurable_id.mul (Wcont y).measurable
  have hh : weight A T y = classical.source.real A*unitFactor*Z ((group A).map T) y := by
    rw [Z,integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable]
    rfl
  have hz := Zpos ((group A).map T) y
  rw [hh]
  refine ⟨mul_pos (mul_pos (ENNReal.toReal_pos hA (measure_ne_top _ _)) norm_pos) hz,?_⟩
  rw [estimate,post,mul_assoc,mul_div_cancel₀ _ hz.ne',M,
    integral_map hm.aemeasurable hv.aestronglyMeasurable]
  exact normal hA _

theorem sum_three (ha : -49.4 ≤ a) (hb : a ≤ b) (hc : b ≤ 49.4)
    {f : ℝ → ℝ} (hi : Integrable f classical.source) :
    (∫ x in Icc (-49.4) 49.4, f x ∂classical.source) =
      (∫ x in Ioc a b, f x ∂classical.source) +
      (∫ x in Ioc b 49.4, f x ∂classical.source) +
      ∫ x in Icc (-49.4) a, f x ∂classical.source := by
  have he : Icc (-49.4:ℝ) 49.4 = Icc (-49.4) a ∪ Ioc a 49.4 := by
    ext x
    simp only [mem_Icc,mem_Ioc,mem_union]
    constructor
    · intro h
      exact (le_or_gt x a).imp (fun h' => ⟨h.1,h'⟩) (fun h' => ⟨h',h.2⟩)
    rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact ⟨h,h'.trans (hb.trans hc)⟩
    exact ⟨ha.trans h.le,h'⟩
  have hd : Disjoint (Icc (-49.4) a) (Ioc a 49.4) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1
  rw [he,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,
    ←Ioc_union_Ioc_eq_Ioc hb hc,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn,add_comm]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end
end
