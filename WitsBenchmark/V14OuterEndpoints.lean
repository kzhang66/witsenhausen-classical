/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathPairBound
public import WitsBenchmark.V14OuterMass13
public import Wits.Channel

public import WitsBenchmark.V13EndFlowLeibniz

public import WitsBenchmark.V14OuterArc_M

public import WitsBenchmark.V14OuterWideNear




public import WitsBenchmark.V14OuterGrid
public import WitsBenchmark.V14BridgeCoreBox

public import WitsBenchmark.V14OuterWindows

/- Source module: V14OuterSources -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
open V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable [IsFiniteMeasure μ]
def offsetMoment (μ : Measure Ω) (U V : Ω → ℝ) (a y c : ℝ) :=
  avg μ U V (factor y c a)

variable {W : ℝ}

theorem bound_inside (h : Data μ U V M) {c z : ℝ} (hy : |y-c| ≤ z)
    (hu : ∀ᵐ x ∂μ, |current U V a x-c| ≤ W) :
    μ.real univ*gauss (z+W) ≤ mass μ U V a y ∧
    |offsetMoment μ U V a y c| ≤ W*mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg
  constructor
  · rw [←smul_eq_mul,←integral_const]
    exact integral_mono_ae (integrable_const _) hi (hu.mono fun x hx => likelihood_lower hy hx)
  · rw [←integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (hi.const_mul _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right hx (bell_pos _ _ _).le


theorem bound_outside (h : Data μ U V M) {c z D₀ : ℝ} (hy : |y-c| ≤ z)
    (hW : 0 ≤ W) (hz : z ≤ 2.3) (hD : 5.39 ≤ D₀) (hu : ∀ᵐ x ∂μ, D₀ ≤ |current U V a x-c|) :
    mass μ U V a y ≤ μ.real univ * gauss (D₀-z) ∧
    |offsetMoment μ U V a y c| ≤ (D₀+W)*(μ.real univ * gauss (D₀-z)) := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg
  rw [←smul_eq_mul (μ.real univ),←integral_const,←integral_const_mul]
  constructor
  · refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [hu] with x hx
    exact (likelihood_upper hy hW hz hD hx).1
  · refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (integrable_const _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact (likelihood_upper hy hW hz hD hx).2

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
open V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}
structure Bands (μ : Measure Ω) (ν : ι → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    (U V : Ω → ℝ) (M a : ℝ) (J : ι → Set ℝ) (D₀ : ι → ι → ℝ) (W : ι → ℝ) : Prop where
  split : μ = ∑ i, ν i
  data : ∀ i, Data (ν i) U V M
  support : ∀ i, ∀ᵐ x ∂ν i, current U V a x ∈ J i
  radius : ∀ i, ∃ m, ∀ u ∈ J i, |u-m| ≤ W i / 2
  mid : ∀ i, ∀ u ∈ J i, ∀ v ∈ J i, (u+v)/2 ∈ J i
  distant : ∀ i j, j ≠ i → ∀ u ∈ J i, ∀ v ∈ J j, 5.39 ≤ D₀ i j ∧ D₀ i j ≤ |v-u|

  widths : ∀ i, W i = 0.42 ∨ W i = 0.52

variable {W : ι → ℝ}

theorem band_diameter {u v m W : ℝ} (hu : |u-m| ≤ W/2) (hv : |v-m| ≤ W/2) :
    |v-u| ≤ W := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith

omit [DecidableEq ι] in
theorem sum_avg (hs : μ = ∑ i, ν i) (h : ∀ i, Data (ν i) U V M)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    avg μ U V f = ∑ i, avg (ν i) U V f := by
  unfold avg
  rw [hs]
  exact integral_finsetSum_measure (fun i _ => average_integrable (h i) hf)

omit [DecidableEq ι] in
theorem cover (h : Bands μ ν U V M a J D₀ W) :
    ∀ᵐ x ∂μ, ∃ i, current U V a x ∈ J i := by
  rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff]
  exact fun i => (h.support i).mono (fun _ hx => ⟨i,hx⟩)

theorem cell_sums (h : Bands μ ν U V M a J D₀ W) (i : ι) (y c : ℝ) :
    mass μ U V a y = mass (ν i) U V a y +
      ∑ j ∈ Finset.univ.erase i, mass (ν j) U V a y ∧
    offsetMoment μ U V a y c = offsetMoment (ν i) U V a y c +
      ∑ j ∈ Finset.univ.erase i, offsetMoment (ν j) U V a y c := by
  unfold mass offsetMoment
  constructor
  · rw [sum_avg h.split h.data (by unfold bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  · rw [sum_avg h.split h.data (by unfold factor bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm


end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}
variable {W : ι → ℝ}

def weights (ν : ι → Measure Ω) (i : ι) := (ν i).real univ

omit [DecidableEq ι] in
theorem Bands.width_pos (h : Bands μ ν U V M a J D₀ W) (i : ι) : 0 ≤ W i := by
  rcases h.widths i with h|h <;> linarith

omit [DecidableEq ι] in
theorem compare_remote (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) {j : ι} (hj : j ≠ i) :
    mass (ν j) U V a y ≤ likelihood (weights ν) D₀ W z i j * mass (ν i) U V a y ∧
    |offsetMoment (ν j) U V a y c| ≤
      ((D₀ i j+W i)*likelihood (weights ν) D₀ W z i j)*mass (ν i) U V a y := by
  obtain ⟨m,hm⟩ := h.radius i
  have hi := (bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    band_diameter (hm _ hc) (hm _ hx))).1
  have hh := h.distant i j hj c hc
  haveI : NeZero (ν j) := ⟨(h.data j).nonzero⟩
  obtain ⟨x,hx⟩ := (h.support j).exists
  have hd := (hh _ hx).1
  have he := bound_outside (h.data j) hy (h.width_pos i) hz hd
    ((h.support j).mono fun _ hu => (hh _ hu).2)
  have hl : 0 ≤ likelihood (weights ν) D₀ W z i j :=
    likelihood_nonneg (positive_mass (h.data i)).le (positive_mass (h.data j)).le
  have hq : (ν j).real univ * gauss (D₀ i j-z) ≤
      likelihood (weights ν) D₀ W z i j * mass (ν i) U V a y :=
    (likelihood_ratio (weights ν) D₀ W z i j (positive_mass (h.data i))).le.trans
      (mul_le_mul_of_nonneg_left hi hl)
  rw [mul_assoc (D₀ i j+W i)]
  exact ⟨he.1.trans hq,he.2.trans (mul_le_mul_of_nonneg_left hq
    (by linarith only [hd,h.width_pos i]))⟩

theorem remote_sums (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) :
    0 ≤ mass μ U V a y-mass (ν i) U V a y ∧
    mass μ U V a y-mass (ν i) U V a y ≤ odds (weights ν) D₀ W z i*mass (ν i) U V a y ∧
    |offsetMoment μ U V a y c| ≤ height (weights ν) D₀ W z i * mass (ν i) U V a y := by
  let S := Finset.univ.erase i
  obtain ⟨m,hm'⟩ := h.radius i
  have hi := bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    band_diameter (hm' _ hc) (hm' _ hx))
  obtain ⟨hm,hn⟩ := cell_sums h i y c
  rw [hm,add_sub_cancel_left,hn]
  refine ⟨Finset.sum_nonneg (fun j _ => (mass_pos (h.data j) _ _).le),?_,?_⟩
  · rw [odds,Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => (compare_remote h hc hy hz (Finset.mem_erase.mp hj).1).1
  · rw [height,add_mul,Finset.sum_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add hi.2 ?_
    have hn' : |∑ j ∈ S, offsetMoment (ν j) U V a y c| ≤
        ∑ j ∈ S, |offsetMoment (ν j) U V a y c| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun j => offsetMoment (ν j) U V a y c)
    exact hn'.trans (Finset.sum_le_sum fun j hj =>
      (compare_remote h hc hy hz (Finset.mem_erase.mp hj).1).2)

variable [IsFiniteMeasure μ]

theorem control_density (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) :
    |V13.FixedPath.post μ U V a y-c| ≤ height (weights ν) D₀ W z i ∧
      0 ≤ (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ∧
      (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ≤ odds (weights ν) D₀ W z i := by
  obtain ⟨hp,hq,hr⟩ := remote_sums h hc hy hz
  have hm := mass_pos (h.data i) a y
  have hn := lt_of_lt_of_le hm (sub_nonneg.mp hp)
  refine ⟨?_,div_nonneg hp hm.le,(div_le_iff₀ hm).mpr hq⟩
  have hu : V13.FixedPath.post μ U V a y-c = offsetMoment μ U V a y c/mass μ U V a y := by
    unfold V13.FixedPath.post offsetMoment
    rw [shift_first hμ y a c,sub_div,mul_div_cancel_right₀ _ hn.ne']
  rw [hu,abs_div,abs_of_pos hn]
  have hh : 0 ≤ height (weights ν) D₀ W z i :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hr) hm
  exact (div_le_iff₀ hn).mpr (hr.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) hh))

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterChannel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow
variable {μ : Measure ℝ} {S h : ℝ → ℝ}

theorem conditional_expectation (hs : Measurable S) (y : ℝ) :
    post (μ.map S) y = (∫ x, S x * gauss (y-S x) ∂μ)/(∫ x, gauss (y-S x) ∂μ) := by
  have hs' : (∫ x, S x * gauss (y-S x) ∂μ) = unitFactor*M (μ.map S) y := by
    have hc : Continuous (fun u => u*W y u) := continuous_id.mul (Wcont y)
    rw [M,integral_map hs.aemeasurable hc.aestronglyMeasurable,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [gauss_eq,normalize];ring)
  have hz : (∫ x, gauss (y-S x) ∂μ) = unitFactor*Z (μ.map S) y := by
    rw [Z,integral_map hs.aemeasurable (Wcont y).aestronglyMeasurable,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [gauss_eq,normalize])
  rw [hs',hz,mul_div_mul_left _ _ norm_pos.ne']
  rfl

variable [IsFiniteMeasure μ]

theorem finite_estimation (hs : Measurable S) (hm : Measurable h) {B : ℝ}
    (h₀ : ∀ᵐ x ∂μ, |S x| ≤ B) (h₁ : ∀ y, |h y| ≤ B) :
    Integrable (squareErr S h) (μ.prod noise) := by
  apply (integrable_const ((B+B)^2)).mono'
  · exact (show Measurable (squareErr S h) by unfold squareErr;fun_prop).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀] with p hp
    unfold squareErr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hp (h₁ _))) 2

theorem finite_weighted_int (hs : Measurable S) (hm : Measurable h) (hest : Integrable (squareErr S h) (μ.prod noise)) :
    Integrable (Function.uncurry (weighted S h)) (μ.prod volume) := by
  have hf : Measurable (Function.uncurry (weighted S h)) := by
    unfold Function.uncurry weighted gaussianPDFReal
    fun_prop
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hest.prod_right_ae] with x hx
    exact translated_int (S x) hm hx
  · apply hest.integral_prod_left.congr
    refine .of_forall fun x => ?_
    change R h (S x) = ∫ y, ‖weighted S h x y‖
    rw [translated _ hm]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weighted S h x y from
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))]; rfl)

theorem finite_law_risk (hs : Measurable S) (hm : Measurable h) (hest : Integrable (squareErr S h) (μ.prod noise)) :
    Integrable (densityLoss (μ.map S) h) ∧
    (∫ p, squareErr S h p ∂μ.prod noise) = risk (μ.map S) h := by
  have hi := finite_weighted_int hs hm hest
  have he := funext (law_density (μ := μ) hs h)
  refine ⟨he.symm ▸ hi.integral_prod_right,?_⟩
  unfold risk
  rw [he,← integral_integral_swap hi,integral_prod _ hest]
  exact integral_congr_ae (.of_forall fun x => translated (S x) hm)

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterCost -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath V13.Flow
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {U V : ℝ → ℝ} {a M : ℝ}

def fittedJ (μ : Measure ℝ) (K : ℝ) (S : ℝ → ℝ) :=
  J μ K S (Gaussian.post (μ.map S))

def along (U T : ℝ → ℝ) (a x : ℝ) := (1-a)*U x + a*T x

theorem along_eq (U T : ℝ → ℝ) (a : ℝ) : along U T a = current U (T-U) a := by
  funext x
  simp only [along,current,atTime,position,Pi.sub_apply]
  ring

theorem fittedJ_eq (h : Data μ U V M) (K : ℝ) :
    (fun t => fittedJ μ K (current U V t)) = paymentCost μ id U V K := by
  funext t
  have hs : Measurable (current U V t) := h.first.add (measurable_const.mul h.second)
  have hp : Gaussian.post (μ.map (current U V t)) = V13.FixedPath.post μ U V t := by
    funext y
    rw [conditional_expectation hs]
    simp only [V13.FixedPath.post,mass,avg,factor,bell,sub_zero,current]
  have hr := (observation_cont h t).2.1.measurable
  obtain ⟨R,_,_,hu⟩ := radius h t
  specialize hu t (Metric.mem_ball_self zero_lt_one)
  have hb : ∀ᵐ x ∂μ, |current U V t x| ≤ R := (data_ae h).mono (fun x hx => hu _ hx)
  have hf := finite_estimation hs hr hb (mean_bound h hu)
  unfold fittedJ J paymentCost
  rw [hp,(finite_law_risk hs hr hf).2]
  congr 1
  · rw [← integral_const_mul,penalty,avg]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [current,atTime,position,id_eq]
    ring
  · unfold risk mmse
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    rw [law_density hs,fit,avg]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [Gaussian.weighted,cost,bell,current,gauss_eq]

theorem along_cost {T : ℝ → ℝ} (h : Data μ U (T-U) M) (K : ℝ) :
    (fun t => fittedJ μ K (along U T t)) = paymentCost μ id U (T-U) K := by
  simp only [along_eq,fittedJ_eq h K]

omit [IsFiniteMeasure μ] in
theorem effort_data (h : Data μ U V M) {L : ℝ} (hl : 0 ≤ L) (hx : ∀ᵐ x ∂μ, |x| ≤ L) :
    Data μ (fun x => U x - id x) V (M+L) := by
  refine ⟨h.nonzero,h.size.trans (le_add_of_nonneg_right hl),h.first.sub measurable_id,h.second,?_⟩
  filter_upwards [h.bounds,hx] with x hi hj
  exact ⟨(abs_sub _ _).trans (add_le_add hi.1 hj),hi.2.trans (le_add_of_nonneg_right hl)⟩

theorem differentiated {T : ℝ → ℝ} (h : Data μ U (T-U) M) {L : ℝ}
    (hl : 0 ≤ L) (hx : ∀ᵐ x ∂μ, |x| ≤ L) (K a : ℝ) :
    HasDerivAt (fun t => fittedJ μ K (along U T t))
      (marginal μ (fun x => U x - id x) (T-U) K a + mmseD μ U (T-U) a) a ∧
    HasDerivAt (deriv (fun t => fittedJ μ K (along U T t)))
      (2*K*(∫ x, (T x-U x)^2 ∂μ) + deriv (deriv (mmse μ U (T-U))) a) a := by
  rw [along_cost h]
  exact segment_cost h (effort_data h hl hx) K a

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterNarrowPanel0_M -/
@[expose] public section

/-! ### V14OuterNarrowPanel0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_0 : (-248558:ℝ)/10^6 < polyArea 5 0.5 0.000236 0 1.0942 := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_1 : (78194:ℝ)/10^6 < polyArea 10 0.52205 0 1.0942 1.4/(1+0.06) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_2 : (150417:ℝ)/10^6 < polyArea 10 0.52205 0 1.4 1.65/(1+0.35) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_3 : (36110:ℝ)/10^6 < polyArea 10 0.52205 0 1.65 1.7/(1+0.5) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_4 : (33719:ℝ)/10^6 < polyArea 10 0.52205 0 1.7 1.75/(1+0.72) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_5 : (29822:ℝ)/10^6 < polyArea 10 0.52205 0 1.75 1.8/(1+1.06) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_6 : (25171:ℝ)/10^6 < polyArea 10 0.52205 0 1.8 1.85/(1+1.56) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_7 : (20358:ℝ)/10^6 < polyArea 10 0.52205 0 1.85 1.9/(1+2.29) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_8 : (15759:ℝ)/10^6 < polyArea 10 0.52205 0 1.9 1.95/(1+3.38) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel9 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_9 : (11798:ℝ)/10^6 < polyArea 10 0.52205 0 1.95 2/(1+4.98) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_10 : (12138:ℝ)/10^6 < polyArea 10 0.52205 0 2 2.1/(1+10.82) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_11 : (5804:ℝ)/10^6 < polyArea 10 0.52205 0 2.1 2.2/(1+23.53) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_12 : (2576:ℝ)/10^6 < polyArea 10 0.52205 0 2.2 2.3/(1+51.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowRadialBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem pre_root {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.0942) : sameP x-0.000236 ≤ 0 := by
  have he : x^2 ≤ 1.19727364 := by nlinarith
  unfold sameP
  linarith only [he,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem after_root {x : ℝ} (hx : 1.0942 ≤ x) : 0 < sameP x := by
  have he : 1.19727364 ≤ x^2 := by nlinarith
  unfold sameP
  linarith only [he,sq_nonneg (x^2-1.19727364)]

theorem same_lower {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.0942) :
    Discrete.polynomial 5 (0.5*x^2)*(sameP x-0.000236) ≤ sameTest x := by
  have he := Discrete.even_upper 5 (by decide) (by positivity : 0 ≤ (0.5:ℝ)*x^2)
  rw [show -(0.5*x^2) = -x^2/2 by ring] at he
  refine (mul_le_mul_of_nonpos_right he (pre_root hx hr)).trans ?_
  rw [sameTest,testM,threshold,if_pos (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_add_of_le_of_nonneg (le_min (by linarith) (pre_root hx hr)) (by positivity)

theorem positive_lower {x m : ℝ} (hx : 1.0942 ≤ x) (hm : 0 ≤ m) :
    Discrete.polynomial 10 (0.52205*x^2)*(sameP x-0)/(1+m) ≤ testM m x := by
  have ht := after_root hx
  have he := Discrete.odd_lower 10 (by decide) (by positivity : 0 ≤ (0.52205:ℝ)*x^2)
  rw [sub_zero,testM,min_eq_right ht.le,max_eq_left ht.le,zero_add,
    ←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_)
    (by positivity)
  rw [show -(0.52205*x^2) = -x^2/2 + -0.42^2*x^2/8 by ring,Real.exp_add]
  ring

theorem test_interval {l r m : ℝ} (hle : l ≤ r) (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    IntervalIntegrable sameTest volume l r :=
  connected_integral (g:=testM m) hle (by unfold testM sameP;fun_prop)
    (fun x hx => by rw [sameTest,hm x hx])

theorem start_lower : polyArea 5 0.5 0.000236 0 1.0942 ≤
    ∫ x in (0:ℝ)..1.0942, sameTest x := by
  rw [←poly_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (poly_integrable _ _ _ _ _)
    (test_interval (m:=0.06) (by norm_num) fun x hx => by
      rw [threshold,if_pos (by linarith [hx.2])])
    (fun _ hx => same_lower hx.1.le hx.2.le)

theorem panel_lower {l r m : ℝ} (hl : 1.0942 ≤ l) (hle : l ≤ r) (hp : 0 ≤ m)
    (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    polyArea 10 0.52205 0 l r/(1+m) ≤ ∫ x in l..r, sameTest x := by
  rw [←poly_eval,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hle ((poly_integrable _ _ _ _ _).div_const _)
    (test_interval hle hm) (fun x hx => by
      rw [sameTest,hm x hx]
      exact positive_lower (hl.trans hx.1.le) hp)


end Wits.Gaussian.V14.Outer.Narrow
end
end
end

/- Source module: V14OuterNarrowCosh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
theorem same_lower_p (t d : ℝ) (hd : |d| ≤ 0.21) :
    (t^2-0.21^2)^2-3*0.21^2-t^2 ≤ Wits.Variation.P (t+d) (t-d) := by
  have he : d^2 ≤ 0.21^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold Wits.Variation.P
  linarith [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ 2*t^2 + 3 - 0.21^2 - d^2 by nlinarith [sq_nonneg t])]


def narrow (x : ℝ) := Real.exp (-0.42^2*x^2/8)/(1+threshold x)

def LocalRatio (W : ℝ → ℝ) (C b : ℝ) : Prop :=
  0 < C ∧ ∀ x, |x| ≤ 2.3 →
    C*Real.exp (-b*x)*Real.exp (-x^2/2)*narrow |x| ≤ W x ∧
    W x ≤ C*Real.exp (-b*x)*Real.exp (-x^2/2)

def oriented (W : ℝ → ℝ) (d x : ℝ) := W x*Wits.Variation.P (x+d) (x-d)
def symmetric (W : ℝ → ℝ) (d x : ℝ) := oriented W d x+oriented W d (-x)

variable {W : ℝ → ℝ} {d C b : ℝ}

theorem combine_signs (h : LocalRatio W C b) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.3) :
    2*C*Real.cosh (b*x)*Real.exp (-x^2/2)*narrow x ≤ W x+W (-x) ∧
    W x+W (-x) ≤ 2*C*Real.cosh (b*x)*Real.exp (-x^2/2) := by
  have hp := h.2 x (by rwa [abs_of_nonneg hx])
  have hn := h.2 (-x) (by rwa [abs_neg,abs_of_nonneg hx])
  simp only [abs_neg,abs_of_nonneg hx,neg_sq,neg_mul_neg,neg_mul,mul_neg,neg_neg] at hp hn
  rw [Real.cosh_eq]
  constructor
  · linarith only [hp.1,hn.1]
  · linarith only [hp.2,hn.2]

theorem symmetric_lower (h : LocalRatio W C b) (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.21)
    {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.3) :
    2*C*Real.cosh (b*x)*sameTest x ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  have hb : sameP x ≤ Wits.Variation.P (x+d) (x-d) := same_lower_p x d hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (add_pos (hp x) (hp (-x))).le)
  obtain ⟨h₁,h₂⟩ := combine_signs h hx hm
  unfold sameTest testM
  rcases le_total (sameP x) 0 with hl|hl
  · rw [min_eq_left hl,max_eq_right hl,zero_mul,zero_div,add_zero,←mul_assoc]
    exact mul_le_mul_of_nonpos_right h₂ hl
  · rw [min_eq_right hl,max_eq_left hl,zero_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hl)
    unfold narrow;ring

theorem outside (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.21)
    {x : ℝ} (hx : 2.3 ≤ x) : 0 ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  exact mul_nonneg (add_pos (hp x) (hp (-x))).le
    ((after_root (by linarith : 1.0942 ≤ x)).le.trans (same_lower_p x d hd))


end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterNarrowRoot -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem same_root : ∃ r ∈ Icc (1.0941:ℝ) 1.0942, sameP r = 0 ∧
    (∀ x, 0 ≤ x → x < r → sameP x < 0) ∧
    (∀ x, r < x → 0 < sameP x) ∧ (∀ x, 0 < x → sameP x = 0 → x = r) := by
  have hc : Continuous sameP := by unfold sameP;fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (1.0941:ℝ) ≤ 1.0942)
    hc.continuousOn (show (0:ℝ) ∈ Icc (sameP 1.0941) (sameP 1.0942) by
      constructor <;> norm_num [sameP])
  have hp (x : ℝ) : 0 < x^2+r^2-1.0882 := by nlinarith [hr.1,sq_nonneg x]
  have hf (x : ℝ) : sameP x = (x^2-r^2)*(x^2+r^2-1.0882) := by
    unfold sameP at he ⊢
    linarith only [he]
  have hl (x : ℝ) (hx : 0 ≤ x) (ht : x < r) : sameP x < 0 := by
    rw [hf];exact mul_neg_of_neg_of_pos (by nlinarith) (hp _)
  have hu (x : ℝ) (hx : r < x) : 0 < sameP x := by
    rw [hf];exact mul_pos (by nlinarith [hr.1]) (hp _)
  refine ⟨r,hr,he,hl,hu,fun x hx hy => ?_⟩
  rcases lt_trichotomy x r with h|h|h
  · exact False.elim ((hl x hx.le h).ne hy)
  · exact h
  · exact False.elim ((hu x h).ne' hy)

theorem radial_sign (x : ℝ) : 0 ≤ sameP x*sameTest x := by
  rw [sameTest,testM,mul_left_comm]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have ht : 0 ≤ threshold x := by unfold threshold;split_ifs <;> norm_num
  rcases le_total (sameP x) 0 with h|h
  · rw [min_eq_left h,max_eq_right h,zero_mul,zero_div,add_zero]
    exact mul_self_nonneg _
  · rw [min_eq_right h,max_eq_left h,zero_add]
    positivity

theorem replace_cosh (b : ℝ) :
    ∃ r ∈ Icc (1.0941:ℝ) 1.0942, sameP r = 0 ∧
      ∀ x, 0 ≤ x → Real.cosh (b*r)*sameTest x ≤ Real.cosh (b*x)*sameTest x := by
  obtain ⟨r,hr,he,hl,hu,_⟩ := same_root
  refine ⟨r,hr,he,fun x hx => ?_⟩
  have hm (z t : ℝ) (h : 0 ≤ z) (hle : z ≤ t) :
      Real.cosh (b*z) ≤ Real.cosh (b*t) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg (h.trans hle)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  rcases lt_trichotomy x r with h|h|h
  · have ht : sameTest x ≤ 0 := by
      exact le_of_not_gt fun hk => (mul_neg_of_neg_of_pos (hl x hx h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonpos_right (hm x r hx h.le) ht
  · rw [h]
  · have ht : 0 ≤ sameTest x := by
      exact le_of_not_gt fun hk => (mul_neg_of_pos_of_neg (hu x h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonneg_right (hm r x (by linarith [hr.1]) h.le) ht


end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterNarrowSameNumeric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem same_integral :
    IntervalIntegrable sameTest volume 0 2.3 ∧
      (0.12420:ℝ) < ∫ x in (0:ℝ)..2.3, sameTest x := by
  have h0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1.0942) : threshold x = 0.06 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u0 := test_interval (by norm_num) h0
  have p0 := panel_0.trans_le start_lower
  have h1 (x : ℝ) (hx : x ∈ Ioo (1.0942:ℝ) 1.4) : threshold x = 0.06 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u1 := test_interval (by norm_num) h1
  have p1 := panel_1.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h1)
  have s1 := u0.trans u1
  have h2 (x : ℝ) (hx : x ∈ Ioo (1.4:ℝ) 1.65) : threshold x = 0.35 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_pos (by linarith)]
  have u2 := test_interval (by norm_num) h2
  have p2 := panel_2.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h2)
  have s2 := s1.trans u2
  have h3 (x : ℝ) (hx : x ∈ Ioo (1.65:ℝ) 1.7) : threshold x = 0.5 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u3 := test_interval (by norm_num) h3
  have p3 := panel_3.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h3)
  have s3 := s2.trans u3
  have h4 (x : ℝ) (hx : x ∈ Ioo (1.7:ℝ) 1.75) : threshold x = 0.72 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u4 := test_interval (by norm_num) h4
  have p4 := panel_4.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h4)
  have s4 := s3.trans u4
  have h5 (x : ℝ) (hx : x ∈ Ioo (1.75:ℝ) 1.8) : threshold x = 1.06 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u5 := test_interval (by norm_num) h5
  have p5 := panel_5.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h5)
  have s5 := s4.trans u5
  have h6 (x : ℝ) (hx : x ∈ Ioo (1.8:ℝ) 1.85) : threshold x = 1.56 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u6 := test_interval (by norm_num) h6
  have p6 := panel_6.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h6)
  have s6 := s5.trans u6
  have h7 (x : ℝ) (hx : x ∈ Ioo (1.85:ℝ) 1.9) : threshold x = 2.29 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u7 := test_interval (by norm_num) h7
  have p7 := panel_7.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h7)
  have s7 := s6.trans u7
  have h8 (x : ℝ) (hx : x ∈ Ioo (1.9:ℝ) 1.95) : threshold x = 3.38 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u8 := test_interval (by norm_num) h8
  have p8 := panel_8.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h8)
  have s8 := s7.trans u8
  have h9 (x : ℝ) (hx : x ∈ Ioo (1.95:ℝ) 2) : threshold x = 4.98 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u9 := test_interval (by norm_num) h9
  have p9 := panel_9.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h9)
  have s9 := s8.trans u9
  have h10 (x : ℝ) (hx : x ∈ Ioo (2:ℝ) 2.1) : threshold x = 10.82 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u10 := test_interval (by norm_num) h10
  have p10 := panel_10.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h10)
  have s10 := s9.trans u10
  have h11 (x : ℝ) (hx : x ∈ Ioo (2.1:ℝ) 2.2) : threshold x = 23.53 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u11 := test_interval (by norm_num) h11
  have p11 := panel_11.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h11)
  have s11 := s10.trans u11
  have h12 (x : ℝ) (hx : x ∈ Ioo (2.2:ℝ) 2.3) : threshold x = 51.16 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
  have u12 := test_interval (by norm_num) h12
  have p12 := panel_12.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h12)
  have s12 := s11.trans u12
  refine ⟨s12,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals s11 u12,
    ←intervalIntegral.integral_add_adjacent_intervals s10 u11,
    ←intervalIntegral.integral_add_adjacent_intervals s9 u10,
    ←intervalIntegral.integral_add_adjacent_intervals s8 u9,
    ←intervalIntegral.integral_add_adjacent_intervals s7 u8,
    ←intervalIntegral.integral_add_adjacent_intervals s6 u7,
    ←intervalIntegral.integral_add_adjacent_intervals s5 u6,
    ←intervalIntegral.integral_add_adjacent_intervals s4 u5,
    ←intervalIntegral.integral_add_adjacent_intervals s3 u4,
    ←intervalIntegral.integral_add_adjacent_intervals s2 u3,
    ←intervalIntegral.integral_add_adjacent_intervals s1 u2,
    ←intervalIntegral.integral_add_adjacent_intervals u0 u1]
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterNarrowTilted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tilt_bounds (h : Data μ U V M) (hc : smallCell μ U V a) (c x : ℝ) :
    1 ≤ Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ∧
    Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ≤
      Real.exp (0.42^2*x^2/8) := by
  let b := V13.FixedPath.post μ U V a c-c
  let f := fun t => -b*t+cumulant μ U V a c t
  let g := fun t => -b+(V13.FixedPath.post μ U V a (c+t)-c)
  have hf (t) : HasDerivAt f (g t) t := by
    simpa [f,g] using ((hasDerivAt_id' t).const_mul (-b)).fun_add (cumulant_derivative h a c t)
  have hg (t) : HasDerivAt g (V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa [g,Function.comp_def] using
      (((observation_derivative h a (c+t)).comp t ((hasDerivAt_id' t).const_add c)).sub_const c).const_add (-b)
  have hz : g 0 = 0 := by simp [g,b]
  have hm : f 0 = 0 := by simp [f,cumulant]
  have hh := zero_tangent hf hg hz (fun t => (midpoint_variance h hc _).1) x
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 0.42^2*s^2/8-f s)
      (0.42^2/4*t-g t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (0.42^2)).div_const 8).fun_sub (hf t) using 1
    ring
  have hb' (t : ℝ) : HasDerivAt (fun s : ℝ => 0.42^2/4*s-g s)
      (0.42^2/4-V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (0.42^2/4)).fun_sub (hg t)
  have hu := zero_tangent hb hb' (by simp [hz]) (fun t =>
    sub_nonneg.mpr (midpoint_variance h hc _).2) x
  rw [hm] at hh hu
  rw [gen_eq_exp h,←Real.exp_add,Real.one_le_exp_iff,Real.exp_le_exp]
  exact ⟨hh,show f x ≤ _ by linarith only [hu]⟩


end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterNarrowClose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem narrow_positive {W : ℝ → ℝ} {C b d : ℝ}
    (h : LocalRatio W C b) (hp : ∀ x, 0 < W x)
    (hd : |d| ≤ 0.21) (hi : Integrable (oriented W d)) :
    0 < ∫ x, oriented W d x := by
  obtain ⟨r,_,_,hs⟩ := replace_cosh b
  let k := 2*C*Real.cosh (b*r)
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) h.1) (Real.cosh_pos _)
  have hb : k*(∫ x in (0:ℝ)..2.3, sameTest x) ≤
      ∫ x in (0:ℝ)..2.3, symmetric W d x := by
    have hi' : Integrable (symmetric W d) := hi.add (hi.comp_neg)
    rw [←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (same_integral.1.const_mul k) hi'.intervalIntegrable ?_
    intro x hx
    unfold k
    rw [mul_assoc]
    have ht := mul_le_mul_of_nonneg_left (hs x hx.1)
      (mul_pos (by norm_num : (0:ℝ)<2) h.1).le
    exact ht.trans (by rw [←mul_assoc];exact symmetric_lower h hp hd hx.1 hx.2)
  have hl : 0 < ∫ x in (0:ℝ)..2.3, symmetric W d x :=
    lt_of_lt_of_le (mul_pos hk ((by norm_num : (0:ℝ)<0.12420).trans same_integral.2)) hb
  have hT : ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..2.3, symmetric W d x) ≤
      ∫ x in -T..T, oriented W d x := by
    filter_upwards [eventually_ge_atTop (2.3:ℝ)] with T hT
    have hi' : Integrable (symmetric W d) := hi.add hi.comp_neg
    have hh : (∫ x in (0:ℝ)..T, symmetric W d x) = ∫ x in -T..T, oriented W d x := by
      rw [show symmetric W d = fun x => oriented W d x+oriented W d (0-x) by
        funext x;rw [zero_sub];rfl]
      have hn : Integrable (fun x => oriented W d (0-x)) :=
        (integrable_comp_sub_left _ _).mpr hi
      rw [intervalIntegral.integral_add hi.intervalIntegrable hn.intervalIntegrable,
        intervalIntegral.integral_comp_sub_left,sub_zero,zero_sub,add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    rw [←hh,←intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable (symmetric W d) volume 0 2.3 from hi'.intervalIntegrable)
      (show IntervalIntegrable (symmetric W d) volume 2.3 T from hi'.intervalIntegrable)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT
      (fun x hx => outside hp hd hx.1))
  exact hl.trans_le (ge_of_tendsto (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) hT)

theorem close_pair (h : Data μ U V M) (a u v c d : ℝ) (hu : u = c-d) (hv : v = c+d)
    (hd : |d| ≤ 0.21) {C b : ℝ} (he : LocalRatio (fun x => w μ U V a u v (c+x)) C b) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun x => w μ U V a u v (c+x)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have hoff : (fun x => F (c+x)) = oriented W d := by
    funext x
    unfold F oriented W
    rw [show c+x-u = x+d by linarith,show c+x-v = x-d by linarith]
  have h₀ := (integrable_comp_sub_left F c).mpr (Outer.P_integrable h a u v)
  have h₁ := (integrable_comp_sub_left (fun x => F (c-x)) 0).mpr h₀
  simp only [zero_sub,sub_neg_eq_add] at h₁
  change 0 < ∫ y, F y
  rw [←integral_add_left_eq_self F c]
  have h₂ : Integrable (oriented W d) := hoff ▸ h₁
  exact (integral_congr_ae (.of_forall (congrFun hoff))).symm ▸
    narrow_positive he (fun _ => w_pos h _ _ _ _) hd h₂


end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterNarrowNear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def DensityBounds (μ ν : Measure Ω) (U V : Ω → ℝ) (a c : ℝ) : Prop :=
  ∀ x, |x| ≤ 2.3 → 0 ≤ excess μ ν U V a c x ∧ excess μ ν U V a c x ≤ threshold |x|

theorem from_table (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (he : DensityBounds μ ν U V a c) (d : ℝ) :
    LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) (multiplier ν U V a c d)
      (V13.FixedPath.post ν U V a c-c) := by
  have hK : 0 < multiplier ν U V a c d :=
    div_pos (pow_pos (mul_pos norm_pos (Real.exp_pos _)) 2) (mass_pos h' _ _)
  refine ⟨hK,?_⟩
  intro x hx
  have ht := tilt_bounds h' hc c x
  have hl := he x hx
  simp only [proportional h h',narrow,sq_abs]
  rw [show -0.42^2*x^2/8 = -(0.42^2*x^2/8) by ring,Real.exp_neg (0.42^2*x^2/8)]
  exact scalar_ratio hK (Real.exp_pos _) (Real.exp_pos _) ht.1 ht.2
    (le_add_of_nonneg_right hl.1) (add_le_add_right hl.2 1)

theorem same_sign (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (u v : ℝ) (hd : |v-u| ≤ 0.42) (he : DensityBounds μ ν U V a ((u+v)/2)) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let c := (u+v)/2
  let d := (v-u)/2
  have hu : u = c-d := by unfold c d;ring
  have hv : v = c+d := by unfold c d;ring
  have ha : |d| ≤ 0.21 := by
    rw [abs_le] at hd ⊢
    unfold d;constructor <;> linarith
  have hh := from_table h h' hc he d
  change LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) _ _ at hh
  rw [←hu,←hv] at hh
  exact close_pair h a u v c d hu hv ha hh


end Wits.Gaussian.V14.Outer.Narrow
end
end

/- Source module: V14OuterColumns -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
open V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}
variable [IsFiniteMeasure μ] {W : ι → ℝ}

theorem different_sign (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ |v-u|)
    (hu : endpoint (V13.FixedPath.post μ U V a) u) (hv : endpoint (V13.FixedPath.post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  rcases le_total u v with hf|hf
  · rw [abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    exact far_pair h a u v hl hu hv
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    refine le_trans (far_pair h a v u hl hv hu) (le_of_eq ?_)
    exact integral_congr_ae (.of_forall fun y => by unfold w Wits.Variation.P;ring)


theorem endpoints (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Table (weights ν) D₀ W i) : endpoint (V13.FixedPath.post μ U V a) c := by
  constructor
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num)).1.trans ht.first
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num)).1.trans ht.second

theorem Narrow.all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Narrow.Columns (weights ν) D₀ W i) : Narrow.DensityBounds μ (ν i) U V a c := by
  intro x hx
  obtain ⟨z,hz,hz',hh⟩ := Narrow.select ht hx
  have he := (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz').2
  exact ⟨he.1,he.2.trans hh⟩

theorem Wide.all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Wide.Columns (weights ν) D₀ W i) : Wide.DensityBounds μ (ν i) U V a c := by
  intro x hx
  obtain ⟨z,hz,hz',hh⟩ := Wide.select ht hx
  have he := (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz').2
  exact ⟨he.1,he.2.trans hh⟩

theorem pair_from_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) {u v : ℝ} {j : ι} (hu : u ∈ J i) (hv : v ∈ J j) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  by_cases hj : j = i
  · subst j
    obtain ⟨m,hm⟩ := h.radius i
    have hd := band_diameter (hm _ hu) (hm _ hv)
    rcases h.widths i with hw|hw
    · have hh : Narrow.smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx =>
        (hm _ hx).trans (by rw [hw];norm_num)⟩
      rw [hw] at hd
      exact (Narrow.same_sign hμ (h.data i) hh u v hd
        (Narrow.all_columns hμ h (h.mid i u hu v hv) ((ht i).narrow hw))).le
    · have hh : Wide.smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx =>
        (hm _ hx).trans (by rw [hw];norm_num)⟩
      rw [hw] at hd
      exact (Wide.same_sign hμ (h.data i) hh u v hd
        (Wide.all_columns hμ h (h.mid i u hu v hv) ((ht i).wide hw))).le
  · obtain ⟨hd,he⟩ := h.distant i j hj u hu v hv
    exact different_sign hμ a u v (hd.trans he) (endpoints hμ h hu (ht i))
      (endpoints hμ h hv (ht j))

theorem fitted_convexity (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  apply reduce_pairs hμ a
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cover h),
    Measure.quasiMeasurePreserving_snd.ae (cover h)] with p hp hq
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact pair_from_columns hμ h ht hi hj

theorem fixed_convexity {X : Ω → ℝ} {N : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (K : ℝ)
    (h : Bands μ ν U V M a J D₀ W) (ht : ∀ i, Table (weights ν) D₀ W i) :
    2*K*(∫ x, V x^2 ∂μ) ≤ deriv (deriv (paymentCost μ X U V K)) a := by
  rw [(segment_cost hμ h' K a).2.deriv]
  exact le_add_of_nonneg_right (fitted_convexity hμ h ht)

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterFold -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ν : ι → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)]
    {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {W : ι → ℝ} {M a : ℝ} {U T V : ℝ → ℝ}

omit [IsFiniteMeasure μ] [DecidableEq ι] in
theorem Bands.global_data (h : Bands μ ν U V M a J D₀ W) : Data μ U V M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := h.data i
  refine ⟨?_,hi.size,hi.first,hi.second,?_⟩
  · intro he
    have hf : ∀ᵐ _ ∂μ, False := by rw [he];simp
    rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff] at hf
    have hn : NeZero (ν i) := ⟨hi.nonzero⟩
    exact (hf i).exists.choose_spec
  · rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun j => (h.data j).bounds

theorem fold_curvature (hx : ∀ᵐ x ∂μ, |x| ≤ 50)
    (h : Bands μ ν U (T-U) M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    (1/2)*deriv (deriv (fun t => fittedJ μ 0.04 (along U T t))) a ≥
      0.04*(∫ x, (T x-U x)^2 ∂μ) := by
  rw [(differentiated h.global_data (by norm_num) hx 0.04 a).2.deriv]
  linarith only [fitted_convexity h.global_data h ht]

theorem fold_restricted {L : ℝ} (hl : L ≤ 50)
    (h : Bands (μ.restrict (Icc (-L) L)) ν U (T-U) M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    (1/2)*deriv (deriv (fun t => fittedJ (μ.restrict (Icc (-L) L)) 0.04 (along U T t))) a ≥
      0.04*(∫ x in Icc (-L) L, (T x-U x)^2 ∂μ) := by
  apply fold_curvature _ h ht
  exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => (abs_le.mpr hx).trans hl

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterEndpoints -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath
variable {ι : Type} [Fintype ι] {μ : Measure ℝ} {ν : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (ν i)] {U T : ℝ → ℝ} {D : ι → ι → ℝ} {W : ι → ℝ}
    {B : ι → Window} {t : ℝ}

theorem Partition.bands (h : Partition μ ν U T B D W) (ht : t ∈ Icc (0:ℝ) 1) :
    Bands μ ν U (T-U) (1+∑ j, (B j).size) t (fun i => (B i).range t) D W := by
  refine ⟨h.split,?_,?_,fun i => Window.radius (h.narrow i) ht,?_,?_,h.widths⟩
  · intro i
    exact ⟨h.positive i,le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Window.size_nonneg _),h.initial,h.finalSignal.sub h.initial,h.cap i⟩
  · exact fun i => (h.fits i).mono fun _ hx => Window.between hx ht
  · intro i u hu v hv
    unfold Window.range at hu hv ⊢
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  · intro i j hji u hu v hv
    exact ⟨(h.distant i j hji).1,Window.separated (h.distant i j hji).2 ht hu hv⟩

variable [Nonempty ι] [DecidableEq ι] [IsFiniteMeasure μ]

theorem fold_along {L : ℝ} (hl : L ≤ 50)
    (h : Partition (μ.restrict (Icc (-L) L)) ν U T B D W)
    (he : ∀ i, Table (weights ν) D W i) (ht : t ∈ Icc (0:ℝ) 1) :
    let φ := fun a => fittedJ (μ.restrict (Icc (-L) L)) 0.04 (along U T a)
    DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      (1/2)*deriv (deriv φ) t ≥ 0.04*(∫ x in Icc (-L) L, (T x-U x)^2 ∂μ) := by
  intro φ
  have hb := h.bands ht
  have hx : ∀ᵐ x ∂μ.restrict (Icc (-L) L), |x| ≤ 50 :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hy => (abs_le.mpr hy).trans hl
  have hd := differentiated hb.global_data (by norm_num) hx 0.04 t
  exact ⟨hd.1.differentiableAt,hd.2.differentiableAt,fold_restricted hl hb he⟩

end Wits.Gaussian.V14.Outer
end
end
