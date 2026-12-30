/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathKSecond
public import WitsBenchmark.V13EndPathPairBound


public import WitsBenchmark.V14OuterArc_M

public import WitsBenchmark.V14PhaseEllipseTail



public import Mathlib.Analysis.Fourier.AddCircle

public import WitsBenchmark.V13EndPathSquare_M




public import WitsBenchmark.V13EndPathYSeamMap







/- Source module: V13EndPathKPopulation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def atSource (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ) (y : ℝ) (x : Ω) :=
  f y (post μ U V a y) a (position U V x)

theorem source_integrability (h : Data μ U V M) (a : ℝ) :
    Integrable (Function.uncurry (atSource μ U V a change)) (volume.prod μ) ∧
    Integrable (Function.uncurry (atSource μ U V a diag)) (volume.prod μ) := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  obtain ⟨B,hb,hw⟩ := uniform_estimates h hr hm
  have hh := hu a (Metric.mem_ball_self zero_lt_one)
  have he := hw a hh
  have hk := ((weighted_int R).const_mul B).mul_prod (integrable_const (μ:=μ) (1:ℝ))
  have hf := h.first
  have hg := h.second
  have hc := (post_growth h a).1.measurable
  have hi := (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ))).ae (data_ae h)
  have bound (y : ℝ) (x : Ω) (hx : position U V x ∈ squareBox M) :
      B*(1+|y|)^2*bell y a (position U V x) ≤ B*weighted R y*1 := by
    rw [mul_one,weighted,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (tail_le (hh _ hx) _) (by positivity)
  constructor
  · refine hk.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry atSource change position bell gauss atTime;fun_prop
    · filter_upwards [hi] with p hp
      rw [Real.norm_eq_abs]
      exact (he p.1 _ hp).2.1.trans (bound _ _ hp)
  · refine hk.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry atSource diag position bell gauss atTime;fun_prop
    · filter_upwards [hi] with p hp
      rw [Real.norm_eq_abs]
      exact (he p.1 _ hp).2.2.2.trans (bound _ _ hp)

theorem frozen_average (h : Data μ U V M) (a : ℝ) :
    (∫ y, avg μ U V (diag y (post μ U V a y) a)) =
      ∫ x, V x^2*deriv (deriv (fixedRisk (post μ U V a))) (current U V a x) ∂μ := by
  change (∫ y, ∫ x, atSource μ U V a diag y x ∂μ) = _
  rw [integral_integral_swap (source_integrability h a).2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(frozen_second h _ _).2,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [atSource,diag,position,current,fixedSecond,bell];ring)

theorem first_average (h : Data μ U V M) (a : ℝ) :
    mmseD μ U V a =
      ∫ x, V x*deriv (fixedRisk (post μ U V a)) (current U V a x) ∂μ := by
  change (∫ y, ∫ x, atSource μ U V a change y x ∂μ) = _
  rw [integral_integral_swap (source_integrability h a).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(frozen_first h _ _).2,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [atSource,change,position,current,fixedFirst,bell];ring)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKGradient -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {X : Ω → ℝ} {N K W : ℝ}

def gradient (μ : Measure Ω) (X U V : Ω → ℝ) (K : ℝ) (x : Ω) :=
  rowSlope K (post μ U V 0) (X x) (U x)

theorem first_pair (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N) (K : ℝ) :
    Integrable (fun x => V x*gradient μ X U V K x) μ ∧
    deriv (paymentCost μ X U V K) 0 = 2*∫ x, V x*gradient μ X U V K x ∂μ := by
  let F := fun p : ℝ × ℝ => 2*K*atTime 0 p*p.2
  let f := fun x => F (position (fun x => U x-X x) V x)
  let g := fun x => V x*deriv (fixedRisk (post μ U V 0)) (current U V 0 x)
  have hi : Integrable f μ :=
    average_integrable h' (F:=F) (by unfold F atTime;fun_prop)
  have hj : Integrable g μ := by
    refine (source_integrability h 0).1.integral_prod_right.congr (.of_forall fun x => ?_)
    change (∫ y, atSource μ U V 0 change y x) = _
    rw [show g x = V x*deriv (fixedRisk (post μ U V 0)) (current U V 0 x) from rfl,
      (frozen_first h _ _).2,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [atSource,change,position,current,fixedFirst,bell];ring)
  have he (x : Ω) : f x+g x = 2*(V x*gradient μ X U V K x) := by
    have hd := (frozen_first h 0 (U x)).2
    have hb : (∫ y, fixedFirst (post μ U V 0) (U x) y) =
        2*∫ y, riskBase (post μ U V 0) (U x) y := by
      rw [←integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by unfold riskBase fixedFirst;ring)
    simp only [f,F,g,position,current,atTime,zero_mul,add_zero,hd,hb,gradient,rowSlope,riskBase]
    ring
  constructor
  · exact ((hi.add hj).div_const (2:ℝ)).congr (.of_forall fun x => by
      change (f x+g x)/2 = _
      rw [he];ring)
  · rw [(segment_cost h h' K 0).1.deriv,first_average h,←integral_const_mul]
    change (∫ x, f x ∂μ)+(∫ x, g x ∂μ) = _
    rw [←integral_add hi hj]
    exact integral_congr_ae (.of_forall he)

omit [IsFiniteMeasure μ] in
theorem measurable_pair {G : Ω → ℝ} (hi : Integrable (fun x => V x^2) μ)
    (hj : Integrable (fun x => G x^2) μ) (hk : Integrable (fun x => V x*G x) μ)
    (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    |∫ x, V x*G x ∂μ| ≤ W*Real.sqrt (∫ x, G x^2 ∂μ) := by
  have hc (t : ℝ) : 0 ≤ W^2*(t*t)+2*(∫ x, V x*G x ∂μ)*t+(∫ x, G x^2 ∂μ) := by
    have hu : Integrable (fun x => V x^2*(t*t)+2*(V x*G x*t)) μ :=
      (hi.mul_const (t*t)).add ((hk.mul_const t).const_mul 2)
    rw [he,mul_assoc (2:ℝ) (∫ x, V x*G x ∂μ),←integral_mul_const,
      ←integral_mul_const,←integral_const_mul,←integral_add
      (hi.mul_const _) ((hk.mul_const _).const_mul _),←integral_add
      hu hj]
    exact integral_nonneg fun x => by rw [Pi.zero_apply]; nlinarith only [sq_nonneg (V x*t+G x)]
  have hd := discrim_le_zero hc
  unfold discrim at hd
  apply le_of_sq_le_sq _ (mul_nonneg hw (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndFlowCauchy -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def fieldNorm (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (u : Rows n) :=
  Real.sqrt (pairing C f t u u)

theorem nonnegative_pair (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (u : Rows n) :
    0 ≤ pairing C f t u u := by
  refine Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg (hs i).le (fun x _ =>
      mul_nonneg (mul_self_nonneg _) (hp x).le)

theorem norm_sq (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (u : Rows n) :
    fieldNorm C f t u ^ 2 = pairing C f t u u := Real.sq_sqrt (nonnegative_pair hp hs u)

theorem field_cs (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) {u v : Rows n}
    (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) :
    |pairing C f t u v| ≤ fieldNorm C f t u * fieldNorm C f t v := by
  have hb (a : ℝ) : 0 ≤ pairing C f t u u * (a*a) + 2*pairing C f t u v * a +
      pairing C f t v v := by
    refine le_trans (nonnegative_pair hp hs (fun i x => a*u i x+v i x)) (le_of_eq ?_)
    simp only [pairing,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hu i
    have hj := hv i
    simp only [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_const_mul]
    rw [←intervalIntegral.integral_add,←intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro x _
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have he := discrim_le_zero hb
  unfold discrim at he
  have hn (w : Rows n) : 0 ≤ fieldNorm C f t w := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (hn u) (hn v))
  rw [sq_abs,mul_pow,norm_sq hp hs,norm_sq hp hs]
  linarith

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowTerminal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem rate_cont (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (i : Fin (n+1)) :
    Continuous (gfield C f K t i) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (g:=fun p : ℝ × ℝ => gfield C f K p.1 i p.2)
      (f:=fun y => (t,y)) (g_joint h hf hp hs hc K i x) (by fun_prop)

theorem terminal_norm (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) {A d : ℝ}
    (ha : fieldNorm C f 1 (Gfield C f K 0) ≤ A)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, fieldNorm C f 1 (gfield C f K a) ≤ d) :
    fieldNorm C f 1 (Gfield C f K 1) ≤ A+d := by
  let w := Gfield C f K 1
  let N := fieldNorm C f 1 w
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  have h₀ := hs 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hs 1 (right_mem_Icc.mpr zero_le_one)
  have hw : ∀ i, Continuous (w i) := field_cont hf hp h₁ K
  have hi : pairing C f 1 w (Gfield C f K 0) ≤ N*A :=
    (le_abs_self _).trans ((field_cs hf hp h₁ hw (field_cont hf hp h₀ K)).trans
      (mul_le_mul_of_nonneg_left ha hn))
  have hb (a) (ha : a ∈ Icc (0:ℝ) 1) : -(N*d) ≤ -pairing C f 1 w (gfield C f K a) :=
    neg_le_neg ((le_abs_self _).trans ((field_cs hf hp h₁ hw
      (rate_cont h hf hp (hs a ha) hc K)).trans (mul_le_mul_of_nonneg_left (hd a ha) hn)))
  have hh := slope_gives_increment zero_le_one
    (F:=fun a => -pairing C f 1 w (Gfield C f K a))
    (fun a ha => (field_test h hf hp (hs a ha) hc K 1 hw).neg) hb
  have he : N^2 = pairing C f 1 w (Gfield C f K 1) := norm_sq hp h₁ w
  change N ≤ A+d
  rcases hn.eq_or_lt with h'|h'
  · rw [←h']
    exact add_nonneg ((Real.sqrt_nonneg _).trans ha)
      ((Real.sqrt_nonneg _).trans (hd 0 (left_mem_Icc.mpr zero_le_one)))
  exact le_of_mul_le_mul_left (by linarith only [he,hh,hi]) h'

theorem initial_bound (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (h₀ : ∀ i, left (C i) 0 < right (C i) 0) (K : ℝ) {A R Z : ℝ}
    (ha : fieldNorm C f t (Gfield C f K 0) ≤ A)
    (hq : fieldNorm C f t (fieldQ C) ≤ R)
    (hz : -Z ≤ ∑ k : Fin n, atCut C f t k * jump C f K 0 k) :
    -(2*R*A+Z) ≤ trial C f K t 0 := by
  have hh : |pairing C f t (fieldQ C) (Gfield C f K 0)| ≤ R*A :=
    (field_cs hf hp hs (u:=fieldQ C) (fun _ => continuous_const) (field_cont hf hp h₀ K)).trans
      (mul_le_mul hq ha (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hq))
  unfold trial
  linarith [(abs_le.mp hh).1]

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndPathKLabels -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {K t W M N : ℝ}
  {μ : Measure (Fin (n+1) × ℝ)} [IsFiniteMeasure μ] {V : Fin (n+1) × ℝ → ℝ}

def labelled (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (i : Fin (n+1)) : Measure (Fin (n+1) × ℝ) :=
  ((volume.restrict (Ioc (left (C i) t) (right (C i) t))).withDensity
    (fun x => ENNReal.ofReal (f x))).map (fun x => (i,x))

def joinedMeasure (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i, labelled C f t i

def signalAt (C : Fin (n+1) → Cell) (t : ℝ) (p : Fin (n+1) × ℝ) :=
  val (C p.1) t p.2

omit [IsFiniteMeasure μ] in
theorem grid_integral (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    {g : Fin (n+1) × ℝ → ℝ} (hg : Integrable g μ) :
    (∫ p, g p ∂μ) = ∑ i, ∫ x in left (C i) t..right (C i) t, g (i,x)*f x := by
  rw [hsplit,joinedMeasure] at hg ⊢
  have hi := integrable_finsetSum_measure.mp hg
  rw [integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have h := hi i hi'
  unfold labelled at h ⊢
  rw [integral_map (show Measurable (fun x : ℝ => (i,x)) by fun_prop).aemeasurable
    h.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (.of_forall fun x => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le (hs i).le]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hp x).le,smul_eq_mul,mul_comm])

theorem observed_grid (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    (h : Data μ (signalAt C t) V M) (y : ℝ) :
    mass μ (signalAt C t) V 0 y = total C f y 0 t ∧
    avg μ (signalAt C t) V (factor y 0 0) = linear C f y 0 0 t := by
  have hi := average_integrable h (F:=bell y 0) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y 0 0) (by unfold factor bell gauss atTime;fun_prop)
  unfold mass avg total linear
  rw [grid_integral hf hp hs hsplit hi,grid_integral hf hp hs hsplit hj]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    unfold slab <;> apply intervalIntegral.integral_congr <;> intro x _ <;>
    simp only [bell,atTime,position,signalAt,factor,inside,Flow.density,zed,
      zero_mul,mul_zero,add_zero,sub_zero,mul_assoc]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKDirection -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {X : Ω → ℝ} {N K W : ℝ}

theorem gradient_square (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N)
    (K : ℝ) : Integrable (fun x => gradient μ X U V K x^2) μ := by
  let f := fun u => ∫ y, riskBase (post μ U V 0) u y
  have hc : Continuous f := by
    have he : f = fun t => ∫ y, riskFirst (post μ U V 0) (variance μ U V 0) t y :=
      funext fun t => (risk_parts (post_growth h 0) (var_growth h 0)
        (observation_derivative h 0) t).symm
    rw [he]
    exact continuous_iff_continuousAt.mpr fun u =>
      (risk_next (post_growth h 0) (var_growth h 0) u).2.continuousAt
  have ht : Data μ U (fun x => U x-X x) (max M N) := by
    refine ⟨h.nonzero,h.size.trans (le_max_left _ _),h.first,h'.first,?_⟩
    filter_upwards [h.bounds,h'.bounds] with x hx hx'
    exact ⟨hx.1.trans (le_max_left _ _),hx'.1.trans (le_max_right _ _)⟩
  exact average_integrable ht (F:=fun p => (K*p.2+f p.1)^2) (by fun_prop)

theorem directional_bound (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N)
    (K : ℝ) (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    -2*W*Real.sqrt (∫ x, gradient μ X U V K x^2 ∂μ) ≤
      deriv (paymentCost μ X U V K) 0 := by
  obtain ⟨hi,hd⟩ := first_pair h h' K
  have hj : Integrable (fun x => V x^2) μ :=
    average_integrable h (F:=fun p => p.2^2) (by fun_prop)
  have hh := measurable_pair hj (gradient_square h h' K) hi hw he
  rw [hd];linarith only [(abs_le.mp hh).1]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndFlowInner -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

structure InnerBounds (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K : ℝ)
    (w : Fin n → ℝ) (V₀ η ζ : ℝ) : Prop where
  v0 : 0 ≤ V₀
  eta : 0 ≤ η
  zeta : 0 ≤ ζ
  size : velSq C w = V₀^2
  density : ∀ θ ∈ Icc (0:ℝ) 1, ∀ k : Fin n, (C k.succ).vl ≠ 0 →
    0.99*w k ≤ switchWeight C f θ k ∧ switchWeight C f θ k ≤ 1.01*w k
  residual : (∑ k : Fin n, if (C k.succ).vl = 0 then (0:ℝ) else
    switchWeight C f 0 k*jump C f K 0 k^2) ≤ ζ^2
  ordinary : ∀ θ ∈ Icc (0:ℝ) 1, fieldNorm C f θ (Gfield C f K 0) ≤ 2.5*η
  signals : ∀ θ ∈ Icc (0:ℝ) 1, fieldNorm C f θ (fieldQ C) ≤ 2.6*V₀
  response : ∀ a ∈ Icc (0:ℝ) 1, fieldNorm C f 1 (gfield C f K a) ≤ 0.021*V₀
  matrix : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, 0.043*V₀^2 ≤ gram C f K θ a

variable {w : Fin n → ℝ} {V₀ η ζ K : ℝ}

theorem inner_rates (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ) :
    0.043*V₀^2-(13*η+1.02*ζ)*V₀ ≤ fitted C f K 1-fitted C f K 0 ∧
    fieldNorm C f 1 (Gfield C f K 1) ≤ 2.5*η+0.021*V₀ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨gram_lift h hf hp hs hc K hB.matrix ?_,terminal_norm h hf hp hs hc K
    (hB.ordinary 1 (right_mem_Icc.mpr zero_le_one)) hB.response⟩
  intro θ hθ
  have hz := weight_bound C hp K θ w hB.v0 hB.zeta hB.size
    (fun k hk => (hB.density 0 h₀ k hk).1)
    (fun k hk => (hB.density θ hθ k hk).2) hB.residual
  convert initial_bound hf hp (hs θ hθ) (hs 0 h₀) K (hB.ordinary θ hθ)
    (hB.signals θ hθ) hz using 1
  ring

theorem move_norm (hB : InnerBounds C f K w V₀ η ζ) :
    0.99*V₀^2 ≤ velSq C (switchWeight C f 0) ∧
    velSq C (switchWeight C f 0) ≤ 1.01*V₀^2 := by
  have h₀ := hB.density 0 (left_mem_Icc.mpr zero_le_one)
  rw [←hB.size]
  constructor
  · rw [velSq,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (C k.succ).vl = 0
    · simp [he]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₀ k he).1 (sq_nonneg _)
  · exact vel_compare C (fun k hk => (h₀ k hk).2)

theorem switch_estimates (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ) {V : ℝ}
    (hv : 0 ≤ V) (hsq : velSq C (switchWeight C f 0) = V^2) :
    0.042*V^2-(13.3*η+1.04*ζ)*V ≤ fitted C f K 1-fitted C f K 0 ∧
    2*fieldNorm C f 1 (Gfield C f K 1) ≤ 5*η+0.043*V := by
  obtain ⟨h₁,h₂⟩ := inner_rates h hf hp hs hc hB
  obtain ⟨h₃,h₄⟩ := move_norm hB
  rw [hsq] at h₃ h₄
  have ha : V₀ ≤ 1.01*V :=
    le_of_sq_le_sq (by linarith only [h₃,sq_nonneg V]) (by positivity)
  constructor
  · linarith only [h₁,h₄,sq_nonneg V₀,mul_le_mul_of_nonneg_left ha hB.eta,
      mul_le_mul_of_nonneg_left ha hB.zeta,mul_nonneg hB.eta hv,mul_nonneg hB.zeta hv]
  · linarith only [h₂,ha,hv]

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndPathKSwitch -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {K t W M N : ℝ}
  {μ : Measure (Fin (n+1) × ℝ)} [IsFiniteMeasure μ] {V : Fin (n+1) × ℝ → ℝ}

theorem grid_norm (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    (h : Data μ (signalAt C t) V M)
    (h' : Data μ (fun p => signalAt C t p-p.2) V N) (K : ℝ) :
    Real.sqrt (∫ x, gradient μ Prod.snd (signalAt C t) V K x^2 ∂μ) =
      fieldNorm C f t (Gfield C f K t) := by
  have he : post μ (signalAt C t) V 0 = postAt C f t := by
    funext y
    obtain ⟨hm,hn⟩ := observed_grid hf hp hs hsplit h y
    rw [post,postAt,receiver,hm,hn]
  have hi := gradient_square h h' K
  rw [grid_integral hf hp hs hsplit hi,fieldNorm,pairing]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply intervalIntegral.integral_congr
  intro x _
  simp only [gradient,signalAt,he,Gfield,sq]

theorem at_fixed_cut (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) 1 < right (C i) 1) (hsplit : μ = joinedMeasure C f 1)
    (h : Data μ (signalAt C 1) V M)
    (h' : Data μ (fun p => signalAt C 1 p-p.2) V N) (K : ℝ) (hw : 0 ≤ W)
    (he : W^2 = ∫ x, V x^2 ∂μ) :
    -2*W*fieldNorm C f 1 (Gfield C f K 1) ≤
      deriv (paymentCost μ Prod.snd (signalAt C 1) V K) 0 := by
  rw [←grid_norm hf hp hs hsplit h h']
  exact directional_bound h h' K hw he

theorem switch_and_direction {w : Fin n → ℝ} {V₀ η ζ v : ℝ}
    (hj : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ)
    (hv : 0 ≤ v) (hsq : velSq C (switchWeight C f 0) = v^2)
    (hsplit : μ = joinedMeasure C f 1) (h : Data μ (signalAt C 1) V M)
    (h' : Data μ (fun p => signalAt C 1 p-p.2) V N)
    (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    0.042*v^2-(13.3*η+1.04*ζ)*v ≤ fitted C f K 1-fitted C f K 0 ∧
    -(5*η+0.043*v)*W ≤ deriv (paymentCost μ Prod.snd (signalAt C 1) V K) 0 := by
  obtain ⟨hsw,hg⟩ := switch_estimates hj hf hp hs hc hB hv hsq
  have hh := at_fixed_cut hf hp (hs 1 (right_mem_Icc.mpr zero_le_one))
    hsplit h h' K hw he
  exact ⟨hsw,le_trans (by linarith only [mul_le_mul_of_nonneg_right hg hw]) hh⟩

end Wits.Gaussian.V13.FixedPath
end
end
