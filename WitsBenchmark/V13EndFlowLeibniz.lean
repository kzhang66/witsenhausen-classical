/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol





/- Source module: V13EndFlowBulk_M -/
@[expose] public section

/-! ### V13EndFlowBulk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

theorem continuous_slice (h : Continuous (Function.uncurry F)) (a : ℝ) :
    Continuous (F a) := h.comp (continuous_const.prodMk continuous_id)

theorem interior_deriv (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l r : ℝ) :
    HasDerivAt (fun t => ∫ x in Ioc l r, F t x) (∫ x in Ioc l r, G a x) a := by
  have hh := isCompact_Icc (a:=a-1) (b:=a+1) |>.prod (isCompact_Icc (a:=l) (b:=r))
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuousOn hd.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict (Ioc l r), ∀ t ∈ Metric.ball a 1, ‖G t x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    rw [Metric.mem_ball,Real.dist_eq] at ht
    have he := abs_lt.mp ht
    exact hB (t,x) ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,Ioc_subset_Icc_self hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=F) (F':=G) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (continuous_slice hc t).aestronglyMeasurable)
    ((continuous_slice hc a).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (continuous_slice hd a).aestronglyMeasurable hb
    (integrable_const B) (.of_forall fun x t _ => dh t x)).2

theorem fixed_interval (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l r : ℝ) :
    HasDerivAt (fun t => ∫ x in l..r, F t x) (∫ x in l..r, G a x) a :=
  (interior_deriv hc hd dh a l r).sub (interior_deriv hc hd dh a r l)

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowSide -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

def cut (c v t : ℝ) := c + t*v
def motion (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :=
  ∫ x in cut c v a..cut c v t, F t x
def average (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :=
  ∫ u : ℝ in (0:ℝ)..1, F t (cut c v a + ((t-a)*v)*u)

theorem moving_identity (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :
    motion F a c v t = ((t-a)*v) * average F a c v t := by
  unfold motion average
  rw [intervalIntegral.mul_integral_comp_mul_left (f:=fun x => F t (cut c v a + x)),
    intervalIntegral.integral_comp_add_left,mul_zero,add_zero,mul_one,
    show cut c v a + (t-a)*v = cut c v t by unfold cut;ring]

theorem side_deriv (hc : Continuous (Function.uncurry F)) (a c v : ℝ) :
    HasDerivAt (motion F a c v) (v * F a (cut c v a)) a := by
  have hh : Continuous (average F a c v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t u => F t (cut c v a + ((t-a)*v)*u))
      (hc.comp (show Continuous (fun p : ℝ × ℝ =>
        (p.1,cut c v a + ((p.1-a)*v)*p.2)) by fun_prop)) _ _
  have he : average F a c v a = F a (cut c v a) := by simp [average]
  rw [hasDerivAt_iff_tendsto_slope,←he]
  refine ((hh.continuousAt.tendsto.mono_left
    (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).const_mul v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t-a ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_field,moving_identity,moving_identity,sub_self,zero_mul,zero_mul,sub_zero]
  field_simp

end Wits.Gaussian.V13.Flow
end
end
end

/- Source module: V13EndFlowCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

structure Cell where
  l : ℝ
  r : ℝ
  vl : ℝ
  vr : ℝ
  u : ℝ → ℝ
  hu : Continuous u
  q : ℝ

def left (c : Cell) := cut c.l c.vl
def right (c : Cell) := cut c.r c.vr
def val (c : Cell) (t x : ℝ) := c.u x + t*c.q
def zed (c : Cell) (y q t x : ℝ) := (y+t*q)-val c t x
def gauss (z : ℝ) := unitFactor * Real.exp (-(z^2/2))
def density (c : Cell) (f : ℝ → ℝ) (y q t x : ℝ) :=
  gauss (zed c y q t x) * f x

theorem gauss_eq (y u : ℝ) : gauss (y-u) = gaussianPDFReal u 1 y := by
  simp [gauss,normalize,W,neg_div,sub_sq_comm y u]

theorem gauss_deriv (z : ℝ) : HasDerivAt gauss (-z * gauss z) z := by
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' z).fun_pow 2).div_const 2).fun_neg).exp).const_mul unitFactor) ?_
  unfold gauss
  ring

theorem signal_deriv (c : Cell) (t x : ℝ) : HasDerivAt (fun a => val c a x) c.q t := by
  simpa [val] using (((hasDerivAt_id' t).mul_const c.q).const_add (c.u x))

theorem zed_deriv (c : Cell) (y q t x : ℝ) :
    HasDerivAt (fun a => zed c y q a x) (q-c.q) t := by
  simpa [zed] using ((((hasDerivAt_id' t).mul_const q).const_add y).fun_sub (signal_deriv c t x))

theorem density_deriv (c : Cell) (f : ℝ → ℝ) (y q t x : ℝ) :
    HasDerivAt (fun a => density c f y q a x)
      ((c.q-q) * zed c y q t x * density c f y q t x) t := by
  refine HasDerivAt.congr_deriv (((gauss_deriv _).comp t (zed_deriv c y q t x)).mul_const (f x)) ?_
  unfold density
  ring

theorem density_cont (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q : ℝ) :
    Continuous (Function.uncurry (density c f y q)) := by
  have := c.hu
  unfold Function.uncurry density gauss zed val
  fun_prop

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowLeibniz -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

theorem split_motion (hc : Continuous (Function.uncurry F)) (a l u r v t : ℝ) :
    (∫ x in cut l u t..cut r v t, F t x) =
      ((∫ x in cut l u a..cut r v a, F t x) + motion F a r v t) - motion F a l u t := by
  have hi (c d : ℝ) := (continuous_slice hc t).intervalIntegrable (μ:=volume) c d
  rw [motion,motion,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem cut_rule (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l u r v : ℝ) :
    HasDerivAt (fun t => ∫ x in cut l u t..cut r v t, F t x)
      ((∫ x in cut l u a..cut r v a, G a x) +
        v * F a (cut r v a) - u * F a (cut l u a)) a := by
  have hb := fixed_interval hc hd dh a (cut l u a) (cut r v a)
  exact ((hb.add (side_deriv hc a r v)).sub
    (side_deriv hc a l u)).congr_of_eventuallyEq (.of_forall (split_motion hc a l u r v))

end Wits.Gaussian.V13.Flow
end
end
