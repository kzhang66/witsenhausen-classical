/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
public import Wits.Moments
public import Wits.Smoothing
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndFlowLeibniz

public import WitsBenchmark.V13EndPathVanishing_T

/- Source module: V13EndPathSeparation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem bell_positive (t : ℝ) : 0 < gauss t := mul_pos norm_pos (Real.exp_pos _)

theorem bell_mono {s t : ℝ} (hle : |s| ≤ |t|) : gauss t ≤ gauss s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_le_sq.mpr hle])) norm_pos.le

theorem radial_decrease {z b D₀ : ℝ} (hz : z ≤ 2.15) (hD : 5.5 ≤ D₀) (hd : D₀ ≤ b) :
    gauss (b-z) ≤ gauss (D₀-z) ∧
    (b+0.66)*gauss (b-z) ≤ (D₀+0.66)*gauss (D₀-z) := by
  have he : 0 ≤ D₀-z := by linarith
  have hb : 0 ≤ b-z := by linarith
  refine ⟨bell_mono (by rw [abs_of_nonneg he,abs_of_nonneg hb];linarith),?_⟩
  let t := ((b-z)^2-(D₀-z)^2)/2
  have h₁ : b-D₀ ≤ t := by
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ b+D₀-2*z-2 by linarith)]
  have h₂ : gauss (D₀-z) = Real.exp t*gauss (b-z) := by
    unfold gauss;rw [mul_left_comm,←Real.exp_add]
    congr 2;unfold t;ring
  rw [h₂,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (bell_positive _).le
  have ht : b-D₀ ≤ Real.exp t-1 := by linarith [Real.add_one_le_exp t]
  nlinarith [mul_nonneg (show 0 ≤ D₀+0.66-1 by linarith)
    (show 0 ≤ Real.exp t-1 by linarith)]

theorem likelihood_lower {c z y u : ℝ} (hy : |y-c| ≤ z) (hu : |u-c| ≤ 0.66) :
    gauss (z+0.66) ≤ gauss (y-u) := by
  apply bell_mono
  refine le_trans ?_ (le_abs_self _)
  rw [show y-u = (y-c)-(u-c) by ring]
  exact (abs_sub _ _).trans (add_le_add hy hu)

theorem likelihood_upper {c z y u D₀ : ℝ} (hy : |y-c| ≤ z) (hz : z ≤ 2.15)
    (hD : 5.5 ≤ D₀) (hd : D₀ ≤ |u-c|) :
    gauss (y-u) ≤ gauss (D₀-z) ∧
    |u-c| *gauss (y-u) ≤ (D₀+0.66)*gauss (D₀-z) := by
  have hu : gauss (y-u) ≤ gauss (|u-c|-z) := by
    refine bell_mono ?_
    rw [abs_of_nonneg (show 0 ≤ |u-c|-z by linarith)]
    have he := abs_sub (y-c) (y-u)
    rw [show y-c-(y-u) = u-c by ring] at he
    linarith
  have hr := radial_decrease hz hD hd
  refine ⟨hu.trans hr.1,le_trans ?_ hr.2⟩
  exact mul_le_mul (by linarith) hu (bell_positive _).le (by linarith)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKFirst -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem post_growth (h : Data μ U V M) (a : ℝ) : Growth (post μ U V a) := by
  have he : post μ U V a = fun y => y-μm μ U V a 1 0 y := by
    funext y;rw [noise_eq h,sub_sub_cancel]
  rw [he];exact Growth.id.sub (noise_growth h a 1 0)

theorem shift_integrable {g : ℝ → ℝ} (u : ℝ) (hg : Growth g) :
    Integrable (fun y => gauss (y-u)*g y) := by
  refine decay_integrable (B:=unitFactor*Real.exp (|u|^2/2))
    (by unfold gauss;fun_prop) ?_ hg
  intro y
  rw [abs_of_pos (bell_positive _)]
  exact tail_le (le_refl |u|) _

def riskFirst (b db : ℝ → ℝ) (u y : ℝ) := (u-b y)*(1-db y)*gauss (y-u)
def riskBase (b : ℝ → ℝ) (u y : ℝ) := (u-b y)*(1+(u-b y)*(y-u)/2)*gauss (y-u)
def primitiveR (b : ℝ → ℝ) (u y : ℝ) := (u-b y)^2/2*gauss (y-u)

theorem risk_primitive {b db : ℝ → ℝ} (u y : ℝ) (h : HasDerivAt b (db y) y) :
    HasDerivAt (primitiveR b u) (riskFirst b db u y-riskBase b u y) y := by
  have hb := (gauss_deriv (y-u)).comp y ((hasDerivAt_id' y).sub_const u)
  refine HasDerivAt.congr_deriv (by simpa only [] using! (((h.const_sub u).fun_pow 2).div_const 2).fun_mul hb) ?_
  unfold riskFirst riskBase
  simp only [Function.comp_apply]
  ring

theorem first_integrable {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db) (u : ℝ) :
    Integrable (riskFirst b db u) ∧ Integrable (riskBase b u) ∧ Integrable (primitiveR b u) := by
  have he := (Growth.con u).sub hb
  have hf := Growth.id.sub (Growth.con u)
  refine ⟨?_,?_,?_⟩
  · exact (shift_integrable u (he.mul ((Growth.con 1).sub hd))).congr
      (.of_forall fun y => by unfold riskFirst;ring)
  · exact (shift_integrable u (he.mul ((Growth.con 1).add ((he.mul hf).mul
      (Growth.con (1/2)))))).congr (.of_forall fun y => by unfold riskBase;ring)
  · exact (shift_integrable u (he.sq.mul (Growth.con (1/2)))).congr
      (.of_forall fun y => by unfold primitiveR;ring)

theorem risk_parts {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db)
    (h : ∀ y, HasDerivAt b (db y) y) (u : ℝ) :
    (∫ y, riskFirst b db u y) = ∫ y, riskBase b u y := by
  obtain ⟨hi,hj,hk⟩ := first_integrable hb hd u
  have he := integral_eq_zero_of_hasDerivAt_of_integrable
    (f:=primitiveR b u) (f':=fun y => riskFirst b db u y-riskBase b u y)
    (fun y => risk_primitive u y (h y)) (hi.sub' hj) hk
  rwa [integral_sub hi hj,sub_eq_zero] at he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def fixedRisk (b : ℝ → ℝ) (u : ℝ) := ∫ y, (u-b y)^2*gauss (y-u)

theorem risk_deriv (h : Data μ U V M) (a u : ℝ) :
    deriv (fixedRisk (post μ U V a)) u/2 =
      ∫ y, (u-post μ U V a y)*(1-deriv (post μ U V a) y)*gauss (y-u) := by
  obtain ⟨R,hr,_,hu⟩ := radius h a
  have hh := mean_bound h (hu a (Metric.mem_ball_self zero_lt_one))
  have hd := row_deriv (post_growth h a).1 (zero_le_one.trans hr)
    (fun y => (hh y).trans (le_add_of_nonneg_left (by positivity))) 0 0 u
  have he : rowPrice 0 (post μ U V a) 0 = fixedRisk (post μ U V a) := by
    funext v;simp [rowPrice,fixedRisk]
  have hb : deriv (post μ U V a) = variance μ U V a :=
    funext fun y => (observation_derivative h a y).deriv
  have hp := risk_parts (post_growth h a) (var_growth h a) (observation_derivative h a) u
  rw [he] at hd
  rw [hd.deriv,hb]
  unfold rowSlope
  rw [zero_mul,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hp.symm

theorem Growth.abs {g : ℝ → ℝ} (hg : Growth g) : Growth (fun x => |g x|) := by
  obtain ⟨hc,C,n,hp,hh⟩ := hg
  exact ⟨hc.abs,C,n,hp,fun x => by rw [abs_abs];exact hh x⟩

def majorD (R : ℝ) (b : ℝ → ℝ) (y : ℝ) :=
  1+(R+|b y|)*(|y|+R)

theorem major_growth {b : ℝ → ℝ} (hb : Growth b) (R : ℝ) : Growth (majorD R b) :=
  (Growth.con 1).add (((Growth.con R).add hb.abs).mul (Growth.id.abs.add (Growth.con R)))

theorem major_bound {u R : ℝ} (hu : |u| ≤ R) (b : ℝ → ℝ) (y : ℝ) :
    |D (b y) y u| ≤ majorD R b y*gauss (y-u) := by
  rw [Flow.D,abs_mul,abs_of_pos (bell_positive _)]
  apply mul_le_mul_of_nonneg_right _ (bell_positive _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  refine add_le_add le_rfl (mul_le_mul ((abs_sub _ _).trans (add_le_add_left hu _))
    ((abs_sub _ _).trans (add_le_add_right hu _)) (abs_nonneg _) ?_)
  linarith [abs_nonneg u,abs_nonneg (b y)]

def halfRow (b db : ℝ → ℝ) (u y : ℝ) := D (b y) y u*(1-db y)

theorem row_step (b db : ℝ → ℝ) (u y : ℝ) :
    HasDerivAt (fun t => riskFirst b db t y) (halfRow b db u y) u := by
  have hg := (gauss_deriv (y-u)).comp u ((hasDerivAt_id' u).const_sub y)
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' u).sub_const (b y)).mul_const (1-db y)).mul hg) ?_
  simp only [halfRow,Flow.D,Function.comp_apply];ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKFrozen -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def fixedFirst (b : ℝ → ℝ) (u y : ℝ) := (u-b y)*(2+(u-b y)*(y-u))*gauss (y-u)
def fixedSecond (b : ℝ → ℝ) (u y : ℝ) :=
  (2+4*(u-b y)*(y-u)+(u-b y)^2*((y-u)^2-1))*gauss (y-u)

theorem frozen_step (b : ℝ → ℝ) (u y : ℝ) :
    HasDerivAt (fun t => fixedFirst b t y) (fixedSecond b u y) u := by
  have hg := (gauss_deriv (y-u)).comp u ((hasDerivAt_id' u).const_sub y)
  have hf := (hasDerivAt_id' u).sub_const (b y)
  refine HasDerivAt.congr_deriv ((hf.fun_mul ((hf.fun_mul ((hasDerivAt_id' u).const_sub y)).const_add 2)).fun_mul hg) ?_
  simp only [fixedSecond,Function.comp_apply];ring

theorem frozen_first (h : Data μ U V M) (a u : ℝ) :
    Integrable (fixedFirst (post μ U V a) u) ∧
    deriv (fixedRisk (post μ U V a)) u = ∫ y, fixedFirst (post μ U V a) u y := by
  let b := post μ U V a
  have he : deriv b = variance μ U V a := funext fun y => (observation_derivative h a y).deriv
  have hd := risk_deriv h a u
  rw [he] at hd
  change _ = ∫ y, riskFirst (post μ U V a) (variance μ U V a) u y at hd
  rw [risk_parts (post_growth h a) (var_growth h a) (observation_derivative h a) u] at hd
  have hi := (first_integrable (post_growth h a) (var_growth h a) u).2.1
  have hf : fixedFirst b u = fun y => 2*riskBase b u y := by
    funext y;unfold fixedFirst riskBase;ring
  change Integrable (fixedFirst b u) ∧ _ = ∫ y, fixedFirst b u y
  rw [hf,integral_const_mul]
  exact ⟨hi.const_mul 2,by change deriv (fixedRisk b) u/2 = ∫ y, riskBase b u y at hd;linarith⟩

theorem frozen_second (h : Data μ U V M) (a u : ℝ) :
    Integrable (fixedSecond (post μ U V a) u) ∧
    deriv (deriv (fixedRisk (post μ U V a))) u = ∫ y, fixedSecond (post μ U V a) u y := by
  obtain ⟨R,hr,_,hu⟩ := radius h a
  let L := max R (|u|+1)
  have hl : 1 ≤ L := hr.trans (le_max_left _ _)
  obtain ⟨B,hb,hh⟩ := poly_bound hl
  have hd := mean_bound h (hu a (Metric.mem_ball_self zero_lt_one))
  have hf := (post_growth h a).1
  have he (y t : ℝ) (ht : t ∈ Metric.ball u 1) :
      ‖fixedSecond (post μ U V a) t y‖ ≤ B*weighted L y := by
    have ht' : |t| ≤ L := by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      exact le_trans (by linarith [abs_sub_abs_le_abs_sub t u]) (le_max_right R (|u|+1))
    have hw := (hh 1 t _ y (by rwa [abs_one]) ht' ((hd y).trans (le_max_left _ _))).2.2.2
    rw [one_pow,one_mul] at hw
    rw [fixedSecond,Real.norm_eq_abs,abs_mul,abs_of_pos (bell_positive _),weighted,←mul_assoc]
    exact mul_le_mul hw (tail_le ht' y) (bell_positive _).le (by positivity)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fixedFirst (post μ U V a)) (F':=fixedSecond (post μ U V a)) (x₀:=u)
    (Metric.ball_mem_nhds _ zero_lt_one) (.of_forall fun t => (frozen_first h a t).1.aestronglyMeasurable)
    (frozen_first h a u).1
    ((show Continuous (fixedSecond (post μ U V a) u) by
      unfold fixedSecond gauss;fun_prop).aestronglyMeasurable)
    (.of_forall he) ((weighted_int L).const_mul B) (.of_forall fun y t _ => frozen_step _ t y)
  exact ⟨hi.1,by rw [funext (fun t => (frozen_first h a t).2)];exact hi.2.deriv⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKSecond -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tail_times_growth {g : ℝ → ℝ} (R : ℝ) (hg : Growth g) :
    Integrable (fun y => tail R y*g y) := by
  refine decay_integrable (B:=unitFactor*Real.exp (R^2/2)) (by unfold tail;fun_prop) ?_ hg
  intro y
  unfold tail
  rw [abs_of_pos (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (Real.exp_pos _))]

theorem risk_next {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db) (u : ℝ) :
    Integrable (halfRow b db u) ∧
    HasDerivAt (fun x => ∫ y, riskFirst b db x y) (∫ y, halfRow b db u y) u := by
  let R := |u|+1
  have hi := tail_times_growth R ((major_growth hb R).mul ((Growth.con 1).sub hd).abs)
  have he : ∀ y t, t ∈ Metric.ball u (1:ℝ) →
      ‖halfRow b db t y‖ ≤ tail R y*(majorD R b y*|1-db y|) := by
    intro y t ht
    have hu : |t| ≤ R := by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      unfold R
      exact (abs_sub_abs_le_abs_sub t u).trans_lt ht |>.le |> fun h => by linarith
    have hm := major_bound hu b y
    have hp : 0 ≤ majorD R b y :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hm) (bell_positive _)
    rw [Real.norm_eq_abs,halfRow,abs_mul,←mul_assoc,mul_comm (tail R y)]
    exact mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_left
      (tail_le hu y) hp)) (abs_nonneg _)
  have hc := hb.1
  have hj := hd.1
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=riskFirst b db)
    (F':=halfRow b db) (x₀:=u) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (first_integrable hb hd t).1.aestronglyMeasurable)
    (first_integrable hb hd u).1
    ((show Continuous (halfRow b db u) by unfold halfRow Flow.D gauss;fun_prop).aestronglyMeasurable)
    (.of_forall he) hi (.of_forall fun y t _ => row_step b db t y)

theorem risk_second (h : Data μ U V M) (a u : ℝ) :
    deriv (deriv (fixedRisk (post μ U V a))) u / 2 =
      ∫ y, halfRow (post μ U V a) (variance μ U V a) u y := by
  have hb : deriv (post μ U V a) = variance μ U V a :=
    funext fun y => (observation_derivative h a y).deriv
  have he : (fun t => deriv (fixedRisk (post μ U V a)) t /2) =
      fun t => ∫ y, riskFirst (post μ U V a) (variance μ U V a) t y := by
    funext t
    rw [risk_deriv h,hb]
    rfl
  have hi := (risk_next (post_growth h a) (var_growth h a) u).2
  rw [←he] at hi
  have hj := hi.mul_const (2:ℝ)
  simp only [div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hj
  rw [hj.deriv,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]

end Wits.Gaussian.V13.FixedPath
end
end
