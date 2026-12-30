/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TraceRisk
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCalc
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TraceRisk


public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.BoxRounding
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TraceRisk


public import Wits.Benchmark

public import WitsBenchmark.PracWayHeight
public import WitsBenchmark.PracVol
public import WitsBenchmark.PracPocketProof
public import Wits.Benchmark
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior



public import Wits.CentralMean
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.PracParts

public import Wits.CentralMean
public import WitsBenchmark.PracTraceShift_M
public import WitsBenchmark.PracInRectangle

public import WitsBenchmark.PracInPoly

public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.PracLocal
public import WitsBenchmark.PracSpan

public import WitsBenchmark.PracInDifferent
public import WitsBenchmark.PracWayTransport
public import WitsBenchmark.PracIncoming
public import WitsBenchmark.PracRiseTravel

/- Source module: PracWayBarrier -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem ratio_after_gap (hm : Monotone h) (hd : Differentiable ℝ h)
    (hh : ∀ y, 0 ≤ deriv h y+h y*(h y+g))
    (hg : 0 < g) (hq : 0 < q) (h0 : -g/(1+q) ≤ h a) (hy : a ≤ y) :
    -g/(1+q*exp (g*(y-a))) ≤ h y := by
  have hp (z : ℝ) (hz : a ≤ z) : 0 < h z+g := by
    have h1 : -g < -g/(1+q) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [mul_pos hg hq]
    linarith only [h1,h0,hm hz]
  let F := fun z : ℝ => exp (g*(z-a)) * h z / (h z+g)
  have hF (z : ℝ) (hz : a ≤ z) :
      HasDerivAt F (exp (g*(z-a))*g*(deriv h z+h z*(h z+g))/(h z+g)^2) z := by
    have h1 := ((((hasDerivAt_id' z).sub_const a).const_mul g).exp.fun_mul (hd z).hasDerivAt).div
      ((hd z).hasDerivAt.add_const g) (hp z hz).ne'
    convert h1 using 1
    ring
  have h1 : F a ≤ F y := by
    rcases hy.eq_or_lt with rfl|hu
    · exact le_rfl
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F _ hu
      (fun t ht => (hF _ ht.1).continuousAt.continuousWithinAt)
      (fun t ht => hF t ht.1.le)
    have h2 : 0 ≤ exp (g*(z-a))*g*(deriv h z+h z*(h z+g))/(h z+g)^2 :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hg.le) (hh _)) (sq_nonneg _)
    rw [he,le_div_iff₀ (sub_pos.mpr hu),zero_mul] at h2
    exact sub_nonneg.mp h2
  have h2 : -1/q ≤ F a := by
    unfold F
    rw [sub_self,mul_zero,Real.exp_zero,one_mul,div_le_div_iff₀ hq (hp a le_rfl)]
    rw [div_le_iff₀ (by positivity)] at h0
    linarith only [h0]
  have h3 := h2.trans h1
  unfold F at h3
  rw [div_le_div_iff₀ hq (hp y hy)] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith only [h3]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayGap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
def EmptyGap (T : ℝ → ℝ) (u g : ℝ) := ∀ x, T x ≤ u-g ∨ u ≤ T x

theorem empty_of_jump (hm : Monotone T) (hj : g ≤ T r - leftSignal T r) :
    EmptyGap T (T r) g := by
  intro x
  rcases lt_or_ge x r with hx|hx
  · have h1 : BddAbove (T '' Iio r) :=
      ⟨T r,by rintro _ ⟨y,hy,rfl⟩; exact hm (le_of_lt hy)⟩
    have h2 : T x ≤ leftSignal T r := le_csSup h1 (mem_image_of_mem T hx)
    exact .inl (by linarith only [h2,hj])
  exact .inr (hm hx)

theorem gap_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hg : 0 ≤ g) (hs : ∀ᵐ x ∂ν, x ≤ u-g ∨ u ≤ x) (y : ℝ) :
    0 ≤ deriv (post ν) y+(post ν y-u)*(post ν y-u+g) := by
  have he : 0 ≤ Q ν y+(g-2*u)*M ν y+(u^2-u*g)*Z ν y := by
    unfold Q M Z
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (Qint ν y) ((Mint ν y).const_mul (g-2*u)),
      ← integral_add (f:=fun a => a^2*W y a + (g-2*u)*(a*W y a)) ((Qint ν y).add ((Mint ν y).const_mul (g-2*u))) ((Zint ν y).const_mul _)]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    rw [show x^2*W y x+(g-2*u)*(x*W y x)+(u^2-u*g)*W y x =
      (x-u)*(x-u+g)*W y x by ring]
    apply mul_nonneg _ (Wpos _ _).le
    rcases hx with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  have hz := Zpos ν y
  rw [(posterior_variance ν y).deriv,loss_eq,post]
  refine le_trans (div_nonneg he hz.le) (le_of_eq ?_)
  field_simp
  ring

theorem gap_ineq (ht : T ∈ p.canonical) (hg : 0 ≤ g) (hs : EmptyGap T u g) (z : ℝ) :
    let H := fun w => p.fit T (u+w)-u
    0 ≤ deriv H z+H z*(H z+g) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h1 : ∀ᵐ x ∂p.source.map T, x ≤ u-g ∨ u ≤ x := by
    exact (ae_map_iff ht.1.sig.aemeasurable
      (measurableSet_le measurable_id measurable_const |>.union
        (measurableSet_le measurable_const measurable_id))).mpr (.of_forall hs)
  have h2 : HasDerivAt (fun w => p.fit T (u+w)-u) (deriv (p.fit T) (u+z)) z := by
    have h3 : DifferentiableAt ℝ (p.fit T) (u+z) :=
      (posterior_variance _ _).differentiableAt
    simpa using (h3.hasDerivAt.comp z ((hasDerivAt_id' z).const_add u)).sub_const u
  dsimp only
  rw [h2.deriv]
  exact gap_moments hg h1 _

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem tail_145 : 0.073 < noise.real (Iic (-1.45)) := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.45)) = TableBound.Q 1.45 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.45) = Ici 1.45 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hu := (TableBound.approx_bounds true 3 (x:=1.45) (by norm_num)).2
  have hb : TableBound.unnorm true 1.45 ≤ 1.0701 := by
    exact hu.trans (by norm_num [TableBound.approx,TableBound.element,TableBound.baseTerm,
      Finset.sum_range_succ,Nat.factorial])
  have hv : unitFactor ≤ 0.39895 := by
    have h := TableBound.normal_box.2
    norm_num [TableBound.prec,TableBound.cHigh] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hb norm_pos.le,hv]

theorem trace_noise (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hr : R h u ≤ 0.24) :
    -4.2/(1+1.30) ≤ h (u + -1.45)-u := by
  by_contra! hh
  let k : ℝ := (4.2/(1+1.30))^2
  let S := Iic (-1.45:ℝ)
  have hi : Integrable (S.indicator (fun _ => k)) noise :=
    (integrable_const k).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => k) z ≤ (u-h (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : h (u+z) ≤ h (u + -1.45) := hm (add_le_add le_rfl hz)
      exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.2/(1+1.30))
        (by linarith only [hh,hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul] at he
  unfold k at he
  linarith only [he,tail_145]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracRiseEndpoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem score_iff : heightScore c z v ≤ b ↔ v-c ≤ b * exp (v^2/2-v*z) := by
  rw [heightScore,likelihood,show v^2/2-v*z = -(v*z-v^2/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]

theorem negative_end (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w)
    (hb : b ≤ 0) (hl : -c ≤ b) (hu : heightScore c z w ≤ b) :
    heightScore c z v ≤ b := by
  let y := v/w
  have hy : 0 ≤ y := div_nonneg hv.1 hw.le
  have h1 : 0 ≤ 1-y := sub_nonneg.mpr ((div_le_one hw).mpr hv.2)
  have h2 : y*w=v := div_mul_cancel₀ _ hw.ne'
  have h3 : v^2/2-v*z ≤ (1-y)*0 + y*(w^2/2-w*z) := by
    nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),congrArg (fun m : ℝ => m*w) h2,
      congrArg (fun m : ℝ => m*z) h2]
  have h4 : exp (v^2/2-v*z) ≤ (1-y)*exp 0 + y*exp (w^2/2-w*z) :=
    (Real.exp_le_exp.mpr h3).trans (convexOn_exp.2 (mem_univ _) (mem_univ _) h1 hy (by ring))
  rw [Real.exp_zero] at h4
  rw [score_iff] at hu ⊢
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hu hy,
    mul_le_mul_of_nonneg_left hl h1,h2]) (mul_le_mul_of_nonpos_left h4 hb)

theorem positive_end (hv : v ≤ w) (hc : c ≤ w) (ht : (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ heightScore c z w := by
  rw [score_iff,heightScore,likelihood,mul_assoc,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w*z-w^2/2+(v^2/2-v*z)))
    (sub_nonneg.mpr hc)
  apply le_trans _ h
  have hh := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (w-v))
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv),hh]

theorem score_end (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w) (ht : (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ max (-c) (heightScore c z w) := by
  rcases le_total c w with hc|hc
  · exact (positive_end hv.2 hc ht).trans (le_max_right ..)
  apply negative_end hw hv _ (le_max_left ..) (le_max_right ..)
  rw [heightScore,likelihood]
  exact max_le (by linarith only [hc,hw])
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (Real.exp_pos _).le)

theorem score_ray (ha : a ≤ v) (hl : 0 < l) (hx : x = max a (z+l)) :
    heightScore c z v ≤ exp (x*z-x^2/2+l*(x-c)-1)/l := by
  have hs : (z+l-x)*(v-x) ≤ 0 := by
    rw [hx]
    rcases le_total a (z+l) with h|h
    · rw [max_eq_right h,sub_self,zero_mul]
    rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr ha)
  rw [heightScore,likelihood,le_div_iff₀ hl]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (l*(v-c)-1))
    (Real.exp_pos (v*z-v^2/2)).le
  rw [← Real.exp_add] at he
  refine le_trans (le_trans (le_of_eq (by ring)) he) (Real.exp_le_exp.mpr ?_)
  linarith only [hs,sq_nonneg (v-x)]

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseCosts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {a₁ a₂ a₃ a₄ a₅ a₆ : ℤ} {U : Band} {W : Attempt}

theorem ray_cost (h : 0 < a₃) (hx : peak a₁ a₂ a₃ a₄ ≤ 12*den)
    (hv : read a₄ ≤ v) (hu : 0 ≤ point a₅) :
    exp (-point a₅)*heightScore (read a₂) (read a₁) v ≤ val (ray a₁ a₂ a₃ a₄ a₅) := by
  have h1 : point (peak a₁ a₂ a₃ a₄) ≤ 12 := by
    unfold point
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hx
  have he := round_upper (m₀:=10000) (q:=peak a₁ a₂ a₃ a₄ - a₅) h
    (by rw [point_sub];linarith only [h1,hu])
  rw [point_sub,sub_eq_add_neg,Real.exp_add,peak_eq] at he
  apply le_trans (mul_le_mul_of_nonneg_left (score_ray hv (read_pos.mpr h) rfl)
    (Real.exp_pos (-point a₅)).le)
  refine le_trans (le_of_eq ?_) he
  rw [show read a₃ = (a₃:ℝ)/10000 by rfl]
  push_cast;ring

theorem ray_cover (h : 0 < a₃) (hx : peak a₁ a₂ a₃ a₄ ≤ 12*den)
    (hv : read a₄ ≤ v) (hb : 0 < U.base) (hi : 0 ≤ a₅) (hs : read a₅ ≤ s) :
    kernel (read U.base) s*heightScore (read a₂) (read a₁) v ≤
      val (ray a₁ a₂ a₃ a₄ (offset U a₅)) := by
  have he := ray_cost h hx (v:=max (read a₄) (read a₂)) (le_max_left ..) (offset_pos hb hi)
  by_cases hn : 0 ≤ heightScore (read a₂) (read a₁) v
  · exact le_trans (mul_le_mul_of_nonneg_right (kernel_bound hb hi hs) hn)
      (ray_cost h hx hv (offset_pos hb hi))
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (kernel_pos ..).le (le_of_not_ge hn))
    (le_trans (mul_nonneg (Real.exp_pos _).le
      (show 0 ≤ heightScore (read a₂) (read a₁) (max (read a₄) (read a₂)) from
        mul_nonneg (sub_nonneg.mpr (le_max_right ..)) (Real.exp_pos _).le)) he)

theorem ceiling_exp (hi : 0 ≤ point a₅) :
    -read a₂ * exp (-point a₅) ≤ val (roundTop (-a₂) 10000 (-a₅)) := by
  have he : point (-a₅) = -point a₅ := by simp [point,neg_div]
  have h1 := round_upper (m₀:=-a₂) (q:=-a₅) (by decide : (0:ℤ)<10000) (by rw [he];linarith only [hi])
  rw [he,Int.cast_neg,Int.cast_ofNat,neg_div] at h1
  exact h1

theorem top_exp (hz : -40000 ≤ a₁ ∧ a₁ ≤ 40000) (hi : 0 ≤ point a₅) :
    heightScore (read a₂) (read a₁) (read a₃)*exp (-point a₅) ≤
      val (roundTop (a₃-a₂) 10000 (arg a₁ a₂ a₃-a₅)) := by
  have hx : read a₁ ∈ Icc (-4:ℝ) 4 := by
    unfold read
    constructor <;> linarith only [show (-40000:ℝ) ≤ a₁ by exact_mod_cast hz.1,
      show (a₁:ℝ) ≤ 40000 by exact_mod_cast hz.2]
  have he := round_upper (m₀:=a₃-a₂) (q:=arg a₁ a₂ a₃-a₅) (by decide : (0:ℤ)<10000)
    (by rw [point_sub,arg_eq];linarith only [hi,sq_nonneg (read a₁-read a₃),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)])
  rw [point_sub,sub_eq_add_neg (point _),Real.exp_add,arg_eq,Int.cast_sub,Int.cast_ofNat,sub_div] at he
  rw [heightScore,likelihood,mul_assoc]
  exact he

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseCap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {a₁ a₂ a₃ a₄ a₅ a₆ : ℤ} {U : Band} {W : Attempt}

theorem end_point (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w)
    (h : c ≤ w → (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ max (-c) (heightScore c z w) := by
  rcases le_total c w with h1|h1
  · exact score_end hw hv (h h1)
  exact negative_end hw hv (max_le (by linarith only [hw,h1])
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (Real.exp_pos _).le))
    (le_max_left ..) (le_max_right ..)

theorem front (hz : -40000 ≤ a₁ ∧ a₁ ≤ 40000)
    (hh : 0 < a₃) (hc : 0 ≤ a₂)
    (hn : ¬ (a₂ ≤ a₃ ∧ 100000000 < (a₃-a₂)*(a₃-a₁)))
    (hv : v ∈ Icc (0:ℝ) (read a₃)) (hb : 0 < U.base)
    (hi : 0 ≤ a₅) (hj : 0 ≤ a₆) (hs : s ∈ Icc (read a₅) (read a₆)) :
    kernel (read U.base) s * heightScore (read a₂) (read a₁) v ≤
      val (capR a₁ a₂ a₃ (offset U a₅) (offset U a₆)) := by
  have h1 : read a₂ ≤ read a₃ → (read a₃-read a₂)*(read a₃-read a₁) ≤ 1 := by
    intro h
    have hs' : (a₃-a₂)*(a₃-a₁) ≤ 100000000 :=
      le_of_not_gt (fun h' => hn ⟨read_le.mp h,h'⟩)
    have h' : ((a₃:ℝ)-a₂)*((a₃:ℝ)-a₁) ≤ 100000000 := by exact_mod_cast hs'
    unfold read
    linarith only [h']
  have h2 := end_point (read_pos.mpr hh) hv h1
  have h3 : 0 ≤ read a₅ := by unfold read;positivity
  have h4 := (kernel_pos (read U.base) s).le
  have h5 := kernel_drop (read_pos.mpr hb).le (h3.trans hs.1) hs.2
  have h6 := kernel_drop (read_pos.mpr hb).le h3 hs.1
  rw [capR,val_max,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right h2 h4)
  rw [max_mul_of_nonneg _ _ h4]
  apply max_le_max
  · have ht := ceiling_exp (a₂:=a₂) (offset_pos hb hj)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonpos_left h5 (by unfold read;exact neg_nonpos.mpr (by positivity))) ht
  split
  next h =>
    have ht := top_exp (a₂:=a₂) (a₃:=a₃) hz (offset_pos hb hj)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonpos_left h5
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (read_le.mpr h.le)) (Real.exp_pos _).le)) ht
  next h =>
    have ht := top_exp (a₂:=a₂) (a₃:=a₃) hz (offset_pos hb hi)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonneg_left h6
      (mul_nonneg (sub_nonneg.mpr (read_le.mpr (le_of_not_gt h))) (Real.exp_pos _).le)) ht

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseBin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {W : Attempt}
structure Trial (U : Band) (W : Attempt) : Prop where
  base : 64000 ≤ U.base
  rate : 0 < U.k
  cost : 600 ≤ W.c
  right : 0 < W.allL
  left : 0 < W.farL
  low : -40000 ≤ W.z
  high : W.z ≤ 40000
  allExp : peak W.z W.c W.allL 0 ≤ 12*den
  farExp : peak W.z W.c W.farL 34000 ≤ 12*den
  sum : sumTop U W 180 + 40*ray W.z W.c W.allL 0 (offset U 90000) ≤ 0

theorem can_use (hb : 64000 ≤ U.base) (hk : 0 < U.k) (h : accept U W = true) : Trial U W := by
  simp only [accept,decide_eq_true_eq] at h
  exact ⟨hb,hk,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

def mark (n : ℕ) := read (spot n)
theorem mark_eq (n : ℕ) : mark n = (n:ℝ)/20 := by
  rw [mark,read,spot,Int.ofNat_eq_natCast]
  push_cast;ring

theorem read_base (h : Trial U W) : 6.4 ≤ read U.base :=
  le_trans (by norm_num [read] : (6.4:ℝ) ≤ read 64000) (read_le.mpr h.base)
theorem read_cost (h : Trial U W) : 0.06 ≤ read W.c :=
  le_trans (by norm_num [read] : (0.06:ℝ) ≤ read 600) (read_le.mpr h.cost)

theorem bin (h : Trial U W) (hs : s ∈ Icc (mark n) (mark (n+1)))
    (hv : allowed (read U.k) (read U.l) (read U.j) (mark (n+1)) v) :
    kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ val (sumCell U W n) := by
  have hb : 0 < U.base := lt_of_lt_of_le (by decide : (0:ℤ)<64000) h.base
  have hi (n : ℕ) : 0 ≤ spot n := by rw [spot,Int.ofNat_eq_natCast];positivity
  rw [sumCell]
  dsimp only
  split
  next =>
    exact ray_cover h.right h.allExp (le_trans (by norm_num [read]) hv.1) hb (hi n) hs.1
  next hh =>
    have hh' := not_or.mp hh
    have h0 : ¬read U.l ≤ mark (n+1) := fun he => hh'.1 (read_le.mp he)
    have hm (hh : v ≤ max 0.06 (mark (n+1)/read U.k)) :=
      front ⟨h.low,h.high⟩ (read_pos.mp (roof_pos U (spot (n+1))))
        (le_trans (by decide) h.cost) hh'.2 ⟨hv.1,hh.trans (roof_ge h.rate _)⟩ hb (hi n) (hi (n+1)) hs
    rcases hv.2 with hv'|hv'|hv'
    · split
      · rw [val_max];exact le_max_of_le_left (hm hv')
      exact hm hv'
    · rw [if_pos (read_le.mp hv'.1),val_max]
      apply le_max_of_le_right
      exact ray_cover h.left h.farExp (le_trans (by norm_num [read]) hv'.2) hb (hi n) hs.1
    exact (h0 hv').elim

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseAverage -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

open Central
def integrand (p : Parameters) (T : ℝ → ℝ) (r z c s : ℝ) :=
  dens p (r+s)*heightScore c z (T (r+s)-T r)

theorem average (ht : T ∈ p.canonical) (r z c : ℝ) :
    Integrable (integrand p T r z c) ∧
    (∫ s in Ioi (0:ℝ), integrand p T r z c s) =
      ∫ x in Ioi r, heightScore c z (T x-T r) ∂p.source := by
  let F := fun x => heightScore c z (T x-T r)
  have h := (source_integral (p:=p) (score_int ht.1.sig (T r) z c)).1
  constructor
  · exact ((measurePreserving_add_left volume r).integrable_comp h.aestronglyMeasurable).mpr h
  symm
  rw [← integral_indicator measurableSet_Ioi,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ r,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : r+s ∈ Ioi r ↔ s ∈ Ioi (0:ℝ) := by simp
  simp only [indicator,he,smul_eq_mul,dens,integrand]
  split <;> simp

theorem height (ht : T ∈ p.canonical) (hc : 0 ≤ c)
    (h : (∫ s in Ioi (0:ℝ), integrand p T r z c s) ≤ 0) :
    p.fit T (T r+z)-T r ≤ c := by
  rw [(average ht r z c).2] at h
  apply eq_S4_6 ht hc (r:=r) (fun _ hx => mono_choice p.Kpos (Remote.canonical_policy ht).opt hx.le)
  rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg h

def tail (s x : ℝ) := exp ((-0.5)*(x-s))

theorem end_integral (s : ℝ) : Integrable (tail s) (volume.restrict (Ioi s)) ∧
    (∫ x in Ioi s, tail s x) = 2 := by
  have h : (∫ x in Ioi s, tail s x) = 2 := by
    rw [← integral_indicator measurableSet_Ioi,← integral_add_right_eq_self _ s]
    have he : (fun x : ℝ => (Ioi s).indicator (tail s) (x+s)) =
        (Ioi 0).indicator (fun x => exp ((-0.5)*x)) := by
      funext x
      have hh : x+s ∈ Ioi s ↔ x ∈ Ioi (0:ℝ) := by simp
      simp only [indicator,hh,tail,add_sub_cancel_right]
    rw [he,integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi (by norm_num)]
    norm_num
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem kernel_end (ha : 12.5 ≤ a+s) (hx : s ≤ x) :
    kernel a x ≤ kernel a s * tail s x := by
  rw [kernel,kernel,tail,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx),sq_nonneg (x-s)]

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {W : Attempt}

def span (U : Band) (T : ℝ → ℝ) (r : ℝ) :=
  ∀ s, 0 ≤ s → allowed (read U.k) (read U.l) (read U.j) s (T (r+s)-T r)

def data (p : Parameters) (T : ℝ → ℝ) (r : ℝ) (W : Attempt) :=
  integrand p T r (read W.z) (read W.c)

def mass (p : Parameters) (r : ℝ) (U : Band) (W : Attempt) :=
  factor p r (read U.base) (cut (read U.k) (read U.l) (read U.j) (read W.c))

theorem apply_trial (hp : p.σ=5) (hr : read U.base ≤ r) (h : Trial U W) (ha : span U T r)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hh : ∀ v, allowed (read U.k) (read U.l) (read U.j) t v →
      kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ b) :
    data p T r W s ≤ mass p r U W * b := by
  have he : cover (read U.k) (read U.l) (read U.j) (read W.z) (read W.c) t
      (b / kernel (read U.base) s) :=
    fun v hv => (le_div_iff₀ (kernel_pos ..)).mpr (by rw [mul_comm];exact hh v hv)
  have hh' := use_cover hp hr (read_pos.mpr h.rate) (read_cost h) ht (ha s hs) he
  rw [mul_div_cancel₀ _ (kernel_pos ..).ne'] at hh'
  exact hh'

theorem running (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) (n : ℕ) :
    (∫ s in (0:ℝ)..mark n, data p T r W s) ≤ mass p r U W * val (sumTop U W n)/20 := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  induction n with
  | zero => simp [mark_eq,val,sumTop]
  | succ n ih =>
    have h0 : 0 ≤ mark n := by rw [mark_eq];positivity
    have h1 : mark (n+1)-mark n = 1/20 := by rw [mark_eq,mark_eq];push_cast;ring
    have he : sumTop U W (n+1) = sumTop U W n + sumCell U W n := by
      simp [sumTop,List.range_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=mark n)) hi.intervalIntegrable,he,
      show ∀ a b, val (a+b) = val a + val b by intros;unfold val;rw [Int.cast_add,add_div],
      mul_add,add_div]
    apply add_le_add ih
    have he' : (∫ _s in (mark n)..(mark (n+1)), mass p r U W * val (sumCell U W n)) =
        mass p r U W * val (sumCell U W n)/20 := by
      rw [intervalIntegral.integral_const,h1,smul_eq_mul];ring
    rw [← he']
    apply intervalIntegral.integral_mono_on (by linarith only [h1]) hi.intervalIntegrable
      intervalIntegrable_const
    exact fun s hs => apply_trial hp hr h ha (h0.trans hs.1) hs.2 (fun _ hv => bin h hs hv)

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {W : Attempt}
def last (U : Band) (W : Attempt) := val (ray W.z W.c W.allL 0 (offset U 90000))

theorem ray_last (h : Trial U W) (hv : 0 ≤ v) :
    kernel (read U.base) 9 * heightScore (read W.c) (read W.z) v ≤ last U W :=
  ray_cover h.right h.allExp (le_trans (by norm_num [read]) hv)
    (lt_of_lt_of_le (by decide) h.base) (by decide) (by norm_num [read])

theorem end_ray (h : Trial U W) (hv : 0 ≤ v) (hs : 9 ≤ s) :
    kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ last U W * tail 9 s := by
  have h1 : 0 ≤ last U W := by
    have hh := ray_last h (show 0 ≤ read W.c by linarith only [read_cost h])
    simpa [heightScore] using hh
  have ht : 0 < tail 9 s := Real.exp_pos _
  rcases le_total (heightScore (read W.c) (read W.z) v) 0 with hp|hp
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (kernel_pos ..).le hp) (mul_nonneg h1 ht.le)
  have hk := kernel_end (a:=read U.base) (by linarith only [read_base h]) hs
  apply le_trans (mul_le_mul_of_nonneg_right hk hp)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ray_last h hv) ht.le

theorem final_integral (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) :
    (∫ s in Ioi (9:ℝ), data p T r W s) ≤ mass p r U W * (last U W*2) := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  obtain ⟨hv,he⟩ := end_integral 9
  have he' : (∫ s in Ioi (9:ℝ), mass p r U W * (last U W*tail 9 s)) =
      mass p r U W * (last U W*2) := by rw [integral_const_mul,integral_const_mul,he]
  rw [← he']
  apply integral_mono_ae hi.integrableOn ((hv.const_mul _).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hh : 9 ≤ s := le_of_lt hs
  exact apply_trial hp hr h ha ((by norm_num : (0:ℝ) ≤ 9).trans hh) le_rfl
    (fun _ hm => end_ray h hm.1 hh)

theorem global_height (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) :
    p.fit T (T r+read W.z)-T r ≤ read W.c := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  apply height ht (by linarith only [read_cost h])
  change (∫ s in Ioi (0:ℝ), data p T r W s) ≤ 0
  have h1 := running ht hp hr h ha 180
  rw [show mark 180 = 9 by norm_num [mark_eq],intervalIntegral.integral_of_le (by norm_num)] at h1
  have h2 := final_integral ht hp hr h ha
  have h3 : Ioi (0:ℝ) = Ioc (0:ℝ) 9 ∪ Ioi 9 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 9 with hx'|hx'
      · exact .inl ⟨hx,hx'⟩
      exact .inr hx'
    rintro (⟨hx,_⟩|hx)
    · exact hx
    linarith only [hx]
  have h4 : Disjoint (Ioc (0:ℝ) 9) (Ioi 9) :=
    disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hx.2) hy)
  rw [h3,setIntegral_union h4 measurableSet_Ioi hi.integrableOn hi.integrableOn]
  apply le_trans (add_le_add h1 h2)
  have h5 : val (sumTop U W 180) + 40*last U W ≤ 0 := by
    have h6 : (sumTop U W 180:ℝ)+40*(ray W.z W.c W.allL 0 (offset U 90000):ℝ) ≤ 0 :=
      by exact_mod_cast h.sum
    unfold last val
    linarith only [h6]
  have h7 : 0 ≤ mass p r U W := factor_nonneg ..
  linarith only [mul_nonpos_of_nonneg_of_nonpos h7 h5]

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {A : List Attempt}

def entry (A : List Attempt) (i : ℕ) := A[i]?.getD ⟨0,0,0,0⟩
def located (A : List Attempt) :=
  decide (A.length = 129) && (List.range 129).all
    (fun i => decide ((entry A i).z = 250*Int.ofNat i))
def field (A : List Attempt) (i : ℕ) := read (entry A i).c
def heights (h : ℝ → ℝ) (u : ℝ) (A : List Attempt) :=
  ∀ i : ℕ, i < 129 → ∀ z : ℝ, z ≤ (i:ℝ)/40 → h (u+z)-u ≤ field A i

structure Ready (U : Band) (A : List Attempt) : Prop where
  base : 64000 ≤ U.base
  rate : 0 < U.k
  shape : located A = true
  costs : A.all (accept U) = true

theorem heights_of_ready (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Ready U A) (ha : span U T r) :
    heights (p.fit T) (T r) A := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := h.shape
  rw [located,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  intro i hi z hz
  have he := of_decide_eq_true (hh.2 i (List.mem_range.mpr hi))
  have hx : read (entry A i).z = (i:ℝ)/40 := by
    rw [read,he,Int.ofNat_eq_natCast]
    push_cast;ring
  have hm : entry A i ∈ A := by
    have hl : i < A.length := by rw [hh.1];exact hi
    rw [entry,List.getElem?_eq_getElem hl,Option.getD_some]
    exact List.getElem_mem hl
  have hd := can_use h.base h.rate (List.all_eq_true.mp h.costs _ hm)
  rw [← hx] at hz
  exact (sub_le_sub (post_mono _ (add_le_add le_rfl hz)) le_rfl).trans (global_height ht hp hr hd ha)

theorem heights_of_row (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hrow : TravelSpec V a b j) (hv : R (p.fit T) (T r) ≤ V)
    (hd : 1.5 ≤ T r-r) (he : e ≤ min (T r-r) 4.6-1.5)
    (hr : read U.base ≤ r) (h : Ready U A)
    (ha : read U.k ≤ a+0.28*e) (hb : read U.l ≤ b+0.65*e) (hj : read U.j ≤ j+0.8*e) :
    heights (p.fit T) (T r) A :=
  heights_of_ready ht hp hr h (fun _ hs => physical ht hk hrow hv hd he (read_pos.mpr h.rate)
    ha hb hj hs)

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracInLow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem tail_172 : 0.04268 < noise.real (Iic (-1.72)) := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.72)) = TableBound.Q 1.72 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.72) = Ici 1.72 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hu := (TableBound.approx_bounds true 4 (x:=1.72) (by norm_num)).2
  have hb : TableBound.unnorm true 1.72 ≤ 1.1463 := by
    exact hu.trans (by norm_num [TableBound.approx,TableBound.element,TableBound.baseTerm,
      Finset.sum_range_succ,Nat.factorial])
  have hv : unitFactor ≤ 0.39895 := by
    have h := TableBound.normal_box.2
    norm_num [TableBound.prec,TableBound.cHigh] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hb norm_pos.le,hv]


def conditions (V g k : ℝ) :=
  (V=0.24 ∧ g=5 ∧ k=1.10) ∨ (V=0.24 ∧ g=4.2 ∧ k=0.76) ∨ (V=0.27 ∧ g=4.2 ∧ k=0.66)

theorem values (hc : conditions V g k) :
    0 < g ∧ 0 < k ∧ V < 0.04268*(g/(1+k))^2 := by
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num

theorem starts (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hg : ∀ y, |H y| ≤ 2*|y|+B) (hr : R H u ≤ V) (ha : conditions V g k) :
    -g/(1+k) ≤ H (u + -1.72)-u := by
  by_contra! hh
  obtain ⟨hp,hq,hv⟩ := values ha
  let m : ℝ := (g/(1+k))^2
  let S := Iic (-1.72:ℝ)
  have hi : Integrable (S.indicator (fun _ => m)) noise :=
    (integrable_const m).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => m) z ≤ (u-H (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : H (u+z) ≤ H (u + -1.72) := hm (add_le_add le_rfl hz)
      rw [neg_div] at hh
      exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ g/(1+k)) (by linarith only [hh,hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul] at he
  unfold m at he
  exact (not_le.mpr hv) (le_trans (mul_le_mul_of_nonneg_right tail_172.le (sq_nonneg _)) he)

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInWalls -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def localH (p : Parameters) (T : ℝ → ℝ) (r z : ℝ) := p.fit T (T r+z)-T r

theorem physical_gap (ht : T ∈ p.canonical) (hg : 0 < g)
    (hj : g ≤ T r - leftSignal T r) :
    Monotone (localH p T r) ∧ Differentiable ℝ (localH p T r) ∧
      ∀ z, 0 ≤ deriv (localH p T r) z + localH p T r z*(localH p T r z+g) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hs := empty_of_jump (mono_choice p.Kpos (Remote.canonical_policy ht).opt) hj
  refine ⟨fun x y h => sub_le_sub (post_mono _ (add_le_add le_rfl h)) le_rfl,?_,gap_ineq ht hg.le hs⟩
  intro z
  have h : DifferentiableAt ℝ (p.fit T) (T r+z) :=
    (posterior_variance _ _).differentiableAt
  exact (h.comp z ((differentiableAt_id (x:=z)).const_add (T r))).sub_const (T r)

theorem low_wall (ht : T ∈ p.canonical) (ha : conditions V g k) (hj : g ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ V) (hz : -1.72 ≤ z) :
    -g/(1+k*exp (g*(z+1.72))) ≤ localH p T r z := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hg,hk,_⟩ := values ha
  obtain ⟨hm,hd,hh⟩ := physical_gap ht hg hj
  have h0 : -g/(1+k) ≤ localH p T r (-1.72) :=
    starts (post_cont _) (post_mono _) (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hr ha
  simpa only [sub_neg_eq_add] using ratio_after_gap hm hd hh hg hk h0 hz

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInParts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def rate (g b d z h : ℝ) := (d-(z+g)*b)*h-b*h^2

def credit (β δ H : ℝ → ℝ) (g z : ℝ) :=
  rate g (β z) (δ z) z (H z) * bell z

theorem credit_cont (hb : Continuous β) (hd : Continuous δ) (hh : Continuous H) :
    Continuous (credit β δ H g) := by
  have hc : Continuous bell := by unfold bell gaussianPDFReal;fun_prop
  unfold credit rate
  fun_prop

theorem below_deriv (hc : Continuous G) (hd : ∀ x, HasDerivAt F (δ x) x)
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, G x ≤ δ x) :
    (∫ z in a..b, G z) ≤ F b-F a := by
  rcases hab.eq_or_lt with h'|h'
  · rw [h',intervalIntegral.integral_same,sub_self]
  let A := fun y => F y-(∫ z in a..y, G z)
  have he (x : ℝ) : HasDerivAt A (δ x-G x) x :=
    (hd x).sub (Central.primitive hc a x)
  have hm : Continuous A := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  obtain ⟨x,hx,hy⟩ := exists_hasDerivAt_eq_slope A _ h' hm.continuousOn (fun x _ => he x)
  have h1 := sub_nonneg.mpr (h x (Ioo_subset_Icc_self hx))
  rw [hy] at h1
  dsimp only [A] at h1
  rw [intervalIntegral.integral_same,le_div_iff₀ (sub_pos.mpr h')] at h1
  linarith only [h1]

theorem gap_average (hd : Differentiable ℝ H) (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z) :
    (∫ z in a..b, credit β δ H g z) ≤ β b*H b*bell b - β a*H a*bell a := by
  have he (z : ℝ) := (hb z).mul (hd z).hasDerivAt
  have hf : Continuous β := continuous_iff_continuousAt.mpr fun z => (hb z).continuousAt
  apply below_deriv (credit_cont hf hc hd.continuous) (Scatter.flux_derivative he) hab
  intro z hz
  unfold credit
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)
  simp only [rate,Scatter.fluxD]
  try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  linarith only [mul_nonneg (hn z hz) (hg z)]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInNegative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def negSide (H : ℝ → ℝ) (z : ℝ) := min (H z) 0

theorem left_credit (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z)
    (hl : β a=0) (hr : β b*H b=0) (hu : H b ≤ 0) :
    (∫ z in a..b, credit β δ (negSide H) g z) ≤ 0 := by
  have ht := gap_average hd hg hb hc hab hn
  rw [hl,hr,zero_mul,zero_mul,zero_mul,sub_zero] at ht
  apply le_trans (le_of_eq _) ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  unfold credit negSide
  rw [min_eq_left ((hm hz.2).trans hu)]

theorem right_credit (hm : Monotone H) (hab : a ≤ b) (hl : 0 ≤ H a) :
    (∫ z in a..b, credit β δ (negSide H) g z) = 0 := by
  apply Eq.trans _ (show (∫ _z in a..b, (0:ℝ))=0 by simp)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  unfold credit negSide
  rw [min_eq_right (hl.trans (hm hz.1))]
  simp [rate]

theorem negative_credit (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z) (hl : β a=0) (hr : β b=0) :
    (∫ z in a..b, credit β δ (negSide H) g z) ≤ 0 := by
  rcases le_total 0 (H a) with h|h
  · exact (right_credit hm hab h).le
  rcases le_total (H b) 0 with h'|h'
  · exact left_credit hd hm hg hb hc hab hn hl (by rw [hr,zero_mul]) h'
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hd.continuous.continuousOn ⟨h,h'⟩
  have hi := credit_cont (β:=β) (g:=g) (H:=negSide H)
    (continuous_iff_continuousAt.mpr (fun z => (hb z).continuousAt)) hc (hd.continuous.min continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a x)
    (hi.intervalIntegrable x b),right_credit hm hx.2 he.ge,add_zero]
  exact left_credit hd hm hg hb hc hx.1 (fun z hz => hn z ⟨hz.1,hz.2.trans hx.2⟩)
    hl (by rw [he,mul_zero]) he.le

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInForce -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def baseCost (t z v : ℝ) :=
  likelihood t z * (((z-t)^2-1)/2*v^2-2*(z-t+t*((z-t)^2-1)/2)*v)

def boundCost (t l η z v : ℝ) :=
  baseCost t z v + l*v^2 + η*(z*v^2-2*v)

theorem evaluated {H : ℝ → ℝ} (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hh : ∀ y, |H y| ≤ 2*|y|+B) (t : ℝ) :
    Avg (fun z => baseCost t z (H z)) (deriv (deriv (R H)) t/2-1) := by
  obtain ⟨hv,hq,hw⟩ := turn_growth hc hb hh (e:=1) (by norm_num) t
  have h0 := avg_bend hv hq hw
  rw [(turn_right_formula hc (forced hc hm hb hh) t 0).2.2,add_zero] at h0
  simp only [turn,one_mul] at h0
  have h1 : Avg (fun z => bend z (-t)) 1 := by
    have ha : Avg (fun z => z^2) 1 := unit_second
    have h2 := ((avg_const 1).plus (Avg.scale (show Avg (fun z => z) 0 from Remote.centered_noise) (2*t))).plus
      ((ha.minus (avg_const 1)).scale (t^2/2))
    refine h2.congr (fun z => ?_) (by ring)
    unfold bend
    ring
  let F := fun z => bend (z-t) (H z-t)-bend (z-t) (-t)
  have he : Avg (fun z => F (t+z)) (deriv (deriv (R H)) t/2-1) := by
    simpa only [F,add_sub_cancel_left] using h0.minus h1
  refine (Avg.tilt (f:=F) (by unfold F bend;fun_prop) he).congr (fun z => ?_) rfl
  unfold F bend baseCost
  ring

theorem weighted {H : ℝ → ℝ} (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hh : ∀ y, |H y| ≤ 2*|y|+B) (t l η : ℝ) :
    Avg (fun z => boundCost t l η z (H z))
      (deriv (deriv (R H)) t/2 - 1 + l*R H 0 + η*deriv (R H) 0) := by
  have h0 := ((evaluated hc hm hb hh t).plus ((avg_zero_risk hc hb hh).scale l)).plus
    ((avg_score hc hb hh).scale η)
  exact h0.congr (fun _ => rfl) rfl

theorem actual_cost (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (r t l η : ℝ) :
    Avg (fun z => boundCost t l η z (p.fit T (T r+z)-T r))
      (deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 + l*R (p.fit T) (T r) - 0.08*η*(T r-r)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hq : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨hv,hd,hw⟩ := turn_growth (post_cont _) hq (Remote.canonical_policy ht).recv (e:=1)
    (by norm_num) (T r)
  have hm : Monotone (turn (p.fit T) (T r) 1) := by
    intro x y hy
    simp only [turn,one_mul]
    exact sub_le_sub (post_mono _ (add_le_add le_rfl hy)) le_rfl
  have hf := actual ht
  have h1 := weighted hv hm hd hw t l η
  have h2 := turn_right_formula (post_cont (p.source.map T)) hf (T r)
  rw [(h2 t).2.2,(h2 0).1,(h2 0).2.1,add_zero] at h1
  have he := Wits.stationary ho (hf.diff _).hasDerivAt
  exact h1.congr (fun _ => by simp only [turn,one_mul,fit]) (by unfold fit at he ⊢;linarith only [congrArg (fun x => η*x) he])

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInDiscount -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def factor (t k u z : ℝ) := likelihood t z*weight k u z
def factorD (t k u z : ℝ) := likelihood t z*(wd k u z+t*weight k u z)

theorem factor_d (t k u z : ℝ) : HasDerivAt (factor t k u) (factorD t k u z) z := by
  have he := (((hasDerivAt_id' z).const_mul t).sub_const (t^2/2)).exp
  refine HasDerivAt.congr_deriv (he.mul (weight_D k u z)) ?_
  unfold factorD likelihood;ring

theorem shift_eq (z t : ℝ) : likelihood t z*bell z = bell (z-t) := by
  rw [likelihood,bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm,← Real.exp_add]
  ring_nf

def discount (t k u g : ℝ) (H : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (-5:ℝ) 0).indicator (credit (factor t k u) (factorD t k u) (negSide H) g)

theorem discount_average (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hk : 0 ≤ k) (hu : 0 ≤ u) (t : ℝ) :
    Integrable (discount t k u g H) ∧ (∫ z, discount t k u g H z) ≤ 0 := by
  have hc : Continuous (factorD t k u) := by unfold factorD likelihood weight wd;fun_prop
  have hb : Continuous (factor t k u) := continuous_iff_continuousAt.mpr
    (fun z => (factor_d t k u z).continuousAt)
  have hh : Continuous (negSide H) := hd.continuous.min continuous_const
  refine ⟨(((credit_cont hb hc hh (g:=g)).integrableOn_Icc (μ:=volume)
    (a:=-5) (b:=0)).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo,?_⟩
  unfold discount
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-5:ℝ) ≤ 0)]
  apply negative_credit hd hm hg (factor_d t k u) hc (by norm_num)
  · intro z hz
    have ha := hz.1
    have hb' := hz.2
    unfold factor likelihood weight
    apply mul_nonneg (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hb') (by linarith only [ha]))
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hu hb').trans hk))
  · norm_num [factor,weight]
  · norm_num [factor,weight]

theorem discount_node {i : ℤ} (t k u η g : ℝ) (H : ℝ → ℝ)
    (h : patch i = true ↔ z ∈ Ioo (-5:ℝ) 0) :
    nodeDiff t (cutK i (H z) k) (cutK i (H z) u) η g (H z) z =
      discount t k u g H z + η*bell z*(z*H z^2-2*H z) := by
  unfold nodeDiff atNode discount credit negSide rate factorD factor
  by_cases he : patch i = true
  · rw [indicator_of_mem (h.mp he),← shift_eq]
    rcases le_or_gt 0 (H z) with h0|h0
    · simp only [cutK,if_pos h0,min_eq_right h0,extra1,weight,wd]
      ring
    simp only [cutK,if_neg (not_le.mpr h0),if_pos he,min_eq_left h0.le,extra1]
    ring
  rw [indicator_of_notMem (mt h.mpr he)]
  simp only [cutK,if_neg he,ite_self,extra1,weight,wd]
  ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInBudget -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def regular (c : Tune) := |size c.eta| ≤ 0.7 ∧ 0 ≤ size c.k ∧ 0 ≤ size c.u

def charge (t a : ℝ) (c : Tune) (g : ℝ) (H : ℝ → ℝ) (z : ℝ) :=
  basic t z (H z) + (discount a (size c.k) (size c.u) g H z +
    size c.eta*bell z*(z*H z^2-2*H z))

def whole (t a : ℝ) (c d : Tune) (g : ℝ) (H : ℝ → ℝ) (z : ℝ) :=
  blend (portion a t) (charge t a c g H z) (charge t (a+0.025) d g H z)

theorem charge_mean {c : Tune} (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hg : 0 < g)
    (hj : g ≤ T r-leftSignal T r) (hc : regular c) (t a : ℝ) :
    Integrable (charge t a c g (localH p T r)) ∧
    (∫ z, charge t a c g (localH p T r) z) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 - 0.08*size c.eta*(T r-r) := by
  obtain ⟨hm,hd,he⟩ := physical_gap ht hg hj
  obtain ⟨hi,hw⟩ := discount_average hd hm he hc.2.1 hc.2.2 a
  let f := fun z => boundCost t 0 (size c.eta) z (localH p T r z)
  have hf : Avg f (deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 + 0*R (p.fit T) (T r) -
      0.08*size c.eta*(T r-r)) := actual_cost ht hk r t 0 (size c.eta)
  have hh := (Resolution.unit_pdf f).1.mp hf.1
  have hx := hf.2
  rw [(Resolution.unit_pdf f).2] at hx
  have h1 : charge t a c g (localH p T r) =
      (fun z => f z*bell z + discount a (size c.k) (size c.u) g (localH p T r) z) := by
    funext z
    unfold charge f boundCost baseCost basic h2
    rw [← shift_eq]
    ring
  rw [h1,integral_add hh hi,hx]
  exact ⟨hh.add hi,by linarith only [hw]⟩

theorem whole_mean {c d : Tune} (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hg : 0 < g)
    (hj : g ≤ T r-leftSignal T r) (hc : regular c) (hd : regular d) (hx : t ∈ shortInterval a) :
    Integrable (whole t a c d g (localH p T r)) ∧
    (∫ z, whole t a c d g (localH p T r) z) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 -
        0.08*blend (portion a t) (size c.eta) (size d.eta)*(T r-r) := by
  obtain ⟨hi,hw⟩ := charge_mean ht hk hg hj hc t a
  obtain ⟨hi',hw'⟩ := charge_mean ht hk hg hj hd t (a+0.025)
  unfold whole blend
  refine ⟨(hi.const_mul _).add (hi'.const_mul _),?_⟩
  rw [integral_add (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul]
  refine le_trans (blend_le (part_unit hx) hw hw') ?_
  unfold portion blend
  exact le_of_eq (by ring)

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInRear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {b₁ : Region} {i₁ : ℤ}
def spacing (b : Region) := 0 < b.jump ∧ 0 < b.q

theorem rear_rational (hb : spacing b₁) {i : ℤ} (hi : -68 ≤ i) :
    let x := logisticArg b₁.jump i
    size b₁.jump/(1+size b₁.q*exp (Rise.point x)) ≤
      Rise.read (1+10000*b₁.jump*Rise.Q x^4 / (1000*Rise.Q x^4 + b₁.q*Rise.P x^4)) := by
  let x := logisticArg b₁.jump i
  have hg : (0:ℝ) < b₁.jump := by exact_mod_cast hb.1
  have hq : (0:ℝ) < b₁.q := by exact_mod_cast hb.2
  have hd := Rise.ratio_pos x
  have hl : (Rise.P x:ℝ)^4 ≤ exp (Rise.point x)*(Rise.Q x:ℝ)^4 := by
    have hp := Rise.exp_lower x
    by_cases hx : 0 ≤ Rise.P x
    · rwa [max_eq_right hx] at hp
    exfalso
    have h := hb.1
    have hn : 0 ≤ Rise.point x := by
      have hz : 0 ≤ 25*min i 0+1720 := by omega
      unfold x Rise.point logisticArg
      positivity
    have hs := Rise.num_pos (q:=x) (by linarith only [hn])
    exact hx (by exact_mod_cast hs.le)
  change size b₁.jump/(1+size b₁.q*exp (Rise.point x)) ≤
      Rise.read (1+10000*b₁.jump*Rise.Q x^4 / (1000*Rise.Q x^4 + b₁.q*Rise.P x^4))
  rw [Rise.read,le_div_iff₀ (by norm_num)]
  apply le_trans _ (quotient_above (by push_cast;positivity))
  rw [le_div_iff₀ (by push_cast;positivity)]
  unfold size
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hg hq).le]

theorem rear_cast (i g : ℤ) :
    Rise.point (logisticArg g i) = size g * (min (coord i) 0 + 1.72) := by
  unfold Rise.point logisticArg size coord
  rw [Int.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_min,Int.cast_zero,
    show min ((i:ℝ)/40) 0 = min (i:ℝ) 0 / 40 by rw [← min_div_div_right (by norm_num),zero_div]]
  push_cast;ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInRange -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {B₀ : Region} {i₁ : ℤ} {A : List ℤ}

theorem coord_mono {i j : ℤ} (hi : i ≤ j) : coord i ≤ coord j :=
  div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)

theorem rear_limit (hb : spacing B₀)
    (hg : |v| ≤ 2*|z|+18)
    (hl : -1.72 ≤ z → -size B₀.jump/(1+size B₀.q*exp (size B₀.jump*(z+1.72))) ≤ v)
    (hz : z ∈ Icc (coord i₁) (coord (i₁+1))) :
    -Rise.read (rear B₀ i₁) ≤ v := by
  rw [rear]
  split
  next h =>
    have hh : z ≤ 0 := hz.2.trans ((coord_mono (show i₁+1 ≤ 0 by omega)).trans (by norm_num [coord]))
    rw [abs_of_nonpos hh] at hg
    have hh' := hz.1
    unfold Rise.read
    unfold coord at hh'
    push_cast
    linarith only [neg_le_abs v,hg,hh']
  next h =>
    have hn : -1.72 ≤ z :=
      le_trans (le_trans (by norm_num [coord] : (-1.72:ℝ) ≤ coord (-68)) (coord_mono (le_of_not_gt h))) hz.1
    have hw := rear_rational hb (le_of_not_gt h)
    dsimp only at hw
    rw [rear_cast] at hw
    have hp : 0 < size B₀.jump := by unfold size;have := hb.1;positivity
    have hq : 0 < size B₀.q := by unfold size;have := hb.2;positivity
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add (le_trans (min_le_left _ (0:ℝ)) hz.1) (le_refl (1.72:ℝ))) hp.le)
    have h2 := div_le_div_of_nonneg_left hp.le (by positivity)
      (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left h1 hq.le))
    exact le_trans (neg_le_neg (h2.trans hw)) (by rw [← neg_div];exact hl hn)

def ceiling (A : List ℤ) (H : ℝ → ℝ) :=
  ∀ i : ℕ, i < 129 → ∀ z : ℝ, z ≤ (i:ℝ)/40 → H z ≤ Rise.read (A[i]?.getD 0)

theorem lead_limit (hg : |H z| ≤ 2*|z|+18) (hc : ceiling A H)
    (hz : z ∈ Icc (coord i₁) (coord (i₁+1))) :
    H z ≤ Rise.read (lead A i₁) := by
  rw [lead]
  split
  next h =>
    apply hc _ (by omega)
    apply le_trans hz.2
    unfold coord
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) (by norm_num)
  next h =>
    have hh : 0 ≤ z :=
      le_trans (le_trans (by norm_num [coord] : (0:ℝ) ≤ coord 128) (coord_mono (le_of_not_gt h))) hz.1
    rw [abs_of_nonneg hh] at hg
    have hh' := hz.2
    unfold Rise.read
    unfold coord at hh'
    push_cast at hh' ⊢
    linarith only [le_abs_self (H z),hg,hh']

theorem use_heights (A : List Rise.Attempt) (hh : Rise.heights (p.fit T) (T r) A) :
    ceiling (A.map Rise.Attempt.c) (localH p T r) := by
  intro i hi z hz
  have he := hh i hi z hz
  simp only [Rise.field,Rise.entry,List.getElem?_map] at he ⊢
  cases h : A[i]? <;> rw [h] at he <;> exact he

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {n₀ i₀ j₀ a₁ : ℤ}
theorem next_coord (i : ℤ) : coord (i+1)=coord i + 0.025 := by
  unfold coord;push_cast;ring

theorem patch_here (hz : z ∈ Ioo (coord i₀) (coord i₀+0.025)) :
    patch i₀=true ↔ z ∈ Ioo (-5:ℝ) 0 := by
  have hl := hz.1
  have hr := hz.2
  simp only [patch,decide_eq_true_eq,mem_Ioo]
  constructor
  · rintro ⟨ha,hb⟩
    have h1 := coord_mono ha
    have h2 := coord_mono (show i₀+1 ≤ 0 by omega)
    rw [next_coord] at h2
    norm_num [coord] at h1 h2 hl hr
    constructor <;> linarith only [h1,h2,hl,hr]
  rintro ⟨h1,h2⟩
  constructor
  · by_contra! hx
    have h3 := coord_mono (show i₀+1 ≤ -200 by omega)
    rw [next_coord,show coord (-200) = -5 by norm_num [coord]] at h3
    linarith only [hr,h3,h1]
  by_contra! hx
  have h3 := coord_mono hx
  rw [show coord 0 = 0 by norm_num [coord]] at h3
  linarith only [hl,h3,h2]

theorem patch_allowed (k u v : ℝ) (hz : z ∈ shortInterval (coord i₀)) :
    allowed (cutK i₀ v k) (cutK i₀ v u) z := by
  by_cases h : patch i₀ = true
  · simp only [patch,decide_eq_true_eq] at h
    have h1 := coord_mono h.1
    have h2 := coord_mono (show i₀+1 ≤ 0 by omega)
    rw [next_coord,show coord 0 = 0 by norm_num [coord]] at h2
    rw [show coord (-200) = -5 by norm_num [coord]] at h1
    exact Or.inl ⟨h1.trans hz.1,hz.2.trans h2⟩
  exact Or.inr (by simp [cutK,h])

theorem grid_rectangle {j : ℕ} (hi : -280 ≤ i₀) (hi' : i₀ < 280) (hj : j < 24) :
    rectangle (coord (j:ℤ)) (coord i₀) := by
  have h0 : 0 ≤ coord (j:ℤ) := by unfold coord;positivity
  have h1 : coord (j:ℤ)+0.025 ≤ 0.6 := by
    have hh := coord_mono (show (j:ℤ) ≤ 23 by omega)
    rw [show coord 23 = 0.575 by norm_num [coord]] at hh
    linarith only [hh]
  have h2 : -7 ≤ coord i₀ := by
    exact (show (-7:ℝ) = coord (-280) by norm_num [coord]).le.trans (coord_mono hi)
  have h3 : coord i₀+0.025 ≤ 7 := by
    rw [← next_coord]
    exact (coord_mono (show i₀+1 ≤ 280 by omega)).trans (by norm_num [coord])
  constructor
  · intro y hy
    rw [abs_of_nonneg (h0.trans hy.1)]
    exact hy.2.trans h1
  intro y hy x hx
  have h4 : 0 ≤ y ∧ y ≤ 0.6 := by
    rcases hy with rfl|rfl <;> constructor <;> linarith only [h0,h1]
  have h5 : -7 ≤ x ∧ x ≤ 7 := by
    rcases hx with rfl|rfl <;> constructor <;> linarith only [h2,h3]
  unfold vertexCondition
  simp only [abs_le]
  exact ⟨⟨by linarith only [h4.1],h4.2⟩,⟨by linarith only [h5.1],by linarith only [h5.2]⟩,
    ⟨by linarith only [h4.2,h5.1],by linarith only [h4.1,h5.2]⟩⟩

def lineMoney (b : Region) (c : Tune) (i j h w : ℤ) (z : ℝ) :=
  blend (portion (coord i) z) (money (knotCost b c i j i h w))
    (money (knotCost b c i j (i+1) h w))

theorem at_line (b : Region) (c : Tune) (h w : ℤ)
    (hr : ∀ y, edge (coord i₀) y → vertexCondition (coord j₀) y)
    (hz : z ∈ shortInterval (coord i₀)) (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    lineMoney b c i₀ j₀ h w z ≤ line (coord i₀) z (cutK i₀ v (size c.k))
      (cutK i₀ v (size c.u)) (size c.eta) (size b.jump) v (coord j₀) := by
  have hh (j : ℤ) (hj : edge (coord i₀) (coord j)) :=
    projected b c i₀ j₀ j h w (hr _ hj).2.1 (by rw [coord_sub];exact (hr _ hj).2.2) hv
  have h' := hh (i₀+1) (Or.inr (next_coord _))
  rw [next_coord] at h'
  exact blend_le (part_unit hz) (hh _ (Or.inl rfl)) h'

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInBottom -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {i : ℤ} {b : Region} {c d : Tune} {A : List ℤ}

def covered (A : List ℤ) (b : Region) (H : ℝ → ℝ) :=
  spacing b ∧ ceiling A H ∧ (∀ z, |H z| ≤ 2*|z|+18) ∧
    ∀ z, -1.72 ≤ z → -size b.jump/(1+size b.q*exp (size b.jump*(z+1.72))) ≤ H z

def floorAt (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (i : ℤ) (z : ℝ) :=
  blend (portion (coord j) t)
    (lineMoney b c i j (lead A i) (rear b i) z)
    (lineMoney b d i (j+1:ℤ) (lead A i) (rear b i) z)

theorem cell_point (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hi : -280 ≤ i) (hi' : i < 280) (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (hz : z ∈ Ioo (coord i) (coord i+0.025)) :
    floorAt A b c d j t i z ≤ whole t (coord j) c d (size b.jump) H z := by
  have hz' : z ∈ shortInterval (coord i) := Ioo_subset_Icc_self hz
  have hr := grid_rectangle hi hi' hj
  have hz0 : z ∈ Icc (coord i) (coord (i+1)) := by rwa [next_coord]
  have h0 : H z ∈ Icc (-Rise.read (rear b i)) (Rise.read (lead A i)) :=
    ⟨rear_limit hv.1 (hv.2.2.1 z) (hv.2.2.2 z) hz0,lead_limit (hv.2.2.1 z) hv.2.1 hz0⟩
  have hl := at_line b c _ _ (hr.2 _ (Or.inl rfl)) hz' h0
  have hr' := at_line b d _ _ (j₀:=(j:ℤ)+1)
    (hr.2 _ (Or.inr (next_coord _))) hz' h0
  rw [next_coord] at hr'
  refine le_trans (blend_le (part_unit ht) hl hr') ?_
  have hg : 0 ≤ size b.jump := by unfold size;have := hv.1.1;positivity
  have h1 := rectangle_bound (η':=size d.eta) (H z) (size c.eta) hr ht hz'
    (cut_pos i (H z) hc.2.1) (cut_pos i (H z) hc.2.2) hg (fun _ hy => patch_allowed _ _ _ hy)
    (cut_pos i (H z) hd.2.1) (cut_pos i (H z) hd.2.2) (fun _ hy => patch_allowed _ _ _ hy)
  refine le_trans h1 (le_of_eq ?_)
  rw [discount_node _ _ _ _ _ H (patch_here hz),discount_node _ _ _ _ _ H (patch_here hz)]
  unfold whole charge blend portion
  ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInArea -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {i : ℤ} {b : Region} {c d : Tune} {A : List ℤ}

theorem linear_int (a K L : ℝ) :
    (∫ z in a..a+0.025, blend (portion a z) K L) = (K+L)/80 := by
  let f := fun z => K*z+(L-K)*20*(z-a)^2
  have hd (z : ℝ) : HasDerivAt f (blend (portion a z) K L) z := by
    have he := hasDerivAt_id' z
    convert (he.const_mul K).add (((he.sub_const a).pow 2).const_mul ((L-K)*20)) using 1
    unfold portion blend;ring
  have hc : Continuous (fun z => blend (portion a z) K L) := by unfold portion blend;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  unfold f;ring

theorem money_plus (x y : ℤ) : money (x+y) = money x + money y := by
  unfold money;rw [Int.cast_add,add_div]

def tab (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :=
  blend (portion (coord j) t) (money (area A b c j n)) (money (area A b d (j+1) n))/80

theorem floor_int (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :
    (∫ z in coord ((n:ℤ)-280)..coord ((n:ℤ)-280)+0.025, floorAt A b c d j t ((n:ℤ)-280) z) =
      tab A b c d j t n := by
  let i : ℤ := n-280
  let f := fun (c : Tune) (j a : ℤ) => money (knotCost b c i j a (lead A i) (rear b i))
  let w := fun a => blend (portion (coord j) t) (f c j a) (f d (j+1) a)
  have hh : floorAt A b c d j t i = fun z =>
      blend (portion (coord i) z) (w i) (w (i+1)) := by
    funext z;unfold floorAt lineMoney w f blend;ring
  change (∫ z in coord i..coord i+0.025, floorAt A b c d j t i z) = _
  rw [hh,linear_int]
  simp only [w,f,i,tab,area,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one,money_plus,blend]
  ring

theorem cell_lower (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hn : n < 560) (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) :
    tab A b c d j t n ≤
      ∫ z in coord ((n:ℤ)-280)..coord (((n+1:ℕ):ℤ)-280), whole t (coord j) c d (size b.jump) H z := by
  have hh : Continuous (floorAt A b c d j t ((n:ℤ)-280)) := by
    unfold floorAt lineMoney blend portion;fun_prop
  rw [show ((n+1:ℕ):ℤ)-280 = ((n:ℤ)-280)+1 by omega,next_coord,← floor_int]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hh.intervalIntegrable _ _)
    he.intervalIntegrable (fun _ hz => cell_point hv hc hd (by omega) (by omega) hj ht hz)

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ}

def readSum (A : List ℤ) (b : Region) (c : Tune) (j n : ℕ) :=
  money (regionSum A b c j n)/80

def net (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :=
  blend (portion (coord j) t) (readSum A b c j n) (readSum A b d (j+1) n)

theorem increase (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :
    net A b c d j t (n+1) = net A b c d j t n + tab A b c d j t n := by
  have he (e : Tune) (l : ℕ) :
      regionSum A b e l (n+1) = regionSum A b e l n + area A b e l n := by
    simp [regionSum,List.range_succ]
  unfold net readSum tab
  rw [he,he,money_plus,money_plus]
  unfold blend;ring

theorem subtotal (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) (hn : n ≤ 560) :
    net A b c d j t n ≤
      ∫ z in coord (-280)..coord ((n:ℤ)-280), whole t (coord j) c d (size b.jump) H z := by
  induction n with
  | zero => simp [net,readSum,money,regionSum,blend]
  | succ n ih =>
    rw [increase,← intervalIntegral.integral_add_adjacent_intervals (b:=coord ((n:ℤ)-280))
      he.intervalIntegrable he.intervalIntegrable]
    exact add_le_add (ih (by omega)) (cell_lower hv hc hd hn hj ht he)

theorem central_integral (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) :
    net A b c d j t 560 ≤ ∫ z in Ioc (-7:ℝ) 7, whole t (coord j) c d (size b.jump) H z := by
  have h := subtotal hv hc hd hj ht he (n:=560) le_rfl
  rw [show coord (-280) = -7 by norm_num [coord],
    show coord (((560:ℕ):ℤ)-280) = 7 by norm_num [coord],
    intervalIntegral.integral_of_le (by norm_num)] at h
  exact h

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInPayment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w : ℤ}
def band (b : Region) := Icc ((b.lo:ℝ)/10) ((b.hi:ℝ)/10)
def price (v : ℤ) := (v:ℝ)/10000

theorem signed_product (hc : D ∈ band b) (e : ℤ) :
    (min (b.lo*e) (b.hi*e):ℤ) ≤ 10*D*(e:ℝ) := by
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul]
  rcases le_total 0 (e:ℝ) with he|he
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (by linarith only [hc.1]) he)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_right (by linarith only [hc.2]) he)

theorem valid_budget (hd : D ∈ band b) (h : valid A b c j v = true) :
    regular c ∧ price v ≤
      1 + readSum A b c j 560 - 0.0001 + 0.08*size c.eta*D := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hl,hr,hk,hu,he⟩ := h
  constructor
  · have hl' : (-700:ℝ) ≤ c.eta := by exact_mod_cast hl
    have hr' : (c.eta:ℝ) ≤ 700 := by exact_mod_cast hr
    unfold regular size
    exact ⟨abs_le.mpr ⟨by linarith only [hl'],by linarith only [hr']⟩,by positivity,by positivity⟩
  have ht : 0 < (total:ℝ) := by norm_num [total,amp]
  have hm := mul_le_mul_of_nonneg_right (signed_product hd c.eta) ht.le
  have hf := (Int.cast_le (R:=ℝ)).mpr he
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_ofNat] at hf
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul] at hm
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul] at hf
  unfold price readSum money size
  apply le_of_mul_le_mul_right _ ht
  have hq := div_mul_cancel₀ (regionSum A b c j 560:ℝ) ht.ne'
  linarith only [hf,hm,hq]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracTraceSpan -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

def TraceProfile (f : ℝ → ℝ) (r u b α β : ℝ) :=
  let G := inverseBranch f b
  Center f b ∧ u ∈ basin f b ∧ u < b ∧ f b < f u ∧ G r = u ∧ G b = b ∧
  (∀ x ∈ Ioc r b, OneSide f b x) ∧
  (∀ x ∈ Icc r b, AnalyticAt ℝ G x ∧ 0 < deriv G x ∧ deriv G x < α) ∧
  (b-u)/(u-r) < β

theorem center_before (hf : Forced f) (hb : Center f b)
    (hu : u ∈ basin f b) (hn : u ≤ q) (he : 0 < deriv f q) : b < q := by
  by_contra! h
  have h1 : b ∈ basin f b := mem_connectedComponentIn hb.1
  have hq : q ∈ basin f b := isPreconnected_connectedComponentIn.ordConnected.out hu h1 ⟨hn,h⟩
  exact (not_lt_of_ge ((hf.grad b).monotoneOn hq h1 h)) (hb.2.trans_lt he)

theorem ratio_by_slope {G : ℝ → ℝ} (hr : r < u) (hu : u < b) (he : G r = u) (hh : G b = b)
    (hs : ∀ x ∈ Icc r b, AnalyticAt ℝ G x ∧ 0 < deriv G x ∧ deriv G x < α)
    (ha : α < 1) (hab : α ≤ β*(1-α)) : (b-u)/(u-r) < β := by
  have h0 := hr.trans hu
  have h1 : ContinuousOn G (Icc r b) := fun x hx => (hs _ hx).1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) h0 h1
    (fun x hx => (hs x (Ioo_subset_Icc_self hx)).1.differentiableAt.hasDerivAt)
  have ht := hd.symm.trans_lt (hs x (Ioo_subset_Icc_self hx)).2.2
  rw [he,hh,div_lt_iff₀ (sub_pos.mpr h0)] at ht
  rw [div_lt_iff₀ (sub_pos.mpr hr)]
  have hb := mul_le_mul_of_nonneg_right hab (sub_pos.mpr hr).le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
  linarith only [ht,hb]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracInRayBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem far_power (hx : 7 ≤ x) :
    x^3 ≤ 343*exp (3*(x-7)) := by
  have h0 : x ≤ 7*exp (x-7) := by linarith only [hx,Real.add_one_le_exp (x-7)]
  have h1 := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x) h0 3
  rw [mul_pow,← Real.exp_nat_mul] at h1
  norm_num at h1
  exact h1

theorem far_const : 40*343*(0.4:ℝ) ≤ 0.00005*exp 20 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 20
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith only [h]

theorem far_pdf (hx : 7 ≤ x) (hy : x-0.6 ≤ |y|) :
    40*x^3*bell y ≤ 0.00005*exp (7-x) := by
  have h0 : 0 ≤ x := by linarith only [hx]
  have h1 := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x-0.6) hy 2
  rw [sq_abs] at h1
  have h2 : 20+3*(x-7)+ -(y^2/2) ≤ 7-x := by
    linarith only [h1,sq_nonneg (x-7),hx]
  have he : bell y ≤ 0.4*exp (-(y^2/2)) := by
    rw [bell_eq,Quad.shape]
    exact mul_le_mul_of_nonneg_right (by linarith only [factor_both.2]) (Real.exp_pos _).le
  calc
    40*x^3*bell y ≤ 40*(343*exp (3*(x-7)))*(0.4*exp (-(y^2/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (far_power hx) (by norm_num)) he
        (gaussianPDFReal_nonneg ..) (by positivity)
    _ = 40*343*0.4*exp (3*(x-7))*exp (-(y^2/2)) := by ring
    _ ≤ 0.00005*exp 20*exp (3*(x-7))*exp (-(y^2/2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right far_const (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ 0.00005*exp (7-x) := by
      rw [mul_assoc 0.00005,← Real.exp_add,mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)

theorem far_basic (hz : 7 ≤ |z|) (hv : |v| ≤ 2*|z|+18) (ht : |t| ≤ 0.6) :
    -(20*|z|^3*bell (z-t)) ≤ basic t z v := by
  have hs : |z|-0.6 ≤ |z-t| := by
    have he := abs_add_le (z-t) t
    rw [sub_add_cancel] at he
    linarith only [he,ht]
  have hp : |z-t| ≤ 2*|z| := by linarith only [abs_sub z t,ht,hz]
  have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hs,hz] : 1 ≤ |z-t|) 2
  rw [sq_abs] at h0
  have hn : 0 ≤ h2 (z-t) := by unfold h2;linarith only [h0]
  have hq : |h2 (z-t)| ≤ (2*|z|)^2 := by
    rw [abs_of_nonneg hn]
    have he := box_pow hp 2
    exact (sub_le_self _ zero_le_one).trans ((le_abs_self _).trans he)
  have he : |2*(z-t)+t*h2 (z-t)| ≤ 4*|z|^2 := by
    have hx := triangle_sum (box_mul (box_pos (by norm_num : (0:ℝ) ≤ 2)) hp) (box_mul ht hq)
    linarith only [hx,hz,mul_nonneg (sub_nonneg.mpr hz) (abs_nonneg z)]
  have hh := box_mul he (show |v| ≤ 5*|z| by linarith only [hv,hz])
  have hw : -(20*|z|^3) ≤ h2 (z-t)/2*v^2-(2*(z-t)+t*h2 (z-t))*v := by
    linarith only [(le_abs_self _).trans hh,mul_nonneg (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg v)]
  unfold basic
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ bell (z-t) from gaussianPDFReal_nonneg ..)]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInRayCost -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem far_score (hz : 7 ≤ |z|) (hv : |v| ≤ 2*|z|+18) (he : |η| ≤ 0.7) :
    -(20*|z|^3*bell z) ≤ η*bell z*(z*v^2-2*v) := by
  have hv' : |v| ≤ 5*|z| := by linarith only [hv,hz]
  have hh := box_mul he (triangle_sub (box_mul (le_refl |z|) (box_pow hv' 2))
    (box_mul (box_pos (by norm_num : (0:ℝ) ≤ 2)) hv'))
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show (0:ℝ) ≤ 7 by norm_num) hz 2) (abs_nonneg z)
  have hl : -(20*|z|^3) ≤ η*(z*v^2-2*v) := by
    linarith only [(abs_le.mp hh).1,hb,hz]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)]

theorem far_charge {c : Tune} (hc : regular c) (hz : 7 ≤ |z|) (hv : |H z| ≤ 2*|z|+18)
    (ht : |t| ≤ 0.6) (a g : ℝ) :
    -(0.00005*exp (7-|z|)) ≤ charge t a c g H z := by
  have hn : z ∉ Ioo (-5:ℝ) 0 := by
    intro hx
    have hq := abs_of_neg hx.2
    linarith only [hz,hx.1,hq]
  have hs : |z|-0.6 ≤ |z-t| := by
    have he := abs_add_le (z-t) t
    rw [sub_add_cancel] at he
    linarith only [he,ht]
  rw [charge,discount,indicator_of_notMem hn,zero_add]
  linarith only [far_basic hz hv ht,far_score hz hv hc.1,far_pdf hz hs,
    far_pdf hz (y:=z) (by linarith)]

theorem far_whole {c d : Tune} (hc : regular c) (hd : regular d)
    (hH : ∀ z, |H z| ≤ 2*|z|+18) (ht : |t| ≤ 0.6) (ha : t ∈ shortInterval a) (g : ℝ)
    (hz : 7 ≤ |z|) :
    -(0.00005*exp (7-|z|)) ≤ whole t a c d g H z :=
  blend_high (part_unit ha) (far_charge hc hz (hH z) ht a g)
    (far_charge hd hz (hH z) ht (a+0.025) g)

theorem far_integral (hi : Integrable H)
    (he : ∀ z, 7 ≤ |z| → -(0.00005*exp (7-|z|)) ≤ H z) :
    (∫ z in Ioc (-7:ℝ) 7, H z) - 0.0001 ≤ ∫ z, H z := by
  have hn : Disjoint (Iic (-7:ℝ)) (Ioi 7) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact not_lt_of_ge (le_trans (mem_Iic.mp hx) (by norm_num : (-7:ℝ) ≤ 7)) (mem_Ioi.mp hx')
  let K := -(0.00005*exp 7)
  have h1 : (∫ z in Iic (-7:ℝ), K*exp z) ≤ ∫ z in Iic (-7:ℝ), H z := by
    apply setIntegral_mono_on ((integrableOn_exp_Iic _).const_mul K) hi.integrableOn measurableSet_Iic
    intro z hz
    have hz' := mem_Iic.mp hz
    have hh := he z (by linarith only [neg_le_abs z,hz'])
    rw [abs_of_neg (by linarith only [hz']),sub_neg_eq_add,Real.exp_add] at hh
    unfold K;linarith only [hh]
  have h2 : (∫ z in Ioi (7:ℝ), K*exp (-z)) ≤ ∫ z in Ioi (7:ℝ), H z := by
    apply setIntegral_mono_on ((integrableOn_exp_neg_Ioi _).const_mul K) hi.integrableOn measurableSet_Ioi
    intro z hz
    have hz' := mem_Ioi.mp hz
    have hh := he z (by linarith only [le_abs_self z,hz'])
    rw [abs_of_pos (by linarith only [hz']),sub_eq_add_neg,Real.exp_add] at hh
    unfold K;linarith only [hh]
  rw [integral_const_mul,integral_exp_Iic] at h1
  rw [integral_const_mul,integral_exp_neg_Ioi] at h2
  have h0 : K*exp (-7) = -0.00005 := by
    rw [show K= -(0.00005*exp 7) from rfl,neg_mul,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [← integral_add_compl measurableSet_Ioc hi,compl_Ioc,setIntegral_union hn measurableSet_Ioi
    hi.integrableOn hi.integrableOn]
  rw [sub_eq_add_neg]
  apply add_le_add le_rfl
  have he' := add_le_add h1 h2
  rw [h0] at he'
  exact le_trans (by norm_num : (-0.0001:ℝ) ≤ -0.00005 + -0.00005) he'

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

open Central
theorem incoming_density (hp : p.σ=5) (hx : x ∈ Icc (0:ℝ) 72.1) :
    11*exp (-109) ≤ dens p x := by
  have hl : 0.39 ≤ unitFactor := by
    have hh := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at hh
    linarith only [hh]
  have hu : x^2/50 ≤ 104 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 5
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [Numbers.source_density hp,le_div_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hu] : -109+x^2/50 ≤ -5)) (by norm_num : (0:ℝ) ≤ 11))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul hl he (by norm_num) norm_pos.le]

theorem incoming_mass (hp : p.σ=5) (hr : r ∈ Icc (0:ℝ) 72) :
    exp (-109) < p.source.real (Ioo r (r+0.1)) := by
  let S := Ioo r (r+0.1)
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) p.source :=
    (integrable_const _).indicator measurableSet_Ioo
  obtain ⟨hi',he⟩ := source_integral hi
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he]
  let F := S.indicator (fun _ => 11*exp (-109))
  have h1 : Integrable F :=
    IntegrableOn.integrable_indicator (integrableOn_const (ne_of_lt (measure_Ioo_lt_top))) measurableSet_Ioo
  have h2 : (∫ s, F s) = 0.1*(11*exp (-109)) := by
    rw [show F = (Ioo r (r+0.1)).indicator (fun _ => 11*exp (-109)) by rfl,
      integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith),add_sub_cancel_left]
  apply lt_of_lt_of_le _ (integral_mono h1 hi' ?_)
  · rw [h2]
    linarith only [Real.exp_pos (-109)]
  intro s
  dsimp only
  by_cases hs : s ∈ S
  · rw [show F s = 11*exp (-109) from indicator_of_mem hs _,indicator_of_mem hs,mul_one]
    exact incoming_density hp ⟨hr.1.trans hs.1.le, by linarith only [hr.2,hs.2]⟩
  rw [show F s = 0 from indicator_of_notMem hs _,indicator_of_notMem hs,mul_zero]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracTraceCurvature -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

open Trace
def Columns (c α β : ℝ) := 0.04 ≤ α*(0.04+c) ∧ 0 ≤ c ∧ α < 1 ∧ α ≤ β*(1-α)

theorem trace_rows : Columns 0.39438 0.093 0.103 ∧ Columns 0.50850 0.074 0.080 ∧
    Columns 0.42089 0.087 0.096 := by norm_num [Columns]

theorem advance_by_curvature (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ho : Opt 0.04 (R h) r u) (hr : r < u) (hu : R h u < 0.35)
    (hq : u ≤ q) (he : 0 < deriv (R h) q)
    (hcurv : ∀ w ∈ Icc u q, c < deriv (deriv (R h)) w/2) (ha : Columns c α β) :
    ∃ b, b < q ∧ TraceProfile (R h) r u b α β := by
  obtain ⟨b,h1,h2,h3,h4,h5,_,h7,h8⟩ := trace_advance hc hm hb hg ho hr hu
  have hf := forced hc hm hb hg
  have h9 := center_before hf h1 h2 hq he
  have hub := sub_pos.mp h3.1
  have hk : (0:ℝ)<0.04 := by norm_num
  obtain ⟨w,hw⟩ := (h5 b ⟨hr.trans hub,le_rfl⟩).1.exists
  have hopt : Opt 0.04 (R h) b b := wins_every hc hm hb hg h1 hw ▸ hw
  have hbound (y : ℝ) (hy : y ∈ Icc r b) : AnalyticAt ℝ (inverseBranch (R h) b) y ∧
      0 < deriv (inverseBranch (R h) b) y ∧ deriv (inverseBranch (R h) b) y < α := by
    have hex : ∃ v, Opt 0.04 (R h) y v ∧ v ∈ basin (R h) b ∧ u ≤ v ∧ v ≤ b := by
      rcases hy.1.eq_or_lt with he'|he'
      · subst y; exact ⟨u,ho,h2,le_rfl,hub.le⟩
      obtain ⟨v,hv⟩ := (h5 y ⟨he',hy.2⟩).1.exists
      refine ⟨v,hv,(h5 y ⟨he',hy.2⟩).2 v hv,ordered hk he' ho hv,?_⟩
      rcases hy.2.eq_or_lt with hey|hey
      · subst y; exact (wins_every hc hm hb hg h1 hv).le
      exact ordered hk hey hv hopt
    obtain ⟨v,hv,hi,hl,hh⟩ := hex
    obtain ⟨_,ha',hp,hmul⟩ := active_inverse hc hm hb hg hi hv
    refine ⟨ha',hp,?_⟩
    apply lt_of_mul_lt_mul_left _ (add_nonneg hk.le ha.2.1)
    linarith only [hmul,ha.1,mul_pos (sub_pos.mpr (hcurv v ⟨hl,hh.trans h9.le⟩)) hp]
  exact ⟨b,h9,h1,h2,hub,h4,h7,h8,h5,hbound,ratio_by_slope hr hub h7 h8 hbound ha.2.2.1 ha.2.2.2⟩

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracInConvex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w : ℤ}

theorem interval_floor (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : covered A b (localH p T r)) (hj : size b.jump ≤ T r-leftSignal T r)
    (hd : T r-r ∈ band b) (h0 : valid A b c j v = true) (h1 : valid A b d (j+1) w = true)
    (hn : j < 24) (hx : t ∈ shortInterval (coord j)) :
    blend (portion (coord j) t) (price v) (price w) ≤ deriv (deriv (R (p.fit T))) (T r+t)/2 := by
  have hg : 0 < size b.jump := by unfold size;have := hh.1.1;positivity
  obtain ⟨hc,hc'⟩ := valid_budget hd h0
  obtain ⟨he,he'⟩ := valid_budget hd h1
  obtain ⟨hi,hb⟩ := whole_mean ht hk hg hj hc he hx
  have hm := central_integral hh hc he hn hx hi
  have hz := (grid_rectangle (i₀:=0) (by norm_num) (by norm_num) hn).1 t hx
  have hs := far_integral hi (fun _ h => far_whole hc he hh.2.2.1 hz hx _ h)
  have ha := (sub_le_sub_right hm 0.0001).trans (hs.trans hb)
  refine le_trans (blend_le (part_unit hx) hc' he') ?_
  unfold net at ha
  simp only [portion,blend] at ha ⊢
  linarith only [ha]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInRoute -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w E q : ℤ}
def hurdle (q : ℤ) := (q:ℝ)/100000
def action (E : ℤ) := (E:ℝ)/800000

theorem pair_value (E v w : ℤ) :
    action (E+v+w) = action E + (price v+price w)/80 := by
  unfold action price;push_cast;ring

theorem beats (he : q < 10*v) : hurdle q < price v := by
  have h : (q:ℝ) < 10*v := by exact_mod_cast he
  unfold hurdle price;linarith only [h]

theorem linear_strict {b : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ha : x < a) (hb : x < b) : x < blend r a b :=
  lt_of_lt_of_le (lt_min ha hb) (blend_high hr (min_le_left _ _) (min_le_right _ _))

theorem earn (ht : T ∈ p.canonical) (r a : ℝ)
    (he : ∀ t ∈ shortInterval a, blend (portion a t) (price v) (price w) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2) :
    (price v+price w)/80 ≤
      deriv (R (p.fit T)) (T r+(a+0.025))/2-deriv (R (p.fit T)) (T r+a)/2 := by
  let f := fun x => deriv (R (p.fit T)) (T r+x)/2
  have h1 (x : ℝ) : HasDerivAt f (deriv (deriv (R (p.fit T))) (T r+x)/2) x := by
    have hs := ((actual ht).diff₂ (T r+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add (T r))
    simpa only [mul_one,Function.comp_def,f] using hs.div_const 2
  have hc : Continuous (fun t => blend (portion a t) (price v) (price w)) := by
    unfold blend portion;fun_prop
  rw [← linear_int a]
  exact below_deriv hc h1 (by linarith) he

def Route (A : List ℤ) (b : Region) (q : ℤ) (j : ℕ) (c : Tune) (v E : ℤ) :=
  valid A b c j v = true ∧ q < 10*v ∧
  ∀ {p : Parameters} {T : ℝ → ℝ} {r : ℝ}, T ∈ p.canonical → p.k^2=0.04 →
    covered A b (localH p T r) → size b.jump ≤ T r-leftSignal T r → T r-r ∈ band b →
    (action E ≤ deriv (R (p.fit T)) (T r+coord j)/2-deriv (R (p.fit T)) (T r)/2) ∧
    (0 < j → ∀ t ∈ Icc (0:ℝ) (coord j),
      hurdle q < deriv (deriv (R (p.fit T))) (T r+t)/2)

theorem start_run (hv : valid A b c 0 v = true) (he : q < 10*v) : Route A b q 0 c v 0 := by
  refine ⟨hv,he,?_⟩
  intro p T r _ _ _ _ _
  simp [coord,action]

theorem move_run (h : Route A b q j c v E) (hw : valid A b d (j+1) w = true)
    (he : q < 10*w) (hn : j < 24) : Route A b q (j+1) d w (E+v+w) := by
  refine ⟨hw,he,?_⟩
  intro p T r ht hk hh hj hd
  obtain ⟨hr,hl⟩ := h.2.2 ht hk hh hj hd
  have h0 := fun x hx => interval_floor ht hk hh hj hd h.1 hw hn (t:=x) hx
  rw [Int.natCast_add,Int.natCast_one,next_coord,pair_value]
  constructor
  · have hx := earn ht r _ h0
    linarith only [hx,hr]
  intro _ t htx
  by_cases ha : t < coord (j:ℤ)
  · have hp : 0 < j := by
      by_contra! hh'
      simp only [Nat.eq_zero_of_le_zero hh',Nat.cast_zero,coord,Int.cast_zero,zero_div] at ha
      exact not_lt_of_ge htx.1 ha
    exact hl hp t ⟨htx.1,ha.le⟩
  have h1 : t ∈ shortInterval (coord j) := ⟨le_of_not_gt ha,htx.2⟩
  exact (linear_strict (part_unit h1) (beats h.2.1) (beats he)).trans_le (h0 t h1)

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInGrowth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem small_travel (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (hx : x ∈ Ioo r (r+0.1)) :
    T x-T r ∈ Icc (0:ℝ) 0.06 := by
  have hw : TravelSpec 0.27 3.55 3.32 2.96 := Or.inr ⟨rfl,rfl,rfl,rfl⟩
  have h := Rise.physical ht hk hw hv hd (e:=0)
    (by rw [sub_nonneg,le_min_iff];exact ⟨hd,by norm_num⟩)
    (by norm_num : (0:ℝ) < 3.55) (by norm_num) (L:=3.32) (J:=2.96) (by norm_num)
      (by norm_num) (sub_nonneg.mpr hx.1.le)
  rw [add_sub_cancel] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with h|h|h
  · exact h.trans (max_le le_rfl (by rw [div_le_iff₀ (by norm_num)];linarith only [hx.2]))
  · linarith only [hx.2,h.1]
  linarith only [hx.2,h]

theorem likelihood_floor (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (z : ℝ) :
    exp (-109-(|z|+0.06)^2/2) ≤ Z (p.source.map T) (T r+z) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let S := Ioo r (r+0.1)
  let c := exp (-((|z|+0.06)^2/2))
  have hi := (Zint (p.source.map T) (T r+z)).comp_measurable ht.1.sig
  have he : exp (-109-(|z|+0.06)^2/2) ≤ (∫ x, S.indicator (fun _ => c) x ∂p.source) := by
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (incoming_mass hp hr).le (Real.exp_pos _).le
  rw [Z,integral_map ht.1.sig.aemeasurable (Zint (p.source.map T) _).aestronglyMeasurable]
  apply he.trans (integral_mono ((integrable_const _).indicator measurableSet_Ioo) hi ?_)
  intro x
  change S.indicator (fun _ => c) x ≤ Gaussian.W (T r+z) (T x)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have hh := small_travel ht hk hd hv hx
    have hu : |T x-(T r+z)| ≤ |z|+0.06 :=
      abs_le.mpr ⟨by linarith only [hh.1,le_abs_self z],by linarith only [hh.2,neg_le_abs z]⟩
    have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hq
    exact Real.exp_le_exp.mpr (by linarith only [hq])
  rw [indicator_of_notMem hx]
  exact (Wpos _ _).le

theorem posterior_growth (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (z : ℝ) :
    |p.fit T (T r+z)-T r| ≤ |z|+Real.sqrt ((|z|+0.06)^2+218) ∧
    |p.fit T (T r+z)-T r| ≤ 2*|z|+18 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let μ := p.source.map T
  let y := T r+z
  have hl := Real.log_le_log (Real.exp_pos _) (likelihood_floor ht hp hk hr hd hv z)
  rw [Real.log_exp] at hl
  have h1 : (y-post μ y)^2 ≤ (|z|+0.06)^2+218 := by
    have hu : (y-post μ y)^2 ≤ loss μ y y / Z μ y := by
      rw [le_div_iff₀ (Zpos _ _),projection μ y y]
      exact le_add_of_nonneg_left (loss_nonneg ..)
    have he := hu.trans (jensen_posterior μ y)
    unfold μ y at he
    unfold μ y
    linarith only [hl,he]
  have h2 : |y-post μ y| ≤ Real.sqrt ((|z|+0.06)^2+218) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs];exact h1)
  have h3 : Real.sqrt ((|z|+0.06)^2+218) ≤ |z|+18 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [abs_nonneg z]⟩
  change |post μ y-T r| ≤ _ ∧ |post μ y-T r| ≤ _
  have h4 : |post μ y-T r| ≤ |z|+Real.sqrt ((|z|+0.06)^2+218) := by
    rw [show post μ y-T r=z-(y-post μ y) by unfold y;ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl h2)
  exact ⟨h4,by linarith only [h3,h4]⟩

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInStop -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c : Tune} {A : List ℤ} {v E q : ℤ}

def Rising (f : ℝ → ℝ) (r u l W : ℝ) :=
  ∃ y, u < y ∧ y-u ≤ W ∧ 0 < deriv f y ∧
    0.04*(u-r)+0.00001 < deriv f y/2-deriv f u/2 ∧
    ∀ x ∈ Icc u y, l < deriv (deriv f) x/2

theorem finish_run {W : ℝ} (ha : Route A b q j c v E)
    (he : 3200*b.hi+8 < E) (hn : 0 < j) (hw : coord (j:ℤ) ≤ W)
    (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : covered A b (localH p T r)) (hj : size b.jump ≤ T r-leftSignal T r)
    (hd : T r-r ∈ band b) :
    Rising (R (p.fit T)) r (T r) (hurdle q) W := by
  obtain ⟨h0,h1⟩ := ha.2.2 ht hk hh hj hd
  have hl : 0.04*(T r-r)+0.00001 < action E := by
    have h2 : 3200*(b.hi:ℝ)+8 < E := by exact_mod_cast he
    unfold action;linarith only [hd.2,h2]
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hs := Wits.stationary ho ((actual ht).diff _).hasDerivAt
  refine ⟨T r+coord j,lt_add_of_pos_right _ (by unfold coord;positivity),
    by linarith only [hw],by linarith only [hs,hl,h0],hl.trans_le h0,?_⟩
  intro x hx
  have he' := h1 hn (x-T r) ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩
  rwa [add_sub_cancel] at he'

theorem fill_region (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ V)
    (hb : spacing b) (hc : conditions V (size b.jump) (size b.q))
    (hj : size b.jump ≤ T r-leftSignal T r) (hh : ceiling A (localH p T r)) :
    covered A b (localH p T r) := by
  have h0 : V ≤ 0.27 := by rcases hc with h|h|h <;> linarith only [h.1]
  exact ⟨hb,hh,fun z => (posterior_growth ht hp hk hr hd (hv.trans h0) z).2,
    fun z hz => low_wall ht hc hj hv hz⟩

def Joins (T f : ℝ → ℝ) (r α β W : ℝ) :=
  ∃ y, y-T r < W ∧ TraceProfile f r (T r) y α β ∧
    EqOn T (inverseBranch f y) (Icc r y) ∧
    ∀ x ∈ Ioo r y, AnalyticAt ℝ T x ∧ 0 < deriv T x ∧ deriv T x < α

theorem rising_join {α μ W : ℝ}
    (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hr : r < T r)
    (hv : R (p.fit T) (T r) ≤ 0.27) (ha : Columns l α μ)
    (hh : Rising (R (p.fit T)) r (T r) l W) :
    Joins T (R (p.fit T)) r α μ W := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨q,hq,hw,he,_,hl⟩ := hh
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hb : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨y,hy,hpr⟩ := advance_by_curvature (post_cont _) (post_mono _) hb
    (Remote.canonical_policy ht).recv (ho r) hr (hv.trans_lt (by norm_num)) hq.le he hl ha
  refine ⟨y,by linarith only [hy,hw],hpr,?_⟩
  obtain ⟨_,_,_,_,h0,_,h1,h2,_⟩ := hpr
  have heq : EqOn T (inverseBranch (R (p.fit T)) y) (Icc r y) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x;exact h0.symm
    exact (active_inverse (post_cont _) (post_mono _) hb (Remote.canonical_policy ht).recv
      ((h1 _ ⟨h,hx.2⟩).2 _ (ho x)) (ho x)).1.symm
  refine ⟨heq,?_⟩
  intro x hx
  have hn : T =ᶠ[𝓝 x] inverseBranch (R (p.fit T)) y :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) (fun _ hy => heq hy)
  have h3 := h2 x (Ioo_subset_Icc_self hx)
  rw [hn.deriv_eq]
  exact ⟨h3.1.congr hn.symm,h3.2⟩

end Wits.Gaussian.Local.Low.Incoming
end
end
