/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.Benchmark
public import Wits.BoxActual
public import Wits.BoxMoment
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.Uniform
public import Wits.V11Growth
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol

public import WitsBenchmark.V14GeoPermitted
public import WitsBenchmark.V14GeoArrow_M
public import WitsBenchmark.V14GeoTranslated
public import WitsBenchmark.V14GeoPackedSource_T
public import WitsBenchmark.PracHarm

/- Source module: V14GeoPairExp -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

theorem sinh_bound (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let F : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hF (t : ℝ) : HasDerivAt F (t * Real.sinh t) t := by
    convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
    ring
  have h : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he : 0 ≤ t := interior_subset ht
    rw [(hF t).deriv]
    exact mul_nonneg he (by rw [Real.sinh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num))
  have h1 : F 0 = 0 := by simp [F]
  exact sub_nonneg.mp (h1.symm.le.trans (h (le_refl (0:ℝ)) hx hx))

theorem cosh_bound_pos (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp (x^2/2) := by
  let F : ℝ → ℝ := fun t => Real.cosh t * Real.exp (-(t^2/2))
  have hF (t : ℝ) : HasDerivAt F
      ((Real.sinh t - t*Real.cosh t)*Real.exp (-(t^2/2))) t := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_cosh t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).div_const 2).fun_neg.exp)) (Eq.symm ?_)
    ring
  have h : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he : 0 ≤ t := interior_subset ht
    rw [(hF t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sinh_bound he)) (Real.exp_pos _).le
  have h1 : F 0 = 1 := by simp [F]
  have h2 := (h (le_refl (0:ℝ)) hx hx).trans h1.le
  simpa only [F,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] using h2

theorem paired_exps (x : ℝ) : Real.exp x + Real.exp (-x) ≤ 2*Real.exp (x^2/2) := by
  have h := cosh_bound_pos (abs_nonneg x)
  rw [Real.cosh_abs,sq_abs,Real.cosh_eq] at h
  linarith

theorem ratio_exchange (hx : 0 < x) (hy : 0 < y) : 2 ≤ x/y+y/x := by
  rw [div_add_div _ _ hy.ne' hx.ne',le_div_iff₀ (mul_pos hy hx)]
  linarith only [sq_nonneg (x-y)]

theorem paired_div (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4/(x+y) ≤ z/x+z⁻¹/y := by
  rw [div_le_iff₀ (add_pos hx hy)]
  have h1 := ratio_exchange hz zero_lt_one
  have h2 := ratio_exchange (mul_pos hz hy) hx
  rw [div_one,one_div] at h1
  calc
    (4:ℝ) ≤ (z+z⁻¹)+(z*y/x+x/(z*y)) := by linarith only [h1,h2]
    _ = _ := by field_simp;ring

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14AdjacentTilt_M -/
@[expose] public section

/-! ### V14AdjacentTilt -/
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

def tiltI (ℓ r θ : ℝ) := ∫ x in ℓ..r, exp (θ*x)
def tiltM (ℓ r θ : ℝ) := ∫ x in ℓ..r, x*exp (θ*x)
def tiltS (ℓ r θ : ℝ) := ∫ x in ℓ..r, x^2*exp (θ*x)
def tiltMean (ℓ r θ : ℝ) := tiltM ℓ r θ/tiltI ℓ r θ

theorem tilt_pos (hab : ℓ < r) (θ : ℝ) : 0 < tiltI ℓ r θ := by
  apply intervalIntegral.integral_pos hab (by fun_prop)
    (fun _ _ => (Real.exp_pos _).le)
  exact ⟨ℓ,left_mem_Icc.mpr hab.le,Real.exp_pos _⟩

theorem tilt_cont (hab : ℓ < r) : Continuous (tiltMean ℓ r) := by
  have hI : Continuous (tiltI ℓ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t x => exp (t*x)) (by unfold Function.uncurry; fun_prop) ℓ r
  have hM : Continuous (tiltM ℓ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t x => x*exp (t*x)) (by unfold Function.uncurry; fun_prop) ℓ r
  exact hM.div hI (fun θ => (tilt_pos hab θ).ne')

theorem tilt_relations (ℓ r θ : ℝ) :
    θ*tiltI ℓ r θ = exp (θ*r)-exp (θ*ℓ) ∧
    tiltI ℓ r θ+θ*tiltM ℓ r θ = r*exp (θ*r)-ℓ*exp (θ*ℓ) ∧
    2*tiltM ℓ r θ+θ*tiltS ℓ r θ = r^2*exp (θ*r)-ℓ^2*exp (θ*ℓ) := by
  have hE (x : ℝ) : HasDerivAt (fun t => exp (θ*t)) (θ*exp (θ*x)) x := by
    convert ((hasDerivAt_id' x).const_mul θ).exp using 1
    ring
  have hE1 (x : ℝ) : HasDerivAt (fun t => t*exp (θ*t)) (exp (θ*x)+θ*(x*exp (θ*x))) x := by
    convert (hasDerivAt_id' x).fun_mul (hE x) using 1
    ring
  have hE2 (x : ℝ) : HasDerivAt (fun t => t^2*exp (θ*t))
      (2*(x*exp (θ*x))+θ*(x^2*exp (θ*x))) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).fun_mul (hE x) using 1
    ring
  have hI : Continuous (fun x => exp (θ*x)) := by fun_prop
  have hM : Continuous (fun x => x*exp (θ*x)) := by fun_prop
  have hS : Continuous (fun x => x^2*exp (θ*x)) := by fun_prop
  unfold tiltI tiltM tiltS
  refine ⟨?_,?_,?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE x)
      ((continuous_const.fun_mul hI).intervalIntegrable _ _)
  · rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hI.intervalIntegrable _ _) ((continuous_const.fun_mul hM).intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE1 x)
      ((hI.fun_add (continuous_const.fun_mul hM)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((continuous_const.fun_mul hM).intervalIntegrable _ _)
        ((continuous_const.fun_mul hS).intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE2 x)
    (((continuous_const.fun_mul hM).fun_add (continuous_const.fun_mul hS)).intervalIntegrable _ _)

theorem tilt_flatten (ℓ r θ m : ℝ) :
    θ^2*(tiltM ℓ r θ-m*tiltI ℓ r θ) =
      (θ*(r-m)-1)*exp (θ*r)+(θ*(m-ℓ)+1)*exp (θ*ℓ) := by
  obtain ⟨h1,h2,_⟩ := tilt_relations ℓ r θ
  linarith only [congrArg (fun x => θ*x) h2,congrArg (fun x => θ*m*x) h1,h1]

theorem tilt_exists (hm : m ∈ Ioo ℓ r) : ∃ θ, tiltMean ℓ r θ = m := by
  have hl := sub_pos.mpr hm.1
  have hr := sub_pos.mpr hm.2
  let t := -(m-ℓ)⁻¹
  let s := (r-m)⁻¹
  have ht : t < 0 := neg_lt_zero.mpr (inv_pos.mpr hl)
  have hs : 0 < s := inv_pos.mpr hr
  have hL : tiltMean ℓ r t ≤ m := by
    rw [tiltMean,div_le_iff₀ (tilt_pos (hm.1.trans hm.2) _),← sub_nonpos]
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero ht.ne)
    rw [tilt_flatten,show t*(m-ℓ)+1=0 by unfold t;grind,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      ht.le hr.le).trans (by norm_num))) (Real.exp_pos _).le
  have hR : m ≤ tiltMean ℓ r s := by
    rw [tiltMean,le_div_iff₀ (tilt_pos (hm.1.trans hm.2) _),← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hs.ne')
    rw [tilt_flatten,show s*(r-m)-1=0 by unfold s;grind,zero_mul,zero_add]
    positivity
  obtain ⟨θ,_,hθ⟩ := intermediate_value_Icc (ht.trans hs).le (tilt_cont (hm.1.trans hm.2)).continuousOn
    ⟨hL,hR⟩
  exact ⟨θ,hθ⟩
end Wits.Gaussian.V14.Adjacent
end
end

/-! ### V14GeoPairMeet -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

def meet (d t z : ℝ) := harm (φ 0 z) (t*φ d z)

theorem meet_pos (ht : 0 < t) (d z : ℝ) : 0 < meet d t z := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold meet harm
  positivity

theorem meet_div (ht : 0 < t) (d z : ℝ) :
    meet d t z = 1/((φ 0 z)⁻¹+(t*φ d z)⁻¹) := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold meet harm
  field_simp
  ring

theorem phi_recip (d z u : ℝ) :
    (φ d (z+u))⁻¹ = (φ d z)⁻¹ * Real.exp ((z-d)*u+u^2/2) := by
  rw [← div_eq_inv_mul,eq_div_iff (phi_pos _ _).ne',inv_mul_eq_iff_eq_mul₀ (phi_pos _ _).ne']
  rw [eq_comm,mul_comm _ (Real.exp _)]
  unfold φ
  rw [normalize,normalize,W,W,mul_left_comm,← Real.exp_add]
  congr 2
  ring

def pairDen (d t z u : ℝ) := (φ 0 z)⁻¹ * Real.exp (d*u/2) +
  (t*φ d z)⁻¹ * Real.exp (-(d*u/2))

theorem pairDen_pos (ht : 0 < t) (d z u : ℝ) : 0 < pairDen d t z u := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold pairDen
  positivity

theorem meet_shift (ht : 0 < t) (d z u : ℝ) :
    meet d t (z+u) = Real.exp (-(u^2/2)) *
      (Real.exp (-((z-d/2)*u))/pairDen d t z u) := by
  have hd : (φ 0 (z+u))⁻¹+(t*φ d (z+u))⁻¹ =
      Real.exp (u^2/2)*Real.exp ((z-d/2)*u)*pairDen d t z u := by
    rw [pairDen,mul_inv,phi_recip,phi_recip,mul_inv,mul_add,← mul_assoc t⁻¹]
    congr 1
    · rw [← Real.exp_add,mul_left_comm,← Real.exp_add]
      congr 2
      ring
    rw [← Real.exp_add,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [meet_div ht,hd,Real.exp_neg,Real.exp_neg,one_div,mul_inv,mul_inv]
  ring

theorem den_sum (ht : 0 < t) (d z u : ℝ) :
    pairDen d t z u+pairDen d t z (-u) ≤
      ((φ 0 z)⁻¹+(t*φ d z)⁻¹)*(2*Real.exp ((d*u/2)^2/2)) := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paired_exps _) (by positivity))
  unfold pairDen
  rw [mul_neg,neg_div,neg_neg]
  ring

theorem paired_meet (ht : 0 < t) (d z u : ℝ) :
    2*meet d t z*(1-(1+d^2/4)*u^2/2) ≤ meet d t (z+u)+meet d t (z-u) := by
  have h1 := pairDen_pos ht d z u
  have h2 := pairDen_pos ht d z (-u)
  have h3 := paired_div h1 h2 (Real.exp_pos (-((z-d/2)*u)))
  have h4 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (add_pos h1 h2) (den_sum ht d z u)
  have h5 : 1-(1+d^2/4)*u^2/2 ≤ Real.exp (-(u^2/2)-((d*u/2)^2/2)) :=
    le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)
  rw [sub_eq_add_neg z u,meet_shift ht,meet_shift ht _ _ (-u),neg_sq,mul_neg,neg_neg,← mul_add]
  rw [← Real.exp_neg (-( (z-d/2)*u)),neg_neg] at h3
  refine le_trans (mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num) (meet_pos ht d z).le))
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h4.trans h3) (Real.exp_pos _).le))
  rw [meet_div ht,Real.exp_sub]
  have h0 := phi_pos 0 z
  have h1' := phi_pos d z
  field_simp
  ring

end Wits.Gaussian.V14.Geo
end
end
end

/- Source module: V14GeoSlim -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

def slim (k : ℕ) := ((Nat.add (Nat.add (Nat.add (Nat.add 0xd979e4fd979b262b31403398bd3070503ff04ea485d41ca5ca906c950a4d9dd4cd7d435ade1124d351082f3d2f86944e5009d3dc35169e9637060d4668a84f529f51ca015c369a147e5b9876ca15228704b8ca65495c1906c6a452852f6e3d6d54acbabf3258b52e0381a8e1e14c3457d9d88c533983c1163694d9602b306e253910bed86b2d4ef092e4ca1553e6ca4769de15043ef465042543ab892f7ab9518fff22c8b3548cd0b1c537552d4aa3c700354dd0ca38d2cd5411d8cf9061552b6686e309155477395479c5577d899f69c9567563c6809555c25d3b388b1579b931ec68c560aeeea1e3e158b9ebdebd7c56518847bb53d59d058cf16a5569624177bdc95adec5430e7456d8bd3fbc9595be51d1b06fc57194eca73b015ce34cc6f6555757d3e5d2c655dd94148ee55579447e4d4b855ec6e8375f0357cea63fdc4a95fac2fbf742c5806ea953f4e5608906a74313583d10a9d61f5615d5c500c77587114698608d622920b826f358a2f1e7bb63562ec447d2b3958d2a55ff098d63a6b8ddc5b859002b36227c164586fbbac08592b7ff748ab165015b9d4f645954a059c0dd565a16faf9571597b893dbbff966389fc78c4d59a037ada420d66c6e063d2be59c2a8de79d69674c26ae278b59e2da30309e567c8687cc0845a00c92e04689683b9c5393a45a1c738ec87fd68a5b96593875a35d735335fd6906b795c4115a4cf23022235695e8f784b4a5a61c2bad8fdd69ad3a535d815a74473d3cee569f2b2201fd25a847e4c06eb96a2ef18b66c05a9266a8f33696a61f3f6682a5a9dff42e9de16a8bb577506e5aa74736213116aac32d9c3bd5aae3dcc3b7716ac3699f46bd5ab2e27c5dd9d6ad157ff8fdc5ab534eb421356ad5fce8c218 (Nat.shiftLeft 0xab95c3598536314c239e3c8d9ded6155cfa36be20b229c74dc1233143402374af8d7dbb3cde45900ce07437d7cd5eb24a0e078d002b64e386496fe7a6d8e2abd5b1510038f14e5d669e0e4de838f0f68397dec1093c84e710bbcf97b33a0a689ccdb98e9426065c2d73a96bc76f73fceb7353067a483b22e004c34c8eda3752b49ae3baecb9d5ede0efd2a814863a3c3a778a03c50f200cccc7cf73cc5dc06b5c5cf42dc42999383d50f142f6408f6596ed1e30f3ddbaf624de10f883ad3cc3113e660e7d2ce0cfaac5fb6bb6e3ef006a1826ccfcd36663a89c3f798fd38dcdcfef8a14245404002a20e8c721011bf02e7888408b3545750d9033d32e5061941134163d07c9055c49061fa4419abe4e5ecdd0779121868de4221a3e409e3d09936d8cf99a42a7e9fe7ce810bab3ac1396c432d887309aa90dc059032fad43b27713854990fd2a7940b8e4436adaef71b511e205abc53b44ba24127e96d13ee527c6522453cd20a325fd15f76d35240a45beaf61da37517fd3505f2f2463fb3e5d196919ff8922ad2146bfd763f391d1bfe48c6f666473f11ac56d851df95338f7e447bd5a923a3291ff087cd1855483aa9ecd4ba921e3c5ea196e48b6f7985fcf923d2ed0b44b949323b76ac46525bddcc4f19949ac6d703a06527a474c796f84a25857503669298694e365284a9d7b7d594cd2b641d0beeec4b14478add3bd2d3ced5b38fc4b89e1a9419ed2f10e615bd6d4bfe41ef4341d30dfe7adc4784c71607f769c932a9d2c6b61f4ce33589416b1346e8838e9b14d53b9499d459362de9152adb4dc2e40c1fdd537e7d6a7d42a4e30ae2bacef9399c327cbfcd4e9d101379bd93b4ade6278274f08023fd509d3cf3bc6de6bd4f717d3f147e93e96aef 5120)) (Nat.shiftLeft (Nat.add 0xbe8708fc519db971c5b2c59340c4724a94081f4b1cca5b02fa2f87409387188c31d3a7e0cf392875cbaa46ef881dab936613aec7791e10e913a1e1d98e2769c0795bd3e34cb11e908c3b576207b2979739ae81f046b0ec0abc7cfac80176641f7932df822007ecfb5611bb41feee114fd51880a836f90efa206572faf53c8828441c111b420dce5c1939d88463ca4228ff2155367d1e3c08646c495e54521ce62260a0b4882d2465e5b222486598bcd048a16dcebeee122c33d959f29c8c03e0f12bd1233ee6c0eb8788df422ce758f23bb5da2c01988fe7946ba90024389ea6fb8e491de2740088524b6a61d4f82093d7cc51c8682535703929cbc95d47436206125b4f911c8c5497d40f11b75f26353ca22e59899d68c983a4126b636c9458689bdbdc0d14392737e349c8c289de3ec4308d927ba3dca717d09feeab9d27dd283d41d60cb78a1fc080ec40228c0eadb76fa8a40bef1bbaa72945342de2d98a61e4dd98d0629ca1904d02c4a83310ef389c2a4f947c4758caa4a24960ce32ad5a19507a68ac63749ac5eb2b5c3b34a4048ae7eec5d69872be35c25b1f9cb09c76d30e3d2c6aff1811844b2bbfe85d67f2cf31ea119f8cb4dd6d9654632d7bb53bcb230b700adbc55002e04bd4927fd4b925a848580e2e8e3110673c0bb4c4624068e2f180abf43b2cbd746fd3aaf72fa2446a40674bf9e0d77c205302cd80d1e538c1c906cdb8f030b7bf8afb908c3f54331a2523142f4aecd088c622a99f7d9531ce712bc5d60c85120b509fe325a2e9d9d5dcca808eb2e19332e6268905ca8ccb0d97e5c423372525c0f254cee1e6a32b5533feab6eb032cd1139b55543a348b2b03039e8d345dc72a8143517ca45f1328d5788e84cdda35a4824f8eb94d7 (Nat.shiftLeft 0x543743fe4ddbe50df36df52b69438586c41c23a0e39070f0424c3970c8674f900e7f9c58f61003a8d17cec90c0ec72f1076ad83bad5f5341400f0fc06577ecc3cd1a398e6640f59517a069143df9e90b914c0fa3e361eca983f2633dd35b40fef772245bf0405688046931103c0db122ec4418ae93ac9031089a7f5258f842c35afb6ba110d846c5255c443ffe081696e1127eae7c05d845407cc65b9a117895130735846853280b2de11ca45ec10ff847ce04227410121cfe06a51ac491af3d7677c1270bde4d16b44a6c0383cee412c585f68e69c4bc134c2e0a7131b5699641344d1a88e532241372301802ad04e7800ef5f4113ca12a9ed0084fd99d987d961422fe7316ce0513f5f48bb1b147cf383891d852a94617e4cd14d7f1d70ba30541751cbf5571533f954c14f4558981d7c5f2159109ced948856ffd5599b2e15ef230234274587a4b19db5c164e449605fb859f8e18979ff16ae6e1b8d9a45b7b96c101b3170f9f0db41c05d02687f096a1771d6d0c9d2c5e8d5426ef2317d514b21e390601c56bfc052183957e7c7f0c61af6cf2dbb0189e9f904d5346346930aa7721904eab2571f464e1c4f1b02d196c383c6a87c6680fe3146b519d4870497030682439f085ef1a3dd5c840be869cb72f30bca1aa8232bd0af06b76a3983a981b136dba7902c6d25c5d9f33b1b7fb3e5eaf286ed8d34bc8ac1becf40623 5120)) 10240)) (Nat.shiftLeft (Nat.add (Nat.add 0xf536284120abe74f1d40490e73d30d58127d106ae9c904adc67ba2be812f1ba975c5204cb3cdf638081368c5b9ca2604e94c994ee5c13e23a9973d40507f7dc1c020145e2204975e052740dc2b4d014dc84cfc7b6054729cf56860155d6bd51a800567b4ecc1d5015e0dff35bd50588e46ca4aac1666ea0d520605aaba881aee416ef9308d97b05cd3978ea77c177ae3ce0cf105f063794f0fc1808e546789a06143ac3c1e641899a05c1ec80638c192bd05c192d1df89fd8065dfa2086ca019c367043f420683e6a6ed8601a5c8464f7ed06aa895f0eb401af87efd7bec06d1e481180d41b975fac40a006f9fa4404b4c1c392f4a6adc0722ccdd5c3c01cddf6aad30a074c5e80f09641d85be98e7e10776b160984b81e308fd7ac7807a1c7abea7701ede73208c5807cda38ff59ec1f8f71224ae707fa4736f992c2043927fd6110827b4c81bddc20fadfcf24370855ee671ec8021b5619803a30884f6341431422732052eb6e08b4ce4b1101023342467b78b08e578c3dd7d423f8762c84180916f7b1a81bc24c01de450e509494d22b20d8258b23bdd842097c7b1ffe08026598fd2317f09b083ad01654272b6a2382cd09e568c7479f82800ba9bbc9c0a1b2c6625c7028d9890b3d870a51d07a61d4c29b5dd27764a0a8956edd51c42a95be8980480ac1c1a31fb2c2b7934acd90c0afb1275496582c6046ede2130b354b37638d02d4afc887d530b706db437a6c2e395c96aebb0bac7bade6db82f2b6e0f13dd0be976dd8afb0302137c394900c2760f2e0f18311ac05fc1c90c663b93e293032180e678c560ca6085c71b8433192835a06c0ce6c8ddef874341e13fa0d960d287e9ee60b43526d7b8a2630d6b2b1aa1e143633794799af0daecfc0d0d (Nat.shiftLeft 0xe5f230061326b7385a018a61ea99578064030d066730195c8b9fcab4066e5eb112b401a1793b49a04069db65edd9601ad74f28f52c06ce3df49bb201b9bd6928fe806fffba2524801c6542dbd3d00732f5ad2c1201d33ad43a7300767326f705801e072f5d47c4079cb858709e01edfe30ff50c07d38dec774401fbde296ad40080bb9c4b2e9020a1487fce900845428f1cd00218a2faca33008802f0e5adb02278b350f90008bc8619a3c10236ceef28dac08fa4e9c97be02466fe68842809398f971c4b02566fddaaf20097a501d2dd30266d09c0fca809bc9756b707027793ee2a0e40a006c7f59bb0288bba5536ec0a45d6e638f9029a4997c09dc0a8cddedc34902ac3fa06fe500ad5890b6bc702be9f9f194700b1fdfc7729c02d16b781f1b80b6be9bc938302e4a51479cc80bb9ae97c35602f84e61a4c140c093617db77030c69518c7cc0c5a880d45250320f7da750c00cadac59a8d00335fbf6e65880d02aaef8735034b77a5941940d598bd1dded03616ce9438380db25713bf3a0377ddc8b176c0e0d14d7e89e038ecc4e785f80e69cd50520d03a63a88f26640ec888bdb70603be2a8a1bff40f294f6f206f03d69e6774f340f8c29c163fd03ef9839e03780ff1201ea13c04091a1d8230010583afdbb4f042326319df9810c182e1c034043dbe9870ae8112d005967720458e5770da38119abbfe6b6b04749c 5120)) (Nat.shiftLeft (Nat.add 0x4e103a6c150013d904729e80050bd2c5749c01486e71f85300537f74e00e00153a3215204005657a9e8f0c015f30b387ce00594664bb320016b1994a096005c4c421477c0177603e9115005f69e234d4c01840739727a00629fe8ec36c0191111bb91c0065eefda8440019e808a6b55006957cb821ac01ac583958b8006cdb014bc8001ba9aeb5111007079519e60801c94b7259f400743372e739401d86cafe6ba00780a1f75e1c01e801950d4f007bfe15893e401f80d22bd42008010175d9c802089269f5bd008440eb398880219948bf9f00088915b7b5a8022b16ba8720008d0236a6964023d1c3808c60091944f70e34024fa857cd630096487ccefc80262be7e3996009b1f9a01c3402766220fc3900a01a86a2bac028a96c73fb300a53a26b0ed0029f6009dd7900aa7f629cfb402b4c1938e3900afeb2755b0c02cabf211b0900b57e66539ac02e15c818bc100bb3a15a56f002f89d9658f700c11f2ffb2f40310865395cf00c72eb4b19f003291ac020d900cd69a7ddb3003425ef5cd2c00d3d11256ea4035c57218f8c00da6601c287003770783a5a000e129889d2e00392746fc1f500e81cbe4542803aea24d2fb600ef40bf046c003cb9596fa2800f696ac1956c03e952dc11f100fe1fabbfc8c0407debf6f780105dce93a06c04273df8340a010dcf94d89d804477551ca690115f8e4024bc046889ac0527011e5a113b358048a7ffb3a490126f45c2c4a404ad5d485ff4012fc909a8e4804d126b123260138d963b598c04f5e16800bf014226b98d4e8051b92b457bb014bb25fa675005423ff27eae01557dafb6e040569ee93d4cb015f8a08b88900592a41ecc350169d8ceebfec05bc662efb9101746b6bdc27805e73a7522fb017f434 (Nat.shiftLeft 0x1fd00d19a8004953b248220012ae67716a4004c25df8faa0013662475534004f11cf25590014246c9bd3000521857047e0014e9762655800553a5346780015b578e26c4005878a6478e001688ae330e4005bd438ccc0001763511a1a0005f4dfa29c20018459e41f500062e6e0679300192fd40740800669fe86c39001a223282c5c006a7a162245001b1cfb9396c006e7674a187001c2072e925800729616584a001d2cde0db400076da1534c2001e428470be8007b4392cf83001f61af71bd8007fd3b8963600208aaa6ad2c00848bb7f7140021bdc2bbb0c00896cca8cef0022fb47d4d08008e78324bbc0024438b4283c0093af39ad66002596e0b85c400991333dff40026f59e1c9d0009ea57cf3570028601b93e6000a4677a081a0029d6b38cdf000aa5a997f03002b59c2cc29800b080532855002ce9a87859c00b6da28745c002e86c62606c00bd69a4a4030030317fe430000c4305cfa5f0031ea3c486c800cb2ff0ede10033b1647b80c00d26a0a5aba0035876445ef400d9e05db57200376caa1cae800e194aa3dfa003961a72ddb400e988ba328a003b66cf6dd2800f1be630427003d7c99a3f2c00fa37858a7d003fa37f77e840102f60e37e70041dbfd7ea1c010bfbf54f2a0044269347c8801154b3f17b4004683c36ad88011ee5fc13e30048f41394c780128ce4935c4004b780c9531401330650164c00 5120)) 9216)) 19456)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x4800024ab0f2e6400095dad3989000264686eb4c0009c6a66cea00027f3021144000a33f54cff00029b128aadc000aa5c499710002b81a8b6b8000b1c4094e70002d653657a8000b9797113e0002f5c8c064c000c17f77c1c00031686ac40c000c9d92ebcf00033899a4f40000d289c2c8f00035c0e958e4000db947ce12000380f2dbba4000e4fcc317f0003a7544b43c000eec6197b30003cf4131b94000f8f422ff70003f8c85a218001038aa2702000423f910c900010e8d7b670000450e3272d00011a00b348a00047f96f7f9000125e8724830004b0256b23800132490470f0004e29ffa21c0013f26dab6f00051718b43580014c868c0dd00054da242d7c0015a6cd686f0005864fee3e000168dea07570005c135a1fa800177e0f99ad0005fe67f1b7400187791c58f00063dfc1e14800197ac6eec90006800819984001a88084ae30006c4a28dc9c001b9fb1f5b600070be2e05d4001cc223065f000755e138884001defbda4d50007a2b6846d8001f28e71fce0007f27c7ead400206e0803400008454db41240021bf8c2f5900089b45895f400231de2efef0008f480413c40024897f14820009511b02484002602d708a70009b133dd42000278a64ed26000a14e9d3630002920a6b164000a7c5cdccb0002ac61e2d94000ae7adef168002c7b513d2f000b56ff041cc002e40c9da37000bca7320c0c0030171638d2000c422e5bf680031fec8e396000cbe55e5e200033f878d857000d3f100f200003604c1a577000dc4845023c0038244387e7000e4edb50d5c003a57a3898a000ede3ef0394003c9f8ba073000f72da4c47c003efcaace6d00100cd9c9ee000416fb541240010ac6b1d2bc0043f9647324001151bd5158c00469a774d31001 (Nat.shiftLeft 0x600005cb649dc400017babd0300000612c6e20000018debfa42000065d6ed4080001a1020e1800006ab80c2f80001b4f74e2e00006fd2277040001c9d55d0700007527b3fa00001dfa640c200007abb402100001f67466d00000808f7486800020e4aa7c7000086a71513c000227344b5b00008d0501fa40002413d0c6e000093ac38be000025c711d5000009a9fd5484000278dd2c170000a1e3130300002968e67240000a9794dfe80002b59281c40000b166041f00002d5f7b9040000b9acd65540002f7ccd8a10000c25189e0c00031b2140260000cb58099c400034004e8340000d4c46754c0003668867f40000de9add2bc00038ebcfab60000e8dfcf0380003b8b485b70000f397cbf880003e4819e200000fec78fe58000412378f2e00010a7404f34000441ea6087000116a245354000473aedccb000123579c53c0004a79a985200013099894140004ddc3f81a00013e6dbffe00005164238f900014cda2b6980005512d76f600015be4ef21c00058e9eb4e400016b94697000005ceafe43900017bef3545c0006117bed1400018cfc2c46c0006571eb68f00019ec268e4400069fb52f450001b1494886c0006eb5d56190001c4986dc8800073a3643430001d8b7c2bf800078c6031980001edaf7b5980007e1fc881e0002038817c9000083b2de3df00021a4a67028000898182206000231ff894d40008f8e06a 5120)) (Nat.shiftLeft (Nat.add 0xcacf5d000007636812000001e5565ae000007c88f9dc00001ff44a4000000832ea594000021a87cff000008a2b9bb40000237309d3000009184249400002555092600000993cbbbc0000274fa07200000a15a12040000296402d200000a9e1100800002b93719d00000b2d6d88000002ddf3d0200000bc40cad800003048c4b200000c62485cc000032d1788500000d087ea200000357ad93500000db711d9000003846791200000e6e68da800003b35fcc800000f2eef2fc00003e4b1c2300000ff91543c00004187a2e8000010cd509a4000044ed71a7000011ac1c0680000487e7ea300001295f7e5000004c3cd6b90000138b6a5740000502a9e560000148cff8280000544a12770000159b49d000000589d89ae000016b6e230400005d277534000017e068618000061ea6206000019188336c000066e8fa0f00001a5fe0e5000006c26055600001bb7374f8000071a46b4100001d1f445a40000776733df00001e98ce3d800007d71893a00002024a3dd8000083c6b8c3000021c39d25000008a6a34bf000023769b6340000915f95c60000253e89ae4000098aa9c520000271c5d4740000a04f325c00002911160400000a8516d0700002b1dbebb80000b0b58e5b00002d436db7c0000b980071200002f83452980000c2b57873000031de73a240000cc5ab64100003456349240000d674c8bb000036ebd0ca00000e108eeaf000039a09f0200000ec1c9f9e00003c76046600000f7b58df500003f6d75260000103d9a95e00004288750c40001108f211e000045c89819000011ddc668e0000492f8322000012bc82fae00004cbeec7a800013a5979c3000050789c9e8000149978c1a0000545e6ee5800015989fadb00005872523ac00016a38a9f (Nat.shiftLeft 0xd245b000000ccf8f800000034b442f000000d8d26400000037bf866000000e5554d0000003af6495000000f28ad20000003e5ae26000001007c8a80000041efc700000010f348cc0000045b78d10000011ebd72c0000049b4ec60000012f22628000004deac06000001406f13c00000525c09f00000152afd6c00000570bf1000000165f19d0000005bfdc6a0000017a41ffc00000613506f0000018faf48c0000066b55b4000001a6487ac000006c829c3000001be1d5a40000072a0d3f000001d73e76c00000791440a000001f1bd344000007fe156f0000020dabd6800000870cc480000022b1d8a4000008e9b72d0000024a2671000000969289f0000026adbac8000009ef77370000028d536ac00000a7cfdd8000002b1a4f3400000b121be6000002d7e8b2c00000baf357500000300384b000000c54b3890000032aae9f400000d03044b0000035767e4800000dba9b490000038681b1400000e7bf1b6000003b81b0c800000f4786ad000003ec548080000101ddf7300000423502b4000010ff87c80000045d31d28000011ed122b0000049a1ef58000012e7182c000004da3ee20000013ee3ac10000051dbaca400001503229700000564bdd90000016268071000005af754a8000017590d84000005fe108280000189b8bd600000650c126c000019eec6a6000006a7bb38400001b5392d700000703352e000001c 5120)) 9216)) (Nat.shiftLeft (Nat.add (Nat.add 0xded300000012c6a380000004d674f00000013f16580000005235e2000000152e2e4000000574ea4000000167e0b80000005cb5e900000017e21a4000000627046000000195b87400000068828f0000001aeb9080000006ef1de0000001c9385000000075c3970000001e54c780000007cfd690000002030ce400000084a556000000222923c0000008cc1b6000000243f69400000095593a000000267556c0000009e72f200000028ccbc4000000a816520000002b47844000000b24b370000002de7b3c000000bd19ee00000030af6c0000000c88b3800000033a0ec8000000d4a85100000036be940000000e17af50000003a0ae30000000ef0d6b0000003d887c0000000fd6a86000000413a2740000010c9db10000004522d280000011cb2f800000049459540000012db7090000004da5b140000013fb746000000524695000000152c1c6000000572bdf000000166e5640000005c595ec0000017c31c700000061d318400000192b76c000000679d470000001aa87b20000006dbc5f8000001c3b4e30000007435140000001de52450000007b0c558000001fa7423000000824758c000002182fda00000089eb98c000002379be900000091fedac00000258cffd0000009a8731c0000027be505000000a38b024000002a0f53c000000ad11070000002c81c3e000000b720540000002f17718000000c1c05d00000031 (Nat.shiftLeft 0x2f08100000000c263000000003236700000000cf8640000000359a900000000dd87400000003937d00000000ec74000000003d11e00000000fc5bc0000000412cb000000010d4e80000000458c5000000011f5d400000004a35300000001329a400000004f2c00000000147188000000054759000000015cec400000005a17500000001742bc00000006016b000000018ced400000006679a00000001a749c00000006d46800000001c35ac00000007483e00000001e13bc00000007c38d00000002010a00000000846cf0000000222e4800000008d2820000000246ec000000009672d000000026d4300000000a056000000002960ec0000000aadb200000002c17640000000b60c500000002efa300000000c1f430000000320c0c0000000ce9e30000000354fe80000000dc163000000038c8d80000000ea68f00000003c7a200000000f9a3f000000040673c000000109d5700000004493d400000011b0ca00000004903d400000012d59800000004dbb58000000140cd1000000052bebc00000015579500000005812a800000016b71500000005dbbfc000000182c93000000063bff000000019b96600000006a23fc0000001b5ef7000000070edf80000001d1ec6000000078240c0000001efa6900000007fccbc00000020f38c000000087eeec000000230bf700000009091f000000025458a000000099bd8000000027a2420000000a379c80000002a24380000000adcf700000002ccda80000000b8c79c0000002fa0ea0000000c46bfc00000032a07b0000000d0c6cc00000035cefe0000000dde2dc000000392f3b0000000ebcba00000003cc4220000000fa8d300000004090cf00000010a345400000044988d00000011ace9400000048 4096)) (Nat.shiftLeft (Nat.add 0x5c00000000176700000000060f800000000191d000000000680c000000001af20000000006fa4000000001ce900000000077c4000000001f03000000000807c00000000214400000000089d00000000023ae00000000093cc0000000026440000000009e80000000002909000000000a9f8000000002c00000000000b63c000000002f2c000000000c360000000003292000000000d170000000003635000000000e07c000000003a1a000000000f098000000003e4400000000101d40000000042ba000000001144800000000477f0000000012804000000004c990000000013d2000000000520f00000000153b80000000057e60000000016be0000000005e2500000000185b80000000064d3000000001a158000000006bf8000000001bee400000000739b000000001de7c000000007bc60000000020040000000008480000000002245c000000008dd50000000024af00000000097ce000000002743000000000a276000000002a04000000000adda000000002cf5800000000ba0500000000301a400000000c705000000003376400000000d4e800000000370cc00000000e3bd000000003ae2000000000f395000000003ef9c000000010480000000004358800000001169100000000480340000000129db000000004cfec000000013e72000000005250800000001546e0000000057fe0000000016be4000000005e0d40000000184ef0000000064850000000019fa8000000006b6b800000001bc2b0000000072c8800000001da98000000007aa3c00000001fb0c0000000083050000000021dab000000008bf5800000002429900000000957e40000000269fb000000009fa900000000293fa00000000aa80c00000002c0c300000000b6100000 (Nat.shiftLeft 0x3f0000000000106000000000044000000000011a000000000049400000000013000000000004f0000000000148000000000055000000000016100000000005bc00000000017d000000000062c00000000019a00000000006a80000000001ba00000000007280000000001dc00000000007b8000000000200000000000085000000000022800000000008f000000000025200000000009a000000000027f0000000000a5c0000000002b00000000000b280000000002e50000000000c0400000000031d0000000000cec00000000035a0000000000de800000000039b0000000000ef80000000003e2000000000101c00000000042d000000000115400000000047e00000000012a00000000004d5000000000140c000000000532000000000158c000000000596000000000172c00000000060200000000018ec0000000006760000000001acc0000000006f20000000001ccc0000000007770000000001ef4000000000806000000000214400000000089f00000000023c0000000000944000000000266c0000000009f50000000002948000000000ab30000000002c5c000000000b7e0000000002fa4000000000c58000000000332c000000000d4200000000036f8000000000e3e0000000003b08000000000f4b0000000003f6400000000106b00000000044100000000011a100000000049100000000012ed0000000004e7000000000145100000000054300000000015ce0000000005a 5120)) 9216)) 18432)) 37888)) >>> (50*k)) % 1125899906842624

def slimTest (k : ℕ) := decide (slim k = sheetLo (10*k))

theorem slim_first : inspectAll slimTest 750 = true := by decide +kernel

theorem slim_last : inspectAll (fun n => slimTest (750+n)) 750 = true := by decide +kernel

theorem slim_pass (n : ℕ) (hn : n < 1500) : slim n = sheetLo (10*n) := by
  apply of_decide_eq_true
  change slimTest n = true
  rcases lt_or_ge n 750 with h|h
  · exact inspect_spec slimTest slim_first h
  have hh := inspect_spec (fun n => slimTest (750+n)) slim_last (by omega : n-750 < 750)
  simpa only [Nat.add_sub_of_le h] using hh

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPairSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

def meetCoef (d : ℝ) := 0.1*(1-(4+d^2)/9600)

theorem meet_int (ht : 0 < t) (d : ℝ) : Integrable (meet d t) :=
  integrated (P₀:=φ 0) (by unfold φ gaussianPDFReal;fun_prop) (phi_pos 0) d ht.le

theorem meet_cont (ht : 0 < t) (d : ℝ) : Continuous (meet d t) := by
  have h0 (x : ℝ) : Continuous (φ x) := by unfold φ gaussianPDFReal;fun_prop
  exact ((h0 0).mul (continuous_const.mul (h0 d))).div
    ((h0 0).add (continuous_const.mul (h0 d)))
    (fun y => (add_pos (phi_pos 0 y) (mul_pos ht (phi_pos d y))).ne')

theorem poly_pair (d : ℝ) :
    (∫ u in (0:ℝ)..0.05, 1-(1+d^2/4)*u^2/2) = meetCoef d/2 := by
  let F := fun u : ℝ => u-(1+d^2/4)*u^3/6
  have h (u : ℝ) : HasDerivAt F (1-(1+d^2/4)*u^2/2) u := by
    convert (hasDerivAt_id' u).sub ((((hasDerivAt_id' u).pow 3).const_mul (1+d^2/4)).div_const 6) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((show Continuous (fun u : ℝ => 1-(1+d^2/4)*u^2/2) by fun_prop).intervalIntegrable _ _)]
  unfold F meetCoef
  ring

theorem meet_charge (ht : 0 < t) (d z : ℝ) :
    meetCoef d * meet d t z ≤ ∫ x in z-0.05..z+0.05, meet d t x := by
  have h := meet_cont ht d
  have h1 : Continuous (fun u => meet d t (z+u)) := by fun_prop
  have h2 : Continuous (fun u => meet d t (z-u)) := by fun_prop
  have h3 : Continuous (fun u : ℝ => 2*meet d t z*(1-(1+d^2/4)*u^2/2)) := by fun_prop
  have h4 := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 0.05)
    (h3.intervalIntegrable _ _) ((h1.fun_add h2).intervalIntegrable _ _)
    (fun u _ => paired_meet ht d z u)
  rw [intervalIntegral.integral_const_mul,poly_pair,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm (∫ x in z..z+0.05, meet d t x),
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)] at h4
  linarith only [h4]

def midPoint (d : ℝ) (n : ℕ) := d/2 + (n:ℝ)/10 - 2.45
def meetStart (d : ℝ) := d/2 - 2.5

theorem charge_sum (ht : 0 < t) (d : ℝ) (N : ℕ) :
    meetCoef d * (∑ n ∈ Finset.range N, meet d t (midPoint d n)) ≤
      ∫ x in meetStart d..meetStart d+N/10, meet d t x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := meet_charge ht d (midPoint d n)
    rw [show midPoint d n-0.05 = meetStart d+n/10 by unfold midPoint meetStart;ring,
      show midPoint d n+0.05 = meetStart d+(↑(n+1:ℕ):ℝ)/10 by unfold midPoint meetStart;push_cast;ring] at h
    rw [Finset.sum_range_succ,mul_add,← intervalIntegral.integral_add_adjacent_intervals
      ((meet_int ht d).intervalIntegrable (b:=meetStart d+n/10))
      (meet_int ht d).intervalIntegrable]
    exact add_le_add ih h

theorem overlap_sum (ht : 0 < t) (d : ℝ) :
    meetCoef d * (∑ n ∈ Finset.range 50, meet d t (midPoint d n)) ≤ overlap d t := by
  have h := charge_sum ht d 50
  rw [intervalIntegral.integral_of_le (by norm_num)] at h
  exact h.trans (setIntegral_le_integral (meet_int ht d) (.of_forall fun z => (meet_pos ht d z).le))

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoMeetCode -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def centerNat (D n : ℕ) := max (D+20*n-490) (490-(D+20*n))

def tightMeet (T A B : ℕ) := natDown (A*T*B) (1000000000*A + T*B)

def meetCode (D T n : ℕ) :=
  tightMeet T (slim (centerNat D n)) (slim (centerNat D (49-n)))

def overlapCode (D T : ℕ) :=
  natDown ((95960000-D*D)*serial (meetCode D T) 50) 960000000

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoMeetBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet
variable {D T A B : ℕ}

theorem centerNat_sq (D n : ℕ) :
    point (500*centerNat D n)^2 = midPoint ((D:ℝ)/100) n ^2 := by
  unfold point unit centerNat midPoint
  rcases le_total 490 (D+20*n) with h|h
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le h,max_eq_right (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem meet_slim (hs : SheetVerified) (hd : D ≤ 1000) (hn : n < 50) :
    (slim (centerNat D n):ℝ) ≤ prec*φ 0 (midPoint ((D:ℝ)/100) n) := by
  have hc : centerNat D n < 1500 := by unfold centerNat;omega
  have ht := hs (10*centerNat D n) (by omega)
  rw [sheetOK,decide_eq_true_eq] at ht
  rw [slim_pass _ hc,ht.1,show 50*(10*centerNat D n)=500*centerNat D n by ring]
  apply le_trans (bell_bounds _).1
  rw [bell,φ,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,centerNat_sq]

theorem meet_slim_right (hs : SheetVerified) (hd : D ≤ 1000) (hn : n < 50) :
    (slim (centerNat D (49-n)):ℝ) ≤ prec*φ ((D:ℝ)/100) (midPoint ((D:ℝ)/100) n) := by
  have h := meet_slim hs hd (by omega : 49-n < 50)
  rw [show midPoint ((D:ℝ)/100) (49-n) = (D:ℝ)/100-midPoint ((D:ℝ)/100) n by
    unfold midPoint
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring] at h
  refine h.trans ?_
  rw [φ,φ,normalize,normalize,W,W,zero_sub,neg_sq]

theorem tight_bound (ht : 0 < T) (ha : (A:ℝ) ≤ prec*a) (hb : (B:ℝ) ≤ prec*b) :
    (tightMeet T A B:ℝ) ≤ (prec:ℝ)*harm a (T/1000000000*b) := by
  by_cases hx : A=0
  · have h : 0 ≤ a := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans ha) precision_pos
    have h' : 0 ≤ b := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hb) precision_pos
    rw [hx,tightMeet,zero_mul,zero_mul,natDown,Nat.zero_div,Nat.cast_zero]
    unfold harm
    positivity
  have ht' : 0 ≤ (T:ℝ)/1000000000 := by positivity
  have hc := Charge.harmonic_mono (Nat.cast_nonneg _) (mul_nonneg ht' (Nat.cast_nonneg B))
    ha (mul_le_mul_of_nonneg_left hb ht')
  rw [mul_left_comm ((T:ℝ)/1000000000) _ b,Charge.harmonic_scale] at hc
  apply le_trans _ hc
  apply le_trans (down_ratio _ _ (by positivity))
  unfold harm
  push_cast
  exact le_of_eq (by field_simp)

theorem meet_code (hs : SheetVerified) (hd : D ≤ 1000) (ht : 0 < T) (hn : n < 50) :
    (meetCode D T n:ℝ) ≤ prec*meet ((D:ℝ)/100) (T/1000000000) (midPoint ((D:ℝ)/100) n) :=
  tight_bound ht (meet_slim hs hd hn) (meet_slim_right hs hd hn)

theorem meet_coef {D : ℕ} (hd : D ≤ 1000) :
    ((95960000-D*D:ℕ):ℝ)/960000000 = meetCoef ((D:ℝ)/100) := by
  have h : D*D ≤ 95960000 := (Nat.mul_le_mul hd hd).trans (by decide)
  rw [Nat.cast_sub h,meetCoef]
  push_cast
  ring

theorem overlap_code (hs : SheetVerified) (hd : D ≤ 1000) (ht : 0 < T) :
    (overlapCode D T:ℝ) ≤ prec*overlap ((D:ℝ)/100) (T/1000000000) := by
  have hc := meet_coef hd
  have hn : 0 ≤ meetCoef ((D:ℝ)/100) := hc ▸ (by positivity)
  have h := Finset.sum_le_sum (s:=Finset.range 50)
    fun n h => meet_code hs hd ht (Finset.mem_range.mp h)
  rw [← Nat.cast_sum,← Finset.mul_sum] at h
  rw [overlapCode,serial_sum]
  refine le_trans (down_ratio _ _ (by decide)) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_right_comm,hc]
  apply le_trans (mul_le_mul_of_nonneg_left h hn)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (overlap_sum (by positivity) _) precision_pos.le

end Wits.Gaussian.V14.Geo
end
end
