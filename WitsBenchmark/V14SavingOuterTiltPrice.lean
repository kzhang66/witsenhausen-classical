/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.BoxActual
public import Wits.BoxMoment
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.PracRebase
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.BoxActual
public import Wits.BoxMoment
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth

public import WitsBenchmark.V14SavingHardData_M

public import Wits.BoxActual
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.TracePosterior
public import Wits.V11SwapAverage


public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.V14SavingCaps

public import WitsBenchmark.V14SavingNearLimits

/- Source module: V14SavingOuterRational -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def F.val (a : F) := (a.top:ℝ)/a.bot

theorem bottom_pos (a : F) : 0 < (a.bot:ℝ) := by exact_mod_cast a.pos
theorem nonneg (a : F) : 0 ≤ a.val := by unfold F.val;positivity

theorem val_frac {d : ℕ} (n : ℕ) (hd : 0 < d) :
    (frac n d).val = (n:ℝ)/d := by simp only [F.val,frac,max_eq_right (show 1 ≤ d from hd)]

theorem val_k (x : ℕ) : (k x).val = (x:ℝ) := by simp [F.val,k]
theorem val_g (x : ℕ) : (g x).val = (x:ℝ)/1000 := by
  rw [g,val_frac _ (by decide),Nat.cast_ofNat]

theorem val_plus (u v : F) : (u+v).val = u.val+v.val := by
  change (plus u v).val = _
  simp only [F.val,plus,Nat.cast_add,Nat.cast_mul]
  rw [div_add_div _ _ (bottom_pos u).ne' (bottom_pos v).ne']
  ring

theorem val_times (u v : F) : (u*v).val = u.val*v.val := by
  change (times u v).val = _
  simp only [F.val,times,Nat.cast_mul,div_mul_div_comm]

theorem val_minus (u v : F) : u.val-v.val ≤ (u-v).val := by
  change _ ≤ (minus u v).val
  unfold F.val
  rw [div_sub_div _ _ (bottom_pos u).ne' (bottom_pos v).ne']
  simp only [minus,Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : v.top*u.bot ≤ u.top*v.bot
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,mul_comm (v.top:ℝ)]
  have he : (u.top:ℝ)*v.bot ≤ v.top*(u.bot:ℝ) := by
    exact_mod_cast le_of_not_ge h
  exact le_trans (sub_nonpos.mpr (by linarith only [he])) (Nat.cast_nonneg _)

theorem below_val {u v : F} (h : below u v) : u.val < v.val := by
  rw [F.val,F.val,div_lt_div_iff₀ (bottom_pos u) (bottom_pos v)]
  exact_mod_cast (show u.top*v.bot < v.top*u.bot from h)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterReserve -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {θ : ℝ}

def factorFee (θ l : ℝ) := (1+(l+0.46)/θ)^2/l * exp (-(l*(1.45+1.5)))

theorem exp_reserve : 200000 < exp (4.2*(1.45+1.5)) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith only [Real.exp_one_gt_d9] : 2.718 ≤ exp 1) 12
  have ht := mul_le_mul he (Real.add_one_le_exp (0.39:ℝ)) (by norm_num) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,show ((12:ℕ):ℝ)*1+0.39=4.2*(1.45+1.5) by norm_num] at ht
  exact lt_of_lt_of_le (by norm_num) ht

theorem max_reserve (ht : 0.61 ≤ θ) : IsGreatest (factorFee θ '' Ici 4.2) (factorFee θ 4.2) := by
  have hθ : 0 < θ := by linarith
  refine ⟨mem_image_of_mem _ (mem_Ici.mpr le_rfl),?_⟩
  rintro _ ⟨l,hl,rfl⟩
  have hl' : 4.2 ≤ l := hl
  have hp : 0 < l := by linarith
  have hs : 1+(l+0.46)/θ ≤ l/4.2*(1+(4.2+0.46)/θ) := by
    field_simp
    have ht' := mul_nonneg (sub_nonneg.mpr hl') hθ.le
    nlinarith
  have hz : l/4.2 ≤ exp ((l-4.2)*(1.45+1.5)) :=
    le_trans (by rw [div_le_iff₀ (by norm_num)];linarith only [hl']) (Real.add_one_le_exp _)
  unfold factorFee
  calc
    _ ≤ (l/4.2*(1+(4.2+0.46)/θ))^2/l * exp (-(l*(1.45+1.5))) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hp.le) (exp_pos _).le
    _ = (1+(4.2+0.46)/θ)^2/4.2 * (l/4.2*exp (-(l*(1.45+1.5)))) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

theorem reserve (ht : 0.61 ≤ θ) : 3.3 * sSup (factorFee θ '' Ici 4.2) < 0.001 := by
  rw [(max_reserve ht).csSup_eq,factorFee,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,
    div_lt_iff₀ (exp_pos _)]
  have hh : (1+(4.2+0.46)/θ)^2 ≤ 9^2 := by
    have hθ : 0 < θ := by linarith
    exact pow_le_pow_left₀ (by positivity)
      (by rw [← le_sub_iff_add_le',div_le_iff₀ hθ];linarith) _
  rw [← mul_div_assoc,div_lt_iff₀ (by norm_num)]
  linarith only [exp_reserve,hh]

theorem further_deficit (hy : 1.5 ≤ y) (hb : 0.5 < B) :
    (3.3 * exp (-(4.2*(1.45+y))))/B < 0.00004 := by
  have ht := exp_reserve.trans_le (exp_le_exp.mpr (show 4.2*(1.45+1.5) ≤ 4.2*(1.45+y) by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < B),Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  nlinarith only [hb,ht,mul_pos (sub_pos.mpr hb) (sub_pos.mpr ht)]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingHardBlock00 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked256 : Checked row 256 :=
  grow (n:=256) checked0 (by decide +kernel)
theorem checked512 : Checked row 512 :=
  grow (n:=256) checked256 (by decide +kernel)
theorem checked768 : Checked row 768 :=
  grow (n:=256) checked512 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock01 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked1024 : Checked row 1024 :=
  grow (n:=256) checked768 (by decide +kernel)
theorem checked1280 : Checked row 1280 :=
  grow (n:=256) checked1024 (by decide +kernel)
theorem checked1536 : Checked row 1536 :=
  grow (n:=256) checked1280 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock02 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked1792 : Checked row 1792 :=
  grow (n:=256) checked1536 (by decide +kernel)
theorem checked2048 : Checked row 2048 :=
  grow (n:=256) checked1792 (by decide +kernel)
theorem checked2304 : Checked row 2304 :=
  grow (n:=256) checked2048 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock03 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked2560 : Checked row 2560 :=
  grow (n:=256) checked2304 (by decide +kernel)
theorem checked2816 : Checked row 2816 :=
  grow (n:=256) checked2560 (by decide +kernel)
theorem checked3072 : Checked row 3072 :=
  grow (n:=256) checked2816 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock04 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked3328 : Checked row 3328 :=
  grow (n:=256) checked3072 (by decide +kernel)
theorem checked3584 : Checked row 3584 :=
  grow (n:=256) checked3328 (by decide +kernel)
theorem checked3840 : Checked row 3840 :=
  grow (n:=256) checked3584 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock05 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked4096 : Checked row 4096 :=
  grow (n:=256) checked3840 (by decide +kernel)
theorem checked4352 : Checked row 4352 :=
  grow (n:=256) checked4096 (by decide +kernel)
theorem checked4608 : Checked row 4608 :=
  grow (n:=256) checked4352 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock06 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked4864 : Checked row 4864 :=
  grow (n:=256) checked4608 (by decide +kernel)
theorem checked5120 : Checked row 5120 :=
  grow (n:=256) checked4864 (by decide +kernel)
theorem checked5376 : Checked row 5376 :=
  grow (n:=256) checked5120 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock07 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked5632 : Checked row 5632 :=
  grow (n:=256) checked5376 (by decide +kernel)
theorem checked5888 : Checked row 5888 :=
  grow (n:=256) checked5632 (by decide +kernel)
theorem checked6144 : Checked row 6144 :=
  grow (n:=256) checked5888 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock08 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked6400 : Checked row 6400 :=
  grow (n:=256) checked6144 (by decide +kernel)
theorem checked6656 : Checked row 6656 :=
  grow (n:=256) checked6400 (by decide +kernel)
theorem checked6912 : Checked row 6912 :=
  grow (n:=256) checked6656 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock09 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked7168 : Checked row 7168 :=
  grow (n:=256) checked6912 (by decide +kernel)
theorem checked7424 : Checked row 7424 :=
  grow (n:=256) checked7168 (by decide +kernel)
theorem checked7680 : Checked row 7680 :=
  grow (n:=256) checked7424 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock10 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked7936 : Checked row 7936 :=
  grow (n:=256) checked7680 (by decide +kernel)
theorem checked8192 : Checked row 8192 :=
  grow (n:=256) checked7936 (by decide +kernel)
theorem checked8448 : Checked row 8448 :=
  grow (n:=256) checked8192 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock11 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked8704 : Checked row 8704 :=
  grow (n:=256) checked8448 (by decide +kernel)
theorem checked8960 : Checked row 8960 :=
  grow (n:=256) checked8704 (by decide +kernel)
theorem checked9216 : Checked row 9216 :=
  grow (n:=256) checked8960 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock12 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked9472 : Checked row 9472 :=
  grow (n:=256) checked9216 (by decide +kernel)
theorem checked9728 : Checked row 9728 :=
  grow (n:=256) checked9472 (by decide +kernel)
theorem checked9984 : Checked row 9984 :=
  grow (n:=256) checked9728 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock13 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked10240 : Checked row 10240 :=
  grow (n:=256) checked9984 (by decide +kernel)
theorem checked10496 : Checked row 10496 :=
  grow (n:=256) checked10240 (by decide +kernel)
theorem checked10752 : Checked row 10752 :=
  grow (n:=256) checked10496 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock14 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked11008 : Checked row 11008 :=
  grow (n:=256) checked10752 (by decide +kernel)
theorem checked11264 : Checked row 11264 :=
  grow (n:=256) checked11008 (by decide +kernel)
theorem checked11520 : Checked row 11520 :=
  grow (n:=256) checked11264 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingHardBlock15 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked11776 : Checked row 11776 :=
  grow (n:=256) checked11520 (by decide +kernel)
theorem checked11963 : Checked row 11963 :=
  grow (n:=187) checked11776 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard
end

/- Source module: V14SavingMills -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central Geo

def integralMoment (p : Parameters) : ℕ → ℝ → ℝ
  | 0 => Geo.tail p
  | 1 => fun x => 25*dens p x-x*Geo.tail p x
  | n+2 => fun x => 25*((n:ℝ)+1)*integralMoment p n x-x*integralMoment p (n+1) x

theorem moment_step (p : Parameters) (n : ℕ) :
    integralMoment p (n+2) =
    fun x => 25*((n:ℝ)+1)*integralMoment p n x-x*integralMoment p (n+1) x := by
  rw [integralMoment]

theorem derivative_moment (hp : p.σ=5) (n : ℕ) (x : ℝ) :
    HasDerivAt (integralMoment p (n+1)) (-((n:ℝ)+1)*integralMoment p n x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change HasDerivAt (integralMoment p 1) _ _
    rw [integralMoment,integralMoment]
    convert ((dens_diff hp x).const_mul 25).fun_sub ((hasDerivAt_id' x).fun_mul (tail_diff hp x)) using 1
    norm_num
    ring
  | one =>
    have hd := ((dens_diff hp x).const_mul 25).fun_sub ((hasDerivAt_id' x).fun_mul (tail_diff hp x))
    rw [moment_step p 0]
    convert ((tail_diff hp x).const_mul (25*((0:ℕ):ℝ)+25)).fun_sub ((hasDerivAt_id' x).fun_mul hd) using 1
    all_goals simp only [integralMoment,Nat.cast_zero,Nat.cast_one]
    all_goals ring
  | more n ih ik =>
    rw [show n+2+1=n+1+2 by omega,moment_step p (n+1)]
    convert (ih.const_mul (25*(((n+1:ℕ):ℝ)+1))).fun_sub ((hasDerivAt_id' x).fun_mul ik) using 1
    rw [moment_step p n]
    push_cast
    ring

theorem density_decay (hp : p.σ=5) (i : ℕ) :
    Tendsto (fun x => x^i*dens p x) atTop (𝓝 0) := by
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).const_mul (unitFactor/5)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx i) (gaussianPDFReal_nonneg ..)
  filter_upwards [eventually_ge_atTop (50:ℝ)] with x hx
  have h₀ : 0 ≤ x := by linarith
  rw [dens_exp hp,←mul_assoc,mul_comm (x^i),mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h₀ i))
    (div_nonneg norm_pos.le (by norm_num))
  rw [Real.exp_le_exp]
  nlinarith

theorem moment_decay (hp : p.σ=5) (n : ℕ) : ∀ i : ℕ,
    Tendsto (fun x => x^i*integralMoment p n x) atTop (𝓝 0) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    have hh := (density_decay hp i).const_mul 25
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [integralMoment]
      exact mul_nonneg (pow_nonneg hx i) (tpos p x).le
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [integralMoment,mul_left_comm (25:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
    exact (le_mul_of_one_le_left (tpos p x).le hx).trans (strict_revenue hp x).le
  | one =>
    intro i
    have hh := (density_decay hp i).const_mul 25
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [integralMoment]
      exact mul_nonneg (pow_nonneg hx i) (sub_nonneg.mpr (strict_revenue hp x).le)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [integralMoment,mul_left_comm (25:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hx (tpos p x).le)) (pow_nonneg hx _)
  | more n ih ik =>
    intro i
    have hh := ((ih i).const_mul (25*((n:ℝ)+1))).sub (ik (i+1))
    rw [mul_zero,sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    rw [moment_step p n,pow_succ]
    ring

theorem positive_moment (hp : p.σ=5) (n : ℕ) : ∀ x : ℝ, 0 ≤ integralMoment p n x := by
  induction n with
  | zero => intro x;rw [integralMoment];exact (tpos p x).le
  | succ n ih =>
    have hm : Antitone (integralMoment p (n+1)) := by
      apply antitone_of_deriv_nonpos (fun x => (derivative_moment hp n x).differentiableAt)
      intro x
      rw [(derivative_moment hp n x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (ih x)
    intro x
    have hl := moment_decay hp (n+1) 0
    simp only [pow_zero,one_mul] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop x] with y hy using hm hy

end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingMillsExact -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central

def coef (x n : ℕ) : ℕ × ℕ := (convertPair x n).1

theorem coef_step (x n : ℕ) :
    coef x (n+2) = pairStep x n (coef x n) (coef x (n+1)) := by
  unfold coef
  rw [convertPair,convertPair]

theorem coef_identity (p : Parameters) (x n : ℕ) (hx : a=(x:ℝ)/2000) :
    (-2000:ℝ)^n*integralMoment p n a =
    ((coef x n).1:ℝ)*Geo.tail p a-25*((coef x n).2:ℝ)*dens p a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [integralMoment,coef,convertPair]
  | one => simp only [integralMoment,coef,convertPair,hx];push_cast;ring
  | more n ih ik =>
    rw [coef_step,moment_step]
    simp only [pairStep,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have hm : (x:ℝ)=2000*a := by linarith only [hx]
    calc
      _ = x*((-2000:ℝ)^(n+1)*integralMoment p (n+1) a)+
          100000000*((n:ℝ)+1)*((-2000:ℝ)^n*integralMoment p n a) := by
        rw [hm]
        ring
      _ = _ := by rw [ih,ik];ring

theorem mean_numeric (hp : p.σ=5) (j : ℕ) (hj : j < 272) :
    let x := ((16400+50*j:ℕ):ℝ)/2000
    asDyadic (mmean j) ≤ 25*dens p x/Geo.tail p x-x := by
  let X := 16400+50*j
  let x : ℝ := (X:ℝ)/2000
  let A₁ := (coef X 71).1
  let B₁ := (coef X 71).2
  have h := all_means ⟨j,hj⟩
  change 0 < B₁ ∧ (X*scale+2000*mmean j)*B₁ ≤ 2000*scale*A₁ at h
  have h₁ : 0 < (B₁:ℝ) := by exact_mod_cast h.1
  have h₂ : ((X:ℝ)*scale+2000*(mmean j:ℝ))*B₁ ≤ 2000*(scale:ℝ)*A₁ := by exact_mod_cast h.2
  have ht : (asDyadic (mmean j)+x)*B₁ ≤ (A₁:ℝ) := by
    clear h h₁
    clear_value A₁ B₁
    unfold x asDyadic
    clear_value X
    generalize mmean j = M at h₂ ⊢
    norm_num [scale] at h₂ ⊢
    linarith only [h₂]
  have he : (-2000:ℝ)^71*integralMoment p 71 x =
      (A₁:ℝ)*Geo.tail p x-25*(B₁:ℝ)*dens p x := coef_identity p X 71 rfl
  have hn := mul_nonpos_of_nonpos_of_nonneg (show (-2000:ℝ)^71 ≤ 0 by norm_num)
    (positive_moment hp 71 x)
  rw [he] at hn
  change asDyadic (mmean j) ≤ 25*dens p x/Geo.tail p x-x
  rw [le_sub_iff_add_le,le_div_iff₀ (Geo.tpos p _)]
  apply le_of_mul_le_mul_right _ h₁
  linarith only [hn,mul_le_mul_of_nonneg_right ht (Geo.tpos p x).le]

theorem means_proven (hp : p.σ=5) (n : ℕ) (hn : n < 11963) : MeanCap p n := by
  have hm := (checked11963 n hn).1
  let u := row n
  change Good u at hm
  obtain ⟨_,_,_,_,_,_,_,_,h₁,_,h₂,h₃,_⟩ := hm
  let j := (R u-16150)/50
  have ht : 16400+50*j = R u+250 := by unfold j;omega
  have he : right n = ((16400+50*j:ℕ):ℝ)/2000 := by
    rw [ht,Nat.cast_add,Nat.cast_ofNat]
    rfl
  unfold MeanCap
  rw [he]
  exact mean_numeric hp j (by unfold j;omega)

end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingOuterMills -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def pt (n : ℕ) := (n:ℝ)/1000
variable {i j : ℕ}

theorem coeff_pos (hi : 0 < i) (j : ℕ) :
    0 < (coeff i j).1 ∧ 0 < (coeff i (j+1)).2 := by
  change 0 < (Saving.Hard.Price.coef (2*i) j).1 ∧ 0 < (Saving.Hard.Price.coef (2*i) (j+1)).2
  induction j with
  | zero => exact ⟨Nat.zero_lt_one,show 0 < 2000 from by decide⟩
  | succ j ih =>
    rw [coef_step]
    refine ⟨?_,Nat.add_pos_left (Nat.mul_pos (by omega) ih.2) _⟩
    cases j with
    | zero => exact show 0 < 2*i from by omega
    | succ j =>
      rw [coef_step]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ih.1) _

def rate (p : Parameters) (r : ℝ) := 25*dens p r / tail p r

def mass (p : Parameters) (r : ℝ) := tail p r / dens p r

theorem density_pos (p : Parameters) (r : ℝ) : 0 < dens p r := by
  apply gaussianPDFReal_pos
  exact p.Vpos

theorem positive_rate (p : Parameters) (r : ℝ) : 0 < rate p r :=
  div_pos (mul_pos (by norm_num) (density_pos p r)) (tpos p r)

theorem positive_mass (p : Parameters) (r : ℝ) : 0 < mass p r :=
  div_pos (tpos p r) (density_pos p r)

theorem coeff_at (p : Parameters) (i j : ℕ) :
    (-2000:ℝ)^j*integralMoment p j (pt i) =
    ((coeff i j).1:ℝ)*tail p (pt i) - 25*((coeff i j).2:ℝ)*dens p (pt i) :=
  coef_identity p (2*i) j (by simp only [pt,Nat.cast_mul,Nat.cast_ofNat];ring)

theorem bound_odd (hp : p.σ=5) (i : ℕ) :
    ((coeff i 71).1:ℝ)*tail p (pt i) ≤ 25*((coeff i 71).2:ℝ)*dens p (pt i) := by
  apply sub_nonpos.mp
  rw [←coeff_at]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (positive_moment hp ..)

theorem low_rate (hp : p.σ=5) (hi : 0 < i) :
    (loH i).val ≤ rate p (pt i) := by
  rw [loH,val_frac _ (coeff_pos hi 70).2,rate,div_le_div_iff₀
    (by exact_mod_cast (coeff_pos hi 70).2) (tpos p _)]
  linarith only [bound_odd hp i]

theorem high_mass (hp : p.σ=5) (hi : 0 < i) :
    mass p (pt i) ≤ (hiM i).val := by
  rw [hiM,val_frac _ (coeff_pos hi 71).1,mass,div_le_div_iff₀
    (density_pos p _) (by exact_mod_cast (coeff_pos hi 71).1),Nat.cast_mul,Nat.cast_ofNat]
  linarith only [bound_odd hp i]

theorem high_rate (hp : p.σ=5) (hi : 0 < i) :
    rate p (pt i) ≤ (hiH i).val := by
  rw [hiH,val_frac _ (coeff_pos hi 69).2,rate,div_le_div_iff₀
    (tpos p _) (by exact_mod_cast (coeff_pos hi 69).2)]
  have hh := mul_nonneg (by norm_num : (0:ℝ) ≤ (-2000)^70)
    (positive_moment hp 70 (pt i))
  rw [coeff_at] at hh
  linarith only [hh]

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTilt -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {c L : ℝ}

theorem tilt_order (hp : p.σ=5) (ha : a ≤ 20) (hc : 0 ≤ c) (hx : x ≤ a) :
    (a-x-c)*dens p x ≤ (a-x-c)*exp (0.8*(a-x))*(dens p (a-c)/exp (0.8*c)) := by
  have ht : dens p x = dens p (a-c)*exp (((a-c)^2-x^2)/50) := by
    rw [dens_exp hp,dens_exp hp,mul_assoc,←exp_add]
    ring_nf
  rw [ht,show (a-x-c)*exp (0.8*(a-x))*(dens p (a-c)/exp (0.8*c)) =
      (a-x-c)*(dens p (a-c)*exp (0.8*(a-x)-0.8*c)) by rw [exp_sub];ring]
  rcases le_total 0 (a-x-c) with h|h
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (Calc.density_pos p _).le) h
    linarith only [mul_nonneg h (by linarith only [hc,ha,hx] : 0 ≤ 40-a+c-x)]
  refine mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (Calc.density_pos p _).le) h
  linarith only [mul_nonpos_of_nonpos_of_nonneg h
    (by linarith only [hc,ha,hx] : 0 ≤ 40-a+c-x)]

def tiltPrimitive (a c x : ℝ) :=
  1.25*(c+1.25-a+x)*exp (0.8*(a-x))

theorem tilt_deriv (a c x : ℝ) : HasDerivAt (tiltPrimitive a c)
    ((a-x-c)*exp (0.8*(a-x))) x := by
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).const_add (c+1.25-a)).const_mul 1.25).mul
    (((hasDerivAt_id' x).const_sub a).const_mul 0.8).exp)) (Eq.symm ?_)
  ring

theorem tilt_integral (a c : ℝ) (hl : 0 ≤ L) :
    (∫ x in Ioc (a-L) a, (a-x-c)*exp (0.8*(a-x))) =
    1.25*((c+1.25)-(c+1.25-L)*exp (0.8*L)) := by
  rw [←intervalIntegral.integral_of_le (sub_le_self a hl),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=tiltPrimitive a c)
      (fun x _ => tilt_deriv a c x) ((by fun_prop : Continuous
      (fun x => (a-x-c)*exp (0.8*(a-x)))).intervalIntegrable _ _)]
  unfold tiltPrimitive
  rw [sub_self,mul_zero,exp_zero,sub_sub_cancel]
  ring

theorem tilt_mean (hp : p.σ=5) (ha : a ≤ 20) (hc : 0 ≤ c) (hl : 0 ≤ L)
    (he : c+1.25 ≤ (c+1.25-L)*exp (0.8*L)) :
    (∫ x in Ioc (a-L) a, (a-x-c)*dens p x) ≤ 0 := by
  let M := dens p (a-c)/exp (0.8*c)
  have hm : 0 < M := div_pos (Calc.density_pos p _) (exp_pos _)
  have h₁ : Continuous (fun x => (a-x-c)*dens p x) := by
    unfold dens gaussianPDFReal;fun_prop
  have h₂ : Continuous (fun x => (a-x-c)*exp (0.8*(a-x))*M) := by fun_prop
  apply (setIntegral_mono_on (h₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (h₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun x hx => tilt_order hp ha hc hx.2)).trans
  rw [integral_mul_const,tilt_integral a c hl]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr he)) hm.le


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTiltPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

variable {c L β : ℝ}

def WeightBand (a L β : ℝ) : Prop :=
  ((a < 20) ∧ ((L=1.9 ∧ β=0.125) ∨ (L=2.7 ∧ β=0.175) ∨ (L=3.65 ∧ β=0.25))) ∨
  (20 ≤ a ∧ a < 25 ∧ L=1.9 ∧ β=0.15) ∨ (25 ≤ a ∧ L=2.5 ∧ β=0.20)

theorem tilt_test (hl : 0 ≤ L) (h₀ : 0 ≤ c+1.25-L)
    (h₁ : c+1.25 ≤ (c+1.25-L)*(1+0.8*L/32)^32) :
    c+1.25 ≤ (c+1.25-L)*exp (0.8*L) := by
  have he : (1+0.8*L/32)^32 ≤ exp (0.8*L/32)^32 :=
    pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  rw [← exp_nat_mul,show ((32:ℕ):ℝ)*(0.8*L/32)=0.8*L by norm_num; ring] at he
  exact h₁.trans (mul_le_mul_of_nonneg_left he h₀)

theorem band_data (hw : WeightBand a L β) :
    0 < L ∧ 0 < β ∧ 0 < boundSlope a ∧
      ((a ≤ 20 ∧ β/boundSlope a+1.25 ≤
        (β/boundSlope a+1.25-L)*exp (0.8*L)) ∨ boundSlope a*L ≤ β) := by
  rcases hw with ⟨ha,h⟩|⟨ha,_,rfl,rfl⟩|⟨ha,rfl,rfl⟩
  · rw [boundSlope,if_pos ha]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by norm_num,Or.inl ⟨ha.le,?_⟩⟩ <;>
        apply tilt_test <;> norm_num
  · rw [boundSlope,if_neg (not_lt.mpr ha)]
    exact ⟨by norm_num,by norm_num,by norm_num,Or.inr (by norm_num)⟩
  rw [boundSlope,if_neg (by linarith)]
  exact ⟨by norm_num,by norm_num,by norm_num,Or.inr (by norm_num)⟩

theorem band_integral (hp : p.σ=5) (hw : WeightBand a L β) :
    (∫ x in Ioc (a-L) a, (a-x-β/boundSlope a) ∂p.source) ≤ 0 := by
  obtain ⟨hl,hb,hs,hc⟩ := band_data hw
  rcases hc with ⟨ha,he⟩|hu
  · apply le_trans _ (tilt_mean hp ha (div_pos hb hs).le hl.le he)
    apply le_of_eq
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,
      source,integral_gaussianReal_eq_integral_smul p.Vpos]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioc (a-L) a <;> simp [hx,dens,mul_comm]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hh : L ≤ β/boundSlope a := (le_div_iff₀ hs).mpr (by linarith only [hu])
  change a-x-β/boundSlope a ≤ 0
  linarith only [hx.1,hh]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end
