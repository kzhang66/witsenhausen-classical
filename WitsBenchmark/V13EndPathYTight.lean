/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.TblMesh_T_M

public import WitsBenchmark.PracRuleConstant

public import WitsBenchmark.V13EndPathYWeighted

/- Source module: V13EndNodeRoundTerms_M -/
@[expose] public section

/-! ### V13EndNodeRoundTerms -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def units : ℝ := 2^184
theorem units_pos : 0 < units := by unfold units;positivity

def botTerm (x : ℝ) : ℕ → ℝ
  | 0 => units
  | k+1 => ⌊botTerm x k * x / ((k:ℝ)+1)⌋

def topTerm (x : ℝ) : ℕ → ℝ
  | 0 => units
  | k+1 => ⌈topTerm x k * x / ((k:ℝ)+1)⌉

theorem term_borders {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    botTerm x n ≤ units * (x^n / (n.factorial:ℝ)) ∧
    units * (x^n / (n.factorial:ℝ)) ≤ topTerm x n := by
  induction n with
  | zero => simp [botTerm,topTerm]
  | succ k ih =>
    have hp : 0 < (k:ℝ)+1 := by positivity
    have he : units * (x^(k+1)/((k+1).factorial:ℝ)) =
        units * (x^k/(k.factorial:ℝ)) * x / ((k:ℝ)+1) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_eq_mul_inv _ (((k:ℝ)+1)*_),mul_inv]
      ring
    rw [botTerm,topTerm,he]
    exact ⟨(Int.floor_le _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih.1 hx) hp.le),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.2 hx) hp.le).trans
        (Int.le_ceil _)⟩

def termLo (x : ℝ) (k : ℕ) := if Even k then botTerm x k else -topTerm x k
def termHi (x : ℝ) (k : ℕ) := if Even k then topTerm x k else -botTerm x k
def lowSum (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, termLo x k
def highSum (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, termHi x k

theorem signed_term {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    termLo x k ≤ units * ((-x)^k/(k.factorial:ℝ)) ∧
    units * ((-x)^k/(k.factorial:ℝ)) ≤ termHi x k := by
  obtain ⟨h₁,h₂⟩ := term_borders hx k
  by_cases h : Even k
  · rw [termLo,termHi,if_pos h,if_pos h,h.neg_pow]
    exact ⟨h₁,h₂⟩
  · rw [termLo,termHi,if_neg h,if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow,neg_div,mul_neg]
    exact ⟨neg_le_neg h₂,neg_le_neg h₁⟩

theorem low_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : Even n) :
    lowSum n x ≤ units * Real.exp (-x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (odd_lower n hn hx) units_pos.le)
  rw [polynomial,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (signed_term hx k).1

theorem high_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : Odd n) :
    units * Real.exp (-x) ≤ highSum n x := by
  refine (mul_le_mul_of_nonneg_left (even_upper n hn hx) units_pos.le).trans ?_
  rw [polynomial,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (signed_term hx k).2

theorem priced_exp {x : ℝ} (hx : 0 ≤ x) :
    lowSum 16 x ≤ units * Real.exp (-x) ∧
    lowSum 1490 x ≤ units * Real.exp (-x) ∧
    units * Real.exp (-x) ≤ highSum 1489 x :=
  ⟨low_exp hx (by decide),low_exp hx (by decide),high_exp hx (by decide)⟩

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V14OuterIntegralPrimitive -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13
namespace Rows
def sourceShape (x : ℝ) := Real.exp (-(x^2/50))
def Harea (x : ℝ) := ∫ y in (0:ℝ)..x, sourceShape y
def termG (x : ℝ) (k : ℕ) :=
  x^(2*k+1) / ((2*(k:ℝ)+1)*50^k*(k.factorial:ℝ))
def areaPoly (x : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k*termG x k

theorem area_integrand (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => Discrete.polynomial n (y^2/50)) volume 0 x := by
  exact Continuous.intervalIntegrable (by unfold Discrete.polynomial;fun_prop) _ _

theorem area_identity (n : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..x, Discrete.polynomial n (y^2/50)) = areaPoly x n := by
  unfold Discrete.polynomial areaPoly
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have he (y : ℝ) : (-(y^2/50))^k/(k.factorial:ℝ) =
        ((-1:ℝ)^k/(50^k*(k.factorial:ℝ)))*y^(2*k) := by
      rw [←neg_one_mul (y^2/50),mul_pow,div_pow,pow_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    unfold termG
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem area_sandwich {x : ℝ} (hx : 0 ≤ x) :
    areaPoly x 220 ≤ Harea x ∧ Harea x ≤ areaPoly x 221 := by
  have hi : IntervalIntegrable sourceShape volume 0 x :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  rw [←area_identity,←area_identity]
  exact ⟨intervalIntegral.integral_mono_on hx (area_integrand _ _) hi
    (fun _ _ => Discrete.odd_lower 220 (by decide) (by positivity)),
    intervalIntegral.integral_mono_on hx hi (area_integrand _ _)
    (fun _ _ => Discrete.even_upper 221 (by decide) (by positivity))⟩

theorem area_reflect (x : ℝ) : Harea (-x) = -Harea x := by
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=x) sourceShape
  rw [neg_zero] at he
  simp only [show ∀ y, sourceShape (-y) = sourceShape y by intro y;unfold sourceShape;rw [neg_sq]] at he
  unfold Harea
  rw [he,intervalIntegral.integral_symm (a:=(-x)) (b:=0)]

theorem area_mono : Monotone Harea := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  intro x y hxy
  unfold Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy
    (fun x _ => (Real.exp_pos _).le))


end Rows

end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V13EndNodeNormal_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open TableBound
def cMin : ℝ := 9782036252449034628494333247067728762765872484915947270
def cMax : ℝ := 9782036252449034628494333247067728762765872484915947271

theorem normal_units : cMin ≤ units*unitFactor ∧ units*unitFactor ≤ cMax := by
  obtain ⟨h₁,h₂⟩ := Reference.Rule.normal_226
  norm_num [Reference.Rule.S,Reference.Rule.C] at h₁ h₂
  unfold cMin cMax units
  constructor <;> linarith only [h₁,h₂]

def mixFloor (x z : ℝ) : ℝ := ⌊max 0 z*x*cMin/units⌋
def mixCeil (x z : ℝ) : ℝ := ⌈z*x*cMax/units⌉

theorem scale_interval {l r x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hl : l ≤ units*z) (hr : units*z ≤ r) :
    mixFloor x l ≤ units * (x*unitFactor*z) ∧
    units * (x*unitFactor*z) ≤ mixCeil x r := by
  have hu := units_pos
  have hn := norm_pos
  have hb : 0 ≤ cMin := by unfold cMin;positivity
  have he : units * (x*unitFactor*z) = units*z*x*(units*unitFactor)/units := by
    field_simp
  rw [he]
  constructor
  · apply (Int.floor_le _).trans
    apply div_le_div_of_nonneg_right _ hu.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right (max_le (by positivity) hl) hx)
      normal_units.1 hb (by positivity)
  · refine le_trans ?_ (Int.le_ceil _)
    apply div_le_div_of_nonneg_right _ hu.le
    have hr' : 0 ≤ r := (mul_nonneg hu.le hz).trans hr
    exact mul_le_mul (mul_le_mul_of_nonneg_right hr hx) normal_units.2
      (by positivity) (by positivity)

end Wits.Gaussian.V13.Discrete
end
end

/- Source module: V13EndPathYWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option maxRecDepth 65000
set_option maxHeartbeats 75000000
set_option Elab.async false

def lambdaN : Fin 11 → ℕ := ![
  28505527094004484,
  12414991721874954240,
  992002551847235092480,
  19817163761745666244608,
  126540696249527896637440,
  306357816874457649643520,
  126540696249526168584192,
  19817163761744978378752,
  992002551847168507904,
  12414991721873547264,
  28505527093999288]
def lambdaUnit : ℕ := 2^80
def lam (k : Fin 11) := (lambdaN k:ℝ)/lambdaUnit
def normalN : ℕ := 9782036252449034628494333247067728762765872484915947270
def normalScale : ℕ := 2^184
def eTop (k : Fin 11) := (cutZ (freeIndex k)).natAbs^2
def eBot := 50*arcScale^2
def eRange (k : Fin 11) := twoSided (eTop k) eBot 80
def massBot := 5*normalScale*acc
def centralMin (k : Fin 11) := normalN*(eRange k).1
def centralMax (k : Fin 11) := (normalN+1)*(eRange k).2
def tightBase : ℕ := 10^14

theorem check_weights : ∀ k : Fin 11,
    3*lambdaUnit^2 < 10^16*lambdaN k^2 ∧ eTop k < denominator eBot ∧
    (tightBase-1)*massBot*lambdaN k^2 ≤ tightBase*centralMin k*lambdaUnit^2 ∧
    tightBase*centralMax k*lambdaUnit^2 ≤ (tightBase+1)*massBot*lambdaN k^2 := by
  decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYCentre_M -/
@[expose] public section

/-! ### V13EndPathYCentre -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem normal_bracket :
    (normalN:ℝ)/normalScale ≤ unitFactor ∧ unitFactor ≤ ((normalN:ℝ)+1)/normalScale := by
  have hp : (0:ℝ) < normalScale := by norm_num [normalScale]
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  obtain ⟨hl,hu⟩ := Discrete.normal_units
  norm_num [Discrete.cMin,Discrete.cMax,Discrete.units,normalN,normalScale] at *
  constructor <;> linarith only [hl,hu]

theorem central_exponent (k : Fin 11) :
    ((eRange k).1:ℝ)/acc ≤ sourceShape (cutRef (freeIndex k)) ∧
      sourceShape (cutRef (freeIndex k)) ≤ ((eRange k).2:ℝ)/acc := by
  have he := exp_two_sided (check_weights k).2.1 80
  have ha : (2:ℝ)^80*(-((eTop k:ℝ)/denominator eBot)) = -(cutRef (freeIndex k)^2/50) := by
    unfold denominator eBot eTop cutRef
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    have hs := arith_scale
    field_simp
    ring
  rw [ha] at he
  exact he

theorem central_density (k : Fin 11) :
    (centralMin k:ℝ)/massBot ≤ sourcePdf (cutRef (freeIndex k)) ∧
    sourcePdf (cutRef (freeIndex k)) ≤ (centralMax k:ℝ)/massBot := by
  obtain ⟨hl,hu⟩ := normal_bracket
  obtain ⟨he,hf⟩ := central_exponent k
  have hn := norm_pos
  have ha := acc_real
  have hs : (0:ℝ) < normalScale := by norm_num [normalScale]
  have hm : 0 ≤ sourceShape (cutRef (freeIndex k)) := (Real.exp_pos _).le
  unfold sourcePdf
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_right hl
      (by norm_num : (0:ℝ)≤5)) he (by positivity) (by positivity))
    unfold centralMin massBot
    push_cast
    norm_num [normalScale,acc]
    ring
  · refine (mul_le_mul (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ)≤5))
      hf hm (by positivity)).trans_eq ?_
    unfold centralMax massBot
    push_cast
    norm_num [normalScale,acc]
    ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYFrobFile -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
def qInt (i : Fin 13) (k : Fin 11) := (atIndex (liftRows i) k.val).natAbs
def qScale : ℕ := 10^10
def qEntryN (i : Fin 13) (k : Fin 11) :=
  EqualMix.up (4*hiN i*qInt i k^2*lambdaUnit^2*qScale)
    (50*unitsH*liftScale^2*lambdaN k^2)
def qRowN (i : Fin 13) := ∑ k, qEntryN i k

theorem check_frob : 100*(∑ i, qRowN i) < 624*qScale := by decide +kernel

theorem check_map : ∀ k : Fin 11, (freeIndex k).val ≠ 0 ∧
    (freeIndex k).val ≠ 7 ∧ (freeIndex k).val ≠ 13 := by decide +kernel

theorem check_differences : ∀ i j : Fin 13, ∀ k : Fin 11,
    (atIndex (liftRows i) k.val-atIndex (liftRows j) k.val).natAbs*lambdaUnit <
      (133*10^6)*liftScale*lambdaN k := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathYReduced -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def partialExp (x : ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ)
def localExp (z : ℝ) := -(z^2)/4096
theorem narrow_exp {z : ℝ} (hz : |z| ≤ 34) : |localExp z| < 0.284 := by
  rw [localExp,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<4096)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at he
  linarith only [he]

theorem factorial_allowance :
    Real.exp 0.284 * 0.284^18 / (Nat.factorial 18:ℝ) < 1/10^23 := by
  have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (0.284:ℝ)) (by norm_num)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)).trans_lt ?_
  norm_num [Nat.factorial]

theorem kernel_series {z : ℝ} (hz : |z| ≤ 34) :
    |Real.exp (localExp z) - partialExp (localExp z) 18| ≤
      Real.exp 0.284 * 0.284^18 / (Nat.factorial 18:ℝ) := by
  have hh := narrow_exp hz
  refine (Real.exp_bound (hh.le.trans (by norm_num)) (by decide : 0 < 18)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh.le 18) (by positivity)).trans ?_
  norm_num [Nat.factorial]
  linarith only [Real.add_one_le_exp 0.284]

set_option exponentiation.threshold 1000 in
theorem series_430 {x : ℝ} (hx : x ∈ Icc (-100:ℝ) 0) :
    |x/1024| < 0.098 ∧ |Real.exp (x/1024) - partialExp (x/1024) 83| < 1/2^430 := by
  have hh : |x/1024| < 0.098 := by
    rw [abs_lt];constructor <;> linarith [hx.1,hx.2]
  refine ⟨hh,(Real.exp_bound (hh.le.trans (by norm_num)) (by decide : 0 < 83)).trans_lt ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh.le 83) (by positivity)).trans_lt ?_
  norm_num [Nat.factorial]

theorem normal_hull :
    0.3989422804014326 < unitFactor ∧ unitFactor < 0.3989422804014328 := by
  obtain ⟨hl,hu⟩ := normal_bracket
  exact ⟨lt_of_lt_of_le (by norm_num [normalN,normalScale]) hl,
    lt_of_le_of_lt hu (by norm_num [normalN,normalScale])⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathYTight -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem lam_floor (k : Fin 11) : 3/10^16 < lam k^2 := by
  have he : 3*(lambdaUnit:ℝ)^2 < 10^16*(lambdaN k:ℝ)^2 := by exact_mod_cast (check_weights k).1
  rw [lam,div_pow,div_lt_div_iff₀ (by norm_num) (by norm_num [lambdaUnit])]
  linarith only [he]

theorem lam_pos (k : Fin 11) : 0 < lam k := by
  have hh : 0 ≤ lam k := by unfold lam; positivity
  nlinarith [lam_floor k]

theorem lam_center (k : Fin 11) :
    (1-1/10^14)*lam k^2 ≤ sourcePdf (cutRef (freeIndex k)) ∧
      sourcePdf (cutRef (freeIndex k)) ≤ (1+1/10^14)*lam k^2 := by
  have hl : (((tightBase-1:ℕ):ℝ))*massBot*(lambdaN k:ℝ)^2 ≤
      (tightBase:ℝ)*centralMin k*(lambdaUnit:ℝ)^2 := by exact_mod_cast (check_weights k).2.2.1
  have hu : (tightBase:ℝ)*centralMax k*(lambdaUnit:ℝ)^2 ≤
      ((tightBase:ℝ)+1)*massBot*(lambdaN k:ℝ)^2 := by exact_mod_cast (check_weights k).2.2.2
  norm_num only [tightBase,Nat.cast_pow,Nat.cast_ofNat,show (10:ℕ)^14-1 = 99999999999999 by decide] at hl hu
  have hd : 0 < (massBot:ℝ) := by norm_num [massBot,normalScale,acc]
  have ha : 0 < (lambdaUnit:ℝ)^2 := by norm_num [lambdaUnit]
  obtain ⟨he,hf⟩ := central_density k
  constructor
  · refine le_trans ?_ he
    rw [lam,div_pow,←mul_div_assoc,div_le_div_iff₀ ha hd]
    linarith only [hl]
  · refine hf.trans ?_
    rw [lam,div_pow,←mul_div_assoc,div_le_div_iff₀ hd ha]
    linarith only [hu]

theorem lam_checked (k : Fin 11) :
    |lam k^2-sourcePdf (cutRef (freeIndex k))| < sourcePdf (cutRef (freeIndex k))/10^13 := by
  obtain ⟨hl,hu⟩ := lam_center k
  rw [abs_lt]
  constructor <;> linarith only [hl,hu,sourcePdf_pos (cutRef (freeIndex k))]

end Wits.Gaussian.V13.FixedPath
end
end
