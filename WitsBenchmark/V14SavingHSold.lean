/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingPureGauss7
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14SavingPureDots

public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage
public import WitsBenchmark.V14SavingScoreDef
public import WitsBenchmark.V14SavingCaps
public import WitsBenchmark.V14SavingRateProof
public import WitsBenchmark.V14SavingPurePolyData
public import WitsBenchmark.V14SavingPureCheck15
public import Wits.Benchmark
public import Wits.BoxMoment
public import Wits.Suffix
public import Wits.TraceCheck


public import WitsBenchmark.V14GeoArithmetic_M
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.TracePosterior
public import Wits.V11SwapAverage

public import Wits.BoxMoment
public import WitsBenchmark.V14SavingACoeff
public import WitsBenchmark.V14SavingKnot
public import WitsBenchmark.V14SavingFirstGrid

public import WitsBenchmark.V14SavingHShare


public import WitsBenchmark.V14SavingTaxDef

/- Source module: V14SavingGaussianRange -/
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
namespace Acc

theorem probed {i : ℕ} (hi : 160 ≤ i) (ht : i ≤ 615) : cdfOK i := by
  have hh : ∃ j < 8, 160+57*j ≤ i ∧ i < 160+57*j+57 :=
    ⟨(i-160)/57,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hl,hu⟩ := hh
  have hs : inspectAll (fun t => decide (cdfOK (160+57*j+t))) 57 = true := by
    interval_cases j
    · exact gRange0
    · exact gRange1
    · exact gRange2
    · exact gRange3
    · exact gRange4
    · exact gRange5
    · exact gRange6
    · exact gRange7
  have hw := inspect_spec _ hs (show i-(160+57*j)<57 by omega)
  rw [Nat.add_sub_of_le hl] at hw
  exact of_decide_eq_true hw

open Central
theorem all_profiles (hp : p.σ=5) (i : ℕ) (hi : 160 ≤ i) (ht : i ≤ 615) :
    (readQ (fLow i) ≤ dens p (location i) ∧ dens p (location i) ≤ readQ (fHigh i)) ∧
    (readQ (qLow i) ≤ Geo.tail p (location i) ∧ Geo.tail p (location i) ≤ readQ (qHigh i)) :=
  ⟨pdf_true hp ht (probed hi ht),tail_true hp ht (probed hi ht)⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingExactPoint -/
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
namespace Acc

open Central

theorem left_bound {i : ℕ} (hp : p.σ=5) (h : cdfOK i) (h' : cdfOK (i+1)) (hi : i+1 ≤ 615) :
    ((i:ℝ)+1)*(Geo.tail p (location i)-Geo.tail p (location (i+1))) -
      500*(dens p (location i)-dens p (location (i+1))) ≤ readQ (leftFee i) := by
  have h₁ := (pdf_true hp (by omega) h).1
  have h₂ := (pdf_true hp hi h').2
  have h₃ := (tail_true hp (by omega) h).2
  have h₄ := (tail_true hp hi h').1
  unfold leftFee
  rw [read_sub,read_add,read_add]
  apply le_trans _ (le_max_left _ _)
  have h₅ : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₃ h₅
  have h₇ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold readQ at *
  push_cast
  simp only [mul_div_assoc]
  linarith only [h₁,h₂,h₆,h₇]

theorem right_bound {i : ℕ} (hp : p.σ=5) (h : cdfOK i) (h' : cdfOK (i+1)) (hi : i+1 ≤ 615) :
    500*(dens p (location i)-dens p (location (i+1))) -
      i*(Geo.tail p (location i)-Geo.tail p (location (i+1))) ≤ readQ (rightFee i) := by
  have h₁ := (pdf_true hp (by omega) h).2
  have h₂ := (pdf_true hp hi h').1
  have h₃ := (tail_true hp (by omega) h).1
  have h₄ := (tail_true hp hi h').2
  unfold rightFee
  rw [read_sub,read_add,read_add]
  apply le_trans _ (le_max_left _ _)
  have h₅ : (0:ℝ) ≤ i := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₃ h₅
  have h₇ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold readQ at *
  push_cast
  simp only [mul_div_assoc]
  linarith only [h₁,h₂,h₆,h₇]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingFees -/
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
namespace Acc

open Central

def smooth (w i : ℕ) := (uz w i:ℝ)/1000000000

theorem hat_charge {i x : ℕ} (hp : p.σ=5) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : cdfOK (x+i)) (h' : cdfOK (x+i+1)) (hi : x+i+1 ≤ 615) :
    hat p (location x) (knot i) (knot (i+1)) u v ≤
    readQ (leftFee (x+i))*u+readQ (rightFee (x+i))*v := by
  have hh := add_le_add (mul_le_mul_of_nonneg_right (left_bound hp h h' hi) hu)
    (mul_le_mul_of_nonneg_right (right_bound hp h h' hi) hv)
  have h₀ : location x + knot i = location (x+i) := by
    unfold location knot
    push_cast
    ring
  have h₁ : location x + knot (i+1) = location (x+i+1) := by
    unfold location knot
    push_cast
    ring
  have h₂ : knot (i+1)-knot i = (1:ℝ)/20 := by
    unfold knot
    push_cast
    ring
  refine le_trans (le_of_eq ?_) hh
  unfold hat
  dsimp only
  rw [h₀,h₁,h₂]
  unfold location
  push_cast
  ring

theorem last_bound {k x : ℕ} (hp : p.σ=5) (hx : x ≤ 295) (ht : cdfOK (x+320)) :
    after p (location x) (((k:ℝ)+1)/100) ≤ readQ (residue x k)/1000000000 := by
  have hd := (pdf_true hp (by omega) ht).2
  have he := (tail_true hp (by omega) ht).2
  have hx' : (x:ℝ) ≤ 295 := by exact_mod_cast hx
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 320-(x:ℝ) by linarith)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 10000000*((k:ℝ)+1)+100000*(10000+(x:ℝ)^2) by positivity)
  have h₀ : location x + 16 = location (x+320) := by unfold location;push_cast;ring
  rw [after,h₀,residue,read_add]
  rw [← h₀] at h₁ h₂ ⊢
  unfold readQ location at *
  rw [Nat.cast_mul (m:=50000000*fHigh (x+320)),Nat.cast_sub (show x ≤ 320 by omega)]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingDot -/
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
namespace Acc

variable {i n W : ℕ}

theorem radix_pos : 0 < radix := by decide +kernel

theorem qshift (u i : ℕ) : u >>> (width*i) = u / radix^i := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem dec (u i : ℕ) : column u i = u / radix^i % radix := by rw [column,qshift]

theorem mod_digit (u i : ℕ) : column u i = u % radix^(i+1) / radix^i := by
  rw [dec,pow_succ,Nat.mod_mul_right_div_self]

theorem prefix_digit (u n : ℕ) :
    (∑ i ∈ Finset.range n, column u i*radix^i) = u % radix^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,mod_digit]
    have h := Nat.mod_add_div (u%radix^(n+1)) (radix^n)
    rw [Nat.mod_mod_of_dvd u (pow_dvd_pow radix (by omega : n ≤ n+1))] at h
    rw [mul_comm (u % radix^(n+1) / radix^n)]
    exact h

theorem toWord {u N : ℕ} (h : clipped u N) :
    u = ∑ i ∈ Finset.range N,column u i*radix^i := by
  unfold clipped at h
  rw [qshift] at h
  have he := Nat.mod_add_div u (radix^N)
  rw [h,mul_zero,add_zero] at he
  rw [prefix_digit,he]

def front (A B n i : ℕ) := column A i * radix^i * (B % radix^(n-i+1))

theorem front_bounds (A B : ℕ) (h : i ≤ n) (ha : column A i < wlim) (hb : column B (n-i) < ulim) :
    column A i*column B (n-i)*radix^n ≤ front A B n i ∧
    front A B n i ≤ wlim*ulim*radix^n := by
  have hl : column B (n-i)*radix^(n-i) ≤ B%radix^(n-i+1) := by
    rw [mod_digit];exact Nat.div_mul_le_self _ _
  have hu : B%radix^(n-i+1) ≤ ulim*radix^(n-i) := by
    rw [mod_digit] at hb
    exact ((Nat.div_lt_iff_lt_mul (pow_pos radix_pos _)).mp hb).le
  have he : radix^i*radix^(n-i) = radix^n := by rw [← pow_add,Nat.add_sub_of_le h]
  unfold front
  constructor
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ hl)
    rw [← he]
    ring
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha.le) hu).trans (le_of_eq ?_)
  rw [← he]
  ring

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingDotExact -/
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
namespace Acc

theorem front_eq (A B n i : ℕ) (hi : i ≤ n) :
    column A i * radix^i * B = front A B n i +
      radix^(n+1) * (column A i * (B/radix^(n-i+1))) := by
  have he : radix^(n+1) = radix^i * radix^(n-i+1) := by
    rw [← pow_add,show i+(n-i+1)=n+1 by omega]
  unfold front
  rw [he]
  conv_lhs => rhs; rw [← Nat.mod_add_div B (radix^(n-i+1))]
  ring

theorem digit_bound_sum (A B n : ℕ) (ha : clipped A 320) (hn : 319 ≤ n)
    (h₁ : ∀ i < 320, column A i < wlim)
    (h₂ : ∀ i < 320, column B (n-i) < ulim) :
    (∑ i ∈ Finset.range 320, column A i * column B (n-i)) ≤ column (A*B) n := by
  let S := ∑ i ∈ Finset.range 320,front A B n i
  let rest := ∑ i ∈ Finset.range 320,column A i * (B/radix^(n-i+1))
  have he : A*B = S + radix^(n+1)*rest := by
    calc
      _ = (∑ i ∈ Finset.range 320,column A i * radix^i)*B :=
        congrArg (fun t => t*B) (toWord ha)
      _ = _ := by
        unfold S rest
        rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi =>
          front_eq A B n i (by have := Finset.mem_range.mp hi;omega)
  have ht (i : ℕ) (hi : i ∈ Finset.range 320) :=
    front_bounds A B (show i ≤ n by have := Finset.mem_range.mp hi;omega)
      (h₁ i (Finset.mem_range.mp hi)) (h₂ i (Finset.mem_range.mp hi))
  have hs : S < radix^(n+1) := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => (ht i hi).2) ?_
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul,← mul_assoc,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by decide +kernel : 320*(wlim*ulim) < radix)
      (pow_pos radix_pos _)
  rw [mod_digit,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,
    Nat.le_div_iff_mul_le (pow_pos radix_pos _),Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (ht i hi).1

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingSumHats -/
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
namespace Acc

variable {u₀ v₀ x₀ d₀ k₀ w₀ : ℕ}

theorem well (h : WellFormed x₀ u₀ v₀) {i : ℕ} (hi : i < 320) :
    column u₀ i = leftFee (x₀+i) ∧ column v₀ i = rightFee (x₀+i) ∧
    column u₀ i < wlim ∧ column v₀ i < wlim := by
  exact of_decide_eq_true (inspect_spec _ h.2.2 hi)

theorem cvx (h : ConvexRow d₀ k₀ w₀) {i : ℕ} (hi : i ≤ 320) :
    uz w₀ i < ulim ∧ ceiling d₀ k₀ i (uz w₀ i) ∧
    (i+2 ≤ 320 → 2*uz w₀ (i+1) ≤ uz w₀ i + uz w₀ (i+2)) := by
  unfold ConvexRow at h
  exact of_decide_eq_true (inspect_spec _ h (show i < 321 by omega))

theorem cols (h : WellFormed x₀ u₀ v₀) (hc : ConvexRow d₀ k₀ w₀) :
    (∑ i ∈ Finset.range 320, (leftFee (x₀+i)*uz w₀ i+rightFee (x₀+i)*uz w₀ (i+1))) ≤
      finalSum u₀ v₀ w₀ := by
  have h₁ := digit_bound_sum u₀ w₀ 320 h.1 (by decide)
    (fun i hi => (well h hi).2.2.1) (fun i hi => (cvx hc (i:=i) hi.le).1)
  have h₂ := digit_bound_sum v₀ w₀ 319 h.2.1 le_rfl
    (fun i hi => (well h hi).2.2.2) (fun i hi => by
      rw [show 319-i=320-(i+1) by omega]
      exact (cvx hc (i:=i+1) hi).1)
  unfold finalSum
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · apply le_trans _ h₁
    apply le_of_eq
    exact Finset.sum_congr rfl fun i hi => by rw [(well h (Finset.mem_range.mp hi)).1];rfl
  apply le_trans _ h₂
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [(well h (Finset.mem_range.mp hi)).2.1,show 319-i=320-(i+1) by omega]
  rfl

theorem hats_pay (hp : p.σ=5) (hx : 160 ≤ x₀) (hx' : x₀ ≤ 295)
    (h : WellFormed x₀ u₀ v₀) (hc : ConvexRow d₀ k₀ w₀) :
    hats p (location x₀) (smooth w₀) 320 ≤ readQ (finalSum u₀ v₀ w₀)/1000000000 := by
  have h₁ : ((∑ i ∈ Finset.range 320,(leftFee (x₀+i)*uz w₀ i+rightFee (x₀+i)*uz w₀ (i+1)):ℕ):ℝ)
      ≤ finalSum u₀ v₀ w₀ := by exact_mod_cast cols h hc
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₁ qpos.le)
    (show (0:ℝ) ≤ 1000000000 by norm_num))
  rw [Nat.cast_sum,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hu (j : ℕ) : 0 ≤ smooth w₀ j := by unfold smooth; positivity
  refine (hat_charge hp (hu _) (hu _) (probed (by omega) (by omega))
    (probed (by omega) (by omega)) (by omega)).trans ?_
  unfold smooth readQ
  push_cast
  exact le_of_eq (by ring)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingTangent -/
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
namespace Acc

variable {w₀ j₀ q i d₀ k₀ : ℕ}

theorem convex_step (h : ConvexRow d₀ k₀ w₀) (i : ℕ) (hi : i+2 ≤ 320) :
    2*uz w₀ (i+1) ≤ uz w₀ i + uz w₀ (i+2) := by
  unfold ConvexRow at h
  have hh := of_decide_eq_true (inspect_spec _ h (show i<321 by omega))
  exact hh.2.2 hi

theorem all_left (h : ConvexRow d₀ k₀ w₀) (hi : i ≤ 320)
    (hl : i=0 ∨ uz w₀ i ≤ uz w₀ (i-1)+q) (j : ℕ) (hj : j < i) :
    uz w₀ (j+1) ≤ uz w₀ j+q := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hx : uz w₀ (i+1) ≤ uz w₀ i + q := hl.resolve_left (by omega)
    by_cases hj' : j=i
    · subst j;exact hx
    apply ih (by omega) _ (by omega)
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      right
      rw [Nat.succ_sub_one]
      have hh := convex_step h i hi
      change uz w₀ (i+2) ≤ uz w₀ (i+1) + q at hx
      change uz w₀ (i+1) ≤ uz w₀ i + q
      omega

theorem all_right (h : ConvexRow d₀ k₀ w₀)
    (hr : i=320 ∨ uz w₀ i+q ≤ uz w₀ (i+1))
    (j : ℕ) (hj : i ≤ j) (hj' : j < 320) :
    uz w₀ j+q ≤ uz w₀ (j+1) := by
  induction j,hj using Nat.le_induction with
  | base => exact hr.resolve_left (by omega)
  | succ j _ ih =>
    have hh := convex_step h j hj'
    have hh' := ih (by omega)
    change uz w₀ (j+1)+q ≤ uz w₀ (j+2)
    omega

set_option maxRecDepth 200000 in
theorem tangent_global {r a : ℕ} (h : ConvexRow d₀ k₀ w₀) (ht : tangency w₀ j₀ i r)
    (ha : a ≤ 320) : 40000*(j₀+1)*a ≤ uz w₀ a+r := by
  obtain ⟨hi,hl,hr,h₀⟩ := ht
  rcases le_total i a with he|he
  · induction a,he using Nat.le_induction with
    | base => exact h₀
    | succ a he ih =>
      have h₁ := all_right h hr a he ha
      have h₂ := ih (by omega)
      rw [Nat.mul_succ]
      omega
  clear hr
  induction i with
  | zero => rw [show a=0 by omega];simp
  | succ i ih =>
    by_cases he' : a=i+1
    · rwa [he']
    have h₁ := all_left h hi hl i (by omega)
    apply ih (by omega) _ _ (by omega)
    · rcases i with _|i
      · exact Or.inl rfl
      exact Or.inr (all_left h hi hl i (by omega))
    · rw [Nat.mul_succ] at h₀
      omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingTangentCost -/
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
namespace Acc

theorem certifyMax {d k w a : ℕ} (h : ConvexRow d k w) (ha : a ≤ 320)
    {M : ℕ → ℕ} (ht : ∀ j < 800, ∃ i, tangency w j i (M j)) :
    winningScore (fun j => (M j:ℤ)) a ≤ (uz w a:ℤ) := by
  let B := fun j => (M j:ℤ)
  let J := bisect B 321 0 321 0 799 a
  have hj : J ≤ 799 := (exact_integer B ha).1.2.1
  obtain ⟨i,hi⟩ := ht J (by omega)
  have hh := tangent_global h hi ha
  have h₀ : ((J:ℤ)+1)*a*40000 ≤ (uz w a:ℤ)+M J := by
    rw [show ((J:ℤ)+1)*a*40000=40000*((J:ℤ)+1)*a by ring]
    exact_mod_cast hh
  exact max_le (Int.ofNat_nonneg _) (sub_le_iff_le_add.mpr h₀)

def Taxed (d k w : ℕ) :=
  ∀ j < 800, ∃ i m, tangency w j i m ∧
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j

theorem natural_curve {d k w : ℕ} (ht : Taxed d k w) :
    ∃ M : ℕ → ℕ, (∀ j < 800, ∃ i, tangency w j i (M j)) ∧
    (∀ j < 800, ∃ t > 0, (M j:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j) := by
  choose! I M hx using ht
  exact ⟨M,fun j hj => ⟨I j,(hx j hj).1⟩,fun j hj => (hx j hj).2⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingBudget -/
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
namespace Acc

theorem budget_sum {x k d u v w r : ℕ} (hp : p.σ=5) (hx : 160 ≤ x) (hx' : x ≤ 295)
    (h : WellFormed x u v) (hc : ConvexRow d k w) (hr : paidUp x k r u v w) :
    Aupper p (location x) (((k:ℝ)+1)/100) (smooth w) ≤ asDyadic r := by
  have hit := probed (i:=x+320) (by omega) (by omega)
  have hz := add_le_add (hats_pay hp hx hx' h hc) (last_bound (k:=k) hp hx' hit)
  have hm : (finalSum u v w + (residue x k:ℝ))*scale ≤ r*(1000000000:ℝ)*qLow x := by
    unfold paidUp at hr
    exact_mod_cast hr
  rw [Aupper,read_scale,div_le_iff₀ (Geo.tpos _ _)]
  apply le_trans hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tail_true hp (by omega) (probed hx (by omega))).1 (by unfold scale;positivity))
  rw [← add_div,readQ,readQ,readQ,← add_div,div_div,div_mul_div_comm]
  have hq := qpos
  have h₀ : 0 < (scale:ℝ) := by norm_num [scale]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm hq.le]

theorem far_price {d k w i : ℕ} (hc : ConvexRow d k w) (hi : i ≤ 320) :
    far (((k:ℝ)+1)/100) ((d:ℝ)/40) (knot i) ≤ smooth w i := by
  have he := (cvx hc hi).2.1
  unfold ceiling at he
  have hh : (10000000:ℝ)*((k:ℝ)+1)+25000*(((d-2*i:ℕ):ℝ)^2+((2*i-d:ℕ):ℝ)^2)
      ≤ uz w i+25000*((d+320-2*i:ℕ):ℝ)^2 := by exact_mod_cast he
  rw [trunc,trunc,trunc] at hh
  push_cast at hh
  have h₁ : max ((d:ℝ)/40+8-(i:ℝ)/20) 0 = max ((d:ℝ)+320-2*i) 0 /40 := by
    rw [← max_div_div_right (by norm_num : (0:ℝ)≤40),zero_div]
    exact congrArg (fun z => max z 0) (by ring)
  unfold far smooth knot
  rw [h₁]
  by_cases h₀ : 2*(i:ℝ) ≤ d
  · rw [max_eq_left (by linarith only [h₀] : 0 ≤ (d:ℝ)-2*i),
      max_eq_right (by linarith only [h₀] : 2*(i:ℝ)-d ≤ 0)] at hh
    linarith only [hh]
  rw [max_eq_right (by linarith only [h₀] : (d:ℝ)-2*i ≤ 0),
    max_eq_left (by linarith only [h₀] : 0 ≤ 2*(i:ℝ)-d)] at hh
  linarith only [hh]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingToKnot -/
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
namespace Acc

def ValidCharges : Prop :=
  (∀ i < 28, rightWeights i) ∧ (∀ j < 66, costs j) ∧
  (∀ i < 28, ∀ j : Fin 66, chargeTest i j) ∧ (∀ n < 11963, 0 < B n)

def ValidTaxes : Prop := ∀ j < 66, Taxed (102+j/3) (22+j%3) (curve j)

theorem knot_test (hp : p.σ=5) (checks : ValidCharges) (tax : ValidTaxes)
    (n : ℕ) (hn : n < 11963) : KnotCap p n := by
  obtain ⟨hw,hc,hm,hp'⟩ := checks
  obtain ⟨_,_,_,_,hd,hd',hv,hv',_⟩ := (checked11963 n hn).1
  obtain ⟨_,_,_,_,_,hl,hu,_⟩ := through11963 n hn
  let i := bucket (row n)-8
  let j := (D (row n)-102)*3+(V (row n)-22)
  have hi : i < 28 := by unfold i;omega
  have hj : j < 66 := by unfold j;omega
  have hdj : 102+j/3 = D (row n) := by unfold j;omega
  have hvj : 22+j%3 = V (row n) := by unfold j;omega
  have hbi : location (160+5*i) = base n := by
    unfold base location i
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl]
    push_cast
    ring
  have hrij : reserve (66*i+j) = B n := by
    unfold B
    congr 1
    unfold i j
    omega
  have hp₀ : paidUp (160+5*i) (22+j%3) (reserve (66*i+j)) (WL i) (WR i) (curve j) :=
    (hm i hi ⟨j,hj⟩).resolve_left (by change reserve (66*i+j) ≠ 0;rw [hrij];exact (hp' n hn).ne')
  have hl₀ := budget_sum hp (by omega) (by omega) (hw i hi) (hc j hj) hp₀
  have hh := hc j hj
  unfold costs at hh
  rw [hbi,hvj,hrij] at hl₀
  have ht := tax j hj
  rw [hdj,hvj] at hh ht
  obtain ⟨C,h₁,h₂⟩ := natural_curve ht
  refine ⟨fun a => (C a:ℤ),smooth (curve j),?_,?_,hl₀⟩
  · intro a ha
    rw [Int.cast_natCast]
    exact h₂ a ha
  intro a ha
  refine max_le ?_ (far_price hh ha)
  unfold smooth
  have he := certifyMax hh ha h₁
  rw [show (10:ℝ)^9=1000000000 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast he

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14GeoTaylor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def series (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, f (i+k) 0 * x^k / k.factorial

def error (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) := f i x - series f n i x

def limitTerm (c : ℝ) (n : ℕ) (x : ℝ) := c*x^n/n.factorial

theorem term_d (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (limitTerm c (n+1)) (limitTerm c n x) x := by
  unfold limitTerm
  convert (((hasDerivAt_id' x).pow (n+1)).const_mul c).div_const ((n+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ]
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_one]
  have h : 0 < (n:ℝ)+1 := by positivity
  field_simp

theorem series_d (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) :
    HasDerivAt (series f (n+1) i) (series f n (i+1) x) x := by
  have hh := HasDerivAt.fun_sum (u:=Finset.range n)
    (A:=fun k => limitTerm (f (i+1+k) 0) (k+1))
    (fun k _ => term_d (f (i+1+k) 0) k x)
  have hf : series f (n+1) i = fun y => (∑ k ∈ Finset.range n, limitTerm (f (i+1+k) 0) (k+1) y) + f i 0 := by
    funext y
    rw [series,Finset.sum_range_succ']
    simp only [Nat.add_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [limitTerm,show i+(j+1)=i+1+j by omega]
  rw [hf]
  exact hh.add_const (f i 0)

theorem difference_up {F G : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (G t) t)
    (hx : 0 ≤ x) (h0 : F 0 = 0) (hg : ∀ t ∈ Icc 0 x, 0 ≤ G t) :
    0 ≤ F x := by
  have hm : MonotoneOn F (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf t).deriv]
    exact hg t (interior_subset ht)
  exact h0 ▸ hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx

theorem error_zero (f : ℕ → ℝ → ℝ) (n i : ℕ) : error f (n+1) i 0 = 0 := by
  rw [error,series,Finset.sum_range_succ']
  simp

theorem remainder_bounds (f : ℕ → ℝ → ℝ)
    (hd : ∀ i x, HasDerivAt (f i) (f (i+1) x) x)
    {L U A : ℝ} (hb : ∀ i x, x ∈ Icc (0:ℝ) A → f i x ∈ Icc L U)
    (n i : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) A) :
    error f n i x ∈ Icc (limitTerm L n x) (limitTerm U n x) := by
  induction n generalizing i x with
  | zero => simpa [error,series,limitTerm] using hb i x hx
  | succ n ih =>
    have he (t : ℝ) : HasDerivAt (error f (n+1) i) (error f n (i+1) t) t :=
      (hd i t).sub (series_d f n i t)
    constructor
    · apply sub_nonneg.mp
      apply difference_up (fun t => (he t).sub (term_d L n t)) hx.1
      · simp [error_zero,limitTerm]
      intro t ht
      exact sub_nonneg.mpr (ih (i+1) ⟨ht.1,ht.2.trans hx.2⟩).1
    apply sub_nonneg.mp
    apply difference_up (fun t => (term_d U n t).sub (he t)) hx.1
    · simp [error_zero,limitTerm]
    intro t ht
    exact sub_nonneg.mpr (ih (i+1) ⟨ht.1,ht.2.trans hx.2⟩).2

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoSeries -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def trig (a e : ℝ) (i : ℕ) (x : ℝ) := e^i*sin (a+e*x+i*(Real.pi/2))

theorem trig_d (a e : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (trig a e i) (trig a e (i+1) x) x := by
  unfold trig
  convert (((((hasDerivAt_id' x).const_mul e).const_add a).add_const
    (i*(Real.pi/2))).sin.const_mul (e^i)) using 1
  rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,Real.sin_add_pi_div_two]
  ring

theorem trig_remainder (a e : ℝ) (he : |e| = 1) {x : ℝ} (hx : x ∈ Icc 0 3.15) :
    |sin (a+e*x)-series (trig a e) 40 0 x| < 1/2^90 := by
  have ht (i : ℕ) (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 3.15) :
      trig a e i t ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [trig,abs_mul,abs_pow,he,one_pow,one_mul]
    exact Real.abs_sin_le_one _
  have h := remainder_bounds (trig a e) (trig_d a e) ht 40 0 hx
  have hb : |error (trig a e) 40 0 x| ≤ limitTerm 1 40 x := by
    exact abs_le.mpr ⟨by simpa only [limitTerm,neg_mul,neg_div] using h.1,h.2⟩
  have hh : (trig a e 0 x) = sin (a+e*x) := by simp [trig]
  rw [error,hh] at hb
  refine lt_of_le_of_lt hb (lt_of_le_of_lt ?_ rounded_arithmetic.2.1)
  rw [limitTerm,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)

theorem trig_signed (a : ℝ) (hx : |x| ≤ 3.15) :
    |sin (a+x)-series (trig a 1) 40 0 x| < 1/2^90 := by
  rcases le_total 0 x with h|h
  · simpa only [one_mul] using trig_remainder a 1 (by norm_num) ⟨h,(le_abs_self x).trans hx⟩
  have hh := trig_remainder a (-1) (by norm_num)
    (show -x ∈ Icc 0 3.15 from ⟨by linarith,(neg_le_abs x).trans hx⟩)
  have he : series (trig a (-1)) 40 0 (-x) = series (trig a 1) 40 0 x := by
    unfold series
    apply Finset.sum_congr rfl
    intro i _
    simp only [trig,mul_zero,add_zero,one_pow,one_mul,zero_add]
    rw [show -x = -1*x by ring,mul_pow]
    rw [show (-1:ℝ)^i * sin (a+(i:ℝ)*(Real.pi/2)) * ((-1:ℝ)^i*x^i) =
      ((-1:ℝ)^i * (-1:ℝ)^i) * sin (a+(i:ℝ)*(Real.pi/2)) * x^i by ring,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rwa [he,neg_mul_neg,one_mul] at hh

theorem cos_signed (hx : |x| ≤ 3.15) :
    |cos x-series (trig (Real.pi/2) 1) 40 0 x| < 1/2^90 := by
  have hh := trig_signed (Real.pi/2) hx
  rwa [add_comm,Real.sin_add_pi_div_two] at hh

theorem exp_interval (hx : |x| ≤ 320) :
    let t := |x|/2048
    let P := ∑ k ∈ Finset.range 17, t^k/k.factorial
    0 ≤ exp t - P ∧ exp t - P < 1/2^80 ∧ (exp t)^2048 = exp |x| := by
  let f := fun (_i : ℕ) => exp
  have hd (i : ℕ) (t : ℝ) : HasDerivAt (f i) (f (i+1) t) t := Real.hasDerivAt_exp t
  have ht : |x|/2048 ∈ Icc (0:ℝ) (5/32) := ⟨by positivity,by linarith⟩
  have hl (i : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) (5/32)) : f i t ∈ Icc (0:ℝ) 2 := by
    refine ⟨(exp_pos t).le,?_⟩
    have hb := Real.add_one_le_exp (-t)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hb
    unfold f
    linarith only [hb,mul_le_mul_of_nonneg_right h.2 (exp_pos t).le,exp_pos t]
  have h := remainder_bounds f hd hl 17 0 ht
  simp only [error,series,f,exp_zero,one_mul] at h
  refine ⟨by simpa only [limitTerm,zero_mul,zero_div] using h.1,
    lt_of_le_of_lt h.2 (lt_of_le_of_lt ?_ rounded_arithmetic.1),?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by norm_num)) (by positivity)
  rw [← exp_nat_mul]
  congr 1
  norm_num
  ring

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14SavingTrig -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}
open Geo Real
variable {N : ℕ}

theorem sine_forward (hN : (4:ℝ)^N/N.factorial < 1/10^18) (a e : ℝ) (he : |e| = 1) {x : ℝ} (hx : x ∈ Icc 0 4) :
    |sin (a+e*x)-Geo.series (trig a e) N 0 x| < 1/10^18 := by
  have ht (i : ℕ) (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 4) :
      trig a e i t ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [trig,abs_mul,abs_pow,he,one_pow,one_mul]
    exact Real.abs_sin_le_one _
  have h := remainder_bounds (trig a e) (trig_d a e) ht N 0 hx
  have hb : |error (trig a e) N 0 x| ≤ limitTerm 1 N x := by
    exact abs_le.mpr ⟨by simpa only [limitTerm,neg_mul,neg_div] using h.1,h.2⟩
  have hh : (trig a e 0 x) = sin (a+e*x) := by simp [trig]
  rw [error,hh] at hb
  refine lt_of_le_of_lt hb (lt_of_le_of_lt ?_ hN)
  rw [limitTerm,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)

theorem sine_shift (hN : (4:ℝ)^N/N.factorial < 1/10^18) (a : ℝ) (hx : |x| ≤ 4) :
    |sin (a+x)-Geo.series (trig a 1) N 0 x| < 1/10^18 := by
  rcases le_total 0 x with h|h
  · simpa only [one_mul] using sine_forward hN a 1 (by norm_num) ⟨h,(le_abs_self x).trans hx⟩
  have hh := sine_forward hN a (-1) (by norm_num)
    (show -x ∈ Icc 0 4 from ⟨by linarith,(neg_le_abs x).trans hx⟩)
  have he : Geo.series (trig a (-1)) N 0 (-x) = Geo.series (trig a 1) N 0 x := by
    unfold Geo.series
    apply Finset.sum_congr rfl
    intro i _
    simp only [trig,mul_zero,add_zero,one_pow,one_mul,zero_add]
    rw [show -x = -1*x by ring,mul_pow]
    rw [show (-1:ℝ)^i * sin (a+(i:ℝ)*(Real.pi/2)) * ((-1:ℝ)^i*x^i) =
      ((-1:ℝ)^i * (-1:ℝ)^i) * sin (a+(i:ℝ)*(Real.pi/2)) * x^i by ring,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rwa [he,neg_mul_neg,one_mul] at hh


theorem sine_cosine (hx : |x| ≤ 4) :
    |sin x-Geo.series (trig 0 1) 38 0 x| < 1/10^18 ∧
    |cos x-Geo.series (trig (Real.pi/2) 1) 37 0 x| < 1/10^18 := by
  have hs := sine_shift (N:=38) (by norm_num [Nat.factorial]) 0 hx
  have hc := sine_shift (N:=37) (by norm_num [Nat.factorial]) (Real.pi/2) hx
  rw [zero_add] at hs
  rw [add_comm,Real.sin_add_pi_div_two] at hc
  exact ⟨hs,hc⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingAMono -/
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
namespace Acc

def poly (x : ℝ) (m n : ℕ) :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * (x^2)^i/(2*i+m).factorial

theorem fact_eq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i hi => rw [fac,hi,Nat.factorial_succ]

theorem ratio_coeff (j m i : ℕ) :
    (pnum j i:ℝ)/(pden m i:ℝ) =
    10^19*((freq*step j)^2)^i/(2*i+m).factorial := by
  unfold pnum pden step
  rw [fact_eq,mul_pow freq,freq_sq]
  push_cast
  rw [show (2:ℝ)/0.765*((j:ℝ)/100)^2 = j*j/(3825:ℝ) by ring,div_pow]
  ring

theorem div_err {a b : ℕ} (hb : 0 < b) :
    |((a/b:ℕ):ℝ)-(a:ℝ)/b| ≤ 1 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₁ : ((a/b:ℕ):ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
  have h₂ : (a:ℝ) < (((a/b:ℕ):ℝ)+1) * b := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [abs_le]
  constructor
  · linarith only [(div_lt_iff₀ hb').mpr h₂]
  linarith only [(le_div_iff₀ hb').mpr h₁]

theorem part_err (j m i : ℕ) :
    |(part j m i:ℝ)-10^19*((-1:ℝ)^i * ((freq*step j)^2)^i/(2*i+m).factorial)| ≤ 1 := by
  have hh := div_err (a:=pnum j i) (b:=pden m i) (by
    unfold pden
    rw [fact_eq]
    exact Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  rw [ratio_coeff] at hh
  rw [show (10:ℝ)^19*((-1:ℝ)^i*((freq*step j)^2)^i/(2*i+m).factorial)=
    (-1:ℝ)^i*(10^19*((freq*step j)^2)^i/(2*i+m).factorial) by ring,part]
  push_cast
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hh

theorem wave_err (j m n : ℕ) :
    |(wave j m n:ℝ)-10^19*poly (freq*step j) m n| ≤ (n:ℝ) := by
  induction n with
  | zero => simp [wave,poly]
  | succ n ih =>
    rw [wave,poly,Finset.sum_range_succ,Int.cast_add,mul_add,add_sub_add_comm,Nat.cast_succ]
    exact (abs_add_le _ _).trans (add_le_add ih (part_err j m n))

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingASeries -/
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
namespace Acc

open Geo Real
theorem trig_even (a : ℝ) (n : ℕ) :
    trig a 1 (2*n) 0 = (-1:ℝ)^n*sin a := by
  simp only [trig,one_pow,mul_zero,add_zero,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2:ℝ)*n*(π/2)=n*π by ring,Real.sin_add_nat_mul_pi]

theorem trig_odd (a : ℝ) (n : ℕ) :
    trig a 1 (2*n+1) 0 = (-1:ℝ)^n*cos a := by
  simp only [trig,one_pow,mul_zero,add_zero,one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [show a+((2:ℝ)*n+1)*(π/2)=a+π/2+n*π by ring,Real.sin_add_nat_mul_pi,
    Real.sin_add_pi_div_two]

theorem make_pair (x a : ℝ) (n : ℕ) :
    Geo.series (trig a 1) (2*n) 0 x =
    sin a * poly x 0 n + cos a*x*poly x 1 n := by
  induction n with
  | zero => simp [Geo.series,poly]
  | succ n ih =>
    unfold Geo.series poly at *
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [zero_add,trig_even,trig_odd,add_zero,pow_succ x (2*n),pow_mul x 2]
    ring

theorem sine_poly (hx : |x| ≤ 4) :
    |sin x-x*poly x 1 19| < 1/10^18 ∧ |cos x-poly x 0 19| < 1/10^18 := by
  have hh (a : ℝ) := sine_shift (N:=38) (by norm_num [Nat.factorial]) a hx
  have hs := hh 0
  have hc := hh (π/2)
  rw [zero_add,show 38=2*19 from rfl,make_pair,sin_zero,cos_zero,zero_mul,zero_add,one_mul] at hs
  rw [add_comm,Real.sin_add_pi_div_two,show 38=2*19 from rfl,make_pair,
    sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul,zero_mul,add_zero] at hc
  exact ⟨hs,hc⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingAWave -/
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
namespace Acc

theorem local_wave {j a b : ℕ} (hj : j < 194) (h : waveOK j a b) :
    (a:ℝ)/10^15 ≤ 1-cos (freq*step j) ∧
    (b:ℝ)/10^15 ≤ step j-sin (freq*step j)/freq := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨ha,hb⟩
  · simp [step]
  have ha' : (a:ℝ)*10000+wave j 0 19+40 ≤ 10^19 := by exact_mod_cast ha
  have hb' : (b:ℝ)*1000000+(j:ℝ)*wave j 1 19+10000 ≤ (j:ℝ)*10^19 := by exact_mod_cast hb
  have hj' : (j:ℝ) ≤ 193 := by exact_mod_cast Nat.le_of_lt_succ hj
  have hx : step j ≤ 1.93 := by unfold step;linarith only [hj']
  have h₁ : 1 ≤ freq := by nlinarith only [freq_sq,freq_pos]
  have h₂ : freq ≤ 2 := by nlinarith only [freq_sq,freq_pos]
  have h₃ : 0 ≤ step j := by unfold step;positivity
  have hf := freq_pos
  have h₄ : |freq*step j| ≤ 4 := by rw [abs_of_nonneg (by positivity)];nlinarith
  have he := sine_poly h₄
  have hc := (abs_le.mp (wave_err j 0 19)).1
  have hs := (abs_le.mp (wave_err j 1 19)).1
  norm_num only [Nat.cast_ofNat] at hc hs
  constructor
  · linarith only [ha',hc,(abs_lt.mp he.2).2]
  have hh : sin (freq*step j)/freq ≤ step j * poly (freq*step j) 1 19 + 1/10^18 := by
    rw [div_le_iff₀ hf]
    linarith only [(abs_lt.mp he.1).2,h₁]
  have hj₀ : (0:ℝ) ≤ j := by positivity
  have hj₁ : (j:ℝ) = 100*step j := by unfold step;ring
  rw [hj₁] at hb' hj' hj₀
  linarith only [hh,hb',mul_le_mul_of_nonneg_left hs hj₀,hj']

theorem angle_grid {j a b d k m : ℕ} (hj : j < 194) (h : waveOK j a b) (hk : k ≤ 34)
    (hpay : m*10^9 ≤ 10*(34-k)*a+2*d*b+4000000000000*j*j) :
    (m:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have hk' : (k:ℝ) ≤ 34 := by exact_mod_cast hk
  have hu : (m:ℝ)*10^9 ≤ 10*((34-k:ℕ):ℝ)*a+2*d*(b:ℝ)+4000000000000*j*(j:ℝ) := by
    exact_mod_cast hpay
  rw [Nat.cast_sub hk] at hu
  push_cast at hu
  obtain ⟨hc,hs⟩ := local_wave hj h
  have hc' := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hk')
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) d)
  rw [firstGrid,if_pos (by linarith only [hk'])]
  unfold step at *
  linarith only [hu,hc',hs']

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingHCredit -/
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
namespace Acc

variable {j k d w h e n m g : ℕ}

def creditValue (k j : ℕ) := ((credit k j:ℝ)-1)/10^9

theorem convert_bill (ht : rateOK j w e h n g) (he : paysShare k j w h g) :
    creditValue k j ≤ ((step j)^2*shortSum (step (j+1)) (payment w)-((k:ℝ)+1)/100)/payment w := by
  obtain ⟨hw,hs⟩ := short_price ht
  have hh : (10^7*((k:ℝ)+1)*10^18+((credit k j-1:ℕ):ℝ)*w)*2500000*Q ≤
      10^9*10^18*(j:ℝ)*j*h*g := by
    unfold paysShare at he
    exact_mod_cast he
  have hc : (credit k j:ℝ)-1 ≤ ((credit k j-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show credit k j ≤ credit k j-1+1 by omega)
  rw [le_div_iff₀ hw,le_sub_iff_add_le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ (w:ℝ)*(Q:ℝ) by positivity)
  unfold creditValue step readQ payment
  have hq := qpos
  field_simp
  linarith only [hh,hc']

theorem full_credit (hk : k ≤ 24) (hr : inHand k j) :
    ∃ t > 0, creditValue k j ≤ ((step j)^2*shortSum (step (j+1)) t-((k:ℝ)+1)/100)/t := by
  rcases hr with h|⟨w,e,h,n,g,ht,he⟩
  · refine ⟨10^9,by norm_num,?_⟩
    rw [creditValue,h,Nat.cast_zero]
    have hh := (short_lower (show (0:ℝ)<10^9 by norm_num) (step (j+1))).1
    have hk' : (k:ℝ) ≤ 24 := by exact_mod_cast hk
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sub_le_sub (mul_nonneg (sq_nonneg (step j)) hh) (by linarith only [hk'])
  exact ⟨payment w,(short_price ht).1,convert_bill ht he⟩

theorem credit_lower (hk : k ≤ 24) (hr : inHand k j)
    (hh : m + 10000000*(k+1)+1 ≤ 4000*j*(5*d+j)+credit k j) :
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j := by
  obtain ⟨t,ht,hu⟩ := full_credit hk hr
  have hv : (m:ℝ)+10000000*((k:ℝ)+1)+1 ≤ 4000*(j:ℝ)*(5*d+(j:ℝ))+credit k j := by exact_mod_cast hh
  refine ⟨t,ht,le_max_of_le_left ?_⟩
  unfold harmonicCell
  unfold creditValue at hu
  unfold step at *
  linarith only [hu,hv]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingHSold -/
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
namespace Acc

theorem financed (hp : paidTo 613) {k j : ℕ} (hk : 22 ≤ k) (hu : k ≤ 24)
    (hj : 194 ≤ j) : inHand k j := by
  by_cases hl : j < 613
  · obtain ⟨he,hf,hg⟩ := hp j hj hl
    rcases show k = 22 ∨ k = 23 ∨ k = 24 by omega with rfl|rfl|rfl <;> assumption
  exact Or.inl (if_pos (Nat.le_of_not_lt hl))

theorem lower_price (hp : paidTo 613) {d k j m : ℕ} (hk : 22 ≤ k) (hu : k ≤ 24)
    (hf : fineCheck d k j m) :
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j := by
  by_cases hj : j < 194
  · have hh : waveOK j (cosLo j) (sinLo j) := true_angles ⟨j,hj⟩
    have ha := angle_grid hj hh (by omega : k ≤ 34) (hf.1 hj)
    refine ⟨1,one_pos,le_max_of_le_right ?_⟩
    rw [if_pos hj]
    exact le_max_of_le_right ha
  exact credit_lower hu (financed hp hk hu (by omega)) (hf.2 (by omega))

theorem valid_taxes (hp : paidTo 613) (hs : ∀ r < 66, sold r) : ValidTaxes := by
  intro r hr j hj
  obtain ⟨b,hb⟩ := hs r hr
  unfold sale at hb
  have hh : priceOK r j (pivot b j) := of_decide_eq_true (inspect_spec _ hb hj)
  exact ⟨_,_,hh.1,lower_price hp (by omega) (by omega) hh.2⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end
