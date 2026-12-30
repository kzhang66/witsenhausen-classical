/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeSplitTotals
public import WitsBenchmark.PracRuleConstant
public import Wits.I94


/- Source module: V14BridgeCapIntegers -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Wits.SplitTotals
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def scale : Nat := 10^30
def twice (a : Nat) : Nat := a*a/scale
def raise : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => raise k (twice n)
def start (c : Nat) := scale + scale*c^2/(50000000*2^40)
def down (c : Nat) := raise 40 (start c)
def plus (c : Nat) := 5000*c^10+3*5000^5*c^6+105*5000^9*c^2
def minus (c : Nat) := 5000^3*c^8+15*5000^7*c^4+800*5000^11
def factor : Nat := 398942281*scale*10000*10^33
def test (c a w : Nat) :=
  decide (factor * plus c ≤ w*a*c^11*10^9*down c + factor * minus c)
def allFrom (c : Nat) : List Nat → Bool
  | [] => true
  | w::ws => test c 9996 w && allFrom (c+1) ws

theorem base_test : test 49400 4 63541143410104 = true := by decide +kernel
theorem all_test : allFrom 49400 weights = true := by decide +kernel
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
end

/- Source module: V14BridgeCapExp -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Reference
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
variable {r x : ℝ}
def units (a : ℕ) := (a:ℝ)/(scale:ℝ)
theorem scaled_pos : (0:ℝ) < scale := by norm_num [scale]

theorem twice_le (n : ℕ) : units (twice n) ≤ units n ^ 2 := by
  have h : ((n*n/scale:ℕ):ℝ) * (scale:ℝ) ≤ (n:ℝ)*(n:ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (n*n) scale)
  rw [units,units,twice,div_pow,sq (scale:ℝ),← div_div, sq]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ scaled_pos).mpr h) scaled_pos.le

theorem raise_le (n k : ℕ) : units (raise k n) ≤ units n ^ (2^k) := by
  induction k generalizing n with
  | zero => simp [raise]
  | succ k ih =>
    rw [raise, pow_succ',pow_mul]
    exact (ih _).trans (pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le) (twice_le n) _)

theorem first_le (c : ℕ) : units (start c) ≤ Real.exp (((c:ℝ)/1000)^2/50/(2^40)) := by
  let a := scale*c^2/(50000000*2^40)
  have h : (a:ℝ)*(50000000*2^40:ℝ) ≤ (scale:ℝ)*(c:ℝ)^2 := by
    exact_mod_cast (Nat.div_mul_le_self (scale*c^2) (50000000*2^40))
  apply le_trans _ (Real.add_one_le_exp _)
  change (((scale+a:ℕ):ℝ)/(scale:ℝ)) ≤ _
  rw [div_le_iff₀ scaled_pos,Nat.cast_add]
  linarith only [h]

theorem down_le (c : ℕ) : units (down c) ≤ Real.exp (((c:ℝ)/1000)^2/50) := by
  refine (raise_le _ _).trans ((pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le)
    (first_le c) _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

theorem normal : unitFactor ≤ 398942281/10^9 := by
  refine Rule.precise_constant.2.2.trans ?_
  norm_num [Rule.C,Rule.unitErr,Rule.S]
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
end
end

/- Source module: V14RayCode -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Estimate Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
abbrev Row := ℕ → ℕ
def startNeg (c : ℕ) := Estimate.scale - (Estimate.scale*c^2/(200000000*2^40)+1)
def mass (n : ℕ) := raise 40 (startNeg (98801+2*n))
def wL (n : ℕ) := 600197599+4*n
def wR (n : ℕ) := 599802395-4*n
def val (p : Row) (n r : ℕ) :=
  (25-(n%25+r))*p (n/25) + (n%25+r)*p (n/25+1)
def pair (p q : Row) (n : ℕ) :=
  mass n * (wL n * min (val p n 0) (val q n 0) + wR n * min (val p n 1) (val q n 1))
def act (p q : Row) (j n : ℕ) :=
  if n < j then pair p p n else if n = j then pair p q n else pair q q n
def mid (p q : Row) (n : ℕ) :=
  if n < 1000 then pair p q n else pair q q n
def fold (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i v => Nat.add v (f i)) n
def suffix (q : Row) := fold (fun n => pair q q (100+n)) 4900
def front (p q : Row) (j : ℕ) := fold (act p q j) 100
def D : ℕ := 5*10^9*1200000000*2500000000
def C : ℕ := 398942280
def target : Bool → ℕ
  | false => 21503250588
  | true => 21557988283
theorem fold_eq (f : ℕ → ℕ) (n : ℕ) : fold f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl
theorem act_sum {j : ℕ} (hj : j < 90) (p q : Row) :
    (∑ n ∈ range 5000, act p q j n) = front p q j + suffix q := by
  rw [show 5000=100+4900 by decide,sum_range_add,front,suffix,fold_eq,fold_eq]
  apply congrArg (_+·)
  exact sum_congr rfl fun n _ => by simp [act,show ¬100+n<j by omega,show ¬100+n=j by omega]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
