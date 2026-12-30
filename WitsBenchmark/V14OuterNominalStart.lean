/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterTraces12
public import WitsBenchmark.V13EndPathSquare_M
public import Wits.Central
public import Wits.Projection
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14OuterLimits
public import WitsBenchmark.V14OuterFamily13




/- Source module: V14OuterNominal13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Lift

def retained : Fin 11 → ℕ := ![450,350,160,100,80,65,80,100,160,350,450]
def amount (w : Fin 11 → ℕ) (i : Fin 13) : ℕ := ∑ j, (matrix i j).natAbs * w j
theorem sum_check : ∀ i, amount retained i < 280*2^105 := by decide +kernel
theorem norm_check : ∀ i, 10 * amount (fun _ => 1) i < 11*2^105 := by decide +kernel

theorem nominal_shift {v : Fin 11 → ℝ} (hv : ∀ j, |v j| ≤ (retained j:ℝ)/1000) (i : Fin 13) :
    |shift v i| < 0.28 := by
  unfold shift
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((amount retained i:ℕ):ℝ)/(1000*2^105)) ?_ ?_
  · rw [amount,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    have hi := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg (matrix i j:ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 1000*2^105)]
  · have he : (amount retained i:ℝ) < 280*2^105 := by exact_mod_cast sum_check i
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem norm13 (i : Fin 13) : (∑ j, |(matrix i j:ℝ)/(2:ℝ)^105|) < 1.10 := by
  have he : 10 * (amount (fun _ => 1) i:ℝ) < 11*2^105 := by exact_mod_cast norm_check i
  simp only [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^105),←Finset.sum_div]
  simp only [amount,mul_one,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith

end Lift

namespace Rows.Twelve
theorem norm12 (n : Panel) (i : Cell) :
    (∑ j, |(matrix n i j:ℝ)/(2:ℝ)^87|) < 1.10 := by
  have he : 10 * (amount (fun _ => 1) n i:ℝ) < 11*2^87 := by exact_mod_cast row_norm n i
  simp only [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^87),←Finset.sum_div]
  simp only [amount,mul_one,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith
end Rows.Twelve

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Weights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {θ m : ℝ} {c : Cut → ℝ}

def extreme (i : Fin 11) : Bool := i = 0 || i = 10
def radius (i : Fin 11) : ℤ := if extreme i then 403730 else 319740
def refcut (θ : ℝ) (j : Cut) := location j (argument θ)
def diffcut (c : Cut → ℝ) (θ : ℝ) (i : Fin 11) := c (free i)-refcut θ (free i)
def part (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (side : Bool) :=
  Real.sqrt (∑ i : Fin 11, if extreme i = side then
    dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0)

theorem check_radius : ∀ i : Fin 11,
    Outer.lower phaseB 650 (-radius i) (cuts (free i)) = true ∧
    Outer.lower phaseB 650 (-radius i) (minus [] (cuts (free i))) = true := by
  decide +kernel

theorem cut_radius (hθ : |θ-phase| ≤ 0.00026) (i : Fin 11) :
    |refcut θ (free i)| ≤ (if extreme i then (40.373:ℝ) else 31.974) := by
  have he : |argument θ| ≤ (650:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hθ]
  have hh {C : List ℤ} (h : Outer.lower phaseB 650 (-radius i) C = true) :
      ((-radius i:ℤ):ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  have h₁ := hh (check_radius i).1
  have h₂ := hh (check_radius i).2
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₂
  change |curve (cuts (free i)) (argument θ)| ≤ _
  unfold radius at h₁ h₂
  split <;> rename_i ht <;> simp [ht] at h₁ h₂ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [h₁,h₂]

theorem part_weight (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (i : Fin 11) :
    dens p (refcut θ (free i)) * (diffcut c θ i)^2 ≤ (part p θ c (extreme i))^2 := by
  let f := fun j : Fin 11 => if extreme j = extreme i then
    dens p (refcut θ (free j)) * (diffcut c θ j)^2 else 0
  have hl (j : Fin 11) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
    unfold f
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  have hh := Finset.single_le_sum hl (Finset.mem_univ i)
  rw [show f i = _ from if_pos (rfl : extreme i = extreme i)] at hh
  rw [part,Real.sq_sqrt (Finset.sum_nonneg hl)]
  exact hh

theorem part_cost (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (c : Cut → ℝ) (i : Fin 11) :
    0.06*5.53e-16*(diffcut c θ i)^2 ≤
      0.017*(part p θ c false)^2 + 0.060*(part p θ c true)^2 := by
  have hh := part_weight p θ c i
  have hr := cut_radius hθ i
  cases h : extreme i <;> rw [h] at hh hr
  · have hh' := (mul_le_mul_of_nonneg_right (cut_inner hp hr) (sq_nonneg _)).trans hh
    linarith only [hh',sq_nonneg (part p θ c true),sq_nonneg (diffcut c θ i)]
  have hh' := (mul_le_mul_of_nonneg_right (cut_outer hp hr) (sq_nonneg _)).trans hh
  linarith only [hh',sq_nonneg (part p θ c false)]

theorem row_norm {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ m) (j : Fin 13) :
    |Lift.shift v j| ≤ 1.10*m := by
  have hm := (abs_nonneg _).trans (hv 0)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_
    (mul_le_mul_of_nonneg_right (Lift.norm13 j).le hm))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_right_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterNominalStart -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13 Rows.Thirteen
variable {θ x : ℝ}

def nominal (alt : Bool) (θ : ℝ) :=
  if alt then location 12 (argument θ) else -location 1 (argument θ)
def chart (alt : Bool) (θ x : ℝ) := 2*(x-nominal alt θ)/(49.4-nominal alt θ)-1
def edge (alt : Bool) (θ x : ℝ) :=
  if alt then trial (terminal true) (argument θ) (chart true θ x)
  else -trial (terminal false) (argument θ) (-chart false θ x)

theorem zero_tail (x : ℝ) (k n : ℕ) : evaluate x ordinate k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,evaluate,ih];simp [ordinate]

theorem actual_ends (t : ℝ) : location 0 t = -49.4 ∧ location 13 t = 49.4 := by
  change evaluate t ordinate 0 ((-39520000000000000000000:ℤ)::List.replicate 20 0) = -49.4 ∧
    evaluate t ordinate 0 ((39520000000000000000000:ℤ)::List.replicate 20 0) = 49.4
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

theorem small_argument (hθ : |θ-phase| ≤ 0.003) : |argument θ| ≤ 0.75 := by
  change |(θ-phase)/0.004| ≤ 0.75
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith only [hθ]

theorem nominal_range (alt : Bool) (hθ : |θ-phase| ≤ 0.003) :
    nominal alt θ ∈ Ioo (40.212:ℝ) 40.531 := by
  have hh := last_cuts (small_argument hθ)
  cases alt
  · change -location 1 (argument θ) ∈ _
    constructor <;> linarith only [hh.1.1,hh.1.2]
  exact hh.2

theorem edges (hθ : |θ-phase| ≤ 0.003) (x : ℝ) :
    let f := localPoly cells (argument θ) (fun i => location i (argument θ))
    edge false θ x = -f 0 (-x) ∧ edge true θ x = f 12 x := by
  intro f
  have h₀ := nominal_range false hθ
  change -location 1 (argument θ) ∈ _ at h₀
  have hh : 0 < 49.4 - -location 1 (argument θ) := by linarith only [h₀.2]
  constructor
  · change -trial (cells 0) (argument θ) (-chart false θ x) =
      -trial (cells 0) (argument θ) (2*(-x-location 0 (argument θ))/
        (location 1 (argument θ)-location 0 (argument θ))-1)
    rw [(actual_ends _).1]
    congr 2
    change -(2*(x- -location 1 (argument θ))/(49.4- -location 1 (argument θ))-1) = _
    rw [show location 1 (argument θ)- -49.4 = 49.4- -location 1 (argument θ) by ring]
    apply (mul_left_inj' hh.ne').mp
    rw [neg_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne']
    ring
  change trial (cells 12) (argument θ) (chart true θ x) =
    trial (cells 12) (argument θ) (2*(x-location 12 (argument θ))/
      (location 13 (argument θ)-location 12 (argument θ))-1)
  rw [(actual_ends _).2];rfl

theorem starts (alt : Bool) (θ : ℝ) :
    edge alt θ (nominal alt θ) = if alt then start true θ else -start false θ := by
  cases alt <;> simp [edge,chart,start,anchor]

theorem anchor_range (alt : Bool) (hθ : |θ-phase| ≤ 0.003) :
    edge alt θ (nominal alt θ) ∈
      Icc (44.5916-1.39*|θ-phase|) (44.5918+1.39*|θ-phase|) := by
  have hs := abs_le.mp (start_shift alt hθ)
  rw [starts]
  cases alt <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor <;>
    linarith only [start_values.1.1,start_values.1.2,start_values.2.1,start_values.2.2,hs.1,hs.2]
end Debit

end Wits.Gaussian.V14.Outer
end
end
