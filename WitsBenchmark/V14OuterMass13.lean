/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndFlowLeibniz

public import WitsBenchmark.V14OuterSegment


public import WitsBenchmark.V14OuterAreaBounds

/- Source module: V14OuterQuantities -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def likelihood (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i j : ι) :=
  p j / p i * Real.exp (((z + W i)^2-(d i j-z)^2)/2)

def odds (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, likelihood p d W z i j

def height (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i : ι) :=
  W i + ∑ j ∈ Finset.univ.erase i, (d i j + W i) * likelihood p d W z i j

omit [Fintype ι] [DecidableEq ι] in
theorem likelihood_ratio (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i j : ι)
    (hi : 0 < p i) :
    p j * gauss (d i j-z) = likelihood p d W z i j * (p i*gauss (z+W i)) := by
  have e1 : Real.exp (((z+W i)^2-(d i j-z)^2)/2)*Real.exp (-((z+W i)^2/2)) =
      Real.exp (-((d i j-z)^2/2)) := by
    rw [←Real.exp_add];congr 1;ring
  unfold likelihood gauss
  rw [←e1]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem likelihood_nonneg {p : ι → ℝ} {d : ι → ι → ℝ} {W : ι → ℝ} {z : ℝ} {i j : ι}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : 0 ≤ likelihood p d W z i j :=
  mul_nonneg (div_nonneg hj hi) (Real.exp_pos _).le

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterDiscreteRow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

structure Input (ι : Type) where
  d : ι → ι → ℕ
  w : ι → ℕ
  u : ι → ι → ℕ
  v : ι → ι → ℕ

variable {ι : Type} {A : Input ι} {p : ι → ℝ} {i j : ι}

def Input.D (A : Input ι) (i j : ι) := pick (A.d i j)
def Input.W (A : Input ι) (i : ι) := pick (A.w i)
def Input.B (A : Input ι) (z : ℕ) (i j : ι) :=
  bound (A.u i j) (A.v i j) (deficit (A.d i j) (A.w i) z)

def Input.test (A : Input ι) (i j : ι) : Bool :=
  460 + A.w i ≤ A.d i j && 0 < A.v i j

def Covers (A : Input ι) (p : ι → ℝ) (i : ι) := ∀ j, j ≠ i →
  p j / p i ≤ (A.u i j:ℝ) / (A.v i j:ℝ)

theorem single (ht : A.test i j = true) (hc : Covers A p i) (hj : j ≠ i) {z : ℕ}
    (hz : z ≤ 230) :
    likelihood p A.D A.W (pick z) i j ≤ (A.B z i j:ℝ) / (units:ℝ) := by
  simp only [Input.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  unfold likelihood Input.D Input.W Input.B
  rw [deficit_eq (by omega)]
  exact (mul_le_mul_of_nonneg_right (hc j hj) (Real.exp_pos _).le).trans (quotient_bound ht.2)

variable [Fintype ι] [DecidableEq ι]

def Input.O (A : Input ι) (z : ℕ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, A.B z i j

def Input.H (A : Input ι) (z : ℕ) (i : ι) :=
  A.w i * units + ∑ j ∈ Finset.univ.erase i, (A.d i j + A.w i) * A.B z i j

def Input.safe (A : Input ι) (i : ι) : Bool :=
  decide (∀ j, j ≠ i → A.test i j = true)

theorem od_bound (ht : A.safe i = true) (hc : Covers A p i) {z : ℕ}
    (hz : z ≤ 230) :
    odds p A.D A.W (pick z) i ≤ (A.O z i:ℝ)/(units:ℝ) := by
  unfold odds Input.O
  rw [Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j hj => single (of_decide_eq_true ht j (Finset.mem_erase.mp hj).1)
    hc (Finset.mem_erase.mp hj).1 hz

theorem height_bound (ht : A.safe i = true) (hc : Covers A p i) {z : ℕ}
    (hz : z ≤ 230) :
    height p A.D A.W (pick z) i ≤ (A.H z i:ℝ)/(100*(units:ℝ)) := by
  unfold height Input.H
  have hu : 0 < (units:ℝ) := by norm_num [units]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_div,Finset.sum_div]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)
  · unfold Input.W pick
    field_simp
  · have hn := (Finset.mem_erase.mp hj).1
    have hh := single (of_decide_eq_true ht j hn) hc hn hz
    apply le_trans (mul_le_mul_of_nonneg_left hh (by unfold Input.D Input.W pick;positivity))
    unfold Input.D Input.W pick
    rw [Nat.cast_mul,Nat.cast_add]
    exact le_of_eq (by ring)

end Rows

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterInput13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
namespace Rows.Thirteen

abbrev Cell := Fin 13
abbrev Cut := Fin 14

def bottom : Cut → ℤ := ![-49400, -40990, -32470, -24470, -17170, -10250, -3580, 3170, 9670, 16580, 23870, 31470, 39760, 49400]
def top : Cut → ℤ := ![-49400, -39760, -31470, -23870, -16580, -9670, -3010, 3420, 10250, 17170, 24470, 32470, 40990, 49400]

def lower : Cell → ℕ := ![1531670840, 523790761036377, 6189861562931523546, 3715688968883737030484, 247224187942663825183608, 2637463122749198420621273, 5807513304673581200900944, 2762693123824303440354195, 247224187942663825183608, 3715688968883737030484, 6189861562931523546, 523790761036377, 1531670840]
def upper : Cell → ℕ := ![11500676799, 1938799135075974, 11317052058610491531, 5716179160132677687633, 329110163502755536795950, 3175958850953601696157986, 6467310786486500359040442, 3043776099721499412736054, 329110163502755536795950, 5716179160132677687633, 11317052058610491531, 1938799135075974, 11500676799]

def adjacent : Fin 12 → ℕ := ![740, 740, 638, 592, 559, 542, 542, 559, 592, 638, 740, 740]
def nominal : Cell → Cell → ℕ := ![
  ![0, 740, 1480, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![740, 0, 740, 1378, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1480, 740, 0, 638, 1230, 1789, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1378, 638, 0, 592, 1151, 1693, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1230, 592, 0, 559, 1101, 1643, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1789, 1151, 559, 0, 542, 1084, 1643, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1800, 1693, 1101, 542, 0, 542, 1101, 1693, 1800, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1643, 1084, 542, 0, 559, 1151, 1789, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1643, 1101, 559, 0, 592, 1230, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1693, 1151, 592, 0, 638, 1378, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1789, 1230, 638, 0, 740, 1480],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1378, 740, 0, 740],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1480, 740, 0]]

def last (i j : Cell) : Bool := (i == 0 && j == 1) || (i == 12 && j == 11)

def design (b : Cell → Bool) : Input Cell where
  d i j := if last i j && b i then 780 else nominal i j
  w i := if i == 0 || i == 12 then 52 else 42
  u i j := if last i j && !(b i) then 280100 else upper j
  v i j := if last i j && !(b i) then 1 else lower i

theorem width (b : Cell → Bool) (i : Cell) :
    (design b).W i = 0.42 ∨ (design b).W i = 0.52 := by
  unfold Input.W design pick
  dsimp
  split <;> norm_num

theorem distance : ∀ i j, j ≠ i → 539 ≤ nominal i j := by decide +kernel

theorem floor (b : Cell → Bool) {i j : Cell} (h : j ≠ i) :
    5.39 ≤ (design b).D i j := by
  unfold Input.D design pick
  dsimp
  have he : (539:ℝ) ≤ nominal i j := by exact_mod_cast distance i j h
  split <;> push_cast <;> linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterMass13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
namespace Rows.Thirteen

def areaLow : Cut → ℤ := ![-6266570686577501256039096, -6266570686577499724368253, -6266570686053698994325920, -6266564494777137657768733, -6262843680032756646803905, -6013624127674341154897492, -3296270393780802689386682, 2969848027952841742161438, 5933733516530001110007955, 6260848315617004980081100, 6266559369001640383834389, 6266570684638700589292279, 6266570686577489755362297, 6266570686577501256039093]
def areaHigh : Cut → ℤ := ![-6266570686577501256039093, -6266570686577489755362297, -6266570684638700589292279, -6266559369001640383834389, -6260848315617004980081100, -5933733516530001110007955, -2837665276720739458739506, 3171040392705697669653760, 6013624127674341154897492, 6262843680032756646803905, 6266564494777137657768733, 6266570686053698994325920, 6266570686577499724368253, 6266570686577501256039096]

theorem low_checked : ∀ i, areaCheck (bottom i) (areaLow i) (areaLow i+3) := by decide +kernel
theorem high_checked : ∀ i, areaCheck (top i) (areaHigh i-3) (areaHigh i) := by decide +kernel

theorem bounds : ∀ i : Cell, 0 < lower i ∧
    (lower i:ℤ) = areaLow i.succ - areaHigh i.castSucc ∧
    (upper i:ℤ) = areaHigh i.succ - areaLow i.castSucc := by decide +kernel

def Cuts (c : Cut → ℝ) := ∀ i, coord (bottom i) ≤ c i ∧ c i ≤ coord (top i)

theorem fills {c : Cut → ℝ} (h : Cuts c) (i : Cut) :
    (areaLow i:ℝ) ≤ scaled (c i) ∧ scaled (c i) ≤ areaHigh i :=
  chord (h i).1 (h i).2 (low_checked i) (high_checked i)

theorem sizes {c : Cut → ℝ} (h : Cuts c) (i : Cell) :
    (lower i:ℝ) ≤ scaled (c i.succ) - scaled (c i.castSucc) ∧
    scaled (c i.succ) - scaled (c i.castSucc) ≤ (upper i:ℝ) := by
  have hl := congrArg (Int.cast (R:=ℝ)) (bounds i).2.1
  have hu := congrArg (Int.cast (R:=ℝ)) (bounds i).2.2
  push_cast at hl hu
  rw [hl,hu]
  exact ⟨sub_le_sub (fills h _).1 (fills h _).2,sub_le_sub (fills h _).2 (fills h _).1⟩

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end
