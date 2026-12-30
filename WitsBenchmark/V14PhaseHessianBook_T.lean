/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public meta import Lean.Meta.Eval
public meta import Mathlib.Tactic
import WitsBenchmark.V14Names
public import WitsBenchmark.V14PhaseHessianProducts_T
public import WitsBenchmark.CP49Eight_T
public import WitsBenchmark.V13EndPathYComparison_T
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


structure Book where
  gradient : Fin 13 → Fin 48 → Fin 11 → Parts
  weightsQ : Fin 13 → Fin 48 → Fin 11 → Parts
  cut : Fin 11 → Fin 11 → Parts

def sumParts {α : Type*} [Fintype α] (f : α → Parts) : Parts :=
  ⟨∑ j, (f j).lp,∑ j, (f j).ln,∑ j, (f j).hp,∑ j, (f j).hn⟩

def lowZ (p : Parts) : ℤ := (p.lp:ℤ)-p.ln
def highZ (p : Parts) : ℤ := (p.hp:ℤ)-p.hn

def Book.load (b : Book) (k l : Fin 11) : Parts :=
  addRaw (sumParts fun i => sumParts fun j =>
    partsProduct (b.weightsQ i j k) (b.gradient i j l)) (b.cut k l)

def Book.square (b : Book) (k l : Fin 11) : ℕ :=
  ∑ i, ∑ j : Fin 48, (upperMass i).getD j.val 0 *
    (Engine.upper (b.gradient i j k) * Engine.upper (b.gradient i j l))

structure Ledger (b : Book) : Prop where
  gram : ∀ k l, (b.square k l:ℤ) ≤ get11 outerN k l * matrixUnit * massUnit160
  lower : ∀ k l, get11 crossLo k l * matrixUnit ≤ lowZ (b.load k l)
  higher : ∀ k l, highZ (b.load k l) ≤ get11 crossHi k l * matrixUnit

def pads (a : Parts) (x e : ℝ) := bounds a (x-e) ∧ bounds a (x+e)
def pair (a : Parts) (x e : ℝ) := captures a (x-e) ∧ captures a (x+e)

theorem sum_bounds {α : Type*} [Fintype α] {f : α → Parts} {x : α → ℝ}
    (h : ∀ j, bounds (f j) (x j)) :
    bounds (sumParts f) (∑ j, x j) := by
  simp only [bounds,below,above,sumParts,Nat.cast_sum,← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum fun j _ => (h j).1,Finset.sum_le_sum fun j _ => (h j).2⟩

theorem sum_pads {α : Type*} [Fintype α] {f : α → Parts} {x e : α → ℝ}
    (h : ∀ j, pads (f j) (x j) (e j)) :
    pads (sumParts f) (∑ j, x j) (∑ j, e j) := by
  rw [pads,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact ⟨sum_bounds fun j => (h j).1,sum_bounds fun j => (h j).2⟩

theorem add_pads {a b : Parts} {x e y d : ℝ}
    (ha : pads a x e) (hb : pads b y d) : pads (addRaw a b) (x+y) (e+d) := by
  rw [pads,add_sub_add_comm,add_add_add_comm x y e d]
  exact ⟨bounds_add ha.1 hb.1,bounds_add ha.2 hb.2⟩

theorem pair_cap {a : Parts} {x e S : ℝ}
    (h : pair a (x*S) (e*S)) : (|x|+e)*S ≤ Engine.upper a := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,add_mul]
    exact (le_abs_self _).trans (upper_bound h.2)
  rw [abs_of_nonpos hx]
  have he : (-x+e)*S = -(x*S-e*S) := by ring
  rw [he]
  exact (neg_le_abs _).trans (upper_bound h.1)

theorem pair_mul {a b : Parts} {x y m e S : ℝ} (ha : captures a (m*x*S))
    (hb : pair b (y*S) (e*S)) :
    pads (partsProduct a b) (m*(x*y)*S^2) (m*(|x| * e)*S^2) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,pads]
    constructor
    · convert multiply_raw ha hb.1 using 1
      ring
    convert multiply_raw ha hb.2 using 1
    ring
  rw [abs_of_nonpos hx,pads]
  constructor
  · convert multiply_raw ha hb.2 using 1
    ring
  convert multiply_raw ha hb.1 using 1
  ring

end Hessian
end Wits.Gaussian.V14.Phase
