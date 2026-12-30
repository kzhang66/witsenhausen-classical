/- Toolchain port of an existing v14 module; statements unchanged. -/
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
public import WitsBenchmark.V14PhaseNodeCap_T
public import WitsBenchmark.V14PhaseEllipsePaddedSeams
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

open V11 V13.Flow
namespace Ellipse

variable {θ x a : ℝ} {v : Fin 14 → ℝ}

/-- Finite 125-mesh inequalities, without any integrals or derivatives of
observation functions. The terms at source nodes and cuts include explicit
allowances for the analysis above. -/
structure GridEnclosures (θ : ℝ) (v w : Fin 14 → ℝ) : Prop where
  gradient : ∀ k l, nodeForm barMass (rawUpper θ v w) k l ≤ valueMat (get11 outerN) k l
  cross : ∀ k l, valueMat (get11 crossLo) k l ≤ rawCross θ v w k l-crossPad θ v k l ∧
    rawCross θ v w k l + crossPad θ v k l ≤ valueMat (get11 crossHi) k l

theorem padded_inclusion (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) x)
    (hh : GridEnclosures θ (along v x) (along v a)) :
    Nonempty (NodeInclusion θ v x a) := by
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  have hhx := along_small hv hx
  have hha := along_small hv ha'
  let V := along v x
  let W := along v a
  refine ⟨{ wt := weights θ V
            g := exactNodes θ V W
            γ := rawUpper θ V W
            trueGram := bodyMatrix θ V W true
            trueCross := fun k l => bodyMatrix θ V W false k l + seamMatrix θ V W k l
            sampled := fun k l => sampleMatrix θ V W false k l + seamMatrix θ V W k l
            weights_lo := fun i j => (moved_node_cap ht hhx i j).1.le
            weights_hi := fun i j => (moved_node_cap ht hhx i j).2
            node_upper := raw_node_upper ht hhx hha
            sum_upper := hh.gradient
            cross_interval := ?_
            energy := response_identity ht hv h₇ ha' x
            cross := cross_identity ht hv h₇ ha' x
            errorGram := contribution_pad ht hhx hha true
            errorCross := ?_ }⟩
  · intro k l
    obtain ⟨hl,hu⟩ := hh.cross k l
    obtain ⟨h₁,h₂⟩ := abs_le.mp (cross_padding ht hhx hha k l)
    dsimp only [V,W]
    constructor <;> linarith only [hl,hu,h₁,h₂]
  intro k l
  rw [add_sub_add_right_eq_sub]
  exact contribution_pad ht hhx hha false k l

theorem all_inclusions_of_grid (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) x,
      GridEnclosures θ (along v x) (along v a)) : allInclusions θ v :=
  fun x hx a ha => padded_inclusion ht hv h₇ hx ha (hh x hx a ha)

end Ellipse

end Wits.Gaussian.V14.Phase
