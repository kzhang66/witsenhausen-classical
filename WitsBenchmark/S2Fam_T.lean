/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E18Grid
public import WitsBenchmark.E18Vary
public import WitsBenchmark.CP67Derivative_T
public import WitsBenchmark.CP48Integrated_T
public import WitsBenchmark.BpDef
@[expose] public section

/-! Layer 'tables', part 18: the results in the form that the layer 'outputs' uses: `g.grid`, `g.gridTotal`, `RowPoly`. -/
set_option autoImplicit false
namespace Wits.Gaussian.V14.Interpolation.NodeEval.Tabs
open Finset V13.FixedPath V13.Flow
open Bernstein.Tables (cutPos cutVel density blend Family)
open Bernstein.Tables.Family (ok centerRange)


theorem finRange_sum {m : ℕ} (f : Fin m → ℝ) : ((List.finRange m).reverse.map f).sum = ∑ i, f i := by
  rw [List.map_reverse,List.sum_reverse,←List.ofFn_eq_map,List.sum_ofFn]

variable {m n : ℕ} {D B : ℝ} {g : Family m}



/-- The constant between the sums of the evaluator and `gridTotal`; it is `20 π`. -/
noncomputable def scaleT : ℝ := 10/Bernstein.Arithmetic.unit*(1/unitFactor)








end Wits.Gaussian.V14.Interpolation.NodeEval.Tabs
