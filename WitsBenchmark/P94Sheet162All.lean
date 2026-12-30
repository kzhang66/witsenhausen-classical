/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Lean
public import Mathlib.Tactic.Ring
public meta import Lean
public meta import Lean.Elab.Command
import WitsBenchmark.V14Names
public import WitsBenchmark.P94Sheet162P0_F_M
@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 12 3 (join (f:=(fun h => (A.b h).approved bill)) 8 4 (join (f:=(fun h => (A.b h).approved bill)) 4 4 (join (f:=(fun h => (A.b h).approved bill)) 0 4 (by rfl) pay0) pay4) pay8) pay12)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
