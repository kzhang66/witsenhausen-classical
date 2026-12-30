/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.P94Covered105
public import WitsBenchmark.P94Sheet104All
public import WitsBenchmark.BWP94Span104_M
public import WitsBenchmark.P94Sheet104R_F
public import WitsBenchmark.P94Voucher
@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B104
theorem note105 : Voucher 105 :=
  ⟨A,bill,133,locked,routes,paid,by decide +kernel,span105,Debit.covered105⟩
end Wits.Gaussian.V14.P1B94.Isolated
