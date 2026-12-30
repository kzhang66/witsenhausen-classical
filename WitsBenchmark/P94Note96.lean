/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.P94Sheet96All
public import WitsBenchmark.BWP94Span96_M
public import WitsBenchmark.P94Sheet96R_F
public import WitsBenchmark.P94Covered96
public import WitsBenchmark.P94Voucher
@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B96
theorem note96 : Voucher 96 :=
  ⟨A,bill,126,locked,routes,paid,by decide +kernel,span96,Debit.covered96⟩
end Wits.Gaussian.V14.P1B94.Isolated
