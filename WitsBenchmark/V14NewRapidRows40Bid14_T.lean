/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower70_44


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower70_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_42


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_42
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower70_44 : Quote := ⟨70,44,27,1037629354146162432,130234192197564055,609,359,56,105898025150340399104⟩
theorem lower70_44_ok : Good lower70_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower70_44) (h:=580) (by decide +kernel) Acc.Rows40Orders.lower70_44.trialOK_here Acc.Rows40Orders.lower70_44.pricing⟩

def lower46_42 : Quote := ⟨46,42,39,899278773593340672,308456253297121422,724,343,76,70985569093854257152⟩
theorem lower46_42_ok : Good lower46_42 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower46_42) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower46_42.trialOK_here Acc.Rows40Orders.lower46_42.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
