/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_50


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_50
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_50


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_50
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_50


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_50
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower45_50 : Quote := ⟨45,50,40,922337203685477632,387407515050443724,745,344,80,72782577330947227648⟩
theorem lower45_50_ok : Good lower45_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_50) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower45_50.trialOK_here Acc.Rows40Orders.lower45_50.pricing⟩

def lower47_50 : Quote := ⟨47,50,40,876220343501203712,339176331992026894,733,343,78,70985569093854257152⟩
theorem lower47_50_ok : Good lower47_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_50) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower47_50.trialOK_here Acc.Rows40Orders.lower47_50.pricing⟩

def lower50_50 : Quote := ⟨50,50,40,807045053224792832,282936428095014894,720,337,76,61097845530141564928⟩
theorem lower50_50_ok : Good lower50_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower50_50) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower50_50.trialOK_here Acc.Rows40Orders.lower50_50.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
