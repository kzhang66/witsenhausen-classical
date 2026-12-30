/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower65_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower65_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_29


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_29
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower60_30 : Quote := ⟨60,30,20,1637148536541723392,123801567082332385,609,369,55,135975755870056759296⟩
theorem lower60_30_ok : Good lower60_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower60_30) (h:=575) (by decide +kernel) Acc.Rows40Orders.lower60_30.trialOK_here Acc.Rows40Orders.lower60_30.pricing⟩

def lower65_30 : Quote := ⟨65,30,18,1821615977278819072,87691634217340911,606,346,55,76514219867785101312⟩
theorem lower65_30_ok : Good lower65_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower65_30) (h:=575) (by decide +kernel) Acc.Rows40Orders.lower65_30.trialOK_here Acc.Rows40Orders.lower65_30.pricing⟩

def lower51_29 : Quote := ⟨51,29,22,1637148536541723392,181428067902907721,645,368,61,132618502495620923392⟩
theorem lower51_29_ok : Good lower51_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower51_29) (h:=605) (by decide +kernel) Acc.Rows40Orders.lower51_29.trialOK_here Acc.Rows40Orders.lower51_29.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
