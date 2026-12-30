/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_33


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_33


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_31


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_31
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower50_33 : Quote := ⟨50,33,28,1268213655067532032,217814873697043627,670,355,66,95820495652119838720⟩
theorem lower50_33_ok : Good lower50_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower50_33) (h:=630) (by decide +kernel) Acc.Rows40Orders.lower50_33.trialOK_here Acc.Rows40Orders.lower50_33.pricing⟩

def lower52_33 : Quote := ⟨52,33,27,1291272085159668992,195800148144573161,659,357,64,100733317519483305984⟩
theorem lower52_33_ok : Good lower52_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower52_33) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower52_33.trialOK_here Acc.Rows40Orders.lower52_33.pricing⟩

def lower48_31 : Quote := ⟨48,31,26,1406564235620353792,236850821623275040,667,365,65,123035951856966811648⟩
theorem lower48_31_ok : Good lower48_31 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_31) (h:=625) (by decide +kernel) Acc.Rows40Orders.lower48_31.trialOK_here Acc.Rows40Orders.lower48_31.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
