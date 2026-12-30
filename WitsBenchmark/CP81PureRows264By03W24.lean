/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81Split
public import WitsBenchmark.CP81Narrow
public meta import WitsBenchmark.CP81Light_M
public meta import WitsBenchmark.CP81PureTable
public meta import WitsBenchmark.CP81Split
public meta import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatSplit
@[expose] public section

namespace Wits.Gaussian.V14.Phase.Light.Packed
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false

def itemJ264N03 := (xs264.drop 0 |>.take 3)
noncomputable def massJ264N03 : Nat :=
  ((itemJ264N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7000)) 0)

def itemJ267N03 := (xs264.drop 3 |>.take 3)
noncomputable def massJ267N03 : Nat :=
  ((itemJ267N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7003)) 0)

def itemJ270N03 := (xs264.drop 6 |>.take 3)
noncomputable def massJ270N03 : Nat :=
  ((itemJ270N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7006)) 0)

def itemJ273N03 := (xs264.drop 9 |>.take 3)
noncomputable def massJ273N03 : Nat :=
  ((itemJ273N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7009)) 0)

def itemJ276N03 := (xs276.drop 0 |>.take 3)
noncomputable def massJ276N03 : Nat :=
  ((itemJ276N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7011)) 0)

def itemJ279N03 := (xs276.drop 3 |>.take 3)
noncomputable def massJ279N03 : Nat :=
  ((itemJ279N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7013)) 0)

def itemJ282N03 := (xs276.drop 6 |>.take 3)
noncomputable def massJ282N03 : Nat :=
  ((itemJ282N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7014)) 0)

def itemJ285N03 := (xs276.drop 9 |>.take 3)
noncomputable def massJ285N03 : Nat :=
  ((itemJ285N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7015)) 0)

elab "combinedRows264" : term =>
  return Wits.NatLit.splitCells (((xs264 ++ xs276).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7000)) 0)

/-- The density of all 24 rays, at origin 7000. -/
noncomputable def sumRows264 : Nat := combinedRows264
theorem raysAll264 : many 4 6 7000 sumRows264 [(7000,itemJ264N03),
    (7003,itemJ267N03),
    (7006,itemJ270N03),
    (7009,itemJ273N03),
    (7011,itemJ276N03),
    (7013,itemJ279N03),
    (7014,itemJ282N03),
    (7015,itemJ285N03)] = true := manyN_to (by decide +kernel)

theorem okJ264N03 : paired cooling H K 7000 itemJ264N03 = (massJ264N03,true) :=
  (many_ok raysAll264).1 _ (.head _)
theorem okJ267N03 : paired cooling H K 7003 itemJ267N03 = (massJ267N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.head _))
theorem okJ270N03 : paired cooling H K 7006 itemJ270N03 = (massJ270N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ273N03 : paired cooling H K 7009 itemJ273N03 = (massJ273N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ276N03 : paired cooling H K 7011 itemJ276N03 = (massJ276N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ279N03 : paired cooling H K 7013 itemJ279N03 = (massJ279N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ282N03 : paired cooling H K 7014 itemJ282N03 = (massJ282N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ285N03 : paired cooling H K 7015 itemJ285N03 = (massJ285N03,true) :=
  (many_ok raysAll264).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll264 : (((slide7 massJ264N03 7000 + slide7 massJ267N03 7003) + (slide7 massJ270N03 7006 + slide7 massJ273N03 7009)) + ((slide7 massJ276N03 7011 + slide7 massJ279N03 7013) + (slide7 massJ282N03 7014 + slide7 massJ285N03 7015))) = slide7 sumRows264 7000 :=
  sum8 (many_ok raysAll264).2

end Wits.Gaussian.V14.Phase.Light.Packed
