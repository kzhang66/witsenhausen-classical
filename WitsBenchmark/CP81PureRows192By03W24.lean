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

def itemJ192N03 := (xs192.drop 0 |>.take 3)
noncomputable def massJ192N03 : Nat :=
  ((itemJ192N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6097)) 0)

def itemJ195N03 := (xs192.drop 3 |>.take 3)
noncomputable def massJ195N03 : Nat :=
  ((itemJ195N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6097)) 0)

def itemJ198N03 := (xs192.drop 6 |>.take 3)
noncomputable def massJ198N03 : Nat :=
  ((itemJ198N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6098)) 0)

def itemJ201N03 := (xs192.drop 9 |>.take 3)
noncomputable def massJ201N03 : Nat :=
  ((itemJ201N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6100)) 0)

def itemJ204N03 := (xs204.drop 0 |>.take 3)
noncomputable def massJ204N03 : Nat :=
  ((itemJ204N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6102)) 0)

def itemJ207N03 := (xs204.drop 3 |>.take 3)
noncomputable def massJ207N03 : Nat :=
  ((itemJ207N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6105)) 0)

def itemJ210N03 := (xs204.drop 6 |>.take 3)
noncomputable def massJ210N03 : Nat :=
  ((itemJ210N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6107)) 0)

def itemJ213N03 := (xs204.drop 9 |>.take 3)
noncomputable def massJ213N03 : Nat :=
  ((itemJ213N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6110)) 0)

elab "combinedRows192" : term =>
  return Wits.NatLit.splitCells (((xs192 ++ xs204).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6097)) 0)

/-- The density of all 24 rays, at origin 6097. -/
noncomputable def sumRows192 : Nat := combinedRows192
theorem raysAll192 : many 5 6 6097 sumRows192 [(6097,itemJ192N03),
    (6097,itemJ195N03),
    (6098,itemJ198N03),
    (6100,itemJ201N03),
    (6102,itemJ204N03),
    (6105,itemJ207N03),
    (6107,itemJ210N03),
    (6110,itemJ213N03)] = true := manyN_to (by decide +kernel)

theorem okJ192N03 : paired cooling H K 6097 itemJ192N03 = (massJ192N03,true) :=
  (many_ok raysAll192).1 _ (.head _)
theorem okJ195N03 : paired cooling H K 6097 itemJ195N03 = (massJ195N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.head _))
theorem okJ198N03 : paired cooling H K 6098 itemJ198N03 = (massJ198N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ201N03 : paired cooling H K 6100 itemJ201N03 = (massJ201N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ204N03 : paired cooling H K 6102 itemJ204N03 = (massJ204N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ207N03 : paired cooling H K 6105 itemJ207N03 = (massJ207N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ210N03 : paired cooling H K 6107 itemJ210N03 = (massJ210N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ213N03 : paired cooling H K 6110 itemJ213N03 = (massJ213N03,true) :=
  (many_ok raysAll192).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll192 : (((slide7 massJ192N03 6097 + slide7 massJ195N03 6097) + (slide7 massJ198N03 6098 + slide7 massJ201N03 6100)) + ((slide7 massJ204N03 6102 + slide7 massJ207N03 6105) + (slide7 massJ210N03 6107 + slide7 massJ213N03 6110))) = slide7 sumRows192 6097 :=
  sum8 (many_ok raysAll192).2

end Wits.Gaussian.V14.Phase.Light.Packed
