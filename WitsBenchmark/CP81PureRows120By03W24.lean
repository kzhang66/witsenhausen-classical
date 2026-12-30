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

def itemJ120N03 := (xs120.drop 0 |>.take 3)
noncomputable def massJ120N03 : Nat :=
  ((itemJ120N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4248)) 0)

def itemJ123N03 := (xs120.drop 3 |>.take 3)
noncomputable def massJ123N03 : Nat :=
  ((itemJ123N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4251)) 0)

def itemJ126N03 := (xs120.drop 6 |>.take 3)
noncomputable def massJ126N03 : Nat :=
  ((itemJ126N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4254)) 0)

def itemJ129N03 := (xs120.drop 9 |>.take 3)
noncomputable def massJ129N03 : Nat :=
  ((itemJ129N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4257)) 0)

def itemJ132N03 := (xs132.drop 0 |>.take 3)
noncomputable def massJ132N03 : Nat :=
  ((itemJ132N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4259)) 0)

def itemJ135N03 := (xs132.drop 3 |>.take 3)
noncomputable def massJ135N03 : Nat :=
  ((itemJ135N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4261)) 0)

def itemJ138N03 := (xs132.drop 6 |>.take 3)
noncomputable def massJ138N03 : Nat :=
  ((itemJ138N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4262)) 0)

def itemJ141N03 := (xs132.drop 9 |>.take 3)
noncomputable def massJ141N03 : Nat :=
  ((itemJ141N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4263)) 0)

elab "combinedRows120" : term =>
  return Wits.NatLit.splitCells (((xs120 ++ xs132).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4248)) 0)

/-- The density of all 24 rays, at origin 4248. -/
noncomputable def sumRows120 : Nat := combinedRows120
theorem raysAll120 : many 6 7 4248 sumRows120 [(4248,itemJ120N03),
    (4251,itemJ123N03),
    (4254,itemJ126N03),
    (4257,itemJ129N03),
    (4259,itemJ132N03),
    (4261,itemJ135N03),
    (4262,itemJ138N03),
    (4263,itemJ141N03)] = true := manyN_to (by decide +kernel)

theorem okJ120N03 : paired cooling H K 4248 itemJ120N03 = (massJ120N03,true) :=
  (many_ok raysAll120).1 _ (.head _)
theorem okJ123N03 : paired cooling H K 4251 itemJ123N03 = (massJ123N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.head _))
theorem okJ126N03 : paired cooling H K 4254 itemJ126N03 = (massJ126N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ129N03 : paired cooling H K 4257 itemJ129N03 = (massJ129N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ132N03 : paired cooling H K 4259 itemJ132N03 = (massJ132N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ135N03 : paired cooling H K 4261 itemJ135N03 = (massJ135N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ138N03 : paired cooling H K 4262 itemJ138N03 = (massJ138N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ141N03 : paired cooling H K 4263 itemJ141N03 = (massJ141N03,true) :=
  (many_ok raysAll120).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll120 : (((slide7 massJ120N03 4248 + slide7 massJ123N03 4251) + (slide7 massJ126N03 4254 + slide7 massJ129N03 4257)) + ((slide7 massJ132N03 4259 + slide7 massJ135N03 4261) + (slide7 massJ138N03 4262 + slide7 massJ141N03 4263))) = slide7 sumRows120 4248 :=
  sum8 (many_ok raysAll120).2

end Wits.Gaussian.V14.Phase.Light.Packed
