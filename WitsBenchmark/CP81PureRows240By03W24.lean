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

def itemJ240N03 := (xs240.drop 0 |>.take 3)
noncomputable def massJ240N03 : Nat :=
  ((itemJ240N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)

def itemJ243N03 := (xs240.drop 3 |>.take 3)
noncomputable def massJ243N03 : Nat :=
  ((itemJ243N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)

def itemJ246N03 := (xs240.drop 6 |>.take 3)
noncomputable def massJ246N03 : Nat :=
  ((itemJ246N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6985)) 0)

def itemJ249N03 := (xs240.drop 9 |>.take 3)
noncomputable def massJ249N03 : Nat :=
  ((itemJ249N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6987)) 0)

def itemJ252N03 := (xs252.drop 0 |>.take 3)
noncomputable def massJ252N03 : Nat :=
  ((itemJ252N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6989)) 0)

def itemJ255N03 := (xs252.drop 3 |>.take 3)
noncomputable def massJ255N03 : Nat :=
  ((itemJ255N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6991)) 0)

def itemJ258N03 := (xs252.drop 6 |>.take 3)
noncomputable def massJ258N03 : Nat :=
  ((itemJ258N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6994)) 0)

def itemJ261N03 := (xs252.drop 9 |>.take 3)
noncomputable def massJ261N03 : Nat :=
  ((itemJ261N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6997)) 0)

elab "combinedRows240" : term =>
  return Wits.NatLit.splitCells (((xs240 ++ xs252).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)

/-- The density of all 24 rays, at origin 6984. -/
noncomputable def sumRows240 : Nat := combinedRows240
theorem raysAll240 : many 4 6 6984 sumRows240 [(6984,itemJ240N03),
    (6984,itemJ243N03),
    (6985,itemJ246N03),
    (6987,itemJ249N03),
    (6989,itemJ252N03),
    (6991,itemJ255N03),
    (6994,itemJ258N03),
    (6997,itemJ261N03)] = true := manyN_to (by decide +kernel)

theorem okJ240N03 : paired cooling H K 6984 itemJ240N03 = (massJ240N03,true) :=
  (many_ok raysAll240).1 _ (.head _)
theorem okJ243N03 : paired cooling H K 6984 itemJ243N03 = (massJ243N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.head _))
theorem okJ246N03 : paired cooling H K 6985 itemJ246N03 = (massJ246N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ249N03 : paired cooling H K 6987 itemJ249N03 = (massJ249N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ252N03 : paired cooling H K 6989 itemJ252N03 = (massJ252N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ255N03 : paired cooling H K 6991 itemJ255N03 = (massJ255N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ258N03 : paired cooling H K 6994 itemJ258N03 = (massJ258N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ261N03 : paired cooling H K 6997 itemJ261N03 = (massJ261N03,true) :=
  (many_ok raysAll240).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll240 : (((slide7 massJ240N03 6984 + slide7 massJ243N03 6984) + (slide7 massJ246N03 6985 + slide7 massJ249N03 6987)) + ((slide7 massJ252N03 6989 + slide7 massJ255N03 6991) + (slide7 massJ258N03 6994 + slide7 massJ261N03 6997))) = slide7 sumRows240 6984 :=
  sum8 (many_ok raysAll240).2

end Wits.Gaussian.V14.Phase.Light.Packed
