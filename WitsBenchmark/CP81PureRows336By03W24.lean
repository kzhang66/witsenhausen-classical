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

def itemJ336N03 := (xs336.drop 0 |>.take 3)
noncomputable def massJ336N03 : Nat :=
  ((itemJ336N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)

def itemJ339N03 := (xs336.drop 3 |>.take 3)
noncomputable def massJ339N03 : Nat :=
  ((itemJ339N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)

def itemJ342N03 := (xs336.drop 6 |>.take 3)
noncomputable def massJ342N03 : Nat :=
  ((itemJ342N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8782)) 0)

def itemJ345N03 := (xs336.drop 9 |>.take 3)
noncomputable def massJ345N03 : Nat :=
  ((itemJ345N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8784)) 0)

def itemJ348N03 := (xs348.drop 0 |>.take 3)
noncomputable def massJ348N03 : Nat :=
  ((itemJ348N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8786)) 0)

def itemJ351N03 := (xs348.drop 3 |>.take 3)
noncomputable def massJ351N03 : Nat :=
  ((itemJ351N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8788)) 0)

def itemJ354N03 := (xs348.drop 6 |>.take 3)
noncomputable def massJ354N03 : Nat :=
  ((itemJ354N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8791)) 0)

def itemJ357N03 := (xs348.drop 9 |>.take 3)
noncomputable def massJ357N03 : Nat :=
  ((itemJ357N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8794)) 0)

elab "combinedRows336" : term =>
  return Wits.NatLit.splitCells (((xs336 ++ xs348).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)

/-- The density of all 24 rays, at origin 8781. -/
noncomputable def sumRows336 : Nat := combinedRows336
theorem raysAll336 : many 2 7 8781 sumRows336 [(8781,itemJ336N03),
    (8781,itemJ339N03),
    (8782,itemJ342N03),
    (8784,itemJ345N03),
    (8786,itemJ348N03),
    (8788,itemJ351N03),
    (8791,itemJ354N03),
    (8794,itemJ357N03)] = true := manyN_to (by decide +kernel)

theorem okJ336N03 : paired cooling H K 8781 itemJ336N03 = (massJ336N03,true) :=
  (many_ok raysAll336).1 _ (.head _)
theorem okJ339N03 : paired cooling H K 8781 itemJ339N03 = (massJ339N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.head _))
theorem okJ342N03 : paired cooling H K 8782 itemJ342N03 = (massJ342N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ345N03 : paired cooling H K 8784 itemJ345N03 = (massJ345N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ348N03 : paired cooling H K 8786 itemJ348N03 = (massJ348N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ351N03 : paired cooling H K 8788 itemJ351N03 = (massJ351N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ354N03 : paired cooling H K 8791 itemJ354N03 = (massJ354N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ357N03 : paired cooling H K 8794 itemJ357N03 = (massJ357N03,true) :=
  (many_ok raysAll336).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll336 : (((slide7 massJ336N03 8781 + slide7 massJ339N03 8781) + (slide7 massJ342N03 8782 + slide7 massJ345N03 8784)) + ((slide7 massJ348N03 8786 + slide7 massJ351N03 8788) + (slide7 massJ354N03 8791 + slide7 massJ357N03 8794))) = slide7 sumRows336 8781 :=
  sum8 (many_ok raysAll336).2

end Wits.Gaussian.V14.Phase.Light.Packed
