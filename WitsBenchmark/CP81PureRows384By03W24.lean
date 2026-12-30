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

def itemJ384N03 := (xs384.drop 0 |>.take 3)
noncomputable def massJ384N03 : Nat :=
  ((itemJ384N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)

def itemJ387N03 := (xs384.drop 3 |>.take 3)
noncomputable def massJ387N03 : Nat :=
  ((itemJ387N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)

def itemJ390N03 := (xs384.drop 6 |>.take 3)
noncomputable def massJ390N03 : Nat :=
  ((itemJ390N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9737)) 0)

def itemJ393N03 := (xs384.drop 9 |>.take 3)
noncomputable def massJ393N03 : Nat :=
  ((itemJ393N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9739)) 0)

def itemJ396N03 := (xs396.drop 0 |>.take 3)
noncomputable def massJ396N03 : Nat :=
  ((itemJ396N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9741)) 0)

def itemJ399N03 := (xs396.drop 3 |>.take 3)
noncomputable def massJ399N03 : Nat :=
  ((itemJ399N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9743)) 0)

def itemJ402N03 := (xs396.drop 6 |>.take 3)
noncomputable def massJ402N03 : Nat :=
  ((itemJ402N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9746)) 0)

def itemJ405N03 := (xs396.drop 9 |>.take 3)
noncomputable def massJ405N03 : Nat :=
  ((itemJ405N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9749)) 0)

elab "combinedRows384" : term =>
  return Wits.NatLit.splitCells (((xs384 ++ xs396).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)

/-- The density of all 24 rays, at origin 9736. -/
noncomputable def sumRows384 : Nat := combinedRows384
theorem raysAll384 : many 1 7 9736 sumRows384 [(9736,itemJ384N03),
    (9736,itemJ387N03),
    (9737,itemJ390N03),
    (9739,itemJ393N03),
    (9741,itemJ396N03),
    (9743,itemJ399N03),
    (9746,itemJ402N03),
    (9749,itemJ405N03)] = true := manyN_to (by decide +kernel)

theorem okJ384N03 : paired cooling H K 9736 itemJ384N03 = (massJ384N03,true) :=
  (many_ok raysAll384).1 _ (.head _)
theorem okJ387N03 : paired cooling H K 9736 itemJ387N03 = (massJ387N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.head _))
theorem okJ390N03 : paired cooling H K 9737 itemJ390N03 = (massJ390N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ393N03 : paired cooling H K 9739 itemJ393N03 = (massJ393N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ396N03 : paired cooling H K 9741 itemJ396N03 = (massJ396N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ399N03 : paired cooling H K 9743 itemJ399N03 = (massJ399N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ402N03 : paired cooling H K 9746 itemJ402N03 = (massJ402N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ405N03 : paired cooling H K 9749 itemJ405N03 = (massJ405N03,true) :=
  (many_ok raysAll384).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll384 : (((slide7 massJ384N03 9736 + slide7 massJ387N03 9736) + (slide7 massJ390N03 9737 + slide7 massJ393N03 9739)) + ((slide7 massJ396N03 9741 + slide7 massJ399N03 9743) + (slide7 massJ402N03 9746 + slide7 massJ405N03 9749))) = slide7 sumRows384 9736 :=
  sum8 (many_ok raysAll384).2

end Wits.Gaussian.V14.Phase.Light.Packed
