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

def itemJ216N03 := (xs216.drop 0 |>.take 3)
noncomputable def massJ216N03 : Nat :=
  ((itemJ216N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6113)) 0)

def itemJ219N03 := (xs216.drop 3 |>.take 3)
noncomputable def massJ219N03 : Nat :=
  ((itemJ219N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6116)) 0)

def itemJ222N03 := (xs216.drop 6 |>.take 3)
noncomputable def massJ222N03 : Nat :=
  ((itemJ222N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6119)) 0)

def itemJ225N03 := (xs216.drop 9 |>.take 3)
noncomputable def massJ225N03 : Nat :=
  ((itemJ225N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6122)) 0)

def itemJ228N03 := (xs228.drop 0 |>.take 3)
noncomputable def massJ228N03 : Nat :=
  ((itemJ228N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6124)) 0)

def itemJ231N03 := (xs228.drop 3 |>.take 3)
noncomputable def massJ231N03 : Nat :=
  ((itemJ231N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6126)) 0)

def itemJ234N03 := (xs228.drop 6 |>.take 3)
noncomputable def massJ234N03 : Nat :=
  ((itemJ234N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6127)) 0)

def itemJ237N03 := (xs228.drop 9 |>.take 3)
noncomputable def massJ237N03 : Nat :=
  ((itemJ237N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6128)) 0)

elab "combinedRows216" : term =>
  return Wits.NatLit.splitCells (((xs216 ++ xs228).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6113)) 0)

/-- The density of all 24 rays, at origin 6113. -/
noncomputable def sumRows216 : Nat := combinedRows216
theorem raysAll216 : many 5 6 6113 sumRows216 [(6113,itemJ216N03),
    (6116,itemJ219N03),
    (6119,itemJ222N03),
    (6122,itemJ225N03),
    (6124,itemJ228N03),
    (6126,itemJ231N03),
    (6127,itemJ234N03),
    (6128,itemJ237N03)] = true := manyN_to (by decide +kernel)

theorem okJ216N03 : paired cooling H K 6113 itemJ216N03 = (massJ216N03,true) :=
  (many_ok raysAll216).1 _ (.head _)
theorem okJ219N03 : paired cooling H K 6116 itemJ219N03 = (massJ219N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.head _))
theorem okJ222N03 : paired cooling H K 6119 itemJ222N03 = (massJ222N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ225N03 : paired cooling H K 6122 itemJ225N03 = (massJ225N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ228N03 : paired cooling H K 6124 itemJ228N03 = (massJ228N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ231N03 : paired cooling H K 6126 itemJ231N03 = (massJ231N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ234N03 : paired cooling H K 6127 itemJ234N03 = (massJ234N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ237N03 : paired cooling H K 6128 itemJ237N03 = (massJ237N03,true) :=
  (many_ok raysAll216).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll216 : (((slide7 massJ216N03 6113 + slide7 massJ219N03 6116) + (slide7 massJ222N03 6119 + slide7 massJ225N03 6122)) + ((slide7 massJ228N03 6124 + slide7 massJ231N03 6126) + (slide7 massJ234N03 6127 + slide7 massJ237N03 6128))) = slide7 sumRows216 6113 :=
  sum8 (many_ok raysAll216).2

end Wits.Gaussian.V14.Phase.Light.Packed
