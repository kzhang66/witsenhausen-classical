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

def itemJ360N03 := (xs360.drop 0 |>.take 3)
noncomputable def massJ360N03 : Nat :=
  ((itemJ360N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8797)) 0)

def itemJ363N03 := (xs360.drop 3 |>.take 3)
noncomputable def massJ363N03 : Nat :=
  ((itemJ363N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8800)) 0)

def itemJ366N03 := (xs360.drop 6 |>.take 3)
noncomputable def massJ366N03 : Nat :=
  ((itemJ366N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8803)) 0)

def itemJ369N03 := (xs360.drop 9 |>.take 3)
noncomputable def massJ369N03 : Nat :=
  ((itemJ369N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8806)) 0)

def itemJ372N03 := (xs372.drop 0 |>.take 3)
noncomputable def massJ372N03 : Nat :=
  ((itemJ372N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8808)) 0)

def itemJ375N03 := (xs372.drop 3 |>.take 3)
noncomputable def massJ375N03 : Nat :=
  ((itemJ375N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8810)) 0)

def itemJ378N03 := (xs372.drop 6 |>.take 3)
noncomputable def massJ378N03 : Nat :=
  ((itemJ378N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8812)) 0)

def itemJ381N03 := (xs372.drop 9 |>.take 3)
noncomputable def massJ381N03 : Nat :=
  ((itemJ381N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8812)) 0)

elab "combinedRows360" : term =>
  return Wits.NatLit.splitCells (((xs360 ++ xs372).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8797)) 0)

/-- The density of all 24 rays, at origin 8797. -/
noncomputable def sumRows360 : Nat := combinedRows360
theorem raysAll360 : many 2 7 8797 sumRows360 [(8797,itemJ360N03),
    (8800,itemJ363N03),
    (8803,itemJ366N03),
    (8806,itemJ369N03),
    (8808,itemJ372N03),
    (8810,itemJ375N03),
    (8812,itemJ378N03),
    (8812,itemJ381N03)] = true := manyN_to (by decide +kernel)

theorem okJ360N03 : paired cooling H K 8797 itemJ360N03 = (massJ360N03,true) :=
  (many_ok raysAll360).1 _ (.head _)
theorem okJ363N03 : paired cooling H K 8800 itemJ363N03 = (massJ363N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.head _))
theorem okJ366N03 : paired cooling H K 8803 itemJ366N03 = (massJ366N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ369N03 : paired cooling H K 8806 itemJ369N03 = (massJ369N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ372N03 : paired cooling H K 8808 itemJ372N03 = (massJ372N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ375N03 : paired cooling H K 8810 itemJ375N03 = (massJ375N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ378N03 : paired cooling H K 8812 itemJ378N03 = (massJ378N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ381N03 : paired cooling H K 8812 itemJ381N03 = (massJ381N03,true) :=
  (many_ok raysAll360).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll360 : (((slide7 massJ360N03 8797 + slide7 massJ363N03 8800) + (slide7 massJ366N03 8803 + slide7 massJ369N03 8806)) + ((slide7 massJ372N03 8808 + slide7 massJ375N03 8810) + (slide7 massJ378N03 8812 + slide7 massJ381N03 8812))) = slide7 sumRows360 8797 :=
  sum8 (many_ok raysAll360).2

end Wits.Gaussian.V14.Phase.Light.Packed
