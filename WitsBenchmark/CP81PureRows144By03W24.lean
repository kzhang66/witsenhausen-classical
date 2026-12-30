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

def itemJ144N03 := (xs144.drop 0 |>.take 3)
noncomputable def massJ144N03 : Nat :=
  ((itemJ144N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5186)) 0)

def itemJ147N03 := (xs144.drop 3 |>.take 3)
noncomputable def massJ147N03 : Nat :=
  ((itemJ147N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5187)) 0)

def itemJ150N03 := (xs144.drop 6 |>.take 3)
noncomputable def massJ150N03 : Nat :=
  ((itemJ150N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5188)) 0)

def itemJ153N03 := (xs144.drop 9 |>.take 3)
noncomputable def massJ153N03 : Nat :=
  ((itemJ153N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5189)) 0)

def itemJ156N03 := (xs156.drop 0 |>.take 3)
noncomputable def massJ156N03 : Nat :=
  ((itemJ156N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5192)) 0)

def itemJ159N03 := (xs156.drop 3 |>.take 3)
noncomputable def massJ159N03 : Nat :=
  ((itemJ159N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5194)) 0)

def itemJ162N03 := (xs156.drop 6 |>.take 3)
noncomputable def massJ162N03 : Nat :=
  ((itemJ162N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5197)) 0)

def itemJ165N03 := (xs156.drop 9 |>.take 3)
noncomputable def massJ165N03 : Nat :=
  ((itemJ165N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5200)) 0)

elab "combinedRows144" : term =>
  return Wits.NatLit.splitCells (((xs144 ++ xs156).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5186)) 0)

/-- The density of all 24 rays, at origin 5186. -/
noncomputable def sumRows144 : Nat := combinedRows144
theorem raysAll144 : many 5 7 5186 sumRows144 [(5186,itemJ144N03),
    (5187,itemJ147N03),
    (5188,itemJ150N03),
    (5189,itemJ153N03),
    (5192,itemJ156N03),
    (5194,itemJ159N03),
    (5197,itemJ162N03),
    (5200,itemJ165N03)] = true := manyN_to (by decide +kernel)

theorem okJ144N03 : paired cooling H K 5186 itemJ144N03 = (massJ144N03,true) :=
  (many_ok raysAll144).1 _ (.head _)
theorem okJ147N03 : paired cooling H K 5187 itemJ147N03 = (massJ147N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.head _))
theorem okJ150N03 : paired cooling H K 5188 itemJ150N03 = (massJ150N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ153N03 : paired cooling H K 5189 itemJ153N03 = (massJ153N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ156N03 : paired cooling H K 5192 itemJ156N03 = (massJ156N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ159N03 : paired cooling H K 5194 itemJ159N03 = (massJ159N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ162N03 : paired cooling H K 5197 itemJ162N03 = (massJ162N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ165N03 : paired cooling H K 5200 itemJ165N03 = (massJ165N03,true) :=
  (many_ok raysAll144).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll144 : (((slide7 massJ144N03 5186 + slide7 massJ147N03 5187) + (slide7 massJ150N03 5188 + slide7 massJ153N03 5189)) + ((slide7 massJ156N03 5192 + slide7 massJ159N03 5194) + (slide7 massJ162N03 5197 + slide7 massJ165N03 5200))) = slide7 sumRows144 5186 :=
  sum8 (many_ok raysAll144).2

end Wits.Gaussian.V14.Phase.Light.Packed
