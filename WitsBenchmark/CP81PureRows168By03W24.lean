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

def itemJ168N03 := (xs168.drop 0 |>.take 3)
noncomputable def massJ168N03 : Nat :=
  ((itemJ168N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5203)) 0)

def itemJ171N03 := (xs168.drop 3 |>.take 3)
noncomputable def massJ171N03 : Nat :=
  ((itemJ171N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5206)) 0)

def itemJ174N03 := (xs168.drop 6 |>.take 3)
noncomputable def massJ174N03 : Nat :=
  ((itemJ174N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5209)) 0)

def itemJ177N03 := (xs168.drop 9 |>.take 3)
noncomputable def massJ177N03 : Nat :=
  ((itemJ177N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5212)) 0)

def itemJ180N03 := (xs180.drop 0 |>.take 3)
noncomputable def massJ180N03 : Nat :=
  ((itemJ180N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5214)) 0)

def itemJ183N03 := (xs180.drop 3 |>.take 3)
noncomputable def massJ183N03 : Nat :=
  ((itemJ183N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5216)) 0)

def itemJ186N03 := (xs180.drop 6 |>.take 3)
noncomputable def massJ186N03 : Nat :=
  ((itemJ186N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5217)) 0)

def itemJ189N03 := (xs180.drop 9 |>.take 3)
noncomputable def massJ189N03 : Nat :=
  ((itemJ189N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5218)) 0)

elab "combinedRows168" : term =>
  return Wits.NatLit.splitCells (((xs168 ++ xs180).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5203)) 0)

/-- The density of all 24 rays, at origin 5203. -/
noncomputable def sumRows168 : Nat := combinedRows168
theorem raysAll168 : many 5 7 5203 sumRows168 [(5203,itemJ168N03),
    (5206,itemJ171N03),
    (5209,itemJ174N03),
    (5212,itemJ177N03),
    (5214,itemJ180N03),
    (5216,itemJ183N03),
    (5217,itemJ186N03),
    (5218,itemJ189N03)] = true := manyN_to (by decide +kernel)

theorem okJ168N03 : paired cooling H K 5203 itemJ168N03 = (massJ168N03,true) :=
  (many_ok raysAll168).1 _ (.head _)
theorem okJ171N03 : paired cooling H K 5206 itemJ171N03 = (massJ171N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.head _))
theorem okJ174N03 : paired cooling H K 5209 itemJ174N03 = (massJ174N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ177N03 : paired cooling H K 5212 itemJ177N03 = (massJ177N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ180N03 : paired cooling H K 5214 itemJ180N03 = (massJ180N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ183N03 : paired cooling H K 5216 itemJ183N03 = (massJ183N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ186N03 : paired cooling H K 5217 itemJ186N03 = (massJ186N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ189N03 : paired cooling H K 5218 itemJ189N03 = (massJ189N03,true) :=
  (many_ok raysAll168).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll168 : (((slide7 massJ168N03 5203 + slide7 massJ171N03 5206) + (slide7 massJ174N03 5209 + slide7 massJ177N03 5212)) + ((slide7 massJ180N03 5214 + slide7 massJ183N03 5216) + (slide7 massJ186N03 5217 + slide7 massJ189N03 5218))) = slide7 sumRows168 5203 :=
  sum8 (many_ok raysAll168).2

end Wits.Gaussian.V14.Phase.Light.Packed
