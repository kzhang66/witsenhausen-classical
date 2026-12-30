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

def itemJ480N03 := (xs480.drop 0 |>.take 3)
noncomputable def massJ480N03 : Nat :=
  ((itemJ480N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)

def itemJ483N03 := (xs480.drop 3 |>.take 3)
noncomputable def massJ483N03 : Nat :=
  ((itemJ483N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)

def itemJ486N03 := (xs480.drop 6 |>.take 3)
noncomputable def massJ486N03 : Nat :=
  ((itemJ486N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11845)) 0)

def itemJ489N03 := (xs480.drop 9 |>.take 3)
noncomputable def massJ489N03 : Nat :=
  ((itemJ489N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11846)) 0)

def itemJ492N03 := (xs492.drop 0 |>.take 3)
noncomputable def massJ492N03 : Nat :=
  ((itemJ492N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11848)) 0)

def itemJ495N03 := (xs492.drop 3 |>.take 3)
noncomputable def massJ495N03 : Nat :=
  ((itemJ495N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11851)) 0)

def itemJ498N03 := (xs492.drop 6 |>.take 3)
noncomputable def massJ498N03 : Nat :=
  ((itemJ498N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11854)) 0)

def itemJ501N03 := (xs492.drop 9 |>.take 3)
noncomputable def massJ501N03 : Nat :=
  ((itemJ501N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11857)) 0)

elab "combinedRows480" : term =>
  return Wits.NatLit.splitCells (((xs480 ++ xs492).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)

/-- The density of all 24 rays, at origin 11843. -/
noncomputable def sumRows480 : Nat := combinedRows480
theorem raysAll480 : many 0 6 11843 sumRows480 [(11843,itemJ480N03),
    (11843,itemJ483N03),
    (11845,itemJ486N03),
    (11846,itemJ489N03),
    (11848,itemJ492N03),
    (11851,itemJ495N03),
    (11854,itemJ498N03),
    (11857,itemJ501N03)] = true := manyN_to (by decide +kernel)

theorem okJ480N03 : paired cooling H K 11843 itemJ480N03 = (massJ480N03,true) :=
  (many_ok raysAll480).1 _ (.head _)
theorem okJ483N03 : paired cooling H K 11843 itemJ483N03 = (massJ483N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.head _))
theorem okJ486N03 : paired cooling H K 11845 itemJ486N03 = (massJ486N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ489N03 : paired cooling H K 11846 itemJ489N03 = (massJ489N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ492N03 : paired cooling H K 11848 itemJ492N03 = (massJ492N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ495N03 : paired cooling H K 11851 itemJ495N03 = (massJ495N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ498N03 : paired cooling H K 11854 itemJ498N03 = (massJ498N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ501N03 : paired cooling H K 11857 itemJ501N03 = (massJ501N03,true) :=
  (many_ok raysAll480).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll480 : (((slide7 massJ480N03 11843 + slide7 massJ483N03 11843) + (slide7 massJ486N03 11845 + slide7 massJ489N03 11846)) + ((slide7 massJ492N03 11848 + slide7 massJ495N03 11851) + (slide7 massJ498N03 11854 + slide7 massJ501N03 11857))) = slide7 sumRows480 11843 :=
  sum8 (many_ok raysAll480).2

end Wits.Gaussian.V14.Phase.Light.Packed
