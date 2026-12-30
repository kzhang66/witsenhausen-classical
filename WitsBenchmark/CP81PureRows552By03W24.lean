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

def itemJ552N03 := (xs552.drop 0 |>.take 3)
noncomputable def massJ552N03 : Nat :=
  ((itemJ552N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13026)) 0)

def itemJ555N03 := (xs552.drop 3 |>.take 3)
noncomputable def massJ555N03 : Nat :=
  ((itemJ555N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13028)) 0)

def itemJ558N03 := (xs552.drop 6 |>.take 3)
noncomputable def massJ558N03 : Nat :=
  ((itemJ558N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13029)) 0)

def itemJ561N03 := (xs552.drop 9 |>.take 3)
noncomputable def massJ561N03 : Nat :=
  ((itemJ561N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13030)) 0)

def itemJ564N03 := (xs564.drop 0 |>.take 3)
noncomputable def massJ564N03 : Nat :=
  ((itemJ564N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13031)) 0)

def itemJ567N03 := (xs564.drop 3 |>.take 3)
noncomputable def massJ567N03 : Nat :=
  ((itemJ567N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13032)) 0)

def itemJ570N03 := (xs564.drop 6 |>.take 3)
noncomputable def massJ570N03 : Nat :=
  ((itemJ570N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13033)) 0)

def itemJ573N03 := (xs564.drop 9 |>.take 3)
noncomputable def massJ573N03 : Nat :=
  ((itemJ573N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13033)) 0)

elab "combinedRows552" : term =>
  return Wits.NatLit.splitCells (((xs552 ++ xs564).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13026)) 0)

/-- The density of all 24 rays, at origin 13026. -/
noncomputable def sumRows552 : Nat := combinedRows552
theorem raysAll552 : many 0 5 13026 sumRows552 [(13026,itemJ552N03),
    (13028,itemJ555N03),
    (13029,itemJ558N03),
    (13030,itemJ561N03),
    (13031,itemJ564N03),
    (13032,itemJ567N03),
    (13033,itemJ570N03),
    (13033,itemJ573N03)] = true := manyN_to (by decide +kernel)

theorem okJ552N03 : paired cooling H K 13026 itemJ552N03 = (massJ552N03,true) :=
  (many_ok raysAll552).1 _ (.head _)
theorem okJ555N03 : paired cooling H K 13028 itemJ555N03 = (massJ555N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.head _))
theorem okJ558N03 : paired cooling H K 13029 itemJ558N03 = (massJ558N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ561N03 : paired cooling H K 13030 itemJ561N03 = (massJ561N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ564N03 : paired cooling H K 13031 itemJ564N03 = (massJ564N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ567N03 : paired cooling H K 13032 itemJ567N03 = (massJ567N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ570N03 : paired cooling H K 13033 itemJ570N03 = (massJ570N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ573N03 : paired cooling H K 13033 itemJ573N03 = (massJ573N03,true) :=
  (many_ok raysAll552).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll552 : (((slide7 massJ552N03 13026 + slide7 massJ555N03 13028) + (slide7 massJ558N03 13029 + slide7 massJ561N03 13030)) + ((slide7 massJ564N03 13031 + slide7 massJ567N03 13032) + (slide7 massJ570N03 13033 + slide7 massJ573N03 13033))) = slide7 sumRows552 13026 :=
  sum8 (many_ok raysAll552).2

end Wits.Gaussian.V14.Phase.Light.Packed
