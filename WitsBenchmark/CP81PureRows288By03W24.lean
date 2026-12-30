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

def itemJ288N03 := (xs288.drop 0 |>.take 3)
noncomputable def massJ288N03 : Nat :=
  ((itemJ288N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7870)) 0)

def itemJ291N03 := (xs288.drop 3 |>.take 3)
noncomputable def massJ291N03 : Nat :=
  ((itemJ291N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7871)) 0)

def itemJ294N03 := (xs288.drop 6 |>.take 3)
noncomputable def massJ294N03 : Nat :=
  ((itemJ294N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7872)) 0)

def itemJ297N03 := (xs288.drop 9 |>.take 3)
noncomputable def massJ297N03 : Nat :=
  ((itemJ297N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7873)) 0)

def itemJ300N03 := (xs300.drop 0 |>.take 3)
noncomputable def massJ300N03 : Nat :=
  ((itemJ300N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7875)) 0)

def itemJ303N03 := (xs300.drop 3 |>.take 3)
noncomputable def massJ303N03 : Nat :=
  ((itemJ303N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7878)) 0)

def itemJ306N03 := (xs300.drop 6 |>.take 3)
noncomputable def massJ306N03 : Nat :=
  ((itemJ306N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7881)) 0)

def itemJ309N03 := (xs300.drop 9 |>.take 3)
noncomputable def massJ309N03 : Nat :=
  ((itemJ309N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7884)) 0)

elab "combinedRows288" : term =>
  return Wits.NatLit.splitCells (((xs288 ++ xs300).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7870)) 0)

/-- The density of all 24 rays, at origin 7870. -/
noncomputable def sumRows288 : Nat := combinedRows288
theorem raysAll288 : many 3 6 7870 sumRows288 [(7870,itemJ288N03),
    (7871,itemJ291N03),
    (7872,itemJ294N03),
    (7873,itemJ297N03),
    (7875,itemJ300N03),
    (7878,itemJ303N03),
    (7881,itemJ306N03),
    (7884,itemJ309N03)] = true := manyN_to (by decide +kernel)

theorem okJ288N03 : paired cooling H K 7870 itemJ288N03 = (massJ288N03,true) :=
  (many_ok raysAll288).1 _ (.head _)
theorem okJ291N03 : paired cooling H K 7871 itemJ291N03 = (massJ291N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.head _))
theorem okJ294N03 : paired cooling H K 7872 itemJ294N03 = (massJ294N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ297N03 : paired cooling H K 7873 itemJ297N03 = (massJ297N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ300N03 : paired cooling H K 7875 itemJ300N03 = (massJ300N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ303N03 : paired cooling H K 7878 itemJ303N03 = (massJ303N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ306N03 : paired cooling H K 7881 itemJ306N03 = (massJ306N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ309N03 : paired cooling H K 7884 itemJ309N03 = (massJ309N03,true) :=
  (many_ok raysAll288).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll288 : (((slide7 massJ288N03 7870 + slide7 massJ291N03 7871) + (slide7 massJ294N03 7872 + slide7 massJ297N03 7873)) + ((slide7 massJ300N03 7875 + slide7 massJ303N03 7878) + (slide7 massJ306N03 7881 + slide7 massJ309N03 7884))) = slide7 sumRows288 7870 :=
  sum8 (many_ok raysAll288).2

end Wits.Gaussian.V14.Phase.Light.Packed
