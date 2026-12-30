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

def itemJ456N03 := (xs456.drop 0 |>.take 3)
noncomputable def massJ456N03 : Nat :=
  ((itemJ456N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10769)) 0)

def itemJ459N03 := (xs456.drop 3 |>.take 3)
noncomputable def massJ459N03 : Nat :=
  ((itemJ459N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10772)) 0)

def itemJ462N03 := (xs456.drop 6 |>.take 3)
noncomputable def massJ462N03 : Nat :=
  ((itemJ462N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10775)) 0)

def itemJ465N03 := (xs456.drop 9 |>.take 3)
noncomputable def massJ465N03 : Nat :=
  ((itemJ465N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10778)) 0)

def itemJ468N03 := (xs468.drop 0 |>.take 3)
noncomputable def massJ468N03 : Nat :=
  ((itemJ468N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10781)) 0)

def itemJ471N03 := (xs468.drop 3 |>.take 3)
noncomputable def massJ471N03 : Nat :=
  ((itemJ471N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10783)) 0)

def itemJ474N03 := (xs468.drop 6 |>.take 3)
noncomputable def massJ474N03 : Nat :=
  ((itemJ474N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10784)) 0)

def itemJ477N03 := (xs468.drop 9 |>.take 3)
noncomputable def massJ477N03 : Nat :=
  ((itemJ477N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10785)) 0)

elab "combinedRows456" : term =>
  return Wits.NatLit.splitCells (((xs456 ++ xs468).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10769)) 0)

/-- The density of all 24 rays, at origin 10769. -/
noncomputable def sumRows456 : Nat := combinedRows456
theorem raysAll456 : many 1 6 10769 sumRows456 [(10769,itemJ456N03),
    (10772,itemJ459N03),
    (10775,itemJ462N03),
    (10778,itemJ465N03),
    (10781,itemJ468N03),
    (10783,itemJ471N03),
    (10784,itemJ474N03),
    (10785,itemJ477N03)] = true := manyN_to (by decide +kernel)

theorem okJ456N03 : paired cooling H K 10769 itemJ456N03 = (massJ456N03,true) :=
  (many_ok raysAll456).1 _ (.head _)
theorem okJ459N03 : paired cooling H K 10772 itemJ459N03 = (massJ459N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.head _))
theorem okJ462N03 : paired cooling H K 10775 itemJ462N03 = (massJ462N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ465N03 : paired cooling H K 10778 itemJ465N03 = (massJ465N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ468N03 : paired cooling H K 10781 itemJ468N03 = (massJ468N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ471N03 : paired cooling H K 10783 itemJ471N03 = (massJ471N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ474N03 : paired cooling H K 10784 itemJ474N03 = (massJ474N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ477N03 : paired cooling H K 10785 itemJ477N03 = (massJ477N03,true) :=
  (many_ok raysAll456).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll456 : (((slide7 massJ456N03 10769 + slide7 massJ459N03 10772) + (slide7 massJ462N03 10775 + slide7 massJ465N03 10778)) + ((slide7 massJ468N03 10781 + slide7 massJ471N03 10783) + (slide7 massJ474N03 10784 + slide7 massJ477N03 10785))) = slide7 sumRows456 10769 :=
  sum8 (many_ok raysAll456).2

end Wits.Gaussian.V14.Phase.Light.Packed
