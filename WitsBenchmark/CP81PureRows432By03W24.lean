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

def itemJ432N03 := (xs432.drop 0 |>.take 3)
noncomputable def massJ432N03 : Nat :=
  ((itemJ432N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)

def itemJ435N03 := (xs432.drop 3 |>.take 3)
noncomputable def massJ435N03 : Nat :=
  ((itemJ435N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)

def itemJ438N03 := (xs432.drop 6 |>.take 3)
noncomputable def massJ438N03 : Nat :=
  ((itemJ438N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10754)) 0)

def itemJ441N03 := (xs432.drop 9 |>.take 3)
noncomputable def massJ441N03 : Nat :=
  ((itemJ441N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10755)) 0)

def itemJ444N03 := (xs444.drop 0 |>.take 3)
noncomputable def massJ444N03 : Nat :=
  ((itemJ444N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10757)) 0)

def itemJ447N03 := (xs444.drop 3 |>.take 3)
noncomputable def massJ447N03 : Nat :=
  ((itemJ447N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10760)) 0)

def itemJ450N03 := (xs444.drop 6 |>.take 3)
noncomputable def massJ450N03 : Nat :=
  ((itemJ450N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10763)) 0)

def itemJ453N03 := (xs444.drop 9 |>.take 3)
noncomputable def massJ453N03 : Nat :=
  ((itemJ453N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10766)) 0)

elab "combinedRows432" : term =>
  return Wits.NatLit.splitCells (((xs432 ++ xs444).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)

/-- The density of all 24 rays, at origin 10752. -/
noncomputable def sumRows432 : Nat := combinedRows432
theorem raysAll432 : many 1 6 10752 sumRows432 [(10752,itemJ432N03),
    (10752,itemJ435N03),
    (10754,itemJ438N03),
    (10755,itemJ441N03),
    (10757,itemJ444N03),
    (10760,itemJ447N03),
    (10763,itemJ450N03),
    (10766,itemJ453N03)] = true := manyN_to (by decide +kernel)

theorem okJ432N03 : paired cooling H K 10752 itemJ432N03 = (massJ432N03,true) :=
  (many_ok raysAll432).1 _ (.head _)
theorem okJ435N03 : paired cooling H K 10752 itemJ435N03 = (massJ435N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.head _))
theorem okJ438N03 : paired cooling H K 10754 itemJ438N03 = (massJ438N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ441N03 : paired cooling H K 10755 itemJ441N03 = (massJ441N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ444N03 : paired cooling H K 10757 itemJ444N03 = (massJ444N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ447N03 : paired cooling H K 10760 itemJ447N03 = (massJ447N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ450N03 : paired cooling H K 10763 itemJ450N03 = (massJ450N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ453N03 : paired cooling H K 10766 itemJ453N03 = (massJ453N03,true) :=
  (many_ok raysAll432).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll432 : (((slide7 massJ432N03 10752 + slide7 massJ435N03 10752) + (slide7 massJ438N03 10754 + slide7 massJ441N03 10755)) + ((slide7 massJ444N03 10757 + slide7 massJ447N03 10760) + (slide7 massJ450N03 10763 + slide7 massJ453N03 10766))) = slide7 sumRows432 10752 :=
  sum8 (many_ok raysAll432).2

end Wits.Gaussian.V14.Phase.Light.Packed
