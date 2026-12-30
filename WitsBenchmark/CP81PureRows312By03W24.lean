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

def itemJ312N03 := (xs312.drop 0 |>.take 3)
noncomputable def massJ312N03 : Nat :=
  ((itemJ312N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7887)) 0)

def itemJ315N03 := (xs312.drop 3 |>.take 3)
noncomputable def massJ315N03 : Nat :=
  ((itemJ315N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7890)) 0)

def itemJ318N03 := (xs312.drop 6 |>.take 3)
noncomputable def massJ318N03 : Nat :=
  ((itemJ318N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7893)) 0)

def itemJ321N03 := (xs312.drop 9 |>.take 3)
noncomputable def massJ321N03 : Nat :=
  ((itemJ321N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7895)) 0)

def itemJ324N03 := (xs324.drop 0 |>.take 3)
noncomputable def massJ324N03 : Nat :=
  ((itemJ324N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7898)) 0)

def itemJ327N03 := (xs324.drop 3 |>.take 3)
noncomputable def massJ327N03 : Nat :=
  ((itemJ327N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7900)) 0)

def itemJ330N03 := (xs324.drop 6 |>.take 3)
noncomputable def massJ330N03 : Nat :=
  ((itemJ330N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7901)) 0)

def itemJ333N03 := (xs324.drop 9 |>.take 3)
noncomputable def massJ333N03 : Nat :=
  ((itemJ333N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7902)) 0)

elab "combinedRows312" : term =>
  return Wits.NatLit.splitCells (((xs312 ++ xs324).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7887)) 0)

/-- The density of all 24 rays, at origin 7887. -/
noncomputable def sumRows312 : Nat := combinedRows312
theorem raysAll312 : many 3 6 7887 sumRows312 [(7887,itemJ312N03),
    (7890,itemJ315N03),
    (7893,itemJ318N03),
    (7895,itemJ321N03),
    (7898,itemJ324N03),
    (7900,itemJ327N03),
    (7901,itemJ330N03),
    (7902,itemJ333N03)] = true := manyN_to (by decide +kernel)

theorem okJ312N03 : paired cooling H K 7887 itemJ312N03 = (massJ312N03,true) :=
  (many_ok raysAll312).1 _ (.head _)
theorem okJ315N03 : paired cooling H K 7890 itemJ315N03 = (massJ315N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.head _))
theorem okJ318N03 : paired cooling H K 7893 itemJ318N03 = (massJ318N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ321N03 : paired cooling H K 7895 itemJ321N03 = (massJ321N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ324N03 : paired cooling H K 7898 itemJ324N03 = (massJ324N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ327N03 : paired cooling H K 7900 itemJ327N03 = (massJ327N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ330N03 : paired cooling H K 7901 itemJ330N03 = (massJ330N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ333N03 : paired cooling H K 7902 itemJ333N03 = (massJ333N03,true) :=
  (many_ok raysAll312).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll312 : (((slide7 massJ312N03 7887 + slide7 massJ315N03 7890) + (slide7 massJ318N03 7893 + slide7 massJ321N03 7895)) + ((slide7 massJ324N03 7898 + slide7 massJ327N03 7900) + (slide7 massJ330N03 7901 + slide7 massJ333N03 7902))) = slide7 sumRows312 7887 :=
  sum8 (many_ok raysAll312).2

end Wits.Gaussian.V14.Phase.Light.Packed
