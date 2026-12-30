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

def itemJ408N03 := (xs408.drop 0 |>.take 3)
noncomputable def massJ408N03 : Nat :=
  ((itemJ408N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9752)) 0)

def itemJ411N03 := (xs408.drop 3 |>.take 3)
noncomputable def massJ411N03 : Nat :=
  ((itemJ411N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9755)) 0)

def itemJ414N03 := (xs408.drop 6 |>.take 3)
noncomputable def massJ414N03 : Nat :=
  ((itemJ414N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9758)) 0)

def itemJ417N03 := (xs408.drop 9 |>.take 3)
noncomputable def massJ417N03 : Nat :=
  ((itemJ417N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9761)) 0)

def itemJ420N03 := (xs420.drop 0 |>.take 3)
noncomputable def massJ420N03 : Nat :=
  ((itemJ420N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9764)) 0)

def itemJ423N03 := (xs420.drop 3 |>.take 3)
noncomputable def massJ423N03 : Nat :=
  ((itemJ423N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9766)) 0)

def itemJ426N03 := (xs420.drop 6 |>.take 3)
noncomputable def massJ426N03 : Nat :=
  ((itemJ426N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9767)) 0)

def itemJ429N03 := (xs420.drop 9 |>.take 3)
noncomputable def massJ429N03 : Nat :=
  ((itemJ429N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9768)) 0)

elab "combinedRows408" : term =>
  return Wits.NatLit.splitCells (((xs408 ++ xs420).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9752)) 0)

/-- The density of all 24 rays, at origin 9752. -/
noncomputable def sumRows408 : Nat := combinedRows408
theorem raysAll408 : many 1 7 9752 sumRows408 [(9752,itemJ408N03),
    (9755,itemJ411N03),
    (9758,itemJ414N03),
    (9761,itemJ417N03),
    (9764,itemJ420N03),
    (9766,itemJ423N03),
    (9767,itemJ426N03),
    (9768,itemJ429N03)] = true := manyN_to (by decide +kernel)

theorem okJ408N03 : paired cooling H K 9752 itemJ408N03 = (massJ408N03,true) :=
  (many_ok raysAll408).1 _ (.head _)
theorem okJ411N03 : paired cooling H K 9755 itemJ411N03 = (massJ411N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.head _))
theorem okJ414N03 : paired cooling H K 9758 itemJ414N03 = (massJ414N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.head _)))
theorem okJ417N03 : paired cooling H K 9761 itemJ417N03 = (massJ417N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem okJ420N03 : paired cooling H K 9764 itemJ420N03 = (massJ420N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem okJ423N03 : paired cooling H K 9766 itemJ423N03 = (massJ423N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem okJ426N03 : paired cooling H K 9767 itemJ426N03 = (massJ426N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem okJ429N03 : paired cooling H K 9768 itemJ429N03 = (massJ429N03,true) :=
  (many_ok raysAll408).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem sumAll408 : (((slide7 massJ408N03 9752 + slide7 massJ411N03 9755) + (slide7 massJ414N03 9758 + slide7 massJ417N03 9761)) + ((slide7 massJ420N03 9764 + slide7 massJ423N03 9766) + (slide7 massJ426N03 9767 + slide7 massJ429N03 9768))) = slide7 sumRows408 9752 :=
  sum8 (many_ok raysAll408).2

end Wits.Gaussian.V14.Phase.Light.Packed
