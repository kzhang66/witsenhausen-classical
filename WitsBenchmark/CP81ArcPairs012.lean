/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81ArcPilot
public meta import WitsBenchmark.CP81ArcPilot
public meta import WitsBenchmark.CP81Split
public meta import WitsBenchmark.NatSplit

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Twin.Finish
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false
/-- The same evaluation as in the other table. -/
private theorem pair_light (c H K s : Nat) (xs : List Pair) : Light.paired c H K s xs = paired c H K s xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [Light.paired,paired,ih]
    all_goals rfl

elab "arcMass12" : term =>
  return Wits.NatLit.splitCells ((xs12.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2113)) 0)

noncomputable def mass12 : Nat := arcMass12

elab "arcMass24" : term =>
  return Wits.NatLit.splitCells ((xs24.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2132)) 0)

noncomputable def mass24 : Nat := arcMass24

elab "arcMass36" : term =>
  return Wits.NatLit.splitCells ((xs36.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2149)) 0)

noncomputable def mass36 : Nat := arcMass36

elab "arcMass48" : term =>
  return Wits.NatLit.splitCells ((xs48.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3213)) 0)

noncomputable def mass48 : Nat := arcMass48

elab "arcMass60" : term =>
  return Wits.NatLit.splitCells ((xs60.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3219)) 0)

noncomputable def mass60 : Nat := arcMass60

elab "arcMass72" : term =>
  return Wits.NatLit.splitCells ((xs72.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3231)) 0)

noncomputable def mass72 : Nat := arcMass72

elab "arcMass84" : term =>
  return Wits.NatLit.splitCells ((xs84.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3243)) 0)

noncomputable def mass84 : Nat := arcMass84



open Light.Packed in
private theorem splitSeries (z n : Nat) (a b : List (Nat × Nat × List Pair))
    (ha : series z n a = true) (hb : series z n b = true) :
    series z n (a ++ b) = true := by
  unfold series at *
  simp only [BW.force_eq, Light.Mid.ts_eq] at ha hb ⊢
  obtain ⟨hc,ha1⟩ := Light.Mid.cond_and ha
  clear ha
  have hb := (Light.Mid.cond_and hb).2
  rw [hc]
  change blocks _ _ (a ++ b) = true
  clear hc
  induction a with
  | nil => exact hb
  | cons u a ih =>
    obtain ⟨hs,ht⟩ := Light.Mid.cond_and ha1
    rw [List.cons_append]
    change cond _ (blocks _ _ (a ++ b)) false = true
    rw [hs]
    exact ih ht

private theorem raysPart0 : Light.Packed.series 7 7 [(2113,mass12,xs12),(2132,mass24,xs24)] = true := by decide +kernel
private theorem raysPart1 : Light.Packed.series 7 7 [(2149,mass36,xs36),(3213,mass48,xs48),(3219,mass60,xs60)] = true := by decide +kernel
private theorem raysPart2 : Light.Packed.series 7 7 [(3231,mass72,xs72),(3243,mass84,xs84)] = true := by decide +kernel
theorem rays012 : Light.Packed.series 7 7 [(2113,mass12,xs12),
    (2132,mass24,xs24),
    (2149,mass36,xs36),
    (3213,mass48,xs48),
    (3219,mass60,xs60),
    (3231,mass72,xs72),
    (3243,mass84,xs84)] = true := (splitSeries 7 7 [(2113,mass12,xs12),(2132,mass24,xs24)] [(2149,mass36,xs36),(3213,mass48,xs48),(3219,mass60,xs60),(3231,mass72,xs72),(3243,mass84,xs84)] raysPart0 (splitSeries 7 7 [(2149,mass36,xs36),(3213,mass48,xs48),(3219,mass60,xs60)] [(3231,mass72,xs72),(3243,mass84,xs84)] raysPart1 raysPart2))
theorem pair12 : paired cooling H K 2113 xs12 = (mass12,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.head _)
theorem pair24 : paired cooling H K 2132 xs24 = (mass24,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.head _))
theorem pair36 : paired cooling H K 2149 xs36 = (mass36,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.tail _ (.head _)))
theorem pair48 : paired cooling H K 3213 xs48 = (mass48,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem pair60 : paired cooling H K 3219 xs60 = (mass60,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem pair72 : paired cooling H K 3231 xs72 = (mass72,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem pair84 : paired cooling H K 3243 xs84 = (mass84,true) := by
  rw [← pair_light]; exact Light.Packed.series_ok rays012 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

end Wits.Gaussian.V14.Phase.Twin.Finish
