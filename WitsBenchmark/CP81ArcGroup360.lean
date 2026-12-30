/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81PureRows360By03W24
public import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows360By03W24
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

theorem originalJ360N03 : paired cooling H K 8797 (Light.Packed.itemJ360N03) =
    (Light.Packed.massJ360N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ360N03

theorem originalJ363N03 : paired cooling H K 8800 (Light.Packed.itemJ363N03) =
    (Light.Packed.massJ363N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ363N03

theorem originalJ366N03 : paired cooling H K 8803 (Light.Packed.itemJ366N03) =
    (Light.Packed.massJ366N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ366N03

theorem originalJ369N03 : paired cooling H K 8806 (Light.Packed.itemJ369N03) =
    (Light.Packed.massJ369N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ369N03

theorem originalJ372N03 : paired cooling H K 8808 (Light.Packed.itemJ372N03) =
    (Light.Packed.massJ372N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ372N03

theorem originalJ375N03 : paired cooling H K 8810 (Light.Packed.itemJ375N03) =
    (Light.Packed.massJ375N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ375N03

theorem originalJ378N03 : paired cooling H K 8812 (Light.Packed.itemJ378N03) =
    (Light.Packed.massJ378N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ378N03

theorem originalJ381N03 : paired cooling H K 8812 (Light.Packed.itemJ381N03) =
    (Light.Packed.massJ381N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ381N03

elab "combinedLight360" : term =>
  return Lean.mkConst `Wits.Gaussian.V14.Phase.Light.Packed.sumRows360

noncomputable def lump360 : Nat := combinedLight360

theorem lumpValue360 : (((slide7 Light.Packed.massJ360N03 8797 + slide7 Light.Packed.massJ363N03 8800) + (slide7 Light.Packed.massJ366N03 8803 + slide7 Light.Packed.massJ369N03 8806)) + ((slide7 Light.Packed.massJ372N03 8808 + slide7 Light.Packed.massJ375N03 8810) + (slide7 Light.Packed.massJ378N03 8812 + slide7 Light.Packed.massJ381N03 8812))) = slide7 lump360 8797 := Light.Packed.sumAll360

theorem completeGroup360 :
    ledger7 cooling H K ((xs360 ++ xs372).map Prod.fst) (slide7 lump360 8797) ∧
      ∀ p ∈ (xs360 ++ xs372).map second, passes7 cooling H K p := by
  rw [← lumpValue360]
  have assembled := (both (both (both (ticket originalJ360N03) (ticket originalJ363N03)) (both (ticket originalJ366N03) (ticket originalJ369N03))) (both (both (ticket originalJ372N03) (ticket originalJ375N03)) (both (ticket originalJ378N03) (ticket originalJ381N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
