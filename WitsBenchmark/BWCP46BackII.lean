/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWVerify

public import WitsBenchmark.BWFee0

/- Source module: BWNewAtlasQuickBaseP0_M -/
@[expose] public section

/-! ### BWNewAtlasQuickBaseP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase0_0_111 : ∀ u : Fin 5, Verify 0 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 0 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 0 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 0 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_0_116 : ∀ u : Fin 5, Verify 0 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 0 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 0 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 0 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_1_111 : ∀ u : Fin 5, Verify 1 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 1 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 1 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 1 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_1_116 : ∀ u : Fin 5, Verify 1 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 1 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 1 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 1 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_2_111 : ∀ u : Fin 5, Verify 2 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 2 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 2 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 2 5 111 5 4431 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase0_2_116 : ∀ u : Fin 5, Verify 2 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 2 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 2 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 2 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_3_111 : ∀ u : Fin 5, Verify 3 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 3 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 3 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 3 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_3_116 : ∀ u : Fin 5, Verify 3 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 3 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 3 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 3 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_4_111 : ∀ u : Fin 5, Verify 4 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 4 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 4 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 4 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_4_116 : ∀ u : Fin 5, Verify 4 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 4 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 4 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 4 5 116 5 4431 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_0_121 : ∀ u : Fin 5, Verify 0 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_0_126 : ∀ u : Fin 5, Verify 0 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_0_131 : ∀ u : Fin 5, Verify 0 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_0_136 : ∀ u : Fin 5, Verify 0 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_1_121 : ∀ u : Fin 5, Verify 1 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 121 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_1_126 : ∀ u : Fin 5, Verify 1 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_1_131 : ∀ u : Fin 5, Verify 1 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_1_136 : ∀ u : Fin 5, Verify 1 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_2_121 : ∀ u : Fin 5, Verify 2 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_2_126 : ∀ u : Fin 5, Verify 2 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 126 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_2_131 : ∀ u : Fin 5, Verify 2 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_2_136 : ∀ u : Fin 5, Verify 2 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_3_121 : ∀ u : Fin 5, Verify 3 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_3_126 : ∀ u : Fin 5, Verify 3 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_3_131 : ∀ u : Fin 5, Verify 3 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 131 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_3_136 : ∀ u : Fin 5, Verify 3 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_4_121 : ∀ u : Fin 5, Verify 4 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_4_126 : ∀ u : Fin 5, Verify 4 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_4_131 : ∀ u : Fin 5, Verify 4 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_4_136 : ∀ u : Fin 5, Verify 4 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 136 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_0_141 : ∀ u : Fin 5, Verify 0 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_0_146 : ∀ u : Fin 5, Verify 0 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_0_151 : ∀ u : Fin 5, Verify 0 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_0_156 : ∀ u : Fin 5, Verify 0 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_0_161 : ∀ u : Fin 5, Verify 0 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_1_141 : ∀ u : Fin 5, Verify 1 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_1_146 : ∀ u : Fin 5, Verify 1 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_1_151 : ∀ u : Fin 5, Verify 1 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_1_156 : ∀ u : Fin 5, Verify 1 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_1_161 : ∀ u : Fin 5, Verify 1 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP8 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_2_141 : ∀ u : Fin 5, Verify 2 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_2_146 : ∀ u : Fin 5, Verify 2 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_2_151 : ∀ u : Fin 5, Verify 2 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_2_156 : ∀ u : Fin 5, Verify 2 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_2_161 : ∀ u : Fin 5, Verify 2 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP9 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_3_141 : ∀ u : Fin 5, Verify 3 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_3_146 : ∀ u : Fin 5, Verify 3 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_3_151 : ∀ u : Fin 5, Verify 3 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_3_156 : ∀ u : Fin 5, Verify 3 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_3_161 : ∀ u : Fin 5, Verify 3 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP10 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_4_141 : ∀ u : Fin 5, Verify 4 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_4_146 : ∀ u : Fin 5, Verify 4 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_4_151 : ∀ u : Fin 5, Verify 4 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_4_156 : ∀ u : Fin 5, Verify 4 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_4_161 : ∀ u : Fin 5, Verify 4 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP11 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_0_166 : ∀ u : Fin 5, Verify 0 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_0_171 : ∀ u : Fin 5, Verify 0 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_0_176 : ∀ u : Fin 5, Verify 0 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_1_166 : ∀ u : Fin 5, Verify 1 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_1_171 : ∀ u : Fin 5, Verify 1 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 171 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP12 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_1_176 : ∀ u : Fin 5, Verify 1 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_2_166 : ∀ u : Fin 5, Verify 2 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_2_171 : ∀ u : Fin 5, Verify 2 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_2_176 : ∀ u : Fin 5, Verify 2 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_3_166 : ∀ u : Fin 5, Verify 3 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 166 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP13 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_3_171 : ∀ u : Fin 5, Verify 3 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_3_176 : ∀ u : Fin 5, Verify 3 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_4_166 : ∀ u : Fin 5, Verify 4 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_4_171 : ∀ u : Fin 5, Verify 4 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_4_176 : ∀ u : Fin 5, Verify 4 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 176 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP14 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase4_0_181 : ∀ u : Fin 1, Verify 0 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_1_181 : ∀ u : Fin 1, Verify 1 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_2_181 : ∀ u : Fin 1, Verify 2 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_3_181 : ∀ u : Fin 1, Verify 3 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_4_181 : ∀ u : Fin 1, Verify 4 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 181 1 4183 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII0_0_101 : ∀ u : Fin 5, Verify 0 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_0_106 : ∀ u : Fin 2, Verify 0 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_1_101 : ∀ u : Fin 5, Verify 1 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_1_106 : ∀ u : Fin 2, Verify 1 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_2_101 : ∀ u : Fin 5, Verify 2 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_2_106 : ∀ u : Fin 2, Verify 2 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_3_101 : ∀ u : Fin 5, Verify 3 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_3_106 : ∀ u : Fin 2, Verify 3 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_4_101 : ∀ u : Fin 5, Verify 4 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_4_106 : ∀ u : Fin 2, Verify 4 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_5_101 : ∀ u : Fin 5, Verify 5 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_5_106 : ∀ u : Fin 2, Verify 5 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_6_101 : ∀ u : Fin 5, Verify 6 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_6_106 : ∀ u : Fin 2, Verify 6 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 106 2 4814 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end
end

/- Source module: BWNewAtlasQuickIIP1_M -/
@[expose] public section

/-! ### BWNewAtlasQuickIIP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII1_0_108 : ∀ u : Fin 5, Verify 0 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_0_113 : ∀ u : Fin 5, Verify 0 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_0_118 : ∀ u : Fin 2, Verify 0 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_1_108 : ∀ u : Fin 5, Verify 1 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_1_113 : ∀ u : Fin 5, Verify 1 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_1_118 : ∀ u : Fin 2, Verify 1 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_2_108 : ∀ u : Fin 5, Verify 2 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_2_113 : ∀ u : Fin 5, Verify 2 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_2_118 : ∀ u : Fin 2, Verify 2 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_3_108 : ∀ u : Fin 5, Verify 3 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_3_113 : ∀ u : Fin 5, Verify 3 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_3_118 : ∀ u : Fin 2, Verify 3 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_4_108 : ∀ u : Fin 5, Verify 4 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_4_113 : ∀ u : Fin 5, Verify 4 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 113 5 4760 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII1_4_118 : ∀ u : Fin 2, Verify 4 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_5_108 : ∀ u : Fin 5, Verify 5 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_5_113 : ∀ u : Fin 5, Verify 5 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_5_118 : ∀ u : Fin 2, Verify 5 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_6_108 : ∀ u : Fin 5, Verify 6 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_6_113 : ∀ u : Fin 5, Verify 6 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_6_118 : ∀ u : Fin 2, Verify 6 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 118 2 4760 (by decide +kernel)
theorem checkBackII2_0_120 : ∀ u : Fin 5, Verify 0 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_0_125 : ∀ u : Fin 5, Verify 0 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_0_130 : ∀ u : Fin 5, Verify 0 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_1_120 : ∀ u : Fin 5, Verify 1 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_1_125 : ∀ u : Fin 5, Verify 1 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_1_130 : ∀ u : Fin 5, Verify 1 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_2_120 : ∀ u : Fin 5, Verify 2 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 120 5 4679 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII2_2_125 : ∀ u : Fin 5, Verify 2 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_2_130 : ∀ u : Fin 5, Verify 2 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_3_120 : ∀ u : Fin 5, Verify 3 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_3_125 : ∀ u : Fin 5, Verify 3 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_3_130 : ∀ u : Fin 5, Verify 3 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_4_120 : ∀ u : Fin 5, Verify 4 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_4_125 : ∀ u : Fin 5, Verify 4 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_4_130 : ∀ u : Fin 5, Verify 4 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_5_120 : ∀ u : Fin 5, Verify 5 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_5_125 : ∀ u : Fin 5, Verify 5 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_5_130 : ∀ u : Fin 5, Verify 5 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_6_120 : ∀ u : Fin 5, Verify 6 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_6_125 : ∀ u : Fin 5, Verify 6 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_6_130 : ∀ u : Fin 5, Verify 6 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 130 5 4679 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_0_135 : ∀ u : Fin 5, Verify 0 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_0_140 : ∀ u : Fin 5, Verify 0 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_0_145 : ∀ u : Fin 5, Verify 0 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_0_150 : ∀ u : Fin 5, Verify 0 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_0_155 : ∀ u : Fin 5, Verify 0 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_1_135 : ∀ u : Fin 5, Verify 1 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_1_140 : ∀ u : Fin 5, Verify 1 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_1_145 : ∀ u : Fin 5, Verify 1 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_1_150 : ∀ u : Fin 5, Verify 1 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_1_155 : ∀ u : Fin 5, Verify 1 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_2_135 : ∀ u : Fin 5, Verify 2 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_2_140 : ∀ u : Fin 5, Verify 2 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_2_145 : ∀ u : Fin 5, Verify 2 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_2_150 : ∀ u : Fin 5, Verify 2 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 150 5 4613 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_2_155 : ∀ u : Fin 5, Verify 2 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_3_135 : ∀ u : Fin 5, Verify 3 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_3_140 : ∀ u : Fin 5, Verify 3 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_3_145 : ∀ u : Fin 5, Verify 3 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_3_150 : ∀ u : Fin 5, Verify 3 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_3_155 : ∀ u : Fin 5, Verify 3 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_4_135 : ∀ u : Fin 5, Verify 4 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_4_140 : ∀ u : Fin 5, Verify 4 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_4_145 : ∀ u : Fin 5, Verify 4 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_4_150 : ∀ u : Fin 5, Verify 4 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_4_155 : ∀ u : Fin 5, Verify 4 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_5_135 : ∀ u : Fin 5, Verify 5 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_5_140 : ∀ u : Fin 5, Verify 5 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_5_145 : ∀ u : Fin 5, Verify 5 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 145 5 4613 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_5_150 : ∀ u : Fin 5, Verify 5 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_5_155 : ∀ u : Fin 5, Verify 5 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_6_135 : ∀ u : Fin 5, Verify 6 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_6_140 : ∀ u : Fin 5, Verify 6 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_6_145 : ∀ u : Fin 5, Verify 6 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_6_150 : ∀ u : Fin 5, Verify 6 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_6_155 : ∀ u : Fin 5, Verify 6 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 155 5 4613 (by decide +kernel)
theorem checkBackII4_0_160 : ∀ u : Fin 5, Verify 0 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_0_165 : ∀ u : Fin 5, Verify 0 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_0_170 : ∀ u : Fin 5, Verify 0 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_1_160 : ∀ u : Fin 5, Verify 1 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_1_165 : ∀ u : Fin 5, Verify 1 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_1_170 : ∀ u : Fin 5, Verify 1 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_2_160 : ∀ u : Fin 5, Verify 2 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 160 5 4546 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII4_2_165 : ∀ u : Fin 5, Verify 2 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_2_170 : ∀ u : Fin 5, Verify 2 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_3_160 : ∀ u : Fin 5, Verify 3 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_3_165 : ∀ u : Fin 5, Verify 3 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_3_170 : ∀ u : Fin 5, Verify 3 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_4_160 : ∀ u : Fin 5, Verify 4 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_4_165 : ∀ u : Fin 5, Verify 4 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_4_170 : ∀ u : Fin 5, Verify 4 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_5_160 : ∀ u : Fin 5, Verify 5 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_5_165 : ∀ u : Fin 5, Verify 5 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_5_170 : ∀ u : Fin 5, Verify 5 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_6_160 : ∀ u : Fin 5, Verify 6 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_6_165 : ∀ u : Fin 5, Verify 6 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_6_170 : ∀ u : Fin 5, Verify 6 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 170 5 4546 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP8 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII5_0_175 : ∀ u : Fin 5, Verify 0 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_0_180 : ∀ u : Fin 2, Verify 0 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_1_175 : ∀ u : Fin 5, Verify 1 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_1_180 : ∀ u : Fin 2, Verify 1 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_2_175 : ∀ u : Fin 5, Verify 2 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_2_180 : ∀ u : Fin 2, Verify 2 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_3_175 : ∀ u : Fin 5, Verify 3 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_3_180 : ∀ u : Fin 2, Verify 3 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_4_175 : ∀ u : Fin 5, Verify 4 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_4_180 : ∀ u : Fin 2, Verify 4 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_5_175 : ∀ u : Fin 5, Verify 5 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_5_180 : ∀ u : Fin 2, Verify 5 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_6_175 : ∀ u : Fin 5, Verify 6 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_6_180 : ∀ u : Fin 2, Verify 6 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 180 2 4393 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext0_5_101 : ∀ u : Fin 4, Verify 5 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (101+u.val)) 4768 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 101 4 4768 (by decide +kernel)
theorem checkBackNext0_6_101 : ∀ u : Fin 4, Verify 6 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (101+u.val)) 4768 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 101 4 4768 (by decide +kernel)
theorem checkBackNext1_5_105 : ∀ u : Fin 5, Verify 5 5 (105+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (105+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (105+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 105 5 4738 (by decide +kernel)
theorem checkBackNext1_5_110 : ∀ u : Fin 2, Verify 5 5 (110+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (110+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (110+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 110 2 4738 (by decide +kernel)
theorem checkBackNext1_6_105 : ∀ u : Fin 5, Verify 6 5 (105+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (105+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (105+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 105 5 4738 (by decide +kernel)
theorem checkBackNext1_6_110 : ∀ u : Fin 2, Verify 6 5 (110+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (110+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (110+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 110 2 4738 (by decide +kernel)
theorem checkBackNext2_5_112 : ∀ u : Fin 5, Verify 5 5 (112+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (112+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (112+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 112 5 4757 (by decide +kernel)
theorem checkBackNext2_5_117 : ∀ u : Fin 2, Verify 5 5 (117+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (117+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (117+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 117 2 4757 (by decide +kernel)
theorem checkBackNext2_6_112 : ∀ u : Fin 5, Verify 6 5 (112+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (112+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (112+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 112 5 4757 (by decide +kernel)
theorem checkBackNext2_6_117 : ∀ u : Fin 2, Verify 6 5 (117+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (117+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (117+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 117 2 4757 (by decide +kernel)
theorem checkBackNext3_5_119 : ∀ u : Fin 5, Verify 5 5 (119+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (119+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (119+u.val)) 4710 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 119 5 4710 (by decide +kernel)
theorem checkBackNext3_6_119 : ∀ u : Fin 5, Verify 6 5 (119+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (119+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (119+u.val)) 4710 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 119 5 4710 (by decide +kernel)
theorem checkBackNext4_5_124 : ∀ u : Fin 5, Verify 5 5 (124+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (124+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (124+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 124 5 4682 (by decide +kernel)
theorem checkBackNext4_5_129 : ∀ u : Fin 5, Verify 5 5 (129+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (129+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (129+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 129 5 4682 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext4_6_124 : ∀ u : Fin 5, Verify 6 5 (124+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (124+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (124+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 124 5 4682 (by decide +kernel)
theorem checkBackNext4_6_129 : ∀ u : Fin 5, Verify 6 5 (129+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (129+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (129+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 129 5 4682 (by decide +kernel)
theorem checkBackNext5_5_134 : ∀ u : Fin 5, Verify 5 5 (134+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (134+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (134+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 134 5 4636 (by decide +kernel)
theorem checkBackNext5_5_139 : ∀ u : Fin 5, Verify 5 5 (139+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (139+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (139+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 139 5 4636 (by decide +kernel)
theorem checkBackNext5_5_144 : ∀ u : Fin 5, Verify 5 5 (144+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (144+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (144+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 144 5 4636 (by decide +kernel)
theorem checkBackNext5_5_149 : ∀ u : Fin 5, Verify 5 5 (149+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (149+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (149+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 149 5 4636 (by decide +kernel)
theorem checkBackNext5_5_154 : ∀ u : Fin 5, Verify 5 5 (154+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (154+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 154 5 4636 (by decide +kernel)
theorem checkBackNext5_6_134 : ∀ u : Fin 5, Verify 6 5 (134+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (134+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (134+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 134 5 4636 (by decide +kernel)
theorem checkBackNext5_6_139 : ∀ u : Fin 5, Verify 6 5 (139+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (139+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (139+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 139 5 4636 (by decide +kernel)
theorem checkBackNext5_6_144 : ∀ u : Fin 5, Verify 6 5 (144+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (144+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (144+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 144 5 4636 (by decide +kernel)
theorem checkBackNext5_6_149 : ∀ u : Fin 5, Verify 6 5 (149+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (149+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (149+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 149 5 4636 (by decide +kernel)
theorem checkBackNext5_6_154 : ∀ u : Fin 5, Verify 6 5 (154+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (154+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 154 5 4636 (by decide +kernel)
theorem checkBackNext6_5_159 : ∀ u : Fin 5, Verify 5 5 (159+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (159+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (159+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 159 5 4558 (by decide +kernel)
theorem checkBackNext6_5_164 : ∀ u : Fin 5, Verify 5 5 (164+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (164+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 164 5 4558 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext6_5_169 : ∀ u : Fin 5, Verify 5 5 (169+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (169+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 169 5 4558 (by decide +kernel)
theorem checkBackNext6_6_159 : ∀ u : Fin 5, Verify 6 5 (159+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (159+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (159+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 159 5 4558 (by decide +kernel)
theorem checkBackNext6_6_164 : ∀ u : Fin 5, Verify 6 5 (164+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (164+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 164 5 4558 (by decide +kernel)
theorem checkBackNext6_6_169 : ∀ u : Fin 5, Verify 6 5 (169+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (169+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 169 5 4558 (by decide +kernel)
theorem checkBackNext7_5_174 : ∀ u : Fin 5, Verify 5 5 (174+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 174 5 4409 (by decide +kernel)
theorem checkBackNext7_5_179 : ∀ u : Fin 1, Verify 5 5 (179+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (179+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (179+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 179 1 4409 (by decide +kernel)
theorem checkBackNext7_6_174 : ∀ u : Fin 5, Verify 6 5 (174+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 174 5 4409 (by decide +kernel)
theorem checkBackNext7_6_179 : ∀ u : Fin 1, Verify 6 5 (179+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (179+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (179+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 179 1 4409 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickStartP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackStart0_0_101 : ∀ u : Fin 5, Verify 0 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_0_106 : ∀ u : Fin 5, Verify 0 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_1_101 : ∀ u : Fin 5, Verify 1 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_1_106 : ∀ u : Fin 5, Verify 1 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_2_101 : ∀ u : Fin 5, Verify 2 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 101 5 4496 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickStartP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackStart0_2_106 : ∀ u : Fin 5, Verify 2 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_3_101 : ∀ u : Fin 5, Verify 3 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_3_106 : ∀ u : Fin 5, Verify 3 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_4_101 : ∀ u : Fin 5, Verify 4 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_4_106 : ∀ u : Fin 5, Verify 4 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 106 5 4496 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end
end

/- Source module: BWCP46BackII -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackII0_0_101 : Window 0 0 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_0_101
private theorem winBackII0_0_106 : Window 0 0 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_0_106
private theorem winBackII0_1_101 : Window 1 1 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_1_101
private theorem winBackII0_1_106 : Window 1 1 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_1_106
private theorem winBackII0_2_101 : Window 2 2 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_2_101
private theorem winBackII0_2_106 : Window 2 2 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_2_106
private theorem winBackII0_3_101 : Window 3 3 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_3_101
private theorem winBackII0_3_106 : Window 3 3 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_3_106
private theorem winBackII0_4_101 : Window 4 4 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_4_101
private theorem winBackII0_4_106 : Window 4 4 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_4_106
private theorem winBackII0_5_101 : Window 5 5 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_5_101
private theorem winBackII0_5_106 : Window 5 5 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_5_106
private theorem winBackII0_6_101 : Window 6 6 7 101 105 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_6_101
private theorem winBackII0_6_106 : Window 6 6 7 106 107 4814 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII0_6_106
private theorem wBackII0 : Window 0 6 7 101 107 4814 :=
  (windowS (windowS (windowJ winBackII0_0_101 winBackII0_0_106) (windowS (windowJ winBackII0_1_101 winBackII0_1_106) (windowJ winBackII0_2_101 winBackII0_2_106))) (windowS (windowS (windowJ winBackII0_3_101 winBackII0_3_106) (windowJ winBackII0_4_101 winBackII0_4_106)) (windowS (windowJ winBackII0_5_101 winBackII0_5_106) (windowJ winBackII0_6_101 winBackII0_6_106))))
private theorem leafBackII0_101 : Branch 0 101 7 4814 107 101 101 :=
  leaf (z:=10783) (d:=50) (g:=4072) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII0_102 : Branch 0 101 7 4814 107 102 103 :=
  leaf (z:=10783) (d:=40) (g:=4122) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII0_104 : Branch 0 101 7 4814 107 104 106 :=
  leaf (z:=10783) (d:=20) (g:=4222) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII0_107 : Branch 0 101 7 4814 107 107 107 :=
  leaf (z:=10783) (d:=0) (g:=4362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII0 : Cover 0 6 7 101 107 0 := cover wBackII0 (join (join leafBackII0_101 leafBackII0_102) (join leafBackII0_104 leafBackII0_107))
private theorem winBackII1_0_108 : Window 0 0 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_0_108
private theorem winBackII1_0_113 : Window 0 0 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_0_113
private theorem winBackII1_0_118 : Window 0 0 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_0_118
private theorem winBackII1_1_108 : Window 1 1 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_1_108
private theorem winBackII1_1_113 : Window 1 1 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_1_113
private theorem winBackII1_1_118 : Window 1 1 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_1_118
private theorem winBackII1_2_108 : Window 2 2 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_2_108
private theorem winBackII1_2_113 : Window 2 2 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_2_113
private theorem winBackII1_2_118 : Window 2 2 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_2_118
private theorem winBackII1_3_108 : Window 3 3 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_3_108
private theorem winBackII1_3_113 : Window 3 3 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_3_113
private theorem winBackII1_3_118 : Window 3 3 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_3_118
private theorem winBackII1_4_108 : Window 4 4 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_4_108
private theorem winBackII1_4_113 : Window 4 4 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_4_113
private theorem winBackII1_4_118 : Window 4 4 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_4_118
private theorem winBackII1_5_108 : Window 5 5 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_5_108
private theorem winBackII1_5_113 : Window 5 5 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_5_113
private theorem winBackII1_5_118 : Window 5 5 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_5_118
private theorem winBackII1_6_108 : Window 6 6 7 108 112 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_6_108
private theorem winBackII1_6_113 : Window 6 6 7 113 117 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_6_113
private theorem winBackII1_6_118 : Window 6 6 7 118 119 4760 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII1_6_118
private theorem wBackII1 : Window 0 6 7 108 119 4760 :=
  (windowS (windowS (windowJ winBackII1_0_108 (windowJ winBackII1_0_113 winBackII1_0_118)) (windowS (windowJ winBackII1_1_108 (windowJ winBackII1_1_113 winBackII1_1_118)) (windowJ winBackII1_2_108 (windowJ winBackII1_2_113 winBackII1_2_118)))) (windowS (windowS (windowJ winBackII1_3_108 (windowJ winBackII1_3_113 winBackII1_3_118)) (windowJ winBackII1_4_108 (windowJ winBackII1_4_113 winBackII1_4_118))) (windowS (windowJ winBackII1_5_108 (windowJ winBackII1_5_113 winBackII1_5_118)) (windowJ winBackII1_6_108 (windowJ winBackII1_6_113 winBackII1_6_118)))))
private theorem leafBackII1_101 : Branch 0 108 7 4760 119 101 101 :=
  leaf (z:=12016) (d:=170) (g:=3952) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII1_102 : Branch 0 108 7 4760 119 102 103 :=
  leaf (z:=12016) (d:=160) (g:=4002) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII1_104 : Branch 0 108 7 4760 119 104 107 :=
  leaf (z:=12016) (d:=140) (g:=4102) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII1_108 : Branch 0 108 7 4760 119 108 113 :=
  leaf (z:=12016) (d:=100) (g:=4302) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII1_114 : Branch 0 108 7 4760 119 114 119 :=
  leaf (z:=12016) (d:=40) (g:=4602) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII1 : Cover 0 6 7 108 119 0 := cover wBackII1 (join (join leafBackII1_101 leafBackII1_102) (join leafBackII1_104 (join leafBackII1_108 leafBackII1_114)))
private theorem winBackII2_0_120 : Window 0 0 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_0_120
private theorem winBackII2_0_125 : Window 0 0 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_0_125
private theorem winBackII2_0_130 : Window 0 0 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_0_130
private theorem winBackII2_1_120 : Window 1 1 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_1_120
private theorem winBackII2_1_125 : Window 1 1 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_1_125
private theorem winBackII2_1_130 : Window 1 1 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_1_130
private theorem winBackII2_2_120 : Window 2 2 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_2_120
private theorem winBackII2_2_125 : Window 2 2 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_2_125
private theorem winBackII2_2_130 : Window 2 2 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_2_130
private theorem winBackII2_3_120 : Window 3 3 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_3_120
private theorem winBackII2_3_125 : Window 3 3 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_3_125
private theorem winBackII2_3_130 : Window 3 3 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_3_130
private theorem winBackII2_4_120 : Window 4 4 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_4_120
private theorem winBackII2_4_125 : Window 4 4 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_4_125
private theorem winBackII2_4_130 : Window 4 4 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_4_130
private theorem winBackII2_5_120 : Window 5 5 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_5_120
private theorem winBackII2_5_125 : Window 5 5 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_5_125
private theorem winBackII2_5_130 : Window 5 5 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_5_130
private theorem winBackII2_6_120 : Window 6 6 7 120 124 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_6_120
private theorem winBackII2_6_125 : Window 6 6 7 125 129 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_6_125
private theorem winBackII2_6_130 : Window 6 6 7 130 134 4679 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII2_6_130
private theorem wBackII2 : Window 0 6 7 120 134 4679 :=
  (windowS (windowS (windowJ winBackII2_0_120 (windowJ winBackII2_0_125 winBackII2_0_130)) (windowS (windowJ winBackII2_1_120 (windowJ winBackII2_1_125 winBackII2_1_130)) (windowJ winBackII2_2_120 (windowJ winBackII2_2_125 winBackII2_2_130)))) (windowS (windowS (windowJ winBackII2_3_120 (windowJ winBackII2_3_125 winBackII2_3_130)) (windowJ winBackII2_4_120 (windowJ winBackII2_4_125 winBackII2_4_130))) (windowS (windowJ winBackII2_5_120 (windowJ winBackII2_5_125 winBackII2_5_130)) (windowJ winBackII2_6_120 (windowJ winBackII2_6_125 winBackII2_6_130)))))
private theorem leafBackII2_101 : Branch 0 120 7 4679 134 101 101 :=
  leaf (z:=14477) (d:=320) (g:=3700) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_102 : Branch 0 120 7 4679 134 102 103 :=
  leaf (z:=14477) (d:=310) (g:=3750) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_104 : Branch 0 120 7 4679 134 104 107 :=
  leaf (z:=14477) (d:=290) (g:=3850) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_108 : Branch 0 120 7 4679 134 108 113 :=
  leaf (z:=14477) (d:=250) (g:=4050) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_114 : Branch 0 120 7 4679 134 114 122 :=
  leaf (z:=14477) (d:=190) (g:=4350) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_123 : Branch 0 120 7 4679 134 123 132 :=
  leaf (z:=14477) (d:=100) (g:=4800) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII2_133 : Branch 0 120 7 4679 134 133 134 :=
  leaf (z:=14477) (d:=0) (g:=5300) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII2 : Cover 0 6 7 120 134 0 := cover wBackII2 (join (join leafBackII2_101 (join leafBackII2_102 leafBackII2_104)) (join (join leafBackII2_108 leafBackII2_114) (join leafBackII2_123 leafBackII2_133)))
private theorem winBackII3_0_135 : Window 0 0 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_0_135
private theorem winBackII3_0_140 : Window 0 0 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_0_140
private theorem winBackII3_0_145 : Window 0 0 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_0_145
private theorem winBackII3_0_150 : Window 0 0 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_0_150
private theorem winBackII3_0_155 : Window 0 0 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_0_155
private theorem winBackII3_1_135 : Window 1 1 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_1_135
private theorem winBackII3_1_140 : Window 1 1 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_1_140
private theorem winBackII3_1_145 : Window 1 1 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_1_145
private theorem winBackII3_1_150 : Window 1 1 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_1_150
private theorem winBackII3_1_155 : Window 1 1 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_1_155
private theorem winBackII3_2_135 : Window 2 2 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_2_135
private theorem winBackII3_2_140 : Window 2 2 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_2_140
private theorem winBackII3_2_145 : Window 2 2 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_2_145
private theorem winBackII3_2_150 : Window 2 2 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_2_150
private theorem winBackII3_2_155 : Window 2 2 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_2_155
private theorem winBackII3_3_135 : Window 3 3 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_3_135
private theorem winBackII3_3_140 : Window 3 3 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_3_140
private theorem winBackII3_3_145 : Window 3 3 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_3_145
private theorem winBackII3_3_150 : Window 3 3 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_3_150
private theorem winBackII3_3_155 : Window 3 3 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_3_155
private theorem winBackII3_4_135 : Window 4 4 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_4_135
private theorem winBackII3_4_140 : Window 4 4 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_4_140
private theorem winBackII3_4_145 : Window 4 4 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_4_145
private theorem winBackII3_4_150 : Window 4 4 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_4_150
private theorem winBackII3_4_155 : Window 4 4 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_4_155
private theorem winBackII3_5_135 : Window 5 5 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_5_135
private theorem winBackII3_5_140 : Window 5 5 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_5_140
private theorem winBackII3_5_145 : Window 5 5 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_5_145
private theorem winBackII3_5_150 : Window 5 5 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_5_150
private theorem winBackII3_5_155 : Window 5 5 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_5_155
private theorem winBackII3_6_135 : Window 6 6 7 135 139 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_6_135
private theorem winBackII3_6_140 : Window 6 6 7 140 144 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_6_140
private theorem winBackII3_6_145 : Window 6 6 7 145 149 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_6_145
private theorem winBackII3_6_150 : Window 6 6 7 150 154 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_6_150
private theorem winBackII3_6_155 : Window 6 6 7 155 159 4613 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII3_6_155
private theorem wBackII3 : Window 0 6 7 135 159 4613 :=
  (windowS (windowS (windowJ (windowJ winBackII3_0_135 winBackII3_0_140) (windowJ winBackII3_0_145 (windowJ winBackII3_0_150 winBackII3_0_155))) (windowS (windowJ (windowJ winBackII3_1_135 winBackII3_1_140) (windowJ winBackII3_1_145 (windowJ winBackII3_1_150 winBackII3_1_155))) (windowJ (windowJ winBackII3_2_135 winBackII3_2_140) (windowJ winBackII3_2_145 (windowJ winBackII3_2_150 winBackII3_2_155))))) (windowS (windowS (windowJ (windowJ winBackII3_3_135 winBackII3_3_140) (windowJ winBackII3_3_145 (windowJ winBackII3_3_150 winBackII3_3_155))) (windowJ (windowJ winBackII3_4_135 winBackII3_4_140) (windowJ winBackII3_4_145 (windowJ winBackII3_4_150 winBackII3_4_155)))) (windowS (windowJ (windowJ winBackII3_5_135 winBackII3_5_140) (windowJ winBackII3_5_145 (windowJ winBackII3_5_150 winBackII3_5_155))) (windowJ (windowJ winBackII3_6_135 winBackII3_6_140) (windowJ winBackII3_6_145 (windowJ winBackII3_6_150 winBackII3_6_155))))))
private theorem leafBackII3_101 : Branch 0 135 7 4613 159 101 102 :=
  leaf (z:=18308) (d:=570) (g:=3450) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_103 : Branch 0 135 7 4613 159 103 107 :=
  leaf (z:=18308) (d:=550) (g:=3550) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_108 : Branch 0 135 7 4613 159 108 115 :=
  leaf (z:=18308) (d:=500) (g:=3800) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_116 : Branch 0 135 7 4613 159 116 126 :=
  leaf (z:=18308) (d:=420) (g:=4200) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_127 : Branch 0 135 7 4613 159 127 138 :=
  leaf (z:=18308) (d:=310) (g:=4750) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_139 : Branch 0 135 7 4613 159 139 148 :=
  leaf (z:=18308) (d:=190) (g:=5350) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_149 : Branch 0 135 7 4613 159 149 155 :=
  leaf (z:=18308) (d:=90) (g:=5850) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII3_156 : Branch 0 135 7 4613 159 156 159 :=
  leaf (z:=18308) (d:=20) (g:=6200) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII3 : Cover 0 6 7 135 159 0 := cover wBackII3 (join (join (join leafBackII3_101 leafBackII3_103) (join leafBackII3_108 leafBackII3_116)) (join (join leafBackII3_127 leafBackII3_139) (join leafBackII3_149 leafBackII3_156)))
private theorem winBackII4_0_160 : Window 0 0 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_0_160
private theorem winBackII4_0_165 : Window 0 0 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_0_165
private theorem winBackII4_0_170 : Window 0 0 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_0_170
private theorem winBackII4_1_160 : Window 1 1 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_1_160
private theorem winBackII4_1_165 : Window 1 1 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_1_165
private theorem winBackII4_1_170 : Window 1 1 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_1_170
private theorem winBackII4_2_160 : Window 2 2 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_2_160
private theorem winBackII4_2_165 : Window 2 2 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_2_165
private theorem winBackII4_2_170 : Window 2 2 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_2_170
private theorem winBackII4_3_160 : Window 3 3 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_3_160
private theorem winBackII4_3_165 : Window 3 3 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_3_165
private theorem winBackII4_3_170 : Window 3 3 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_3_170
private theorem winBackII4_4_160 : Window 4 4 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_4_160
private theorem winBackII4_4_165 : Window 4 4 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_4_165
private theorem winBackII4_4_170 : Window 4 4 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_4_170
private theorem winBackII4_5_160 : Window 5 5 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_5_160
private theorem winBackII4_5_165 : Window 5 5 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_5_165
private theorem winBackII4_5_170 : Window 5 5 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_5_170
private theorem winBackII4_6_160 : Window 6 6 7 160 164 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_6_160
private theorem winBackII4_6_165 : Window 6 6 7 165 169 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_6_165
private theorem winBackII4_6_170 : Window 6 6 7 170 174 4546 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII4_6_170
private theorem wBackII4 : Window 0 6 7 160 174 4546 :=
  (windowS (windowS (windowJ winBackII4_0_160 (windowJ winBackII4_0_165 winBackII4_0_170)) (windowS (windowJ winBackII4_1_160 (windowJ winBackII4_1_165 winBackII4_1_170)) (windowJ winBackII4_2_160 (windowJ winBackII4_2_165 winBackII4_2_170)))) (windowS (windowS (windowJ winBackII4_3_160 (windowJ winBackII4_3_165 winBackII4_3_170)) (windowJ winBackII4_4_160 (windowJ winBackII4_4_165 winBackII4_4_170))) (windowS (windowJ winBackII4_5_160 (windowJ winBackII4_5_165 winBackII4_5_170)) (windowJ winBackII4_6_160 (windowJ winBackII4_6_165 winBackII4_6_170)))))
private theorem leafBackII4_101 : Branch 0 160 7 4546 174 101 110 :=
  leaf (z:=27235) (d:=720) (g:=3300) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_111 : Branch 0 160 7 4546 174 111 126 :=
  leaf (z:=27235) (d:=620) (g:=3800) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_127 : Branch 0 160 7 4546 174 127 143 :=
  leaf (z:=27235) (d:=460) (g:=4600) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_144 : Branch 0 160 7 4546 174 144 157 :=
  leaf (z:=27235) (d:=290) (g:=5450) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_158 : Branch 0 160 7 4546 174 158 166 :=
  leaf (z:=27235) (d:=150) (g:=6150) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_167 : Branch 0 160 7 4546 174 167 171 :=
  leaf (z:=27235) (d:=60) (g:=6600) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_172 : Branch 0 160 7 4546 174 172 173 :=
  leaf (z:=27235) (d:=10) (g:=6850) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII4_174 : Branch 0 160 7 4546 174 174 174 :=
  leaf (z:=27235) (d:=0) (g:=6940) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII4 : Cover 0 6 7 160 174 0 := cover wBackII4 (join (join (join leafBackII4_101 leafBackII4_111) (join leafBackII4_127 leafBackII4_144)) (join (join leafBackII4_158 leafBackII4_167) (join leafBackII4_172 leafBackII4_174)))
private theorem winBackII5_0_175 : Window 0 0 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_0_175
private theorem winBackII5_0_180 : Window 0 0 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_0_180
private theorem winBackII5_1_175 : Window 1 1 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_1_175
private theorem winBackII5_1_180 : Window 1 1 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_1_180
private theorem winBackII5_2_175 : Window 2 2 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_2_175
private theorem winBackII5_2_180 : Window 2 2 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_2_180
private theorem winBackII5_3_175 : Window 3 3 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_3_175
private theorem winBackII5_3_180 : Window 3 3 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_3_180
private theorem winBackII5_4_175 : Window 4 4 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_4_175
private theorem winBackII5_4_180 : Window 4 4 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_4_180
private theorem winBackII5_5_175 : Window 5 5 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_5_175
private theorem winBackII5_5_180 : Window 5 5 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_5_180
private theorem winBackII5_6_175 : Window 6 6 7 175 179 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_6_175
private theorem winBackII5_6_180 : Window 6 6 7 180 181 4393 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackII5_6_180
private theorem wBackII5 : Window 0 6 7 175 181 4393 :=
  (windowS (windowS (windowJ winBackII5_0_175 winBackII5_0_180) (windowS (windowJ winBackII5_1_175 winBackII5_1_180) (windowJ winBackII5_2_175 winBackII5_2_180))) (windowS (windowS (windowJ winBackII5_3_175 winBackII5_3_180) (windowJ winBackII5_4_175 winBackII5_4_180)) (windowS (windowJ winBackII5_5_175 winBackII5_5_180) (windowJ winBackII5_6_175 winBackII5_6_180))))
private theorem leafBackII5_101 : Branch 0 175 7 4393 181 101 117 :=
  leaf (z:=34712) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII5_118 : Branch 0 175 7 4393 181 118 140 :=
  leaf (z:=34712) (d:=620) (g:=4080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII5_141 : Branch 0 175 7 4393 181 141 160 :=
  leaf (z:=34712) (d:=390) (g:=5230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII5_161 : Branch 0 175 7 4393 181 161 172 :=
  leaf (z:=34712) (d:=190) (g:=6230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII5_173 : Branch 0 175 7 4393 181 173 178 :=
  leaf (z:=34712) (d:=70) (g:=6830) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackII5_179 : Branch 0 175 7 4393 181 179 181 :=
  leaf (z:=34712) (d:=10) (g:=7130) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackII5 : Cover 0 6 7 175 181 0 := cover wBackII5 (join (join leafBackII5_101 (join leafBackII5_118 leafBackII5_141)) (join leafBackII5_161 (join leafBackII5_173 leafBackII5_179)))
theorem certifiedBackII : Cover 0 6 7 101 181 0 := (merge (merge cBackII0 (merge cBackII1 cBackII2)) (merge cBackII3 (merge cBackII4 cBackII5)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
end
