/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP53Boxes
public import WitsBenchmark.BWFeeD







/- Source module: BWCP54B5S32 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay5x138s32L142 : Dual 32 138 5 4883 142 166 140 70744 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s32L142 : Against 32 138 5 4883 140 142 166 70 :=
  single_box (by decide) coeffpay5x138s32L142
private theorem pay5x138s32 : Done 32 39 5 138 140 70 :=
  through (d:=26) wBackBandB1 (by decide) (by decide) (by decide) (by decide)
    pay5x138s32L142 (by decide)
private theorem coeffpay5x141s32L145 : Dual 32 141 5 4683 145 174 149 75766 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L145 : Against 32 141 5 4683 149 145 174 70 :=
  single_box (by decide) coeffpay5x141s32L145
private theorem coeffpay5x141s32L175 : Dual 32 141 5 4683 175 192 149 75766 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L175 : Against 32 141 5 4683 149 175 192 70 :=
  single_box (by decide) coeffpay5x141s32L175
private theorem coeffpay5x141s32L193 : Dual 32 141 5 4683 193 202 149 75766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L193 : Against 32 141 5 4683 149 193 202 70 :=
  single_box (by decide) coeffpay5x141s32L193
private theorem coeffpay5x141s32L203 : Dual 32 141 5 4683 203 206 149 75766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L203 : Against 32 141 5 4683 149 203 206 70 :=
  single_box (by decide) coeffpay5x141s32L203
private theorem pay5x141s32 : Done 32 39 5 141 149 70 :=
  through (d:=57) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x141s32L145 pay5x141s32L175) (glue_i pay5x141s32L193 pay5x141s32L203)) (by decide)
private theorem coeffpay5x150s32L154 : Dual 32 150 5 4683 154 182 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L154 : Against 32 150 5 4683 152 154 182 70 :=
  single_box (by decide) coeffpay5x150s32L154
private theorem coeffpay5x150s32L183 : Dual 32 150 5 4683 183 198 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L183 : Against 32 150 5 4683 152 183 198 70 :=
  single_box (by decide) coeffpay5x150s32L183
private theorem coeffpay5x150s32L199 : Dual 32 150 5 4683 199 207 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L199 : Against 32 150 5 4683 152 199 207 70 :=
  single_box (by decide) coeffpay5x150s32L199
private theorem coeffpay5x150s32L208 : Dual 32 150 5 4683 208 212 152 93161 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L208 : Against 32 150 5 4683 152 208 212 70 :=
  single_box (by decide) coeffpay5x150s32L208
private theorem coeffpay5x150s32L213 : Dual 32 150 5 4683 213 215 152 93161 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L213 : Against 32 150 5 4683 152 213 215 70 :=
  single_box (by decide) coeffpay5x150s32L213
private theorem coeffpay5x150s32L216 : Dual 32 150 5 4683 216 216 152 93161 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L216 : Against 32 150 5 4683 152 216 216 70 :=
  single_box (by decide) coeffpay5x150s32L216
private theorem pay5x150s32 : Done 32 39 5 150 152 70 :=
  through (d:=64) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x150s32L154 (glue_i pay5x150s32L183 pay5x150s32L199)) (glue_i pay5x150s32L208 (glue_i pay5x150s32L213 pay5x150s32L216))) (by decide)
private theorem rawpay5x153s32Bill_32_153 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_153 : Window 32 32 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_153
private theorem rawpay5x153s32Bill_32_157 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_157 : Window 32 32 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_157
private theorem rawpay5x153s32Bill_32_161 : ∀ u : Fin 1, Calc.Quick.Verify 32 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_161 : Window 32 32 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_161
private theorem rawpay5x153s32Bill_33_153 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_153 : Window 33 33 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_153
private theorem rawpay5x153s32Bill_33_157 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_157 : Window 33 33 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_157
private theorem rawpay5x153s32Bill_33_161 : ∀ u : Fin 1, Calc.Quick.Verify 33 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_161 : Window 33 33 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_161
private theorem rawpay5x153s32Bill_34_153 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_153 : Window 34 34 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_153
private theorem rawpay5x153s32Bill_34_157 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_157 : Window 34 34 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_157
private theorem rawpay5x153s32Bill_34_161 : ∀ u : Fin 1, Calc.Quick.Verify 34 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_161 : Window 34 34 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_161
private theorem rawpay5x153s32Bill_35_153 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_153 : Window 35 35 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_153
private theorem rawpay5x153s32Bill_35_157 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_157 : Window 35 35 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_157
private theorem rawpay5x153s32Bill_35_161 : ∀ u : Fin 1, Calc.Quick.Verify 35 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_161 : Window 35 35 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_161
private theorem rawpay5x153s32Bill_36_153 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_153 : Window 36 36 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_153
private theorem rawpay5x153s32Bill_36_157 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_157 : Window 36 36 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_157
private theorem rawpay5x153s32Bill_36_161 : ∀ u : Fin 1, Calc.Quick.Verify 36 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_161 : Window 36 36 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_161
private theorem rawpay5x153s32Bill_37_153 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_153 : Window 37 37 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_153
private theorem rawpay5x153s32Bill_37_157 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_157 : Window 37 37 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_157
private theorem rawpay5x153s32Bill_37_161 : ∀ u : Fin 1, Calc.Quick.Verify 37 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_161 : Window 37 37 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_161
private theorem rawpay5x153s32Bill_38_153 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_153 : Window 38 38 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_153
private theorem rawpay5x153s32Bill_38_157 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_157 : Window 38 38 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_157
private theorem rawpay5x153s32Bill_38_161 : ∀ u : Fin 1, Calc.Quick.Verify 38 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_161 : Window 38 38 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_161
private theorem rawpay5x153s32Bill_39_153 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_153 : Window 39 39 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_153
private theorem rawpay5x153s32Bill_39_157 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_157 : Window 39 39 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_157
private theorem rawpay5x153s32Bill_39_161 : ∀ u : Fin 1, Calc.Quick.Verify 39 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_161 : Window 39 39 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_161
private theorem pay5x153s32Bill : Window 32 39 5 153 161 4579 :=
  (windowS (windowS (windowS (windowJ pay5x153s32Bill_32_153 (windowJ pay5x153s32Bill_32_157 pay5x153s32Bill_32_161)) (windowJ pay5x153s32Bill_33_153 (windowJ pay5x153s32Bill_33_157 pay5x153s32Bill_33_161))) (windowS (windowJ pay5x153s32Bill_34_153 (windowJ pay5x153s32Bill_34_157 pay5x153s32Bill_34_161)) (windowJ pay5x153s32Bill_35_153 (windowJ pay5x153s32Bill_35_157 pay5x153s32Bill_35_161)))) (windowS (windowS (windowJ pay5x153s32Bill_36_153 (windowJ pay5x153s32Bill_36_157 pay5x153s32Bill_36_161)) (windowJ pay5x153s32Bill_37_153 (windowJ pay5x153s32Bill_37_157 pay5x153s32Bill_37_161))) (windowS (windowJ pay5x153s32Bill_38_153 (windowJ pay5x153s32Bill_38_157 pay5x153s32Bill_38_161)) (windowJ pay5x153s32Bill_39_153 (windowJ pay5x153s32Bill_39_157 pay5x153s32Bill_39_161)))))
private theorem coeffpay5x153s32L157 : Dual 32 153 5 4579 157 186 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L157 : Against 32 153 5 4579 161 157 186 70 :=
  single_box (by decide) coeffpay5x153s32L157
private theorem coeffpay5x153s32L187 : Dual 32 153 5 4579 187 202 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L187 : Against 32 153 5 4579 161 187 202 70 :=
  single_box (by decide) coeffpay5x153s32L187
private theorem coeffpay5x153s32L203 : Dual 32 153 5 4579 203 211 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L203 : Against 32 153 5 4579 161 203 211 70 :=
  single_box (by decide) coeffpay5x153s32L203
private theorem coeffpay5x153s32L212 : Dual 32 153 5 4579 212 216 161 99839 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L212 : Against 32 153 5 4579 161 212 216 70 :=
  single_box (by decide) coeffpay5x153s32L212
private theorem coeffpay5x153s32L217 : Dual 32 153 5 4579 217 220 161 99839 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L217 : Against 32 153 5 4579 161 217 220 70 :=
  single_box (by decide) coeffpay5x153s32L217
private theorem coeffpay5x153s32L221 : Dual 32 153 5 4579 221 223 161 99839 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L221 : Against 32 153 5 4579 161 221 223 70 :=
  single_box (by decide) coeffpay5x153s32L221
private theorem coeffpay5x153s32L224 : Dual 32 153 5 4579 224 226 161 99839 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L224 : Against 32 153 5 4579 161 224 226 70 :=
  single_box (by decide) coeffpay5x153s32L224
private theorem coeffpay5x153s32L227 : Dual 32 153 5 4579 227 229 161 99839 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L227 : Against 32 153 5 4579 161 227 229 70 :=
  single_box (by decide) coeffpay5x153s32L227
private theorem coeffpay5x153s32L230 : Dual 32 153 5 4579 230 234 161 99839 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L230 : Against 32 153 5 4579 161 230 234 70 :=
  single_box (by decide) coeffpay5x153s32L230
private theorem coeffpay5x153s32L235 : Dual 32 153 5 4579 235 235 161 99839 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L235 : Against 32 153 5 4579 161 235 235 70 :=
  single_box (by decide) coeffpay5x153s32L235
private theorem pay5x153s32 : Done 32 39 5 153 161 70 :=
  through (d:=74) pay5x153s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x153s32L157 pay5x153s32L187) (glue_i pay5x153s32L203 (glue_i pay5x153s32L212 pay5x153s32L217))) (glue_i (glue_i pay5x153s32L221 pay5x153s32L224) (glue_i pay5x153s32L227 (glue_i pay5x153s32L230 pay5x153s32L235)))) (by decide)
private theorem rawpay5x162s32Bill_32_162 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_162 : Window 32 32 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_162
private theorem rawpay5x162s32Bill_32_166 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_166 : Window 32 32 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_166
private theorem rawpay5x162s32Bill_32_170 : ∀ u : Fin 1, Calc.Quick.Verify 32 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_170 : Window 32 32 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_170
private theorem rawpay5x162s32Bill_33_162 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_162 : Window 33 33 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_162
private theorem rawpay5x162s32Bill_33_166 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_166 : Window 33 33 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_166
private theorem rawpay5x162s32Bill_33_170 : ∀ u : Fin 1, Calc.Quick.Verify 33 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_170 : Window 33 33 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_170
private theorem rawpay5x162s32Bill_34_162 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_162 : Window 34 34 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_162
private theorem rawpay5x162s32Bill_34_166 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_166 : Window 34 34 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_166
private theorem rawpay5x162s32Bill_34_170 : ∀ u : Fin 1, Calc.Quick.Verify 34 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_170 : Window 34 34 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_170
private theorem rawpay5x162s32Bill_35_162 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_162 : Window 35 35 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_162
private theorem rawpay5x162s32Bill_35_166 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_166 : Window 35 35 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_166
private theorem rawpay5x162s32Bill_35_170 : ∀ u : Fin 1, Calc.Quick.Verify 35 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_170 : Window 35 35 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_170
private theorem rawpay5x162s32Bill_36_162 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_162 : Window 36 36 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_162
private theorem rawpay5x162s32Bill_36_166 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_166 : Window 36 36 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_166
private theorem rawpay5x162s32Bill_36_170 : ∀ u : Fin 1, Calc.Quick.Verify 36 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_170 : Window 36 36 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_170
private theorem rawpay5x162s32Bill_37_162 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_162 : Window 37 37 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_162
private theorem rawpay5x162s32Bill_37_166 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_166 : Window 37 37 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_166
private theorem rawpay5x162s32Bill_37_170 : ∀ u : Fin 1, Calc.Quick.Verify 37 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_170 : Window 37 37 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_170
private theorem rawpay5x162s32Bill_38_162 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_162 : Window 38 38 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_162
private theorem rawpay5x162s32Bill_38_166 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_166 : Window 38 38 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_166
private theorem rawpay5x162s32Bill_38_170 : ∀ u : Fin 1, Calc.Quick.Verify 38 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_170 : Window 38 38 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_170
private theorem rawpay5x162s32Bill_39_162 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_162 : Window 39 39 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_162
private theorem rawpay5x162s32Bill_39_166 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_166 : Window 39 39 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_166
private theorem rawpay5x162s32Bill_39_170 : ∀ u : Fin 1, Calc.Quick.Verify 39 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_170 : Window 39 39 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_170
private theorem pay5x162s32Bill : Window 32 39 5 162 170 4448 :=
  (windowS (windowS (windowS (windowJ pay5x162s32Bill_32_162 (windowJ pay5x162s32Bill_32_166 pay5x162s32Bill_32_170)) (windowJ pay5x162s32Bill_33_162 (windowJ pay5x162s32Bill_33_166 pay5x162s32Bill_33_170))) (windowS (windowJ pay5x162s32Bill_34_162 (windowJ pay5x162s32Bill_34_166 pay5x162s32Bill_34_170)) (windowJ pay5x162s32Bill_35_162 (windowJ pay5x162s32Bill_35_166 pay5x162s32Bill_35_170)))) (windowS (windowS (windowJ pay5x162s32Bill_36_162 (windowJ pay5x162s32Bill_36_166 pay5x162s32Bill_36_170)) (windowJ pay5x162s32Bill_37_162 (windowJ pay5x162s32Bill_37_166 pay5x162s32Bill_37_170))) (windowS (windowJ pay5x162s32Bill_38_162 (windowJ pay5x162s32Bill_38_166 pay5x162s32Bill_38_170)) (windowJ pay5x162s32Bill_39_162 (windowJ pay5x162s32Bill_39_166 pay5x162s32Bill_39_170)))))
private theorem coeffpay5x162s32L166 : Dual 32 162 5 4448 166 197 170 123009 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L166 : Against 32 162 5 4448 170 166 197 70 :=
  single_box (by decide) coeffpay5x162s32L166
private theorem coeffpay5x162s32L198 : Dual 32 162 5 4448 198 213 170 123009 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L198 : Against 32 162 5 4448 170 198 213 70 :=
  single_box (by decide) coeffpay5x162s32L198
private theorem coeffpay5x162s32L214 : Dual 32 162 5 4448 214 223 170 123009 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L214 : Against 32 162 5 4448 170 214 223 70 :=
  single_box (by decide) coeffpay5x162s32L214
private theorem coeffpay5x162s32L224 : Dual 32 162 5 4448 224 230 170 123009 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L224 : Against 32 162 5 4448 170 224 230 70 :=
  single_box (by decide) coeffpay5x162s32L224
private theorem pay5x162s32 : Done 32 39 5 162 170 70 :=
  through (d:=60) pay5x162s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x162s32L166 pay5x162s32L198) (glue_i pay5x162s32L214 pay5x162s32L224)) (by decide)
private theorem coeffpay5x171s32L175 : Dual 32 171 5 4368 175 206 179 151801 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L175 : Against 32 171 5 4368 179 175 206 70 :=
  single_box (by decide) coeffpay5x171s32L175
private theorem coeffpay5x171s32L207 : Dual 32 171 5 4368 207 222 179 151801 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L207 : Against 32 171 5 4368 179 207 222 70 :=
  single_box (by decide) coeffpay5x171s32L207
private theorem coeffpay5x171s32L223 : Dual 32 171 5 4368 223 229 179 151801 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L223 : Against 32 171 5 4368 179 223 229 70 :=
  single_box (by decide) coeffpay5x171s32L223
private theorem pay5x171s32 : Done 32 39 5 171 179 70 :=
  through (d:=50) wBackBandB3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x171s32L175 (glue_i pay5x171s32L207 pay5x171s32L223)) (by decide)
private theorem rawpay5x180s32Bill_32_180 : ∀ u : Fin 2, Calc.Quick.Verify 32 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_32_180 : Window 32 32 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_32_180
private theorem rawpay5x180s32Bill_33_180 : ∀ u : Fin 2, Calc.Quick.Verify 33 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_33_180 : Window 33 33 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_33_180
private theorem rawpay5x180s32Bill_34_180 : ∀ u : Fin 2, Calc.Quick.Verify 34 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_34_180 : Window 34 34 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_34_180
private theorem rawpay5x180s32Bill_35_180 : ∀ u : Fin 2, Calc.Quick.Verify 35 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_35_180 : Window 35 35 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_35_180
private theorem rawpay5x180s32Bill_36_180 : ∀ u : Fin 2, Calc.Quick.Verify 36 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_36_180 : Window 36 36 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_36_180
private theorem rawpay5x180s32Bill_37_180 : ∀ u : Fin 2, Calc.Quick.Verify 37 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_37_180 : Window 37 37 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_37_180
private theorem rawpay5x180s32Bill_38_180 : ∀ u : Fin 2, Calc.Quick.Verify 38 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_38_180 : Window 38 38 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_38_180
private theorem rawpay5x180s32Bill_39_180 : ∀ u : Fin 2, Calc.Quick.Verify 39 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_39_180 : Window 39 39 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_39_180
private theorem pay5x180s32Bill : Window 32 39 5 180 181 4201 :=
  (windowS (windowS (windowS pay5x180s32Bill_32_180 pay5x180s32Bill_33_180) (windowS pay5x180s32Bill_34_180 pay5x180s32Bill_35_180)) (windowS (windowS pay5x180s32Bill_36_180 pay5x180s32Bill_37_180) (windowS pay5x180s32Bill_38_180 pay5x180s32Bill_39_180)))
private theorem coeffpay5x180s32L184 : Dual 32 180 5 4201 184 196 181 187643 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x180s32L184 : Against 32 180 5 4201 181 184 196 70 :=
  single_box (by decide) coeffpay5x180s32L184
private theorem pay5x180s32 : Done 32 39 5 180 181 70 :=
  through (d:=15) pay5x180s32Bill (by decide) (by decide) (by decide) (by decide)
    pay5x180s32L184 (by decide)
theorem paid5from32 : Done 32 39 5 138 181 70 :=
  (glue_j (glue_j pay5x138s32 (glue_j pay5x141s32 pay5x150s32)) (glue_j (glue_j pay5x153s32 pay5x162s32) (glue_j pay5x171s32 pay5x180s32)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B5S5 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay5x138s5L142 : Dual 5 138 5 4636 142 156 146 17731 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s5L142 : Against 5 138 5 4636 146 142 156 70 :=
  single_box (by decide) coeffpay5x138s5L142
private theorem coeffpay5x138s5L157 : Dual 5 138 5 4636 157 166 146 17731 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s5L157 : Against 5 138 5 4636 146 157 166 70 :=
  single_box (by decide) coeffpay5x138s5L157
private theorem pay5x138s5 : Done 5 6 5 138 146 70 :=
  through (d:=20) wBackNext5 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s5L142 pay5x138s5L157) (by decide)
private theorem rawpay5x147s5Bill_5_147 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (147+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (147+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (147+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 147 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_147 : Window 5 5 5 147 150 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_147
private theorem rawpay5x147s5Bill_5_151 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (151+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (151+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 151 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_151 : Window 5 5 5 151 154 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_151
private theorem rawpay5x147s5Bill_5_155 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (155+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (155+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 155 1 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_155 : Window 5 5 5 155 155 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_155
private theorem rawpay5x147s5Bill_6_147 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (147+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (147+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (147+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 147 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_147 : Window 6 6 5 147 150 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_147
private theorem rawpay5x147s5Bill_6_151 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (151+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (151+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 151 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_151 : Window 6 6 5 151 154 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_151
private theorem rawpay5x147s5Bill_6_155 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (155+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (155+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 155 1 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_155 : Window 6 6 5 155 155 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_155
private theorem pay5x147s5Bill : Window 5 6 5 147 155 4437 :=
  (windowS (windowJ pay5x147s5Bill_5_147 (windowJ pay5x147s5Bill_5_151 pay5x147s5Bill_5_155)) (windowJ pay5x147s5Bill_6_147 (windowJ pay5x147s5Bill_6_151 pay5x147s5Bill_6_155)))
private theorem coeffpay5x147s5L151 : Dual 5 147 5 4437 151 171 155 20680 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L151 : Against 5 147 5 4437 155 151 171 70 :=
  single_box (by decide) coeffpay5x147s5L151
private theorem coeffpay5x147s5L172 : Dual 5 147 5 4437 172 183 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L172 : Against 5 147 5 4437 155 172 183 70 :=
  single_box (by decide) coeffpay5x147s5L172
private theorem coeffpay5x147s5L184 : Dual 5 147 5 4437 184 191 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L184 : Against 5 147 5 4437 155 184 191 70 :=
  single_box (by decide) coeffpay5x147s5L184
private theorem coeffpay5x147s5L192 : Dual 5 147 5 4437 192 197 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L192 : Against 5 147 5 4437 155 192 197 70 :=
  single_box (by decide) coeffpay5x147s5L192
private theorem coeffpay5x147s5L198 : Dual 5 147 5 4437 198 202 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L198 : Against 5 147 5 4437 155 198 202 70 :=
  single_box (by decide) coeffpay5x147s5L198
private theorem coeffpay5x147s5L203 : Dual 5 147 5 4437 203 207 155 20680 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L203 : Against 5 147 5 4437 155 203 207 70 :=
  single_box (by decide) coeffpay5x147s5L203
private theorem coeffpay5x147s5L208 : Dual 5 147 5 4437 208 210 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L208 : Against 5 147 5 4437 155 208 210 70 :=
  single_box (by decide) coeffpay5x147s5L208
private theorem pay5x147s5 : Done 5 6 5 147 155 70 :=
  through (d:=55) pay5x147s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s5L151 (glue_i pay5x147s5L172 pay5x147s5L184)) (glue_i (glue_i pay5x147s5L192 pay5x147s5L198) (glue_i pay5x147s5L203 pay5x147s5L208))) (by decide)
private theorem rawpay5x156s5Bill_5_156 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (156+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (156+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (156+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 156 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_156 : Window 5 5 5 156 159 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_156
private theorem rawpay5x156s5Bill_5_160 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (160+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (160+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 160 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_160 : Window 5 5 5 160 163 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_160
private theorem rawpay5x156s5Bill_5_164 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (164+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (164+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 164 1 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_164 : Window 5 5 5 164 164 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_164
private theorem rawpay5x156s5Bill_6_156 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (156+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (156+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (156+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 156 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_156 : Window 6 6 5 156 159 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_156
private theorem rawpay5x156s5Bill_6_160 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (160+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (160+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 160 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_160 : Window 6 6 5 160 163 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_160
private theorem rawpay5x156s5Bill_6_164 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (164+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (164+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 164 1 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_164 : Window 6 6 5 164 164 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_164
private theorem pay5x156s5Bill : Window 5 6 5 156 164 4383 :=
  (windowS (windowJ pay5x156s5Bill_5_156 (windowJ pay5x156s5Bill_5_160 pay5x156s5Bill_5_164)) (windowJ pay5x156s5Bill_6_156 (windowJ pay5x156s5Bill_6_160 pay5x156s5Bill_6_164)))
private theorem coeffpay5x156s5L160 : Dual 5 156 5 4383 160 180 164 24140 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L160 : Against 5 156 5 4383 164 160 180 70 :=
  single_box (by decide) coeffpay5x156s5L160
private theorem coeffpay5x156s5L181 : Dual 5 156 5 4383 181 192 164 24140 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L181 : Against 5 156 5 4383 164 181 192 70 :=
  single_box (by decide) coeffpay5x156s5L181
private theorem coeffpay5x156s5L193 : Dual 5 156 5 4383 193 199 164 24140 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L193 : Against 5 156 5 4383 164 193 199 70 :=
  single_box (by decide) coeffpay5x156s5L193
private theorem coeffpay5x156s5L200 : Dual 5 156 5 4383 200 205 164 24140 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L200 : Against 5 156 5 4383 164 200 205 70 :=
  single_box (by decide) coeffpay5x156s5L200
private theorem coeffpay5x156s5L206 : Dual 5 156 5 4383 206 211 164 24140 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L206 : Against 5 156 5 4383 164 206 211 70 :=
  single_box (by decide) coeffpay5x156s5L206
private theorem coeffpay5x156s5L212 : Dual 5 156 5 4383 212 216 164 24140 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L212 : Against 5 156 5 4383 164 212 216 70 :=
  single_box (by decide) coeffpay5x156s5L212
private theorem pay5x156s5 : Done 5 6 5 156 164 70 :=
  through (d:=52) pay5x156s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x156s5L160 (glue_i pay5x156s5L181 pay5x156s5L193)) (glue_i pay5x156s5L200 (glue_i pay5x156s5L206 pay5x156s5L212))) (by decide)
private theorem rawpay5x165s5Bill_5_165 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (165+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (165+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 165 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_165 : Window 5 5 5 165 168 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_165
private theorem rawpay5x165s5Bill_5_169 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (169+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (169+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 169 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_169 : Window 5 5 5 169 172 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_169
private theorem rawpay5x165s5Bill_5_173 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (173+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (173+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (173+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 173 1 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_173 : Window 5 5 5 173 173 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_173
private theorem rawpay5x165s5Bill_6_165 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (165+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (165+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 165 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_165 : Window 6 6 5 165 168 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_165
private theorem rawpay5x165s5Bill_6_169 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (169+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (169+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 169 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_169 : Window 6 6 5 169 172 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_169
private theorem rawpay5x165s5Bill_6_173 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (173+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (173+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (173+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 173 1 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_173 : Window 6 6 5 173 173 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_173
private theorem pay5x165s5Bill : Window 5 6 5 165 173 4341 :=
  (windowS (windowJ pay5x165s5Bill_5_165 (windowJ pay5x165s5Bill_5_169 pay5x165s5Bill_5_173)) (windowJ pay5x165s5Bill_6_165 (windowJ pay5x165s5Bill_6_169 pay5x165s5Bill_6_173)))
private theorem coeffpay5x165s5L169 : Dual 5 165 5 4341 169 188 173 28207 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L169 : Against 5 165 5 4341 173 169 188 70 :=
  single_box (by decide) coeffpay5x165s5L169
private theorem coeffpay5x165s5L189 : Dual 5 165 5 4341 189 199 173 28207 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L189 : Against 5 165 5 4341 173 189 199 70 :=
  single_box (by decide) coeffpay5x165s5L189
private theorem coeffpay5x165s5L200 : Dual 5 165 5 4341 200 206 173 28207 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L200 : Against 5 165 5 4341 173 200 206 70 :=
  single_box (by decide) coeffpay5x165s5L200
private theorem coeffpay5x165s5L207 : Dual 5 165 5 4341 207 212 173 28207 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L207 : Against 5 165 5 4341 173 207 212 70 :=
  single_box (by decide) coeffpay5x165s5L207
private theorem coeffpay5x165s5L213 : Dual 5 165 5 4341 213 219 173 28207 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L213 : Against 5 165 5 4341 173 213 219 70 :=
  single_box (by decide) coeffpay5x165s5L213
private theorem pay5x165s5 : Done 5 6 5 165 173 70 :=
  through (d:=46) pay5x165s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x165s5L169 pay5x165s5L189) (glue_i pay5x165s5L200 (glue_i pay5x165s5L207 pay5x165s5L213))) (by decide)
private theorem rawpay5x174s5Bill_5_174 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (174+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 174 4 4320 (by decide +kernel)
private theorem pay5x174s5Bill_5_174 : Window 5 5 5 174 177 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_5_174
private theorem rawpay5x174s5Bill_5_178 : ∀ u : Fin 2, Calc.Quick.Verify 5 5 (178+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 5 (178+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (178+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 178 2 4320 (by decide +kernel)
private theorem pay5x174s5Bill_5_178 : Window 5 5 5 178 179 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_5_178
private theorem rawpay5x174s5Bill_6_174 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (174+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 174 4 4320 (by decide +kernel)
private theorem pay5x174s5Bill_6_174 : Window 6 6 5 174 177 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_6_174
private theorem rawpay5x174s5Bill_6_178 : ∀ u : Fin 2, Calc.Quick.Verify 6 5 (178+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 6 (178+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (178+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 178 2 4320 (by decide +kernel)
private theorem pay5x174s5Bill_6_178 : Window 6 6 5 178 179 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_6_178
private theorem pay5x174s5Bill : Window 5 6 5 174 179 4320 :=
  (windowS (windowJ pay5x174s5Bill_5_174 pay5x174s5Bill_5_178) (windowJ pay5x174s5Bill_6_174 pay5x174s5Bill_6_178))
private theorem coeffpay5x174s5L178 : Dual 5 174 5 4320 178 195 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L178 : Against 5 174 5 4320 179 178 195 70 :=
  single_box (by decide) coeffpay5x174s5L178
private theorem coeffpay5x174s5L196 : Dual 5 174 5 4320 196 204 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L196 : Against 5 174 5 4320 179 196 204 70 :=
  single_box (by decide) coeffpay5x174s5L196
private theorem coeffpay5x174s5L205 : Dual 5 174 5 4320 205 211 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L205 : Against 5 174 5 4320 179 205 211 70 :=
  single_box (by decide) coeffpay5x174s5L205
private theorem coeffpay5x174s5L212 : Dual 5 174 5 4320 212 217 179 32995 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L212 : Against 5 174 5 4320 179 212 217 70 :=
  single_box (by decide) coeffpay5x174s5L212
private theorem coeffpay5x174s5L218 : Dual 5 174 5 4320 218 222 179 32995 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L218 : Against 5 174 5 4320 179 218 222 70 :=
  single_box (by decide) coeffpay5x174s5L218
private theorem pay5x174s5 : Done 5 6 5 174 179 70 :=
  through (d:=43) pay5x174s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x174s5L178 pay5x174s5L196) (glue_i pay5x174s5L205 (glue_i pay5x174s5L212 pay5x174s5L218))) (by decide)
theorem paid5from5 : Done 5 6 5 138 179 70 :=
  (glue_j (glue_j pay5x138s5 pay5x147s5) (glue_j pay5x156s5 (glue_j pay5x165s5 pay5x174s5)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B5S7 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay5x138s7L142 : Dual 7 138 5 4704 142 156 141 19642 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L142 : Against 7 138 5 4704 141 142 156 70 :=
  single_box (by decide) coeffpay5x138s7L142
private theorem coeffpay5x138s7L157 : Dual 7 138 5 4704 157 167 141 19642 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L157 : Against 7 138 5 4704 141 157 167 70 :=
  single_box (by decide) coeffpay5x138s7L157
private theorem coeffpay5x138s7L168 : Dual 7 138 5 4704 168 172 141 19642 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L168 : Against 7 138 5 4704 141 168 172 70 :=
  single_box (by decide) coeffpay5x138s7L168
private theorem pay5x138s7 : Done 7 11 5 138 141 70 :=
  through (d:=31) wBackBandA4 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s7L142 (glue_i pay5x138s7L157 pay5x138s7L168)) (by decide)
private theorem coeffpay5x142s7L146 : Dual 7 142 5 4636 146 162 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L146 : Against 7 142 5 4636 144 146 162 70 :=
  single_box (by decide) coeffpay5x142s7L146
private theorem coeffpay5x142s7L163 : Dual 7 142 5 4636 163 173 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L163 : Against 7 142 5 4636 144 163 173 70 :=
  single_box (by decide) coeffpay5x142s7L163
private theorem coeffpay5x142s7L174 : Dual 7 142 5 4636 174 180 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L174 : Against 7 142 5 4636 144 174 180 70 :=
  single_box (by decide) coeffpay5x142s7L174
private theorem coeffpay5x142s7L181 : Dual 7 142 5 4636 181 184 144 21064 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L181 : Against 7 142 5 4636 144 181 184 70 :=
  single_box (by decide) coeffpay5x142s7L181
private theorem coeffpay5x142s7L185 : Dual 7 142 5 4636 185 186 144 21064 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L185 : Against 7 142 5 4636 144 185 186 70 :=
  single_box (by decide) coeffpay5x142s7L185
private theorem pay5x142s7 : Done 7 11 5 142 144 70 :=
  through (d:=42) wBackBandA5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x142s7L146 pay5x142s7L163) (glue_i pay5x142s7L174 (glue_i pay5x142s7L181 pay5x142s7L185))) (by decide)
private theorem rawpay5x145s7Bill_7_145 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_145 : Window 7 7 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_145
private theorem rawpay5x145s7Bill_7_149 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_149 : Window 7 7 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_149
private theorem rawpay5x145s7Bill_7_153 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_153 : Window 7 7 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_153
private theorem rawpay5x145s7Bill_8_145 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_145 : Window 8 8 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_145
private theorem rawpay5x145s7Bill_8_149 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_149 : Window 8 8 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_149
private theorem rawpay5x145s7Bill_8_153 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_153 : Window 8 8 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_153
private theorem rawpay5x145s7Bill_9_145 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_145 : Window 9 9 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_145
private theorem rawpay5x145s7Bill_9_149 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_149 : Window 9 9 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_149
private theorem rawpay5x145s7Bill_9_153 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_153 : Window 9 9 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_153
private theorem rawpay5x145s7Bill_10_145 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_145 : Window 10 10 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_145
private theorem rawpay5x145s7Bill_10_149 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_149 : Window 10 10 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_149
private theorem rawpay5x145s7Bill_10_153 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_153 : Window 10 10 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_153
private theorem rawpay5x145s7Bill_11_145 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_145 : Window 11 11 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_145
private theorem rawpay5x145s7Bill_11_149 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_149 : Window 11 11 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_149
private theorem rawpay5x145s7Bill_11_153 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_153 : Window 11 11 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_153
private theorem pay5x145s7Bill : Window 7 11 5 145 153 4447 :=
  (windowS (windowS (windowJ pay5x145s7Bill_7_145 (windowJ pay5x145s7Bill_7_149 pay5x145s7Bill_7_153)) (windowJ pay5x145s7Bill_8_145 (windowJ pay5x145s7Bill_8_149 pay5x145s7Bill_8_153))) (windowS (windowJ pay5x145s7Bill_9_145 (windowJ pay5x145s7Bill_9_149 pay5x145s7Bill_9_153)) (windowS (windowJ pay5x145s7Bill_10_145 (windowJ pay5x145s7Bill_10_149 pay5x145s7Bill_10_153)) (windowJ pay5x145s7Bill_11_145 (windowJ pay5x145s7Bill_11_149 pay5x145s7Bill_11_153)))))
private theorem coeffpay5x145s7L149 : Dual 7 145 5 4447 149 170 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L149 : Against 7 145 5 4447 153 149 170 70 :=
  single_box (by decide) coeffpay5x145s7L149
private theorem coeffpay5x145s7L171 : Dual 7 145 5 4447 171 184 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L171 : Against 7 145 5 4447 153 171 184 70 :=
  single_box (by decide) coeffpay5x145s7L171
private theorem coeffpay5x145s7L185 : Dual 7 145 5 4447 185 193 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L185 : Against 7 145 5 4447 153 185 193 70 :=
  single_box (by decide) coeffpay5x145s7L185
private theorem coeffpay5x145s7L194 : Dual 7 145 5 4447 194 199 153 22199 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L194 : Against 7 145 5 4447 153 194 199 70 :=
  single_box (by decide) coeffpay5x145s7L194
private theorem coeffpay5x145s7L200 : Dual 7 145 5 4447 200 205 153 22199 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L200 : Against 7 145 5 4447 153 200 205 70 :=
  single_box (by decide) coeffpay5x145s7L200
private theorem coeffpay5x145s7L206 : Dual 7 145 5 4447 206 212 153 22199 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L206 : Against 7 145 5 4447 153 206 212 70 :=
  single_box (by decide) coeffpay5x145s7L206
private theorem coeffpay5x145s7L213 : Dual 7 145 5 4447 213 213 153 22199 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L213 : Against 7 145 5 4447 153 213 213 70 :=
  single_box (by decide) coeffpay5x145s7L213
private theorem pay5x145s7 : Done 7 11 5 145 153 70 :=
  through (d:=60) pay5x145s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x145s7L149 (glue_i pay5x145s7L171 pay5x145s7L185)) (glue_i (glue_i pay5x145s7L194 pay5x145s7L200) (glue_i pay5x145s7L206 pay5x145s7L213))) (by decide)
private theorem rawpay5x154s7Bill_7_154 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_154 : Window 7 7 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_154
private theorem rawpay5x154s7Bill_7_158 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_158 : Window 7 7 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_158
private theorem rawpay5x154s7Bill_7_162 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_162 : Window 7 7 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_162
private theorem rawpay5x154s7Bill_8_154 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_154 : Window 8 8 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_154
private theorem rawpay5x154s7Bill_8_158 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_158 : Window 8 8 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_158
private theorem rawpay5x154s7Bill_8_162 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_162 : Window 8 8 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_162
private theorem rawpay5x154s7Bill_9_154 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_154 : Window 9 9 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_154
private theorem rawpay5x154s7Bill_9_158 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_158 : Window 9 9 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_158
private theorem rawpay5x154s7Bill_9_162 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_162 : Window 9 9 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_162
private theorem rawpay5x154s7Bill_10_154 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_154 : Window 10 10 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_154
private theorem rawpay5x154s7Bill_10_158 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_158 : Window 10 10 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_158
private theorem rawpay5x154s7Bill_10_162 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_162 : Window 10 10 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_162
private theorem rawpay5x154s7Bill_11_154 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_154 : Window 11 11 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_154
private theorem rawpay5x154s7Bill_11_158 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_158 : Window 11 11 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_158
private theorem rawpay5x154s7Bill_11_162 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_162 : Window 11 11 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_162
private theorem pay5x154s7Bill : Window 7 11 5 154 162 4388 :=
  (windowS (windowS (windowJ pay5x154s7Bill_7_154 (windowJ pay5x154s7Bill_7_158 pay5x154s7Bill_7_162)) (windowJ pay5x154s7Bill_8_154 (windowJ pay5x154s7Bill_8_158 pay5x154s7Bill_8_162))) (windowS (windowJ pay5x154s7Bill_9_154 (windowJ pay5x154s7Bill_9_158 pay5x154s7Bill_9_162)) (windowS (windowJ pay5x154s7Bill_10_154 (windowJ pay5x154s7Bill_10_158 pay5x154s7Bill_10_162)) (windowJ pay5x154s7Bill_11_154 (windowJ pay5x154s7Bill_11_158 pay5x154s7Bill_11_162)))))
private theorem coeffpay5x154s7L158 : Dual 7 154 5 4388 158 180 162 26003 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L158 : Against 7 154 5 4388 162 158 180 70 :=
  single_box (by decide) coeffpay5x154s7L158
private theorem coeffpay5x154s7L181 : Dual 7 154 5 4388 181 193 162 26003 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L181 : Against 7 154 5 4388 162 181 193 70 :=
  single_box (by decide) coeffpay5x154s7L181
private theorem coeffpay5x154s7L194 : Dual 7 154 5 4388 194 201 162 26003 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L194 : Against 7 154 5 4388 162 194 201 70 :=
  single_box (by decide) coeffpay5x154s7L194
private theorem coeffpay5x154s7L202 : Dual 7 154 5 4388 202 208 162 26003 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L202 : Against 7 154 5 4388 162 202 208 70 :=
  single_box (by decide) coeffpay5x154s7L202
private theorem coeffpay5x154s7L209 : Dual 7 154 5 4388 209 214 162 26003 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L209 : Against 7 154 5 4388 162 209 214 70 :=
  single_box (by decide) coeffpay5x154s7L209
private theorem pay5x154s7 : Done 7 11 5 154 162 70 :=
  through (d:=52) pay5x154s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x154s7L158 pay5x154s7L181) (glue_i pay5x154s7L194 (glue_i pay5x154s7L202 pay5x154s7L209))) (by decide)
private theorem rawpay5x163s7Bill_7_163 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_163 : Window 7 7 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_163
private theorem rawpay5x163s7Bill_7_167 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_167 : Window 7 7 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_167
private theorem rawpay5x163s7Bill_7_171 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_171 : Window 7 7 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_171
private theorem rawpay5x163s7Bill_8_163 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_163 : Window 8 8 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_163
private theorem rawpay5x163s7Bill_8_167 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_167 : Window 8 8 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_167
private theorem rawpay5x163s7Bill_8_171 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_171 : Window 8 8 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_171
private theorem rawpay5x163s7Bill_9_163 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_163 : Window 9 9 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_163
private theorem rawpay5x163s7Bill_9_167 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_167 : Window 9 9 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_167
private theorem rawpay5x163s7Bill_9_171 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_171 : Window 9 9 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_171
private theorem rawpay5x163s7Bill_10_163 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_163 : Window 10 10 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_163
private theorem rawpay5x163s7Bill_10_167 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_167 : Window 10 10 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_167
private theorem rawpay5x163s7Bill_10_171 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_171 : Window 10 10 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_171
private theorem rawpay5x163s7Bill_11_163 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_163 : Window 11 11 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_163
private theorem rawpay5x163s7Bill_11_167 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_167 : Window 11 11 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_167
private theorem rawpay5x163s7Bill_11_171 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_171 : Window 11 11 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_171
private theorem pay5x163s7Bill : Window 7 11 5 163 171 4343 :=
  (windowS (windowS (windowJ pay5x163s7Bill_7_163 (windowJ pay5x163s7Bill_7_167 pay5x163s7Bill_7_171)) (windowJ pay5x163s7Bill_8_163 (windowJ pay5x163s7Bill_8_167 pay5x163s7Bill_8_171))) (windowS (windowJ pay5x163s7Bill_9_163 (windowJ pay5x163s7Bill_9_167 pay5x163s7Bill_9_171)) (windowS (windowJ pay5x163s7Bill_10_163 (windowJ pay5x163s7Bill_10_167 pay5x163s7Bill_10_171)) (windowJ pay5x163s7Bill_11_163 (windowJ pay5x163s7Bill_11_167 pay5x163s7Bill_11_171)))))
private theorem coeffpay5x163s7L167 : Dual 7 163 5 4343 167 188 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L167 : Against 7 163 5 4343 171 167 188 70 :=
  single_box (by decide) coeffpay5x163s7L167
private theorem coeffpay5x163s7L189 : Dual 7 163 5 4343 189 200 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L189 : Against 7 163 5 4343 171 189 200 70 :=
  single_box (by decide) coeffpay5x163s7L189
private theorem coeffpay5x163s7L201 : Dual 7 163 5 4343 201 208 171 30490 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L201 : Against 7 163 5 4343 171 201 208 70 :=
  single_box (by decide) coeffpay5x163s7L201
private theorem coeffpay5x163s7L209 : Dual 7 163 5 4343 209 216 171 30490 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L209 : Against 7 163 5 4343 171 209 216 70 :=
  single_box (by decide) coeffpay5x163s7L209
private theorem coeffpay5x163s7L217 : Dual 7 163 5 4343 217 217 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L217 : Against 7 163 5 4343 171 217 217 70 :=
  single_box (by decide) coeffpay5x163s7L217
private theorem pay5x163s7 : Done 7 11 5 163 171 70 :=
  through (d:=46) pay5x163s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x163s7L167 pay5x163s7L189) (glue_i pay5x163s7L201 (glue_i pay5x163s7L209 pay5x163s7L217))) (by decide)
private theorem rawpay5x172s7Bill_7_172 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 7 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_7_172 : Window 7 7 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_7_172
private theorem rawpay5x172s7Bill_7_176 : ∀ u : Fin 3, Calc.Quick.Verify 7 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 7 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_7_176 : Window 7 7 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_7_176
private theorem rawpay5x172s7Bill_8_172 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 8 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_8_172 : Window 8 8 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_8_172
private theorem rawpay5x172s7Bill_8_176 : ∀ u : Fin 3, Calc.Quick.Verify 8 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 8 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_8_176 : Window 8 8 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_8_176
private theorem rawpay5x172s7Bill_9_172 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 9 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_9_172 : Window 9 9 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_9_172
private theorem rawpay5x172s7Bill_9_176 : ∀ u : Fin 3, Calc.Quick.Verify 9 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 9 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_9_176 : Window 9 9 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_9_176
private theorem rawpay5x172s7Bill_10_172 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 10 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_10_172 : Window 10 10 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_10_172
private theorem rawpay5x172s7Bill_10_176 : ∀ u : Fin 3, Calc.Quick.Verify 10 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 10 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_10_176 : Window 10 10 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_10_176
private theorem rawpay5x172s7Bill_11_172 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 11 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_11_172 : Window 11 11 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_11_172
private theorem rawpay5x172s7Bill_11_176 : ∀ u : Fin 3, Calc.Quick.Verify 11 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 11 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_11_176 : Window 11 11 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_11_176
private theorem pay5x172s7Bill : Window 7 11 5 172 178 4315 :=
  (windowS (windowS (windowJ pay5x172s7Bill_7_172 pay5x172s7Bill_7_176) (windowJ pay5x172s7Bill_8_172 pay5x172s7Bill_8_176)) (windowS (windowJ pay5x172s7Bill_9_172 pay5x172s7Bill_9_176) (windowS (windowJ pay5x172s7Bill_10_172 pay5x172s7Bill_10_176) (windowJ pay5x172s7Bill_11_172 pay5x172s7Bill_11_176))))
private theorem coeffpay5x172s7L176 : Dual 7 172 5 4315 176 196 178 35792 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L176 : Against 7 172 5 4315 178 176 196 70 :=
  single_box (by decide) coeffpay5x172s7L176
private theorem coeffpay5x172s7L197 : Dual 7 172 5 4315 197 207 178 35792 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L197 : Against 7 172 5 4315 178 197 207 70 :=
  single_box (by decide) coeffpay5x172s7L197
private theorem coeffpay5x172s7L208 : Dual 7 172 5 4315 208 215 178 35792 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L208 : Against 7 172 5 4315 178 208 215 70 :=
  single_box (by decide) coeffpay5x172s7L208
private theorem coeffpay5x172s7L216 : Dual 7 172 5 4315 216 220 178 35792 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L216 : Against 7 172 5 4315 178 216 220 70 :=
  single_box (by decide) coeffpay5x172s7L216
private theorem pay5x172s7 : Done 7 11 5 172 178 70 :=
  through (d:=42) pay5x172s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x172s7L176 pay5x172s7L197) (glue_i pay5x172s7L208 pay5x172s7L216)) (by decide)
theorem paid5from7 : Done 7 11 5 138 178 70 :=
  (glue_j (glue_j pay5x138s7 (glue_j pay5x142s7 pay5x145s7)) (glue_j pay5x154s7 (glue_j pay5x163s7 pay5x172s7)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S0 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem pay7x138s0 : Done 0 4 7 138 146 70 :=
  under wBackII3 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay7x147s0L151 : Dual 0 147 7 4613 151 164 149 22129 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L151 : Against 0 147 7 4613 149 151 164 70 :=
  single_box (by decide) coeffpay7x147s0L151
private theorem coeffpay7x147s0L165 : Dual 0 147 7 4613 165 173 149 22129 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L165 : Against 0 147 7 4613 149 165 173 70 :=
  single_box (by decide) coeffpay7x147s0L165
private theorem coeffpay7x147s0L174 : Dual 0 147 7 4613 174 178 149 22129 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L174 : Against 0 147 7 4613 149 174 178 70 :=
  single_box (by decide) coeffpay7x147s0L174
private theorem pay7x147s0 : Done 0 4 7 147 149 70 :=
  through (d:=29) wBackII3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x147s0L151 (glue_i pay7x147s0L165 pay7x147s0L174)) (by decide)
private theorem rawpay7x150s0Bill_0_150 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_150 : Window 0 0 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_150
private theorem rawpay7x150s0Bill_0_154 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_154 : Window 0 0 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_154
private theorem rawpay7x150s0Bill_0_158 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_158 : Window 0 0 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_158
private theorem rawpay7x150s0Bill_1_150 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_150 : Window 1 1 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_150
private theorem rawpay7x150s0Bill_1_154 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_154 : Window 1 1 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_154
private theorem rawpay7x150s0Bill_1_158 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_158 : Window 1 1 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_158
private theorem rawpay7x150s0Bill_2_150 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_150 : Window 2 2 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_150
private theorem rawpay7x150s0Bill_2_154 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_154 : Window 2 2 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_154
private theorem rawpay7x150s0Bill_2_158 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_158 : Window 2 2 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_158
private theorem rawpay7x150s0Bill_3_150 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_150 : Window 3 3 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_150
private theorem rawpay7x150s0Bill_3_154 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_154 : Window 3 3 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_154
private theorem rawpay7x150s0Bill_3_158 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_158 : Window 3 3 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_158
private theorem rawpay7x150s0Bill_4_150 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_150 : Window 4 4 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_150
private theorem rawpay7x150s0Bill_4_154 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_154 : Window 4 4 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_154
private theorem rawpay7x150s0Bill_4_158 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_158 : Window 4 4 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_158
private theorem pay7x150s0Bill : Window 0 4 7 150 158 4410 :=
  (windowS (windowS (windowJ pay7x150s0Bill_0_150 (windowJ pay7x150s0Bill_0_154 pay7x150s0Bill_0_158)) (windowJ pay7x150s0Bill_1_150 (windowJ pay7x150s0Bill_1_154 pay7x150s0Bill_1_158))) (windowS (windowJ pay7x150s0Bill_2_150 (windowJ pay7x150s0Bill_2_154 pay7x150s0Bill_2_158)) (windowS (windowJ pay7x150s0Bill_3_150 (windowJ pay7x150s0Bill_3_154 pay7x150s0Bill_3_158)) (windowJ pay7x150s0Bill_4_150 (windowJ pay7x150s0Bill_4_154 pay7x150s0Bill_4_158)))))
private theorem coeffpay7x150s0L154 : Dual 0 150 7 4410 154 173 158 23210 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L154 : Against 0 150 7 4410 158 154 173 70 :=
  single_box (by decide) coeffpay7x150s0L154
private theorem coeffpay7x150s0L174 : Dual 0 150 7 4410 174 185 158 23210 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L174 : Against 0 150 7 4410 158 174 185 70 :=
  single_box (by decide) coeffpay7x150s0L174
private theorem coeffpay7x150s0L186 : Dual 0 150 7 4410 186 192 158 23210 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L186 : Against 0 150 7 4410 158 186 192 70 :=
  single_box (by decide) coeffpay7x150s0L186
private theorem coeffpay7x150s0L193 : Dual 0 150 7 4410 193 197 158 23210 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L193 : Against 0 150 7 4410 158 193 197 70 :=
  single_box (by decide) coeffpay7x150s0L193
private theorem coeffpay7x150s0L198 : Dual 0 150 7 4410 198 201 158 23210 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L198 : Against 0 150 7 4410 158 198 201 70 :=
  single_box (by decide) coeffpay7x150s0L198
private theorem coeffpay7x150s0L202 : Dual 0 150 7 4410 202 206 158 23210 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L202 : Against 0 150 7 4410 158 202 206 70 :=
  single_box (by decide) coeffpay7x150s0L202
private theorem coeffpay7x150s0L207 : Dual 0 150 7 4410 207 212 158 23210 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L207 : Against 0 150 7 4410 158 207 212 70 :=
  single_box (by decide) coeffpay7x150s0L207
private theorem coeffpay7x150s0L213 : Dual 0 150 7 4410 213 213 158 23210 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L213 : Against 0 150 7 4410 158 213 213 70 :=
  single_box (by decide) coeffpay7x150s0L213
private theorem pay7x150s0 : Done 0 4 7 150 158 70 :=
  through (d:=55) pay7x150s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s0L154 pay7x150s0L174) (glue_i pay7x150s0L186 pay7x150s0L193)) (glue_i (glue_i pay7x150s0L198 pay7x150s0L202) (glue_i pay7x150s0L207 pay7x150s0L213))) (by decide)
private theorem rawpay7x159s0Bill_0_159 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_159 : Window 0 0 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_159
private theorem rawpay7x159s0Bill_0_163 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_163 : Window 0 0 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_163
private theorem rawpay7x159s0Bill_0_167 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_167 : Window 0 0 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_167
private theorem rawpay7x159s0Bill_1_159 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_159 : Window 1 1 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_159
private theorem rawpay7x159s0Bill_1_163 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_163 : Window 1 1 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_163
private theorem rawpay7x159s0Bill_1_167 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_167 : Window 1 1 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_167
private theorem rawpay7x159s0Bill_2_159 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_159 : Window 2 2 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_159
private theorem rawpay7x159s0Bill_2_163 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_163 : Window 2 2 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_163
private theorem rawpay7x159s0Bill_2_167 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_167 : Window 2 2 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_167
private theorem rawpay7x159s0Bill_3_159 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_159 : Window 3 3 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_159
private theorem rawpay7x159s0Bill_3_163 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_163 : Window 3 3 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_163
private theorem rawpay7x159s0Bill_3_167 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_167 : Window 3 3 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_167
private theorem rawpay7x159s0Bill_4_159 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_159 : Window 4 4 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_159
private theorem rawpay7x159s0Bill_4_163 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_163 : Window 4 4 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_163
private theorem rawpay7x159s0Bill_4_167 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_167 : Window 4 4 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_167
private theorem pay7x159s0Bill : Window 0 4 7 159 167 4351 :=
  (windowS (windowS (windowJ pay7x159s0Bill_0_159 (windowJ pay7x159s0Bill_0_163 pay7x159s0Bill_0_167)) (windowJ pay7x159s0Bill_1_159 (windowJ pay7x159s0Bill_1_163 pay7x159s0Bill_1_167))) (windowS (windowJ pay7x159s0Bill_2_159 (windowJ pay7x159s0Bill_2_163 pay7x159s0Bill_2_167)) (windowS (windowJ pay7x159s0Bill_3_159 (windowJ pay7x159s0Bill_3_163 pay7x159s0Bill_3_167)) (windowJ pay7x159s0Bill_4_159 (windowJ pay7x159s0Bill_4_163 pay7x159s0Bill_4_167)))))
private theorem coeffpay7x159s0L163 : Dual 0 159 7 4351 163 183 167 26800 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L163 : Against 0 159 7 4351 167 163 183 70 :=
  single_box (by decide) coeffpay7x159s0L163
private theorem coeffpay7x159s0L184 : Dual 0 159 7 4351 184 194 167 26800 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L184 : Against 0 159 7 4351 167 184 194 70 :=
  single_box (by decide) coeffpay7x159s0L184
private theorem coeffpay7x159s0L195 : Dual 0 159 7 4351 195 201 167 26800 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L195 : Against 0 159 7 4351 167 195 201 70 :=
  single_box (by decide) coeffpay7x159s0L195
private theorem coeffpay7x159s0L202 : Dual 0 159 7 4351 202 207 167 26800 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L202 : Against 0 159 7 4351 167 202 207 70 :=
  single_box (by decide) coeffpay7x159s0L202
private theorem coeffpay7x159s0L208 : Dual 0 159 7 4351 208 214 167 26800 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L208 : Against 0 159 7 4351 167 208 214 70 :=
  single_box (by decide) coeffpay7x159s0L208
private theorem pay7x159s0 : Done 0 4 7 159 167 70 :=
  through (d:=47) pay7x159s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x159s0L163 pay7x159s0L184) (glue_i pay7x159s0L195 (glue_i pay7x159s0L202 pay7x159s0L208))) (by decide)
private theorem rawpay7x168s0Bill_0_168 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_168 : Window 0 0 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_168
private theorem rawpay7x168s0Bill_0_172 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_172 : Window 0 0 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_172
private theorem rawpay7x168s0Bill_0_176 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_176 : Window 0 0 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_176
private theorem rawpay7x168s0Bill_1_168 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_168 : Window 1 1 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_168
private theorem rawpay7x168s0Bill_1_172 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_172 : Window 1 1 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_172
private theorem rawpay7x168s0Bill_1_176 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_176 : Window 1 1 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_176
private theorem rawpay7x168s0Bill_2_168 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_168 : Window 2 2 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_168
private theorem rawpay7x168s0Bill_2_172 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_172 : Window 2 2 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_172
private theorem rawpay7x168s0Bill_2_176 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_176 : Window 2 2 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_176
private theorem rawpay7x168s0Bill_3_168 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_168 : Window 3 3 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_168
private theorem rawpay7x168s0Bill_3_172 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_172 : Window 3 3 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_172
private theorem rawpay7x168s0Bill_3_176 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_176 : Window 3 3 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_176
private theorem rawpay7x168s0Bill_4_168 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_168 : Window 4 4 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_168
private theorem rawpay7x168s0Bill_4_172 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_172 : Window 4 4 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_172
private theorem rawpay7x168s0Bill_4_176 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_176 : Window 4 4 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_176
private theorem pay7x168s0Bill : Window 0 4 7 168 176 4305 :=
  (windowS (windowS (windowJ pay7x168s0Bill_0_168 (windowJ pay7x168s0Bill_0_172 pay7x168s0Bill_0_176)) (windowJ pay7x168s0Bill_1_168 (windowJ pay7x168s0Bill_1_172 pay7x168s0Bill_1_176))) (windowS (windowJ pay7x168s0Bill_2_168 (windowJ pay7x168s0Bill_2_172 pay7x168s0Bill_2_176)) (windowS (windowJ pay7x168s0Bill_3_168 (windowJ pay7x168s0Bill_3_172 pay7x168s0Bill_3_176)) (windowJ pay7x168s0Bill_4_168 (windowJ pay7x168s0Bill_4_172 pay7x168s0Bill_4_176)))))
private theorem coeffpay7x168s0L172 : Dual 0 168 7 4305 172 191 176 30982 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L172 : Against 0 168 7 4305 176 172 191 70 :=
  single_box (by decide) coeffpay7x168s0L172
private theorem coeffpay7x168s0L192 : Dual 0 168 7 4305 192 202 176 30982 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L192 : Against 0 168 7 4305 176 192 202 70 :=
  single_box (by decide) coeffpay7x168s0L192
private theorem coeffpay7x168s0L203 : Dual 0 168 7 4305 203 210 176 30982 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L203 : Against 0 168 7 4305 176 203 210 70 :=
  single_box (by decide) coeffpay7x168s0L203
private theorem coeffpay7x168s0L211 : Dual 0 168 7 4305 211 216 176 30982 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L211 : Against 0 168 7 4305 176 211 216 70 :=
  single_box (by decide) coeffpay7x168s0L211
private theorem pay7x168s0 : Done 0 4 7 168 176 70 :=
  through (d:=40) pay7x168s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x168s0L172 pay7x168s0L192) (glue_i pay7x168s0L203 pay7x168s0L211)) (by decide)
private theorem rawpay7x177s0Bill_0_177 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 0 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 0 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 0 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_0_177 : Window 0 0 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_0_177
private theorem rawpay7x177s0Bill_0_181 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 0 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 0 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 0 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_0_181 : Window 0 0 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_0_181
private theorem rawpay7x177s0Bill_1_177 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 1 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 1 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 1 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_1_177 : Window 1 1 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_1_177
private theorem rawpay7x177s0Bill_1_181 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 1 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 1 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 1 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_1_181 : Window 1 1 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_1_181
private theorem rawpay7x177s0Bill_2_177 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 2 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 2 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 2 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_2_177 : Window 2 2 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_2_177
private theorem rawpay7x177s0Bill_2_181 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 2 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 2 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 2 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_2_181 : Window 2 2 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_2_181
private theorem rawpay7x177s0Bill_3_177 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 3 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 3 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 3 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_3_177 : Window 3 3 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_3_177
private theorem rawpay7x177s0Bill_3_181 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 3 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 3 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 3 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_3_181 : Window 3 3 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_3_181
private theorem rawpay7x177s0Bill_4_177 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 4 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 4 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 4 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_4_177 : Window 4 4 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_4_177
private theorem rawpay7x177s0Bill_4_181 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 4 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 4 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 4 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_4_181 : Window 4 4 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_4_181
private theorem pay7x177s0Bill : Window 0 4 7 177 181 4277 :=
  (windowS (windowS (windowJ pay7x177s0Bill_0_177 pay7x177s0Bill_0_181) (windowJ pay7x177s0Bill_1_177 pay7x177s0Bill_1_181)) (windowS (windowJ pay7x177s0Bill_2_177 pay7x177s0Bill_2_181) (windowS (windowJ pay7x177s0Bill_3_177 pay7x177s0Bill_3_181) (windowJ pay7x177s0Bill_4_177 pay7x177s0Bill_4_181))))
private theorem coeffpay7x177s0L181 : Dual 0 177 7 4277 181 199 181 35862 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L181 : Against 0 177 7 4277 181 181 199 70 :=
  single_box (by decide) coeffpay7x177s0L181
private theorem coeffpay7x177s0L200 : Dual 0 177 7 4277 200 210 181 35862 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L200 : Against 0 177 7 4277 181 200 210 70 :=
  single_box (by decide) coeffpay7x177s0L200
private theorem coeffpay7x177s0L211 : Dual 0 177 7 4277 211 216 181 35862 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L211 : Against 0 177 7 4277 181 211 216 70 :=
  single_box (by decide) coeffpay7x177s0L211
private theorem pay7x177s0 : Done 0 4 7 177 181 70 :=
  through (d:=35) pay7x177s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x177s0L181 (glue_i pay7x177s0L200 pay7x177s0L211)) (by decide)
theorem paid7from0 : Done 0 4 7 138 181 70 :=
  (glue_j (glue_j pay7x138s0 (glue_j pay7x147s0 pay7x150s0)) (glue_j pay7x159s0 (glue_j pay7x168s0 pay7x177s0)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S12 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay7x138s12L142 : Dual 12 138 7 4789 142 161 143 38323 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L142 : Against 12 138 7 4789 143 142 161 70 :=
  single_box (by decide) coeffpay7x138s12L142
private theorem coeffpay7x138s12L162 : Dual 12 138 7 4789 162 174 143 38323 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L162 : Against 12 138 7 4789 143 162 174 70 :=
  single_box (by decide) coeffpay7x138s12L162
private theorem coeffpay7x138s12L175 : Dual 12 138 7 4789 175 181 143 38323 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L175 : Against 12 138 7 4789 143 175 181 70 :=
  single_box (by decide) coeffpay7x138s12L175
private theorem coeffpay7x138s12L182 : Dual 12 138 7 4789 182 182 143 38323 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L182 : Against 12 138 7 4789 143 182 182 70 :=
  single_box (by decide) coeffpay7x138s12L182
private theorem pay7x138s12 : Done 12 15 7 138 143 70 :=
  through (d:=39) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x138s12L142 pay7x138s12L162) (glue_i pay7x138s12L175 pay7x138s12L182)) (by decide)
private theorem rawpay7x144s12Bill_12_144 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 12 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_12_144 : Window 12 12 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_12_144
private theorem rawpay7x144s12Bill_12_148 : ∀ u : Fin 2, Calc.Quick.Verify 12 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 12 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_12_148 : Window 12 12 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_12_148
private theorem rawpay7x144s12Bill_13_144 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 13 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_13_144 : Window 13 13 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_13_144
private theorem rawpay7x144s12Bill_13_148 : ∀ u : Fin 2, Calc.Quick.Verify 13 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 13 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_13_148 : Window 13 13 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_13_148
private theorem rawpay7x144s12Bill_14_144 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 14 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_14_144 : Window 14 14 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_14_144
private theorem rawpay7x144s12Bill_14_148 : ∀ u : Fin 2, Calc.Quick.Verify 14 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 14 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_14_148 : Window 14 14 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_14_148
private theorem rawpay7x144s12Bill_15_144 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 15 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_15_144 : Window 15 15 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_15_144
private theorem rawpay7x144s12Bill_15_148 : ∀ u : Fin 2, Calc.Quick.Verify 15 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 15 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_15_148 : Window 15 15 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_15_148
private theorem pay7x144s12Bill : Window 12 15 7 144 149 4543 :=
  (windowS (windowS (windowJ pay7x144s12Bill_12_144 pay7x144s12Bill_12_148) (windowJ pay7x144s12Bill_13_144 pay7x144s12Bill_13_148)) (windowS (windowJ pay7x144s12Bill_14_144 pay7x144s12Bill_14_148) (windowJ pay7x144s12Bill_15_144 pay7x144s12Bill_15_148)))
private theorem coeffpay7x144s12L148 : Dual 12 144 7 4543 148 172 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L148 : Against 12 144 7 4543 149 148 172 70 :=
  single_box (by decide) coeffpay7x144s12L148
private theorem coeffpay7x144s12L173 : Dual 12 144 7 4543 173 187 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L173 : Against 12 144 7 4543 149 173 187 70 :=
  single_box (by decide) coeffpay7x144s12L173
private theorem coeffpay7x144s12L188 : Dual 12 144 7 4543 188 196 149 42766 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L188 : Against 12 144 7 4543 149 188 196 70 :=
  single_box (by decide) coeffpay7x144s12L188
private theorem coeffpay7x144s12L197 : Dual 12 144 7 4543 197 202 149 42766 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L197 : Against 12 144 7 4543 149 197 202 70 :=
  single_box (by decide) coeffpay7x144s12L197
private theorem coeffpay7x144s12L203 : Dual 12 144 7 4543 203 206 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L203 : Against 12 144 7 4543 149 203 206 70 :=
  single_box (by decide) coeffpay7x144s12L203
private theorem pay7x144s12 : Done 12 15 7 144 149 70 :=
  through (d:=57) pay7x144s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x144s12L148 pay7x144s12L173) (glue_i pay7x144s12L188 (glue_i pay7x144s12L197 pay7x144s12L203))) (by decide)
private theorem rawpay7x150s12Bill_12_150 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_12_150 : Window 12 12 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_12_150
private theorem rawpay7x150s12Bill_12_154 : ∀ u : Fin 2, Calc.Quick.Verify 12 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_12_154 : Window 12 12 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_12_154
private theorem rawpay7x150s12Bill_13_150 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_13_150 : Window 13 13 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_13_150
private theorem rawpay7x150s12Bill_13_154 : ∀ u : Fin 2, Calc.Quick.Verify 13 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_13_154 : Window 13 13 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_13_154
private theorem rawpay7x150s12Bill_14_150 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_14_150 : Window 14 14 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_14_150
private theorem rawpay7x150s12Bill_14_154 : ∀ u : Fin 2, Calc.Quick.Verify 14 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_14_154 : Window 14 14 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_14_154
private theorem rawpay7x150s12Bill_15_150 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_15_150 : Window 15 15 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_15_150
private theorem rawpay7x150s12Bill_15_154 : ∀ u : Fin 2, Calc.Quick.Verify 15 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_15_154 : Window 15 15 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_15_154
private theorem pay7x150s12Bill : Window 12 15 7 150 155 4523 :=
  (windowS (windowS (windowJ pay7x150s12Bill_12_150 pay7x150s12Bill_12_154) (windowJ pay7x150s12Bill_13_150 pay7x150s12Bill_13_154)) (windowS (windowJ pay7x150s12Bill_14_150 pay7x150s12Bill_14_154) (windowJ pay7x150s12Bill_15_150 pay7x150s12Bill_15_154)))
private theorem coeffpay7x150s12L154 : Dual 12 150 7 4523 154 177 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L154 : Against 12 150 7 4523 155 154 177 70 :=
  single_box (by decide) coeffpay7x150s12L154
private theorem coeffpay7x150s12L178 : Dual 12 150 7 4523 178 191 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L178 : Against 12 150 7 4523 155 178 191 70 :=
  single_box (by decide) coeffpay7x150s12L178
private theorem coeffpay7x150s12L192 : Dual 12 150 7 4523 192 199 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L192 : Against 12 150 7 4523 155 192 199 70 :=
  single_box (by decide) coeffpay7x150s12L192
private theorem coeffpay7x150s12L200 : Dual 12 150 7 4523 200 204 155 47752 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L200 : Against 12 150 7 4523 155 200 204 70 :=
  single_box (by decide) coeffpay7x150s12L200
private theorem coeffpay7x150s12L205 : Dual 12 150 7 4523 205 208 155 47752 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L205 : Against 12 150 7 4523 155 205 208 70 :=
  single_box (by decide) coeffpay7x150s12L205
private theorem coeffpay7x150s12L209 : Dual 12 150 7 4523 209 211 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L209 : Against 12 150 7 4523 155 209 211 70 :=
  single_box (by decide) coeffpay7x150s12L209
private theorem coeffpay7x150s12L212 : Dual 12 150 7 4523 212 214 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L212 : Against 12 150 7 4523 155 212 214 70 :=
  single_box (by decide) coeffpay7x150s12L212
private theorem coeffpay7x150s12L215 : Dual 12 150 7 4523 215 218 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L215 : Against 12 150 7 4523 155 215 218 70 :=
  single_box (by decide) coeffpay7x150s12L215
private theorem coeffpay7x150s12L219 : Dual 12 150 7 4523 219 223 155 47752 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L219 : Against 12 150 7 4523 155 219 223 70 :=
  single_box (by decide) coeffpay7x150s12L219
private theorem pay7x150s12 : Done 12 15 7 150 155 70 :=
  through (d:=68) pay7x150s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s12L154 pay7x150s12L178) (glue_i pay7x150s12L192 pay7x150s12L200)) (glue_i (glue_i pay7x150s12L205 pay7x150s12L209) (glue_i pay7x150s12L212 (glue_i pay7x150s12L215 pay7x150s12L219)))) (by decide)
private theorem rawpay7x156s12Bill_12_156 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_156 : Window 12 12 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_156
private theorem rawpay7x156s12Bill_12_160 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_160 : Window 12 12 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_160
private theorem rawpay7x156s12Bill_12_164 : ∀ u : Fin 1, Calc.Quick.Verify 12 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_164 : Window 12 12 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_164
private theorem rawpay7x156s12Bill_13_156 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_156 : Window 13 13 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_156
private theorem rawpay7x156s12Bill_13_160 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_160 : Window 13 13 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_160
private theorem rawpay7x156s12Bill_13_164 : ∀ u : Fin 1, Calc.Quick.Verify 13 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_164 : Window 13 13 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_164
private theorem rawpay7x156s12Bill_14_156 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_156 : Window 14 14 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_156
private theorem rawpay7x156s12Bill_14_160 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_160 : Window 14 14 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_160
private theorem rawpay7x156s12Bill_14_164 : ∀ u : Fin 1, Calc.Quick.Verify 14 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_164 : Window 14 14 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_164
private theorem rawpay7x156s12Bill_15_156 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_156 : Window 15 15 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_156
private theorem rawpay7x156s12Bill_15_160 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_160 : Window 15 15 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_160
private theorem rawpay7x156s12Bill_15_164 : ∀ u : Fin 1, Calc.Quick.Verify 15 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_164 : Window 15 15 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_164
private theorem pay7x156s12Bill : Window 12 15 7 156 164 4437 :=
  (windowS (windowS (windowJ pay7x156s12Bill_12_156 (windowJ pay7x156s12Bill_12_160 pay7x156s12Bill_12_164)) (windowJ pay7x156s12Bill_13_156 (windowJ pay7x156s12Bill_13_160 pay7x156s12Bill_13_164))) (windowS (windowJ pay7x156s12Bill_14_156 (windowJ pay7x156s12Bill_14_160 pay7x156s12Bill_14_164)) (windowJ pay7x156s12Bill_15_156 (windowJ pay7x156s12Bill_15_160 pay7x156s12Bill_15_164))))
private theorem coeffpay7x156s12L160 : Dual 12 156 7 4437 160 184 164 53352 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L160 : Against 12 156 7 4437 164 160 184 70 :=
  single_box (by decide) coeffpay7x156s12L160
private theorem coeffpay7x156s12L185 : Dual 12 156 7 4437 185 197 164 53352 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L185 : Against 12 156 7 4437 164 185 197 70 :=
  single_box (by decide) coeffpay7x156s12L185
private theorem coeffpay7x156s12L198 : Dual 12 156 7 4437 198 205 164 53352 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L198 : Against 12 156 7 4437 164 198 205 70 :=
  single_box (by decide) coeffpay7x156s12L198
private theorem coeffpay7x156s12L206 : Dual 12 156 7 4437 206 211 164 53352 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L206 : Against 12 156 7 4437 164 206 211 70 :=
  single_box (by decide) coeffpay7x156s12L206
private theorem coeffpay7x156s12L212 : Dual 12 156 7 4437 212 217 164 53352 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L212 : Against 12 156 7 4437 164 212 217 70 :=
  single_box (by decide) coeffpay7x156s12L212
private theorem coeffpay7x156s12L218 : Dual 12 156 7 4437 218 223 164 53352 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L218 : Against 12 156 7 4437 164 218 223 70 :=
  single_box (by decide) coeffpay7x156s12L218
private theorem pay7x156s12 : Done 12 15 7 156 164 70 :=
  through (d:=59) pay7x156s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s12L160 (glue_i pay7x156s12L185 pay7x156s12L198)) (glue_i pay7x156s12L206 (glue_i pay7x156s12L212 pay7x156s12L218))) (by decide)
private theorem rawpay7x165s12Bill_12_165 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_165 : Window 12 12 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_165
private theorem rawpay7x165s12Bill_12_169 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_169 : Window 12 12 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_169
private theorem rawpay7x165s12Bill_12_173 : ∀ u : Fin 1, Calc.Quick.Verify 12 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_173 : Window 12 12 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_173
private theorem rawpay7x165s12Bill_13_165 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_165 : Window 13 13 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_165
private theorem rawpay7x165s12Bill_13_169 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_169 : Window 13 13 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_169
private theorem rawpay7x165s12Bill_13_173 : ∀ u : Fin 1, Calc.Quick.Verify 13 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_173 : Window 13 13 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_173
private theorem rawpay7x165s12Bill_14_165 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_165 : Window 14 14 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_165
private theorem rawpay7x165s12Bill_14_169 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_169 : Window 14 14 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_169
private theorem rawpay7x165s12Bill_14_173 : ∀ u : Fin 1, Calc.Quick.Verify 14 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_173 : Window 14 14 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_173
private theorem rawpay7x165s12Bill_15_165 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_165 : Window 15 15 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_165
private theorem rawpay7x165s12Bill_15_169 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_169 : Window 15 15 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_169
private theorem rawpay7x165s12Bill_15_173 : ∀ u : Fin 1, Calc.Quick.Verify 15 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_173 : Window 15 15 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_173
private theorem pay7x165s12Bill : Window 12 15 7 165 173 4400 :=
  (windowS (windowS (windowJ pay7x165s12Bill_12_165 (windowJ pay7x165s12Bill_12_169 pay7x165s12Bill_12_173)) (windowJ pay7x165s12Bill_13_165 (windowJ pay7x165s12Bill_13_169 pay7x165s12Bill_13_173))) (windowS (windowJ pay7x165s12Bill_14_165 (windowJ pay7x165s12Bill_14_169 pay7x165s12Bill_14_173)) (windowJ pay7x165s12Bill_15_165 (windowJ pay7x165s12Bill_15_169 pay7x165s12Bill_15_173))))
private theorem coeffpay7x165s12L169 : Dual 12 165 7 4400 169 191 173 63082 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L169 : Against 12 165 7 4400 173 169 191 70 :=
  single_box (by decide) coeffpay7x165s12L169
private theorem coeffpay7x165s12L192 : Dual 12 165 7 4400 192 203 173 63082 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L192 : Against 12 165 7 4400 173 192 203 70 :=
  single_box (by decide) coeffpay7x165s12L192
private theorem coeffpay7x165s12L204 : Dual 12 165 7 4400 204 210 173 63082 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L204 : Against 12 165 7 4400 173 204 210 70 :=
  single_box (by decide) coeffpay7x165s12L204
private theorem coeffpay7x165s12L211 : Dual 12 165 7 4400 211 215 173 63082 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L211 : Against 12 165 7 4400 173 211 215 70 :=
  single_box (by decide) coeffpay7x165s12L211
private theorem coeffpay7x165s12L216 : Dual 12 165 7 4400 216 219 173 63082 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L216 : Against 12 165 7 4400 173 216 219 70 :=
  single_box (by decide) coeffpay7x165s12L216
private theorem coeffpay7x165s12L220 : Dual 12 165 7 4400 220 224 173 63082 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L220 : Against 12 165 7 4400 173 220 224 70 :=
  single_box (by decide) coeffpay7x165s12L220
private theorem coeffpay7x165s12L225 : Dual 12 165 7 4400 225 227 173 63082 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L225 : Against 12 165 7 4400 173 225 227 70 :=
  single_box (by decide) coeffpay7x165s12L225
private theorem pay7x165s12 : Done 12 15 7 165 173 70 :=
  through (d:=54) pay7x165s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s12L169 (glue_i pay7x165s12L192 pay7x165s12L204)) (glue_i (glue_i pay7x165s12L211 pay7x165s12L216) (glue_i pay7x165s12L220 pay7x165s12L225))) (by decide)
private theorem rawpay7x174s12Bill_12_174 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_12_174 : Window 12 12 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_12_174
private theorem rawpay7x174s12Bill_12_178 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_12_178 : Window 12 12 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_12_178
private theorem rawpay7x174s12Bill_13_174 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_13_174 : Window 13 13 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_13_174
private theorem rawpay7x174s12Bill_13_178 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_13_178 : Window 13 13 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_13_178
private theorem rawpay7x174s12Bill_14_174 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_14_174 : Window 14 14 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_14_174
private theorem rawpay7x174s12Bill_14_178 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_14_178 : Window 14 14 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_14_178
private theorem rawpay7x174s12Bill_15_174 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_15_174 : Window 15 15 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_15_174
private theorem rawpay7x174s12Bill_15_178 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_15_178 : Window 15 15 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_15_178
private theorem pay7x174s12Bill : Window 12 15 7 174 181 4283 :=
  (windowS (windowS (windowJ pay7x174s12Bill_12_174 pay7x174s12Bill_12_178) (windowJ pay7x174s12Bill_13_174 pay7x174s12Bill_13_178)) (windowS (windowJ pay7x174s12Bill_14_174 pay7x174s12Bill_14_178) (windowJ pay7x174s12Bill_15_174 pay7x174s12Bill_15_178)))
private theorem coeffpay7x174s12L178 : Dual 12 174 7 4283 178 205 181 74698 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s12L178 : Against 12 174 7 4283 181 178 205 70 :=
  single_box (by decide) coeffpay7x174s12L178
private theorem coeffpay7x174s12L206 : Dual 12 174 7 4283 206 217 181 74698 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s12L206 : Against 12 174 7 4283 181 206 217 70 :=
  single_box (by decide) coeffpay7x174s12L206
private theorem pay7x174s12 : Done 12 15 7 174 181 70 :=
  through (d:=36) pay7x174s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x174s12L178 pay7x174s12L206) (by decide)
theorem paid7from12 : Done 12 15 7 138 181 70 :=
  (glue_j (glue_j pay7x138s12 (glue_j pay7x144s12 pay7x150s12)) (glue_j pay7x156s12 (glue_j pay7x165s12 pay7x174s12)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S16 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay7x138s16L142 : Dual 16 138 7 4789 142 164 143 48316 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L142 : Against 16 138 7 4789 143 142 164 70 :=
  single_box (by decide) coeffpay7x138s16L142
private theorem coeffpay7x138s16L165 : Dual 16 138 7 4789 165 178 143 48316 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L165 : Against 16 138 7 4789 143 165 178 70 :=
  single_box (by decide) coeffpay7x138s16L165
private theorem coeffpay7x138s16L179 : Dual 16 138 7 4789 179 182 143 48316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L179 : Against 16 138 7 4789 143 179 182 70 :=
  single_box (by decide) coeffpay7x138s16L179
private theorem pay7x138s16 : Done 16 23 7 138 143 70 :=
  through (d:=39) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s16L142 (glue_i pay7x138s16L165 pay7x138s16L179)) (by decide)
private theorem coeffpay7x144s16L148 : Dual 16 144 7 4789 148 169 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L148 : Against 16 144 7 4789 146 148 169 70 :=
  single_box (by decide) coeffpay7x144s16L148
private theorem coeffpay7x144s16L170 : Dual 16 144 7 4789 170 182 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L170 : Against 16 144 7 4789 146 170 182 70 :=
  single_box (by decide) coeffpay7x144s16L170
private theorem coeffpay7x144s16L183 : Dual 16 144 7 4789 183 189 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L183 : Against 16 144 7 4789 146 183 189 70 :=
  single_box (by decide) coeffpay7x144s16L183
private theorem coeffpay7x144s16L190 : Dual 16 144 7 4789 190 192 146 54198 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L190 : Against 16 144 7 4789 146 190 192 70 :=
  single_box (by decide) coeffpay7x144s16L190
private theorem coeffpay7x144s16L193 : Dual 16 144 7 4789 193 194 146 54198 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L193 : Against 16 144 7 4789 146 193 194 70 :=
  single_box (by decide) coeffpay7x144s16L193
private theorem coeffpay7x144s16L195 : Dual 16 144 7 4789 195 195 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L195 : Against 16 144 7 4789 146 195 195 70 :=
  single_box (by decide) coeffpay7x144s16L195
private theorem pay7x144s16 : Done 16 23 7 144 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x144s16L148 (glue_i pay7x144s16L170 pay7x144s16L183)) (glue_i pay7x144s16L190 (glue_i pay7x144s16L193 pay7x144s16L195))) (by decide)
private theorem rawpay7x147s16Bill_16_147 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_147 : Window 16 16 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_147
private theorem rawpay7x147s16Bill_16_151 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_151 : Window 16 16 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_151
private theorem rawpay7x147s16Bill_16_155 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_155 : Window 16 16 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_155
private theorem rawpay7x147s16Bill_17_147 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_147 : Window 17 17 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_147
private theorem rawpay7x147s16Bill_17_151 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_151 : Window 17 17 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_151
private theorem rawpay7x147s16Bill_17_155 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_155 : Window 17 17 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_155
private theorem rawpay7x147s16Bill_18_147 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_147 : Window 18 18 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_147
private theorem rawpay7x147s16Bill_18_151 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_151 : Window 18 18 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_151
private theorem rawpay7x147s16Bill_18_155 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_155 : Window 18 18 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_155
private theorem rawpay7x147s16Bill_19_147 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_147 : Window 19 19 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_147
private theorem rawpay7x147s16Bill_19_151 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_151 : Window 19 19 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_151
private theorem rawpay7x147s16Bill_19_155 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_155 : Window 19 19 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_155
private theorem rawpay7x147s16Bill_20_147 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_147 : Window 20 20 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_147
private theorem rawpay7x147s16Bill_20_151 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_151 : Window 20 20 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_151
private theorem rawpay7x147s16Bill_20_155 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_155 : Window 20 20 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_155
private theorem rawpay7x147s16Bill_21_147 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_147 : Window 21 21 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_147
private theorem rawpay7x147s16Bill_21_151 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_151 : Window 21 21 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_151
private theorem rawpay7x147s16Bill_21_155 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_155 : Window 21 21 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_155
private theorem rawpay7x147s16Bill_22_147 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_147 : Window 22 22 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_147
private theorem rawpay7x147s16Bill_22_151 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_151 : Window 22 22 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_151
private theorem rawpay7x147s16Bill_22_155 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_155 : Window 22 22 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_155
private theorem rawpay7x147s16Bill_23_147 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_147 : Window 23 23 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_147
private theorem rawpay7x147s16Bill_23_151 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_151 : Window 23 23 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_151
private theorem rawpay7x147s16Bill_23_155 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_155 : Window 23 23 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_155
private theorem pay7x147s16Bill : Window 16 23 7 147 155 4519 :=
  (windowS (windowS (windowS (windowJ pay7x147s16Bill_16_147 (windowJ pay7x147s16Bill_16_151 pay7x147s16Bill_16_155)) (windowJ pay7x147s16Bill_17_147 (windowJ pay7x147s16Bill_17_151 pay7x147s16Bill_17_155))) (windowS (windowJ pay7x147s16Bill_18_147 (windowJ pay7x147s16Bill_18_151 pay7x147s16Bill_18_155)) (windowJ pay7x147s16Bill_19_147 (windowJ pay7x147s16Bill_19_151 pay7x147s16Bill_19_155)))) (windowS (windowS (windowJ pay7x147s16Bill_20_147 (windowJ pay7x147s16Bill_20_151 pay7x147s16Bill_20_155)) (windowJ pay7x147s16Bill_21_147 (windowJ pay7x147s16Bill_21_151 pay7x147s16Bill_21_155))) (windowS (windowJ pay7x147s16Bill_22_147 (windowJ pay7x147s16Bill_22_151 pay7x147s16Bill_22_155)) (windowJ pay7x147s16Bill_23_147 (windowJ pay7x147s16Bill_23_151 pay7x147s16Bill_23_155)))))
private theorem coeffpay7x147s16L151 : Dual 16 147 7 4519 151 178 155 57416 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L151 : Against 16 147 7 4519 155 151 178 70 :=
  single_box (by decide) coeffpay7x147s16L151
private theorem coeffpay7x147s16L179 : Dual 16 147 7 4519 179 193 155 57416 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L179 : Against 16 147 7 4519 155 179 193 70 :=
  single_box (by decide) coeffpay7x147s16L179
private theorem coeffpay7x147s16L194 : Dual 16 147 7 4519 194 202 155 57416 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L194 : Against 16 147 7 4519 155 194 202 70 :=
  single_box (by decide) coeffpay7x147s16L194
private theorem coeffpay7x147s16L203 : Dual 16 147 7 4519 203 208 155 57416 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L203 : Against 16 147 7 4519 155 203 208 70 :=
  single_box (by decide) coeffpay7x147s16L203
private theorem coeffpay7x147s16L209 : Dual 16 147 7 4519 209 213 155 57416 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L209 : Against 16 147 7 4519 155 209 213 70 :=
  single_box (by decide) coeffpay7x147s16L209
private theorem coeffpay7x147s16L214 : Dual 16 147 7 4519 214 219 155 57416 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L214 : Against 16 147 7 4519 155 214 219 70 :=
  single_box (by decide) coeffpay7x147s16L214
private theorem coeffpay7x147s16L220 : Dual 16 147 7 4519 220 223 155 57416 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L220 : Against 16 147 7 4519 155 220 223 70 :=
  single_box (by decide) coeffpay7x147s16L220
private theorem pay7x147s16 : Done 16 23 7 147 155 70 :=
  through (d:=68) pay7x147s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x147s16L151 (glue_i pay7x147s16L179 pay7x147s16L194)) (glue_i (glue_i pay7x147s16L203 pay7x147s16L209) (glue_i pay7x147s16L214 pay7x147s16L220))) (by decide)
private theorem rawpay7x156s16Bill_16_156 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_156 : Window 16 16 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_156
private theorem rawpay7x156s16Bill_16_160 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_160 : Window 16 16 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_160
private theorem rawpay7x156s16Bill_16_164 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_164 : Window 16 16 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_164
private theorem rawpay7x156s16Bill_17_156 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_156 : Window 17 17 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_156
private theorem rawpay7x156s16Bill_17_160 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_160 : Window 17 17 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_160
private theorem rawpay7x156s16Bill_17_164 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_164 : Window 17 17 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_164
private theorem rawpay7x156s16Bill_18_156 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_156 : Window 18 18 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_156
private theorem rawpay7x156s16Bill_18_160 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_160 : Window 18 18 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_160
private theorem rawpay7x156s16Bill_18_164 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_164 : Window 18 18 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_164
private theorem rawpay7x156s16Bill_19_156 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_156 : Window 19 19 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_156
private theorem rawpay7x156s16Bill_19_160 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_160 : Window 19 19 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_160
private theorem rawpay7x156s16Bill_19_164 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_164 : Window 19 19 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_164
private theorem rawpay7x156s16Bill_20_156 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_156 : Window 20 20 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_156
private theorem rawpay7x156s16Bill_20_160 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_160 : Window 20 20 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_160
private theorem rawpay7x156s16Bill_20_164 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_164 : Window 20 20 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_164
private theorem rawpay7x156s16Bill_21_156 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_156 : Window 21 21 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_156
private theorem rawpay7x156s16Bill_21_160 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_160 : Window 21 21 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_160
private theorem rawpay7x156s16Bill_21_164 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_164 : Window 21 21 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_164
private theorem rawpay7x156s16Bill_22_156 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_156 : Window 22 22 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_156
private theorem rawpay7x156s16Bill_22_160 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_160 : Window 22 22 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_160
private theorem rawpay7x156s16Bill_22_164 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_164 : Window 22 22 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_164
private theorem rawpay7x156s16Bill_23_156 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_156 : Window 23 23 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_156
private theorem rawpay7x156s16Bill_23_160 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_160 : Window 23 23 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_160
private theorem rawpay7x156s16Bill_23_164 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_164 : Window 23 23 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_164
private theorem pay7x156s16Bill : Window 16 23 7 156 164 4444 :=
  (windowS (windowS (windowS (windowJ pay7x156s16Bill_16_156 (windowJ pay7x156s16Bill_16_160 pay7x156s16Bill_16_164)) (windowJ pay7x156s16Bill_17_156 (windowJ pay7x156s16Bill_17_160 pay7x156s16Bill_17_164))) (windowS (windowJ pay7x156s16Bill_18_156 (windowJ pay7x156s16Bill_18_160 pay7x156s16Bill_18_164)) (windowJ pay7x156s16Bill_19_156 (windowJ pay7x156s16Bill_19_160 pay7x156s16Bill_19_164)))) (windowS (windowS (windowJ pay7x156s16Bill_20_156 (windowJ pay7x156s16Bill_20_160 pay7x156s16Bill_20_164)) (windowJ pay7x156s16Bill_21_156 (windowJ pay7x156s16Bill_21_160 pay7x156s16Bill_21_164))) (windowS (windowJ pay7x156s16Bill_22_156 (windowJ pay7x156s16Bill_22_160 pay7x156s16Bill_22_164)) (windowJ pay7x156s16Bill_23_156 (windowJ pay7x156s16Bill_23_160 pay7x156s16Bill_23_164)))))
private theorem coeffpay7x156s16L160 : Dual 16 156 7 4444 160 187 164 68328 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L160 : Against 16 156 7 4444 164 160 187 70 :=
  single_box (by decide) coeffpay7x156s16L160
private theorem coeffpay7x156s16L188 : Dual 16 156 7 4444 188 201 164 68328 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L188 : Against 16 156 7 4444 164 188 201 70 :=
  single_box (by decide) coeffpay7x156s16L188
private theorem coeffpay7x156s16L202 : Dual 16 156 7 4444 202 210 164 68328 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L202 : Against 16 156 7 4444 164 202 210 70 :=
  single_box (by decide) coeffpay7x156s16L202
private theorem coeffpay7x156s16L211 : Dual 16 156 7 4444 211 217 164 68328 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L211 : Against 16 156 7 4444 164 211 217 70 :=
  single_box (by decide) coeffpay7x156s16L211
private theorem coeffpay7x156s16L218 : Dual 16 156 7 4444 218 223 164 68328 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L218 : Against 16 156 7 4444 164 218 223 70 :=
  single_box (by decide) coeffpay7x156s16L218
private theorem pay7x156s16 : Done 16 23 7 156 164 70 :=
  through (d:=59) pay7x156s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s16L160 pay7x156s16L188) (glue_i pay7x156s16L202 (glue_i pay7x156s16L211 pay7x156s16L218))) (by decide)
private theorem rawpay7x165s16Bill_16_165 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_165 : Window 16 16 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_165
private theorem rawpay7x165s16Bill_16_169 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_169 : Window 16 16 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_169
private theorem rawpay7x165s16Bill_16_173 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_173 : Window 16 16 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_173
private theorem rawpay7x165s16Bill_17_165 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_165 : Window 17 17 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_165
private theorem rawpay7x165s16Bill_17_169 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_169 : Window 17 17 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_169
private theorem rawpay7x165s16Bill_17_173 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_173 : Window 17 17 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_173
private theorem rawpay7x165s16Bill_18_165 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_165 : Window 18 18 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_165
private theorem rawpay7x165s16Bill_18_169 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_169 : Window 18 18 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_169
private theorem rawpay7x165s16Bill_18_173 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_173 : Window 18 18 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_173
private theorem rawpay7x165s16Bill_19_165 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_165 : Window 19 19 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_165
private theorem rawpay7x165s16Bill_19_169 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_169 : Window 19 19 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_169
private theorem rawpay7x165s16Bill_19_173 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_173 : Window 19 19 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_173
private theorem rawpay7x165s16Bill_20_165 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_165 : Window 20 20 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_165
private theorem rawpay7x165s16Bill_20_169 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_169 : Window 20 20 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_169
private theorem rawpay7x165s16Bill_20_173 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_173 : Window 20 20 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_173
private theorem rawpay7x165s16Bill_21_165 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_165 : Window 21 21 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_165
private theorem rawpay7x165s16Bill_21_169 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_169 : Window 21 21 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_169
private theorem rawpay7x165s16Bill_21_173 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_173 : Window 21 21 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_173
private theorem rawpay7x165s16Bill_22_165 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_165 : Window 22 22 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_165
private theorem rawpay7x165s16Bill_22_169 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_169 : Window 22 22 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_169
private theorem rawpay7x165s16Bill_22_173 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_173 : Window 22 22 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_173
private theorem rawpay7x165s16Bill_23_165 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_165 : Window 23 23 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_165
private theorem rawpay7x165s16Bill_23_169 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_169 : Window 23 23 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_169
private theorem rawpay7x165s16Bill_23_173 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_173 : Window 23 23 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_173
private theorem pay7x165s16Bill : Window 16 23 7 165 173 4399 :=
  (windowS (windowS (windowS (windowJ pay7x165s16Bill_16_165 (windowJ pay7x165s16Bill_16_169 pay7x165s16Bill_16_173)) (windowJ pay7x165s16Bill_17_165 (windowJ pay7x165s16Bill_17_169 pay7x165s16Bill_17_173))) (windowS (windowJ pay7x165s16Bill_18_165 (windowJ pay7x165s16Bill_18_169 pay7x165s16Bill_18_173)) (windowJ pay7x165s16Bill_19_165 (windowJ pay7x165s16Bill_19_169 pay7x165s16Bill_19_173)))) (windowS (windowS (windowJ pay7x165s16Bill_20_165 (windowJ pay7x165s16Bill_20_169 pay7x165s16Bill_20_173)) (windowJ pay7x165s16Bill_21_165 (windowJ pay7x165s16Bill_21_169 pay7x165s16Bill_21_173))) (windowS (windowJ pay7x165s16Bill_22_165 (windowJ pay7x165s16Bill_22_169 pay7x165s16Bill_22_173)) (windowJ pay7x165s16Bill_23_165 (windowJ pay7x165s16Bill_23_169 pay7x165s16Bill_23_173)))))
private theorem coeffpay7x165s16L169 : Dual 16 165 7 4399 169 194 173 81436 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L169 : Against 16 165 7 4399 173 169 194 70 :=
  single_box (by decide) coeffpay7x165s16L169
private theorem coeffpay7x165s16L195 : Dual 16 165 7 4399 195 207 173 81436 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L195 : Against 16 165 7 4399 173 195 207 70 :=
  single_box (by decide) coeffpay7x165s16L195
private theorem coeffpay7x165s16L208 : Dual 16 165 7 4399 208 215 173 81436 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L208 : Against 16 165 7 4399 173 208 215 70 :=
  single_box (by decide) coeffpay7x165s16L208
private theorem coeffpay7x165s16L216 : Dual 16 165 7 4399 216 222 173 81436 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L216 : Against 16 165 7 4399 173 216 222 70 :=
  single_box (by decide) coeffpay7x165s16L216
private theorem coeffpay7x165s16L223 : Dual 16 165 7 4399 223 227 173 81436 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L223 : Against 16 165 7 4399 173 223 227 70 :=
  single_box (by decide) coeffpay7x165s16L223
private theorem pay7x165s16 : Done 16 23 7 165 173 70 :=
  through (d:=54) pay7x165s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s16L169 pay7x165s16L195) (glue_i pay7x165s16L208 (glue_i pay7x165s16L216 pay7x165s16L223))) (by decide)
private theorem rawpay7x174s16Bill_16_174 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_16_174 : Window 16 16 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_16_174
private theorem rawpay7x174s16Bill_16_178 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_16_178 : Window 16 16 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_16_178
private theorem rawpay7x174s16Bill_17_174 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_17_174 : Window 17 17 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_17_174
private theorem rawpay7x174s16Bill_17_178 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_17_178 : Window 17 17 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_17_178
private theorem rawpay7x174s16Bill_18_174 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_18_174 : Window 18 18 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_18_174
private theorem rawpay7x174s16Bill_18_178 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_18_178 : Window 18 18 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_18_178
private theorem rawpay7x174s16Bill_19_174 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_19_174 : Window 19 19 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_19_174
private theorem rawpay7x174s16Bill_19_178 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_19_178 : Window 19 19 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_19_178
private theorem rawpay7x174s16Bill_20_174 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_20_174 : Window 20 20 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_20_174
private theorem rawpay7x174s16Bill_20_178 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_20_178 : Window 20 20 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_20_178
private theorem rawpay7x174s16Bill_21_174 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_21_174 : Window 21 21 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_21_174
private theorem rawpay7x174s16Bill_21_178 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_21_178 : Window 21 21 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_21_178
private theorem rawpay7x174s16Bill_22_174 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_22_174 : Window 22 22 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_22_174
private theorem rawpay7x174s16Bill_22_178 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_22_178 : Window 22 22 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_22_178
private theorem rawpay7x174s16Bill_23_174 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_23_174 : Window 23 23 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_23_174
private theorem rawpay7x174s16Bill_23_178 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_23_178 : Window 23 23 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_23_178
private theorem pay7x174s16Bill : Window 16 23 7 174 181 4275 :=
  (windowS (windowS (windowS (windowJ pay7x174s16Bill_16_174 pay7x174s16Bill_16_178) (windowJ pay7x174s16Bill_17_174 pay7x174s16Bill_17_178)) (windowS (windowJ pay7x174s16Bill_18_174 pay7x174s16Bill_18_178) (windowJ pay7x174s16Bill_19_174 pay7x174s16Bill_19_178))) (windowS (windowS (windowJ pay7x174s16Bill_20_174 pay7x174s16Bill_20_178) (windowJ pay7x174s16Bill_21_174 pay7x174s16Bill_21_178)) (windowS (windowJ pay7x174s16Bill_22_174 pay7x174s16Bill_22_178) (windowJ pay7x174s16Bill_23_174 pay7x174s16Bill_23_178))))
private theorem coeffpay7x174s16L178 : Dual 16 174 7 4275 178 208 181 97210 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s16L178 : Against 16 174 7 4275 181 178 208 70 :=
  single_box (by decide) coeffpay7x174s16L178
private theorem coeffpay7x174s16L209 : Dual 16 174 7 4275 209 216 181 97210 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s16L209 : Against 16 174 7 4275 181 209 216 70 :=
  single_box (by decide) coeffpay7x174s16L209
private theorem pay7x174s16 : Done 16 23 7 174 181 70 :=
  through (d:=35) pay7x174s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x174s16L178 pay7x174s16L209) (by decide)
theorem paid7from16 : Done 16 23 7 138 181 70 :=
  (glue_j (glue_j pay7x138s16 (glue_j pay7x144s16 pay7x147s16)) (glue_j pay7x156s16 (glue_j pay7x165s16 pay7x174s16)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S24 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay7x138s24L142 : Dual 24 138 7 4789 142 169 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L142 : Against 24 138 7 4789 146 142 169 70 :=
  single_box (by decide) coeffpay7x138s24L142
private theorem coeffpay7x138s24L170 : Dual 24 138 7 4789 170 186 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L170 : Against 24 138 7 4789 146 170 186 70 :=
  single_box (by decide) coeffpay7x138s24L170
private theorem coeffpay7x138s24L187 : Dual 24 138 7 4789 187 195 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L187 : Against 24 138 7 4789 146 187 195 70 :=
  single_box (by decide) coeffpay7x138s24L187
private theorem pay7x138s24 : Done 24 31 7 138 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s24L142 (glue_i pay7x138s24L170 pay7x138s24L187)) (by decide)
private theorem coeffpay7x147s24L151 : Dual 24 147 7 4789 151 177 149 92921 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L151 : Against 24 147 7 4789 149 151 177 70 :=
  single_box (by decide) coeffpay7x147s24L151
private theorem coeffpay7x147s24L178 : Dual 24 147 7 4789 178 192 149 92921 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L178 : Against 24 147 7 4789 149 178 192 70 :=
  single_box (by decide) coeffpay7x147s24L178
private theorem coeffpay7x147s24L193 : Dual 24 147 7 4789 193 199 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L193 : Against 24 147 7 4789 149 193 199 70 :=
  single_box (by decide) coeffpay7x147s24L193
private theorem coeffpay7x147s24L200 : Dual 24 147 7 4789 200 203 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L200 : Against 24 147 7 4789 149 200 203 70 :=
  single_box (by decide) coeffpay7x147s24L200
private theorem coeffpay7x147s24L204 : Dual 24 147 7 4789 204 205 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L204 : Against 24 147 7 4789 149 204 205 70 :=
  single_box (by decide) coeffpay7x147s24L204
private theorem coeffpay7x147s24L206 : Dual 24 147 7 4789 206 206 149 92921 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L206 : Against 24 147 7 4789 149 206 206 70 :=
  single_box (by decide) coeffpay7x147s24L206
private theorem pay7x147s24 : Done 24 31 7 147 149 70 :=
  through (d:=57) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x147s24L151 (glue_i pay7x147s24L178 pay7x147s24L193)) (glue_i pay7x147s24L200 (glue_i pay7x147s24L204 pay7x147s24L206))) (by decide)
private theorem rawpay7x150s24Bill_24_150 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_150 : Window 24 24 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_150
private theorem rawpay7x150s24Bill_24_154 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_154 : Window 24 24 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_154
private theorem rawpay7x150s24Bill_24_158 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_158 : Window 24 24 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_158
private theorem rawpay7x150s24Bill_25_150 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_150 : Window 25 25 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_150
private theorem rawpay7x150s24Bill_25_154 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_154 : Window 25 25 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_154
private theorem rawpay7x150s24Bill_25_158 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_158 : Window 25 25 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_158
private theorem rawpay7x150s24Bill_26_150 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_150 : Window 26 26 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_150
private theorem rawpay7x150s24Bill_26_154 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_154 : Window 26 26 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_154
private theorem rawpay7x150s24Bill_26_158 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_158 : Window 26 26 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_158
private theorem rawpay7x150s24Bill_27_150 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_150 : Window 27 27 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_150
private theorem rawpay7x150s24Bill_27_154 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_154 : Window 27 27 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_154
private theorem rawpay7x150s24Bill_27_158 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_158 : Window 27 27 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_158
private theorem rawpay7x150s24Bill_28_150 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_150 : Window 28 28 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_150
private theorem rawpay7x150s24Bill_28_154 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_154 : Window 28 28 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_154
private theorem rawpay7x150s24Bill_28_158 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_158 : Window 28 28 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_158
private theorem rawpay7x150s24Bill_29_150 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_150 : Window 29 29 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_150
private theorem rawpay7x150s24Bill_29_154 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_154 : Window 29 29 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_154
private theorem rawpay7x150s24Bill_29_158 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_158 : Window 29 29 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_158
private theorem rawpay7x150s24Bill_30_150 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_150 : Window 30 30 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_150
private theorem rawpay7x150s24Bill_30_154 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_154 : Window 30 30 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_154
private theorem rawpay7x150s24Bill_30_158 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_158 : Window 30 30 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_158
private theorem rawpay7x150s24Bill_31_150 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_150 : Window 31 31 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_150
private theorem rawpay7x150s24Bill_31_154 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_154 : Window 31 31 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_154
private theorem rawpay7x150s24Bill_31_158 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_158 : Window 31 31 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_158
private theorem pay7x150s24Bill : Window 24 31 7 150 158 4576 :=
  (windowS (windowS (windowS (windowJ pay7x150s24Bill_24_150 (windowJ pay7x150s24Bill_24_154 pay7x150s24Bill_24_158)) (windowJ pay7x150s24Bill_25_150 (windowJ pay7x150s24Bill_25_154 pay7x150s24Bill_25_158))) (windowS (windowJ pay7x150s24Bill_26_150 (windowJ pay7x150s24Bill_26_154 pay7x150s24Bill_26_158)) (windowJ pay7x150s24Bill_27_150 (windowJ pay7x150s24Bill_27_154 pay7x150s24Bill_27_158)))) (windowS (windowS (windowJ pay7x150s24Bill_28_150 (windowJ pay7x150s24Bill_28_154 pay7x150s24Bill_28_158)) (windowJ pay7x150s24Bill_29_150 (windowJ pay7x150s24Bill_29_154 pay7x150s24Bill_29_158))) (windowS (windowJ pay7x150s24Bill_30_150 (windowJ pay7x150s24Bill_30_154 pay7x150s24Bill_30_158)) (windowJ pay7x150s24Bill_31_150 (windowJ pay7x150s24Bill_31_154 pay7x150s24Bill_31_158)))))
private theorem coeffpay7x150s24L154 : Dual 24 150 7 4576 154 183 158 98985 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L154 : Against 24 150 7 4576 158 154 183 70 :=
  single_box (by decide) coeffpay7x150s24L154
private theorem coeffpay7x150s24L184 : Dual 24 150 7 4576 184 199 158 98985 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L184 : Against 24 150 7 4576 158 184 199 70 :=
  single_box (by decide) coeffpay7x150s24L184
private theorem coeffpay7x150s24L200 : Dual 24 150 7 4576 200 208 158 98985 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L200 : Against 24 150 7 4576 158 200 208 70 :=
  single_box (by decide) coeffpay7x150s24L200
private theorem coeffpay7x150s24L209 : Dual 24 150 7 4576 209 213 158 98985 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L209 : Against 24 150 7 4576 158 209 213 70 :=
  single_box (by decide) coeffpay7x150s24L209
private theorem coeffpay7x150s24L214 : Dual 24 150 7 4576 214 217 158 98985 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L214 : Against 24 150 7 4576 158 214 217 70 :=
  single_box (by decide) coeffpay7x150s24L214
private theorem coeffpay7x150s24L218 : Dual 24 150 7 4576 218 220 158 98985 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L218 : Against 24 150 7 4576 158 218 220 70 :=
  single_box (by decide) coeffpay7x150s24L218
private theorem coeffpay7x150s24L221 : Dual 24 150 7 4576 221 223 158 98985 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L221 : Against 24 150 7 4576 158 221 223 70 :=
  single_box (by decide) coeffpay7x150s24L221
private theorem coeffpay7x150s24L224 : Dual 24 150 7 4576 224 227 158 98985 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L224 : Against 24 150 7 4576 158 224 227 70 :=
  single_box (by decide) coeffpay7x150s24L224
private theorem coeffpay7x150s24L228 : Dual 24 150 7 4576 228 232 158 98985 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L228 : Against 24 150 7 4576 158 228 232 70 :=
  single_box (by decide) coeffpay7x150s24L228
private theorem pay7x150s24 : Done 24 31 7 150 158 70 :=
  through (d:=74) pay7x150s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s24L154 pay7x150s24L184) (glue_i pay7x150s24L200 pay7x150s24L209)) (glue_i (glue_i pay7x150s24L214 pay7x150s24L218) (glue_i pay7x150s24L221 (glue_i pay7x150s24L224 pay7x150s24L228)))) (by decide)
private theorem rawpay7x159s24Bill_24_159 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_159 : Window 24 24 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_159
private theorem rawpay7x159s24Bill_24_163 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_163 : Window 24 24 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_163
private theorem rawpay7x159s24Bill_24_167 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_167 : Window 24 24 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_167
private theorem rawpay7x159s24Bill_25_159 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_159 : Window 25 25 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_159
private theorem rawpay7x159s24Bill_25_163 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_163 : Window 25 25 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_163
private theorem rawpay7x159s24Bill_25_167 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_167 : Window 25 25 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_167
private theorem rawpay7x159s24Bill_26_159 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_159 : Window 26 26 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_159
private theorem rawpay7x159s24Bill_26_163 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_163 : Window 26 26 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_163
private theorem rawpay7x159s24Bill_26_167 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_167 : Window 26 26 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_167
private theorem rawpay7x159s24Bill_27_159 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_159 : Window 27 27 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_159
private theorem rawpay7x159s24Bill_27_163 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_163 : Window 27 27 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_163
private theorem rawpay7x159s24Bill_27_167 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_167 : Window 27 27 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_167
private theorem rawpay7x159s24Bill_28_159 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_159 : Window 28 28 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_159
private theorem rawpay7x159s24Bill_28_163 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_163 : Window 28 28 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_163
private theorem rawpay7x159s24Bill_28_167 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_167 : Window 28 28 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_167
private theorem rawpay7x159s24Bill_29_159 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_159 : Window 29 29 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_159
private theorem rawpay7x159s24Bill_29_163 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_163 : Window 29 29 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_163
private theorem rawpay7x159s24Bill_29_167 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_167 : Window 29 29 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_167
private theorem rawpay7x159s24Bill_30_159 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_159 : Window 30 30 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_159
private theorem rawpay7x159s24Bill_30_163 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_163 : Window 30 30 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_163
private theorem rawpay7x159s24Bill_30_167 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_167 : Window 30 30 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_167
private theorem rawpay7x159s24Bill_31_159 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_159 : Window 31 31 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_159
private theorem rawpay7x159s24Bill_31_163 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_163 : Window 31 31 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_163
private theorem rawpay7x159s24Bill_31_167 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_167 : Window 31 31 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_167
private theorem pay7x159s24Bill : Window 24 31 7 159 167 4516 :=
  (windowS (windowS (windowS (windowJ pay7x159s24Bill_24_159 (windowJ pay7x159s24Bill_24_163 pay7x159s24Bill_24_167)) (windowJ pay7x159s24Bill_25_159 (windowJ pay7x159s24Bill_25_163 pay7x159s24Bill_25_167))) (windowS (windowJ pay7x159s24Bill_26_159 (windowJ pay7x159s24Bill_26_163 pay7x159s24Bill_26_167)) (windowJ pay7x159s24Bill_27_159 (windowJ pay7x159s24Bill_27_163 pay7x159s24Bill_27_167)))) (windowS (windowS (windowJ pay7x159s24Bill_28_159 (windowJ pay7x159s24Bill_28_163 pay7x159s24Bill_28_167)) (windowJ pay7x159s24Bill_29_159 (windowJ pay7x159s24Bill_29_163 pay7x159s24Bill_29_167))) (windowS (windowJ pay7x159s24Bill_30_159 (windowJ pay7x159s24Bill_30_163 pay7x159s24Bill_30_167)) (windowJ pay7x159s24Bill_31_159 (windowJ pay7x159s24Bill_31_163 pay7x159s24Bill_31_167)))))
private theorem coeffpay7x159s24L163 : Dual 24 159 7 4516 163 191 167 119783 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L163 : Against 24 159 7 4516 167 163 191 70 :=
  single_box (by decide) coeffpay7x159s24L163
private theorem coeffpay7x159s24L192 : Dual 24 159 7 4516 192 206 167 119783 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L192 : Against 24 159 7 4516 167 192 206 70 :=
  single_box (by decide) coeffpay7x159s24L192
private theorem coeffpay7x159s24L207 : Dual 24 159 7 4516 207 213 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L207 : Against 24 159 7 4516 167 207 213 70 :=
  single_box (by decide) coeffpay7x159s24L207
private theorem coeffpay7x159s24L214 : Dual 24 159 7 4516 214 218 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L214 : Against 24 159 7 4516 167 214 218 70 :=
  single_box (by decide) coeffpay7x159s24L214
private theorem coeffpay7x159s24L219 : Dual 24 159 7 4516 219 222 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L219 : Against 24 159 7 4516 167 219 222 70 :=
  single_box (by decide) coeffpay7x159s24L219
private theorem coeffpay7x159s24L223 : Dual 24 159 7 4516 223 225 167 119783 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L223 : Against 24 159 7 4516 167 223 225 70 :=
  single_box (by decide) coeffpay7x159s24L223
private theorem coeffpay7x159s24L226 : Dual 24 159 7 4516 226 229 167 119783 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L226 : Against 24 159 7 4516 167 226 229 70 :=
  single_box (by decide) coeffpay7x159s24L226
private theorem coeffpay7x159s24L230 : Dual 24 159 7 4516 230 235 167 119783 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L230 : Against 24 159 7 4516 167 230 235 70 :=
  single_box (by decide) coeffpay7x159s24L230
private theorem pay7x159s24 : Done 24 31 7 159 167 70 :=
  through (d:=68) pay7x159s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x159s24L163 pay7x159s24L192) (glue_i pay7x159s24L207 pay7x159s24L214)) (glue_i (glue_i pay7x159s24L219 pay7x159s24L223) (glue_i pay7x159s24L226 pay7x159s24L230))) (by decide)
private theorem rawpay7x168s24Bill_24_168 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_168 : Window 24 24 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_168
private theorem rawpay7x168s24Bill_24_172 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_172 : Window 24 24 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_172
private theorem rawpay7x168s24Bill_24_176 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_176 : Window 24 24 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_176
private theorem rawpay7x168s24Bill_25_168 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_168 : Window 25 25 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_168
private theorem rawpay7x168s24Bill_25_172 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_172 : Window 25 25 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_172
private theorem rawpay7x168s24Bill_25_176 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_176 : Window 25 25 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_176
private theorem rawpay7x168s24Bill_26_168 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_168 : Window 26 26 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_168
private theorem rawpay7x168s24Bill_26_172 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_172 : Window 26 26 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_172
private theorem rawpay7x168s24Bill_26_176 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_176 : Window 26 26 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_176
private theorem rawpay7x168s24Bill_27_168 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_168 : Window 27 27 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_168
private theorem rawpay7x168s24Bill_27_172 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_172 : Window 27 27 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_172
private theorem rawpay7x168s24Bill_27_176 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_176 : Window 27 27 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_176
private theorem rawpay7x168s24Bill_28_168 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_168 : Window 28 28 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_168
private theorem rawpay7x168s24Bill_28_172 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_172 : Window 28 28 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_172
private theorem rawpay7x168s24Bill_28_176 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_176 : Window 28 28 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_176
private theorem rawpay7x168s24Bill_29_168 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_168 : Window 29 29 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_168
private theorem rawpay7x168s24Bill_29_172 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_172 : Window 29 29 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_172
private theorem rawpay7x168s24Bill_29_176 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_176 : Window 29 29 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_176
private theorem rawpay7x168s24Bill_30_168 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_168 : Window 30 30 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_168
private theorem rawpay7x168s24Bill_30_172 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_172 : Window 30 30 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_172
private theorem rawpay7x168s24Bill_30_176 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_176 : Window 30 30 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_176
private theorem rawpay7x168s24Bill_31_168 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_168 : Window 31 31 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_168
private theorem rawpay7x168s24Bill_31_172 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_172 : Window 31 31 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_172
private theorem rawpay7x168s24Bill_31_176 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_176 : Window 31 31 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_176
private theorem pay7x168s24Bill : Window 24 31 7 168 176 4392 :=
  (windowS (windowS (windowS (windowJ pay7x168s24Bill_24_168 (windowJ pay7x168s24Bill_24_172 pay7x168s24Bill_24_176)) (windowJ pay7x168s24Bill_25_168 (windowJ pay7x168s24Bill_25_172 pay7x168s24Bill_25_176))) (windowS (windowJ pay7x168s24Bill_26_168 (windowJ pay7x168s24Bill_26_172 pay7x168s24Bill_26_176)) (windowJ pay7x168s24Bill_27_168 (windowJ pay7x168s24Bill_27_172 pay7x168s24Bill_27_176)))) (windowS (windowS (windowJ pay7x168s24Bill_28_168 (windowJ pay7x168s24Bill_28_172 pay7x168s24Bill_28_176)) (windowJ pay7x168s24Bill_29_168 (windowJ pay7x168s24Bill_29_172 pay7x168s24Bill_29_176))) (windowS (windowJ pay7x168s24Bill_30_168 (windowJ pay7x168s24Bill_30_172 pay7x168s24Bill_30_176)) (windowJ pay7x168s24Bill_31_168 (windowJ pay7x168s24Bill_31_172 pay7x168s24Bill_31_176)))))
private theorem coeffpay7x168s24L172 : Dual 24 168 7 4392 172 202 176 145189 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L172 : Against 24 168 7 4392 176 172 202 70 :=
  single_box (by decide) coeffpay7x168s24L172
private theorem coeffpay7x168s24L203 : Dual 24 168 7 4392 203 217 176 145189 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L203 : Against 24 168 7 4392 176 203 217 70 :=
  single_box (by decide) coeffpay7x168s24L203
private theorem coeffpay7x168s24L218 : Dual 24 168 7 4392 218 228 176 145189 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L218 : Against 24 168 7 4392 176 218 228 70 :=
  single_box (by decide) coeffpay7x168s24L218
private theorem coeffpay7x168s24L229 : Dual 24 168 7 4392 229 229 176 145189 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L229 : Against 24 168 7 4392 176 229 229 70 :=
  single_box (by decide) coeffpay7x168s24L229
private theorem pay7x168s24 : Done 24 31 7 168 176 70 :=
  through (d:=53) pay7x168s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x168s24L172 pay7x168s24L203) (glue_i pay7x168s24L218 pay7x168s24L229)) (by decide)
private theorem rawpay7x177s24Bill_24_177 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_24_177 : Window 24 24 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_24_177
private theorem rawpay7x177s24Bill_24_181 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_24_181 : Window 24 24 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_24_181
private theorem rawpay7x177s24Bill_25_177 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_25_177 : Window 25 25 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_25_177
private theorem rawpay7x177s24Bill_25_181 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_25_181 : Window 25 25 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_25_181
private theorem rawpay7x177s24Bill_26_177 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_26_177 : Window 26 26 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_26_177
private theorem rawpay7x177s24Bill_26_181 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_26_181 : Window 26 26 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_26_181
private theorem rawpay7x177s24Bill_27_177 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_27_177 : Window 27 27 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_27_177
private theorem rawpay7x177s24Bill_27_181 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_27_181 : Window 27 27 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_27_181
private theorem rawpay7x177s24Bill_28_177 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_28_177 : Window 28 28 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_28_177
private theorem rawpay7x177s24Bill_28_181 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_28_181 : Window 28 28 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_28_181
private theorem rawpay7x177s24Bill_29_177 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_29_177 : Window 29 29 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_29_177
private theorem rawpay7x177s24Bill_29_181 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_29_181 : Window 29 29 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_29_181
private theorem rawpay7x177s24Bill_30_177 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_30_177 : Window 30 30 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_30_177
private theorem rawpay7x177s24Bill_30_181 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_30_181 : Window 30 30 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_30_181
private theorem rawpay7x177s24Bill_31_177 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_31_177 : Window 31 31 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_31_177
private theorem rawpay7x177s24Bill_31_181 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_31_181 : Window 31 31 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_31_181
private theorem pay7x177s24Bill : Window 24 31 7 177 181 4264 :=
  (windowS (windowS (windowS (windowJ pay7x177s24Bill_24_177 pay7x177s24Bill_24_181) (windowJ pay7x177s24Bill_25_177 pay7x177s24Bill_25_181)) (windowS (windowJ pay7x177s24Bill_26_177 pay7x177s24Bill_26_181) (windowJ pay7x177s24Bill_27_177 pay7x177s24Bill_27_181))) (windowS (windowS (windowJ pay7x177s24Bill_28_177 pay7x177s24Bill_28_181) (windowJ pay7x177s24Bill_29_177 pay7x177s24Bill_29_181)) (windowS (windowJ pay7x177s24Bill_30_177 pay7x177s24Bill_30_181) (windowJ pay7x177s24Bill_31_177 pay7x177s24Bill_31_181))))
private theorem coeffpay7x177s24L181 : Dual 24 177 7 4264 181 214 181 176281 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s24L181 : Against 24 177 7 4264 181 181 214 70 :=
  single_box (by decide) coeffpay7x177s24L181
private theorem pay7x177s24 : Done 24 31 7 177 181 70 :=
  through (d:=33) pay7x177s24Bill (by decide) (by decide) (by decide) (by decide)
    pay7x177s24L181 (by decide)
theorem paid7from24 : Done 24 31 7 138 181 70 :=
  (glue_j (glue_j pay7x138s24 (glue_j pay7x147s24 pay7x150s24)) (glue_j pay7x159s24 (glue_j pay7x168s24 pay7x177s24)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S32 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay7x138s32L142 : Dual 32 138 7 4789 142 174 146 122877 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L142 : Against 32 138 7 4789 146 142 174 70 :=
  single_box (by decide) coeffpay7x138s32L142
private theorem coeffpay7x138s32L175 : Dual 32 138 7 4789 175 194 146 122877 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L175 : Against 32 138 7 4789 146 175 194 70 :=
  single_box (by decide) coeffpay7x138s32L175
private theorem coeffpay7x138s32L195 : Dual 32 138 7 4789 195 195 146 122877 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L195 : Against 32 138 7 4789 146 195 195 70 :=
  single_box (by decide) coeffpay7x138s32L195
private theorem pay7x138s32 : Done 32 39 7 138 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s32L142 (glue_i pay7x138s32L175 pay7x138s32L195)) (by decide)
private theorem coeffpay7x147s32L151 : Dual 32 147 7 4789 151 181 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L151 : Against 32 147 7 4789 152 151 181 70 :=
  single_box (by decide) coeffpay7x147s32L151
private theorem coeffpay7x147s32L182 : Dual 32 147 7 4789 182 198 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L182 : Against 32 147 7 4789 152 182 198 70 :=
  single_box (by decide) coeffpay7x147s32L182
private theorem coeffpay7x147s32L199 : Dual 32 147 7 4789 199 207 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L199 : Against 32 147 7 4789 152 199 207 70 :=
  single_box (by decide) coeffpay7x147s32L199
private theorem coeffpay7x147s32L208 : Dual 32 147 7 4789 208 211 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L208 : Against 32 147 7 4789 152 208 211 70 :=
  single_box (by decide) coeffpay7x147s32L208
private theorem coeffpay7x147s32L212 : Dual 32 147 7 4789 212 213 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L212 : Against 32 147 7 4789 152 212 213 70 :=
  single_box (by decide) coeffpay7x147s32L212
private theorem coeffpay7x147s32L214 : Dual 32 147 7 4789 214 214 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L214 : Against 32 147 7 4789 152 214 214 70 :=
  single_box (by decide) coeffpay7x147s32L214
private theorem coeffpay7x147s32L215 : Dual 32 147 7 4789 215 215 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L215 : Against 32 147 7 4789 152 215 215 70 :=
  single_box (by decide) coeffpay7x147s32L215
private theorem coeffpay7x147s32L216 : Dual 32 147 7 4789 216 216 152 150849 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L216 : Against 32 147 7 4789 152 216 216 70 :=
  single_box (by decide) coeffpay7x147s32L216
private theorem pay7x147s32 : Done 32 39 7 147 152 70 :=
  through (d:=64) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x147s32L151 pay7x147s32L182) (glue_i pay7x147s32L199 pay7x147s32L208)) (glue_i (glue_i pay7x147s32L212 pay7x147s32L214) (glue_i pay7x147s32L215 pay7x147s32L216))) (by decide)
private theorem rawpay7x153s32Bill_32_153 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_153 : Window 32 32 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_153
private theorem rawpay7x153s32Bill_32_157 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_157 : Window 32 32 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_157
private theorem rawpay7x153s32Bill_32_161 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_161 : Window 32 32 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_161
private theorem rawpay7x153s32Bill_33_153 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_153 : Window 33 33 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_153
private theorem rawpay7x153s32Bill_33_157 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_157 : Window 33 33 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_157
private theorem rawpay7x153s32Bill_33_161 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_161 : Window 33 33 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_161
private theorem rawpay7x153s32Bill_34_153 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_153 : Window 34 34 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_153
private theorem rawpay7x153s32Bill_34_157 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_157 : Window 34 34 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_157
private theorem rawpay7x153s32Bill_34_161 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_161 : Window 34 34 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_161
private theorem rawpay7x153s32Bill_35_153 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_153 : Window 35 35 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_153
private theorem rawpay7x153s32Bill_35_157 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_157 : Window 35 35 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_157
private theorem rawpay7x153s32Bill_35_161 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_161 : Window 35 35 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_161
private theorem rawpay7x153s32Bill_36_153 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_153 : Window 36 36 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_153
private theorem rawpay7x153s32Bill_36_157 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_157 : Window 36 36 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_157
private theorem rawpay7x153s32Bill_36_161 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_161 : Window 36 36 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_161
private theorem rawpay7x153s32Bill_37_153 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_153 : Window 37 37 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_153
private theorem rawpay7x153s32Bill_37_157 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_157 : Window 37 37 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_157
private theorem rawpay7x153s32Bill_37_161 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_161 : Window 37 37 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_161
private theorem rawpay7x153s32Bill_38_153 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_153 : Window 38 38 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_153
private theorem rawpay7x153s32Bill_38_157 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_157 : Window 38 38 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_157
private theorem rawpay7x153s32Bill_38_161 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_161 : Window 38 38 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_161
private theorem rawpay7x153s32Bill_39_153 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_153 : Window 39 39 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_153
private theorem rawpay7x153s32Bill_39_157 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_157 : Window 39 39 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_157
private theorem rawpay7x153s32Bill_39_161 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_161 : Window 39 39 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_161
private theorem pay7x153s32Bill : Window 32 39 7 153 161 4592 :=
  (windowS (windowS (windowS (windowJ pay7x153s32Bill_32_153 (windowJ pay7x153s32Bill_32_157 pay7x153s32Bill_32_161)) (windowJ pay7x153s32Bill_33_153 (windowJ pay7x153s32Bill_33_157 pay7x153s32Bill_33_161))) (windowS (windowJ pay7x153s32Bill_34_153 (windowJ pay7x153s32Bill_34_157 pay7x153s32Bill_34_161)) (windowJ pay7x153s32Bill_35_153 (windowJ pay7x153s32Bill_35_157 pay7x153s32Bill_35_161)))) (windowS (windowS (windowJ pay7x153s32Bill_36_153 (windowJ pay7x153s32Bill_36_157 pay7x153s32Bill_36_161)) (windowJ pay7x153s32Bill_37_153 (windowJ pay7x153s32Bill_37_157 pay7x153s32Bill_37_161))) (windowS (windowJ pay7x153s32Bill_38_153 (windowJ pay7x153s32Bill_38_157 pay7x153s32Bill_38_161)) (windowJ pay7x153s32Bill_39_153 (windowJ pay7x153s32Bill_39_157 pay7x153s32Bill_39_161)))))
private theorem coeffpay7x153s32L157 : Dual 32 153 7 4592 157 190 161 173111 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L157 : Against 32 153 7 4592 161 157 190 70 :=
  single_box (by decide) coeffpay7x153s32L157
private theorem coeffpay7x153s32L191 : Dual 32 153 7 4592 191 207 161 173111 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L191 : Against 32 153 7 4592 161 191 207 70 :=
  single_box (by decide) coeffpay7x153s32L191
private theorem coeffpay7x153s32L208 : Dual 32 153 7 4592 208 216 161 173111 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L208 : Against 32 153 7 4592 161 208 216 70 :=
  single_box (by decide) coeffpay7x153s32L208
private theorem coeffpay7x153s32L217 : Dual 32 153 7 4592 217 222 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L217 : Against 32 153 7 4592 161 217 222 70 :=
  single_box (by decide) coeffpay7x153s32L217
private theorem coeffpay7x153s32L223 : Dual 32 153 7 4592 223 227 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L223 : Against 32 153 7 4592 161 223 227 70 :=
  single_box (by decide) coeffpay7x153s32L223
private theorem coeffpay7x153s32L228 : Dual 32 153 7 4592 228 232 161 173111 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L228 : Against 32 153 7 4592 161 228 232 70 :=
  single_box (by decide) coeffpay7x153s32L228
private theorem coeffpay7x153s32L233 : Dual 32 153 7 4592 233 236 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L233 : Against 32 153 7 4592 161 233 236 70 :=
  single_box (by decide) coeffpay7x153s32L233
private theorem pay7x153s32 : Done 32 39 7 153 161 70 :=
  through (d:=75) pay7x153s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x153s32L157 (glue_i pay7x153s32L191 pay7x153s32L208)) (glue_i (glue_i pay7x153s32L217 pay7x153s32L223) (glue_i pay7x153s32L228 pay7x153s32L233))) (by decide)
private theorem rawpay7x162s32Bill_32_162 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_162 : Window 32 32 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_162
private theorem rawpay7x162s32Bill_32_166 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_166 : Window 32 32 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_166
private theorem rawpay7x162s32Bill_32_170 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_170 : Window 32 32 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_170
private theorem rawpay7x162s32Bill_33_162 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_162 : Window 33 33 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_162
private theorem rawpay7x162s32Bill_33_166 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_166 : Window 33 33 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_166
private theorem rawpay7x162s32Bill_33_170 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_170 : Window 33 33 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_170
private theorem rawpay7x162s32Bill_34_162 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_162 : Window 34 34 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_162
private theorem rawpay7x162s32Bill_34_166 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_166 : Window 34 34 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_166
private theorem rawpay7x162s32Bill_34_170 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_170 : Window 34 34 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_170
private theorem rawpay7x162s32Bill_35_162 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_162 : Window 35 35 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_162
private theorem rawpay7x162s32Bill_35_166 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_166 : Window 35 35 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_166
private theorem rawpay7x162s32Bill_35_170 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_170 : Window 35 35 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_170
private theorem rawpay7x162s32Bill_36_162 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_162 : Window 36 36 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_162
private theorem rawpay7x162s32Bill_36_166 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_166 : Window 36 36 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_166
private theorem rawpay7x162s32Bill_36_170 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_170 : Window 36 36 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_170
private theorem rawpay7x162s32Bill_37_162 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_162 : Window 37 37 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_162
private theorem rawpay7x162s32Bill_37_166 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_166 : Window 37 37 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_166
private theorem rawpay7x162s32Bill_37_170 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_170 : Window 37 37 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_170
private theorem rawpay7x162s32Bill_38_162 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_162 : Window 38 38 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_162
private theorem rawpay7x162s32Bill_38_166 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_166 : Window 38 38 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_166
private theorem rawpay7x162s32Bill_38_170 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_170 : Window 38 38 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_170
private theorem rawpay7x162s32Bill_39_162 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_162 : Window 39 39 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_162
private theorem rawpay7x162s32Bill_39_166 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_166 : Window 39 39 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_166
private theorem rawpay7x162s32Bill_39_170 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_170 : Window 39 39 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_170
private theorem pay7x162s32Bill : Window 32 39 7 162 170 4528 :=
  (windowS (windowS (windowS (windowJ pay7x162s32Bill_32_162 (windowJ pay7x162s32Bill_32_166 pay7x162s32Bill_32_170)) (windowJ pay7x162s32Bill_33_162 (windowJ pay7x162s32Bill_33_166 pay7x162s32Bill_33_170))) (windowS (windowJ pay7x162s32Bill_34_162 (windowJ pay7x162s32Bill_34_166 pay7x162s32Bill_34_170)) (windowJ pay7x162s32Bill_35_162 (windowJ pay7x162s32Bill_35_166 pay7x162s32Bill_35_170)))) (windowS (windowS (windowJ pay7x162s32Bill_36_162 (windowJ pay7x162s32Bill_36_166 pay7x162s32Bill_36_170)) (windowJ pay7x162s32Bill_37_162 (windowJ pay7x162s32Bill_37_166 pay7x162s32Bill_37_170))) (windowS (windowJ pay7x162s32Bill_38_162 (windowJ pay7x162s32Bill_38_166 pay7x162s32Bill_38_170)) (windowJ pay7x162s32Bill_39_162 (windowJ pay7x162s32Bill_39_166 pay7x162s32Bill_39_170)))))
private theorem coeffpay7x162s32L166 : Dual 32 162 7 4528 166 198 170 213118 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L166 : Against 32 162 7 4528 170 166 198 70 :=
  single_box (by decide) coeffpay7x162s32L166
private theorem coeffpay7x162s32L199 : Dual 32 162 7 4528 199 214 170 213118 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L199 : Against 32 162 7 4528 170 199 214 70 :=
  single_box (by decide) coeffpay7x162s32L199
private theorem coeffpay7x162s32L215 : Dual 32 162 7 4528 215 222 170 213118 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L215 : Against 32 162 7 4528 170 215 222 70 :=
  single_box (by decide) coeffpay7x162s32L215
private theorem coeffpay7x162s32L223 : Dual 32 162 7 4528 223 228 170 213118 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L223 : Against 32 162 7 4528 170 223 228 70 :=
  single_box (by decide) coeffpay7x162s32L223
private theorem coeffpay7x162s32L229 : Dual 32 162 7 4528 229 233 170 213118 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L229 : Against 32 162 7 4528 170 229 233 70 :=
  single_box (by decide) coeffpay7x162s32L229
private theorem coeffpay7x162s32L234 : Dual 32 162 7 4528 234 239 170 213118 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L234 : Against 32 162 7 4528 170 234 239 70 :=
  single_box (by decide) coeffpay7x162s32L234
private theorem pay7x162s32 : Done 32 39 7 162 170 70 :=
  through (d:=69) pay7x162s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x162s32L166 (glue_i pay7x162s32L199 pay7x162s32L215)) (glue_i pay7x162s32L223 (glue_i pay7x162s32L229 pay7x162s32L234))) (by decide)
private theorem rawpay7x171s32Bill_32_171 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_171 : Window 32 32 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_171
private theorem rawpay7x171s32Bill_32_175 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_175 : Window 32 32 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_175
private theorem rawpay7x171s32Bill_32_179 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_179 : Window 32 32 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_179
private theorem rawpay7x171s32Bill_33_171 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_171 : Window 33 33 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_171
private theorem rawpay7x171s32Bill_33_175 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_175 : Window 33 33 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_175
private theorem rawpay7x171s32Bill_33_179 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_179 : Window 33 33 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_179
private theorem rawpay7x171s32Bill_34_171 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_171 : Window 34 34 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_171
private theorem rawpay7x171s32Bill_34_175 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_175 : Window 34 34 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_175
private theorem rawpay7x171s32Bill_34_179 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_179 : Window 34 34 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_179
private theorem rawpay7x171s32Bill_35_171 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_171 : Window 35 35 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_171
private theorem rawpay7x171s32Bill_35_175 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_175 : Window 35 35 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_175
private theorem rawpay7x171s32Bill_35_179 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_179 : Window 35 35 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_179
private theorem rawpay7x171s32Bill_36_171 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_171 : Window 36 36 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_171
private theorem rawpay7x171s32Bill_36_175 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_175 : Window 36 36 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_175
private theorem rawpay7x171s32Bill_36_179 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_179 : Window 36 36 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_179
private theorem rawpay7x171s32Bill_37_171 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_171 : Window 37 37 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_171
private theorem rawpay7x171s32Bill_37_175 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_175 : Window 37 37 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_175
private theorem rawpay7x171s32Bill_37_179 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_179 : Window 37 37 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_179
private theorem rawpay7x171s32Bill_38_171 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_171 : Window 38 38 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_171
private theorem rawpay7x171s32Bill_38_175 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_175 : Window 38 38 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_175
private theorem rawpay7x171s32Bill_38_179 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_179 : Window 38 38 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_179
private theorem rawpay7x171s32Bill_39_171 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_171 : Window 39 39 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_171
private theorem rawpay7x171s32Bill_39_175 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_175 : Window 39 39 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_175
private theorem rawpay7x171s32Bill_39_179 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_179 : Window 39 39 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_179
private theorem pay7x171s32Bill : Window 32 39 7 171 179 4403 :=
  (windowS (windowS (windowS (windowJ pay7x171s32Bill_32_171 (windowJ pay7x171s32Bill_32_175 pay7x171s32Bill_32_179)) (windowJ pay7x171s32Bill_33_171 (windowJ pay7x171s32Bill_33_175 pay7x171s32Bill_33_179))) (windowS (windowJ pay7x171s32Bill_34_171 (windowJ pay7x171s32Bill_34_175 pay7x171s32Bill_34_179)) (windowJ pay7x171s32Bill_35_171 (windowJ pay7x171s32Bill_35_175 pay7x171s32Bill_35_179)))) (windowS (windowS (windowJ pay7x171s32Bill_36_171 (windowJ pay7x171s32Bill_36_175 pay7x171s32Bill_36_179)) (windowJ pay7x171s32Bill_37_171 (windowJ pay7x171s32Bill_37_175 pay7x171s32Bill_37_179))) (windowS (windowJ pay7x171s32Bill_38_171 (windowJ pay7x171s32Bill_38_175 pay7x171s32Bill_38_179)) (windowJ pay7x171s32Bill_39_171 (windowJ pay7x171s32Bill_39_175 pay7x171s32Bill_39_179)))))
private theorem coeffpay7x171s32L175 : Dual 32 171 7 4403 175 208 179 262830 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L175 : Against 32 171 7 4403 179 175 208 70 :=
  single_box (by decide) coeffpay7x171s32L175
private theorem coeffpay7x171s32L209 : Dual 32 171 7 4403 209 224 179 262830 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L209 : Against 32 171 7 4403 179 209 224 70 :=
  single_box (by decide) coeffpay7x171s32L209
private theorem coeffpay7x171s32L225 : Dual 32 171 7 4403 225 233 179 262830 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L225 : Against 32 171 7 4403 179 225 233 70 :=
  single_box (by decide) coeffpay7x171s32L225
private theorem pay7x171s32 : Done 32 39 7 171 179 70 :=
  through (d:=54) pay7x171s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x171s32L175 (glue_i pay7x171s32L209 pay7x171s32L225)) (by decide)
private theorem rawpay7x180s32Bill_32_180 : ∀ u : Fin 2, Calc.Quick.Verify 32 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_32_180 : Window 32 32 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_32_180
private theorem rawpay7x180s32Bill_33_180 : ∀ u : Fin 2, Calc.Quick.Verify 33 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_33_180 : Window 33 33 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_33_180
private theorem rawpay7x180s32Bill_34_180 : ∀ u : Fin 2, Calc.Quick.Verify 34 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_34_180 : Window 34 34 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_34_180
private theorem rawpay7x180s32Bill_35_180 : ∀ u : Fin 2, Calc.Quick.Verify 35 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_35_180 : Window 35 35 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_35_180
private theorem rawpay7x180s32Bill_36_180 : ∀ u : Fin 2, Calc.Quick.Verify 36 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_36_180 : Window 36 36 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_36_180
private theorem rawpay7x180s32Bill_37_180 : ∀ u : Fin 2, Calc.Quick.Verify 37 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_37_180 : Window 37 37 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_37_180
private theorem rawpay7x180s32Bill_38_180 : ∀ u : Fin 2, Calc.Quick.Verify 38 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_38_180 : Window 38 38 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_38_180
private theorem rawpay7x180s32Bill_39_180 : ∀ u : Fin 2, Calc.Quick.Verify 39 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_39_180 : Window 39 39 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_39_180
private theorem pay7x180s32Bill : Window 32 39 7 180 181 4273 :=
  (windowS (windowS (windowS pay7x180s32Bill_32_180 pay7x180s32Bill_33_180) (windowS pay7x180s32Bill_34_180 pay7x180s32Bill_35_180)) (windowS (windowS pay7x180s32Bill_36_180 pay7x180s32Bill_37_180) (windowS pay7x180s32Bill_38_180 pay7x180s32Bill_39_180)))
private theorem coeffpay7x180s32L184 : Dual 32 180 7 4273 184 215 181 324717 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x180s32L184 : Against 32 180 7 4273 181 184 215 70 :=
  single_box (by decide) coeffpay7x180s32L184
private theorem pay7x180s32 : Done 32 39 7 180 181 70 :=
  through (d:=34) pay7x180s32Bill (by decide) (by decide) (by decide) (by decide)
    pay7x180s32L184 (by decide)
theorem paid7from32 : Done 32 39 7 138 181 70 :=
  (glue_j (glue_j pay7x138s32 (glue_j pay7x147s32 pay7x153s32)) (glue_j pay7x162s32 (glue_j pay7x171s32 pay7x180s32)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: BWCP54B7S5 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay7x138s5L142 : Dual 5 138 7 4613 142 160 146 25587 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s5L142 : Against 5 138 7 4613 146 142 160 70 :=
  single_box (by decide) coeffpay7x138s5L142
private theorem coeffpay7x138s5L161 : Dual 5 138 7 4613 161 166 146 25587 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s5L161 : Against 5 138 7 4613 146 161 166 70 :=
  single_box (by decide) coeffpay7x138s5L161
private theorem pay7x138s5 : Done 5 6 7 138 146 70 :=
  through (d:=20) wBackII3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s5L142 pay7x138s5L161) (by decide)
private theorem rawpay7x147s5Bill_5_147 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (147+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (147+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (147+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 147 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_147 : Window 5 5 7 147 150 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_147
private theorem rawpay7x147s5Bill_5_151 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (151+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (151+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 151 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_151 : Window 5 5 7 151 154 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_151
private theorem rawpay7x147s5Bill_5_155 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (155+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (155+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 155 1 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_155 : Window 5 5 7 155 155 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_155
private theorem rawpay7x147s5Bill_6_147 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (147+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (147+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (147+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 147 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_147 : Window 6 6 7 147 150 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_147
private theorem rawpay7x147s5Bill_6_151 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (151+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (151+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 151 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_151 : Window 6 6 7 151 154 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_151
private theorem rawpay7x147s5Bill_6_155 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (155+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (155+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 155 1 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_155 : Window 6 6 7 155 155 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_155
private theorem pay7x147s5Bill : Window 5 6 7 147 155 4467 :=
  (windowS (windowJ pay7x147s5Bill_5_147 (windowJ pay7x147s5Bill_5_151 pay7x147s5Bill_5_155)) (windowJ pay7x147s5Bill_6_147 (windowJ pay7x147s5Bill_6_151 pay7x147s5Bill_6_155)))
private theorem coeffpay7x147s5L151 : Dual 5 147 7 4467 151 172 155 29772 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L151 : Against 5 147 7 4467 155 151 172 70 :=
  single_box (by decide) coeffpay7x147s5L151
private theorem coeffpay7x147s5L173 : Dual 5 147 7 4467 173 185 155 29772 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L173 : Against 5 147 7 4467 155 173 185 70 :=
  single_box (by decide) coeffpay7x147s5L173
private theorem coeffpay7x147s5L186 : Dual 5 147 7 4467 186 193 155 29772 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L186 : Against 5 147 7 4467 155 186 193 70 :=
  single_box (by decide) coeffpay7x147s5L186
private theorem coeffpay7x147s5L194 : Dual 5 147 7 4467 194 198 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L194 : Against 5 147 7 4467 155 194 198 70 :=
  single_box (by decide) coeffpay7x147s5L194
private theorem coeffpay7x147s5L199 : Dual 5 147 7 4467 199 202 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L199 : Against 5 147 7 4467 155 199 202 70 :=
  single_box (by decide) coeffpay7x147s5L199
private theorem coeffpay7x147s5L203 : Dual 5 147 7 4467 203 205 155 29772 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L203 : Against 5 147 7 4467 155 203 205 70 :=
  single_box (by decide) coeffpay7x147s5L203
private theorem coeffpay7x147s5L206 : Dual 5 147 7 4467 206 208 155 29772 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L206 : Against 5 147 7 4467 155 206 208 70 :=
  single_box (by decide) coeffpay7x147s5L206
private theorem coeffpay7x147s5L209 : Dual 5 147 7 4467 209 210 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L209 : Against 5 147 7 4467 155 209 210 70 :=
  single_box (by decide) coeffpay7x147s5L209
private theorem pay7x147s5 : Done 5 6 7 147 155 70 :=
  through (d:=55) pay7x147s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x147s5L151 pay7x147s5L173) (glue_i pay7x147s5L186 pay7x147s5L194)) (glue_i (glue_i pay7x147s5L199 pay7x147s5L203) (glue_i pay7x147s5L206 pay7x147s5L209))) (by decide)
private theorem rawpay7x156s5Bill_5_156 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (156+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (156+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 156 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_156 : Window 5 5 7 156 159 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_156
private theorem rawpay7x156s5Bill_5_160 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (160+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (160+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 160 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_160 : Window 5 5 7 160 163 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_160
private theorem rawpay7x156s5Bill_5_164 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (164+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (164+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 164 1 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_164 : Window 5 5 7 164 164 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_164
private theorem rawpay7x156s5Bill_6_156 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (156+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (156+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 156 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_156 : Window 6 6 7 156 159 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_156
private theorem rawpay7x156s5Bill_6_160 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (160+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (160+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 160 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_160 : Window 6 6 7 160 163 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_160
private theorem rawpay7x156s5Bill_6_164 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (164+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (164+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 164 1 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_164 : Window 6 6 7 164 164 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_164
private theorem pay7x156s5Bill : Window 5 6 7 156 164 4403 :=
  (windowS (windowJ pay7x156s5Bill_5_156 (windowJ pay7x156s5Bill_5_160 pay7x156s5Bill_5_164)) (windowJ pay7x156s5Bill_6_156 (windowJ pay7x156s5Bill_6_160 pay7x156s5Bill_6_164)))
private theorem coeffpay7x156s5L160 : Dual 5 156 7 4403 160 181 164 34682 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L160 : Against 5 156 7 4403 164 160 181 70 :=
  single_box (by decide) coeffpay7x156s5L160
private theorem coeffpay7x156s5L182 : Dual 5 156 7 4403 182 193 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L182 : Against 5 156 7 4403 164 182 193 70 :=
  single_box (by decide) coeffpay7x156s5L182
private theorem coeffpay7x156s5L194 : Dual 5 156 7 4403 194 200 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L194 : Against 5 156 7 4403 164 194 200 70 :=
  single_box (by decide) coeffpay7x156s5L194
private theorem coeffpay7x156s5L201 : Dual 5 156 7 4403 201 205 164 34682 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L201 : Against 5 156 7 4403 164 201 205 70 :=
  single_box (by decide) coeffpay7x156s5L201
private theorem coeffpay7x156s5L206 : Dual 5 156 7 4403 206 210 164 34682 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L206 : Against 5 156 7 4403 164 206 210 70 :=
  single_box (by decide) coeffpay7x156s5L206
private theorem coeffpay7x156s5L211 : Dual 5 156 7 4403 211 216 164 34682 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L211 : Against 5 156 7 4403 164 211 216 70 :=
  single_box (by decide) coeffpay7x156s5L211
private theorem coeffpay7x156s5L217 : Dual 5 156 7 4403 217 218 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L217 : Against 5 156 7 4403 164 217 218 70 :=
  single_box (by decide) coeffpay7x156s5L217
private theorem pay7x156s5 : Done 5 6 7 156 164 70 :=
  through (d:=54) pay7x156s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s5L160 (glue_i pay7x156s5L182 pay7x156s5L194)) (glue_i (glue_i pay7x156s5L201 pay7x156s5L206) (glue_i pay7x156s5L211 pay7x156s5L217))) (by decide)
private theorem rawpay7x165s5Bill_5_165 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (165+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (165+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 165 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_165 : Window 5 5 7 165 168 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_165
private theorem rawpay7x165s5Bill_5_169 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (169+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (169+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 169 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_169 : Window 5 5 7 169 172 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_169
private theorem rawpay7x165s5Bill_5_173 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (173+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (173+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (173+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 173 1 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_173 : Window 5 5 7 173 173 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_173
private theorem rawpay7x165s5Bill_6_165 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (165+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (165+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 165 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_165 : Window 6 6 7 165 168 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_165
private theorem rawpay7x165s5Bill_6_169 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (169+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (169+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 169 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_169 : Window 6 6 7 169 172 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_169
private theorem rawpay7x165s5Bill_6_173 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (173+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (173+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (173+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 173 1 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_173 : Window 6 6 7 173 173 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_173
private theorem pay7x165s5Bill : Window 5 6 7 165 173 4356 :=
  (windowS (windowJ pay7x165s5Bill_5_165 (windowJ pay7x165s5Bill_5_169 pay7x165s5Bill_5_173)) (windowJ pay7x165s5Bill_6_165 (windowJ pay7x165s5Bill_6_169 pay7x165s5Bill_6_173)))
private theorem coeffpay7x165s5L169 : Dual 5 165 7 4356 169 189 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L169 : Against 5 165 7 4356 173 169 189 70 :=
  single_box (by decide) coeffpay7x165s5L169
private theorem coeffpay7x165s5L190 : Dual 5 165 7 4356 190 200 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L190 : Against 5 165 7 4356 173 190 200 70 :=
  single_box (by decide) coeffpay7x165s5L190
private theorem coeffpay7x165s5L201 : Dual 5 165 7 4356 201 207 173 40454 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L201 : Against 5 165 7 4356 173 201 207 70 :=
  single_box (by decide) coeffpay7x165s5L201
private theorem coeffpay7x165s5L208 : Dual 5 165 7 4356 208 213 173 40454 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L208 : Against 5 165 7 4356 173 208 213 70 :=
  single_box (by decide) coeffpay7x165s5L208
private theorem coeffpay7x165s5L214 : Dual 5 165 7 4356 214 219 173 40454 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L214 : Against 5 165 7 4356 173 214 219 70 :=
  single_box (by decide) coeffpay7x165s5L214
private theorem coeffpay7x165s5L220 : Dual 5 165 7 4356 220 221 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L220 : Against 5 165 7 4356 173 220 221 70 :=
  single_box (by decide) coeffpay7x165s5L220
private theorem pay7x165s5 : Done 5 6 7 165 173 70 :=
  through (d:=48) pay7x165s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s5L169 (glue_i pay7x165s5L190 pay7x165s5L201)) (glue_i pay7x165s5L208 (glue_i pay7x165s5L214 pay7x165s5L220))) (by decide)
private theorem rawpay7x174s5Bill_5_174 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (174+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 174 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_5_174 : Window 5 5 7 174 177 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_5_174
private theorem rawpay7x174s5Bill_5_178 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (178+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 178 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_5_178 : Window 5 5 7 178 181 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_5_178
private theorem rawpay7x174s5Bill_6_174 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (174+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 174 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_6_174 : Window 6 6 7 174 177 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_6_174
private theorem rawpay7x174s5Bill_6_178 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (178+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 178 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_6_178 : Window 6 6 7 178 181 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_6_178
private theorem pay7x174s5Bill : Window 5 6 7 174 181 4338 :=
  (windowS (windowJ pay7x174s5Bill_5_174 pay7x174s5Bill_5_178) (windowJ pay7x174s5Bill_6_174 pay7x174s5Bill_6_178))
private theorem coeffpay7x174s5L178 : Dual 5 174 7 4338 178 196 181 47251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L178 : Against 5 174 7 4338 181 178 196 70 :=
  single_box (by decide) coeffpay7x174s5L178
private theorem coeffpay7x174s5L197 : Dual 5 174 7 4338 197 205 181 47251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L197 : Against 5 174 7 4338 181 197 205 70 :=
  single_box (by decide) coeffpay7x174s5L197
private theorem coeffpay7x174s5L206 : Dual 5 174 7 4338 206 210 181 47251 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L206 : Against 5 174 7 4338 181 206 210 70 :=
  single_box (by decide) coeffpay7x174s5L206
private theorem coeffpay7x174s5L211 : Dual 5 174 7 4338 211 214 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L211 : Against 5 174 7 4338 181 211 214 70 :=
  single_box (by decide) coeffpay7x174s5L211
private theorem coeffpay7x174s5L215 : Dual 5 174 7 4338 215 218 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L215 : Against 5 174 7 4338 181 215 218 70 :=
  single_box (by decide) coeffpay7x174s5L215
private theorem coeffpay7x174s5L219 : Dual 5 174 7 4338 219 222 181 47251 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L219 : Against 5 174 7 4338 181 219 222 70 :=
  single_box (by decide) coeffpay7x174s5L219
private theorem coeffpay7x174s5L223 : Dual 5 174 7 4338 223 226 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L223 : Against 5 174 7 4338 181 223 226 70 :=
  single_box (by decide) coeffpay7x174s5L223
private theorem pay7x174s5 : Done 5 6 7 174 181 70 :=
  through (d:=45) pay7x174s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x174s5L178 (glue_i pay7x174s5L197 pay7x174s5L206)) (glue_i (glue_i pay7x174s5L211 pay7x174s5L215) (glue_i pay7x174s5L219 pay7x174s5L223))) (by decide)
theorem paid7from5 : Done 5 6 7 138 181 70 :=
  (glue_j (glue_j pay7x138s5 pay7x147s5) (glue_j pay7x156s5 (glue_j pay7x165s5 pay7x174s5)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end
