/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingOuterGateRows
public import WitsBenchmark.V14FineGateTable

public import WitsBenchmark.V14SavingOuterIndices

/- Source module: V14FineGateSum60true -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open GateCount
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

def riskUnits (s j : Nat) := min
  (if s < 5 then 6400 else if s < 7 then 6800 else 8800)
  (if s < 60 then if 198 ≤ j then 6400 else if 182 ≤ j then 8000 else 8800 else 8800)

def upperN (s i j : Nat) :=
  let z := i-j + (j-(i+1))
  min 160 ((riskUnits s j+399+(j+1)*(j+1)-z*z)/400)

def widthN (s i j : Nat) (fine : Bool) :=
  let z := i-j + (j-(i+1))
  let low := (4*j*j-5*(z+1)*(z+1))/2000
  upperN s i j - max low (if fine then levy i else 0)

def scanN (s : Nat) (fine : Bool) (j : Nat) :=
  block (fun i => widthN s (i+101) (j+48) fine) 379

private theorem accumulate {n x y : Nat} {f : Nat → Nat} (h : block f n = x)
    (step : block (fun j => f (n+j)) 5 = y) :
    block f (n+5) = x+y := by
  rw [block_add,h,step]

private theorem sum60true_0 : block (scanN 60 true) 0 = 0 := rfl
private theorem sum60true_5 : block (scanN 60 true) 5 = 0 :=
  accumulate (n:=0) (y:=0) sum60true_0 (by decide +kernel)
private theorem sum60true_10 : block (scanN 60 true) 10 = 0 :=
  accumulate (n:=5) (y:=0) sum60true_5 (by decide +kernel)
private theorem sum60true_15 : block (scanN 60 true) 15 = 0 :=
  accumulate (n:=10) (y:=0) sum60true_10 (by decide +kernel)
private theorem sum60true_20 : block (scanN 60 true) 20 = 6 :=
  accumulate (n:=15) (y:=6) sum60true_15 (by decide +kernel)
private theorem sum60true_25 : block (scanN 60 true) 25 = 178 :=
  accumulate (n:=20) (y:=172) sum60true_20 (by decide +kernel)
private theorem sum60true_30 : block (scanN 60 true) 30 = 893 :=
  accumulate (n:=25) (y:=715) sum60true_25 (by decide +kernel)
private theorem sum60true_35 : block (scanN 60 true) 35 = 2856 :=
  accumulate (n:=30) (y:=1963) sum60true_30 (by decide +kernel)
private theorem sum60true_40 : block (scanN 60 true) 40 = 6746 :=
  accumulate (n:=35) (y:=3890) sum60true_35 (by decide +kernel)
private theorem sum60true_45 : block (scanN 60 true) 45 = 12904 :=
  accumulate (n:=40) (y:=6158) sum60true_40 (by decide +kernel)
private theorem sum60true_50 : block (scanN 60 true) 50 = 21597 :=
  accumulate (n:=45) (y:=8693) sum60true_45 (by decide +kernel)
private theorem sum60true_55 : block (scanN 60 true) 55 = 33094 :=
  accumulate (n:=50) (y:=11497) sum60true_50 (by decide +kernel)
private theorem sum60true_60 : block (scanN 60 true) 60 = 47691 :=
  accumulate (n:=55) (y:=14597) sum60true_55 (by decide +kernel)
private theorem sum60true_65 : block (scanN 60 true) 65 = 65601 :=
  accumulate (n:=60) (y:=17910) sum60true_60 (by decide +kernel)
private theorem sum60true_70 : block (scanN 60 true) 70 = 86508 :=
  accumulate (n:=65) (y:=20907) sum60true_65 (by decide +kernel)
private theorem sum60true_75 : block (scanN 60 true) 75 = 109732 :=
  accumulate (n:=70) (y:=23224) sum60true_70 (by decide +kernel)
private theorem sum60true_80 : block (scanN 60 true) 80 = 135028 :=
  accumulate (n:=75) (y:=25296) sum60true_75 (by decide +kernel)
private theorem sum60true_85 : block (scanN 60 true) 85 = 162383 :=
  accumulate (n:=80) (y:=27355) sum60true_80 (by decide +kernel)
private theorem sum60true_90 : block (scanN 60 true) 90 = 191856 :=
  accumulate (n:=85) (y:=29473) sum60true_85 (by decide +kernel)
private theorem sum60true_95 : block (scanN 60 true) 95 = 223524 :=
  accumulate (n:=90) (y:=31668) sum60true_90 (by decide +kernel)
private theorem sum60true_100 : block (scanN 60 true) 100 = 257503 :=
  accumulate (n:=95) (y:=33979) sum60true_95 (by decide +kernel)
private theorem sum60true_105 : block (scanN 60 true) 105 = 293893 :=
  accumulate (n:=100) (y:=36390) sum60true_100 (by decide +kernel)
private theorem sum60true_110 : block (scanN 60 true) 110 = 332777 :=
  accumulate (n:=105) (y:=38884) sum60true_105 (by decide +kernel)
private theorem sum60true_115 : block (scanN 60 true) 115 = 374266 :=
  accumulate (n:=110) (y:=41489) sum60true_110 (by decide +kernel)
private theorem sum60true_120 : block (scanN 60 true) 120 = 418463 :=
  accumulate (n:=115) (y:=44197) sum60true_115 (by decide +kernel)
private theorem sum60true_125 : block (scanN 60 true) 125 = 465508 :=
  accumulate (n:=120) (y:=47045) sum60true_120 (by decide +kernel)
private theorem sum60true_130 : block (scanN 60 true) 130 = 515530 :=
  accumulate (n:=125) (y:=50022) sum60true_125 (by decide +kernel)
private theorem sum60true_135 : block (scanN 60 true) 135 = 568575 :=
  accumulate (n:=130) (y:=53045) sum60true_130 (by decide +kernel)
private theorem sum60true_140 : block (scanN 60 true) 140 = 624887 :=
  accumulate (n:=135) (y:=56312) sum60true_135 (by decide +kernel)
private theorem sum60true_145 : block (scanN 60 true) 145 = 684522 :=
  accumulate (n:=140) (y:=59635) sum60true_140 (by decide +kernel)
private theorem sum60true_150 : block (scanN 60 true) 150 = 747562 :=
  accumulate (n:=145) (y:=63040) sum60true_145 (by decide +kernel)
private theorem sum60true_155 : block (scanN 60 true) 155 = 814179 :=
  accumulate (n:=150) (y:=66617) sum60true_150 (by decide +kernel)
private theorem sum60true_160 : block (scanN 60 true) 160 = 884576 :=
  accumulate (n:=155) (y:=70397) sum60true_155 (by decide +kernel)
private theorem sum60true_165 : block (scanN 60 true) 165 = 958867 :=
  accumulate (n:=160) (y:=74291) sum60true_160 (by decide +kernel)
private theorem sum60true_170 : block (scanN 60 true) 170 = 1037111 :=
  accumulate (n:=165) (y:=78244) sum60true_165 (by decide +kernel)
private theorem sum60true_175 : block (scanN 60 true) 175 = 1119541 :=
  accumulate (n:=170) (y:=82430) sum60true_170 (by decide +kernel)
private theorem sum60true_180 : block (scanN 60 true) 180 = 1206244 :=
  accumulate (n:=175) (y:=86703) sum60true_175 (by decide +kernel)
theorem sum60true : block (scanN 60 true) 182 = 1242239 := by
  rw [show 182 = 180 + 2 by decide,block_add,sum60true_180]
  decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
end

/- Source module: V14SavingOuterCapped -/
@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 2600000
variable {p : Parameters} {next : Bool} {s i j k : ℕ}

def startUnits (s : ℕ) : ℤ :=
  if s < 5 then 6400 else if s < 7 then 6800 else 8800

def cutUnits (s j : ℕ) : ℤ :=
  if s < 60 then
    if 198 ≤ j then 6400 else if 182 ≤ j then 8000 else 8800
  else 8800

def capped (s i j k : ℕ) : Prop :=
  let z := (i:ℤ)-j
  400*(k:ℤ) + (if 0 ≤ z then z^2 else (z+1)^2) <
    min (startUnits s) (cutUnits s j) + ((j:ℤ)+1)^2

theorem cap_units (s j : ℕ) :
    ((min (startUnits s) (cutUnits s j) : ℤ) : ℝ) = 40000*capRisk s j := by
  have h₁ : centerHi s ≤ 11.25 ↔ s < 5 := by
    unfold centerHi centerLo
    rw [show s < 5 ↔ (s:ℝ) ≤ 4 by norm_cast; omega]
    constructor <;> intro h <;> linarith
  have h₂ : centerHi s ≤ 11.75 ↔ s < 7 := by
    unfold centerHi centerLo
    rw [show s < 7 ↔ (s:ℝ) ≤ 6 by norm_cast; omega]
    constructor <;> intro h <;> linarith
  have h₃ : 4.95 ≤ node j ↔ 198 ≤ j := by
    unfold node
    rw [show 198 ≤ j ↔ 198 ≤ (j:ℝ) by norm_cast]
    constructor <;> intro h <;> linarith
  have h₄ : 4.55 ≤ node j ↔ 182 ≤ j := by
    unfold node
    rw [show 182 ≤ j ↔ 182 ≤ (j:ℝ) by norm_cast]
    constructor <;> intro h <;> linarith
  have h₅ : (startUnits s : ℝ) = 40000*firstCap s := by
    simp only [firstCap,startUnits,h₁,h₂]
    split_ifs <;> norm_num
  have h₆ : (cutUnits s j : ℝ) = 40000*cutCap s j := by
    simp only [cutCap,cutUnits,h₃,h₄]
    split_ifs <;> norm_num
  rw [Int.cast_min, h₅,h₆,capRisk]
  rcases le_total (firstCap s) (cutCap s j) with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40000))]
  rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40000))]

theorem capped_exact (s i j k : ℕ) : capped s i j k ↔
    floorV k + minEffort i j < capRisk s j + 0.04*(node j+0.025)^2 := by
  have h := cap_units s j
  unfold capped floorV minEffort floorD node
  dsimp only
  by_cases he : 0 ≤ (i:ℤ)-j
  · rw [if_pos he]
    have he' : 0 ≤ (i:ℝ)-j := by exact_mod_cast he
    rw [max_eq_left (show -(↑i / 40 - ↑j / 40) - 0.025 ≤ ↑i / 40 - (j:ℝ) / 40 by linarith only [he']),max_eq_left (by linarith only [he'])]
    rw [← Int.cast_lt (R := ℝ), Int.cast_add, Int.cast_add, h]
    push_cast
    constructor <;> intro ha <;> linarith only [ha]
  rw [if_neg he]
  have he' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  rw [max_eq_right (show (i:ℝ) / 40 - ↑j / 40 ≤ -(↑i / 40 - ↑j / 40) - 0.025 by linarith only [he']),max_eq_left (by linarith only [he'])]
  rw [← Int.cast_lt (R := ℝ), Int.cast_add, Int.cast_add, h]
  push_cast
  constructor <;> intro ha <;> linarith only [ha]

def CappedRefute (p : Parameters) (next : Bool) : Prop :=
  ∀ (s i j k : ℕ) (m L β ξ c : ℝ), RowCode s m L β ξ c →
    s < 124 → 101 ≤ i → i < 480 → 48 ≤ j → j ≤ 229 → k < 160 →
    (s < 60 → j < 218) → priceGate i j k → capped s i j k →
    (if next then firstOK i j k ∧ ¬ secondOK s i j k else ¬ firstOK i j k) →
    ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem capped_refute (h : CappedRefute p next) : Refute p next := by
  intro s i j k m L β ξ c hr hs hi hu hj hj' hk he hg hb y w hn
  exact h s i j k m L β ξ c hr hs hi hu hj hj' hk he hg
    ((capped_exact s i j k).mpr hn.upper) hb y w hn

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
