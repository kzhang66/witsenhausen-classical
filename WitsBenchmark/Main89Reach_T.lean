/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWReserve
public import WitsBenchmark.V14NewRapidRowsLowerTally59
public import WitsBenchmark.V14NewRapidRows34Upper63
public import WitsBenchmark.V14CP94Depot052
public import WitsBenchmark.V14NewRapidRowsLowerDebit_T

public import WitsBenchmark.V14CP89Proof
public import WitsBenchmark.V14NewRapidRowsLowerTransfer_T

public import WitsBenchmark.V14CP62Bound
public import WitsBenchmark.RW34
public import WitsBenchmark.CP48Direct_T
public import WitsBenchmark.V14CP63Bars
public import WitsBenchmark.V14CP94Depot040
public import WitsBenchmark.FareSweep
public import WitsBenchmark.WarmReplayGeoTables
public import WitsBenchmark.V14CP98Proof014_T
public import WitsBenchmark.V14CP93RowTwo


/- Source module: V14NewRapidRowsLowerTally69 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack RowsReservePack
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false



private def run60x0 : List Strip :=
   [⟨⟨4,61,3350,2206,40,4000⟩, 5, 158,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨6,61,3280,2194,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,61,3200,2156,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨10,61,3130,2141,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,61,3050,2102,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,61,2950,2086,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨18,61,2840,2045,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,61,2740,2023,40,4000⟩, 23, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨24,61,2640,1999,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨27,61,2540,1972,40,4000⟩, 29, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨30,61,2440,1943,40,4000⟩, 33, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14550⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨34,61,2370,2017,40,4000⟩, 36, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15150⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨37,61,2310,2054,40,4000⟩, 39, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14000⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14825⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨40,61,2260,2107,40,4000⟩, 41, 138,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14250⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨42,61,2230,2147,40,4000⟩, 43, 139,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13600⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 13925⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨44,61,2190,2167,40,4000⟩, 45, 139,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13525⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 13700⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14100⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15000⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨46,61,2160,2204,40,4000⟩, 46, 140,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13775⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14450⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨47,61,2140,2213,40,4000⟩, 47, 140,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13725⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14300⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨48,61,2130,2240,40,4000⟩, 50, 141,
      [⟨lower41_64, Gain.extend lower41_64_ok, 13900⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15225⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨51,61,2080,2282,40,4000⟩, 54, 142,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14175⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨55,61,2020,2414,38,4211⟩, 59, 143,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14050⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨60,61,1950,2535,37,4325⟩, 73, 145,
      [⟨high451, Gain.extend high451_ok, 13775⟩,
      ⟨high451, Gain.extend high451_ok, 14300⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨74,61,1930,3196,34,4706⟩, 92, 151,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨93,61,1930,4002,34,4706⟩, 124, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run60x0_ok : Schedule 6400 35 60 0 4 4 run60x0 := sch_ok (by decide +kernel)

theorem closed60x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 60 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run60x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run60x5 : List Strip :=
   [⟨⟨4,61,3350,2206,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨10,61,3130,2141,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨16,61,2910,2065,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17725⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨22,61,2700,2002,40,4000⟩, 28, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 18600⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨29,61,2470,1946,40,4000⟩, 35, 128,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14775⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15575⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨36,61,2330,2042,40,4000⟩, 41, 128,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14825⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15750⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 18100⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨42,61,2230,2178,39,4103⟩, 46, 130,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14850⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17650⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨47,61,2140,2277,38,4211⟩, 50, 131,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14925⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15800⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17800⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨51,61,2080,2380,37,4325⟩, 54, 133,
      [⟨brief40_64_40, Gain.extend brief40_64_40_ok, 14775⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15475⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 17850⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 22775⟩]⟩,
    ⟨⟨55,61,2020,2481,36,4445⟩, 64, 135,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15200⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 17125⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨65,61,1930,2780,35,4572⟩, 78, 139,
      [⟨high451, Gain.extend high451_ok, 16275⟩,
      ⟨high451, Gain.extend high451_ok, 21775⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨79,61,1930,3408,34,4706⟩, 105, 146,
      [⟨high51, Gain.extend high51_ok, 17075⟩,
      ⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨106,61,1930,4148,31,5162⟩, 133, 162,
      [⟨high50, Gain.extend high50_ok, 15350⟩,
      ⟨high50, Gain.extend high50_ok, 15500⟩,
      ⟨high50, Gain.extend high50_ok, 15850⟩,
      ⟨high50, Gain.extend high50_ok, 16650⟩,
      ⟨high50, Gain.extend high50_ok, 18700⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run60x5_ok : Schedule 8800 35 60 5 33 4 run60x5 := sch_ok (by decide +kernel)

theorem closed60x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 60 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run60x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run61x0 : List Strip :=
   [⟨⟨4,62,3410,2273,40,4000⟩, 5, 158,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨6,62,3330,2234,40,4000⟩, 8, 155,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨9,62,3220,2200,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,62,3110,2164,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,62,3000,2124,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,62,2870,2105,40,4000⟩, 22, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨23,62,2730,2059,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨27,62,2600,2029,40,4000⟩, 30, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨31,62,2470,1995,40,4000⟩, 35, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨36,62,2370,2064,40,4000⟩, 39, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨40,62,2300,2131,40,4000⟩, 43, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨44,62,2230,2192,40,4000⟩, 46, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15525⟩]⟩,
    ⟨⟨47,62,2180,2239,40,4000⟩, 51, 142,
      [⟨lower41_64, Gain.extend lower41_64_ok, 13875⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15075⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,62,2100,2317,40,4000⟩, 58, 143,
      [⟨lower42_69, Gain.extend lower42_69_ok, 13900⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15025⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨59,62,2000,2539,37,4325⟩, 73, 146,
      [⟨high451, Gain.extend high451_ok, 14100⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨74,62,1930,3082,36,4445⟩, 90, 153,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨91,62,1930,3907,33,4849⟩, 122, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run61x0_ok : Schedule 6400 35 61 0 4 4 run61x0 := sch_ok (by decide +kernel)

theorem closed61x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 61 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run61x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run61x5 : List Strip :=
   [⟨⟨4,62,3410,2273,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨11,62,3150,2184,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨19,62,2870,2105,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,62,2600,2029,40,4000⟩, 34, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨35,62,2390,2051,40,4000⟩, 41, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨42,62,2260,2152,40,4000⟩, 47, 131,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 20750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨48,62,2170,2329,38,4211⟩, 51, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨52,62,2100,2382,38,4211⟩, 63, 135,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15150⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 16925⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨64,62,1930,2692,35,4572⟩, 77, 140,
      [⟨high451, Gain.extend high451_ok, 18150⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨78,62,1930,3355,33,4849⟩, 100, 147,
      [⟨high51, Gain.extend high51_ok, 21525⟩,
      ⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨101,62,1930,4103,31,5162⟩, 132, 160,
      [⟨high50, Gain.extend high50_ok, 17225⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run61x5_ok : Schedule 8800 35 61 5 33 4 run61x5 := sch_ok (by decide +kernel)

theorem closed61x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 61 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run61x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run62x0 : List Strip :=
   [⟨⟨4,63,3460,2315,40,4000⟩, 6, 157,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨7,63,3350,2282,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨11,63,3200,2224,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,63,3060,2187,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,63,2920,2145,40,4000⟩, 23, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨24,63,2760,2117,40,4000⟩, 28, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨29,63,2600,2082,40,4000⟩, 34, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,63,2430,2073,40,4000⟩, 40, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨41,63,2320,2166,40,4000⟩, 45, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨46,63,2230,2224,40,4000⟩, 51, 143,
      [⟨lower41_64, Gain.extend lower41_64_ok, 14150⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,63,2140,2344,40,4000⟩, 59, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14300⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨60,63,2020,2573,37,4325⟩, 72, 148,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨73,63,1930,3029,35,4572⟩, 89, 154,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨90,63,1930,3784,34,4706⟩, 121, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run62x0_ok : Schedule 6400 35 62 0 4 4 run62x0 := sch_ok (by decide +kernel)

theorem closed62x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 62 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run62x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run62x5 : List Strip :=
   [⟨⟨4,63,3460,2315,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨12,63,3170,2228,40,4000⟩, 19, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨20,63,2890,2144,40,4000⟩, 27, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨28,63,2630,2085,40,4000⟩, 36, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨37,63,2390,2099,40,4000⟩, 44, 131,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨45,63,2250,2227,40,4000⟩, 50, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨51,63,2150,2350,39,4103⟩, 62, 136,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15950⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 21050⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨63,63,1980,2696,35,4572⟩, 77, 141,
      [⟨high451, Gain.extend high451_ok, 18700⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨78,63,1930,3345,32,5000⟩, 98, 148,
      [⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨99,63,1930,4058,31,5162⟩, 130, 160,
      [⟨high50, Gain.extend high50_ok, 20175⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run62x5_ok : Schedule 8800 35 62 5 33 4 run62x5 := sch_ok (by decide +kernel)

theorem closed62x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 62 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run62x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run63x0 : List Strip :=
   [⟨⟨4,64,3520,2388,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,64,3370,2331,40,4000⟩, 12, 151,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨13,64,3190,2273,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14875⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨18,64,3020,2231,40,4000⟩, 22, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨23,64,2850,2181,40,4000⟩, 28, 139,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨29,64,2660,2142,40,4000⟩, 34, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,64,2480,2114,40,4000⟩, 41, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨42,64,2340,2201,40,4000⟩, 47, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15525⟩]⟩,
    ⟨⟨48,64,2240,2300,40,4000⟩, 56, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14350⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨57,64,2100,2447,40,4000⟩, 71, 148,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨72,64,1930,2976,34,4706⟩, 87, 154,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨88,64,1930,3585,36,4445⟩, 119, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run63x0_ok : Schedule 6400 35 63 0 4 4 run63x0 := sch_ok (by decide +kernel)

theorem closed63x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 63 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run63x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run63x5 : List Strip :=
   [⟨⟨4,64,3520,2388,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨12,64,3220,2270,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨22,64,2880,2183,40,4000⟩, 31, 132,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨32,64,2560,2089,40,4000⟩, 41, 132,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨42,64,2340,2201,40,4000⟩, 49, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,64,2210,2368,39,4103⟩, 61, 137,
      [⟨lower41_64, Gain.extend lower41_64_ok, 16650⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨62,64,2030,2667,36,4445⟩, 76, 142,
      [⟨high451, Gain.extend high451_ok, 19850⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨77,64,1930,3153,35,4572⟩, 97, 149,
      [⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨98,64,1930,3944,33,4849⟩, 129, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run63x5_ok : Schedule 8800 35 63 5 33 4 run63x5 := sch_ok (by decide +kernel)

theorem closed63x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 63 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run63x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run64x0 : List Strip :=
   [⟨⟨4,65,3570,2434,40,4000⟩, 8, 155,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨9,65,3390,2381,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,65,3170,2295,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,65,2970,2249,40,4000⟩, 27, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨28,65,2750,2209,40,4000⟩, 35, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨36,65,2500,2149,40,4000⟩, 43, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨44,65,2340,2247,40,4000⟩, 51, 145,
      [⟨lower41_64, Gain.extend lower41_64_ok, 14750⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,65,2210,2381,40,4000⟩, 63, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14450⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨64,65,2030,2675,37,4325⟩, 85, 152,
      [⟨high451, Gain.extend high451_ok, 14250⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨86,65,1930,3559,33,4849⟩, 117, 163,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run64x0_ok : Schedule 6400 35 64 0 4 4 run64x0 := sch_ok (by decide +kernel)

theorem closed64x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 64 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run64x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run64x5 : List Strip :=
   [⟨⟨4,65,3570,2434,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨11,65,3310,2335,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨21,65,2970,2249,40,4000⟩, 29, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨30,65,2680,2180,40,4000⟩, 39, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨40,65,2410,2182,40,4000⟩, 49, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,65,2240,2345,40,4000⟩, 67, 138,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15250⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 17200⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨68,65,1980,2821,35,4572⟩, 95, 146,
      [⟨high451, Gain.extend high451_ok, 15125⟩,
      ⟨high451, Gain.extend high451_ok, 15850⟩,
      ⟨high451, Gain.extend high451_ok, 17950⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨96,65,1930,3968,31,5162⟩, 127, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run64x5_ok : Schedule 8800 35 64 5 33 4 run64x5 := sch_ok (by decide +kernel)

theorem closed64x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 64 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run64x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run65x0 : List Strip :=
   [⟨⟨4,66,3620,2483,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨10,66,3400,2403,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨16,66,3190,2341,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨22,66,2990,2291,40,4000⟩, 29, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨30,66,2740,2244,40,4000⟩, 38, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨39,66,2480,2213,40,4000⟩, 47, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨48,66,2310,2334,40,4000⟩, 61, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14175⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨62,66,2100,2609,39,4103⟩, 84, 153,
      [⟨high451, Gain.extend high451_ok, 14525⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨85,66,1930,3437,34,4706⟩, 116, 163,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run65x0_ok : Schedule 6400 35 65 0 4 4 run65x0 := sch_ok (by decide +kernel)

theorem closed65x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 65 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run65x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run65x5 : List Strip :=
   [⟨⟨4,66,3620,2483,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨15,66,3230,2365,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,66,2830,2256,40,4000⟩, 39, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨40,66,2450,2206,40,4000⟩, 51, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨52,66,2250,2440,39,4103⟩, 68, 141,
      [⟨lower42_69, Gain.extend lower42_69_ok, 16975⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨69,66,2000,2789,37,4325⟩, 94, 148,
      [⟨high451, Gain.extend high451_ok, 16800⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨95,66,1930,3853,33,4849⟩, 126, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run65x5_ok : Schedule 8800 35 65 5 33 4 run65x5 := sch_ok (by decide +kernel)

theorem closed65x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 65 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run65x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run66x0 : List Strip :=
   [⟨⟨4,67,3670,2533,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨11,67,3420,2455,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,67,3150,2387,40,4000⟩, 27, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨28,67,2860,2319,40,4000⟩, 36, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨37,67,2590,2270,40,4000⟩, 45, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨46,67,2380,2320,40,4000⟩, 60, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14300⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨61,67,2140,2594,39,4103⟩, 82, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨83,67,1930,3238,36,4445⟩, 114, 163,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run66x0_ok : Schedule 6400 35 66 0 4 4 run66x0 := sch_ok (by decide +kernel)

theorem closed66x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 66 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run66x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run66x5 : List Strip :=
   [⟨⟨4,67,3670,2533,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨15,67,3280,2411,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,67,2890,2322,40,4000⟩, 38, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨39,67,2530,2257,40,4000⟩, 50, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨51,67,2300,2409,40,4000⟩, 63, 142,
      [⟨lower42_69, Gain.extend lower42_69_ok, 19950⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨64,67,2100,2749,36,4445⟩, 92, 147,
      [⟨high451, Gain.extend high451_ok, 16550⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨93,67,1930,3870,30,5334⟩, 124, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run66x5_ok : Schedule 8800 35 66 5 33 4 run66x5 := sch_ok (by decide +kernel)

theorem closed66x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 66 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run66x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run67x0 : List Strip :=
   [⟨⟨4,68,3720,2586,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,68,3580,2551,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨16,68,3300,2460,40,4000⟩, 24, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨25,68,3000,2374,40,4000⟩, 34, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,68,2700,2328,40,4000⟩, 44, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨45,68,2430,2315,40,4000⟩, 57, 149,
      [⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨58,68,2220,2534,40,4000⟩, 80, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨81,68,1930,3108,36,4445⟩, 112, 164,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run67x0_ok : Schedule 6400 35 67 0 4 4 run67x0 := sch_ok (by decide +kernel)

theorem closed67x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 67 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run67x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run67x5 : List Strip :=
   [⟨⟨4,68,3720,2586,40,4000⟩, 16, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨17,68,3270,2461,40,4000⟩, 29, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨30,68,2850,2356,40,4000⟩, 44, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨45,68,2430,2315,40,4000⟩, 58, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15950⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 18400⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 22775⟩]⟩,
    ⟨⟨59,68,2210,2561,40,4000⟩, 90, 146,
      [⟨high451, Gain.extend high451_ok, 16075⟩,
      ⟨high451, Gain.extend high451_ok, 20450⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨91,68,1930,3601,34,4706⟩, 122, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run67x5_ok : Schedule 8800 35 67 5 33 4 run67x5 := sch_ok (by decide +kernel)

theorem closed67x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 67 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run67x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run68x0 : List Strip :=
   [⟨⟨4,69,3770,2642,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,69,3490,2560,40,4000⟩, 20, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,69,3180,2455,40,4000⟩, 30, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨31,69,2870,2397,40,4000⟩, 41, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨42,69,2560,2366,40,4000⟩, 52, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨53,69,2330,2463,40,4000⟩, 79, 153,
      [⟨high451, Gain.extend high451_ok, 15025⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨80,69,1960,3115,35,4572⟩, 111, 164,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run68x0_ok : Schedule 6400 35 68 0 4 4 run68x0 := sch_ok (by decide +kernel)

theorem closed68x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 68 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run68x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run68x5 : List Strip :=
   [⟨⟨4,69,3770,2642,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨18,69,3280,2483,40,4000⟩, 31, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨32,69,2840,2392,40,4000⟩, 45, 139,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨46,69,2450,2352,40,4000⟩, 57, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16475⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 22775⟩]⟩,
    ⟨⟨58,69,2260,2595,39,4103⟩, 89, 147,
      [⟨high451, Gain.extend high451_ok, 17000⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨90,69,1930,3514,34,4706⟩, 121, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run68x5_ok : Schedule 8800 35 68 5 33 4 run68x5 := sch_ok (by decide +kernel)

theorem closed68x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 68 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run68x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run69x0 : List Strip :=
   [⟨⟨4,70,3810,2661,40,4000⟩, 13, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨14,70,3470,2588,40,4000⟩, 24, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨25,70,3110,2495,40,4000⟩, 37, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨38,70,2720,2424,40,4000⟩, 51, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨52,70,2380,2462,40,4000⟩, 77, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨78,70,2010,3083,35,4572⟩, 109, 165,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run69x0_ok : Schedule 6400 35 69 0 4 4 run69x0 := sch_ok (by decide +kernel)

theorem closed69x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 69 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run69x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run69x5 : List Strip :=
   [⟨⟨4,70,3810,2661,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 20000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨18,70,3330,2533,40,4000⟩, 33, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨34,70,2840,2451,40,4000⟩, 49, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,70,2420,2443,40,4000⟩, 63, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨64,70,2200,2707,39,4103⟩, 87, 151,
      [⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨88,70,1930,3418,33,4849⟩, 119, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run69x5_ok : Schedule 8800 35 69 5 33 4 run69x5 := sch_ok (by decide +kernel)

theorem closed69x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 69 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run69x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))

/-- Conjunction of the preceding closed branches. Each proof is used directly,
    so the dependency report includes every quoted branch, both spatial ranges. -/
private theorem allClosed69 :
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 60 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 60 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 61 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 61 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 62 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 62 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 63 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 63 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 64 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 64 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 65 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 65 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 66 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 66 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 67 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 67 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 68 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 68 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 69 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 69 8800 35 → 5 ≤ s → s ≤ 33 → False) :=
  ⟨@closed60x0,
   @closed60x5,
   @closed61x0,
   @closed61x5,
   @closed62x0,
   @closed62x5,
   @closed63x0,
   @closed63x5,
   @closed64x0,
   @closed64x5,
   @closed65x0,
   @closed65x5,
   @closed66x0,
   @closed66x5,
   @closed67x0,
   @closed67x5,
   @closed68x0,
   @closed68x5,
   @closed69x0,
   @closed69x5⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
end

/- Source module: V14NewRapidRowsLowerTally47 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack RowsReservePack
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false



private def run44x0 : List Strip :=
   [⟨⟨25,45,1750,1358,40,4000⟩, 32, 143,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14200⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨33,45,1600,1681,34,4706⟩, 38, 136,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14150⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨39,45,1510,1819,33,4849⟩, 42, 131,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨43,45,1460,1936,32,5000⟩, 46, 126,
      [⟨reserve37_45_68, reserve37_45_68_ok, 13450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14050⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15150⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨47,45,1400,1913,34,4706⟩, 49, 119,
      [⟨reserve37_45_68, reserve37_45_68_ok, 13125⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13400⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13900⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14750⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨50,45,1370,2059,32,5000⟩, 51, 117,
      [⟨reserve37_45_68, reserve37_45_68_ok, 13000⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13150⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13400⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13850⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14600⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨52,45,1340,1919,36,4445⟩, 52, 117,
      [⟨reserve37_45_68, reserve37_45_68_ok, 13100⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13425⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13950⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14825⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨53,45,1330,1978,35,4572⟩, 53, 118,
      [⟨reserve37_45_68, reserve37_45_68_ok, 13025⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13175⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13425⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 13825⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14475⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩]⟩,
    ⟨⟨54,45,1320,2002,35,4572⟩, 54, 118,
      [⟨reserve38_44_56, reserve38_44_56_ok, 13500⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 14675⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 15525⟩]⟩,
    ⟨⟨55,45,1310,2022,35,4572⟩, 56, 119,
      [⟨reserve38_44_56, reserve38_44_56_ok, 13125⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 13475⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 14175⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 15525⟩]⟩,
    ⟨⟨57,45,1290,2061,35,4572⟩, 59, 120,
      [⟨reserve39_44_52, reserve39_44_52_ok, 13350⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14150⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15525⟩]⟩,
    ⟨⟨60,45,1260,2076,36,4445⟩, 62, 121,
      [⟨reserve39_44_52, reserve39_44_52_ok, 13150⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13450⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14050⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15275⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15525⟩]⟩,
    ⟨⟨63,45,1240,2235,34,4706⟩, 64, 123,
      [⟨reserve39_44_52, reserve39_44_52_ok, 13275⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13700⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14550⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15525⟩]⟩,
    ⟨⟨65,45,1220,2229,35,4572⟩, 66, 124,
      [⟨reserve39_44_52, reserve39_44_52_ok, 13100⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13150⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13250⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13450⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13825⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14525⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15525⟩]⟩,
    ⟨⟨67,45,1200,2179,37,4325⟩, 67, 125,
      [⟨reserve39_44_52, reserve39_44_52_ok, 13225⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13450⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 13875⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14675⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15525⟩]⟩,
    ⟨⟨68,45,1190,2153,38,4211⟩, 73, 125,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13600⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 14850⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨74,45,1150,2334,37,4325⟩, 88, 129,
      [⟨lower45_44, Gain.extend lower45_44_ok, 13975⟩,
      ⟨lower45_44, Gain.extend lower45_44_ok, 15525⟩]⟩,
    ⟨⟨89,45,1060,2587,39,4103⟩, 112, 138,
      [⟨high983, Gain.extend high983_ok, 14250⟩,
      ⟨high983, Gain.extend high983_ok, 15525⟩]⟩,
    ⟨⟨113,45,1040,2714,39,4103⟩, 136, 154,
      [⟨lower60_44, Gain.extend lower60_44_ok, 15525⟩]⟩,
    ⟨⟨137,45,1040,2714,39,4103⟩, 148, 173,
      [⟨lower70_44, Gain.extend lower70_44_ok, 15525⟩]⟩]

private theorem run44x0_ok : Schedule 6400 37 44 0 4 25 run44x0 := sch_ok (by decide +kernel)

theorem closed44x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 44 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run44x0_ok (first_valid (d:=25) (J:=153) h (by decide +kernel))


private def run44x5 : List Strip :=
   [⟨⟨25,45,1750,1358,40,4000⟩, 31, 145,
      [⟨reserve37_45_68, reserve37_45_68_ok, 17450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨32,45,1610,1696,33,4849⟩, 41, 132,
      [⟨reserve37_45_68, reserve37_45_68_ok, 15100⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16225⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 18475⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨42,45,1470,1913,32,5000⟩, 47, 125,
      [⟨reserve37_45_68, reserve37_45_68_ok, 15100⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16525⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 19575⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨48,45,1390,2017,32,5000⟩, 52, 115,
      [⟨reserve37_44_60, reserve37_44_60_ok, 14300⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14675⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 15375⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16700⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 19275⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨53,45,1330,1978,35,4572⟩, 55, 112,
      [⟨reserve37_44_60, reserve37_44_60_ok, 14250⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14650⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 15350⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16600⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 18875⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨56,45,1300,2041,35,4572⟩, 57, 109,
      [⟨reserve37_44_60, reserve37_44_60_ok, 14075⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14300⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14675⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 15325⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16425⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 18350⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 21825⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨58,45,1280,2078,35,4572⟩, 58, 110,
      [⟨reserve37_44_60, reserve37_44_60_ok, 14175⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14500⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 15075⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16050⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 17675⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 20525⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨59,45,1270,2057,36,4445⟩, 59, 110,
      [⟨reserve37_44_60, reserve37_44_60_ok, 14025⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14100⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14225⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14425⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 14750⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 15300⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 16225⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 17750⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 20300⟩,
      ⟨reserve37_44_60, reserve37_44_60_ok, 22775⟩]⟩,
    ⟨⟨60,45,1260,2076,36,4445⟩, 62, 111,
      [⟨reserve38_44_56, reserve38_44_56_ok, 14200⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 14525⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 15125⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 16200⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 18150⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 21800⟩,
      ⟨reserve38_44_56, reserve38_44_56_ok, 22775⟩]⟩,
    ⟨⟨63,45,1240,2235,34,4706⟩, 67, 113,
      [⟨reserve39_44_52, reserve39_44_52_ok, 14175⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14375⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14775⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15500⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 16850⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 19450⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22775⟩]⟩,
    ⟨⟨68,45,1200,2339,34,4706⟩, 70, 115,
      [⟨reserve39_44_52, reserve39_44_52_ok, 14225⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14450⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14825⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15475⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 16650⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 18775⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22750⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22775⟩]⟩,
    ⟨⟨71,45,1170,2266,37,4325⟩, 72, 117,
      [⟨reserve39_44_52, reserve39_44_52_ok, 14200⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14275⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14425⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14675⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15100⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15800⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 16975⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 19000⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22600⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22775⟩]⟩,
    ⟨⟨73,45,1160,2361,36,4445⟩, 73, 118,
      [⟨reserve39_44_52, reserve39_44_52_ok, 14250⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14375⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14600⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 14975⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 15575⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 16550⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 18225⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 21075⟩,
      ⟨reserve39_44_52, reserve39_44_52_ok, 22775⟩]⟩,
    ⟨⟨74,45,1150,2334,37,4325⟩, 78, 119,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 16075⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 21075⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨79,45,1110,2300,40,4000⟩, 91, 122,
      [⟨lower45_44, Gain.extend lower45_44_ok, 16625⟩,
      ⟨lower45_44, Gain.extend lower45_44_ok, 22775⟩]⟩,
    ⟨⟨92,45,1050,2709,38,4211⟩, 116, 131,
      [⟨high983, Gain.extend high983_ok, 15875⟩,
      ⟨high983, Gain.extend high983_ok, 19125⟩,
      ⟨high983, Gain.extend high983_ok, 22775⟩]⟩,
    ⟨⟨117,45,1040,2714,39,4103⟩, 140, 149,
      [⟨lower60_44, Gain.extend lower60_44_ok, 18775⟩,
      ⟨lower60_44, Gain.extend lower60_44_ok, 22775⟩]⟩,
    ⟨⟨141,45,1040,2714,39,4103⟩, 155, 169,
      [⟨lower70_44, Gain.extend lower70_44_ok, 22775⟩]⟩]

private theorem run44x5_ok : Schedule 8800 37 44 5 33 25 run44x5 := sch_ok (by decide +kernel)

theorem closed44x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 44 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run44x5_ok (first_valid (d:=25) (J:=153) h (by decide +kernel))


private def run45x0 : List Strip :=
   [⟨⟨24,46,1870,1487,39,4103⟩, 28, 148,
      [⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨29,46,1760,1637,36,4445⟩, 35, 140,
      [⟨reserve37_46_68, reserve37_46_68_ok, 14275⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨36,46,1660,1803,35,4572⟩, 41, 132,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13625⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14300⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨42,46,1580,1952,34,4706⟩, 45, 127,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13450⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14000⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15025⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨46,46,1520,2013,34,4706⟩, 48, 123,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13250⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13600⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14200⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15250⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨49,46,1490,2119,33,4849⟩, 50, 118,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13000⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13100⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13275⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13575⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14075⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14925⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨51,46,1460,2147,33,4849⟩, 51, 119,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13150⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13475⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14050⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15000⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨52,46,1450,2209,32,5000⟩, 52, 119,
      [⟨reserve37_46_68, reserve37_46_68_ok, 13025⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13150⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13350⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 13700⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14275⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15225⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15525⟩]⟩,
    ⟨⟨53,46,1440,2271,31,5162⟩, 53, 120,
      [⟨reserve38_46_56, reserve38_46_56_ok, 13125⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13425⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14050⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15350⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15525⟩]⟩,
    ⟨⟨54,46,1430,2251,32,5000⟩, 54, 120,
      [⟨reserve38_46_56, reserve38_46_56_ok, 13050⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13200⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13500⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14100⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15325⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15525⟩]⟩,
    ⟨⟨55,46,1410,2052,37,4325⟩, 55, 120,
      [⟨reserve38_46_56, reserve38_46_56_ok, 13000⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13050⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13150⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13325⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 13675⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14375⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15525⟩]⟩,
    ⟨⟨56,46,1400,2154,35,4572⟩, 58, 121,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13350⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14050⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15525⟩]⟩,
    ⟨⟨59,46,1370,2256,34,4706⟩, 61, 122,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13125⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13325⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13725⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14575⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15525⟩]⟩,
    ⟨⟨62,46,1340,2316,34,4706⟩, 63, 124,
      [⟨reserve39_45_52, reserve39_45_52_ok, 13275⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13675⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14475⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15525⟩]⟩,
    ⟨⟨64,46,1320,2312,35,4572⟩, 65, 125,
      [⟨reserve39_45_52, reserve39_45_52_ok, 13125⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13175⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13275⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13450⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13800⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14475⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15525⟩]⟩,
    ⟨⟨66,46,1300,2265,37,4325⟩, 66, 126,
      [⟨reserve39_45_52, reserve39_45_52_ok, 13250⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13475⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 13925⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14750⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15525⟩]⟩,
    ⟨⟨67,46,1290,2284,37,4325⟩, 70, 126,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 14375⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨71,46,1260,2416,36,4445⟩, 77, 129,
      [⟨lower44_49, Gain.extend lower44_49_ok, 14025⟩,
      ⟨lower44_49, Gain.extend lower44_49_ok, 15525⟩]⟩,
    ⟨⟨78,46,1210,2572,36,4445⟩, 88, 132,
      [⟨lower47_50, Gain.extend lower47_50_ok, 15525⟩]⟩,
    ⟨⟨89,46,1130,2622,40,4000⟩, 113, 139,
      [⟨high983, Gain.extend high983_ok, 14100⟩,
      ⟨high983, Gain.extend high983_ok, 15525⟩]⟩,
    ⟨⟨114,46,1110,2835,38,4211⟩, 136, 156,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15525⟩]⟩,
    ⟨⟨137,46,1110,2835,38,4211⟩, 146, 174,
      [⟨reserve61_49_26, reserve61_49_26_ok, 14475⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 14875⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15525⟩]⟩]

private theorem run45x0_ok : Schedule 6400 37 45 0 4 24 run45x0 := sch_ok (by decide +kernel)

theorem closed45x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 45 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run45x0_ok (first_valid (d:=24) (J:=155) h (by decide +kernel))


private def run45x5 : List Strip :=
   [⟨⟨24,46,1870,1487,39,4103⟩, 36, 138,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14975⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15550⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16725⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19225⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨37,46,1640,1774,36,4445⟩, 45, 127,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14775⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16725⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19100⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨46,46,1520,2092,32,5000⟩, 50, 118,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14675⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15550⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 17075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19775⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨51,46,1460,2228,31,5162⟩, 54, 113,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14150⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14300⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14550⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14925⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15525⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16500⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 18075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 20625⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨55,46,1410,2052,37,4325⟩, 56, 110,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14225⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14800⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15325⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16125⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 17350⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19200⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨57,46,1390,2216,34,4706⟩, 57, 111,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14175⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14850⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15475⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16425⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 17850⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19975⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨58,46,1380,2236,34,4706⟩, 58, 112,
      [⟨reserve37_45_68, reserve37_45_68_ok, 14050⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14100⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14175⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14275⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 14700⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15050⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 15575⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 16325⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 17450⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 19075⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 21425⟩,
      ⟨reserve37_45_68, reserve37_45_68_ok, 22775⟩]⟩,
    ⟨⟨59,46,1370,2256,34,4706⟩, 60, 112,
      [⟨reserve38_46_56, reserve38_46_56_ok, 14225⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14575⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15225⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 16425⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 18675⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 22775⟩]⟩,
    ⟨⟨61,46,1350,2296,34,4706⟩, 61, 113,
      [⟨reserve38_46_56, reserve38_46_56_ok, 14350⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14900⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15875⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 17675⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 21100⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 22775⟩]⟩,
    ⟨⟨62,46,1340,2316,34,4706⟩, 66, 114,
      [⟨reserve39_45_52, reserve39_45_52_ok, 14225⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14475⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14975⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15925⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 17775⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 21550⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 22775⟩]⟩,
    ⟨⟨67,46,1290,2284,37,4325⟩, 69, 117,
      [⟨reserve39_45_52, reserve39_45_52_ok, 14350⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14725⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15375⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 16575⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 18800⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 22775⟩]⟩,
    ⟨⟨70,46,1270,2441,35,4572⟩, 71, 118,
      [⟨reserve39_45_52, reserve39_45_52_ok, 14300⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14525⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14900⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15550⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 16725⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 18800⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 22675⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 22775⟩]⟩,
    ⟨⟨72,46,1250,2391,37,4325⟩, 72, 119,
      [⟨reserve39_45_52, reserve39_45_52_ok, 14350⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 14625⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15100⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 15925⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 17325⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 19825⟩,
      ⟨reserve39_45_52, reserve39_45_52_ok, 22775⟩]⟩,
    ⟨⟨73,46,1240,2365,38,4211⟩, 80, 120,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15150⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 17400⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨81,46,1190,2640,36,4445⟩, 90, 125,
      [⟨lower46_49, Gain.extend lower46_49_ok, 17450⟩,
      ⟨lower46_49, Gain.extend lower46_49_ok, 22775⟩]⟩,
    ⟨⟨91,46,1120,2675,40,4000⟩, 117, 132,
      [⟨high983, Gain.extend high983_ok, 15600⟩,
      ⟨high983, Gain.extend high983_ok, 18125⟩,
      ⟨high983, Gain.extend high983_ok, 22775⟩]⟩,
    ⟨⟨118,46,1110,2835,38,4211⟩, 149, 152,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15325⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 16125⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 18525⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 22775⟩]⟩,
    ⟨⟨150,46,1110,2835,38,4211⟩, 154, 178,
      [⟨reserve64_49_20, reserve64_49_20_ok, 15750⟩,
      ⟨reserve64_49_20, reserve64_49_20_ok, 16000⟩,
      ⟨reserve64_49_20, reserve64_49_20_ok, 16875⟩,
      ⟨reserve64_49_20, reserve64_49_20_ok, 20300⟩,
      ⟨reserve64_49_20, reserve64_49_20_ok, 22775⟩]⟩]

private theorem run45x5_ok : Schedule 8800 37 45 5 33 24 run45x5 := sch_ok (by decide +kernel)

theorem closed45x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 45 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run45x5_ok (first_valid (d:=24) (J:=155) h (by decide +kernel))


private def run46x0 : List Strip :=
   [⟨⟨23,47,1970,1552,39,4103⟩, 32, 143,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13700⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14000⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14625⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨33,47,1790,1763,37,4325⟩, 39, 135,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13675⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14325⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨40,47,1700,1977,35,4572⟩, 44, 128,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13300⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13525⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13950⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14725⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨45,47,1630,2063,35,4572⟩, 47, 125,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13325⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13725⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14450⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨48,47,1590,2115,35,4572⟩, 49, 119,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13075⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13275⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13625⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14225⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15275⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨50,47,1570,2198,34,4706⟩, 50, 120,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13150⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13450⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13975⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14875⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨51,47,1560,2181,35,4572⟩, 51, 120,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13050⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13150⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13325⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13625⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14100⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14925⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨52,47,1550,2242,34,4706⟩, 52, 121,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13175⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13475⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14000⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14850⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨53,47,1530,2168,36,4445⟩, 53, 121,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13100⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13275⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13550⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14025⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14800⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨54,47,1520,2309,33,4849⟩, 54, 122,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13050⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13100⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13150⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13225⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13350⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13550⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13875⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14400⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15275⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨55,47,1510,2370,32,5000⟩, 57, 122,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨58,47,1480,2434,32,5000⟩, 60, 123,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13650⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14425⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨61,47,1440,2236,38,4211⟩, 62, 125,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13900⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14875⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨63,47,1420,2398,35,4572⟩, 64, 126,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13225⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13425⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13800⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14475⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨65,47,1400,2437,35,4572⟩, 65, 127,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13775⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨66,47,1390,2415,36,4445⟩, 71, 127,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13775⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15475⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨72,47,1340,2670,33,4849⟩, 82, 131,
      [⟨lower45_49, Gain.extend lower45_49_ok, 13925⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 15525⟩]⟩,
    ⟨⟨83,47,1250,2729,37,4325⟩, 95, 137,
      [⟨high981, Gain.extend high981_ok, 15525⟩]⟩,
    ⟨⟨96,47,1180,2934,38,4211⟩, 122, 145,
      [⟨high548, Gain.extend high548_ok, 15525⟩]⟩,
    ⟨⟨123,47,1180,2934,38,4211⟩, 145, 164,
      [⟨reserve61_49_26, reserve61_49_26_ok, 14225⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 14650⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15525⟩]⟩]

private theorem run46x0_ok : Schedule 6400 37 46 0 4 23 run46x0 := sch_ok (by decide +kernel)

theorem closed46x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 46 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run46x0_ok (first_valid (d:=23) (J:=156) h (by decide +kernel))


private def run46x5 : List Strip :=
   [⟨⟨23,47,1970,1655,36,4445⟩, 31, 145,
      [⟨reserve37_46_68, reserve37_46_68_ok, 17150⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨32,47,1810,1825,35,4572⟩, 41, 132,
      [⟨reserve37_46_68, reserve37_46_68_ok, 15200⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16525⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 19250⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨42,47,1670,2085,33,4849⟩, 47, 125,
      [⟨reserve37_46_68, reserve37_46_68_ok, 15100⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16475⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 19075⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨48,47,1590,2115,35,4572⟩, 51, 117,
      [⟨reserve37_46_68, reserve37_46_68_ok, 14625⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15425⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16800⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 19200⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨52,47,1550,2281,33,4849⟩, 54, 113,
      [⟨reserve37_46_68, reserve37_46_68_ok, 14200⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14425⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14800⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15400⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16325⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 17850⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 20350⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨55,47,1510,2370,32,5000⟩, 56, 112,
      [⟨reserve37_46_68, reserve37_46_68_ok, 14075⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14175⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14300⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14525⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14850⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15350⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16125⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 17325⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 19200⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22150⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨57,47,1490,2453,31,5162⟩, 57, 113,
      [⟨reserve37_46_68, reserve37_46_68_ok, 14150⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14300⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14525⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 14850⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 15350⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 16100⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 17275⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 19050⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 21775⟩,
      ⟨reserve37_46_68, reserve37_46_68_ok, 22775⟩]⟩,
    ⟨⟨58,47,1480,2434,32,5000⟩, 60, 113,
      [⟨reserve38_46_56, reserve38_46_56_ok, 14075⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14100⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14175⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14300⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14525⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 14950⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 15700⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 17150⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 19950⟩,
      ⟨reserve38_46_56, reserve38_46_56_ok, 22775⟩]⟩,
    ⟨⟨61,47,1440,2236,38,4211⟩, 65, 115,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14200⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14700⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 18075⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 21600⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨66,47,1390,2415,36,4445⟩, 68, 118,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14350⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14650⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15175⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16050⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 17575⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 20275⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨69,47,1370,2738,30,5334⟩, 70, 119,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14350⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14525⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14800⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16000⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 17250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 19375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨71,47,1350,2693,32,5000⟩, 71, 121,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14600⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14925⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15450⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16325⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 17775⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 20150⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨72,47,1340,2670,33,4849⟩, 76, 121,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 16600⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨77,47,1300,2736,34,4706⟩, 89, 124,
      [⟨lower45_49, Gain.extend lower45_49_ok, 15250⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 17425⟩,
      ⟨lower45_49, Gain.extend lower45_49_ok, 22775⟩]⟩,
    ⟨⟨90,47,1200,2781,39,4103⟩, 117, 133,
      [⟨high983, Gain.extend high983_ok, 15575⟩,
      ⟨high983, Gain.extend high983_ok, 18075⟩,
      ⟨high983, Gain.extend high983_ok, 22775⟩]⟩,
    ⟨⟨118,47,1180,2934,38,4211⟩, 148, 153,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15975⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 18875⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 22775⟩]⟩,
    ⟨⟨149,47,1180,2934,38,4211⟩, 153, 178,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15750⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15950⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 16500⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 18100⟩,
      ⟨high640, Gain.extend high640_ok, 22775⟩]⟩]

private theorem run46x5_ok : Schedule 8800 37 46 5 33 23 run46x5 := sch_ok (by decide +kernel)

theorem closed46x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 46 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run46x5_ok (first_valid (d:=23) (J:=156) h (by decide +kernel))


private def run47x0 : List Strip :=
   [⟨⟨22,48,2030,1522,40,4000⟩, 32, 143,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13850⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14500⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨33,48,1870,1843,37,4325⟩, 40, 133,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13475⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13800⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14450⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨41,48,1770,2047,36,4445⟩, 45, 127,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13325⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13650⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14250⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15375⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨46,48,1700,2133,36,4445⟩, 48, 123,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13275⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13675⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14400⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨49,48,1670,2239,35,4572⟩, 50, 121,
      [⟨reserve37_47_68, reserve37_47_68_ok, 13100⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13275⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 13600⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14150⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15100⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15525⟩]⟩,
    ⟨⟨51,48,1640,2230,36,4445⟩, 52, 122,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13200⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13500⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14000⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14850⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨53,48,1620,2350,34,4706⟩, 53, 123,
      [⟨reserve38_51_68, reserve38_51_68_ok, 13300⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 13700⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14375⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15525⟩]⟩,
    ⟨⟨54,48,1610,2334,35,4572⟩, 57, 123,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13400⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14125⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨58,48,1560,2207,40,4000⟩, 60, 125,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13425⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14050⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15300⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨61,48,1530,2505,34,4706⟩, 63, 126,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13200⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13350⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13625⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14150⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15150⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨64,48,1500,2646,32,5000⟩, 65, 128,
      [⟨reserve39_47_56, reserve39_47_56_ok, 13275⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13450⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 13775⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14375⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15525⟩]⟩,
    ⟨⟨66,48,1480,2687,32,5000⟩, 73, 129,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13250⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13375⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13700⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 14525⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨74,48,1400,2678,36,4445⟩, 88, 133,
      [⟨lower46_49, Gain.extend lower46_49_ok, 13975⟩,
      ⟨lower46_49, Gain.extend lower46_49_ok, 15525⟩]⟩,
    ⟨⟨89,48,1280,2865,39,4103⟩, 112, 142,
      [⟨lower50_50, Gain.extend lower50_50_ok, 13825⟩,
      ⟨lower50_50, Gain.extend lower50_50_ok, 14475⟩,
      ⟨high982, Gain.extend high982_ok, 15525⟩]⟩,
    ⟨⟨113,48,1250,3025,38,4211⟩, 143, 158,
      [⟨reserve61_49_26, reserve61_49_26_ok, 14525⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15525⟩]⟩]

private theorem run47x0_ok : Schedule 6400 37 47 0 4 22 run47x0 := sch_ok (by decide +kernel)

theorem closed47x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 47 6400 37)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run47x0_ok (first_valid (d:=22) (J:=157) h (by decide +kernel))


private def run47x5 : List Strip :=
   [⟨⟨22,48,2030,1522,40,4000⟩, 34, 141,
      [⟨reserve37_47_68, reserve37_47_68_ok, 15700⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 17825⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨35,48,1850,1966,35,4572⟩, 44, 128,
      [⟨reserve37_47_68, reserve37_47_68_ok, 14675⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15150⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 16025⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 17725⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 21175⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨45,48,1720,2238,33,4849⟩, 50, 118,
      [⟨reserve37_47_68, reserve37_47_68_ok, 14300⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14525⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14925⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15600⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 16775⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 18875⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨51,48,1640,2230,36,4445⟩, 53, 114,
      [⟨reserve37_47_68, reserve37_47_68_ok, 14350⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14825⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15575⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 16825⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 18950⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22650⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨54,48,1610,2450,32,5000⟩, 55, 113,
      [⟨reserve37_47_68, reserve37_47_68_ok, 14175⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14375⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14700⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15200⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 16000⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 17275⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 19350⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨56,48,1590,2455,33,4849⟩, 56, 114,
      [⟨reserve37_47_68, reserve37_47_68_ok, 14225⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14450⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 14800⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 15350⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 16225⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 17600⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 19775⟩,
      ⟨reserve37_47_68, reserve37_47_68_ok, 22775⟩]⟩,
    ⟨⟨57,48,1580,2554,31,5162⟩, 57, 115,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14375⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14800⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15475⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16525⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 18175⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 21125⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨58,48,1570,2537,32,5000⟩, 58, 115,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14200⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14350⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14575⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14925⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15425⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16225⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 17450⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 19475⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨59,48,1550,2463,34,4706⟩, 59, 116,
      [⟨reserve38_51_68, reserve38_51_68_ok, 14150⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14175⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14200⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14225⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14275⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14350⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14475⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14650⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 14925⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15325⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 15925⟩,
      ⟨reserve38_51_68, reserve38_51_68_ok, 16800⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 18175⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 20550⟩,
      ⟨reserve38_52_60, reserve38_52_60_ok, 22775⟩]⟩,
    ⟨⟨60,48,1540,2563,32,5000⟩, 64, 116,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14525⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15275⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16725⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 19575⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨65,48,1490,2707,31,5162⟩, 68, 119,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14300⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14825⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15400⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16425⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 18250⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 21675⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22775⟩]⟩,
    ⟨⟨69,48,1450,2787,31,5162⟩, 70, 121,
      [⟨reserve39_47_56, reserve39_47_56_ok, 14500⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 14900⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 15600⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 16775⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 18850⟩,
      ⟨reserve39_47_56, reserve39_47_56_ok, 22625⟩,
      ⟨lower42_59, Gain.extend lower42_59_ok, 22775⟩]⟩,
    ⟨⟨71,48,1430,2786,32,5000⟩, 81, 122,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 14550⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15175⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 16725⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 20800⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨82,48,1340,3025,32,5000⟩, 99, 129,
      [⟨lower47_50, Gain.extend lower47_50_ok, 15525⟩,
      ⟨lower47_50, Gain.extend lower47_50_ok, 18025⟩,
      ⟨lower47_50, Gain.extend lower47_50_ok, 22775⟩]⟩,
    ⟨⟨100,48,1250,3025,38,4211⟩, 129, 141,
      [⟨high548, Gain.extend high548_ok, 16175⟩,
      ⟨high548, Gain.extend high548_ok, 20325⟩,
      ⟨high548, Gain.extend high548_ok, 22775⟩]⟩,
    ⟨⟨130,48,1250,3025,38,4211⟩, 152, 164,
      [⟨reserve61_49_26, reserve61_49_26_ok, 15350⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15425⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 15650⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 16275⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 18175⟩,
      ⟨reserve61_49_26, reserve61_49_26_ok, 22775⟩]⟩]

private theorem run47x5_ok : Schedule 8800 37 47 5 33 22 run47x5 := sch_ok (by decide +kernel)

theorem closed47x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 47 8800 37)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run47x5_ok (first_valid (d:=22) (J:=157) h (by decide +kernel))

/-- Conjunction of the preceding closed branches. Each proof is used directly,
    so the axiom report includes every quoted branch, both spatial ranges. -/
private theorem allClosed47 :
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 44 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 44 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 45 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 45 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 46 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 46 8800 37 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 47 6400 37 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 47 8800 37 → 5 ≤ s → s ≤ 33 → False) :=
  ⟨@closed44x0,
   @closed44x5,
   @closed45x0,
   @closed45x5,
   @closed46x0,
   @closed46x5,
   @closed47x0,
   @closed47x5⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
end

/- Source module: V14NewRapidRowsLowerCarry42_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsDebit
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

theorem fortytwo_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.42 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := thirtyfive_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  have hl := Polish.jump40 ht hp hk hi ho hc he hd hr hq
  have hD := distance42 hc hd hq hr hl
  have hg : ((40:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hl,hc.gap]
  let s := ⌊4*(a-10)⌋₊
  have hs : a ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(a-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 34 := by
    have h := hs.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 34 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ a < 20 := iff_of_true (by omega) he
  have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [he])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi hs.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) hs hc' h₆ hm hq' hu hc hh
    (next:=false) (by simp)
  have hb := hh.vCell
  unfold floorV at hb
  have hkl : 35 ≤ k := by
    have h : (34:ℝ) < k := by linarith only [hcut,hb.2]
    have h' : 34 < k := by exact_mod_cast h
    omega
  have hku : k < 42 := by
    exact_mod_cast (show (k:ℝ) < 42 by linarith only [hr,hb.1])
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
    rcases show k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
    · exact closed35x0 hp h (by omega) (by omega)
    · exact closed36x0 hp h (by omega) (by omega)
    · exact closed37x0 hp h (by omega) (by omega)
    · exact closed38x0 hp h (by omega) (by omega)
    · exact closed39x0 hp h (by omega) (by omega)
    · exact closed40x0 hp h (by omega) (by omega)
    exact closed41x0 hp h (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
  rcases show k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed35x5 hp h h₅ (by omega)
  · exact closed36x5 hp h h₅ (by omega)
  · exact closed37x5 hp h h₅ (by omega)
  · exact closed38x5 hp h h₅ (by omega)
  · exact closed39x5 hp h h₅ (by omega)
  · exact closed40x5 hp h h₅ (by omega)
  exact closed41x5 hp h h₅ (by omega)

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def residual42 (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.42:ℝ) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
end

/- Source module: V14CP89Risk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}

theorem jump40 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.44)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.0 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((44:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 44 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have hbase := Polish.jump39 ht hp hk hi ho hc he hd hr hq
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo] at hbase ⊢
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 114) with h|h114
    · have hm := H leaf109 h109
          (by unfold node at h109;push_cast at h109 ⊢;linarith only [hbase,h109])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H leaf114 h114
          (by unfold node at h114;push_cast at h114 ⊢;linarith only [hbase,h114])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo] at hbase ⊢
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 121) with h|h121
  · have hm := H leaf120 h120
        (by unfold node at h120;push_cast at h120 ⊢;linarith only [hbase,h120])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 123) with h|h123
  · have hm := H leaf121 h121
        (by unfold node at h121;push_cast at h121 ⊢;linarith only [hbase,h121])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H leaf123 h123
        (by unfold node at h123;push_cast at h123 ⊢;linarith only [hbase,h123])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 127) with h|h127
  · have hm := H leaf125 h125
        (by unfold node at h125;push_cast at h125 ⊢;linarith only [hbase,h125])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 129) with h|h129
  · have hm := H leaf127 h127
        (by unfold node at h127;push_cast at h127 ⊢;linarith only [hbase,h127])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 132) with h|h132
  · have hm := H leaf129 h129
        (by unfold node at h129;push_cast at h129 ⊢;linarith only [hbase,h129])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 135) with h|h135
  · have hm := H leaf132 h132
        (by unfold node at h132;push_cast at h132 ⊢;linarith only [hbase,h132])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 138) with h|h138
  · have hm := H leaf135 h135
        (by unfold node at h135;push_cast at h135 ⊢;linarith only [hbase,h135])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 142) with h|h142
  · have hm := H leaf138 h138
        (by unfold node at h138;push_cast at h138 ⊢;linarith only [hbase,h138])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H leaf142 h142
        (by unfold node at h142;push_cast at h142 ⊢;linarith only [hbase,h142])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 151) with h|h151
  · have hm := H leaf146 h146
        (by unfold node at h146;push_cast at h146 ⊢;linarith only [hbase,h146])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 154) with h|h154
  · have hm := H leaf151 h151
        (by unfold node at h151;push_cast at h151 ⊢;linarith only [hbase,h151])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.85 ≤ q := by norm_num [node] at h154;linarith only [h154]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.92 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.92+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.85 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
end
end

/- Source module: V14NewRapidRowsLowerCarry44_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.Wide
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

theorem fortyfour_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.44 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := fortytwo_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  have hl := Polish.Plus.jump40 ht hp hk hi ho hc he hd hr hq
  have hD := distance44 hc hd hq hr hl
  have hg : ((40:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hl,hc.gap]
  let s := ⌊4*(a-10)⌋₊
  have hs : a ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(a-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 34 := by
    have h := hs.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 34 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ a < 20 := iff_of_true (by omega) he
  have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [he])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi hs.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) hs hc' h₆ hm hq' hu hc hh
    (next:=false) (by simp)
  have hb := hh.vCell
  unfold floorV at hb
  have hkl : 42 ≤ k := by
    have h : (41:ℝ) < k := by linarith only [hcut,hb.2]
    have h' : 41 < k := by exact_mod_cast h
    omega
  have hku : k < 44 := by
    exact_mod_cast (show (k:ℝ) < 44 by linarith only [hr,hb.1])
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
    rcases show k=42 ∨ k=43 by omega with h'|h' <;> subst k
    · exact closed42x0 hp h (by omega) (by omega)
    exact closed43x0 hp h (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
  rcases show k=42 ∨ k=43 by omega with h'|h' <;> subst k
  · exact closed42x5 hp h h₅ (by omega)
  exact closed43x5 hp h h₅ (by omega)

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def residual44 (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.44:ℝ) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
end

/- Source module: V14CP91Grid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}

theorem climb51j109 : Course 4110 51 3700 109 540 335 8842 3216 [4231, 4241] := by decide +kernel
theorem climb51j120 : Course 4110 51 3700 120 665 344 10553 3950 [4257, 4323, 4352, 4364, 4366] := by decide +kernel
theorem climb51j133 : Course 4110 51 3700 133 740 337 13012 5003 [4300, 4386, 4422, 4437, 4441] := by decide +kernel
theorem climb51j148 : Course 4110 51 3700 148 810 330 16592 6537 [4354, 4465, 4511] := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
end
end

/- Source module: V14CP91Risk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}

theorem level51 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.51)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    3.700 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((51:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 51 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H climb51j109 h109 (by push_cast;linarith only [hd])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 133) with h|h133
  · have hm := H climb51j120 h120 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H climb51j133 h133 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 162) with h|h162
  · have hm := H climb51j148 h148 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 4.050 ≤ q := by norm_num [node] at h162;linarith only [h162]
  by_contra! hu
  by_cases ht' : q ≤ 4.41
  · have h₂ : u-(a+q) ≤ 0.460 := by linarith only [hu,hq₀]
    have h₃ : 0 ≤ 0.460+(u-(a+q)) := by linarith only [hd,ht']
    have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 4.050 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
  have hq₁ := (not_le.mp ht').le
  have h₂ : u-(a+q) ≤ 0.45 := by linarith only [hu,hq₁]
  have h₃ : 0 ≤ 0.45+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 4.41 by norm_num) hq₁ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
end
end

/- Source module: V14NewRapidRowsLowerCarry70_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsReserve
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

private theorem band44x0 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 6400 37) (hkl : 44 ≤ k) (hku : k < 51)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False := by
  rcases show k=44 ∨ k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 ∨ k=50 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed44x0 hp h hs hS
  · exact closed45x0 hp h hs hS
  · exact closed46x0 hp h hs hS
  · exact closed47x0 hp h hs hS
  · exact closed48x0 hp h hs hS
  · exact closed49x0 hp h hs hS
  · exact closed50x0 hp h hs hS

private theorem band51x0 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 6400 35) (hkl : 51 ≤ k) (hku : k < 70)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False := by
  rcases show k=51 ∨ k=52 ∨ k=53 ∨ k=54 ∨ k=55 ∨ k=56 ∨ k=57 ∨ k=58 ∨ k=59 ∨ k=60 ∨ k=61 ∨ k=62 ∨ k=63 ∨ k=64 ∨ k=65 ∨ k=66 ∨ k=67 ∨ k=68 ∨ k=69 by omega with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed51x0 hp h hs hS
  · exact closed52x0 hp h hs hS
  · exact closed53x0 hp h hs hS
  · exact closed54x0 hp h hs hS
  · exact closed55x0 hp h hs hS
  · exact closed56x0 hp h hs hS
  · exact closed57x0 hp h hs hS
  · exact closed58x0 hp h hs hS
  · exact closed59x0 hp h hs hS
  · exact closed60x0 hp h hs hS
  · exact closed61x0 hp h hs hS
  · exact closed62x0 hp h hs hS
  · exact closed63x0 hp h hs hS
  · exact closed64x0 hp h hs hS
  · exact closed65x0 hp h hs hS
  · exact closed66x0 hp h hs hS
  · exact closed67x0 hp h hs hS
  · exact closed68x0 hp h hs hS
  · exact closed69x0 hp h hs hS

private theorem band44x5 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 8800 37) (hkl : 44 ≤ k) (hku : k < 51)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False := by
  rcases show k=44 ∨ k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 ∨ k=50 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed44x5 hp h hs hS
  · exact closed45x5 hp h hs hS
  · exact closed46x5 hp h hs hS
  · exact closed47x5 hp h hs hS
  · exact closed48x5 hp h hs hS
  · exact closed49x5 hp h hs hS
  · exact closed50x5 hp h hs hS

private theorem band51x5 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 8800 35) (hkl : 51 ≤ k) (hku : k < 70)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False := by
  rcases show k=51 ∨ k=52 ∨ k=53 ∨ k=54 ∨ k=55 ∨ k=56 ∨ k=57 ∨ k=58 ∨ k=59 ∨ k=60 ∨ k=61 ∨ k=62 ∨ k=63 ∨ k=64 ∨ k=65 ∨ k=66 ∨ k=67 ∨ k=68 ∨ k=69 by omega with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed51x5 hp h hs hS
  · exact closed52x5 hp h hs hS
  · exact closed53x5 hp h hs hS
  · exact closed54x5 hp h hs hS
  · exact closed55x5 hp h hs hS
  · exact closed56x5 hp h hs hS
  · exact closed57x5 hp h hs hS
  · exact closed58x5 hp h hs hS
  · exact closed59x5 hp h hs hS
  · exact closed60x5 hp h hs hS
  · exact closed61x5 hp h hs hS
  · exact closed62x5 hp h hs hS
  · exact closed63x5 hp h hs hS
  · exact closed64x5 hp h hs hS
  · exact closed65x5 hp h hs hS
  · exact closed66x5 hp h hs hS
  · exact closed67x5 hp h hs hS
  · exact closed68x5 hp h hs hS
  · exact closed69x5 hp h hs hS

theorem seventy_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hgap : 3.5 ≤ u-leftSignal T (a+q))
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.70 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := fortyfour_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  let s := ⌊4*(a-10)⌋₊
  have hs : a ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(a-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 34 := by
    have h := hs.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 34 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ a < 20 := iff_of_true (by omega) he
  have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [he])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi hs.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) hs hc' h₆ hm hq' hu hc hh
    (next:=false) (by simp)
  have hb := hh.vCell
  unfold floorV at hb
  have hkl : 44 ≤ k := by
    have h : (43:ℝ) < k := by linarith only [hcut,hb.2]
    have h' : 43 < k := by exact_mod_cast h
    omega
  have hku : k < 70 := by
    exact_mod_cast (show (k:ℝ) < 70 by linarith only [hr,hb.1])
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hsmall (h : k < 51) : 3.700 < u-a-Saving.Near.rate q*q := by
    have h₀ : (k:ℝ) ≤ 50 := by exact_mod_cast (show k ≤ 50 by omega)
    exact Polish.Plus.level51 ht hp hk hi ho hc he hd (by linarith only [hb.2,h₀]) hq
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    by_cases hx51 : k < 51
    · have hg : ((37:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
        norm_num
        linarith only [hsmall hx51,hc.gap]
      have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
      exact band44x0 hp h hkl hx51 (by omega) (by omega)
    have hg : ((35:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
      norm_num
      linarith only [hgap]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
    exact band51x0 hp h (by omega) hku (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  by_cases hx51 : k < 51
  · have hg : ((37:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
      norm_num
      linarith only [hsmall hx51,hc.gap]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
    exact band44x5 hp h hkl hx51 h₅ (by omega)
  have hg : ((35:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hgap]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
  exact band51x5 hp h (by omega) hku h₅ (by omega)

/-- The original atlas predicate is impossible at any site of a located fit. -/
theorem no_atlas_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) :
    ¬Rows60.AtlasExpensive T (R (p.fit T)) t a := by
  intro h
  obtain ⟨ha,hi,L,q,hq,hq',hg,hn,hf,ho,hQ,u,hc,hv,_,hd,hj,_⟩ :=
    (Bound68.residual_by_e5 ht hp hk hl).mp h
  exact not_lt_of_ge (seventy_of_marks ht hp hk hi ho hc ha.2 (hl.vertex a hi.center)
    hv.1 hd hj hQ (hq'.trans_le hg)) hv.2


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
end

/- Source module: CP66Blocks_T -/
@[expose] public section

section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Continuation
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {x a b q ℓ r c : ℝ}

/-- One analytic extension at each point, including both one-sided traces.
    At the right endpoint the arc takes the left trace by definition. -/
def AnalyticPiece (T : ℝ → ℝ) (ℓ a q : ℝ) :=
  ∀ y ∈ Icc ℓ (a+q), ∃ F : ℝ → ℝ, AnalyticAt ℝ F y ∧
    deriv F y ∈ Ioo (0:ℝ) 0.57 ∧ F y = arc T a q y ∧
    F =ᶠ[𝓝[Icc ℓ (a+q)] y] arc T a q

def Outgoing (T : ℝ → ℝ) (a q : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) q, 0 ≤ arc T a q (a+z)-a ∧
    arc T a q (a+z)-a ≤ 0.20*z ∧ arc T a q (a+z)-a < 0.90

theorem later_charts (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    AnalyticPiece T ℓ a q ∧ Outgoing T a q := by
  have hq : 0 < q := by linarith only [hs.advance.1]
  obtain ⟨hc,he,ho⟩ := entered_arc ht hk hi hs.reached
  constructor
  · intro y hy
    rcases le_or_gt y a with hlow|hhigh
    · obtain ⟨heq,han,hder⟩ := incoming_branch ht hk hi (show y ∈ Icc ℓ a from ⟨hy.1,hlow⟩)
      have hm : arc T a q y ∈ basin (R (p.fit T)) a := by
        rw [arc_left hq hlow]
        rcases hy.1.eq_or_lt with hy'|hy'
        · subst y
          obtain ⟨_,hd⟩ := hi.profile
          exact hd.2.1
        obtain ⟨_,hd⟩ := hi.profile
        apply (hd.2.2.2.2.2.2.1 y ⟨hy',hlow⟩).2
        rw [← arc_left (T:=T) hq hlow]
        exact ho y hy
      have hb : IsOpen (basin (R (p.fit T)) a) :=
        (isOpen_lt (actual ht).diff.continuous continuous_const).connectedComponentIn
      have hh : ∀ᶠ u in 𝓝[Icc ℓ (a+q)] y, arc T a q u ∈ basin (R (p.fit T)) a :=
        (hc y hy) (hb.mem_nhds hm)
      refine ⟨inverseBranch (R (p.fit T)) a,han,
        ⟨hder.1,hder.2.trans_le ((limits a).2.2.1.trans (by norm_num))⟩,
        heq.trans (arc_left hq hlow).symm,?_⟩
      filter_upwards [hh,self_mem_nhdsWithin] with u hu hu'
      exact (physical_branch ht hu (ho u hu')).1
    have hsub (v : ℝ) (hv : a ≤ v) (hu : v ≤ a+q) : v-a ∈ Icc 0 q :=
      ⟨sub_nonneg.mpr hv,by linarith only [hu]⟩
    have hz := hs.reached.regular _ (hsub _ hhigh.le hy.2)
    rw [←arc_right,show a+(y-a)=y by ring] at hz
    obtain ⟨F,hF,h0,h1,h2,h3⟩ := hz
    rw [show a+(y-a)=y by ring] at hF h0 h1 h2 h3
    refine ⟨F,hF,⟨h1,h2⟩,h0,?_⟩
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (eventually_gt_nhds hhigh).filter_mono nhdsWithin_le_nhds] with v hv hv' hv''
    have h := hsub _ hv''.le hv'.2
    have hz' := hs.reached.slab _ h
    rw [←arc_right,show a+(v-a)=v by ring] at hz'
    exact hv h _ (ho _ hv') hz'.2.2.1
  intro z hz
  rw [arc_right]
  have h := hs.reached.slab z hz
  exact ⟨h.2.1,h.2.2.2.1,h.2.2.1⟩

theorem last_choice (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04) (y : ℝ) :
    Last 0.04 (R (p.fit T)) y (T y) := by
  obtain ⟨s,hs,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical hs).2,← hk]
  exact p.signal_last s y

theorem first_charts (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hj : Junction (R (p.fit T)) x a ℓ) (hr : Regular (R (p.fit T)) a ℓ r)
    (he : Geo.Exterior (R (p.fit T)) T a b r) :
    AnalyticPiece T ℓ a (r-a) ∧ Outgoing T a (r-a) := by
  let G := inverseBranch (R (p.fit T)) a
  have hadd : a+(r-a)=r := by ring
  have hg : EqOn G (arc T a (r-a)) (Icc ℓ r) := by
    intro y hy
    unfold arc
    rw [hadd]
    rcases hy.2.eq_or_lt with h|h
    · subst y
      rw [if_pos rfl]
      exact he.left
    rw [if_neg h.ne]
    have ho := (last_choice ht hk y).1
    rcases le_or_gt a y with ha|ha
    · exact (physical_branch ht ((he.preceding y ⟨ha,h⟩).2 _ ho) ho).1
    rcases hy.1.eq_or_lt with hl|hl
    · subst y
      obtain ⟨u,_,w,hw,huw,hall⟩ := hj.count
      have hw' := (hall w).mpr (Or.inr rfl)
      have hu := (last_choice ht hk ℓ).2 w hw'
      rcases (hall _).mp ho with h'|h'
      · linarith only [huw,hu,h']
      exact (physical_branch ht hw hw').1.trans h'.symm
    have hn : ¬Tie (R (p.fit T)) y := fun h' =>
      hl.ne ((hj.unique _ ⟨hj.cut.1.trans hl.le,ha.le⟩).mp h').symm
    have hc := (hj.higher _ ⟨hl.le,ha.le⟩).1
    rcases lt_trichotomy (G y) (T y) with hu|hu|hu
    · exact (hn ⟨_,_,hu,hc,ho⟩).elim
    · exact hu
    exact (hn ⟨_,_,hu,ho,hc⟩).elim
  constructor
  · intro y hy
    rw [hadd] at hy
    have hv := hr y hy
    refine ⟨G,hv.1,⟨hv.2.2.2.1,hv.2.2.2.2.trans (by norm_num)⟩,hg hy,?_⟩
    rw [hadd]
    filter_upwards [self_mem_nhdsWithin] with v hv'
    exact hg hv'
  intro z hz
  have hy : a+z ∈ Icc a r := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hy' : a+z ∈ Icc ℓ r := ⟨hj.cut.2.trans hy.1,hy.2⟩
  rw [←hg hy']
  have hl : G a ≤ G (a+z) := he.strict.monotoneOn (left_mem_Icc.mpr (hy.1.trans hy.2)) hy hy.1
  have hf : G a = a := he.fixed
  have hc : ContinuousOn G (Icc ℓ r) :=
    fun _ hv => (hr _ hv).1.continuousAt.continuousWithinAt
  have hu := secant_le (t:=0.042) hc (fun v hv =>
    ⟨(hr _ (Ioo_subset_Icc_self hv)).1.differentiableAt.hasDerivAt,
      (hr _ (Ioo_subset_Icc_self hv)).2.2.2.2⟩) hj.cut.2 hy.2 hy.1
  have hb : |G (a+z)-a| < 0.175 := (hr _ hy').2.1
  exact ⟨by linarith only [hl,hf],by linarith only [hu,hf,hz.1],
    (abs_lt.mp hb).2.trans (by norm_num)⟩


theorem trace_pair (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hh : ExactlyTwo (R (p.fit T)) a b r) :
    ∀ v, Opt 0.04 (R (p.fit T)) r v ↔ v = leftSignal T r ∨ v = T r := by
  obtain ⟨u,_,w,_,huw,h⟩ := hh
  have hlast := last_choice ht hk r
  have hfirst := least_trace (T:=T) (show (0:ℝ) < 0.04 by norm_num)
    (actual ht).diff.continuous (fun z => (last_choice ht hk z).1) r
  have hr : T r = w := by
    rcases (h _).mp hlast.1 with hh|hh
    · exact (not_lt_of_ge (hlast.2 _ ((h _).mpr (Or.inr rfl))) (hh ▸ huw)).elim
    exact hh
  have hl : leftSignal T r = u := by
    rcases (h _).mp hfirst.1 with hh|hh
    · exact hh
    have hb := hfirst.2 _ ((h _).mpr (Or.inl rfl))
    rw [hh] at hb
    exact (not_lt_of_ge hb huw).elim
  intro v
  rw [hr,hl]
  exact h v

def IncomingTable (T f : ℝ → ℝ) (ℓ a : ℝ) : Prop :=
  IncomingData T f ℓ a ∧
  (a ≤ 20 → a-ℓ ∈ Icc (1.9:ℝ) 4.78) ∧
  (20 < a → a < 25 → a-ℓ ∈ Icc (1.9:ℝ) 5.1) ∧
  (25 ≤ a → a ≤ 26 → a-ℓ ∈ Icc (2.5:ℝ) 5.1) ∧
  (26 < a → a ≤ 34 → a-ℓ ∈ Icc (2.5:ℝ) 5.65) ∧
  (34 < a → a ≤ 41 → a-ℓ ∈ Icc (2.5:ℝ) 6.1) ∧
  a - T ℓ ∈ Ioo (0:ℝ) 0.46 ∧
  ∀ y ∈ Icc ℓ a, inverseBranch f a y = T y ∧ AnalyticAt ℝ (inverseBranch f a) y ∧
    deriv (inverseBranch f a) y ∈ Ioo (0:ℝ) 0.093 ∧
    (20 ≤ a → deriv (inverseBranch f a) y < 0.074)

theorem incoming_table (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) :
    IncomingTable T (R (p.fit T)) ℓ a := by
  have hd := hi.length
  unfold minLength maxLength at hd
  refine ⟨hi,?_,?_,?_,?_,?_,hi.offset,?_⟩
  · intro h
    simpa only [if_pos h,if_pos (show a<25 by linarith)] using hd
  · intro h g
    simpa only [if_neg (not_le.mpr h),if_pos g,if_pos (show a≤26 by linarith)] using hd
  · intro h g
    simpa only [if_neg (not_lt.mpr h),if_neg (show ¬a≤20 by linarith),if_pos g] using hd
  · intro h g
    simpa only [if_neg (show ¬a<25 by linarith),if_neg (show ¬a≤20 by linarith),
      if_neg (not_le.mpr h),if_pos g] using hd
  · intro h _
    simpa only [if_neg (show ¬a<25 by linarith),if_neg (show ¬a≤20 by linarith),
      if_neg (show ¬a≤26 by linarith),if_neg (not_le.mpr h)] using hd
  intro y hy
  obtain ⟨he,ha,h⟩ := incoming_branch ht hk hi hy
  refine ⟨he,ha,⟨h.1,h.2.trans_le (limits a).2.2.1⟩,fun h' => ?_⟩
  simpa only [boundSlope,if_neg (not_lt.mpr h')] using h.2

structure Switch (T f : ℝ → ℝ) (a q b : ℝ) : Prop where
  next : Geo.Next f a b
  inside : a+q ∈ Ioo a b
  cut : ∀ y ∈ Icc a b, Tie f y ↔ y=a+q
  pair : ∀ v, Opt 0.04 f (a+q) v ↔ v = leftSignal T (a+q) ∨ v = T (a+q)
  risk : f b < 0.22
  beyond : 25 ≤ b → 2.5 ≤ T (a+q)-(a+q)
  outgoing : Outgoing T a q

theorem switch_unique {q' : ℝ} (h : Switch T f a q b) (h' : Switch T f a q' c) :
    b=c ∧ q=q' := by
  have hb := Geo.next_unique h.next h'.next
  subst c
  have hx := Ioo_subset_Icc_self h.inside
  exact ⟨rfl,add_left_cancel ((h'.cut _ hx).mp ((h.cut _ hx).mpr rfl))⟩

def First (T f : ℝ → ℝ) (a q b : ℝ) :=
  q ∈ Ioo (2.45:ℝ) 4.15 ∧ T (a+q)-(a+q) ∈ Ioo (1.9:ℝ) 4.33 ∧
  5.075 < T (a+q)-leftSignal T (a+q) ∧ f (T (a+q)) < 0.24 ∧
  b ∈ Ioo (10.134:ℝ) 19.70 ∧
  ∃ ℓ < a, AnalyticPiece T ℓ a q

def Later (T f : ℝ → ℝ) (a q : ℝ) :=
  q ∈ Ioo (2.30:ℝ) 5.75 ∧ T (a+q)-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧
  4.2 < T (a+q)-leftSignal T (a+q) ∧ f (T (a+q)) < 0.22 ∧
  ∃ ℓ < a, IncomingTable T f ℓ a ∧ AnalyticPiece T ℓ a q

/-- Appendix E.10, with the first exterior center explicitly distinguished.
    There is no restriction b ≤ 41 on the successor in Switch.beyond. -/
def Advance41 (T f : ℝ → ℝ) :=
  ∃ a₁ ∈ Ioo (4:ℝ) 11.222, Center f a₁ ∧
    (∀ a, Center f a → 4 < a → a₁ ≤ a) ∧
    ∀ a ∈ Ioc (4:ℝ) 41, Center f a →
      ∃! z : ℝ × ℝ, Switch T f a z.1 z.2 ∧
        (if a=a₁ then First T f a z.1 z.2 else Later T f a z.1)

/-- The geometry follows directly from Passage, independently of the sharper
    lower and upper curvature comparisons of E.16. -/
theorem of_passage (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (h : Passage p T) : Advance41 T (R (p.fit T)) := by
  obtain ⟨c,a,b,ℓ,r,hc,hj,he,hr,_,hen,hb,hi,⟨_,_,_,hchain,hend⟩,_⟩ := h
  have hmin : ∀ y, Center (R (p.fit T)) y → 4 < y → a ≤ y :=
    fun _ hy hw => hj.pair.2.2.2 _ hy ((abs_le.mp hc).2.trans_lt hw)
  refine ⟨a,he.start,hj.pair.2.1,hmin,?_⟩
  intro y hy hcy
  rcases (hmin _ hcy hy.1).eq_or_lt with hya|hya
  · subst y
    obtain ⟨hchart,hout⟩ := first_charts ht hk hj hr he
    have hl : a+(r-a)=r := by ring
    have hsw : Switch T (R (p.fit T)) a (r-a) b := by
      refine ⟨he.incoming.next,?_,?_,?_,hen.2.2.2.2.2.1,?_,hout⟩
      · rw [hl]
        exact ⟨by linarith only [he.distance.1],by linarith only [hen.2.2.2.2.2.2.1.1]⟩
      · rw [hl]
        exact he.unique
      · rw [hl]
        exact trace_pair ht hk he.two
      intro h'
      linarith only [hb.2,h']
    refine ⟨(r-a,b),⟨hsw,?_⟩,?_⟩
    · simp only [if_pos rfl,First,hl]
      exact ⟨hen.1,hen.2.1,hen.2.2.1,hen.2.2.2.1,hb,ℓ,by linarith only [hj.right.1],hchart⟩
    rintro ⟨q',b'⟩ ⟨hs',_⟩
    obtain ⟨hb',hq'⟩ := switch_unique hs' hsw
    exact Prod.ext hq' hb'
  have hby := he.incoming.next.2.2.2 _ hcy hya
  obtain ⟨u,q,d,_,hi',hs⟩ := state_at hchain hi (by linarith only [he.start.1,hen.1.1])
    hcy hby (hy.2.trans_lt hend)
  obtain ⟨hchart,hout⟩ := later_charts ht hk hi' hs
  have hsw : Switch T (R (p.fit T)) y q d :=
    ⟨hs.next,⟨by linarith only [hs.advance.1],
      by linarith only [hs.incoming.length.1,(limits d).1]⟩,hs.unique,hs.ties,hs.incoming.risk,
      hs.beyond,hout⟩
  refine ⟨(q,d),⟨hsw,?_⟩,?_⟩
  · rw [if_neg hya.ne']
    exact ⟨hs.advance,hs.displacement,hs.incoming.jump,hs.nextRisk,u,
      by linarith only [hi'.length.1,(limits y).1],incoming_table ht hk hi',hchart⟩
  rintro ⟨q',b'⟩ ⟨hs',_⟩
  obtain ⟨hb',hq'⟩ := switch_unique hs' hsw
  exact Prod.ext hq' hb'

theorem both_sides (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (h : ∀ S ∈ p.canonical, Passage p S) :
    Advance41 T (R (p.fit T)) ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Advance41 U (fun y => R (p.fit T) (-y)) := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  obtain ⟨U,hu,hflip,hr⟩ := Geo.reflected ht
  rw [show (fun y => R (p.fit T) (-y)) = R (p.fit U) from (funext hr).symm]
  exact ⟨of_passage ht hk' (h T ht),U,hu,hflip,of_passage hu hk' (h U hu)⟩

end Wits.Gaussian.V14.Adjacent.Continuation
end

end
section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
open Adjacent.Continuation Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b x l r : ℝ}

/-- The first line of E.10 with uniqueness, the actual two traces,
    and the incoming estimates at the second center. -/
def FirstExterior (T f : ℝ → ℝ) :=
  ∃ a ∈ Ioo (4:ℝ) 11.222, Center f a ∧ (∀ y, Center f y → 4 < y → a ≤ y) ∧
    ∃! z : ℝ × ℝ, Switch T f a z.1 z.2 ∧ First T f a z.1 z.2 ∧
      IncomingData T f (a+z.1) z.2 ∧ IncomingTable T f (a+z.1) z.2 ∧
      T (a+z.1)-(a+z.1) ∈ Ioo (2.0116:ℝ) 4.3204 ∧
      z.2-(a+z.1) ∈ Ioo (2.0116:ℝ) 4.765402

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

end

end
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate
set_option maxHeartbeats 15000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q L : ℝ}

def Expensive (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ≤ 28.75 ∧ IncomingData T f r a ∧ ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    ∃ u, Candidate T f a q u ∧ 0.27 ≤ f u

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

end

end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

set_option maxHeartbeats 4700000
set_option maxRecDepth 32000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {a b c d e x y l q r s t u v w : ℝ}

/-- A separated candidate at the end of a genuine outgoing chart has
to use the *right* optimal value of any complete switch at that center.
The argument also identifies the departure, even when its a priori
upper bound is past the following center. -/
theorem candidate_of_switch (hs : Switch T f a s b)
    (ho : Reach T f a q) (hu : Candidate T f a q u) :
    q=s ∧ u=T (a+q) := by
  have hq : 0 ≤ q := by linarith only [ho.lower]
  have hl := ho.slab q ⟨hq,le_rfl⟩
  simp only [sideValue,if_true] at hl
  have hd : leftSignal T (a+q) < u := by linarith only [hl.2.2.1,hu.spread]
  have ht : Tie f (a+q) := ⟨_,_,hd,hl.1,hu.chosen⟩
  have hsq : q ≤ s := by
    apply le_of_not_gt
    intro h
    obtain ⟨j,k,hjk,hj,hk⟩ := (hs.cut _ (Ioo_subset_Icc_self hs.inside)).mpr rfl
    have he := ho.unique s ⟨by linarith only [hs.inside.1],h⟩
    exact hjk.ne ((he _ hj).trans (he _ hk).symm)
  have he := add_left_cancel ((hs.cut _ ⟨by linarith only [hq],
    by linarith only [hsq,hs.inside.2]⟩).mp ht)
  subst s
  exact ⟨rfl,((hs.pair _).mp hu.chosen).resolve_left hd.ne'⟩

theorem all_at_cut (h : Advance41 T f) (ha : a ∈ Ioc (4:ℝ) 41)
    (hc : Center f a) (ho : Reach T f a q) (hu : Candidate T f a q u) :
    u=T (a+q) ∧ f u < 0.24 := by
  obtain ⟨a₁,_,_,_,hs⟩ := h
  obtain ⟨⟨s,b⟩,⟨hw,hh⟩,_⟩ := hs a ha hc
  change Switch T f a s b at hw
  change if a=a₁ then First T f a s b else Later T f a s at hh
  obtain ⟨rfl,rfl⟩ := candidate_of_switch hw ho hu
  refine ⟨rfl,?_⟩
  split at hh
  · exact hh.2.2.2.1
  exact hh.2.2.2.1.trans (by norm_num)

/-- Excludes expensive alternatives also at the *first* exterior center,
which may itself be above the 10.134 threshold. -/
theorem no_high_of_advance (h : Advance41 T f) (r a : ℝ) :
    ¬ Expensive T f r a := by
  rintro ⟨ha,hi,L,q,_,_,_,_,_,ho,u,hu,hv⟩
  have hc := all_at_cut h (a:=a) ⟨by linarith only [hi.first],by linarith only [ha]⟩
    hi.center ho hu
  linarith only [hc.2,hv]

theorem no_high_of_passage (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Passage p T) (r a : ℝ) : ¬ Expensive T (R (p.fit T)) r a :=
  no_high_of_advance (of_passage ht hk h) r a

/-- The slope bound in IncomingData implies the particular ratio
needed in Entered, without relying on an extra bound on its witness β. -/
theorem reenter (hi : IncomingData T f r b)
    (hq : r-a ∈ Ioo (2.45:ℝ) 4.15) (hd : T r-r ∈ Ioo (1.9:ℝ) 4.33)
    (hj : 5.075 < T r-leftSignal T r) (he : b-r ∈ Ioo (2.0116:ℝ) 4.765402) :
    Saving.Entered f T a b r := by
  obtain ⟨β,hc,hm,hu,hv,hr,hb,ho,hs,_⟩ := hi.profile
  have hl : 0 < T r-r := by linarith only [hd.1]
  have hd' : ∀ y ∈ Icc r b, AnalyticAt ℝ (inverseBranch f b) y ∧
      0 < deriv (inverseBranch f b) y ∧ deriv (inverseBranch f b) y < 0.093 := by
    intro y hy
    obtain ⟨h1,h2,h3⟩ := hs y hy
    exact ⟨h1,h2,h3.trans_le (limits b).2.2.1⟩
  have hy : (b-T r)/(T r-r) < 0.103 :=
    ratio_by_slope (sub_pos.mp hl) hu hr hb hd' (by norm_num) (by norm_num)
  exact ⟨hq,hd,hj,hi.traceRisk,(div_lt_iff₀ hl).mp hy,hi.risk,
    ⟨by linarith only [he.1],by linarith only [he.2]⟩,hc,hm,hu,hv,hr,hb,ho,hd',hy⟩

/-- Align the two public theorems on the same first branch.
The unique switch is aligned with the actual junction by its tie. -/
theorem first_identified (hx : |x| ≤ 4) (hj : Junction f x a l)
    (he : Exterior f T a b r) (hf : FirstExterior T f) :
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧ IncomingData T f r b := by
  obtain ⟨c,hc,hy,hm,⟨q,d⟩,⟨hw,hh,hi,_,_,hd⟩,_⟩ := hf
  change Switch T f c q d at hw
  change First T f c q d at hh
  change IncomingData T f (c+q) d at hi
  change d-(c+q) ∈ Ioo (2.0116:ℝ) 4.765402 at hd
  have hac : a=c := le_antisymm
    (hj.pair.2.2.2 c hy ((abs_le.mp hx).2.trans_lt hc.1)) (hm a hj.pair.2.1 he.start.1)
  subst c
  have hbd := Geo.next_unique he.incoming.next hw.next
  subst d
  have hqr : a+q=r :=
    (he.unique _ (Ioo_subset_Icc_self hw.inside)).mp
      ((hw.cut _ (Ioo_subset_Icc_self hw.inside)).mpr rfl)
  subst r
  exact ⟨reenter hi (by simpa only [add_sub_cancel_left] using hh.1)
    hh.2.1 hh.2.2.1 hd,hh.2.2.2.2.1,hi⟩

/-- The conclusion of the public theorem Screen.seven. -/
def Screened (T f : ℝ → ℝ) : Prop :=
  ∀ ⦃r a⦄, IncomingData T f r a →
    ∃ k ≤ 7, ∃ b, Chain T f k a b ∧
      (∀ x ∈ Ico a b, Center f x → ∃! z : ℝ × ℝ, Step T f x z.1 z.2) ∧
      (41 < b ∨ (k < 5 ∧ ∃ t, Expensive T f t b))

/-- A possible obstruction must be on the actual chain, reached from
the true first exterior by at most four further steps. -/
def Blocked (T f : ℝ → ℝ) : Prop :=
  ∃ x a b l r, |x| ≤ 4 ∧ Junction f x a l ∧ Exterior f T a b r ∧
    Regular f a l r ∧ PacketEstimate.Separated f x a l ∧
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧ IncomingData T f r b ∧
    ∃ j < 5, ∃ d t, Chain T f j b d ∧ Expensive T f t d

theorem passage_or_blocked (hc : MainAndOuter (R (p.fit T)) T)
    (hf : FirstExterior T (R (p.fit T))) (hs : Screened T (R (p.fit T))) :
    Passage p T ∨ Blocked T (R (p.fit T)) := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,hsep⟩ := hc.2.2
  obtain ⟨hen,hb,hi⟩ := first_identified hx hj he hf
  obtain ⟨j,hj',d,hchain,hall,hend⟩ := hs hi
  rcases hend with hend|⟨hj5,t,hhigh⟩
  · left
    refine ⟨x,a,b,l,r,hx,hj,he,hr,hsep,hen,hb,hi,⟨j,by omega,d,hchain,hend⟩,?_⟩
    intro z hz hc
    rcases hz.1.eq_or_lt with hza|hza
    · subst z
      exact Or.inl ⟨rfl,he.incoming.next,he.two,he.unique⟩
    have hl := he.incoming.next.2.2.2 z hc hza
    exact Or.inr ⟨hl,hall z ⟨hl,hz.2.trans_lt hend⟩ hc⟩
  exact Or.inr ⟨x,a,b,l,r,hx,hj,he,hr,hsep,hen,hb,hi,j,hj5,d,t,hchain,hhigh⟩

theorem passage_iff_unblocked (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : MainAndOuter (R (p.fit T)) T) (hf : FirstExterior T (R (p.fit T)))
    (hs : Screened T (R (p.fit T))) :
    Passage p T ↔ ¬ Blocked T (R (p.fit T)) := by
  constructor
  · rintro h ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,t,_,hh⟩
    exact no_high_of_passage ht hk h t d hh
  exact (passage_or_blocked hc hf hs).resolve_right

open Geo





end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: CP70Walk_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {a b r : ℝ}

def LocalStart (T f : ℝ → ℝ) : Prop :=
  ∀ ⦃r a⦄, IncomingData T f r a → a ≤ 41 →
    (∃ q b, Step T f a q b) ∨ Expensive T f r a


theorem walk (hs : LocalStart T f) (n : ℕ) (hi : IncomingData T f r a) :
    ∃ j ≤ n, ∃ b, Chain T f j a b ∧
      (41 < b ∨ j = n ∨ ∃ t, Expensive T f t b) := by
  induction n generalizing r a with
  | zero => exact ⟨0,le_rfl,a,.start a,Or.inr (Or.inl rfl)⟩
  | succ n ih =>
    rcases lt_or_ge 41 a with h|h
    · exact ⟨0,Nat.zero_le _,a,.start a,Or.inl h⟩
    rcases hs hi h with ⟨q,b,hb⟩|hc
    · obtain ⟨j,hj,d,hd,hz⟩ := ih hb.incoming
      refine ⟨j+1,by omega,d,.add hb hd,?_⟩
      rcases hz with he|he|he
      · exact Or.inl he
      · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr he)
    exact ⟨0,Nat.zero_le _,a,.start a,Or.inr (Or.inr ⟨r,hc⟩)⟩



end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: CP68LocalRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 16000000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a : ℝ}

/-- The row statements supplied by the first pass, the tail and the second pass.
Their historical providers are first_risk_only, Below.risk75 and second_clear. -/
structure LocalRows (p : Parameters) : Prop where
  first : ∀ {s i j k : ℕ} {m L β ξ c y v : ℝ}, RowCode s m L β ξ c →
    (j,i,k) ∈ cells s true → Necessary p false s i j k m L β ξ c y v →
    k < 27 → TestOne i j k
  late : ∀ {s i j k : ℕ} {m L β ξ c y v : ℝ}, RowCode s m L β ξ c →
    75 ≤ s → Necessary p false s i j k m L β ξ c y v → k < 27
  second : Remaining p true

/-- Without the expensive alternative all first departures pass.
The late rows enter only when the center exceeds 28.75. -/
theorem exterior_of_local_rows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hnx : ¬ Expensive T (R (p.fit T)) r a) :
    ExteriorTests T (R (p.fit T)) r a := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  have hm := hl.vertex a hi.center
  refine ⟨Calc.limit_verified ht hk hp hi ha,?_,?_⟩
  · intro L q hq hq' hu hr hd u hc
    have ho := candidate_reach ht hk' hi hu hr hd
    have hq'' := hq'.trans_le hu
    obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hq''
    have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
      (next:=false) (by simp)
    refine passes hh hg (hx.first row (active_cell ht hi.risk hq hc hh hn) hn ?_)
    rcases le_or_gt a 28.75 with h|h
    · have hv : R (p.fit T) u < 0.27 := lt_of_not_ge fun hv =>
        hnx ⟨h,hi,L,q,hq,hq',hu,hr,hd,ho,u,hc,hv⟩
      have hw := hh.vCell.1
      unfold floorV at hw
      exact_mod_cast (show (k:ℝ) < 27 by linarith only [hw,hv])
    have hs' : 75 ≤ s := by
      have hw := he.2
      unfold centerHi centerLo at hw
      have hy : (74:ℝ) < s := by linarith only [h,hw]
      exact_mod_cast (show 74 < s by exact_mod_cast hy)
    exact hx.late row hs' hn
  intro L q hq hq' hu hr hd hf _
  have ho := candidate_reach ht hk' hi hu hr hd
  have hq'' := hq'.trans_le hu
  have hc := actual_candidate ht hk' hi hr hd
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hq''
  have hn (next : Bool) := necessary (next:=next) ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
  have hn₀ := hn false (by simp)
  have hcell := active_cell ht hi.risk hq hc hh hn₀
  have hk₀ : k < 27 := by
    have hw := hh.vCell.1
    unfold floorV at hw
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hw,(hf _ hc).2.2.2])
  exact second_pass he hh (eliminate hx.second (hn true (fun _ => hf)) row hcell
    (fun _ => hx.first row hcell hn₀ hk₀))

theorem start_of_local_rows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r) :
    LocalStart T (R (p.fit T)) := by
  intro r a hi ha
  by_cases hh : Expensive T (R (p.fit T)) r a
  · exact Or.inr hh
  exact Or.inl (propagate ht hp (by rw [hk];norm_num) hj ha hi
    (exterior_of_local_rows ht hp hk hl hx hi ha hh))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP94Depot044 -/
@[expose] public section

/- V14NewAtlasHitGreyT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGreyT0V0 : Plan := ⟨97,24⟩
def hatGreyT0V0 : Strip := [(0,248081),
   (10,295595),
   (20,22407),
   (30,33917),
   (50,391616),
   (60,446835),
   (70,383386),
   (80,5388644),
   (90,3285344),
   (100,8465680),
   (110,638495),
   (120,504859),
   (130,671046),
   (140,839035),
   (150,1071441),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGreyT0V0 : Gain.Fare.After.Paid planGreyT0V0 (98+1) hatGreyT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGreyT0V0 : Tail planGreyT0V0 hatGreyT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGreyT0V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,48026),
   (38,469261),
   (66,312165),
   (70,383387),
   (80,5388644),
   (90,3285345),
   (100,8465681),
   (110,638495),
   (120,504860),
   (130,671046),
   (140,839035),
   (150,1071442),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399952),
   (240,4000000),
   (260,4000001),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGreyT0V0 : Gain.Fare.After.Discount planGreyT0V0 hatGreyT0V0 tipGreyT0V0 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasCheckGrey -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_787_HitGreyT0quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_787_localGreyT0V0_14275 (h : Good p94_787_HitGreyT0quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14275 16950 97 98 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGreyT0V0 checkTailGreyT0V0 checkDiscountGreyT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_787_localGreyT0V0_16975 (h : Good p94_787_HitGreyT0quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 16975 20675 97 98 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGreyT0V0 checkTailGreyT0V0 checkDiscountGreyT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGreyT0V0 (hmint4523 : Good p94_787_HitGreyT0quotemint4523) : Block 7 21 97 98 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16950 (by decide) (p94_787_localGreyT0V0_14275 hmint4523) ?_
  exact p94_787_localGreyT0V0_16975 hmint4523
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT0V0 : Plan := ⟨76,25⟩
def hatLimeT0V0 : Strip := [(0,265046),
   (10,253240),
   (20,1714),
   (30,26428),
   (40,390216),
   (50,448307),
   (60,1289919),
   (70,5885130),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V0 : Gain.Fare.After.Paid planLimeT0V0 (82+1) hatLimeT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT0V0 : Tail planLimeT0V0 hatLimeT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT0V1 : Plan := ⟨83,25⟩
def hatLimeT0V1 : Strip := [(0,264235),
   (10,253810),
   (20,1955),
   (30,8680),
   (40,232215),
   (50,503565),
   (60,421291),
   (70,5196408),
   (80,1677841),
   (90,9165209),
   (100,1734912),
   (110,435439),
   (120,681644),
   (130,730369),
   (140,1003682),
   (150,1445999),
   (160,2004746),
   (180,3978000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V1 : Gain.Fare.After.Paid planLimeT0V1 (86+1) hatLimeT0V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT0V1 : Tail planLimeT0V1 hatLimeT0V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT0V2 : Plan := ⟨87,25⟩
def hatLimeT0V2 : Strip := [(0,263772),
   (10,254134),
   (20,2094),
   (40,146740),
   (50,544165),
   (60,417293),
   (70,3764506),
   (80,3167296),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V2 : Gain.Fare.After.Paid planLimeT0V2 (88+1) hatLimeT0V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT0V2 : Tail planLimeT0V2 hatLimeT0V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT0V3 : Plan := ⟨89,25⟩
def hatLimeT0V3 : Strip := [(0,263540),
   (10,254298),
   (20,30544),
   (30,11618),
   (40,77628),
   (50,562146),
   (60,411218),
   (70,2919079),
   (80,4029929),
   (90,6063825),
   (100,4625680),
   (110,442055),
   (120,681644),
   (130,752119),
   (140,830579),
   (150,1378955),
   (160,1935143),
   (180,3870000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V3 : Gain.Fare.After.Paid planLimeT0V3 (91+1) hatLimeT0V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT0V3 : Tail planLimeT0V3 hatLimeT0V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT1V0 : Plan := ⟨92,25⟩
def hatLimeT1V0 : Strip := [(0,263193),
   (10,318154),
   (20,18653),
   (40,20420),
   (50,541922),
   (60,407604),
   (70,1623031),
   (80,5367023),
   (90,4515825),
   (100,6065680),
   (110,458495),
   (120,694859),
   (130,706369),
   (140,838389),
   (150,1240167),
   (160,1968695),
   (180,3791521),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V0 : Gain.Fare.After.Paid planLimeT1V0 (97+1) hatLimeT1V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT1V0 : Tail planLimeT1V0 hatLimeT1V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT1V1 : Plan := ⟨98,25⟩
def hatLimeT1V1 : Strip := [(0,262498),
   (10,343587),
   (20,33915),
   (40,19017),
   (50,358320),
   (60,485295),
   (70,401084),
   (80,5459224),
   (90,2689074),
   (100,8802319),
   (110,744650),
   (120,467876),
   (130,679046),
   (140,809035),
   (150,1064200),
   (160,2002661),
   (180,3618199),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V1 : Gain.Fare.After.Paid planLimeT1V1 (104+1) hatLimeT1V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT1V1 : Tail planLimeT1V1 hatLimeT1V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT1V2 : Plan := ⟨76,25⟩
def hatLimeT1V2 : Strip := [(0,265046),
   (10,253240),
   (20,28222),
   (30,13492),
   (40,401509),
   (50,453101),
   (60,1165656),
   (70,5979734),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V2 : Gain.Fare.After.Paid planLimeT1V2 (83+1) hatLimeT1V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT1V2 : Tail planLimeT1V2 hatLimeT1V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT1V3 : Plan := ⟨84,25⟩
def hatLimeT1V3 : Strip := [(0,264119),
   (10,318210),
   (20,17671),
   (30,24192),
   (40,173152),
   (50,502494),
   (60,412163),
   (70,4406401),
   (80,2441598),
   (90,8643825),
   (100,2225680),
   (110,432055),
   (120,681644),
   (130,732119),
   (140,975091),
   (150,1439931),
   (160,1983455),
   (180,3966200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V3 : Gain.Fare.After.Paid planLimeT1V3 (93+1) hatLimeT1V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT1V3 : Tail planLimeT1V3 hatLimeT1V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT2V0 : Plan := ⟨94,25⟩
def hatLimeT2V0 : Strip := [(0,262961),
   (10,318141),
   (20,18898),
   (30,5937),
   (40,34063),
   (50,460807),
   (60,425307),
   (70,895190),
   (80,6138696),
   (90,3483825),
   (100,7025680),
   (110,530495),
   (120,618859),
   (130,663729),
   (140,895669),
   (150,1132655),
   (160,1993003),
   (180,3736085),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V0 : Gain.Fare.After.Paid planLimeT2V0 (99+1) hatLimeT2V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT2V0 : Tail planLimeT2V0 hatLimeT2V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT2V1 : Plan := ⟨100,25⟩
def hatLimeT2V1 : Strip := [(0,262266),
   (10,318100),
   (20,53002),
   (30,6632),
   (50,304296),
   (60,518887),
   (70,399760),
   (80,4852860),
   (90,2558841),
   (100,9301921),
   (110,973556),
   (120,447439),
   (130,681644),
   (140,756953),
   (150,1059368),
   (160,1988475),
   (180,3556000),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V1 : Gain.Fare.After.Paid planLimeT2V1 (104+1) hatLimeT2V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT2V1 : Tail planLimeT2V1 hatLimeT2V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT2V2 : Plan := ⟨105,25⟩
def hatLimeT2V2 : Strip := [(0,261687),
   (10,364094),
   (20,54219),
   (50,169890),
   (60,540775),
   (70,387430),
   (80,2888012),
   (90,3893893),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V2 : Gain.Fare.After.Paid planLimeT2V2 (111+1) hatLimeT2V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT2V2 : Tail planLimeT2V2 hatLimeT2V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT2V3 : Plan := ⟨112,25⟩
def hatLimeT2V3 : Strip := [(0,260877),
   (10,391417),
   (20,107706),
   (50,18989),
   (60,538571),
   (70,403775),
   (80,379612),
   (90,5977276),
   (100,4997602),
   (110,6065680),
   (120,458495),
   (130,694859),
   (140,706369),
   (150,838389),
   (160,1828754),
   (180,3171629),
   (200,3911800),
   (220,3696400),
   (240,4351800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V3 : Gain.Fare.After.Paid planLimeT2V3 (121+1) hatLimeT2V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT2V3 : Tail planLimeT2V3 hatLimeT2V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT3Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT3V0 : Plan := ⟨122,25⟩
def hatLimeT3V0 : Strip := [(0,259719),
   (10,395387),
   (20,155429),
   (30,29465),
   (60,194153),
   (70,555369),
   (80,358817),
   (90,2164512),
   (100,4533793),
   (110,9513921),
   (120,1329556),
   (130,439439),
   (140,681644),
   (150,734369),
   (160,1749682),
   (180,2757545),
   (200,3987200),
   (220,3519999),
   (240,4440001),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V0 : Gain.Fare.After.Paid planLimeT3V0 (132+1) hatLimeT3V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT3V0 : Tail planLimeT3V0 hatLimeT3V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT3V1 : Plan := ⟨133,25⟩
def hatLimeT3V1 : Strip := [(0,258445),
   (10,392536),
   (20,284375),
   (30,24644),
   (60,29058),
   (70,436877),
   (80,431481),
   (90,340430),
   (100,3411342),
   (110,6950637),
   (120,6545680),
   (130,494495),
   (140,656859),
   (150,684369),
   (160,1460304),
   (180,2574316),
   (200,3764152),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V1 : Gain.Fare.After.Paid planLimeT3V1 (148+1) hatLimeT3V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT3V1 : Tail planLimeT3V1 hatLimeT3V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT3V2 : Plan := ⟨149,25⟩
def hatLimeT3V2 : Strip := [(0,256598),
   (10,385566),
   (20,264834),
   (30,53002),
   (70,8000),
   (80,648006),
   (90,360022),
   (100,330017),
   (110,3730341),
   (120,8587439),
   (130,4625680),
   (140,442055),
   (150,681644),
   (160,1167409),
   (180,2326815),
   (200,3272572),
   (220,3837600),
   (240,3804850),
   (260,4317550),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V2 : Gain.Fare.After.Paid planLimeT3V2 (157+1) hatLimeT3V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT3V2 : Tail planLimeT3V2 hatLimeT3V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT3V3 : Plan := ⟨158,25⟩
def hatLimeT3V3 : Strip := [(0,255815),
   (10,381778),
   (20,331052),
   (30,151355),
   (70,6347),
   (80,267782),
   (90,553561),
   (100,304364),
   (110,309786),
   (120,6580286),
   (130,9712207),
   (140,744650),
   (150,467876),
   (160,1083564),
   (180,2160948),
   (200,2928629),
   (220,3992800),
   (240,3494399),
   (260,4472801),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V3 : Gain.Fare.After.Paid planLimeT3V3 (174+1) hatLimeT3V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT3V3 : Tail planLimeT3V3 hatLimeT3V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT4Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT4V0 : Plan := ⟨175,25⟩
def hatLimeT4V0 : Strip := [(0,254335),
   (10,374624),
   (20,315468),
   (30,95573),
   (50,24519),
   (60,15481),
   (90,415790),
   (100,559430),
   (110,295360),
   (120,304228),
   (130,8136604),
   (140,8242093),
   (150,566495),
   (160,908915),
   (180,1773994),
   (200,2549690),
   (220,3707401),
   (240,3480050),
   (260,4479950),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT4V0 : Gain.Fare.After.Paid planLimeT4V0 (180+1) hatLimeT4V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT4V0 : Tail planLimeT4V0 hatLimeT4V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planLimeT4V1 : Plan := ⟨181,25⟩
def hatLimeT4V1 : Strip := [(0,253813),
   (10,372098),
   (20,318449),
   (30,135640),
   (40,32876),
   (50,7124),
   (90,167200),
   (100,743342),
   (110,285971),
   (120,292157),
   (130,3088314),
   (140,12671581),
   (150,1151556),
   (160,784261),
   (180,1603646),
   (200,2507985),
   (220,3523987),
   (240,3529600),
   (260,4380850),
   (280,4049550),
   (300,4000000)]
theorem checkPayLimeT4V1 : Gain.Fare.After.Paid planLimeT4V1 (187+1) hatLimeT4V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailLimeT4V1 : Tail planLimeT4V1 hatLimeT4V1 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasCheckLime -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_793_localLimeT0V0_12325 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12325 12725 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V0_12750 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V0_13425 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13425 14450 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V0_14475 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14475 16025 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V0_16050 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16050 16925 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT0V0 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 76 82 24 24 := by
  refine Fence.use_block_bound (J:=93) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_793_localLimeT0V0_12325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_793_localLimeT0V0_12750 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_793_localLimeT0V0_13425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_793_localLimeT0V0_14475 hfare24) ?_
  exact p94_793_localLimeT0V0_16050 hfare24
private theorem p94_793_localLimeT0V1_12450 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12450 12700 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_12725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12725 13100 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_13125 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13125 13650 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_13675 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13675 14400 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_14425 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14425 15350 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_15375 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15375 16500 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V1_16525 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16525 16925 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT0V1 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 83 86 24 24 := by
  refine Fence.use_block_bound (J:=98) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_793_localLimeT0V1_12450 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_793_localLimeT0V1_12725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13650 (by decide) (p94_793_localLimeT0V1_13125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_793_localLimeT0V1_13675 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_793_localLimeT0V1_14425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_793_localLimeT0V1_15375 hfare24) ?_
  exact p94_793_localLimeT0V1_16525 hfare24
private theorem p94_793_localLimeT0V2_12525 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12525 12700 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_12725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12725 12950 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_12975 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12975 13275 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_13300 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13300 13700 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_13725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13725 14225 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_14250 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14250 14850 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_14875 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14875 15575 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_15600 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15600 16375 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V2_16400 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16400 16925 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT0V2 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 87 88 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_793_localLimeT0V2_12525 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_793_localLimeT0V2_12725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13275 (by decide) (p94_793_localLimeT0V2_12975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_793_localLimeT0V2_13300 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_793_localLimeT0V2_13725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_793_localLimeT0V2_14250 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15575 (by decide) (p94_793_localLimeT0V2_14875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16375 (by decide) (p94_793_localLimeT0V2_15600 hfare24) ?_
  exact p94_793_localLimeT0V2_16400 hfare24
def p94_793_HitLimeT0quoteafterQ4324 : Quote := ⟨43,24,36,991512493961888384,231034883523668304,702,339,71,64230399056680034304⟩
private theorem p94_793_localLimeT0V3_12575 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 12575 12975 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V3_13000 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 13000 13550 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V3_13575 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 13575 14300 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V3_14325 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 14325 15225 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V3_15250 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 15250 16275 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT0V3_16300 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 16300 16925 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT0V3 (hafterQ4324 : Good p94_793_HitLimeT0quoteafterQ4324) : Block 0 6 89 91 24 24 := by
  refine Fence.use_block_bound (J:=103) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12975 (by decide) (p94_793_localLimeT0V3_12575 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 13550 (by decide) (p94_793_localLimeT0V3_13000 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_793_localLimeT0V3_13575 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_793_localLimeT0V3_14325 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 16275 (by decide) (p94_793_localLimeT0V3_15250 hafterQ4324) ?_
  exact p94_793_localLimeT0V3_16300 hafterQ4324
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT1quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_793_localLimeT1V0_12650 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 12650 12900 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V0_12925 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V0_13350 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 13350 14000 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V0_14025 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14025 15025 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V0_15050 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15050 16500 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V0_16525 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16525 16925 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT1V0 (hafterQ4424 : Good p94_793_HitLimeT1quoteafterQ4424) : Block 0 6 92 97 24 24 := by
  refine Fence.use_block_bound (J:=106) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_793_localLimeT1V0_12650 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_793_localLimeT1V0_12925 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_793_localLimeT1V0_13350 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15025 (by decide) (p94_793_localLimeT1V0_14025 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_793_localLimeT1V0_15050 hafterQ4424) ?_
  exact p94_793_localLimeT1V0_16525 hafterQ4424
def p94_793_HitLimeT1quotemint4726 : Quote := ⟨47,26,21,1798557547186681344,198736280154418085,653,372,62,146566112156880683008⟩
private theorem p94_793_localLimeT1V1_12775 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 12775 13400 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V1_13425 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 13425 14750 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V1_14775 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 14775 16925 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT1V1 (hmint4726 : Good p94_793_HitLimeT1quotemint4726) : Block 0 6 98 104 24 24 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_793_localLimeT1V1_12775 hmint4726) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_793_localLimeT1V1_13425 hmint4726) ?_
  exact p94_793_localLimeT1V1_14775 hmint4726
def p94_793_HitLimeT1quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_793_localLimeT1V2_14275 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 15325 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V2_15350 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15350 16800 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V2_16825 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16825 18650 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V2_18675 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18675 20675 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT1V2 (hfare24 : Good p94_793_HitLimeT1quotefare24) : Block 7 21 76 83 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_793_localLimeT1V2_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16800 (by decide) (p94_793_localLimeT1V2_15350 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18650 (by decide) (p94_793_localLimeT1V2_16825 hfare24) ?_
  exact p94_793_localLimeT1V2_18675 hfare24
private theorem p94_793_localLimeT1V3_14275 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 15725 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V3_15750 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15750 18150 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT1V3_18175 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18175 20675 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT1V3 (hafterQ4424 : Good p94_793_HitLimeT1quoteafterQ4424) : Block 7 21 84 93 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15725 (by decide) (p94_793_localLimeT1V3_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18150 (by decide) (p94_793_localLimeT1V3_15750 hafterQ4424) ?_
  exact p94_793_localLimeT1V3_18175 hafterQ4424
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT2quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_793_localLimeT2V0_14275 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14925 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V0_14950 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14950 15825 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V0_15850 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15850 16950 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V0_16975 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16975 18250 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V0_18275 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18275 19600 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V0_19625 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 19625 20675 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT2V0 (hafterQ4424 : Good p94_793_HitLimeT2quoteafterQ4424) : Block 7 21 94 99 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14925 (by decide) (p94_793_localLimeT2V0_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15825 (by decide) (p94_793_localLimeT2V0_14950 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16950 (by decide) (p94_793_localLimeT2V0_15850 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18250 (by decide) (p94_793_localLimeT2V0_16975 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 19600 (by decide) (p94_793_localLimeT2V0_18275 hafterQ4424) ?_
  exact p94_793_localLimeT2V0_19625 hafterQ4424
def p94_793_HitLimeT2quotemint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
private theorem p94_793_localLimeT2V1_14325 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 14325 15425 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V1_15450 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 15450 17625 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V1_17650 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 17650 20675 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT2V1 (hmint4626 : Good p94_793_HitLimeT2quotemint4626) : Block 7 21 100 104 24 24 := by
  refine Fence.use_block_bound (J:=103) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15425 (by decide) (p94_793_localLimeT2V1_14325 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 17625 (by decide) (p94_793_localLimeT2V1_15450 hmint4626) ?_
  exact p94_793_localLimeT2V1_17650 hmint4626
def p94_793_HitLimeT2quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_793_localLimeT2V2_12700 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12700 13150 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V2_13175 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 13175 14050 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V2_14075 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 14075 15725 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V2_15750 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 15750 18675 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V2_18700 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT2V2 (hmint4826 : Good p94_793_HitLimeT2quotemint4826) : Block 0 21 105 111 24 24 := by
  refine Fence.use_block_bound (J:=108) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13150 (by decide) (p94_793_localLimeT2V2_12700 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_793_localLimeT2V2_13175 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 15725 (by decide) (p94_793_localLimeT2V2_14075 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_793_localLimeT2V2_15750 hmint4826) ?_
  exact p94_793_localLimeT2V2_18700 hmint4826
def p94_793_HitLimeT2quotemint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
private theorem p94_793_localLimeT2V3_12875 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 12875 13100 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V3_13125 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13125 13675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V3_13700 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13700 14925 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V3_14950 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 14950 17675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT2V3_17700 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 17700 20675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT2V3 (hmint5126 : Good p94_793_HitLimeT2quotemint5126) : Block 0 21 112 121 24 24 := by
  refine Fence.use_block_bound (J:=115) (M:=10200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_793_localLimeT2V3_12875 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_793_localLimeT2V3_13125 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 14925 (by decide) (p94_793_localLimeT2V3_13700 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 17675 (by decide) (p94_793_localLimeT2V3_14950 hmint5126) ?_
  exact p94_793_localLimeT2V3_17700 hmint5126
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT3quotemint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
private theorem p94_793_localLimeT3V0_13125 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13125 13525 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V0_13550 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13550 14300 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V0_14325 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 14325 15650 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V0_15675 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 15675 17925 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V0_17950 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 17950 20675 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT3V0 (hmint5326 : Good p94_793_HitLimeT3quotemint5326) : Block 0 21 122 132 24 24 := by
  refine Fence.use_block_bound (J:=125) (M:=11000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_793_localLimeT3V0_13125 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_793_localLimeT3V0_13550 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_793_localLimeT3V0_14325 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 17925 (by decide) (p94_793_localLimeT3V0_15675 hmint5326) ?_
  exact p94_793_localLimeT3V0_17950 hmint5326
def p94_793_HitLimeT3quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_793_localLimeT3V1_13375 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13375 14525 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V1_14550 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14550 17400 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V1_17425 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 17425 20675 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT3V1 (hmint6026 : Good p94_793_HitLimeT3quotemint6026) : Block 0 21 133 148 24 24 := by
  refine Fence.use_block_bound (J:=135) (M:=12000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_793_localLimeT3V1_13375 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 17400 (by decide) (p94_793_localLimeT3V1_14550 hmint6026) ?_
  exact p94_793_localLimeT3V1_17425 hmint6026
private theorem p94_793_localLimeT3V2_13775 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13775 14225 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V2_14250 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14250 15075 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V2_15100 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 15100 16550 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V2_16575 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 16575 19075 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V2_19100 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 19100 20675 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT3V2 (hmint6026 : Good p94_793_HitLimeT3quotemint6026) : Block 0 21 149 157 24 24 := by
  refine Fence.use_block_bound (J:=151) (M:=13400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_793_localLimeT3V2_13775 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_793_localLimeT3V2_14250 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 16550 (by decide) (p94_793_localLimeT3V2_15100 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 19075 (by decide) (p94_793_localLimeT3V2_16575 hmint6026) ?_
  exact p94_793_localLimeT3V2_19100 hmint6026
def p94_793_HitLimeT3quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_793_localLimeT3V3_14000 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14000 15150 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V3_15175 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 15175 17450 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT3V3_17475 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 17475 20675 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT3V3 (hmint6926 : Good p94_793_HitLimeT3quotemint6926) : Block 0 21 158 174 24 24 := by
  refine Fence.use_block_bound (J:=160) (M:=14200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_793_localLimeT3V3_14000 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 17450 (by decide) (p94_793_localLimeT3V3_15175 hmint6926) ?_
  exact p94_793_localLimeT3V3_17475 hmint6926
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT4quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_793_localLimeT4V0_14425 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14425 15250 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT4V0_15275 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 15275 16550 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT4V0_16575 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16575 18500 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT4V0_18525 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 18525 20675 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT4V0 (hmint6926 : Good p94_793_HitLimeT4quotemint6926) : Block 0 21 175 180 24 24 := by
  refine Fence.use_block_bound (J:=177) (M:=15800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15250 (by decide) (p94_793_localLimeT4V0_14425 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 16550 (by decide) (p94_793_localLimeT4V0_15275 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 18500 (by decide) (p94_793_localLimeT4V0_16575 hmint6926) ?_
  exact p94_793_localLimeT4V0_18525 hmint6926
def p94_793_HitLimeT4quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_793_localLimeT4V1_14575 (h : Good p94_793_HitLimeT4quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14575 20075 181 187 24 24 16200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V1 checkTailLimeT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_793_localLimeT4V1_20100 (h : Good p94_793_HitLimeT4quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 20100 20675 181 187 24 24 16200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V1 checkTailLimeT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeLimeT4V1 (hmint8026 : Good p94_793_HitLimeT4quotemint8026) : Block 0 21 181 187 24 24 := by
  refine Fence.use_block_bound (J:=183) (M:=16200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 20075 (by decide) (p94_793_localLimeT4V1_14575 hmint8026) ?_
  exact p94_793_localLimeT4V1_20100 hmint8026
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT0V0 : Plan := ⟨76,26⟩
def hatSageT0V0 : Strip := [(0,282096),
   (10,246208),
   (20,31696),
   (40,410147),
   (50,482526),
   (60,2040332),
   (70,5066995),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V0 : Gain.Fare.After.Paid planSageT0V0 (84+1) hatSageT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT0V0 : Tail planSageT0V0 hatSageT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT0V1 : Plan := ⟨85,26⟩
def hatSageT0V1 : Strip := [(0,280744),
   (10,239256),
   (20,25656),
   (30,14344),
   (40,164728),
   (50,550544),
   (60,447810),
   (70,5219661),
   (80,1617257),
   (90,8127825),
   (100,2705680),
   (110,434055),
   (120,681644),
   (130,736119),
   (140,945091),
   (150,1429931),
   (160,1967655),
   (180,3952000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V1 : Gain.Fare.After.Paid planSageT0V1 (89+1) hatSageT0V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT0V1 : Tail planSageT0V1 hatSageT0V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT0V2 : Plan := ⟨90,26⟩
def hatSageT0V2 : Strip := [(0,279992),
   (10,310545),
   (20,21174),
   (30,28289),
   (40,39600),
   (50,541715),
   (60,430679),
   (70,3115082),
   (80,3792924),
   (90,5547825),
   (100,5105680),
   (110,444055),
   (120,681738),
   (130,755931),
   (140,810972),
   (150,1350202),
   (160,1939475),
   (180,3844122),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V2 : Gain.Fare.After.Paid planSageT0V2 (98+1) hatSageT0V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT0V2 : Tail planSageT0V2 hatSageT0V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT0V3 : Plan := ⟨99,26⟩
def hatSageT0V3 : Strip := [(0,278639),
   (10,311104),
   (20,47875),
   (30,2382),
   (50,339639),
   (60,531569),
   (70,428065),
   (80,6012832),
   (90,1694160),
   (100,9080679),
   (110,853177),
   (120,451439),
   (130,681644),
   (140,781736),
   (150,1061183),
   (160,1996387),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V3 : Gain.Fare.After.Paid planSageT0V3 (104+1) hatSageT0V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT0V3 : Tail planSageT0V3 hatSageT0V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT1V0 : Plan := ⟨76,26⟩
def hatSageT1V0 : Strip := [(0,282096),
   (10,275597),
   (20,12678),
   (30,29629),
   (40,372074),
   (50,477192),
   (60,1965459),
   (70,5145275),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V0 : Gain.Fare.After.Paid planSageT1V0 (86+1) hatSageT1V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT1V0 : Tail planSageT1V0 hatSageT1V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT1V1 : Plan := ⟨87,26⟩
def hatSageT1V1 : Strip := [(0,280443),
   (10,310358),
   (20,16115),
   (30,33084),
   (40,99714),
   (50,547177),
   (60,435815),
   (70,4130048),
   (80,2707246),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V1 : Gain.Fare.After.Paid planSageT1V1 (96+1) hatSageT1V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT1V1 : Tail planSageT1V1 hatSageT1V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT1V2 : Plan := ⟨97,26⟩
def hatSageT1V2 : Strip := [(0,278940),
   (10,340264),
   (20,20796),
   (40,21456),
   (50,392829),
   (60,499034),
   (70,459702),
   (80,6546979),
   (90,1935825),
   (100,8465680),
   (110,638495),
   (120,504859),
   (130,671046),
   (140,839035),
   (150,1071441),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V2 : Gain.Fare.After.Paid planSageT1V2 (104+1) hatSageT1V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT1V2 : Tail planSageT1V2 hatSageT1V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT1V3 : Plan := ⟨105,26⟩
def hatSageT1V3 : Strip := [(0,277738),
   (10,386274),
   (20,55988),
   (40,18090),
   (50,145117),
   (60,553707),
   (70,406958),
   (80,3484520),
   (90,3231608),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V3 : Gain.Fare.After.Paid planSageT1V3 (115+1) hatSageT1V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT1V3 : Tail planSageT1V3 hatSageT1V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT2V0 : Plan := ⟨116,26⟩
def hatSageT2V0 : Strip := [(0,276189),
   (10,420671),
   (20,167051),
   (30,16089),
   (60,353539),
   (70,486059),
   (80,384583),
   (90,4847766),
   (100,4059878),
   (110,7985680),
   (120,602495),
   (130,542859),
   (140,663046),
   (150,869035),
   (160,1745431),
   (180,3019629),
   (200,3975800),
   (220,3568400),
   (240,4415800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V0 : Gain.Fare.After.Paid planSageT2V0 (132+1) hatSageT2V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT2V0 : Tail planSageT2V0 hatSageT2V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT2V1 : Plan := ⟨133,26⟩
def hatSageT2V1 : Strip := [(0,274220),
   (10,414581),
   (20,313216),
   (30,37983),
   (60,14562),
   (70,426010),
   (80,454951),
   (90,351023),
   (100,3675438),
   (110,6597841),
   (120,6545680),
   (130,494495),
   (140,656859),
   (150,684369),
   (160,1460304),
   (180,2574316),
   (200,3764152),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V1 : Gain.Fare.After.Paid planSageT2V1 (154+1) hatSageT2V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT2V1 : Tail planSageT2V1 hatSageT2V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT2V2 : Plan := ⟨155,26⟩
def hatSageT2V2 : Strip := [(0,271672),
   (10,402658),
   (20,345867),
   (30,139803),
   (50,31561),
   (60,8439),
   (80,320470),
   (90,517124),
   (100,315743),
   (110,849727),
   (120,8324761),
   (130,7505680),
   (140,566495),
   (150,580859),
   (160,1104564),
   (180,2193148),
   (200,3061429),
   (220,3963600),
   (240,3552849),
   (260,4443551),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V2 : Gain.Fare.After.Paid planSageT2V2 (177+1) hatSageT2V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT2V2 : Tail planSageT2V2 hatSageT2V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planSageT2V3 : Plan := ⟨178,26⟩
def hatSageT2V3 : Strip := [(0,269009),
   (10,392032),
   (20,330772),
   (30,128187),
   (90,302812),
   (100,660290),
   (110,300300),
   (120,308082),
   (130,5892092),
   (140,10270757),
   (150,744650),
   (160,807399),
   (180,1680658),
   (200,2534761),
   (220,3618199),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V3 : Gain.Fare.After.Paid planSageT2V3 (187+1) hatSageT2V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailSageT2V3 : Tail planSageT2V3 hatSageT2V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: V14CP94Depot045_T -/
@[expose] public section

/- V14NewAtlasCheckSage -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT0quotefare25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
private theorem p94_797_localSageT0V0_12350 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12350 12775 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V0_12800 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12800 13500 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V0_13525 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 13525 14650 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V0_14675 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14675 16400 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V0_16425 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 16425 16925 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT0V0 (hfare25 : Good p94_797_HitSageT0quotefare25) : Block 0 6 76 84 25 25 := by
  refine Fence.use_block_bound (J:=94) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12775 (by decide) (p94_797_localSageT0V0_12350 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_797_localSageT0V0_12800 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14650 (by decide) (p94_797_localSageT0V0_13525 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 16400 (by decide) (p94_797_localSageT0V0_14675 hfare25) ?_
  exact p94_797_localSageT0V0_16425 hfare25
private theorem p94_797_localSageT0V1_12550 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12550 12875 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V1_12900 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12900 13350 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V1_13375 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 13375 14000 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V1_14025 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14025 14850 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V1_14875 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14875 15925 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V1_15950 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 15950 16925 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT0V1 (hfare25 : Good p94_797_HitSageT0quotefare25) : Block 0 6 85 89 25 25 := by
  refine Fence.use_block_bound (J:=102) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_797_localSageT0V1_12550 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 13350 (by decide) (p94_797_localSageT0V1_12900 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_797_localSageT0V1_13375 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_797_localSageT0V1_14025 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 15925 (by decide) (p94_797_localSageT0V1_14875 hfare25) ?_
  exact p94_797_localSageT0V1_15950 hfare25
def p94_797_HitSageT0quoteafterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
private theorem p94_797_localSageT0V2_12650 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 12650 12975 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V2_13000 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 13000 13525 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V2_13550 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 13550 14375 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V2_14400 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 14400 15625 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT0V2_15650 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 15650 16925 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT0V2 (hafterQ4425 : Good p94_797_HitSageT0quoteafterQ4425) : Block 0 6 90 98 25 25 := by
  refine Fence.use_block_bound (J:=106) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12975 (by decide) (p94_797_localSageT0V2_12650 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_797_localSageT0V2_13000 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_797_localSageT0V2_13550 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 15625 (by decide) (p94_797_localSageT0V2_14400 hafterQ4425) ?_
  exact p94_797_localSageT0V2_15650 hafterQ4425
def p94_797_HitSageT0quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_797_localSageT0V3_12850 (h : Good p94_797_HitSageT0quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12850 16925 99 104 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V3 checkTailSageT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT0V3 (hmint4826 : Good p94_797_HitSageT0quotemint4826) : Block 0 6 99 104 25 25 := by
  refine Fence.use_block_bound (J:=114) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_797_localSageT0V3_12850 hmint4826
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT1quotefare25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
private theorem p94_797_localSageT1V0_14275 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14275 15000 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V0_15025 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 15025 16025 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V0_16050 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 16050 17375 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V0_17400 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 17400 18975 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V0_19000 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 19000 20675 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT1V0 (hfare25 : Good p94_797_HitSageT1quotefare25) : Block 7 21 76 86 25 25 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_797_localSageT1V0_14275 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_797_localSageT1V0_15025 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 17375 (by decide) (p94_797_localSageT1V0_16050 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 18975 (by decide) (p94_797_localSageT1V0_17400 hfare25) ?_
  exact p94_797_localSageT1V0_19000 hfare25
def p94_797_HitSageT1quoteafterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
private theorem p94_797_localSageT1V1_14275 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 14275 15800 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V1_15825 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 15825 18075 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V1_18100 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 18100 20675 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT1V1 (hafterQ4425 : Good p94_797_HitSageT1quoteafterQ4425) : Block 7 21 87 96 25 25 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15800 (by decide) (p94_797_localSageT1V1_14275 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 18075 (by decide) (p94_797_localSageT1V1_15825 hafterQ4425) ?_
  exact p94_797_localSageT1V1_18100 hafterQ4425
def p94_797_HitSageT1quotemint4526 : Quote := ⟨45,26,21,1913849697647365888,204904792633838815,675,360,66,108578846420293140480⟩
private theorem p94_797_localSageT1V2_14325 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 14325 15600 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V2_15625 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 15625 18075 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V2_18100 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 18100 20675 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT1V2 (hmint4526 : Good p94_797_HitSageT1quotemint4526) : Block 7 21 97 104 25 25 := by
  refine Fence.use_block_bound (J:=103) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15600 (by decide) (p94_797_localSageT1V2_14325 hmint4526) ?_
  refine Gain.Rapid.FareGrid.After.partition 18075 (by decide) (p94_797_localSageT1V2_15625 hmint4526) ?_
  exact p94_797_localSageT1V2_18100 hmint4526
def p94_797_HitSageT1quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_797_localSageT1V3_12750 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V3_13425 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 13425 14700 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V3_14725 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 14725 17175 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT1V3_17200 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 17200 20675 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT1V3 (hmint4826 : Good p94_797_HitSageT1quotemint4826) : Block 0 21 105 115 25 25 := by
  refine Fence.use_block_bound (J:=110) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_797_localSageT1V3_12750 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_797_localSageT1V3_13425 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 17175 (by decide) (p94_797_localSageT1V3_14725 hmint4826) ?_
  exact p94_797_localSageT1V3_17200 hmint4826
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT2quotemint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
private theorem p94_797_localSageT2V0_13025 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13025 14150 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT2V0_14175 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 14175 16600 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT2V0_16625 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 16625 20675 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT2V0 (hmint5326 : Good p94_797_HitSageT2quotemint5326) : Block 0 21 116 132 25 25 := by
  refine Fence.use_block_bound (J:=121) (M:=10600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_797_localSageT2V0_13025 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 16600 (by decide) (p94_797_localSageT2V0_14175 hmint5326) ?_
  exact p94_797_localSageT2V0_16625 hmint5326
def p94_797_HitSageT2quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_797_localSageT2V1_13425 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13425 14325 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT2V1_14350 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14350 16575 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT2V1_16600 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 16600 20675 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT2V1 (hmint6026 : Good p94_797_HitSageT2quotemint6026) : Block 0 21 133 154 25 25 := by
  refine Fence.use_block_bound (J:=137) (M:=12000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_797_localSageT2V1_13425 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 16575 (by decide) (p94_797_localSageT2V1_14350 hmint6026) ?_
  exact p94_797_localSageT2V1_16600 hmint6026
def p94_797_HitSageT2quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_797_localSageT2V2_13950 (h : Good p94_797_HitSageT2quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 13950 16025 155 177 25 25 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V2 checkTailSageT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_797_localSageT2V2_16050 (h : Good p94_797_HitSageT2quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16050 20675 155 177 25 25 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V2 checkTailSageT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT2V2 (hmint6926 : Good p94_797_HitSageT2quotemint6926) : Block 0 21 155 177 25 25 := by
  refine Fence.use_block_bound (J:=158) (M:=14000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_797_localSageT2V2_13950 hmint6926) ?_
  exact p94_797_localSageT2V2_16050 hmint6926
def p94_797_HitSageT2quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_797_localSageT2V3_14525 (h : Good p94_797_HitSageT2quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14525 20675 178 187 25 25 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V3 checkTailSageT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeSageT2V3 (hmint8026 : Good p94_797_HitSageT2quotemint8026) : Block 0 21 178 187 25 25 := by
  refine Fence.use_block_bound (J:=181) (M:=16000) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_797_localSageT2V3_14525 hmint8026
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planIceT0V0 : Plan := ⟨76,27⟩
def hatIceT0V0 : Strip := [(0,301799),
   (10,258201),
   (30,28361),
   (40,394283),
   (50,511033),
   (60,2866067),
   (70,4200256),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V0 : Gain.Fare.After.Paid planIceT0V0 (86+1) hatIceT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT0V0 : Tail planIceT0V0 hatIceT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT0V1 : Plan := ⟨87,27⟩
def hatIceT0V1 : Strip := [(0,299208),
   (10,223344),
   (20,37448),
   (40,124356),
   (50,599371),
   (60,477938),
   (70,5287052),
   (80,1511283),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V1 : Gain.Fare.After.Paid planIceT0V1 (91+1) hatIceT0V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT0V1 : Tail planIceT0V1 hatIceT0V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT0V2 : Plan := ⟨92,27⟩
def hatIceT0V2 : Strip := [(0,298743),
   (10,298077),
   (20,3180),
   (40,16677),
   (50,570013),
   (60,468133),
   (70,3381649),
   (80,3523528),
   (90,4515825),
   (100,6065680),
   (110,458495),
   (120,694859),
   (130,706369),
   (140,838389),
   (150,1240167),
   (160,1968695),
   (180,3791521),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V2 : Gain.Fare.After.Paid planIceT0V2 (98+1) hatIceT0V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT0V2 : Tail planIceT0V2 hatIceT0V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT0V3 : Plan := ⟨99,27⟩
def hatIceT0V3 : Strip := [(0,297406),
   (10,361346),
   (20,21248),
   (40,26242),
   (50,314486),
   (60,544403),
   (70,452086),
   (80,6525532),
   (90,1103516),
   (100,9080679),
   (110,853177),
   (120,451439),
   (130,681644),
   (140,781736),
   (150,1061183),
   (160,1996387),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V3 : Gain.Fare.After.Paid planIceT0V3 (109+1) hatIceT0V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT0V3 : Tail planIceT0V3 hatIceT0V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT0 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_799_quoteafterQ4226 : Quote := ⟨42,26,37,991512493961888384,264134881209659798,713,341,73,67523562036997439488⟩
private theorem p94_799_localIceT0V0_12325 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12325 12725 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V0_12750 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V0_13425 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 13425 14500 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V0_14525 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 14525 16225 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V0_16250 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 16250 18750 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V0_18775 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 18775 20675 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT0V0 (hafterQ4226 : Good p94_799_quoteafterQ4226) : Block 0 21 76 86 26 26 := by
  refine use_block (J:=93) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_799_localIceT0V0_12325 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_799_localIceT0V0_12750 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 14500 (by decide) (p94_799_localIceT0V0_13425 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 16225 (by decide) (p94_799_localIceT0V0_14525 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 18750 (by decide) (p94_799_localIceT0V0_16250 hafterQ4226) ?_
  exact p94_799_localIceT0V0_18775 hafterQ4226
private theorem p94_799_localIceT0V1_12375 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12375 12925 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_12950 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12950 13750 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_13775 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 13775 14875 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_14900 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 14900 16325 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_16350 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 16350 18000 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_18025 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 18025 19700 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V1_19725 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 19725 20675 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT0V1 (hafterQ4226 : Good p94_799_quoteafterQ4226) : Block 0 21 87 91 26 26 := by
  refine use_block (J:=95) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_799_localIceT0V1_12375 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_799_localIceT0V1_12950 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_799_localIceT0V1_13775 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_799_localIceT0V1_14900 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 18000 (by decide) (p94_799_localIceT0V1_16350 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 19700 (by decide) (p94_799_localIceT0V1_18025 hafterQ4226) ?_
  exact p94_799_localIceT0V1_19725 hafterQ4226
def p94_799_quoteafterQ4326 : Quote := ⟨43,26,32,1222096794883257856,246575695794587414,702,345,71,74625077048150999040⟩
private theorem p94_799_localIceT0V2_12500 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 12500 12875 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_12900 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 12900 13475 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_13500 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 13500 14375 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_14400 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 14400 15650 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_15675 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 15675 17325 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_17350 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 17350 19300 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V2_19325 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 19325 20675 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT0V2 (hafterQ4326 : Good p94_799_quoteafterQ4326) : Block 0 21 92 98 26 26 := by
  refine use_block (J:=100) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_799_localIceT0V2_12500 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_799_localIceT0V2_12900 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_799_localIceT0V2_13500 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_799_localIceT0V2_14400 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 17325 (by decide) (p94_799_localIceT0V2_15675 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 19300 (by decide) (p94_799_localIceT0V2_17350 hafterQ4326) ?_
  exact p94_799_localIceT0V2_19325 hafterQ4326
def p94_799_quotemint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
private theorem p94_799_localIceT0V3_12650 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 12650 13050 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V3_13075 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 13075 14050 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V3_14075 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 14075 16425 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_799_localIceT0V3_16450 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 16450 20675 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT0V3 (hmint4626 : Good p94_799_quotemint4626) : Block 0 21 99 109 26 26 := by
  refine use_block (J:=106) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_799_localIceT0V3_12650 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_799_localIceT0V3_13075 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 16425 (by decide) (p94_799_localIceT0V3_14075 hmint4626) ?_
  exact p94_799_localIceT0V3_16450 hmint4626
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planIceT1V0 : Plan := ⟨110,27⟩
def hatIceT1V0 : Strip := [(0,295751),
   (10,437542),
   (20,106707),
   (30,8396),
   (40,31604),
   (50,6400),
   (60,536831),
   (70,421992),
   (80,1884708),
   (90,4830069),
   (100,5547825),
   (110,5105680),
   (120,444055),
   (130,681738),
   (140,755931),
   (150,810972),
   (160,1897878),
   (180,3235921),
   (200,3864800),
   (220,3790400),
   (240,4304800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V0 : Gain.Fare.After.Paid planIceT1V0 (128+1) hatIceT1V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT1V0 : Tail planIceT1V0 hatIceT1V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT1V1 : Plan := ⟨129,27⟩
def hatIceT1V1 : Strip := [(0,292895),
   (10,440833),
   (20,260177),
   (30,6095),
   (60,34112),
   (70,570937),
   (80,403348),
   (90,381793),
   (100,6059759),
   (110,6173876),
   (120,4625680),
   (130,442055),
   (140,681644),
   (150,752119),
   (160,1520057),
   (180,2624620),
   (200,3870000),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V1 : Gain.Fare.After.Paid planIceT1V1 (150+1) hatIceT1V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT1V1 : Tail planIceT1V1 hatIceT1V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT1V2 : Plan := ⟨151,27⟩
def hatIceT1V2 : Strip := [(0,289588),
   (10,427162),
   (20,298232),
   (30,25018),
   (60,30040),
   (70,9960),
   (80,535747),
   (90,454003),
   (100,350863),
   (110,3878142),
   (120,7293070),
   (130,5585680),
   (140,446055),
   (150,685739),
   (160,1156124),
   (180,2271148),
   (200,3203429),
   (220,3889600),
   (240,3700849),
   (260,4369551),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V2 : Gain.Fare.After.Paid planIceT1V2 (167+1) hatIceT1V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT1V2 : Tail planIceT1V2 hatIceT1V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planIceT1V3 : Plan := ⟨168,27⟩
def hatIceT1V3 : Strip := [(0,287033),
   (10,417966),
   (20,345298),
   (30,109703),
   (40,39831),
   (50,169),
   (80,400),
   (90,649365),
   (100,401285),
   (110,319458),
   (120,2569834),
   (130,9999483),
   (140,4145680),
   (150,440055),
   (160,1055704),
   (180,1929115),
   (200,2635421),
   (220,3894200),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V3 : Gain.Fare.After.Paid planIceT1V3 (187+1) hatIceT1V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailIceT1V3 : Tail planIceT1V3 hatIceT1V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT1 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_801_quotemint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
private theorem p94_801_localIceT1V0_12925 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 12925 13750 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V0_13775 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13775 15875 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V0_15900 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 15900 20675 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT1V0 (hmint5126 : Good p94_801_quotemint5126) : Block 0 21 110 128 26 26 := by
  refine use_block (J:=117) (M:=10200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_801_localIceT1V0_12925 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 15875 (by decide) (p94_801_localIceT1V0_13775 hmint5126) ?_
  exact p94_801_localIceT1V0_15900 hmint5126
def p94_801_quotemint5626 : Quote := ⟨56,26,15,2144433998568735488,126348306019882293,606,380,54,179016253641247195136⟩
private theorem p94_801_localIceT1V1_13375 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 13375 14600 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V1_14625 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 14625 17200 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V1_17225 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 17225 20675 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT1V1 (hmint5626 : Good p94_801_quotemint5626) : Block 0 21 129 150 26 26 := by
  refine use_block (J:=135) (M:=11800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14600 (by decide) (p94_801_localIceT1V1_13375 hmint5626) ?_
  refine Gain.Rapid.FareGrid.After.partition 17200 (by decide) (p94_801_localIceT1V1_14625 hmint5626) ?_
  exact p94_801_localIceT1V1_17225 hmint5626
def p94_801_quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_801_localIceT1V2_13900 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13900 15175 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V2_15200 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 15200 17725 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V2_17750 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 17750 20675 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT1V2 (hmint6026 : Good p94_801_quotemint6026) : Block 0 21 151 167 26 26 := by
  refine use_block (J:=156) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15175 (by decide) (p94_801_localIceT1V2_13900 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 17725 (by decide) (p94_801_localIceT1V2_15200 hmint6026) ?_
  exact p94_801_localIceT1V2_17750 hmint6026
def p94_801_quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_801_localIceT1V3_14300 (h : Good p94_801_quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14300 16625 168 187 26 26 15200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V3 checkTailIceT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_801_localIceT1V3_16650 (h : Good p94_801_quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16650 20675 168 187 26 26 15200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V3 checkTailIceT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeIceT1V3 (hmint6926 : Good p94_801_quotemint6926) : Block 0 21 168 187 26 26 := by
  refine use_block (J:=172) (M:=15200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16625 (by decide) (p94_801_localIceT1V3_14300 hmint6926) ?_
  exact p94_801_localIceT1V3_16650 hmint6926
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasAfterQ4226Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4226
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_807_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4226
end

/- V14NewAtlasAfterQ4226 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_808_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4226 : Quote := ⟨42,26,37,991512493961888384,264134881209659798,713,341,73,67523562036997439488⟩
theorem afterQ4226_ok : Good afterQ4226 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_808_use_entries (q:=afterQ4226) (h:=665) (by decide +kernel) Acc.AfterQ4226.trialOK_here Acc.AfterQ4226.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasAfterQ4326Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4326
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_814_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4326
end

/- V14NewAtlasAfterQ4326 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_815_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4326 : Quote := ⟨43,26,32,1222096794883257856,246575695794587414,702,345,71,74625077048150999040⟩
theorem afterQ4326_ok : Good afterQ4326 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_815_use_entries (q:=afterQ4326) (h:=655) (by decide +kernel) Acc.AfterQ4326.trialOK_here Acc.AfterQ4326.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasHitIceProved -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneIceT0V0 : Block 0 21 76 86 26 26 := removeIceT0V0 afterQ4226_ok
theorem doneIceT0V1 : Block 0 21 87 91 26 26 := removeIceT0V1 afterQ4226_ok
theorem doneIceT0V2 : Block 0 21 92 98 26 26 := removeIceT0V2 afterQ4326_ok
theorem doneIceT0V3 : Block 0 21 99 109 26 26 := removeIceT0V3 Gain.Second.Risk27.mint4626_ok
theorem doneIceT1V0 : Block 0 21 110 128 26 26 := removeIceT1V0 Gain.Second.Risk27.mint5126_ok
theorem doneIceT1V1 : Block 0 21 129 150 26 26 := removeIceT1V1 Gain.Second.Risk27.mint5626_ok
theorem doneIceT1V2 : Block 0 21 151 167 26 26 := removeIceT1V2 Gain.Second.Risk27.mint6026_ok
theorem doneIceT1V3 : Block 0 21 168 187 26 26 := removeIceT1V3 Gain.Second.Risk27.mint6926_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude26 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 26) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h1 : i-j ≤ 109
  · by_cases h2 : i-j ≤ 91
    · by_cases h3 : i-j ≤ 86
      · exact doneIceT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneIceT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 98
    · exact doneIceT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneIceT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 150
  · by_cases h2 : i-j ≤ 128
    · exact doneIceT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneIceT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 167
  · exact doneIceT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneIceT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce26 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 26 := by
  have hu := below hg
  exact lt_of_not_ge fun h => exclude26 hp he hg hn (by omega)

def Left26 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 4),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left26 (hp : p.σ=5) : Remaining p true ↔ Left26 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce26 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- V14NewAtlasAfterQ4425Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4425
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_822_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4425
end

/- V14NewAtlasAfterQ4425 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_823_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
theorem afterQ4425_ok : Good afterQ4425 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_823_use_entries (q:=afterQ4425) (h:=645) (by decide +kernel) Acc.AfterQ4425.trialOK_here Acc.AfterQ4425.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end
end

/- Source module: V14CP94Depot042_T -/
@[expose] public section

/- V14NewAtlasAfterQ4423Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4423
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_775_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4423
end

/- V14NewAtlasAfterQ4423 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_776_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
theorem afterQ4423_ok : Good afterQ4423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_776_use_entries (q:=afterQ4423) (h:=645) (by decide +kernel) Acc.AfterQ4423.trialOK_here Acc.AfterQ4423.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasHitAshT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT0V0 : Plan := ⟨76,24⟩
def hatAshT0V0 : Strip := [(0,249908),
   (10,229454),
   (20,5768),
   (30,34870),
   (40,407270),
   (50,426261),
   (60,477493),
   (70,6728976),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V0 : Gain.Fare.After.Paid planAshT0V0 (79+1) hatAshT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT0V0 : Tail planAshT0V0 hatAshT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT0V1 : Plan := ⟨80,24⟩
def hatAshT0V1 : Strip := [(0,249560),
   (10,264846),
   (20,29068),
   (30,16526),
   (40,275930),
   (50,463442),
   (60,396975),
   (70,5306789),
   (80,2271508),
   (90,9301921),
   (100,973556),
   (110,447439),
   (120,681644),
   (130,756953),
   (140,1059368),
   (150,1428875),
   (160,2117400),
   (180,3998000),
   (200,3560400),
   (220,4399800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V1 : Gain.Fare.After.Paid planAshT0V1 (85+1) hatAshT0V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT0V1 : Tail planAshT0V1 hatAshT0V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT0V2 : Plan := ⟨86,24⟩
def hatAshT0V2 : Strip := [(0,249038),
   (10,264988),
   (20,5974),
   (30,34376),
   (40,144079),
   (50,514208),
   (60,389767),
   (70,3192807),
   (80,3764763),
   (90,7611825),
   (100,3185680),
   (110,436055),
   (120,681644),
   (130,740119),
   (140,915091),
   (150,1419931),
   (160,1954455),
   (180,3935200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V2 : Gain.Fare.After.Paid planAshT0V2 (88+1) hatAshT0V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT0V2 : Tail planAshT0V2 hatAshT0V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT0V3 : Plan := ⟨89,24⟩
def hatAshT0V3 : Strip := [(0,248777),
   (10,265059),
   (20,6164),
   (40,114096),
   (50,519399),
   (60,387769),
   (70,2195493),
   (80,4823243),
   (90,6063825),
   (100,4625680),
   (110,442055),
   (120,681644),
   (130,752119),
   (140,830579),
   (150,1378955),
   (160,1935143),
   (180,3870000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V3 : Gain.Fare.After.Paid planAshT0V3 (89+1) hatAshT0V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT0V3 : Tail planAshT0V3 hatAshT0V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT1V0 : Plan := ⟨90,24⟩
def hatAshT1V0 : Strip := [(0,248690),
   (10,265083),
   (20,6227),
   (30,17377),
   (40,76926),
   (50,519994),
   (60,385919),
   (70,1833353),
   (80,5206431),
   (90,5547825),
   (100,5105680),
   (110,444055),
   (120,681738),
   (130,755931),
   (140,810972),
   (150,1350202),
   (160,1939475),
   (180,3844122),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V0 : Gain.Fare.After.Paid planAshT1V0 (90+1) hatAshT1V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT1V0 : Tail planAshT1V0 hatAshT1V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT1V1 : Plan := ⟨91,24⟩
def hatAshT1V1 : Strip := [(0,248603),
   (10,295697),
   (20,15700),
   (40,50137),
   (50,535184),
   (60,383056),
   (70,1291110),
   (80,5740513),
   (90,5031825),
   (100,5585680),
   (110,446055),
   (120,685739),
   (130,751929),
   (140,808389),
   (150,1299906),
   (160,1952287),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V1 : Gain.Fare.After.Paid planAshT1V1 (93+1) hatAshT1V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT1V1 : Tail planAshT1V1 hatAshT1V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT1V2 : Plan := ⟨94,24⟩
def hatAshT1V2 : Strip := [(0,248342),
   (10,295646),
   (20,16012),
   (40,29510),
   (50,504514),
   (60,405573),
   (70,389241),
   (80,6425088),
   (90,3729899),
   (100,7025680),
   (110,530495),
   (120,618859),
   (130,663729),
   (140,895669),
   (150,1132655),
   (160,1993003),
   (180,3736085),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V2 : Gain.Fare.After.Paid planAshT1V2 (95+1) hatAshT1V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT1V2 : Tail planAshT1V2 hatAshT1V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT1V3 : Plan := ⟨96,24⟩
def hatAshT1V3 : Strip := [(0,248168),
   (10,295612),
   (20,16220),
   (40,19812),
   (50,445358),
   (60,434858),
   (70,386757),
   (80,5775697),
   (90,3389343),
   (100,7985680),
   (110,602495),
   (120,542859),
   (130,663046),
   (140,869035),
   (150,1081913),
   (160,2005092),
   (180,3678055),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V3 : Gain.Fare.After.Paid planAshT1V3 (96+1) hatAshT1V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT1V3 : Tail planAshT1V3 hatAshT1V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT2V0 : Plan := ⟨97,24⟩
def hatAshT2V0 : Strip := [(0,248081),
   (10,295595),
   (20,16324),
   (40,38803),
   (50,393035),
   (60,447964),
   (70,384466),
   (80,5429489),
   (90,3242068),
   (100,8465680),
   (110,638495),
   (120,504859),
   (130,671046),
   (140,839035),
   (150,1071441),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT2V0 : Gain.Fare.After.Paid planAshT2V0 (97+1) hatAshT2V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT2V0 : Tail planAshT2V0 hatAshT2V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT2V1 : Plan := ⟨98,24⟩
def hatAshT2V1 : Strip := [(0,247993),
   (10,343329),
   (20,48678),
   (30,8285),
   (40,31715),
   (50,333430),
   (60,463751),
   (70,375974),
   (80,4589704),
   (90,3609155),
   (100,8802319),
   (110,744650),
   (120,467876),
   (130,679046),
   (140,809035),
   (150,1064200),
   (160,2002661),
   (180,3618199),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT2V1 : Gain.Fare.After.Paid planAshT2V1 (104+1) hatAshT2V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT2V1 : Tail planAshT2V1 hatAshT2V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT2V2 : Plan := ⟨76,24⟩
def hatAshT2V2 : Strip := [(0,249908),
   (10,233224),
   (20,36868),
   (40,406947),
   (50,425282),
   (60,441780),
   (70,6765991),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT2V2 : Gain.Fare.After.Paid planAshT2V2 (80+1) hatAshT2V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT2V2 : Tail planAshT2V2 hatAshT2V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT2V3 : Plan := ⟨81,24⟩
def hatAshT2V3 : Strip := [(0,249473),
   (10,322706),
   (20,27821),
   (30,5788),
   (40,246193),
   (50,454324),
   (60,391342),
   (70,4695205),
   (80,2567792),
   (90,9407921),
   (100,1151556),
   (110,443439),
   (120,681644),
   (130,738369),
   (140,1048910),
   (150,1447543),
   (160,2065974),
   (180,3994000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT2V3 : Gain.Fare.After.Paid planAshT2V3 (90+1) hatAshT2V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT2V3 : Tail planAshT2V3 hatAshT2V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT3Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT3V0 : Plan := ⟨91,24⟩
def hatAshT3V0 : Strip := [(0,248603),
   (10,295697),
   (20,15700),
   (30,26697),
   (40,42103),
   (50,516042),
   (60,381890),
   (70,1249519),
   (80,5783749),
   (90,5031825),
   (100,5585680),
   (110,446055),
   (120,685739),
   (130,751929),
   (140,808389),
   (150,1299906),
   (160,1952287),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V0 : Gain.Fare.After.Paid planAshT3V0 (94+1) hatAshT3V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT3V0 : Tail planAshT3V0 hatAshT3V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT3V1 : Plan := ⟨95,24⟩
def hatAshT3V1 : Strip := [(0,248255),
   (10,321803),
   (20,29942),
   (30,1687),
   (40,38313),
   (50,419862),
   (60,414834),
   (70,383979),
   (80,5960317),
   (90,3708833),
   (100,7505680),
   (110,566495),
   (120,580859),
   (130,656111),
   (140,896905),
   (150,1098069),
   (160,2000655),
   (180,3707401),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V1 : Gain.Fare.After.Paid planAshT3V1 (99+1) hatAshT3V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT3V1 : Tail planAshT3V1 hatAshT3V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT3V2 : Plan := ⟨100,24⟩
def hatAshT3V2 : Strip := [(0,247819),
   (10,340362),
   (20,51819),
   (50,301470),
   (60,498928),
   (70,374534),
   (80,3974493),
   (90,3485219),
   (100,9301921),
   (110,973556),
   (120,447439),
   (130,681644),
   (140,756953),
   (150,1059368),
   (160,1988475),
   (180,3556000),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V2 : Gain.Fare.After.Paid planAshT3V2 (104+1) hatAshT3V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT3V2 : Tail planAshT3V2 hatAshT3V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT3V3 : Plan := ⟨76,24⟩
def hatAshT3V3 : Strip := [(0,146489),
   (5,206838),
   (10,155991),
   (15,10682),
   (35,11186),
   (40,271141),
   (45,252587),
   (50,196581),
   (55,198831),
   (60,202134),
   (65,208147),
   (70,6699393),
   (85,4903650),
   (90,5416350),
   (95,235011),
   (100,484989),
   (110,387119),
   (115,311480),
   (120,353210),
   (125,308191),
   (130,510647),
   (135,408586),
   (140,502361),
   (145,750518),
   (150,836466),
   (155,230622),
   (160,2240800),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V3 : Gain.Fare.After.Paid planAshT3V3 (81+1) hatAshT3V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT3V3 : Tail planAshT3V3 hatAshT3V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT4Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT4V0 : Plan := ⟨82,24⟩
def hatAshT4V0 : Strip := [(0,146358),
   (5,206056),
   (10,178058),
   (15,66364),
   (20,3164),
   (40,28800),
   (45,368093),
   (50,194871),
   (55,192116),
   (60,194651),
   (65,198266),
   (70,1780907),
   (75,5002296),
   (85,173289),
   (90,8685072),
   (95,1484407),
   (100,477475),
   (105,219757),
   (115,659119),
   (120,71480),
   (125,561210),
   (130,218838),
   (135,469853),
   (140,518233),
   (145,543931),
   (150,874240),
   (155,605812),
   (160,1730084),
   (180,3987200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V0 : Gain.Fare.After.Paid planAshT4V0 (90+1) hatAshT4V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT4V0 : Tail planAshT4V0 hatAshT4V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT4V1 : Plan := ⟨91,24⟩
def hatAshT4V1 : Strip := [(0,146162),
   (5,204881),
   (10,177557),
   (15,31400),
   (30,13395),
   (35,26605),
   (45,57600),
   (50,392395),
   (55,189693),
   (60,190856),
   (65,192377),
   (70,196042),
   (75,1914575),
   (80,4826462),
   (90,801289),
   (95,8461072),
   (100,1092407),
   (105,525475),
   (110,159757),
   (115,47119),
   (120,632881),
   (125,58599),
   (130,613210),
   (135,218838),
   (140,425853),
   (145,546233),
   (150,579499),
   (155,894583),
   (160,1504995),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V1 : Gain.Fare.After.Paid planAshT4V1 (94+1) hatAshT4V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT4V1 : Tail planAshT4V1 hatAshT4V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT4V2 : Plan := ⟨95,24⟩
def hatAshT4V2 : Strip := [(0,146075),
   (5,204359),
   (10,177334),
   (15,32232),
   (35,15243),
   (40,24757),
   (50,322411),
   (55,273517),
   (60,188167),
   (65,190035),
   (70,193288),
   (75,197629),
   (80,5370853),
   (85,1224100),
   (95,5935650),
   (100,4384350),
   (105,307011),
   (110,412989),
   (120,455119),
   (125,251480),
   (130,405210),
   (135,250321),
   (140,566387),
   (145,410716),
   (150,502361),
   (155,780701),
   (160,1610304),
   (180,3707401),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V2 : Gain.Fare.After.Paid planAshT4V2 (96+1) hatAshT4V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT4V2 : Tail planAshT4V2 hatAshT4V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT4V3 : Plan := ⟨99,24⟩
def hatAshT4V3 : Strip := [(0,145988),
   (5,203836),
   (10,189081),
   (15,61095),
   (30,17603),
   (35,22397),
   (50,120000),
   (55,391512),
   (60,183599),
   (65,186295),
   (70,189315),
   (75,191308),
   (80,2121321),
   (85,4536650),
   (95,2172530),
   (100,7782590),
   (105,423648),
   (110,621475),
   (115,39757),
   (120,183119),
   (125,496881),
   (130,186408),
   (135,493592),
   (140,330647),
   (145,408586),
   (150,513338),
   (155,687105),
   (160,1652834),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V3 : Gain.Fare.After.Paid planAshT4V3 (102+1) hatAshT4V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT4V3 : Tail planAshT4V3 hatAshT4V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT5Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT5V0 : Plan := ⟨103,24⟩
def hatAshT5V0 : Strip := [(0,145901),
   (5,203314),
   (10,188478),
   (15,62307),
   (35,19191),
   (40,20809),
   (50,4800),
   (55,417499),
   (60,229795),
   (65,185391),
   (70,186082),
   (75,188410),
   (80,192879),
   (85,5514515),
   (90,1000629),
   (100,7999650),
   (105,2331118),
   (110,429475),
   (115,279757),
   (125,591119),
   (130,131480),
   (135,509210),
   (140,218838),
   (145,513853),
   (150,490233),
   (155,513043),
   (160,1702851),
   (180,3469373),
   (200,3621600),
   (220,4276850),
   (240,4061550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V0 : Gain.Fare.After.Paid planAshT5V0 (104+1) hatAshT5V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT5V0 : Tail planAshT5V0 hatAshT5V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT5V1 : Plan := ⟨105,24⟩
def hatAshT5V1 : Strip := [(0,247384),
   (10,342494),
   (20,50122),
   (40,31778),
   (50,156981),
   (60,548771),
   (70,367013),
   (80,2127810),
   (90,4687647),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V1 : Gain.Fare.After.Paid planAshT5V1 (108+1) hatAshT5V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT5V1 : Tail planAshT5V1 hatAshT5V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT5V2 : Plan := ⟨109,24⟩
def hatAshT5V2 : Strip := [(0,247036),
   (10,358695),
   (20,74269),
   (30,19633),
   (40,20367),
   (50,44000),
   (60,570188),
   (70,358739),
   (80,471783),
   (90,6395290),
   (100,6063825),
   (110,4625680),
   (120,442055),
   (130,681644),
   (140,752119),
   (150,830579),
   (160,1911527),
   (180,3272571),
   (200,3837600),
   (220,3844849),
   (240,4277551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V2 : Gain.Fare.After.Paid planAshT5V2 (114+1) hatAshT5V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT5V2 : Tail planAshT5V2 hatAshT5V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT5V3 : Plan := ⟨115,24⟩
def hatAshT5V3 : Strip := [(0,246514),
   (10,369375),
   (20,104268),
   (30,39843),
   (60,442679),
   (70,438082),
   (80,355690),
   (90,4213323),
   (100,5318051),
   (110,7505680),
   (120,566495),
   (130,580859),
   (140,656111),
   (150,896905),
   (160,1744696),
   (180,3061429),
   (200,3963600),
   (220,3592850),
   (240,4403550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V3 : Gain.Fare.After.Paid planAshT5V3 (121+1) hatAshT5V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT5V3 : Tail planAshT5V3 hatAshT5V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT6Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT6V0 : Plan := ⟨122,24⟩
def hatAshT6V0 : Strip := [(0,245905),
   (10,376195),
   (20,177900),
   (40,10635),
   (50,29365),
   (60,193696),
   (70,542507),
   (80,341650),
   (90,1365980),
   (100,5362811),
   (110,9513921),
   (120,1329556),
   (130,439439),
   (140,681644),
   (150,734369),
   (160,1749682),
   (180,2757545),
   (200,3987200),
   (220,3519999),
   (240,4440001),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V0 : Gain.Fare.After.Paid planAshT6V0 (130+1) hatAshT6V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT6V0 : Tail planAshT6V0 hatAshT6V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT6V1 : Plan := ⟨131,24⟩
def hatAshT6V1 : Strip := [(0,245121),
   (10,372409),
   (20,250254),
   (30,12216),
   (50,31325),
   (60,8675),
   (70,548721),
   (80,377670),
   (90,331766),
   (100,3663039),
   (110,7750629),
   (120,5585680),
   (130,446055),
   (140,685739),
   (150,751929),
   (160,1458342),
   (180,2602240),
   (200,3818190),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V1 : Gain.Fare.After.Paid planAshT6V1 (141+1) hatAshT6V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT6V1 : Tail planAshT6V1 hatAshT6V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT6V2 : Plan := ⟨142,24⟩
def hatAshT6V2 : Strip := [(0,244164),
   (10,367779),
   (20,278775),
   (30,29282),
   (40,14535),
   (50,25465),
   (70,171838),
   (80,594651),
   (90,315278),
   (100,322733),
   (110,5466415),
   (120,10329650),
   (130,1329556),
   (140,439439),
   (150,681644),
   (160,1246932),
   (180,2484569),
   (200,3497295),
   (220,3576800),
   (240,4326400),
   (260,4056800),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V2 : Gain.Fare.After.Paid planAshT6V2 (151+1) hatAshT6V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT6V2 : Tail planAshT6V2 hatAshT6V2 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT6V3 : Plan := ⟨152,24⟩
def hatAshT6V3 : Strip := [(0,243294),
   (10,364284),
   (20,260590),
   (30,51832),
   (80,574996),
   (90,416541),
   (100,313609),
   (110,2094360),
   (120,8756319),
   (130,6065680),
   (140,458495),
   (150,694859),
   (160,1125564),
   (180,2247948),
   (200,3171629),
   (220,3911800),
   (240,3656399),
   (260,4391801),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V3 : Gain.Fare.After.Paid planAshT6V3 (155+1) hatAshT6V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT6V3 : Tail planAshT6V3 hatAshT6V3 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT7Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT7V0 : Plan := ⟨156,24⟩
def hatAshT7V0 : Strip := [(0,242946),
   (10,362956),
   (20,320217),
   (30,163474),
   (40,30407),
   (80,324310),
   (90,525292),
   (100,292197),
   (110,299746),
   (120,7434689),
   (130,9001271),
   (140,602495),
   (150,542859),
   (160,1097564),
   (180,2179948),
   (200,3019629),
   (220,3975800),
   (240,3528399),
   (260,4455801),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V0 : Gain.Fare.After.Paid planAshT7V0 (171+1) hatAshT7V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT7V0 : Tail planAshT7V0 hatAshT7V0 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT7V1 : Plan := ⟨172,24⟩
def hatAshT7V1 : Strip := [(0,241553),
   (10,357644),
   (20,311233),
   (30,129570),
   (60,38580),
   (70,1420),
   (90,523903),
   (100,450708),
   (110,286481),
   (120,293397),
   (130,10007706),
   (140,6499310),
   (150,458495),
   (160,1048044),
   (180,1811656),
   (200,2588779),
   (220,3791521),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V1 : Gain.Fare.After.Paid planAshT7V1 (177+1) hatAshT7V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT7V1 : Tail planAshT7V1 hatAshT7V1 := Gain.Fare.After.last_ok (by decide +kernel)
def planAshT7V2 : Plan := ⟨178,24⟩
def hatAshT7V2 : Strip := [(0,241031),
   (10,355652),
   (20,308679),
   (30,205844),
   (40,35472),
   (50,13322),
   (90,263454),
   (100,641528),
   (110,273569),
   (120,278783),
   (130,4103624),
   (140,12133375),
   (150,744650),
   (160,807399),
   (180,1680658),
   (200,2534761),
   (220,3618199),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V2 : Gain.Fare.After.Paid planAshT7V2 (187+1) hatAshT7V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailAshT7V2 : Tail planAshT7V2 hatAshT7V2 := Gain.Fare.After.last_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: V14CP94Depot043 -/
@[expose] public section

/- V14NewAtlasCheckAsh -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT0V0_12600 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12600 13075 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V0_13100 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13100 13850 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V0_13875 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 15000 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V0_15025 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15025 16425 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT0V0 (hfare24 : Good p94_785_HitAshT0quotefare24) : Block 0 4 76 79 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13075 (by decide) (p94_785_localAshT0V0_12600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13850 (by decide) (p94_785_localAshT0V0_13100 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_785_localAshT0V0_13875 hfare24) ?_
  exact p94_785_localAshT0V0_15025 hfare24
def p94_785_HitAshT0quotefare23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
private theorem p94_785_localAshT0V1_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12950 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V1_12975 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12975 13500 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V1_13525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13525 14300 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V1_14325 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14325 15400 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V1_15425 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15425 16425 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT0V1 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 80 85 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT0V1_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_785_localAshT0V1_12975 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_785_localAshT0V1_13525 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15400 (by decide) (p94_785_localAshT0V1_14325 hfare23) ?_
  exact p94_785_localAshT0V1_15425 hfare23
private theorem p94_785_localAshT0V2_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12800 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_12825 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12825 13100 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_13125 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13125 13500 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_13525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13525 14025 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_14050 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14050 14700 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_14725 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14725 15500 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V2_15525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15525 16425 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT0V2 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 86 88 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_785_localAshT0V2_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_785_localAshT0V2_12825 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_785_localAshT0V2_13125 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_785_localAshT0V2_13525 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_785_localAshT0V2_14050 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15500 (by decide) (p94_785_localAshT0V2_14725 hfare23) ?_
  exact p94_785_localAshT0V2_15525 hfare23
private theorem p94_785_localAshT0V3_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12875 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_12900 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12900 13275 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_13300 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13300 13775 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_13800 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13800 14400 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_14425 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14425 15150 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_15175 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15175 15950 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT0V3_15975 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15975 16425 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT0V3 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 89 89 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_785_localAshT0V3_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13275 (by decide) (p94_785_localAshT0V3_12900 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13775 (by decide) (p94_785_localAshT0V3_13300 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT0V3_13800 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_785_localAshT0V3_14425 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_785_localAshT0V3_15175 hfare23) ?_
  exact p94_785_localAshT0V3_15975 hfare23
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT1quotefare23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
private theorem p94_785_localAshT1V0_12600 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12700 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_12725 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12725 12850 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_12875 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12875 13050 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_13075 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13075 13300 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_13325 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13325 13600 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_13625 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13625 13975 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_14000 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14000 14400 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_14425 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14425 14875 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_14900 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14900 15400 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_15425 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15425 15925 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V0_15950 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15950 16425 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT1V0 (hfare23 : Good p94_785_HitAshT1quotefare23) : Block 0 4 90 90 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_785_localAshT1V0_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V0_12725 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_785_localAshT1V0_12875 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_785_localAshT1V0_13075 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13600 (by decide) (p94_785_localAshT1V0_13325 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13975 (by decide) (p94_785_localAshT1V0_13625 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT1V0_14000 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_785_localAshT1V0_14425 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15400 (by decide) (p94_785_localAshT1V0_14900 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15925 (by decide) (p94_785_localAshT1V0_15425 hfare23) ?_
  exact p94_785_localAshT1V0_15950 hfare23
def p94_785_HitAshT1quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT1V1_12625 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12625 13050 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V1_13075 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13075 13675 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V1_13700 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13700 14500 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT1quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT1V1_14525 (h : Good p94_785_HitAshT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14525 15625 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V1_15650 (h : Good p94_785_HitAshT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15650 16425 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT1V1 (hafterQ4423 : Good p94_785_HitAshT1quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT1quoteafterQ4424) : Block 0 4 91 93 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_785_localAshT1V1_12625 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_785_localAshT1V1_13075 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 14500 (by decide) (p94_785_localAshT1V1_13700 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15625 (by decide) (p94_785_localAshT1V1_14525 hafterQ4424) ?_
  exact p94_785_localAshT1V1_15650 hafterQ4424
private theorem p94_785_localAshT1V2_12675 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12675 12850 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V2_12875 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12875 13125 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT1quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT1V2_13150 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13150 13775 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V2_13800 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13800 15350 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V2_15375 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 15375 16425 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT1V2 (hafterQ4423 : Good p94_785_HitAshT1quoteafterQ4423) (hmint4523 : Good p94_785_HitAshT1quotemint4523) : Block 0 4 94 95 23 23 := by
  refine Fence.use_block_bound (J:=107) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V2_12675 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13125 (by decide) (p94_785_localAshT1V2_12875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13775 (by decide) (p94_785_localAshT1V2_13150 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_785_localAshT1V2_13800 hmint4523) ?_
  exact p94_785_localAshT1V2_15375 hmint4523
private theorem p94_785_localAshT1V3_12725 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12725 12850 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V3_12875 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12875 13200 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V3_13225 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13225 14025 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT1quotemint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
private theorem p94_785_localAshT1V3_14050 (h : Good p94_785_HitAshT1quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 14050 16350 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT1V3_16375 (h : Good p94_785_HitAshT1quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 16375 16425 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT1V3 (hmint4523 : Good p94_785_HitAshT1quotemint4523) (hmint4623 : Good p94_785_HitAshT1quotemint4623) : Block 0 4 96 96 23 23 := by
  refine Fence.use_block_bound (J:=109) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V3_12725 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13200 (by decide) (p94_785_localAshT1V3_12875 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_785_localAshT1V3_13225 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 16350 (by decide) (p94_785_localAshT1V3_14050 hmint4623) ?_
  exact p94_785_localAshT1V3_16375 hmint4623
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT2quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT2V0_12750 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12750 12775 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V0_12800 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12800 12900 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V0_12925 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12925 13200 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V0_13225 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13225 13875 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT2quotemint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
private theorem p94_785_localAshT2V0_13900 (h : Good p94_785_HitAshT2quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 13900 15750 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V0_15775 (h : Good p94_785_HitAshT2quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 15775 16425 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT2V0 (hmint4523 : Good p94_785_HitAshT2quotemint4523) (hmint4623 : Good p94_785_HitAshT2quotemint4623) : Block 0 4 97 97 23 23 := by
  refine Fence.use_block_bound (J:=110) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12775 (by decide) (p94_785_localAshT2V0_12750 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_785_localAshT2V0_12800 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13200 (by decide) (p94_785_localAshT2V0_12925 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13875 (by decide) (p94_785_localAshT2V0_13225 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15750 (by decide) (p94_785_localAshT2V0_13900 hmint4623) ?_
  exact p94_785_localAshT2V0_15775 hmint4623
def p94_785_HitAshT2quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT2V1_12775 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12775 12950 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V1_12975 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12975 13400 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V1_13425 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13425 14450 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V1_14475 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14475 16425 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT2V1 (hmint4723 : Good p94_785_HitAshT2quotemint4723) : Block 0 4 98 104 23 23 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT2V1_12775 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_785_localAshT2V1_12975 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_785_localAshT2V1_13425 hmint4723) ?_
  exact p94_785_localAshT2V1_14475 hmint4723
def p94_785_HitAshT2quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT2V2_13875 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 14625 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V2_14650 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14650 15675 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V2_15700 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15700 16925 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT2V2 (hfare24 : Good p94_785_HitAshT2quotefare24) : Block 5 6 76 80 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14625 (by decide) (p94_785_localAshT2V2_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15675 (by decide) (p94_785_localAshT2V2_14650 hfare24) ?_
  exact p94_785_localAshT2V2_15700 hfare24
def p94_785_HitAshT2quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT2V3_13875 (h : Good p94_785_HitAshT2quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13875 14400 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V3_14425 (h : Good p94_785_HitAshT2quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 14425 15200 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT2quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT2V3_15225 (h : Good p94_785_HitAshT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15225 16325 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT2V3_16350 (h : Good p94_785_HitAshT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16350 16925 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT2V3 (hafterQ4423 : Good p94_785_HitAshT2quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT2quoteafterQ4424) : Block 5 6 81 90 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT2V3_13875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15200 (by decide) (p94_785_localAshT2V3_14425 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_785_localAshT2V3_15225 hafterQ4424) ?_
  exact p94_785_localAshT2V3_16350 hafterQ4424
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT3quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT3V0_13875 (h : Good p94_785_HitAshT3quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13875 14375 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT3quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT3V0_14400 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14400 15075 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V0_15100 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15100 16000 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V0_16025 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16025 16925 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT3V0 (hafterQ4423 : Good p94_785_HitAshT3quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT3quoteafterQ4424) : Block 5 6 91 94 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_785_localAshT3V0_13875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_785_localAshT3V0_14400 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_785_localAshT3V0_15100 hafterQ4424) ?_
  exact p94_785_localAshT3V0_16025 hafterQ4424
def p94_785_HitAshT3quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT3V1_13900 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13900 14175 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V1_14200 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14200 14800 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V1_14825 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14825 16125 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V1_16150 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 16150 16925 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT3V1 (hmint4523 : Good p94_785_HitAshT3quotemint4523) : Block 5 6 95 99 23 23 := by
  refine Fence.use_block_bound (J:=106) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14175 (by decide) (p94_785_localAshT3V1_13900 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 14800 (by decide) (p94_785_localAshT3V1_14200 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 16125 (by decide) (p94_785_localAshT3V1_14825 hmint4523) ?_
  exact p94_785_localAshT3V1_16150 hmint4523
def p94_785_HitAshT3quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT3V2_14025 (h : Good p94_785_HitAshT3quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14025 16325 100 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V2 checkTailAshT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V2_16350 (h : Good p94_785_HitAshT3quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 16350 16925 100 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V2 checkTailAshT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT3V2 (hmint4723 : Good p94_785_HitAshT3quotemint4723) : Block 5 6 100 104 23 23 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_785_localAshT3V2_14025 hmint4723) ?_
  exact p94_785_localAshT3V2_16350 hmint4723
def p94_785_HitAshT3quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT3V3_14275 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14825 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_14850 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14850 15575 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_15600 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15600 16500 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_16525 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16525 17575 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_17600 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17600 18750 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_18775 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18775 19875 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT3V3_19900 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19900 20675 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT3V3 (hfare24 : Good p94_785_HitAshT3quotefare24) : Block 7 21 76 81 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14825 (by decide) (p94_785_localAshT3V3_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15575 (by decide) (p94_785_localAshT3V3_14850 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_785_localAshT3V3_15600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17575 (by decide) (p94_785_localAshT3V3_16525 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18750 (by decide) (p94_785_localAshT3V3_17600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19875 (by decide) (p94_785_localAshT3V3_18775 hfare24) ?_
  exact p94_785_localAshT3V3_19900 hfare24
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT4quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT4V0_14275 (h : Good p94_785_HitAshT4quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 14275 15225 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT4quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT4V0_15250 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15250 16625 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V0_16650 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16650 18675 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V0_18700 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT4V0 (hafterQ4423 : Good p94_785_HitAshT4quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 82 90 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_785_localAshT4V0_14275 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 16625 (by decide) (p94_785_localAshT4V0_15250 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_785_localAshT4V0_16650 hafterQ4424) ?_
  exact p94_785_localAshT4V0_18700 hafterQ4424
private theorem p94_785_localAshT4V1_14275 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14975 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V1_15000 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15000 15950 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V1_15975 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15975 17200 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V1_17225 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17225 18675 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V1_18700 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18700 20200 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V1_20225 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20225 20675 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT4V1 (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 91 94 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_785_localAshT4V1_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_785_localAshT4V1_15000 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 17200 (by decide) (p94_785_localAshT4V1_15975 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_785_localAshT4V1_17225 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 20200 (by decide) (p94_785_localAshT4V1_18700 hafterQ4424) ?_
  exact p94_785_localAshT4V1_20225 hafterQ4424
private theorem p94_785_localAshT4V2_14275 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14725 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_14750 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14750 15350 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_15375 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15375 16100 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_16125 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16125 16975 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_17000 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17000 17900 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_17925 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17925 18775 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_18800 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18800 19575 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_19600 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 19600 20225 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V2_20250 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20250 20675 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT4V2 (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 95 96 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14725 (by decide) (p94_785_localAshT4V2_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_785_localAshT4V2_14750 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16100 (by decide) (p94_785_localAshT4V2_15375 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT4V2_16125 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 17900 (by decide) (p94_785_localAshT4V2_17000 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT4V2_17925 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 19575 (by decide) (p94_785_localAshT4V2_18800 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 20225 (by decide) (p94_785_localAshT4V2_19600 hafterQ4424) ?_
  exact p94_785_localAshT4V2_20250 hafterQ4424
def p94_785_HitAshT4quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT4V3_14275 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14275 14675 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V3_14700 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14700 15500 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V3_15525 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 15525 17100 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V3_17125 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 17125 20075 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT4V3_20100 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 20100 20675 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT4V3 (hmint4523 : Good p94_785_HitAshT4quotemint4523) : Block 7 21 99 102 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_785_localAshT4V3_14275 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15500 (by decide) (p94_785_localAshT4V3_14700 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 17100 (by decide) (p94_785_localAshT4V3_15525 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 20075 (by decide) (p94_785_localAshT4V3_17125 hmint4523) ?_
  exact p94_785_localAshT4V3_20100 hmint4523
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT5quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT5V0_14350 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14350 18025 103 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V0 checkTailAshT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V0_18050 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 18050 20675 103 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V0 checkTailAshT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT5V0 (hmint4723 : Good p94_785_HitAshT5quotemint4723) : Block 7 21 103 104 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 18025 (by decide) (p94_785_localAshT5V0_14350 hmint4723) ?_
  exact p94_785_localAshT5V0_18050 hmint4723
private theorem p94_785_localAshT5V1_12650 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12650 12725 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_12750 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12750 12925 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_12950 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12950 13350 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_13375 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13375 14225 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_14250 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14250 16075 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_16100 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 16100 19825 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V1_19850 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 19850 20675 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT5V1 (hmint4723 : Good p94_785_HitAshT5quotemint4723) : Block 0 21 105 108 23 23 := by
  refine Fence.use_block_bound (J:=106) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_785_localAshT5V1_12650 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_785_localAshT5V1_12750 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13350 (by decide) (p94_785_localAshT5V1_12950 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_785_localAshT5V1_13375 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 16075 (by decide) (p94_785_localAshT5V1_14250 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 19825 (by decide) (p94_785_localAshT5V1_16100 hmint4723) ?_
  exact p94_785_localAshT5V1_19850 hmint4723
def p94_785_HitAshT5quotemint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
private theorem p94_785_localAshT5V2_12750 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12750 12950 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V2_12975 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12975 13475 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V2_13500 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 13500 14675 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V2_14700 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 14700 17400 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V2_17425 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 17425 20675 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT5V2 (hmint4923 : Good p94_785_HitAshT5quotemint4923) : Block 0 21 109 114 23 23 := by
  refine Fence.use_block_bound (J:=110) (M:=9800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT5V2_12750 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_785_localAshT5V2_12975 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_785_localAshT5V2_13500 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 17400 (by decide) (p94_785_localAshT5V2_14700 hmint4923) ?_
  exact p94_785_localAshT5V2_17425 hmint4923
def p94_785_HitAshT5quotemint5123 : Quote := ⟨51,23,14,2375018299490104832,123574894933511729,620,378,56,170285527927451418624⟩
private theorem p94_785_localAshT5V3_12900 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 12900 13225 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V3_13250 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 13250 14050 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V3_14075 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 14075 16075 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT5V3_16100 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 16100 20675 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT5V3 (hmint5123 : Good p94_785_HitAshT5quotemint5123) : Block 0 21 115 121 23 23 := by
  refine Fence.use_block_bound (J:=116) (M:=10400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13225 (by decide) (p94_785_localAshT5V3_12900 hmint5123) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_785_localAshT5V3_13250 hmint5123) ?_
  refine Gain.Rapid.FareGrid.After.partition 16075 (by decide) (p94_785_localAshT5V3_14075 hmint5123) ?_
  exact p94_785_localAshT5V3_16100 hmint5123
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT6quotemint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
private theorem p94_785_localAshT6V0_13075 (h : Good p94_785_HitAshT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13075 13475 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V0_13500 (h : Good p94_785_HitAshT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13500 14400 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT6quotemint5423 : Quote := ⟨54,23,12,2605602600411473920,92026514594780924,608,377,54,166081163262603788288⟩
private theorem p94_785_localAshT6V0_14425 (h : Good p94_785_HitAshT6quotemint5423) :
    Gain.Rapid.FareGrid.After.Clear 14425 16650 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V0_16675 (h : Good p94_785_HitAshT6quotemint5423) :
    Gain.Rapid.FareGrid.After.Clear 16675 20675 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT6V0 (hmint5323 : Good p94_785_HitAshT6quotemint5323) (hmint5423 : Good p94_785_HitAshT6quotemint5423) : Block 0 21 122 130 23 23 := by
  refine Fence.use_block_bound (J:=123) (M:=11000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_785_localAshT6V0_13075 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT6V0_13500 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 16650 (by decide) (p94_785_localAshT6V0_14425 hmint5423) ?_
  exact p94_785_localAshT6V0_16675 hmint5423
def p94_785_HitAshT6quotemint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
private theorem p94_785_localAshT6V1_13300 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13300 13600 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V1_13625 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13625 14275 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V1_14300 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 14300 15650 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V1_15675 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 15675 18425 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V1_18450 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 18450 20675 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT6V1 (hmint5623 : Good p94_785_HitAshT6quotemint5623) : Block 0 21 131 141 23 23 := by
  refine Fence.use_block_bound (J:=132) (M:=11800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13600 (by decide) (p94_785_localAshT6V1_13300 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 14275 (by decide) (p94_785_localAshT6V1_13625 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_785_localAshT6V1_14300 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 18425 (by decide) (p94_785_localAshT6V1_15675 hmint5623) ?_
  exact p94_785_localAshT6V1_18450 hmint5623
def p94_785_HitAshT6quotemint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
private theorem p94_785_localAshT6V2_13575 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13575 13800 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V2_13825 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13825 14375 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V2_14400 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14400 15700 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V2_15725 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 15725 18775 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V2_18800 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 18800 20675 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT6V2 (hmint6023 : Good p94_785_HitAshT6quotemint6023) : Block 0 21 142 151 23 23 := by
  refine Fence.use_block_bound (J:=143) (M:=12800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13800 (by decide) (p94_785_localAshT6V2_13575 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_785_localAshT6V2_13825 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 15700 (by decide) (p94_785_localAshT6V2_14400 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT6V2_15725 hmint6023) ?_
  exact p94_785_localAshT6V2_18800 hmint6023
private theorem p94_785_localAshT6V3_13825 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13825 14250 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V3_14275 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14275 15150 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V3_15175 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 15175 16975 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V3_17000 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 17000 20600 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT6V3_20625 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 20625 20675 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT6V3 (hmint6023 : Good p94_785_HitAshT6quotemint6023) : Block 0 21 152 155 23 23 := by
  refine Fence.use_block_bound (J:=153) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14250 (by decide) (p94_785_localAshT6V3_13825 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_785_localAshT6V3_14275 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT6V3_15175 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 20600 (by decide) (p94_785_localAshT6V3_17000 hmint6023) ?_
  exact p94_785_localAshT6V3_20625 hmint6023
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT7quotemint6923 : Quote := ⟨69,23,10,2605602600411473920,57373191395761381,549,388,44,218650945952879378432⟩
private theorem p94_785_localAshT7V0_13925 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 13925 14875 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V0_14900 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 14900 16975 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V0_17000 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 17000 20675 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT7V0 (hmint6923 : Good p94_785_HitAshT7quotemint6923) : Block 0 21 156 171 23 23 := by
  refine Fence.use_block_bound (J:=157) (M:=14000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_785_localAshT7V0_13925 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT7V0_14900 hmint6923) ?_
  exact p94_785_localAshT7V0_17000 hmint6923
private theorem p94_785_localAshT7V1_14325 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 14325 15100 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V1_15125 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 15125 16475 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V1_16500 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 16500 18775 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V1_18800 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 18800 20675 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT7V1 (hmint6923 : Good p94_785_HitAshT7quotemint6923) : Block 0 21 172 177 23 23 := by
  refine Fence.use_block_bound (J:=173) (M:=15400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_785_localAshT7V1_14325 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 16475 (by decide) (p94_785_localAshT7V1_15125 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT7V1_16500 hmint6923) ?_
  exact p94_785_localAshT7V1_18800 hmint6923
def p94_785_HitAshT7quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_785_localAshT7V2_14475 (h : Good p94_785_HitAshT7quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14475 15825 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_785_HitAshT7quotemint7823 : Quote := ⟨78,23,8,2836186901332843520,44812514721933019,517,411,38,388571270791590117376⟩
private theorem p94_785_localAshT7V2_15850 (h : Good p94_785_HitAshT7quotemint7823) :
    Gain.Rapid.FareGrid.After.Clear 15850 18450 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_785_localAshT7V2_18475 (h : Good p94_785_HitAshT7quotemint7823) :
    Gain.Rapid.FareGrid.After.Clear 18475 20675 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeAshT7V2 (hmint7823 : Good p94_785_HitAshT7quotemint7823) (hmint8026 : Good p94_785_HitAshT7quotemint8026) : Block 0 21 178 187 23 23 := by
  refine Fence.use_block_bound (J:=179) (M:=16000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15825 (by decide) (p94_785_localAshT7V2_14475 hmint8026) ?_
  refine Gain.Rapid.FareGrid.After.partition 18450 (by decide) (p94_785_localAshT7V2_15850 hmint7823) ?_
  exact p94_785_localAshT7V2_18475 hmint7823
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: V14CP94Depot046_T -/
@[expose] public section

/- V14NewAtlasEsc25 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneSageT0V0 : Block 0 6 76 84 25 25 := removeSageT0V0 fare25_ok
theorem doneSageT0V1 : Block 0 6 85 89 25 25 := removeSageT0V1 fare25_ok
theorem doneSageT0V2 : Block 0 6 90 98 25 25 := removeSageT0V2 afterQ4425_ok
theorem doneSageT0V3 : Block 0 6 99 104 25 25 := removeSageT0V3 Gain.Second.Risk27.mint4826_ok
theorem doneSageT1V0 : Block 7 21 76 86 25 25 := removeSageT1V0 fare25_ok
theorem doneSageT1V1 : Block 7 21 87 96 25 25 := removeSageT1V1 afterQ4425_ok
theorem doneSageT1V2 : Block 7 21 97 104 25 25 := removeSageT1V2 Gain.Second.Risk27.mint4526_ok
theorem doneSageT1V3 : Block 0 21 105 115 25 25 := removeSageT1V3 Gain.Second.Risk27.mint4826_ok
theorem doneSageT2V0 : Block 0 21 116 132 25 25 := removeSageT2V0 Gain.Second.Risk27.mint5326_ok
theorem doneSageT2V1 : Block 0 21 133 154 25 25 := removeSageT2V1 Gain.Second.Risk27.mint6026_ok
theorem doneSageT2V2 : Block 0 21 155 177 25 25 := removeSageT2V2 Gain.Second.Risk27.mint6926_ok
theorem doneSageT2V3 : Block 0 21 178 187 25 25 := removeSageT2V3 Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude25 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 25) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases hx : i-j ≤ 104
  · by_cases ht : s ≤ 6
    · by_cases h3 : i-j ≤ 89
      · by_cases h4 : i-j ≤ 84
        · exact doneSageT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneSageT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 98
      · exact doneSageT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneSageT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 86
    · exact doneSageT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 96
    · exact doneSageT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneSageT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 132
  · by_cases h2 : i-j ≤ 115
    · exact doneSageT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneSageT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 154
  · exact doneSageT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 177
  · exact doneSageT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneSageT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce25 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 25 := by
  have hu := reduce26 hp he hg hn
  exact lt_of_not_ge fun h => exclude25 hp he hg hn (by omega)

def Left25 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 3),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left25 (hp : p.σ=5) : Remaining p true ↔ Left25 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce25 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasAfterQ4324Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4324
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_830_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4324
end

/- V14NewAtlasAfterQ4324 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_831_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4324 : Quote := ⟨43,24,36,991512493961888384,231034883523668304,702,339,71,64230399056680034304⟩
theorem afterQ4324_ok : Good afterQ4324 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_831_use_entries (q:=afterQ4324) (h:=655) (by decide +kernel) Acc.AfterQ4324.trialOK_here Acc.AfterQ4324.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasEsc24 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneLimeT0V0 : Block 0 6 76 82 24 24 := removeLimeT0V0 fare24_ok
theorem doneLimeT0V1 : Block 0 6 83 86 24 24 := removeLimeT0V1 fare24_ok
theorem doneLimeT0V2 : Block 0 6 87 88 24 24 := removeLimeT0V2 fare24_ok
theorem doneLimeT0V3 : Block 0 6 89 91 24 24 := removeLimeT0V3 afterQ4324_ok
theorem doneLimeT1V0 : Block 0 6 92 97 24 24 := removeLimeT1V0 afterQ4424_ok
theorem doneLimeT1V1 : Block 0 6 98 104 24 24 := removeLimeT1V1 Gain.Second.Risk27.mint4726_ok
theorem doneLimeT1V2 : Block 7 21 76 83 24 24 := removeLimeT1V2 fare24_ok
theorem doneLimeT1V3 : Block 7 21 84 93 24 24 := removeLimeT1V3 afterQ4424_ok
theorem doneLimeT2V0 : Block 7 21 94 99 24 24 := removeLimeT2V0 afterQ4424_ok
theorem doneLimeT2V1 : Block 7 21 100 104 24 24 := removeLimeT2V1 Gain.Second.Risk27.mint4626_ok
theorem doneLimeT2V2 : Block 0 21 105 111 24 24 := removeLimeT2V2 Gain.Second.Risk27.mint4826_ok
theorem doneLimeT2V3 : Block 0 21 112 121 24 24 := removeLimeT2V3 Gain.Second.Risk27.mint5126_ok
theorem doneLimeT3V0 : Block 0 21 122 132 24 24 := removeLimeT3V0 Gain.Second.Risk27.mint5326_ok
theorem doneLimeT3V1 : Block 0 21 133 148 24 24 := removeLimeT3V1 Gain.Second.Risk27.mint6026_ok
theorem doneLimeT3V2 : Block 0 21 149 157 24 24 := removeLimeT3V2 Gain.Second.Risk27.mint6026_ok
theorem doneLimeT3V3 : Block 0 21 158 174 24 24 := removeLimeT3V3 Gain.Second.Risk27.mint6926_ok
theorem doneLimeT4V0 : Block 0 21 175 180 24 24 := removeLimeT4V0 Gain.Second.Risk27.mint6926_ok
theorem doneLimeT4V1 : Block 0 21 181 187 24 24 := removeLimeT4V1 Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude24 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 24) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases hx : i-j ≤ 104
  · by_cases ht : s ≤ 6
    · by_cases h3 : i-j ≤ 88
      · by_cases h4 : i-j ≤ 82
        · exact doneLimeT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases h4 : i-j ≤ 86
        · exact doneLimeT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneLimeT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 91
      · exact doneLimeT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 97
      · exact doneLimeT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 93
    · by_cases h3 : i-j ≤ 83
      · exact doneLimeT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 99
    · exact doneLimeT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 148
  · by_cases h2 : i-j ≤ 121
    · by_cases h3 : i-j ≤ 111
      · exact doneLimeT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 132
    · exact doneLimeT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 174
  · by_cases h2 : i-j ≤ 157
    · exact doneLimeT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 180
  · exact doneLimeT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneLimeT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce24 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 24 := by
  have hu := reduce25 hp he hg hn
  exact lt_of_not_ge fun h => exclude24 hp he hg hn (by omega)

def Left24 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 2),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left24 (hp : p.σ=5) : Remaining p true ↔ Left24 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce24 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasEsc23 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneAshT0V0 : Block 0 4 76 79 23 23 := removeAshT0V0 fare24_ok
theorem doneAshT0V1 : Block 0 4 80 85 23 23 := removeAshT0V1 fare23_ok
theorem doneAshT0V2 : Block 0 4 86 88 23 23 := removeAshT0V2 fare23_ok
theorem doneAshT0V3 : Block 0 4 89 89 23 23 := removeAshT0V3 fare23_ok
theorem doneAshT1V0 : Block 0 4 90 90 23 23 := removeAshT1V0 fare23_ok
theorem doneAshT1V1 : Block 0 4 91 93 23 23 := removeAshT1V1 afterQ4423_ok afterQ4424_ok
theorem doneAshT1V2 : Block 0 4 94 95 23 23 := removeAshT1V2 afterQ4423_ok Gain.Second.Risk27.mint4523_ok
theorem doneAshT1V3 : Block 0 4 96 96 23 23 := removeAshT1V3 Gain.Second.Risk27.mint4523_ok Gain.Second.Risk27.mint4623_ok
theorem doneAshT2V0 : Block 0 4 97 97 23 23 := removeAshT2V0 Gain.Second.Risk27.mint4523_ok Gain.Second.Risk27.mint4623_ok
theorem doneAshT2V1 : Block 0 4 98 104 23 23 := removeAshT2V1 Gain.Second.Risk27.mint4723_ok
theorem doneAshT2V2 : Block 5 6 76 80 23 23 := removeAshT2V2 fare24_ok
theorem doneAshT2V3 : Block 5 6 81 90 23 23 := removeAshT2V3 afterQ4423_ok afterQ4424_ok
theorem doneAshT3V0 : Block 5 6 91 94 23 23 := removeAshT3V0 afterQ4423_ok afterQ4424_ok
theorem doneAshT3V1 : Block 5 6 95 99 23 23 := removeAshT3V1 Gain.Second.Risk27.mint4523_ok
theorem doneAshT3V2 : Block 5 6 100 104 23 23 := removeAshT3V2 Gain.Second.Risk27.mint4723_ok
theorem doneAshT3V3 : Block 7 21 76 81 23 23 := removeAshT3V3 fare24_ok
theorem doneAshT4V0 : Block 7 21 82 90 23 23 := removeAshT4V0 afterQ4423_ok afterQ4424_ok
theorem doneAshT4V1 : Block 7 21 91 94 23 23 := removeAshT4V1 afterQ4424_ok
theorem doneAshT4V2 : Block 7 21 95 96 23 23 := removeAshT4V2 afterQ4424_ok
theorem doneAshT4V3 : Block 7 21 99 102 23 23 := removeAshT4V3 Gain.Second.Risk27.mint4523_ok
theorem doneAshT5V0 : Block 7 21 103 104 23 23 := removeAshT5V0 Gain.Second.Risk27.mint4723_ok
theorem doneAshT5V1 : Block 0 21 105 108 23 23 := removeAshT5V1 Gain.Second.Risk27.mint4723_ok
theorem doneAshT5V2 : Block 0 21 109 114 23 23 := removeAshT5V2 Gain.Second.Risk27.mint4923_ok
theorem doneAshT5V3 : Block 0 21 115 121 23 23 := removeAshT5V3 Gain.Second.Risk27.mint5123_ok
theorem doneAshT6V0 : Block 0 21 122 130 23 23 := removeAshT6V0 Gain.Second.Risk27.mint5323_ok Gain.Second.Risk27.mint5423_ok
theorem doneAshT6V1 : Block 0 21 131 141 23 23 := removeAshT6V1 Gain.Second.Risk27.mint5623_ok
theorem doneAshT6V2 : Block 0 21 142 151 23 23 := removeAshT6V2 Gain.Second.Risk27.mint6023_ok
theorem doneAshT6V3 : Block 0 21 152 155 23 23 := removeAshT6V3 Gain.Second.Risk27.mint6023_ok
theorem doneAshT7V0 : Block 0 21 156 171 23 23 := removeAshT7V0 Gain.Second.Risk27.mint6923_ok
theorem doneAshT7V1 : Block 0 21 172 177 23 23 := removeAshT7V1 Gain.Second.Risk27.mint6923_ok
theorem doneAshT7V2 : Block 0 21 178 187 23 23 := removeAshT7V2 Gain.Second.Risk27.mint7823_ok Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneGreyT0V0 : Block 7 21 97 98 23 23 := removeGreyT0V0 Gain.Second.Risk27.mint4523_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude23 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 23) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h₁ : i-j ≤ 104
  · by_cases h₂ : s ≤ 4
    · by_cases s0 : i-j ≤ 90
      · by_cases s0a : i-j ≤ 85
        · by_cases s0aa : i-j ≤ 79
          · exact doneAshT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
          exact doneAshT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0ab : i-j ≤ 88
        · exact doneAshT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0abb : i-j ≤ 89
        · exact doneAshT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0b : i-j ≤ 95
      · by_cases s0ba : i-j ≤ 93
        · exact doneAshT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bb : i-j ≤ 96
      · exact doneAshT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bbb : i-j ≤ 97
      · exact doneAshT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h₃ : s ≤ 6
    · by_cases s5 : i-j ≤ 90
      · by_cases s5a : i-j ≤ 80
        · exact doneAshT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5b : i-j ≤ 94
      · exact doneAshT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5bb : i-j ≤ 99
      · exact doneAshT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7 : i-j ≤ 94
    · by_cases s7a : i-j ≤ 81
      · exact doneAshT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s7ab : i-j ≤ 90
      · exact doneAshT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7b : i-j ≤ 98
    · by_cases s7ba : i-j ≤ 96
      · exact doneAshT4V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGreyT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7bb : i-j ≤ 102
    · exact doneAshT4V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT5V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0 : i-j ≤ 141
  · by_cases s0a : i-j ≤ 114
    · by_cases s0aa : i-j ≤ 108
      · exact doneAshT5V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT5V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0ab : i-j ≤ 121
    · exact doneAshT5V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0abb : i-j ≤ 130
    · exact doneAshT6V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT6V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0b : i-j ≤ 155
  · by_cases s0ba : i-j ≤ 151
    · exact doneAshT6V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT6V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bb : i-j ≤ 171
  · exact doneAshT7V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bbb : i-j ≤ 177
  · exact doneAshT7V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneAshT7V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce23 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 23 := by
  have hu := reduce24 hp he hg hn
  exact lt_of_not_ge fun h => exclude23 hp he hg hn (by omega)
def Left23 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 1),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left23 (hp : p.σ=5) : Remaining p true ↔ Left23 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce23 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: V14CP94Depot041 -/
@[expose] public section

/- V14NewAtlasCheckGold -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT0V0_12600 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12600 12875 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V0_12900 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12900 13300 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V0_13325 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13325 13950 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V0_13975 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13975 14850 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V0_14875 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14875 16100 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V0_16125 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16125 16425 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT0V0 (hfare24 : Good p94_769_HitGoldT0quotefare24) : Block 0 4 76 77 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_769_localGoldT0V0_12600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_769_localGoldT0V0_12900 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13950 (by decide) (p94_769_localGoldT0V0_13325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT0V0_13975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16100 (by decide) (p94_769_localGoldT0V0_14875 hfare24) ?_
  exact p94_769_localGoldT0V0_16125 hfare24
def p94_769_HitGoldT0quotefare22 : Quote := ⟨43,22,33,1106804644422573056,219065917600666963,692,342,69,69232929148192743424⟩
private theorem p94_769_localGoldT0V1_12600 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 12600 13000 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V1_13025 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 13025 13700 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V1_13725 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 13725 14850 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V1_14875 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 14875 16425 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT0V1 (hfare22 : Good p94_769_HitGoldT0quotefare22) : Block 0 4 78 83 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13000 (by decide) (p94_769_localGoldT0V1_12600 hfare22) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_769_localGoldT0V1_13025 hfare22) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT0V1_13725 hfare22) ?_
  exact p94_769_localGoldT0V1_14875 hfare22
def p94_769_HitGoldT0quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT0V2_12600 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12600 12750 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_12775 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12775 13025 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_13050 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13050 13425 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_13450 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13450 14000 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_14025 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14025 14825 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_14850 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14850 15950 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V2_15975 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15975 16425 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT0V2 (hafterQ4422 : Good p94_769_HitGoldT0quoteafterQ4422) : Block 0 4 84 89 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12750 (by decide) (p94_769_localGoldT0V2_12600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT0V2_12775 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13425 (by decide) (p94_769_localGoldT0V2_13050 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_769_localGoldT0V2_13450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14825 (by decide) (p94_769_localGoldT0V2_14025 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_769_localGoldT0V2_14850 hafterQ4422) ?_
  exact p94_769_localGoldT0V2_15975 hafterQ4422
private theorem p94_769_localGoldT0V3_12600 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12600 12675 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_12700 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12700 12825 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_12850 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12850 13025 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13050 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13050 13300 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13325 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13325 13675 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13700 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13700 14150 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_14175 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14175 14750 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_14775 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14775 15475 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_15500 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15500 16300 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT0V3_16325 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16325 16425 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT0V3 (hafterQ4422 : Good p94_769_HitGoldT0quoteafterQ4422) : Block 0 4 90 92 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12675 (by decide) (p94_769_localGoldT0V3_12600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 12825 (by decide) (p94_769_localGoldT0V3_12700 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT0V3_12850 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_769_localGoldT0V3_13050 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_769_localGoldT0V3_13325 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT0V3_13700 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_769_localGoldT0V3_14175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT0V3_14775 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16300 (by decide) (p94_769_localGoldT0V3_15500 hafterQ4422) ?_
  exact p94_769_localGoldT0V3_16325 hafterQ4422
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT1quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT1V0_12625 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12625 12800 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_12825 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12825 13075 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13100 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13100 13425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13450 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13450 13875 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13900 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13900 14425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_14450 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14450 15075 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_15100 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15100 15800 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V0_15825 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15825 16425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT1V0 (hafterQ4422 : Good p94_769_HitGoldT1quoteafterQ4422) : Block 0 4 93 93 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT1V0_12625 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13075 (by decide) (p94_769_localGoldT1V0_12825 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13425 (by decide) (p94_769_localGoldT1V0_13100 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13875 (by decide) (p94_769_localGoldT1V0_13450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14425 (by decide) (p94_769_localGoldT1V0_13900 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_769_localGoldT1V0_14450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15800 (by decide) (p94_769_localGoldT1V0_15100 hafterQ4422) ?_
  exact p94_769_localGoldT1V0_15825 hafterQ4422
def p94_769_HitGoldT1quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT1V1_12650 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12650 12875 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V1_12900 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12900 13450 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V1_13475 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13475 14800 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V1_14825 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14825 16425 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT1V1 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) : Block 0 4 94 95 22 22 := by
  refine Fence.use_block_bound (J:=106) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_769_localGoldT1V1_12650 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13450 (by decide) (p94_769_localGoldT1V1_12900 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14800 (by decide) (p94_769_localGoldT1V1_13475 hmint4522) ?_
  exact p94_769_localGoldT1V1_14825 hmint4522
private theorem p94_769_localGoldT1V2_12675 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12675 12700 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V2_12725 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12725 12800 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V2_12825 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12825 13025 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V2_13050 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13050 13525 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V2_13550 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13550 14625 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V2_14650 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14650 16425 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT1V2 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) : Block 0 4 96 97 22 22 := by
  refine Fence.use_block_bound (J:=107) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_769_localGoldT1V2_12675 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT1V2_12725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT1V2_12825 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_769_localGoldT1V2_13050 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14625 (by decide) (p94_769_localGoldT1V2_13550 hmint4522) ?_
  exact p94_769_localGoldT1V2_14650 hmint4522
private theorem p94_769_localGoldT1V3_12725 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12725 12900 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V3_12925 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT1V3_13350 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13350 14250 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_769_HitGoldT1quotemint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
private theorem p94_769_localGoldT1V3_14275 (h : Good p94_769_HitGoldT1quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14275 16425 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT1V3 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) (hmint4622 : Good p94_769_HitGoldT1quotemint4622) : Block 0 4 98 98 22 22 := by
  refine Fence.use_block_bound (J:=109) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_769_localGoldT1V3_12725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_769_localGoldT1V3_12925 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14250 (by decide) (p94_769_localGoldT1V3_13350 hmint4522) ?_
  exact p94_769_localGoldT1V3_14275 hmint4622
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT2quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_769_localGoldT2V0_12750 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12750 13025 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V0_13050 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13050 13725 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V0_13750 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13750 15325 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_769_HitGoldT2quotemint4722 : Quote := ⟨47,22,15,2375018299490104832,141946195342185708,643,369,60,135975755870056759296⟩
private theorem p94_769_localGoldT2V0_15350 (h : Good p94_769_HitGoldT2quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 15350 16425 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT2V0 (hmint4722 : Good p94_769_HitGoldT2quotemint4722) (hmint4723 : Good p94_769_HitGoldT2quotemint4723) : Block 0 4 99 102 22 22 := by
  refine Fence.use_block_bound (J:=110) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT2V0_12750 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13725 (by decide) (p94_769_localGoldT2V0_13050 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_769_localGoldT2V0_13750 hmint4723) ?_
  exact p94_769_localGoldT2V0_15350 hmint4722
def p94_769_HitGoldT2quotemint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
private theorem p94_769_localGoldT2V1_12850 (h : Good p94_769_HitGoldT2quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12850 14975 103 104 22 22 9800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V1 checkTailGoldT2V1 checkDiscountGoldT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V1_15000 (h : Good p94_769_HitGoldT2quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 15000 16425 103 104 22 22 9800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V1 checkTailGoldT2V1 checkDiscountGoldT2V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT2V1 (hmint4923 : Good p94_769_HitGoldT2quotemint4923) : Block 0 4 103 104 22 22 := by
  refine Fence.use_block_bound (J:=114) (M:=9800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_769_localGoldT2V1_12850 hmint4923) ?_
  exact p94_769_localGoldT2V1_15000 hmint4923
def p94_769_HitGoldT2quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT2V2_13875 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 13975 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14000 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14000 14150 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14175 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14175 14375 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14400 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14400 14675 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14700 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14700 15025 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_15050 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15050 15475 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_15500 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15500 16000 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_16025 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16025 16600 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V2_16625 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16625 16925 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT2V2 (hfare24 : Good p94_769_HitGoldT2quotefare24) : Block 5 6 76 79 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13975 (by decide) (p94_769_localGoldT2V2_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT2V2_14000 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_769_localGoldT2V2_14175 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_769_localGoldT2V2_14400 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15025 (by decide) (p94_769_localGoldT2V2_14700 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT2V2_15050 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_769_localGoldT2V2_15500 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16600 (by decide) (p94_769_localGoldT2V2_16025 hfare24) ?_
  exact p94_769_localGoldT2V2_16625 hfare24
private theorem p94_769_localGoldT2V3_13875 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 14175 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V3_14200 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14200 14600 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V3_14625 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14625 15100 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V3_15125 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15125 15700 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V3_15725 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15725 16375 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT2V3_16400 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16400 16925 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT2V3 (hfare24 : Good p94_769_HitGoldT2quotefare24) : Block 5 6 80 80 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14175 (by decide) (p94_769_localGoldT2V3_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14600 (by decide) (p94_769_localGoldT2V3_14200 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_769_localGoldT2V3_14625 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15700 (by decide) (p94_769_localGoldT2V3_15125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16375 (by decide) (p94_769_localGoldT2V3_15725 hfare24) ?_
  exact p94_769_localGoldT2V3_16400 hfare24
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT3quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT3V0_13875 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13875 14150 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V0_14175 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14175 14575 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V0_14600 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14600 15150 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V0_15175 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15175 15900 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V0_15925 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15925 16850 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V0_16875 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16875 16925 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT3V0 (hafterQ4422 : Good p94_769_HitGoldT3quoteafterQ4422) : Block 5 6 81 89 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT3V0_13875 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14575 (by decide) (p94_769_localGoldT3V0_14175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_769_localGoldT3V0_14600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15900 (by decide) (p94_769_localGoldT3V0_15175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16850 (by decide) (p94_769_localGoldT3V0_15925 hafterQ4422) ?_
  exact p94_769_localGoldT3V0_16875 hafterQ4422
def p94_769_HitGoldT3quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT3V1_13875 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13875 14000 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V1_14025 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14025 14325 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V1_14350 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14350 15000 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V1_15025 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15025 16450 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V1_16475 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16475 16925 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT3V1 (hmint4522 : Good p94_769_HitGoldT3quotemint4522) : Block 5 6 90 97 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_769_localGoldT3V1_13875 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT3V1_14025 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_769_localGoldT3V1_14350 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16450 (by decide) (p94_769_localGoldT3V1_15025 hmint4522) ?_
  exact p94_769_localGoldT3V1_16475 hmint4522
def p94_769_HitGoldT3quotemint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
private theorem p94_769_localGoldT3V2_13925 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 13925 14025 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V2_14050 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14050 14325 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V2_14350 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14350 15050 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V2_15075 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 15075 16825 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT3V2_16850 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 16850 16925 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT3V2 (hmint4622 : Good p94_769_HitGoldT3quotemint4622) : Block 5 6 98 102 22 22 := by
  refine Fence.use_block_bound (J:=107) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_769_localGoldT3V2_13925 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT3V2_14050 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 15050 (by decide) (p94_769_localGoldT3V2_14350 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 16825 (by decide) (p94_769_localGoldT3V2_15075 hmint4622) ?_
  exact p94_769_localGoldT3V2_16850 hmint4622
def p94_769_HitGoldT3quotemint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
private theorem p94_769_localGoldT3V3_14050 (h : Good p94_769_HitGoldT3quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 14050 16925 103 104 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V3 checkTailGoldT3V3 checkDiscountGoldT3V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT3V3 (hmint4823 : Good p94_769_HitGoldT3quotemint4823) : Block 5 6 103 104 22 22 := by
  refine Fence.use_block_bound (J:=112) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_769_localGoldT3V3_14050 hmint4823
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT4quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT4V0_14275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14525 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_14550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14550 14900 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_14925 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14925 15350 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_15375 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15375 15900 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_15925 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15925 16525 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_16550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16550 17225 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_17250 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17250 17950 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_17975 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17975 18650 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_18675 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18675 19300 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_19325 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19325 19850 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_19875 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19875 20275 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_20300 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20300 20600 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V0_20625 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20625 20675 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT4V0 (hfare24 : Good p94_769_HitGoldT4quotefare24) : Block 7 21 76 79 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_769_localGoldT4V0_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14900 (by decide) (p94_769_localGoldT4V0_14550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_769_localGoldT4V0_14925 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15900 (by decide) (p94_769_localGoldT4V0_15375 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16525 (by decide) (p94_769_localGoldT4V0_15925 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17225 (by decide) (p94_769_localGoldT4V0_16550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17950 (by decide) (p94_769_localGoldT4V0_17250 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18650 (by decide) (p94_769_localGoldT4V0_17975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19300 (by decide) (p94_769_localGoldT4V0_18675 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19850 (by decide) (p94_769_localGoldT4V0_19325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20275 (by decide) (p94_769_localGoldT4V0_19875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20600 (by decide) (p94_769_localGoldT4V0_20300 hfare24) ?_
  exact p94_769_localGoldT4V0_20625 hfare24
private theorem p94_769_localGoldT4V1_14275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14725 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_14750 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14750 15325 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_15350 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15350 16000 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_16025 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16025 16750 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_16775 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16775 17525 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_17550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17550 18250 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_18275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18275 18875 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_18900 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18900 19400 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_19425 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19425 19800 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_19825 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19825 20100 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20125 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20125 20300 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20325 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20325 20450 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20475 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20475 20550 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20575 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20575 20625 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20650 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20650 20675 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT4V1 (hfare24 : Good p94_769_HitGoldT4quotefare24) : Block 7 21 80 80 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14725 (by decide) (p94_769_localGoldT4V1_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_769_localGoldT4V1_14750 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_769_localGoldT4V1_15350 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16750 (by decide) (p94_769_localGoldT4V1_16025 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17525 (by decide) (p94_769_localGoldT4V1_16775 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18250 (by decide) (p94_769_localGoldT4V1_17550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18875 (by decide) (p94_769_localGoldT4V1_18275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19400 (by decide) (p94_769_localGoldT4V1_18900 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19800 (by decide) (p94_769_localGoldT4V1_19425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20100 (by decide) (p94_769_localGoldT4V1_19825 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20300 (by decide) (p94_769_localGoldT4V1_20125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20450 (by decide) (p94_769_localGoldT4V1_20325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20550 (by decide) (p94_769_localGoldT4V1_20475 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20625 (by decide) (p94_769_localGoldT4V1_20575 hfare24) ?_
  exact p94_769_localGoldT4V1_20650 hfare24
def p94_769_HitGoldT4quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT4V2_14275 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14275 14775 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V2_14800 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14800 15475 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V2_15500 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15500 16400 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V2_16425 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16425 17525 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V2_17550 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 17550 18775 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_769_HitGoldT4quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_769_localGoldT4V2_18800 (h : Good p94_769_HitGoldT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18800 20050 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V2_20075 (h : Good p94_769_HitGoldT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20075 20675 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT4V2 (hafterQ4422 : Good p94_769_HitGoldT4quoteafterQ4422) (hafterQ4424 : Good p94_769_HitGoldT4quoteafterQ4424) : Block 7 21 81 89 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14775 (by decide) (p94_769_localGoldT4V2_14275 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT4V2_14800 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16400 (by decide) (p94_769_localGoldT4V2_15500 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 17525 (by decide) (p94_769_localGoldT4V2_16425 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_769_localGoldT4V2_17550 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 20050 (by decide) (p94_769_localGoldT4V2_18800 hafterQ4424) ?_
  exact p94_769_localGoldT4V2_20075 hafterQ4424
def p94_769_HitGoldT4quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT4V3_14275 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14275 14525 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V3_14550 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14550 15100 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V3_15125 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15125 16275 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V3_16300 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16300 18675 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT4V3_18700 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT4V3 (hmint4522 : Good p94_769_HitGoldT4quotemint4522) : Block 7 21 90 98 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_769_localGoldT4V3_14275 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_769_localGoldT4V3_14550 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16275 (by decide) (p94_769_localGoldT4V3_15125 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_769_localGoldT4V3_16300 hmint4522) ?_
  exact p94_769_localGoldT4V3_18700 hmint4522
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT5quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT5V0_14275 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14275 14400 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_14425 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14425 14700 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_14725 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14725 15225 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_15250 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15250 16150 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_16175 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16175 17725 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_17750 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 17750 20250 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V0_20275 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 20275 20675 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT5V0 (hmint4522 : Good p94_769_HitGoldT5quotemint4522) : Block 7 21 99 103 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_769_localGoldT5V0_14275 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_769_localGoldT5V0_14425 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_769_localGoldT5V0_14725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16150 (by decide) (p94_769_localGoldT5V0_15250 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 17725 (by decide) (p94_769_localGoldT5V0_16175 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 20250 (by decide) (p94_769_localGoldT5V0_17750 hmint4522) ?_
  exact p94_769_localGoldT5V0_20275 hmint4522
def p94_769_HitGoldT5quotemint4722 : Quote := ⟨47,22,15,2375018299490104832,141946195342185708,643,369,60,135975755870056759296⟩
private theorem p94_769_localGoldT5V1_14350 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 14350 17275 104 104 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V1 checkTailGoldT5V1 checkDiscountGoldT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V1_17300 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 17300 20675 104 104 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V1 checkTailGoldT5V1 checkDiscountGoldT5V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT5V1 (hmint4722 : Good p94_769_HitGoldT5quotemint4722) : Block 7 21 104 104 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 17275 (by decide) (p94_769_localGoldT5V1_14350 hmint4722) ?_
  exact p94_769_localGoldT5V1_17300 hmint4722
def p94_769_HitGoldT5quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_769_localGoldT5V2_12625 (h : Good p94_769_HitGoldT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12625 12950 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V2_12975 (h : Good p94_769_HitGoldT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12975 13700 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V2_13725 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 13725 15300 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V2_15325 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 15325 19450 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V2_19475 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 19475 20675 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT5V2 (hmint4722 : Good p94_769_HitGoldT5quotemint4722) (hmint4723 : Good p94_769_HitGoldT5quotemint4723) : Block 0 21 105 105 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_769_localGoldT5V2_12625 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_769_localGoldT5V2_12975 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 15300 (by decide) (p94_769_localGoldT5V2_13725 hmint4722) ?_
  refine Gain.Rapid.FareGrid.After.partition 19450 (by decide) (p94_769_localGoldT5V2_15325 hmint4722) ?_
  exact p94_769_localGoldT5V2_19475 hmint4722
def p94_769_HitGoldT5quotemint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
private theorem p94_769_localGoldT5V3_12650 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 12650 12925 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V3_12950 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 12950 13550 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V3_13575 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 13575 14850 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
def p94_769_HitGoldT5quotemint4822 : Quote := ⟨48,22,15,2375018299490104832,130677047580597661,642,364,60,119998183381895413760⟩
private theorem p94_769_localGoldT5V3_14875 (h : Good p94_769_HitGoldT5quotemint4822) :
    Gain.Rapid.FareGrid.After.Clear 14875 17950 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT5V3_17975 (h : Good p94_769_HitGoldT5quotemint4822) :
    Gain.Rapid.FareGrid.After.Clear 17975 20675 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT5V3 (hmint4822 : Good p94_769_HitGoldT5quotemint4822) (hmint4823 : Good p94_769_HitGoldT5quotemint4823) : Block 0 21 106 109 22 22 := by
  refine Fence.use_block_bound (J:=106) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_769_localGoldT5V3_12650 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 13550 (by decide) (p94_769_localGoldT5V3_12950 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT5V3_13575 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 17950 (by decide) (p94_769_localGoldT5V3_14875 hmint4822) ?_
  exact p94_769_localGoldT5V3_17975 hmint4822
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT6quotemint5022 : Quote := ⟨50,22,14,2375018299490104832,127371969328614109,620,379,56,174596326590449942528⟩
private theorem p94_769_localGoldT6V0_12750 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 12750 12800 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V0_12825 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 12825 13000 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V0_13025 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 13025 13500 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V0_13525 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 13525 14750 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V0_14775 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 14775 18000 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V0_18025 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 18025 20675 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT6V0 (hmint5022 : Good p94_769_HitGoldT6quotemint5022) : Block 0 21 110 116 22 22 := by
  refine Fence.use_block_bound (J:=110) (M:=10000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT6V0_12750 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 13000 (by decide) (p94_769_localGoldT6V0_12825 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_769_localGoldT6V0_13025 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_769_localGoldT6V0_13525 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 18000 (by decide) (p94_769_localGoldT6V0_14775 hmint5022) ?_
  exact p94_769_localGoldT6V0_18025 hmint5022
def p94_769_HitGoldT6quotemint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
private theorem p94_769_localGoldT6V1_12925 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V1_13350 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13350 14325 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V1_14350 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 14350 16700 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V1_16725 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 16725 20675 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT6V1 (hmint5323 : Good p94_769_HitGoldT6quotemint5323) : Block 0 21 117 126 22 22 := by
  refine Fence.use_block_bound (J:=117) (M:=10600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_769_localGoldT6V1_12925 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT6V1_13350 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 16700 (by decide) (p94_769_localGoldT6V1_14350 hmint5323) ?_
  exact p94_769_localGoldT6V1_16725 hmint5323
def p94_769_HitGoldT6quotemint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
private theorem p94_769_localGoldT6V2_13175 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13175 13725 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V2_13750 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13750 14975 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V2_15000 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 15000 17750 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V2_17775 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 17775 20675 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT6V2 (hmint5623 : Good p94_769_HitGoldT6quotemint5623) : Block 0 21 127 138 22 22 := by
  refine Fence.use_block_bound (J:=127) (M:=11400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13725 (by decide) (p94_769_localGoldT6V2_13175 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_769_localGoldT6V2_13750 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 17750 (by decide) (p94_769_localGoldT6V2_15000 hmint5623) ?_
  exact p94_769_localGoldT6V2_17775 hmint5623
def p94_769_HitGoldT6quotemint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
private theorem p94_769_localGoldT6V3_13475 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13475 13750 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V3_13775 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13775 14450 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V3_14475 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14475 16125 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V3_16150 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 16150 20225 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT6V3_20250 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 20250 20675 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT6V3 (hmint6023 : Good p94_769_HitGoldT6quotemint6023) : Block 0 21 139 151 22 22 := by
  refine Fence.use_block_bound (J:=139) (M:=12400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_769_localGoldT6V3_13475 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_769_localGoldT6V3_13775 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 16125 (by decide) (p94_769_localGoldT6V3_14475 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 20225 (by decide) (p94_769_localGoldT6V3_16150 hmint6023) ?_
  exact p94_769_localGoldT6V3_20250 hmint6023
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT7quotemint6722 : Quote := ⟨67,22,10,2605602600411473920,61466902826438593,550,391,44,235680389218582495232⟩
private theorem p94_769_localGoldT7V0_13800 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 13800 14700 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT7V0_14725 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 14725 16725 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT7V0_16750 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 16750 20675 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT7V0 (hmint6722 : Good p94_769_HitGoldT7quotemint6722) : Block 0 21 152 171 22 22 := by
  refine Fence.use_block_bound (J:=152) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_769_localGoldT7V0_13800 hmint6722) ?_
  refine Gain.Rapid.FareGrid.After.partition 16725 (by decide) (p94_769_localGoldT7V0_14725 hmint6722) ?_
  exact p94_769_localGoldT7V0_16750 hmint6722
def p94_769_HitGoldT7quotemint7622 : Quote := ⟨76,22,7,3066771202254213120,31567055741948719,527,390,40,229861419675547598848⟩
private theorem p94_769_localGoldT7V1_14300 (h : Good p94_769_HitGoldT7quotemint7622) :
    Gain.Rapid.FareGrid.After.Clear 14300 16225 172 187 22 22 15400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V1 checkTailGoldT7V1 checkDiscountGoldT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
private theorem p94_769_localGoldT7V1_16250 (h : Good p94_769_HitGoldT7quotemint7622) :
    Gain.Rapid.FareGrid.After.Clear 16250 20675 172 187 22 22 15400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V1 checkTailGoldT7V1 checkDiscountGoldT7V1 h (BW.Ray.region (by decide +kernel)) (by decide +kernel)
theorem removeGoldT7V1 (hmint7622 : Good p94_769_HitGoldT7quotemint7622) : Block 0 21 172 187 22 22 := by
  refine Fence.use_block_bound (J:=172) (M:=15400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16225 (by decide) (p94_769_localGoldT7V1_14300 hmint7622) ?_
  exact p94_769_localGoldT7V1_16250 hmint7622
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: V14CP94Depot047 -/
@[expose] public section

/- V14NewAtlasEsc22 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneGoldT0V0 : Block 0 4 76 77 22 22 := removeGoldT0V0 fare24_ok
theorem doneGoldT0V1 : Block 0 4 78 83 22 22 := removeGoldT0V1 fare22_ok
theorem doneGoldT0V2 : Block 0 4 84 89 22 22 := removeGoldT0V2 afterQ4422_ok
theorem doneGoldT0V3 : Block 0 4 90 92 22 22 := removeGoldT0V3 afterQ4422_ok
theorem doneGoldT1V0 : Block 0 4 93 93 22 22 := removeGoldT1V0 afterQ4422_ok
theorem doneGoldT1V1 : Block 0 4 94 95 22 22 := removeGoldT1V1 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT1V2 : Block 0 4 96 97 22 22 := removeGoldT1V2 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT1V3 : Block 0 4 98 98 22 22 := removeGoldT1V3 Gain.Second.Risk27.mint4522_ok Gain.Second.Risk27.mint4622_ok
theorem doneGoldT2V0 : Block 0 4 99 102 22 22 := removeGoldT2V0 Gain.Second.Risk27.mint4722_ok Gain.Second.Risk27.mint4723_ok
theorem doneGoldT2V1 : Block 0 4 103 104 22 22 := removeGoldT2V1 Gain.Second.Risk27.mint4923_ok
theorem doneGoldT2V2 : Block 5 6 76 79 22 22 := removeGoldT2V2 fare24_ok
theorem doneGoldT2V3 : Block 5 6 80 80 22 22 := removeGoldT2V3 fare24_ok
theorem doneGoldT3V0 : Block 5 6 81 89 22 22 := removeGoldT3V0 afterQ4422_ok
theorem doneGoldT3V1 : Block 5 6 90 97 22 22 := removeGoldT3V1 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT3V2 : Block 5 6 98 102 22 22 := removeGoldT3V2 Gain.Second.Risk27.mint4622_ok
theorem doneGoldT3V3 : Block 5 6 103 104 22 22 := removeGoldT3V3 Gain.Second.Risk27.mint4823_ok
theorem doneGoldT4V0 : Block 7 21 76 79 22 22 := removeGoldT4V0 fare24_ok
theorem doneGoldT4V1 : Block 7 21 80 80 22 22 := removeGoldT4V1 fare24_ok
theorem doneGoldT4V2 : Block 7 21 81 89 22 22 := removeGoldT4V2 afterQ4422_ok afterQ4424_ok
theorem doneGoldT4V3 : Block 7 21 90 98 22 22 := removeGoldT4V3 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT5V0 : Block 7 21 99 103 22 22 := removeGoldT5V0 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT5V1 : Block 7 21 104 104 22 22 := removeGoldT5V1 Gain.Second.Risk27.mint4722_ok
theorem doneGoldT5V2 : Block 0 21 105 105 22 22 := removeGoldT5V2 Gain.Second.Risk27.mint4722_ok Gain.Second.Risk27.mint4723_ok
theorem doneGoldT5V3 : Block 0 21 106 109 22 22 := removeGoldT5V3 Gain.Second.Risk27.mint4822_ok Gain.Second.Risk27.mint4823_ok
theorem doneGoldT6V0 : Block 0 21 110 116 22 22 := removeGoldT6V0 Gain.Second.Risk27.mint5022_ok
theorem doneGoldT6V1 : Block 0 21 117 126 22 22 := removeGoldT6V1 Gain.Second.Risk27.mint5323_ok
theorem doneGoldT6V2 : Block 0 21 127 138 22 22 := removeGoldT6V2 Gain.Second.Risk27.mint5623_ok
theorem doneGoldT6V3 : Block 0 21 139 151 22 22 := removeGoldT6V3 Gain.Second.Risk27.mint6023_ok
theorem doneGoldT7V0 : Block 0 21 152 171 22 22 := removeGoldT7V0 Gain.Second.Risk27.mint6722_ok
theorem doneGoldT7V1 : Block 0 21 172 187 22 22 := removeGoldT7V1 Gain.Second.Risk27.mint7622_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude22 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 22) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h₁ : i-j ≤ 104
  · by_cases h₂ : s ≤ 4
    · by_cases s0 : i-j ≤ 93
      · by_cases s0a : i-j ≤ 83
        · by_cases s0aa : i-j ≤ 77
          · exact doneGoldT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
          exact doneGoldT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0ab : i-j ≤ 89
        · exact doneGoldT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0abb : i-j ≤ 92
        · exact doneGoldT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0b : i-j ≤ 97
      · by_cases s0ba : i-j ≤ 95
        · exact doneGoldT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bb : i-j ≤ 98
      · exact doneGoldT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bbb : i-j ≤ 102
      · exact doneGoldT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h₃ : s ≤ 6
    · by_cases s5 : i-j ≤ 89
      · by_cases s5a : i-j ≤ 79
        · exact doneGoldT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s5ab : i-j ≤ 80
        · exact doneGoldT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5b : i-j ≤ 97
      · exact doneGoldT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5bb : i-j ≤ 102
      · exact doneGoldT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7 : i-j ≤ 89
    · by_cases s7a : i-j ≤ 79
      · exact doneGoldT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s7ab : i-j ≤ 80
      · exact doneGoldT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT4V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7b : i-j ≤ 98
    · exact doneGoldT4V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7bb : i-j ≤ 103
    · exact doneGoldT5V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT5V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0 : i-j ≤ 126
  · by_cases s0a : i-j ≤ 109
    · by_cases s0aa : i-j ≤ 105
      · exact doneGoldT5V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT5V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0ab : i-j ≤ 116
    · exact doneGoldT6V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT6V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0b : i-j ≤ 151
  · by_cases s0ba : i-j ≤ 138
    · exact doneGoldT6V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT6V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bb : i-j ≤ 171
  · exact doneGoldT7V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneGoldT7V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce22 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 22 := by
  have hu := reduce23 hp he hg hn
  exact lt_of_not_ge fun h => exclude22 hp he hg hn (by omega)

theorem second_clear (hp : p.σ=5) : Remaining p true := by
  rw [remaining_iff_early hp]
  intro s b i j k he hg hn
  have hk := reduce22 hp he hg hn
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- Source module: Main79Location -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false

/-- The exact source-localization premise used by the geometric entry argument. -/
theorem canonical_location :
    ∀ T ∈ classical.canonical, Location.Located (R (classical.fit T)) := by
  intro T ht
  exact (E5.located ht (by norm_num [classical]) (by norm_num [classical])).1

/-- The fitted risk is intrinsic to the input law. Each orientation uses
its own canonical representative, without any symmetry assumption. -/
theorem every_optimal_location {p : Parameters} {S h : ℝ → ℝ}
    (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k = 0.2) (hp : p.σ = 5) :
    Location.Located (R (p.fit S)) ∧ Geo.Count (R (p.fit S)) ∧
      Geo.Locations (R (p.fit S)) ∧
      ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ MainAndOuter (R (p.fit S)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        Location.Located (R (p.fit U)) ∧ Geo.Count (R (p.fit U)) ∧
        Geo.Locations (R (p.fit U)) ∧ MainAndOuter (R (p.fit U)) U := by
  obtain ⟨t,ht,hst⟩ := p.exact_optimal_rep ha ho
  have hc := (p.in_canonical ht).1
  have hfit : p.fit S = p.fit (p.T t) := congrArg post (Measure.map_congr hst.1)
  rw [hfit]
  obtain ⟨hl,hn,hw⟩ := E5.located hc hk hp
  obtain ⟨hm,U,hu,he,hmu⟩ :=
    Geo.regular_by_integer hc hk hp E5.integer_checks (Geo.tables_checked hp)
  obtain ⟨hl',hn',hw'⟩ := E5.located hu hk hp
  exact ⟨hl,hn,hw,p.T t,hc,hst.1,hm,U,hu,he,hl',hn',hw',hmu⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: CP97Local -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
theorem local_numeric : LocalRows classical := by
  refine ⟨?_,?_,second_clear rfl⟩
  · intro s i j k m L β ξ c y v hrow hcell hn hk
    exact (first_risk_only rfl hrow hcell hn).mpr hk
  intro s i j k m L β ξ c y v hrow hs hn
  exact Below.risk75 rfl hrow hs hn

theorem start_numeric (hl : ∀ T ∈ classical.canonical, Wits.Gaussian.Local.Location.Located (R (classical.fit T))) :
    ∀ T ∈ classical.canonical, LocalStart T (R (classical.fit T)) := by
  intro T ht
  have hk : classical.k=0.2 := by norm_num [classical]
  refine start_of_local_rows ht rfl hk (hl T ht) local_numeric ?_
  intro r
  exact Wits.Gaussian.Local.Low.Incoming.continuation_row2 ht rfl (by rw [hk];norm_num)
end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: Main85Start_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option Elab.async false

theorem local_start_all :
    ∀ T ∈ classical.canonical, LocalStart T (R (classical.fit T)) :=
  Inward.Jumps.start_numeric canonical_location


end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main89Reach_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ}

theorem no_exception (ht : T ∈ classical.canonical) (r a : ℝ) :
    ¬Expensive T (R (classical.fit T)) r a := by
  intro hx
  exact Pair.no_atlas_expensive ht (by norm_num [classical]) (by norm_num [classical])
    (canonical_location T ht) (t:=r) (a:=a) hx

theorem complete_step (ht : T ∈ classical.canonical) {r a : ℝ}
    (hi : IncomingData T (R (classical.fit T)) r a) (ha : a ≤ 41) :
    ∃ q b, Step T (R (classical.fit T)) a q b :=
  (local_start_all T ht hi ha).resolve_right (no_exception ht r a)

def AllIncoming (T : ℝ → ℝ) : Prop :=
  let f := R (classical.fit T)
  ∀ ⦃r a⦄, IncomingData T f r a →
    ∃ k ≤ 7, ∃ b, Chain T f k a b ∧ 41 < b ∧
      ∀ x ∈ Ico a b, Center f x → ∃! z : ℝ × ℝ, Step T f x z.1 z.2


end Wits.Gaussian.V14.Staircase.Central77
end
set_option pp.fullNames true
end
