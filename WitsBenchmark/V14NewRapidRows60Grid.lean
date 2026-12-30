/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWCore





public import WitsBenchmark.V14NewRapidRows60Map61
public import WitsBenchmark.V14CP45Trace_M



/- Source module: V14NewRapidRows60Map63 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b1804 : Early.Band := ⟨92,40,4000,4000,43040001⟩
private theorem fee60b1804_ok : Early.Raised fee60b1804 := by rwk
private def fee60b1806 : Early.Band := ⟨100,40,4425,3616,29828805⟩
private theorem fee60b1806_ok : Early.Raised fee60b1806 := by rwk
private def fee60b1808 : Early.Band := ⟨110,40,4850,3299,26875726⟩
private theorem fee60b1808_ok : Early.Raised fee60b1808 := by rwk
private def fee60b1812 : Early.Band := ⟨140,40,5975,2678,21053546⟩
private theorem fee60b1812_ok : Early.Raised fee60b1812 := by rwk
private def fee60b1829 : Early.Band := ⟨115,41,4250,3765,37190629⟩
private theorem fee60b1829_ok : Early.Raised fee60b1829 := by rwk
private def fee60b1830 : Early.Band := ⟨120,41,4475,3576,35437531⟩
private theorem fee60b1830_ok : Early.Raised fee60b1830 := by rwk
private def fee60b1831 : Early.Band := ⟨130,41,4850,3299,32026694⟩
private theorem fee60b1831_ok : Early.Raised fee60b1831 := by rwk
private def fee60b1833 : Early.Band := ⟨150,41,5575,2870,27272567⟩
private theorem fee60b1833_ok : Early.Raised fee60b1833 := by rwk
private def rectangle60_39x0cut994 : Quote := {high994 with k := 39}
private theorem rectangle60_39x0zone76 : Band rectangle60_39x0cut994 39 28075 33500 1900 2125 1790 := by rwk
private theorem rectangle60_39x0zone86 : Band rectangle60_39x0cut994 39 28075 33500 2150 2275 1674 := by rwk
private theorem rectangle60_39x0zone92 : FirstGrid.Region fee60b1804 high994 39 28075 33500 101 := by rwk
private theorem rectangle60_39x0zone102 : FirstGrid.Region fee60b1806 high994 39 28075 33500 113 := by rwk
private theorem rectangle60_39x0zone114 : FirstGrid.Region fee60b1808 high560 39 28075 33500 139 := by rwk
private theorem rectangle60_39x0zone140 : FirstGrid.Region fee60b1812 high650 39 28075 33500 161 := by rwk
private def rectangle60_40x0cut994 : Quote := {high994 with k := 40}
private theorem rectangle60_40x0zone76 : Band rectangle60_40x0cut994 40 28075 30036 1900 2300 1823 := by rwk
private theorem rectangle60_40x0zone93 : Band rectangle60_40x0cut994 40 28075 30036 2325 2525 1632 := by rwk
private theorem rectangle60_40x0zone102 : Band rectangle60_40x0cut994 40 28075 30036 2550 2625 1543 := by rwk
private theorem rectangle60_40x0zone106 : Band rectangle60_40x0cut994 40 28075 30036 2650 2650 1507 := by rwk
private theorem rectangle60_40x0zone107 : Band rectangle60_40x0cut994 40 28075 30036 2675 2675 1498 := by rwk
private def rectangle60_40x0cut541 : Quote := {high541 with k := 40}
private theorem rectangle60_40x0zone108 : Band rectangle60_40x0cut541 40 28075 30036 2700 2950 1489 := by rwk
private theorem rectangle60_40x0zone119 : FirstGrid.Region fee60b1829 high560 40 28075 30036 132 := by rwk
private theorem rectangle60_40x0zone133 : FirstGrid.Region fee60b1831 high640 40 28075 30036 158 := by rwk
private theorem rectangle60_40x0zone159 : FirstGrid.Region fee60b1833 high650 40 28075 30036 160 := by rwk
private def rectangle60_40x1cut994 : Quote := {high994 with k := 40}
private theorem rectangle60_40x1zone76 : Band rectangle60_40x1cut994 40 30037 33500 1900 2350 1823 := by rwk
private theorem rectangle60_40x1zone95 : Band rectangle60_40x1cut994 40 30037 33500 2375 2575 1612 := by rwk
private theorem rectangle60_40x1zone104 : Band rectangle60_40x1cut994 40 30037 33500 2600 2650 1525 := by rwk
private theorem rectangle60_40x1zone107 : Band rectangle60_40x1cut994 40 30037 33500 2675 2700 1498 := by rwk
private def rectangle60_40x1cut541 : Quote := {high541 with k := 40}
private theorem rectangle60_40x1zone109 : Band rectangle60_40x1cut541 40 30037 33500 2725 3000 1480 := by rwk
private theorem rectangle60_40x1zone121 : FirstGrid.Region fee60b1830 high560 40 30037 33500 138 := by rwk
private theorem rectangle60_40x1zone139 : FirstGrid.Region fee60b1831 high650 40 30037 33500 160 := by rwk
private def rectangle60_41x0cut994 : Quote := {high994 with k := 41}
private theorem rectangle60_41x0zone76 : Band rectangle60_41x0cut994 41 28075 33500 1900 2300 1857 := by rwk
private theorem rectangle60_41x0zone93 : Band rectangle60_41x0cut994 41 28075 33500 2325 2525 1664 := by rwk
private theorem rectangle60_41x0zone102 : Band rectangle60_41x0cut994 41 28075 33500 2550 2625 1574 := by rwk
private theorem rectangle60_41x0zone106 : Band rectangle60_41x0cut994 41 28075 33500 2650 2675 1536 := by rwk
private theorem rectangle60_41x0zone108 : Band high541 41 28075 33500 2700 2975 1518 := by rwk
private theorem rectangle60_41x0zone120 : Band high560 41 28075 33500 3000 3225 1416 := by rwk
private theorem rectangle60_41x0zone130 : Band high560 41 28075 33500 3250 3350 1340 := by rwk
private theorem rectangle60_41x0zone135 : Band high650 41 28075 33500 3375 3950 1304 := by rwk
private theorem rectangle60_42x0zone76 : Band high994 42 28075 33500 1900 2400 1890 := by rwk
private theorem rectangle60_42x0zone97 : Band high994 42 28075 33500 2425 2650 1654 := by rwk
private def rectangle60_42x0cut548 : Quote := {high548 with k := 42}
private theorem rectangle60_42x0zone107 : Band rectangle60_42x0cut548 42 28075 33500 2675 2825 1557 := by rwk
private def rectangle60_42x0cut550 : Quote := {high550 with k := 42}
private theorem rectangle60_42x0zone114 : Band rectangle60_42x0cut550 42 28075 33500 2850 2975 1495 := by rwk
private theorem rectangle60_42x0zone120 : Band rectangle60_42x0cut550 42 28075 33500 3000 3050 1445 := by rwk
private def rectangle60_42x0cut600 : Quote := {high600 with k := 42}
private theorem rectangle60_42x0zone123 : Band rectangle60_42x0cut600 42 28075 33500 3075 3200 1421 := by rwk
private theorem rectangle60_42x0zone129 : Band rectangle60_42x0cut600 42 28075 33500 3225 3275 1374 := by rwk
private def rectangle60_42x0cut640 : Quote := {high640 with k := 42}
private theorem rectangle60_42x0zone132 : Band rectangle60_42x0cut640 42 28075 33500 3300 3800 1352 := by rwk
private theorem rectangle60_42x0zone153 : Band rectangle60_42x0cut640 42 28075 33500 3825 3925 1213 := by rwk

theorem rectangle60_39x0 (hk : 39 ≤ k) (hu : k < 40)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 161) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h85 : z ≤ 85
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=39) .usehigh994 (by decide)) rectangle60_39x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 39 by omega)
  by_cases h91 : z ≤ 91
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=39) .usehigh994 (by decide)) rectangle60_39x0zone86 hg hr hR
      (by omega) (by omega) hk (show k ≤ 39 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1804_ok) .usehigh994 rectangle60_39x0zone92 hg hr hR
      (show 92 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 40 by omega)
  by_cases h113 : z ≤ 113
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1806_ok) .usehigh994 rectangle60_39x0zone102 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 40 by omega)
  by_cases h139 : z ≤ 139
  · have hg : 1120 ≤ g := corner (d:=114) (t:=140) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1808_ok) .usehigh560 rectangle60_39x0zone114 hg hr hR
      (show 110 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 40 by omega)
  have hg : 1300 ≤ g := corner (d:=140) (t:=162) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1812_ok) .usehigh650 rectangle60_39x0zone140 hg hr hR
    (show 140 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 40 by omega)


theorem rectangle60_40x0 (hk : 40 ≤ k) (hu : k < 41)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 30036) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 160) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h92 : z ≤ 92
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone93 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h105 : z ≤ 105
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone102 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone106 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h107 : z ≤ 107
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h118 : z ≤ 118
  · have hg : 1080 ≤ g := corner (d:=108) (t:=137) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=40) .usehigh541 (by decide)) rectangle60_40x0zone108 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h132 : z ≤ 132
  · have hg : 1120 ≤ g := corner (d:=119) (t:=146) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1829_ok) .usehigh560 rectangle60_40x0zone119 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1280 ≤ g := corner (d:=133) (t:=157) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1831_ok) .usehigh640 rectangle60_40x0zone133 hg hr hR
      (show 130 ≤ z by omega) (by omega) hk (show k ≤ 48 by omega) (show k < 41 by omega)
  have hg : 1300 ≤ g := corner (d:=159) (t:=180) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1833_ok) .usehigh650 rectangle60_40x0zone159 hg hr hR
    (show 150 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)


theorem rectangle60_40x1 (hk : 40 ≤ k) (hu : k < 41)
    (hr : 30037 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 160) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h94 : z ≤ 94
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h103 : z ≤ 103
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone95 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone104 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h108 : z ≤ 108
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h120 : z ≤ 120
  · have hg : 1080 ≤ g := corner (d:=109) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=40) .usehigh541 (by decide)) rectangle60_40x1zone109 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h138 : z ≤ 138
  · have hg : 1120 ≤ g := corner (d:=121) (t:=147) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1830_ok) .usehigh560 rectangle60_40x1zone121 hg hr hR
      (show 120 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)
  have hg : 1300 ≤ g := corner (d:=139) (t:=162) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1831_ok) .usehigh650 rectangle60_40x1zone139 hg hr hR
    (show 130 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)


theorem rectangle60_41x0 (hk : 41 ≤ k) (hu : k < 42)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 158) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h92 : z ≤ 92
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone93 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h105 : z ≤ 105
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone102 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h107 : z ≤ 107
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone106 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h119 : z ≤ 119
  · have hg : 1080 ≤ g := corner (d:=108) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh541 rectangle60_41x0zone108 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h129 : z ≤ 129
  · have hg : 1120 ≤ g := corner (d:=120) (t:=148) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh560 rectangle60_41x0zone120 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h134 : z ≤ 134
  · have hg : 1120 ≤ g := corner (d:=130) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh560 rectangle60_41x0zone130 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  have hg : 1300 ≤ g := corner (d:=135) (t:=160) hk (by omega) (by decide) (by decide) _hp
  exact Hit.late .usehigh650 rectangle60_41x0zone135 hg hr hR
    (by omega) (by omega) hk (show k ≤ 41 by omega)


theorem rectangle60_42x0 (hk : 42 ≤ k) (hu : k < 43)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 157) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h96 : z ≤ 96
  · have hg : 1020 ≤ g := by omega
    exact Hit.late .usehigh994 rectangle60_42x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late .usehigh994 rectangle60_42x0zone97 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h113 : z ≤ 113
  · have hg : 1080 ≤ g := corner (d:=107) (t:=139) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh548 (by decide)) rectangle60_42x0zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h119 : z ≤ 119
  · have hg : 1100 ≤ g := corner (d:=114) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh550 (by decide)) rectangle60_42x0zone114 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h122 : z ≤ 122
  · have hg : 1100 ≤ g := corner (d:=120) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh550 (by decide)) rectangle60_42x0zone120 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h128 : z ≤ 128
  · have hg : 1200 ≤ g := corner (d:=123) (t:=152) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh600 (by decide)) rectangle60_42x0zone123 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h131 : z ≤ 131
  · have hg : 1200 ≤ g := corner (d:=129) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh600 (by decide)) rectangle60_42x0zone129 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h152 : z ≤ 152
  · have hg : 1280 ≤ g := corner (d:=132) (t:=159) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh640 (by decide)) rectangle60_42x0zone132 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  have hg : 1280 ≤ g := corner (d:=153) (t:=177) hk (by omega) (by decide) (by decide) _hp
  exact Hit.late (.limit (k:=42) .usehigh640 (by decide)) rectangle60_42x0zone153 hg hr hR
    (by omega) (by omega) hk (show k ≤ 42 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60Map62 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b107 : Early.Band := ⟨130,35,6700,2389,228716⟩
private theorem fee60b107_ok : Early.Paid fee60b107 := by rwk
private def fee60b1721 : Early.Band := ⟨80,36,4000,4000,49600001⟩
private theorem fee60b1721_ok : Early.Raised fee60b1721 := by rwk
private def fee60b1723 : Early.Band := ⟨88,36,4000,4000,18560001⟩
private theorem fee60b1723_ok : Early.Raised fee60b1723 := by rwk
private def fee60b1728 : Early.Band := ⟨110,36,5800,2759,1011276⟩
private theorem fee60b1728_ok : Early.Raised fee60b1728 := by rwk
private def fee60b1731 : Early.Band := ⟨130,36,6675,2398,1317627⟩
private theorem fee60b1731_ok : Early.Raised fee60b1731 := by rwk
private def fee60b1742 : Early.Band := ⟨84,37,4000,4000,44080001⟩
private theorem fee60b1742_ok : Early.Raised fee60b1742 := by rwk
private def fee60b1745 : Early.Band := ⟨96,37,4100,3903,1776755⟩
private theorem fee60b1745_ok : Early.Raised fee60b1745 := by rwk
private def fee60b1750 : Early.Band := ⟨120,37,6425,2491,4112030⟩
private theorem fee60b1750_ok : Early.Raised fee60b1750 := by rwk
private def fee60b1762 : Early.Band := ⟨84,38,4000,4000,54080001⟩
private theorem fee60b1762_ok : Early.Raised fee60b1762 := by rwk
private def fee60b1763 : Early.Band := ⟨88,38,4000,4000,38560001⟩
private theorem fee60b1763_ok : Early.Raised fee60b1763 := by rwk
private def fee60b1765 : Early.Band := ⟨96,38,4000,4000,7520001⟩
private theorem fee60b1765_ok : Early.Raised fee60b1765 := by rwk
private def fee60b1766 : Early.Band := ⟨100,38,4375,3658,6113501⟩
private theorem fee60b1766_ok : Early.Raised fee60b1766 := by rwk
private def fee60b1769 : Early.Band := ⟨115,38,5975,2678,8818257⟩
private theorem fee60b1769_ok : Early.Raised fee60b1769 := by rwk
private def fee60b1770 : Early.Band := ⟨120,38,6400,2500,9434408⟩
private theorem fee60b1770_ok : Early.Raised fee60b1770 := by rwk
private def fee60b1783 : Early.Band := ⟨88,39,4000,4000,48560001⟩
private theorem fee60b1783_ok : Early.Raised fee60b1783 := by rwk
private def fee60b1784 : Early.Band := ⟨92,39,4000,4000,33040001⟩
private theorem fee60b1784_ok : Early.Raised fee60b1784 := by rwk
private def fee60b1786 : Early.Band := ⟨100,39,4300,3721,13794524⟩
private theorem fee60b1786_ok : Early.Raised fee60b1786 := by rwk
private def fee60b1789 : Early.Band := ⟨115,39,5900,2712,17618212⟩
private theorem fee60b1789_ok : Early.Raised fee60b1789 := by rwk
private def fee60b1793 : Early.Band := ⟨150,39,7150,2238,14238990⟩
private theorem fee60b1793_ok : Early.Raised fee60b1793 := by rwk
private def fee60b7076 : Early.Band := ⟨76,35,4000,4000,55120001⟩
private theorem fee60b7076_ok : Early.Paid fee60b7076 := by rwk
private def fee60b7079 : Early.Band := ⟨79,35,4000,4000,43480001⟩
private theorem fee60b7079_ok : Early.Paid fee60b7079 := by rwk
private def fee60b7087 : Early.Band := ⟨87,35,4000,4000,12440001⟩
private theorem fee60b7087_ok : Early.Paid fee60b7087 := by rwk
private def fee60b7109 : Early.Band := ⟨109,35,5900,2712,112870⟩
private theorem fee60b7109_ok : Early.Paid fee60b7109 := by rwk
private def fee60b7165 : Early.Band := ⟨165,35,7550,2120,322170⟩
private theorem fee60b7165_ok : Early.Paid fee60b7165 := by rwk
private theorem rectangle60_34x0zone76 : FirstGrid.Region fee60b7076 high995 34 28075 33500 78 := by rwk
private theorem rectangle60_34x0zone79 : FirstGrid.Region fee60b7079 high995 34 28075 33500 86 := by rwk
private theorem rectangle60_34x0zone87 : FirstGrid.Region fee60b7087 high995 34 28075 33500 108 := by rwk
private theorem rectangle60_34x0zone109 : FirstGrid.Region fee60b7109 high995 34 28075 33500 130 := by rwk
private theorem rectangle60_34x0zone131 : FirstGrid.Region fee60b107 high596 34 28075 33500 165 := by rwk
private theorem rectangle60_34x0zone166 : FirstGrid.Region fee60b7165 high736 34 28075 33500 167 := by rwk
private def rectangle60_35x0cut995 : Quote := {high995 with k := 35}
private theorem rectangle60_35x0zone76 : Band rectangle60_35x0cut995 35 28075 33500 1900 2000 1652 := by rwk
private theorem rectangle60_35x0zone81 : FirstGrid.Region fee60b1721 high995 35 28075 33500 87 := by rwk
private theorem rectangle60_35x0zone88 : FirstGrid.Region fee60b1723 high995 35 28075 33500 109 := by rwk
private theorem rectangle60_35x0zone110 : FirstGrid.Region fee60b1728 high995 35 28075 33500 134 := by rwk
private theorem rectangle60_35x0zone135 : FirstGrid.Region fee60b1731 high646 35 28075 33500 166 := by rwk
private theorem rectangle60_36x0zone76 : Band high995 36 28075 33500 1900 2100 1687 := by rwk
private theorem rectangle60_36x0zone85 : FirstGrid.Region fee60b1742 high995 36 28075 33500 96 := by rwk
private theorem rectangle60_36x0zone97 : FirstGrid.Region fee60b1745 high995 36 28075 33500 127 := by rwk
private theorem rectangle60_36x0zone128 : FirstGrid.Region fee60b1750 high596 36 28075 33500 164 := by rwk
private def rectangle60_37x0cut994 : Quote := {high994 with k := 37}
private theorem rectangle60_37x0zone76 : Band rectangle60_37x0cut994 37 28075 31635 1900 2000 1721 := by rwk
private theorem rectangle60_37x0zone81 : Band rectangle60_37x0cut994 37 28075 31635 2025 2075 1663 := by rwk
private theorem rectangle60_37x0zone84 : FirstGrid.Region fee60b1762 high994 37 28075 31635 87 := by rwk
private theorem rectangle60_37x0zone88 : FirstGrid.Region fee60b1763 high994 37 28075 31635 96 := by rwk
private theorem rectangle60_37x0zone97 : FirstGrid.Region fee60b1765 high994 37 28075 31635 116 := by rwk
private theorem rectangle60_37x0zone117 : FirstGrid.Region fee60b1769 high573 37 28075 31635 163 := by rwk
private def rectangle60_37x1cut994 : Quote := {high994 with k := 37}
private theorem rectangle60_37x1zone76 : Band rectangle60_37x1cut994 37 31636 33500 1900 2175 1721 := by rwk
private theorem rectangle60_37x1zone88 : FirstGrid.Region fee60b1763 high994 37 31636 33500 101 := by rwk
private theorem rectangle60_37x1zone102 : FirstGrid.Region fee60b1766 high994 37 31636 33500 124 := by rwk
private theorem rectangle60_37x1zone125 : FirstGrid.Region fee60b1770 high573 37 31636 33500 163 := by rwk
private def rectangle60_38x0cut994 : Quote := {high994 with k := 38}
private theorem rectangle60_38x0zone76 : Band rectangle60_38x0cut994 38 28075 33500 1900 2050 1756 := by rwk
private theorem rectangle60_38x0zone83 : Band rectangle60_38x0cut994 38 28075 33500 2075 2150 1675 := by rwk
private theorem rectangle60_38x0zone87 : Band rectangle60_38x0cut994 38 28075 33500 2175 2200 1631 := by rwk
private theorem rectangle60_38x0zone89 : FirstGrid.Region fee60b1783 high994 38 28075 33500 93 := by rwk
private theorem rectangle60_38x0zone94 : FirstGrid.Region fee60b1784 high994 38 28075 33500 103 := by rwk
private theorem rectangle60_38x0zone104 : FirstGrid.Region fee60b1786 high994 38 28075 33500 117 := by rwk
private theorem rectangle60_38x0zone118 : FirstGrid.Region fee60b1789 high573 38 28075 33500 158 := by rwk
private theorem rectangle60_38x0zone159 : FirstGrid.Region fee60b1793 high733 38 28075 33500 162 := by rwk

theorem rectangle60_34x0 (hk : 34 ≤ k) (hu : k < 35)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 167) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h78 : z ≤ 78
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7076_ok) .usehigh995 rectangle60_34x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h86 : z ≤ 86
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7079_ok) .usehigh995 rectangle60_34x0zone79 hg hr hR
      (show 79 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h108 : z ≤ 108
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7087_ok) .usehigh995 rectangle60_34x0zone87 hg hr hR
      (show 87 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h130 : z ≤ 130
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7109_ok) .usehigh995 rectangle60_34x0zone109 hg hr hR
      (show 109 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h165 : z ≤ 165
  · have hg : 1180 ≤ g := corner (d:=131) (t:=148) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b107_ok) .usehigh596 rectangle60_34x0zone131 hg hr hR
      (show 130 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  have hg : 1460 ≤ g := corner (d:=166) (t:=179) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b7165_ok) .usehigh736 rectangle60_34x0zone166 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)


theorem rectangle60_35x0 (hk : 35 ≤ k) (hu : k < 36)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 166) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h80 : z ≤ 80
  · have hg : 1040 ≤ g := by omega
    exact Hit.late (.limit (k:=35) .usehigh995 (by decide)) rectangle60_35x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 35 by omega)
  by_cases h87 : z ≤ 87
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1721_ok) .usehigh995 rectangle60_35x0zone81 hg hr hR
      (show 80 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  by_cases h109 : z ≤ 109
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1723_ok) .usehigh995 rectangle60_35x0zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  by_cases h134 : z ≤ 134
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1728_ok) .usehigh995 rectangle60_35x0zone110 hg hr hR
      (show 110 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  have hg : 1280 ≤ g := corner (d:=135) (t:=153) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1731_ok) .usehigh646 rectangle60_35x0zone135 hg hr hR
    (show 130 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)


theorem rectangle60_36x0 (hk : 36 ≤ k) (hu : k < 37)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 164) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h84 : z ≤ 84
  · have hg : 1040 ≤ g := by omega
    exact Hit.late .usehigh995 rectangle60_36x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 36 by omega)
  by_cases h96 : z ≤ 96
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1742_ok) .usehigh995 rectangle60_36x0zone85 hg hr hR
      (show 84 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)
  by_cases h127 : z ≤ 127
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1745_ok) .usehigh995 rectangle60_36x0zone97 hg hr hR
      (show 96 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)
  have hg : 1180 ≤ g := corner (d:=128) (t:=148) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1750_ok) .usehigh596 rectangle60_36x0zone128 hg hr hR
    (show 120 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)


theorem rectangle60_37x0 (hk : 37 ≤ k) (hu : k < 38)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 31635) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 163) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h80 : z ≤ 80
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h83 : z ≤ 83
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x0zone81 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h87 : z ≤ 87
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1762_ok) .usehigh994 rectangle60_37x0zone84 hg hr hR
      (show 84 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h96 : z ≤ 96
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1763_ok) .usehigh994 rectangle60_37x0zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h116 : z ≤ 116
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1765_ok) .usehigh994 rectangle60_37x0zone97 hg hr hR
      (show 96 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  have hg : 1140 ≤ g := corner (d:=117) (t:=140) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1769_ok) .usehigh573 rectangle60_37x0zone117 hg hr hR
    (show 115 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 38 by omega)


theorem rectangle60_37x1 (hk : 37 ≤ k) (hu : k < 38)
    (hr : 31636 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 163) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h87 : z ≤ 87
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x1zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1763_ok) .usehigh994 rectangle60_37x1zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1766_ok) .usehigh994 rectangle60_37x1zone102 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  have hg : 1140 ≤ g := corner (d:=125) (t:=147) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1770_ok) .usehigh573 rectangle60_37x1zone125 hg hr hR
    (show 120 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 38 by omega)


theorem rectangle60_38x0 (hk : 38 ≤ k) (hu : k < 39)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 162) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h82 : z ≤ 82
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h86 : z ≤ 86
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone83 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h88 : z ≤ 88
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone87 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h93 : z ≤ 93
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1783_ok) .usehigh994 rectangle60_38x0zone89 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h103 : z ≤ 103
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1784_ok) .usehigh994 rectangle60_38x0zone94 hg hr hR
      (show 92 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h117 : z ≤ 117
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1786_ok) .usehigh994 rectangle60_38x0zone104 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1140 ≤ g := corner (d:=118) (t:=142) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1789_ok) .usehigh573 rectangle60_38x0zone118 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 39 by omega)
  have hg : 1460 ≤ g := corner (d:=159) (t:=177) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1793_ok) .usehigh733 rectangle60_38x0zone159 hg hr hR
    (show 150 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 39 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60Map60 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b5676 : Early.Band := ⟨76,28,4400,3637,174401⟩
private theorem fee60b5676_ok : Early.Paid fee60b5676 := by rwk
private def fee60b5706 : Early.Band := ⟨106,28,6200,2581,0⟩
private theorem fee60b5706_ok : Early.Paid fee60b5706 := by rwk
private def fee60b5722 : Early.Band := ⟨122,28,6600,2425,0⟩
private theorem fee60b5722_ok : Early.Paid fee60b5722 := by rwk
private def fee60b5724 : Early.Band := ⟨124,28,6650,2407,0⟩
private theorem fee60b5724_ok : Early.Paid fee60b5724 := by rwk
private def fee60b5732 : Early.Band := ⟨132,28,6850,2336,0⟩
private theorem fee60b5732_ok : Early.Paid fee60b5732 := by rwk
private def fee60b5750 : Early.Band := ⟨150,28,7300,2192,0⟩
private theorem fee60b5750_ok : Early.Paid fee60b5750 := by rwk
private def fee60b5876 : Early.Band := ⟨76,29,4100,3903,0⟩
private theorem fee60b5876_ok : Early.Paid fee60b5876 := by rwk
private def fee60b6105 : Early.Band := ⟨105,30,6150,2602,0⟩
private theorem fee60b6105_ok : Early.Paid fee60b6105 := by rwk
private def fee60b6107 : Early.Band := ⟨107,30,6200,2581,0⟩
private theorem fee60b6107_ok : Early.Paid fee60b6107 := by rwk
private def fee60b6115 : Early.Band := ⟨115,30,6400,2500,0⟩
private theorem fee60b6115_ok : Early.Paid fee60b6115 := by rwk
private def fee60b6125 : Early.Band := ⟨125,30,6650,2407,0⟩
private theorem fee60b6125_ok : Early.Paid fee60b6125 := by rwk
private def fee60b6129 : Early.Band := ⟨129,30,6750,2371,0⟩
private theorem fee60b6129_ok : Early.Paid fee60b6129 := by rwk
private def fee60b6135 : Early.Band := ⟨135,30,6900,2319,0⟩
private theorem fee60b6135_ok : Early.Paid fee60b6135 := by rwk
private def fee60b6141 : Early.Band := ⟨141,30,7050,2270,0⟩
private theorem fee60b6141_ok : Early.Paid fee60b6141 := by rwk
private def fee60b6147 : Early.Band := ⟨147,30,7200,2223,0⟩
private theorem fee60b6147_ok : Early.Paid fee60b6147 := by rwk
private def fee60b6153 : Early.Band := ⟨153,30,7350,2177,0⟩
private theorem fee60b6153_ok : Early.Paid fee60b6153 := by rwk
private def fee60b6159 : Early.Band := ⟨159,30,7500,2134,0⟩
private theorem fee60b6159_ok : Early.Paid fee60b6159 := by rwk
private def fee60b6165 : Early.Band := ⟨165,30,7650,2092,0⟩
private theorem fee60b6165_ok : Early.Paid fee60b6165 := by rwk
private def fee60b6171 : Early.Band := ⟨171,30,7800,2052,0⟩
private theorem fee60b6171_ok : Early.Paid fee60b6171 := by rwk
private def fee60b6338 : Early.Band := ⟨138,31,6950,2303,0⟩
private theorem fee60b6338_ok : Early.Paid fee60b6338 := by rwk
private def fee60b6350 : Early.Band := ⟨150,31,7250,2207,0⟩
private theorem fee60b6350_ok : Early.Paid fee60b6350 := by rwk
private theorem rectangle60_27x0zone76 : FirstGrid.Region fee60b5676 high990 27 28075 29208 105 := by rwk
private theorem rectangle60_27x0zone106 : FirstGrid.Region fee60b5706 high990 27 28075 29208 121 := by rwk
private theorem rectangle60_27x0zone122 : FirstGrid.Region fee60b5722 high990 27 28075 29208 124 := by rwk
private theorem rectangle60_27x0zone125 : FirstGrid.Region fee60b6125 high579 27 28075 29208 131 := by rwk
private theorem rectangle60_27x0zone132 : FirstGrid.Region fee60b5732 high589 27 28075 29208 135 := by rwk
private theorem rectangle60_27x0zone136 : FirstGrid.Region fee60b6135 high589 27 28075 29208 136 := by rwk
private theorem rectangle60_27x0zone137 : FirstGrid.Region fee60b6135 high639 27 28075 29208 147 := by rwk
private theorem rectangle60_27x0zone148 : FirstGrid.Region fee60b6147 high639 27 28075 29208 149 := by rwk
private theorem rectangle60_27x0zone150 : FirstGrid.Region fee60b5750 high992 27 28075 29208 164 := by rwk
private theorem rectangle60_27x0zone165 : FirstGrid.Region fee60b6165 high993 27 28075 29208 175 := by rwk
private theorem rectangle60_27x1zone76 : FirstGrid.Region fee60b5676 high990 27 29209 32686 106 := by rwk
private theorem rectangle60_27x1zone107 : FirstGrid.Region fee60b6107 high990 27 29209 32686 121 := by rwk
private theorem rectangle60_27x1zone122 : FirstGrid.Region fee60b5722 high990 27 29209 32686 123 := by rwk
private theorem rectangle60_27x1zone124 : FirstGrid.Region fee60b5724 high579 27 29209 32686 130 := by rwk
private theorem rectangle60_27x1zone131 : FirstGrid.Region fee60b6129 high589 27 29209 32686 135 := by rwk
private theorem rectangle60_27x1zone136 : FirstGrid.Region fee60b6135 high589 27 29209 32686 136 := by rwk
private theorem rectangle60_27x1zone137 : FirstGrid.Region fee60b6135 high639 27 29209 32686 147 := by rwk
private theorem rectangle60_27x1zone148 : FirstGrid.Region fee60b6147 high639 27 29209 32686 150 := by rwk
private theorem rectangle60_27x1zone151 : FirstGrid.Region fee60b5750 high992 27 29209 32686 164 := by rwk
private theorem rectangle60_27x1zone165 : FirstGrid.Region fee60b6165 high993 27 29209 32686 175 := by rwk
private theorem rectangle60_27x2zone76 : FirstGrid.Region fee60b5676 high990 27 32687 33500 114 := by rwk
private theorem rectangle60_27x2zone115 : FirstGrid.Region fee60b6115 high990 27 32687 33500 128 := by rwk
private theorem rectangle60_27x2zone129 : FirstGrid.Region fee60b6129 high589 27 32687 33500 142 := by rwk
private theorem rectangle60_27x2zone143 : FirstGrid.Region fee60b6141 high639 27 32687 33500 158 := by rwk
private theorem rectangle60_27x2zone159 : FirstGrid.Region fee60b6159 high709 27 32687 33500 175 := by rwk
private theorem rectangle60_28x0zone76 : FirstGrid.Region fee60b5876 high990 28 28075 33500 104 := by rwk
private theorem rectangle60_28x0zone105 : FirstGrid.Region fee60b6105 high990 28 28075 33500 124 := by rwk
private theorem rectangle60_28x0zone125 : FirstGrid.Region fee60b6125 high589 28 28075 33500 137 := by rwk
private theorem rectangle60_28x0zone138 : FirstGrid.Region fee60b6338 high639 28 28075 33500 151 := by rwk
private theorem rectangle60_28x0zone152 : FirstGrid.Region fee60b6350 high639 28 28075 33500 153 := by rwk
private theorem rectangle60_28x0zone154 : FirstGrid.Region fee60b6153 high709 28 28075 33500 171 := by rwk
private theorem rectangle60_28x0zone172 : FirstGrid.Region fee60b6171 high780 28 28075 33500 174 := by rwk

theorem rectangle60_27x0 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 29208) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h105 : z ≤ 105
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h121 : z ≤ 121
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5706_ok) .usehigh990 rectangle60_27x0zone106 hg hr hR
      (show 106 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5722_ok) .usehigh990 rectangle60_27x0zone122 hg hr hR
      (show 122 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h131 : z ≤ 131
  · have hg : 1140 ≤ g := corner (d:=125) (t:=132) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6125_ok) .usehigh579 rectangle60_27x0zone125 hg hr hR
      (show 125 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h135 : z ≤ 135
  · have hg : 1160 ≤ g := corner (d:=132) (t:=139) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5732_ok) .usehigh589 rectangle60_27x0zone132 hg hr hR
      (show 132 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 28 by omega)
  by_cases h136 : z ≤ 136
  · have hg : 1160 ≤ g := corner (d:=136) (t:=143) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh589 rectangle60_27x0zone136 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h147 : z ≤ 147
  · have hg : 1260 ≤ g := corner (d:=137) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh639 rectangle60_27x0zone137 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h149 : z ≤ 149
  · have hg : 1260 ≤ g := corner (d:=148) (t:=154) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6147_ok) .usehigh639 rectangle60_27x0zone148 hg hr hR
      (show 147 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h164 : z ≤ 164
  · have hg : 1360 ≤ g := corner (d:=150) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5750_ok) .usehigh992 rectangle60_27x0zone150 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 28 by omega)
  have hg : 1500 ≤ g := corner (d:=165) (t:=170) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6165_ok) .usehigh993 rectangle60_27x0zone165 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 30 by omega)


theorem rectangle60_27x1 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 29209 ≤ ρ) (hR : ρ ≤ 32686) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h106 : z ≤ 106
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x1zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h121 : z ≤ 121
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6107_ok) .usehigh990 rectangle60_27x1zone107 hg hr hR
      (show 107 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h123 : z ≤ 123
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5722_ok) .usehigh990 rectangle60_27x1zone122 hg hr hR
      (show 122 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h130 : z ≤ 130
  · have hg : 1140 ≤ g := corner (d:=124) (t:=131) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5724_ok) .usehigh579 rectangle60_27x1zone124 hg hr hR
      (show 124 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 28 by omega)
  by_cases h135 : z ≤ 135
  · have hg : 1160 ≤ g := corner (d:=131) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6129_ok) .usehigh589 rectangle60_27x1zone131 hg hr hR
      (show 129 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h136 : z ≤ 136
  · have hg : 1160 ≤ g := corner (d:=136) (t:=143) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh589 rectangle60_27x1zone136 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h147 : z ≤ 147
  · have hg : 1260 ≤ g := corner (d:=137) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh639 rectangle60_27x1zone137 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h150 : z ≤ 150
  · have hg : 1260 ≤ g := corner (d:=148) (t:=154) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6147_ok) .usehigh639 rectangle60_27x1zone148 hg hr hR
      (show 147 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h164 : z ≤ 164
  · have hg : 1360 ≤ g := corner (d:=151) (t:=157) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5750_ok) .usehigh992 rectangle60_27x1zone151 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 28 by omega)
  have hg : 1500 ≤ g := corner (d:=165) (t:=170) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6165_ok) .usehigh993 rectangle60_27x1zone165 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 30 by omega)


theorem rectangle60_27x2 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 32687 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h114 : z ≤ 114
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x2zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h128 : z ≤ 128
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6115_ok) .usehigh990 rectangle60_27x2zone115 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h142 : z ≤ 142
  · have hg : 1160 ≤ g := corner (d:=129) (t:=136) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6129_ok) .usehigh589 rectangle60_27x2zone129 hg hr hR
      (show 129 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1260 ≤ g := corner (d:=143) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6141_ok) .usehigh639 rectangle60_27x2zone143 hg hr hR
      (show 141 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  have hg : 1400 ≤ g := corner (d:=159) (t:=165) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6159_ok) .usehigh709 rectangle60_27x2zone159 hg hr hR
    (show 159 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)


theorem rectangle60_28x0 (hk : 28 ≤ k) (hu : k < 29)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 174) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h104 : z ≤ 104
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5876_ok) .usehigh990 rectangle60_28x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 29 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6105_ok) .usehigh990 rectangle60_28x0zone105 hg hr hR
      (show 105 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h137 : z ≤ 137
  · have hg : 1160 ≤ g := corner (d:=125) (t:=134) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6125_ok) .usehigh589 rectangle60_28x0zone125 hg hr hR
      (show 125 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h151 : z ≤ 151
  · have hg : 1260 ≤ g := corner (d:=138) (t:=146) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6338_ok) .usehigh639 rectangle60_28x0zone138 hg hr hR
      (show 138 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 31 by omega)
  by_cases h153 : z ≤ 153
  · have hg : 1260 ≤ g := corner (d:=152) (t:=159) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6350_ok) .usehigh639 rectangle60_28x0zone152 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 31 by omega)
  by_cases h171 : z ≤ 171
  · have hg : 1400 ≤ g := corner (d:=154) (t:=161) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6153_ok) .usehigh709 rectangle60_28x0zone154 hg hr hR
      (show 153 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  have hg : 1560 ≤ g := corner (d:=172) (t:=178) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6171_ok) .usehigh780 rectangle60_28x0zone172 hg hr hR
    (show 171 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 30 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60Done -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false


def Thresholds (k g : Nat) : Prop :=
  1020 ≤ g ∧ (k < 39 → 1040 ≤ g) ∧ (k < 34 → 1060 ≤ g) ∧ (k < 29 → 1080 ≤ g)

theorem certificate {s j z k g : Nat} (hs : 60 ≤ s) (hS : s < 75)
    (hj : 123 ≤ j) (hJ : j ≤ 200) (hz : 76 ≤ z) (hk : 27 ≤ k) (hK : k < 43)
    (hc : 250000*k + 625*(z*z) < 5100^2) (hp : Price j z k g)
    (h : Thresholds k g) : Hit (10000 + 250*s + 25*j) z k g := by
  have hl : 28075 ≤ 10000 + 250*s + 25*j := by omega
  have hu : 10000 + 250*s + 25*j ≤ 33500 := by omega
  have cap {K d : Nat} (hK : K ≤ k) (hd : 5100^2 ≤ 250000*K + 625*((d+1)*(d+1))) :
      z ≤ d := by
    apply Nat.le_of_not_gt
    intro hx
    have ht := Nat.mul_le_mul (show d+1 ≤ z by omega) (show d+1 ≤ z by omega)
    omega
  obtain ⟨g1020,h1040,h1060,h1080⟩ := h
  by_cases h42 : 42 ≤ k
  · have hd : z ≤ 157 := cap h42 (by decide)
    exact rectangle60_42x0 h42 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h41 : 41 ≤ k
  · have hd : z ≤ 158 := cap h41 (by decide)
    exact rectangle60_41x0 h41 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h40 : 40 ≤ k
  · have hd : z ≤ 160 := cap h40 (by decide)
    by_cases y30036 : 10000 + 250*s + 25*j ≤ 30036
    · exact rectangle60_40x0 h40 (by omega) (by omega) (by omega) g1020 hz hd hp
    exact rectangle60_40x1 h40 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h39 : 39 ≤ k
  · have hd : z ≤ 161 := cap h39 (by decide)
    exact rectangle60_39x0 h39 (by omega) (by omega) (by omega) g1020 hz hd hp
  have g1040 := h1040 (by omega)
  by_cases h38 : 38 ≤ k
  · have hd : z ≤ 162 := cap h38 (by decide)
    exact rectangle60_38x0 h38 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h37 : 37 ≤ k
  · have hd : z ≤ 163 := cap h37 (by decide)
    by_cases y31635 : 10000 + 250*s + 25*j ≤ 31635
    · exact rectangle60_37x0 h37 (by omega) (by omega) (by omega) g1040 hz hd hp
    exact rectangle60_37x1 h37 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h36 : 36 ≤ k
  · have hd : z ≤ 164 := cap h36 (by decide)
    exact rectangle60_36x0 h36 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h35 : 35 ≤ k
  · have hd : z ≤ 166 := cap h35 (by decide)
    exact rectangle60_35x0 h35 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h34 : 34 ≤ k
  · have hd : z ≤ 167 := cap h34 (by decide)
    exact rectangle60_34x0 h34 (by omega) (by omega) (by omega) g1040 hz hd hp
  have g1060 := h1060 (by omega)
  by_cases h33 : 33 ≤ k
  · have hd : z ≤ 168 := cap h33 (by decide)
    exact rectangle60_33x0 h33 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h32 : 32 ≤ k
  · have hd : z ≤ 169 := cap h32 (by decide)
    exact rectangle60_32x0 h32 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h31 : 31 ≤ k
  · have hd : z ≤ 170 := cap h31 (by decide)
    exact rectangle60_31x0 h31 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h30 : 30 ≤ k
  · have hd : z ≤ 172 := cap h30 (by decide)
    by_cases y33134 : 10000 + 250*s + 25*j ≤ 33134
    · exact rectangle60_30x0 h30 (by omega) (by omega) (by omega) g1060 hz hd hp
    exact rectangle60_30x1 h30 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h29 : 29 ≤ k
  · have hd : z ≤ 173 := cap h29 (by decide)
    exact rectangle60_29x0 h29 (by omega) (by omega) (by omega) g1060 hz hd hp
  have g1080 := h1080 (by omega)
  by_cases h28 : 28 ≤ k
  · have hd : z ≤ 174 := cap h28 (by decide)
    exact rectangle60_28x0 h28 (by omega) (by omega) (by omega) g1080 hz hd hp
  have hd : z ≤ 175 := cap hk (by decide)
  by_cases y29208 : 10000 + 250*s + 25*j ≤ 29208
  · exact rectangle60_27x0 hk (by omega) (by omega) (by omega) g1080 hz hd hp
  by_cases y32686 : 10000 + 250*s + 25*j ≤ 32686
  · exact rectangle60_27x1 hk (by omega) (by omega) (by omega) g1080 hz hd hp
  exact rectangle60_27x2 hk (by omega) (by omega) (by omega) g1080 hz hd hp

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60FromGate -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem exact_price (h : priceGate i j k) (hd : j ≤ i) :
    Price j (i-j) k (5*i-(j+1)) := by
  have c : 400*(k:ℤ) + (if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2)
      < 8800 + ((j:ℤ)+1)^2 := h.2.1
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j),← Nat.cast_sub hd, pow_two, pow_two] at c
  exact ⟨by exact_mod_cast c,by omega⟩

theorem necessary_hit (hs : 60 ≤ s) (hS : s < 75)
    (hj : 123 ≤ j) (hJ : j ≤ 200) (hz : j+76 ≤ i) (hk : 27 ≤ k) (hK : k < 43)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (h : Thresholds k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) :
    Hit (10000 + 250*s + 25*j) (i-j) k (5*i-(j+1)) :=
  certificate hs hS hj hJ (by omega) hk hK hc (exact_price hn.gate (by omega)) h

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60Grid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w D V q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- The final center band fixes all five real parameters, including its weight.
Use the right cell at 25, the last cell at 41. -/
theorem late_grid (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 124 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      (a < 28.75 → s < 75) ∧ TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 60 ≤ s := le_of_not_gt (fun h => not_lt_of_ge ha.1 (h₆.mp h))
  have hs75 (ha' : a < 28.75) : s < 75 := by
    have hh := he.1
    unfold centerLo at hh
    exact_mod_cast (show (s:ℝ)<75 by linarith only [hh,ha'])
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hm : Marked.ThreeBounds (R (p.fit T)) a := by
    exact ⟨fun h => by linarith only [h,ha.1,le_abs_self a],
      fun h => by linarith only [h,ha.1,le_abs_self a],fun _ => hi.risk⟩
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  refine ⟨s,i,j,k,(∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))),
    Packet.L p.source (Iic (a+q)) T (p.fit T),hs',hs,he,hs75,hh,hg,?_⟩
  cases row_code hb h₄ h₆ <;> first | omega | exact hn

theorem risk_cell (hh : TieBox i j k q D V) (hv : 0.27 ≤ V) : 27 ≤ k := by
  have hu := hh.vCell.2
  unfold floorV at hu
  have : 26 < k := by exact_mod_cast (show (26:ℝ)<k by linarith only [hu,hv])
  omega

theorem small_cell (hh : TieBox i j k q D V) (hq : q < 4.5)
    (hd : 0.25 ≤ D) (hv : V < 0.42) : j ≤ 179 ∧ j+10 ≤ i ∧ k < 42 := by
  have h₁ := hh.qCell.1
  have h₂ := hh.dCell.2
  have h₃ := hh.vCell.1
  unfold floorD node at h₂
  unfold node at h₁
  unfold floorV at h₃
  have hj : j < 180 := by exact_mod_cast (show (j:ℝ) < 180 by linarith only [h₁,hq])
  have hi : j+9 < i := by exact_mod_cast (show (j:ℝ)+9 < i by linarith only [h₂,hd])
  have hk : k < 42 := by exact_mod_cast (show (k:ℝ) < 42 by linarith only [h₃,hv])
  omega

/-- The price gate alone supplies the quadratic cap through j=180. -/
theorem gate_cap (hg : priceGate i j k) (hj : j ≤ 180) (hd : j ≤ i) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have h₁ := (exact_price hg hd).1
  have h₂ := Nat.mul_le_mul (show j+1 ≤ 181 by omega) (show j+1 ≤ 181 by omega)
  omega

/-- For larger offsets the real expense gives a second way to pay the same cap. -/
theorem real_cap (hh : TieBox i j k q D V) (hd : j ≤ i)
    (hc : V + 0.04*D^2 < 1.0404) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have h₁ := hh.vCell.1
  have h₂ := hh.dCell.1
  unfold floorV at h₁
  unfold floorD node at h₂
  have h₃ : ((i-j:ℕ):ℝ)/40 ≤ D := by
    rw [Nat.cast_sub hd]
    linarith only [h₂]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  exact_mod_cast (show 250000*(k:ℝ) + 625*(((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ)) < 5100^2 by
    linarith only [hc,h₁,h₄])

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end
