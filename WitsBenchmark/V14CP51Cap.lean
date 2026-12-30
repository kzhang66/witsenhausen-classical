/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWCP46BackII
public import WitsBenchmark.BWFee0







public import WitsBenchmark.V14NewRapidRayP000_M
public import WitsBenchmark.BWCP47BackIII
public import WitsBenchmark.V14CP47Strict
public import WitsBenchmark.V14NewRapidRows60Ray


public import WitsBenchmark.BWCP47BackLast
public import WitsBenchmark.V14CP45Trace_M
public import WitsBenchmark.BWCP49BackIIIb
public import WitsBenchmark.BWCP47BackIIb

public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14NewRapidRows60Grid

/- Source module: BWCP46BackStart -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackStart0_0_101 : Window 0 0 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_0_101
private theorem winBackStart0_0_106 : Window 0 0 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_0_106
private theorem winBackStart0_1_101 : Window 1 1 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_1_101
private theorem winBackStart0_1_106 : Window 1 1 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_1_106
private theorem winBackStart0_2_101 : Window 2 2 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_2_101
private theorem winBackStart0_2_106 : Window 2 2 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_2_106
private theorem winBackStart0_3_101 : Window 3 3 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_3_101
private theorem winBackStart0_3_106 : Window 3 3 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_3_106
private theorem winBackStart0_4_101 : Window 4 4 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_4_101
private theorem winBackStart0_4_106 : Window 4 4 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_4_106
private theorem wBackStart0 : Window 0 4 5 101 110 4496 :=
  (windowS (windowS (windowJ winBackStart0_0_101 winBackStart0_0_106) (windowJ winBackStart0_1_101 winBackStart0_1_106)) (windowS (windowJ winBackStart0_2_101 winBackStart0_2_106) (windowS (windowJ winBackStart0_3_101 winBackStart0_3_106) (windowJ winBackStart0_4_101 winBackStart0_4_106))))
private theorem leafBackStart0_101 : Branch 0 101 5 4496 110 101 101 :=
  leaf (z:=7593) (d:=80) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_102 : Branch 0 101 5 4496 110 102 103 :=
  leaf (z:=7593) (d:=70) (g:=4092) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_104 : Branch 0 101 5 4496 110 104 106 :=
  leaf (z:=7593) (d:=50) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_107 : Branch 0 101 5 4496 110 107 110 :=
  leaf (z:=7593) (d:=20) (g:=4342) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackStart0 : Cover 0 4 5 101 110 0 := cover wBackStart0 (join (join leafBackStart0_101 leafBackStart0_102) (join leafBackStart0_104 leafBackStart0_107))
theorem certifiedBackStart : Cover 0 4 5 101 110 0 := cBackStart0
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
end

/- Source module: BWCP46BackNext -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackNext0_5_101 : Window 5 5 5 101 104 4768 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext0_5_101
private theorem winBackNext0_6_101 : Window 6 6 5 101 104 4768 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext0_6_101
private theorem wBackNext0 : Window 5 6 5 101 104 4768 :=
  (windowS winBackNext0_5_101 winBackNext0_6_101)
private theorem leafBackNext0_101 : Branch 5 101 5 4768 104 101 101 :=
  leaf (z:=9475) (d:=20) (g:=4102) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext0_102 : Branch 5 101 5 4768 104 102 103 :=
  leaf (z:=9475) (d:=10) (g:=4152) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext0_104 : Branch 5 101 5 4768 104 104 104 :=
  leaf (z:=9475) (d:=0) (g:=4242) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext0 : Cover 5 6 5 101 104 0 := cover wBackNext0 (join leafBackNext0_101 (join leafBackNext0_102 leafBackNext0_104))
private theorem winBackNext1_5_105 : Window 5 5 5 105 109 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_5_105
private theorem winBackNext1_5_110 : Window 5 5 5 110 111 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_5_110
private theorem winBackNext1_6_105 : Window 6 6 5 105 109 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_6_105
private theorem winBackNext1_6_110 : Window 6 6 5 110 111 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_6_110
private theorem wBackNext1 : Window 5 6 5 105 111 4738 :=
  (windowS (windowJ winBackNext1_5_105 winBackNext1_5_110) (windowJ winBackNext1_6_105 winBackNext1_6_110))
private theorem leafBackNext1_101 : Branch 5 105 5 4738 111 101 101 :=
  leaf (z:=10138) (d:=90) (g:=4032) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_102 : Branch 5 105 5 4738 111 102 103 :=
  leaf (z:=10138) (d:=80) (g:=4082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_104 : Branch 5 105 5 4738 111 104 107 :=
  leaf (z:=10138) (d:=60) (g:=4182) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_108 : Branch 5 105 5 4738 111 108 111 :=
  leaf (z:=10138) (d:=20) (g:=4382) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext1 : Cover 5 6 5 105 111 0 := cover wBackNext1 (join (join leafBackNext1_101 leafBackNext1_102) (join leafBackNext1_104 leafBackNext1_108))
private theorem winBackNext2_5_112 : Window 5 5 5 112 116 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_5_112
private theorem winBackNext2_5_117 : Window 5 5 5 117 118 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_5_117
private theorem winBackNext2_6_112 : Window 6 6 5 112 116 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_6_112
private theorem winBackNext2_6_117 : Window 6 6 5 117 118 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_6_117
private theorem wBackNext2 : Window 5 6 5 112 118 4757 :=
  (windowS (windowJ winBackNext2_5_112 winBackNext2_5_117) (windowJ winBackNext2_6_112 winBackNext2_6_117))
private theorem leafBackNext2_101 : Branch 5 112 5 4757 118 101 101 :=
  leaf (z:=11410) (d:=160) (g:=3962) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_102 : Branch 5 112 5 4757 118 102 103 :=
  leaf (z:=11410) (d:=150) (g:=4012) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_104 : Branch 5 112 5 4757 118 104 107 :=
  leaf (z:=11410) (d:=130) (g:=4112) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_108 : Branch 5 112 5 4757 118 108 113 :=
  leaf (z:=11410) (d:=90) (g:=4312) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_114 : Branch 5 112 5 4757 118 114 118 :=
  leaf (z:=11410) (d:=30) (g:=4612) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext2 : Cover 5 6 5 112 118 0 := cover wBackNext2 (join (join leafBackNext2_101 leafBackNext2_102) (join leafBackNext2_104 (join leafBackNext2_108 leafBackNext2_114)))
private theorem winBackNext3_5_119 : Window 5 5 5 119 123 4710 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext3_5_119
private theorem winBackNext3_6_119 : Window 6 6 5 119 123 4710 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext3_6_119
private theorem wBackNext3 : Window 5 6 5 119 123 4710 :=
  (windowS winBackNext3_5_119 winBackNext3_6_119)
private theorem leafBackNext3_101 : Branch 5 119 5 4710 123 101 101 :=
  leaf (z:=12844) (d:=210) (g:=3810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_102 : Branch 5 119 5 4710 123 102 103 :=
  leaf (z:=12844) (d:=200) (g:=3860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_104 : Branch 5 119 5 4710 123 104 107 :=
  leaf (z:=12844) (d:=180) (g:=3960) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_108 : Branch 5 119 5 4710 123 108 113 :=
  leaf (z:=12844) (d:=140) (g:=4160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_114 : Branch 5 119 5 4710 123 114 122 :=
  leaf (z:=12844) (d:=80) (g:=4460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_123 : Branch 5 119 5 4710 123 123 123 :=
  leaf (z:=12844) (d:=0) (g:=4900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext3 : Cover 5 6 5 119 123 0 := cover wBackNext3 (join (join leafBackNext3_101 (join leafBackNext3_102 leafBackNext3_104)) (join leafBackNext3_108 (join leafBackNext3_114 leafBackNext3_123)))
private theorem winBackNext4_5_124 : Window 5 5 5 124 128 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_5_124
private theorem winBackNext4_5_129 : Window 5 5 5 129 133 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_5_129
private theorem winBackNext4_6_124 : Window 6 6 5 124 128 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_6_124
private theorem winBackNext4_6_129 : Window 6 6 5 129 133 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_6_129
private theorem wBackNext4 : Window 5 6 5 124 133 4682 :=
  (windowS (windowJ winBackNext4_5_124 winBackNext4_5_129) (windowJ winBackNext4_6_124 winBackNext4_6_129))
private theorem leafBackNext4_101 : Branch 5 124 5 4682 133 101 101 :=
  leaf (z:=13978) (d:=310) (g:=3710) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_102 : Branch 5 124 5 4682 133 102 103 :=
  leaf (z:=13978) (d:=300) (g:=3760) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_104 : Branch 5 124 5 4682 133 104 107 :=
  leaf (z:=13978) (d:=280) (g:=3860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_108 : Branch 5 124 5 4682 133 108 114 :=
  leaf (z:=13978) (d:=240) (g:=4060) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_115 : Branch 5 124 5 4682 133 115 123 :=
  leaf (z:=13978) (d:=170) (g:=4410) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_124 : Branch 5 124 5 4682 133 124 133 :=
  leaf (z:=13978) (d:=80) (g:=4860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext4 : Cover 5 6 5 124 133 0 := cover wBackNext4 (join (join leafBackNext4_101 (join leafBackNext4_102 leafBackNext4_104)) (join leafBackNext4_108 (join leafBackNext4_115 leafBackNext4_124)))
private theorem winBackNext5_5_134 : Window 5 5 5 134 138 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_134
private theorem winBackNext5_5_139 : Window 5 5 5 139 143 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_139
private theorem winBackNext5_5_144 : Window 5 5 5 144 148 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_144
private theorem winBackNext5_5_149 : Window 5 5 5 149 153 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_149
private theorem winBackNext5_5_154 : Window 5 5 5 154 158 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_154
private theorem winBackNext5_6_134 : Window 6 6 5 134 138 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_134
private theorem winBackNext5_6_139 : Window 6 6 5 139 143 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_139
private theorem winBackNext5_6_144 : Window 6 6 5 144 148 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_144
private theorem winBackNext5_6_149 : Window 6 6 5 149 153 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_149
private theorem winBackNext5_6_154 : Window 6 6 5 154 158 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_154
private theorem wBackNext5 : Window 5 6 5 134 158 4636 :=
  (windowS (windowJ (windowJ winBackNext5_5_134 winBackNext5_5_139) (windowJ winBackNext5_5_144 (windowJ winBackNext5_5_149 winBackNext5_5_154))) (windowJ (windowJ winBackNext5_6_134 winBackNext5_6_139) (windowJ winBackNext5_6_144 (windowJ winBackNext5_6_149 winBackNext5_6_154))))
private theorem leafBackNext5_101 : Branch 5 134 5 4636 158 101 101 :=
  leaf (z:=16565) (d:=560) (g:=3460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_102 : Branch 5 134 5 4636 158 102 103 :=
  leaf (z:=16565) (d:=550) (g:=3510) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_104 : Branch 5 134 5 4636 158 104 107 :=
  leaf (z:=16565) (d:=530) (g:=3610) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_108 : Branch 5 134 5 4636 158 108 114 :=
  leaf (z:=16565) (d:=490) (g:=3810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_115 : Branch 5 134 5 4636 158 115 124 :=
  leaf (z:=16565) (d:=420) (g:=4160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_125 : Branch 5 134 5 4636 158 125 136 :=
  leaf (z:=16565) (d:=320) (g:=4660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_137 : Branch 5 134 5 4636 158 137 147 :=
  leaf (z:=16565) (d:=200) (g:=5260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_148 : Branch 5 134 5 4636 158 148 155 :=
  leaf (z:=16565) (d:=90) (g:=5810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_156 : Branch 5 134 5 4636 158 156 158 :=
  leaf (z:=16565) (d:=10) (g:=6210) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext5 : Cover 5 6 5 134 158 0 := cover wBackNext5 (join (join (join leafBackNext5_101 leafBackNext5_102) (join leafBackNext5_104 leafBackNext5_108)) (join (join leafBackNext5_115 leafBackNext5_125) (join leafBackNext5_137 (join leafBackNext5_148 leafBackNext5_156))))
private theorem winBackNext6_5_159 : Window 5 5 5 159 163 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_159
private theorem winBackNext6_5_164 : Window 5 5 5 164 168 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_164
private theorem winBackNext6_5_169 : Window 5 5 5 169 173 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_169
private theorem winBackNext6_6_159 : Window 6 6 5 159 163 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_159
private theorem winBackNext6_6_164 : Window 6 6 5 164 168 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_164
private theorem winBackNext6_6_169 : Window 6 6 5 169 173 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_169
private theorem wBackNext6 : Window 5 6 5 159 173 4558 :=
  (windowS (windowJ winBackNext6_5_159 (windowJ winBackNext6_5_164 winBackNext6_5_169)) (windowJ winBackNext6_6_159 (windowJ winBackNext6_6_164 winBackNext6_6_169)))
private theorem leafBackNext6_101 : Branch 5 159 5 4558 173 101 109 :=
  leaf (z:=25424) (d:=710) (g:=3310) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_110 : Branch 5 159 5 4558 173 110 124 :=
  leaf (z:=25424) (d:=620) (g:=3760) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_125 : Branch 5 159 5 4558 173 125 142 :=
  leaf (z:=25424) (d:=470) (g:=4510) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_143 : Branch 5 159 5 4558 173 143 157 :=
  leaf (z:=25424) (d:=290) (g:=5410) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_158 : Branch 5 159 5 4558 173 158 167 :=
  leaf (z:=25424) (d:=140) (g:=6160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_168 : Branch 5 159 5 4558 173 168 172 :=
  leaf (z:=25424) (d:=40) (g:=6660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_173 : Branch 5 159 5 4558 173 173 173 :=
  leaf (z:=25424) (d:=0) (g:=6900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext6 : Cover 5 6 5 159 173 0 := cover wBackNext6 (join (join leafBackNext6_101 (join leafBackNext6_110 leafBackNext6_125)) (join (join leafBackNext6_143 leafBackNext6_158) (join leafBackNext6_168 leafBackNext6_173)))
private theorem winBackNext7_5_174 : Window 5 5 5 174 178 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_5_174
private theorem winBackNext7_5_179 : Window 5 5 5 179 179 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_5_179
private theorem winBackNext7_6_174 : Window 6 6 5 174 178 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_6_174
private theorem winBackNext7_6_179 : Window 6 6 5 179 179 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_6_179
private theorem wBackNext7 : Window 5 6 5 174 179 4409 :=
  (windowS (windowJ winBackNext7_5_174 winBackNext7_5_179) (windowJ winBackNext7_6_174 winBackNext7_6_179))
private theorem leafBackNext7_101 : Branch 5 174 5 4409 179 101 117 :=
  leaf (z:=32996) (d:=770) (g:=3250) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_118 : Branch 5 174 5 4409 179 118 141 :=
  leaf (z:=32996) (d:=600) (g:=4100) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_142 : Branch 5 174 5 4409 179 142 162 :=
  leaf (z:=32996) (d:=360) (g:=5300) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_163 : Branch 5 174 5 4409 179 163 174 :=
  leaf (z:=32996) (d:=150) (g:=6350) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_175 : Branch 5 174 5 4409 179 175 179 :=
  leaf (z:=32996) (d:=30) (g:=6950) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext7 : Cover 5 6 5 174 179 0 := cover wBackNext7 (join (join leafBackNext7_101 leafBackNext7_118) (join leafBackNext7_142 (join leafBackNext7_163 leafBackNext7_175)))
theorem certifiedBackNext : Cover 5 6 5 101 179 0 := (merge (merge (merge cBackNext0 cBackNext1) (merge cBackNext2 cBackNext3)) (merge (merge cBackNext4 cBackNext5) (merge cBackNext6 cBackNext7)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
end

/- Source module: BWCP46BackBase -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackBase0_0_111 : Window 0 0 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_0_111
private theorem winBackBase0_0_116 : Window 0 0 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_0_116
private theorem winBackBase0_1_111 : Window 1 1 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_1_111
private theorem winBackBase0_1_116 : Window 1 1 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_1_116
private theorem winBackBase0_2_111 : Window 2 2 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_2_111
private theorem winBackBase0_2_116 : Window 2 2 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_2_116
private theorem winBackBase0_3_111 : Window 3 3 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_3_111
private theorem winBackBase0_3_116 : Window 3 3 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_3_116
private theorem winBackBase0_4_111 : Window 4 4 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_4_111
private theorem winBackBase0_4_116 : Window 4 4 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_4_116
private theorem wBackBase0 : Window 0 4 5 111 120 4431 :=
  (windowS (windowS (windowJ winBackBase0_0_111 winBackBase0_0_116) (windowJ winBackBase0_1_111 winBackBase0_1_116)) (windowS (windowJ winBackBase0_2_111 winBackBase0_2_116) (windowS (windowJ winBackBase0_3_111 winBackBase0_3_116) (windowJ winBackBase0_4_111 winBackBase0_4_116))))
private theorem leafBackBase0_101 : Branch 0 111 5 4431 120 101 101 :=
  leaf (z:=8910) (d:=180) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_102 : Branch 0 111 5 4431 120 102 103 :=
  leaf (z:=8910) (d:=170) (g:=3890) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_104 : Branch 0 111 5 4431 120 104 106 :=
  leaf (z:=8910) (d:=150) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_107 : Branch 0 111 5 4431 120 107 111 :=
  leaf (z:=8910) (d:=120) (g:=4140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_112 : Branch 0 111 5 4431 120 112 118 :=
  leaf (z:=8910) (d:=70) (g:=4390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_119 : Branch 0 111 5 4431 120 119 120 :=
  leaf (z:=8910) (d:=0) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase0 : Cover 0 4 5 111 120 0 := cover wBackBase0 (join (join leafBackBase0_101 (join leafBackBase0_102 leafBackBase0_104)) (join leafBackBase0_107 (join leafBackBase0_112 leafBackBase0_119)))
private theorem winBackBase1_0_121 : Window 0 0 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_121
private theorem winBackBase1_0_126 : Window 0 0 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_126
private theorem winBackBase1_0_131 : Window 0 0 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_131
private theorem winBackBase1_0_136 : Window 0 0 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_136
private theorem winBackBase1_1_121 : Window 1 1 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_121
private theorem winBackBase1_1_126 : Window 1 1 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_126
private theorem winBackBase1_1_131 : Window 1 1 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_131
private theorem winBackBase1_1_136 : Window 1 1 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_136
private theorem winBackBase1_2_121 : Window 2 2 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_121
private theorem winBackBase1_2_126 : Window 2 2 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_126
private theorem winBackBase1_2_131 : Window 2 2 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_131
private theorem winBackBase1_2_136 : Window 2 2 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_136
private theorem winBackBase1_3_121 : Window 3 3 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_121
private theorem winBackBase1_3_126 : Window 3 3 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_126
private theorem winBackBase1_3_131 : Window 3 3 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_131
private theorem winBackBase1_3_136 : Window 3 3 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_136
private theorem winBackBase1_4_121 : Window 4 4 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_121
private theorem winBackBase1_4_126 : Window 4 4 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_126
private theorem winBackBase1_4_131 : Window 4 4 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_131
private theorem winBackBase1_4_136 : Window 4 4 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_136
private theorem wBackBase1 : Window 0 4 5 121 140 4396 :=
  (windowS (windowS (windowJ (windowJ winBackBase1_0_121 winBackBase1_0_126) (windowJ winBackBase1_0_131 winBackBase1_0_136)) (windowJ (windowJ winBackBase1_1_121 winBackBase1_1_126) (windowJ winBackBase1_1_131 winBackBase1_1_136))) (windowS (windowJ (windowJ winBackBase1_2_121 winBackBase1_2_126) (windowJ winBackBase1_2_131 winBackBase1_2_136)) (windowS (windowJ (windowJ winBackBase1_3_121 winBackBase1_3_126) (windowJ winBackBase1_3_131 winBackBase1_3_136)) (windowJ (windowJ winBackBase1_4_121 winBackBase1_4_126) (windowJ winBackBase1_4_131 winBackBase1_4_136)))))
private theorem leafBackBase1_101 : Branch 0 121 5 4396 140 101 101 :=
  leaf (z:=10453) (d:=380) (g:=3640) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_102 : Branch 0 121 5 4396 140 102 103 :=
  leaf (z:=10453) (d:=370) (g:=3690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_104 : Branch 0 121 5 4396 140 104 107 :=
  leaf (z:=10453) (d:=350) (g:=3790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_108 : Branch 0 121 5 4396 140 108 113 :=
  leaf (z:=10453) (d:=310) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_114 : Branch 0 121 5 4396 140 114 122 :=
  leaf (z:=10453) (d:=250) (g:=4290) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_123 : Branch 0 121 5 4396 140 123 132 :=
  leaf (z:=10453) (d:=160) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_133 : Branch 0 121 5 4396 140 133 140 :=
  leaf (z:=10453) (d:=60) (g:=5240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase1 : Cover 0 4 5 121 140 0 := cover wBackBase1 (join (join leafBackBase1_101 (join leafBackBase1_102 leafBackBase1_104)) (join (join leafBackBase1_108 leafBackBase1_114) (join leafBackBase1_123 leafBackBase1_133)))
private theorem winBackBase2_0_141 : Window 0 0 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_141
private theorem winBackBase2_0_146 : Window 0 0 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_146
private theorem winBackBase2_0_151 : Window 0 0 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_151
private theorem winBackBase2_0_156 : Window 0 0 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_156
private theorem winBackBase2_0_161 : Window 0 0 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_161
private theorem winBackBase2_1_141 : Window 1 1 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_141
private theorem winBackBase2_1_146 : Window 1 1 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_146
private theorem winBackBase2_1_151 : Window 1 1 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_151
private theorem winBackBase2_1_156 : Window 1 1 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_156
private theorem winBackBase2_1_161 : Window 1 1 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_161
private theorem winBackBase2_2_141 : Window 2 2 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_141
private theorem winBackBase2_2_146 : Window 2 2 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_146
private theorem winBackBase2_2_151 : Window 2 2 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_151
private theorem winBackBase2_2_156 : Window 2 2 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_156
private theorem winBackBase2_2_161 : Window 2 2 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_161
private theorem winBackBase2_3_141 : Window 3 3 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_141
private theorem winBackBase2_3_146 : Window 3 3 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_146
private theorem winBackBase2_3_151 : Window 3 3 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_151
private theorem winBackBase2_3_156 : Window 3 3 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_156
private theorem winBackBase2_3_161 : Window 3 3 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_161
private theorem winBackBase2_4_141 : Window 4 4 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_141
private theorem winBackBase2_4_146 : Window 4 4 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_146
private theorem winBackBase2_4_151 : Window 4 4 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_151
private theorem winBackBase2_4_156 : Window 4 4 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_156
private theorem winBackBase2_4_161 : Window 4 4 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_161
private theorem wBackBase2 : Window 0 4 5 141 165 4462 :=
  (windowS (windowS (windowJ (windowJ winBackBase2_0_141 winBackBase2_0_146) (windowJ winBackBase2_0_151 (windowJ winBackBase2_0_156 winBackBase2_0_161))) (windowJ (windowJ winBackBase2_1_141 winBackBase2_1_146) (windowJ winBackBase2_1_151 (windowJ winBackBase2_1_156 winBackBase2_1_161)))) (windowS (windowJ (windowJ winBackBase2_2_141 winBackBase2_2_146) (windowJ winBackBase2_2_151 (windowJ winBackBase2_2_156 winBackBase2_2_161))) (windowS (windowJ (windowJ winBackBase2_3_141 winBackBase2_3_146) (windowJ winBackBase2_3_151 (windowJ winBackBase2_3_156 winBackBase2_3_161))) (windowJ (windowJ winBackBase2_4_141 winBackBase2_4_146) (windowJ winBackBase2_4_151 (windowJ winBackBase2_4_156 winBackBase2_4_161))))))
private theorem leafBackBase2_101 : Branch 0 141 5 4462 165 101 102 :=
  leaf (z:=14406) (d:=630) (g:=3390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_103 : Branch 0 141 5 4462 165 103 106 :=
  leaf (z:=14406) (d:=610) (g:=3490) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_107 : Branch 0 141 5 4462 165 107 113 :=
  leaf (z:=14406) (d:=570) (g:=3690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_114 : Branch 0 141 5 4462 165 114 123 :=
  leaf (z:=14406) (d:=500) (g:=4040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_124 : Branch 0 141 5 4462 165 124 135 :=
  leaf (z:=14406) (d:=400) (g:=4540) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_136 : Branch 0 141 5 4462 165 136 146 :=
  leaf (z:=14406) (d:=280) (g:=5140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_147 : Branch 0 141 5 4462 165 147 154 :=
  leaf (z:=14406) (d:=170) (g:=5690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_155 : Branch 0 141 5 4462 165 155 159 :=
  leaf (z:=14406) (d:=90) (g:=6090) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_160 : Branch 0 141 5 4462 165 160 162 :=
  leaf (z:=14406) (d:=40) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_163 : Branch 0 141 5 4462 165 163 164 :=
  leaf (z:=14406) (d:=10) (g:=6490) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_165 : Branch 0 141 5 4462 165 165 165 :=
  leaf (z:=14406) (d:=0) (g:=6580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase2 : Cover 0 4 5 141 165 0 := cover wBackBase2 (join (join (join leafBackBase2_101 leafBackBase2_103) (join leafBackBase2_107 (join leafBackBase2_114 leafBackBase2_124))) (join (join leafBackBase2_136 (join leafBackBase2_147 leafBackBase2_155)) (join leafBackBase2_160 (join leafBackBase2_163 leafBackBase2_165))))
private theorem winBackBase3_0_166 : Window 0 0 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_166
private theorem winBackBase3_0_171 : Window 0 0 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_171
private theorem winBackBase3_0_176 : Window 0 0 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_176
private theorem winBackBase3_1_166 : Window 1 1 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_166
private theorem winBackBase3_1_171 : Window 1 1 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_171
private theorem winBackBase3_1_176 : Window 1 1 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_176
private theorem winBackBase3_2_166 : Window 2 2 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_166
private theorem winBackBase3_2_171 : Window 2 2 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_171
private theorem winBackBase3_2_176 : Window 2 2 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_176
private theorem winBackBase3_3_166 : Window 3 3 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_166
private theorem winBackBase3_3_171 : Window 3 3 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_171
private theorem winBackBase3_3_176 : Window 3 3 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_176
private theorem winBackBase3_4_166 : Window 4 4 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_166
private theorem winBackBase3_4_171 : Window 4 4 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_171
private theorem winBackBase3_4_176 : Window 4 4 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_176
private theorem wBackBase3 : Window 0 4 5 166 180 4197 :=
  (windowS (windowS (windowJ winBackBase3_0_166 (windowJ winBackBase3_0_171 winBackBase3_0_176)) (windowJ winBackBase3_1_166 (windowJ winBackBase3_1_171 winBackBase3_1_176))) (windowS (windowJ winBackBase3_2_166 (windowJ winBackBase3_2_171 winBackBase3_2_176)) (windowS (windowJ winBackBase3_3_166 (windowJ winBackBase3_3_171 winBackBase3_3_176)) (windowJ winBackBase3_4_166 (windowJ winBackBase3_4_171 winBackBase3_4_176)))))
private theorem leafBackBase3_101 : Branch 0 166 5 4197 180 101 115 :=
  leaf (z:=21607) (d:=780) (g:=3240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_116 : Branch 0 166 5 4197 180 116 136 :=
  leaf (z:=21607) (d:=630) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_137 : Branch 0 166 5 4197 180 137 156 :=
  leaf (z:=21607) (d:=420) (g:=5040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_157 : Branch 0 166 5 4197 180 157 169 :=
  leaf (z:=21607) (d:=220) (g:=6040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_170 : Branch 0 166 5 4197 180 170 176 :=
  leaf (z:=21607) (d:=90) (g:=6690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_177 : Branch 0 166 5 4197 180 177 179 :=
  leaf (z:=21607) (d:=20) (g:=7040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_180 : Branch 0 166 5 4197 180 180 180 :=
  leaf (z:=21607) (d:=0) (g:=7180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase3 : Cover 0 4 5 166 180 0 := cover wBackBase3 (join (join leafBackBase3_101 (join leafBackBase3_116 leafBackBase3_137)) (join (join leafBackBase3_157 leafBackBase3_170) (join leafBackBase3_177 leafBackBase3_180)))
private theorem winBackBase4_0_181 : Window 0 0 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_0_181
private theorem winBackBase4_1_181 : Window 1 1 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_1_181
private theorem winBackBase4_2_181 : Window 2 2 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_2_181
private theorem winBackBase4_3_181 : Window 3 3 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_3_181
private theorem winBackBase4_4_181 : Window 4 4 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_4_181
private theorem wBackBase4 : Window 0 4 5 181 181 4183 :=
  (windowS (windowS winBackBase4_0_181 winBackBase4_1_181) (windowS winBackBase4_2_181 (windowS winBackBase4_3_181 winBackBase4_4_181)))
private theorem leafBackBase4_101 : Branch 0 181 5 4183 181 101 120 :=
  leaf (z:=27653) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_121 : Branch 0 181 5 4183 181 121 145 :=
  leaf (z:=27653) (d:=590) (g:=4230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_146 : Branch 0 181 5 4183 181 146 166 :=
  leaf (z:=27653) (d:=340) (g:=5480) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_167 : Branch 0 181 5 4183 181 167 177 :=
  leaf (z:=27653) (d:=130) (g:=6530) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_178 : Branch 0 181 5 4183 181 178 181 :=
  leaf (z:=27653) (d:=20) (g:=7080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase4 : Cover 0 4 5 181 181 0 := cover wBackBase4 (join (join leafBackBase4_101 leafBackBase4_121) (join leafBackBase4_146 (join leafBackBase4_167 leafBackBase4_178)))
theorem certifiedBackBase : Cover 0 4 5 111 181 0 := (merge (merge cBackBase0 cBackBase1) (merge cBackBase2 (merge cBackBase3 cBackBase4)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
end

/- Source module: V14CP49Edges -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.CP49
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem goodFrom0_0 : Range Good 0 10 := by
  intro s ha hb
  by_cases h0 : s=0
  · subst s;exact good0
  by_cases h1 : s=1
  · subst s;exact good1
  by_cases h2 : s=2
  · subst s;exact good2
  by_cases h3 : s=3
  · subst s;exact good3
  by_cases h4 : s=4
  · subst s;exact good4
  by_cases h5 : s=5
  · subst s;exact good5
  by_cases h6 : s=6
  · subst s;exact good6
  by_cases h7 : s=7
  · subst s;exact good7
  by_cases h8 : s=8
  · subst s;exact good8
  have he : s=9 := by omega
  subst s;exact good9

theorem goodFrom0_10 : Range Good 10 20 := by
  intro s ha hb
  by_cases h10 : s=10
  · subst s;exact good10
  by_cases h11 : s=11
  · subst s;exact good11
  by_cases h12 : s=12
  · subst s;exact good12
  by_cases h13 : s=13
  · subst s;exact good13
  by_cases h14 : s=14
  · subst s;exact good14
  by_cases h15 : s=15
  · subst s;exact good15
  by_cases h16 : s=16
  · subst s;exact good16
  by_cases h17 : s=17
  · subst s;exact good17
  by_cases h18 : s=18
  · subst s;exact good18
  have he : s=19 := by omega
  subst s;exact good19

theorem goodFrom0_20 : Range Good 20 30 := by
  intro s ha hb
  by_cases h20 : s=20
  · subst s;exact good20
  by_cases h21 : s=21
  · subst s;exact good21
  by_cases h22 : s=22
  · subst s;exact good22
  by_cases h23 : s=23
  · subst s;exact good23
  by_cases h24 : s=24
  · subst s;exact good24
  by_cases h25 : s=25
  · subst s;exact good25
  by_cases h26 : s=26
  · subst s;exact good26
  by_cases h27 : s=27
  · subst s;exact good27
  by_cases h28 : s=28
  · subst s;exact good28
  have he : s=29 := by omega
  subst s;exact good29

theorem goodFrom0_30 : Range Good 30 40 := by
  intro s ha hb
  by_cases h30 : s=30
  · subst s;exact good30
  by_cases h31 : s=31
  · subst s;exact good31
  by_cases h32 : s=32
  · subst s;exact good32
  by_cases h33 : s=33
  · subst s;exact good33
  by_cases h34 : s=34
  · subst s;exact good34
  by_cases h35 : s=35
  · subst s;exact good35
  by_cases h36 : s=36
  · subst s;exact good36
  by_cases h37 : s=37
  · subst s;exact good37
  by_cases h38 : s=38
  · subst s;exact good38
  have he : s=39 := by omega
  subst s;exact good39

theorem goodFrom0_40 : Range Good 40 50 := by
  intro s ha hb
  by_cases h40 : s=40
  · subst s;exact good40
  by_cases h41 : s=41
  · subst s;exact good41
  by_cases h42 : s=42
  · subst s;exact good42
  by_cases h43 : s=43
  · subst s;exact good43
  by_cases h44 : s=44
  · subst s;exact good44
  by_cases h45 : s=45
  · subst s;exact good45
  by_cases h46 : s=46
  · subst s;exact good46
  by_cases h47 : s=47
  · subst s;exact good47
  by_cases h48 : s=48
  · subst s;exact good48
  have he : s=49 := by omega
  subst s;exact good49

theorem goodFrom0_50 : Range Good 50 60 := by
  intro s ha hb
  by_cases h50 : s=50
  · subst s;exact good50
  by_cases h51 : s=51
  · subst s;exact good51
  by_cases h52 : s=52
  · subst s;exact good52
  by_cases h53 : s=53
  · subst s;exact good53
  by_cases h54 : s=54
  · subst s;exact good54
  by_cases h55 : s=55
  · subst s;exact good55
  by_cases h56 : s=56
  · subst s;exact good56
  by_cases h57 : s=57
  · subst s;exact good57
  by_cases h58 : s=58
  · subst s;exact good58
  have he : s=59 := by omega
  subst s;exact good59


theorem edges : Range Good 0 60 :=
  appendRange (appendRange goodFrom0_0 (appendRange goodFrom0_10 goodFrom0_20))
    (appendRange goodFrom0_30 (appendRange goodFrom0_40 goodFrom0_50))

theorem edge_table : ∀ t : Fin 60,
    (t.val < 40 → stop t ≤ 182) ∧
    (t.val = 5 ∨ t.val = 6 → stop t ≤ 180) ∧
    (7 ≤ t.val → t.val ≤ 15 → stop t ≤ 179) ∧
    stop t ≤ 190 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.CP49
end

/- Source module: V14CP47Forward -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (Cover merge certifiedBackStart certifiedBackBase certifiedBackNext certifiedBackIII)
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {next : Bool} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

theorem early_rows (hp : p.σ=5) (hs : s ≤ 6) (hu : j ≤ 179 ∨ (s ≤ 4 ∧ j ≤ 181))
    (hr : RowCode s m L β ξ c)
    (hn : Necessary p next s i j k m L β ξ c y w) : j < i := by
  have hi := hn.indices.2.1
  have hj' : j ≤ 181 := by omega
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short h =>
    have hB : Cover 0 4 5 101 181 0 := merge certifiedBackStart certifiedBackBase
    have h₀ : Necessary p next s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    rcases le_or_gt s 4 with hh|hh
    · exact block hp (Nat.zero_le _) hh hj hj hj' hi hij hB h₀
    exact block hp hh hs hj hj (by omega) hi hij certifiedBackNext h₀
  | medium h => exact back_seven hp hs hj hj' hi hij hn
  | long h =>
    apply block hp (Nat.zero_le s) (show s ≤ 11 by omega) hj hj hj' hi hij certifiedBackIII
      (k:=k) (next:=next) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h _ => omega
  | late h => omega

/-- This estimate is for every candidate, with no hypothesis on its own risk. -/
theorem departure_margin (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 11.75) (h : q < 4.5 ∨ (a < 11.25 ∧ q < 4.55))
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u) : 0.025 ≤ u-(a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  have hu : q < goal a (R (p.fit T) a) := by
    apply lt_of_lt_of_le _ (goal_bounds _ _).1
    rcases h with h|h
    · linarith only [h]
    exact h.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have h₁ := he.1
  have h₂ := hh.qCell.1
  unfold centerLo at h₁
  unfold node at h₂
  have hs' : s ≤ 6 := by
    have : s < 7 := by exact_mod_cast (show (s:ℝ) < 7 by linarith only [ha,h₁])
    omega
  have hj : j ≤ 179 ∨ (s ≤ 4 ∧ j ≤ 181) := by
    rcases h with h|⟨h,h'⟩
    · have : j < 180 := by exact_mod_cast (show (j:ℝ) < 180 by linarith only [h,h₂])
      omega
    have h₃ : s < 5 := by exact_mod_cast (show (s:ℝ) < 5 by linarith only [h,h₁])
    have h₄' : j < 182 := by exact_mod_cast (show (j:ℝ) < 182 by linarith only [h',h₂])
    omega
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast early_rows hp hs' hj hr hn
  have hd := hh.dCell.1
  unfold floorD node at hd
  linarith only [hd,hji]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: V14CP49Margins -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (Cover merge certifiedBackBandA certifiedBackBandB certifiedBackLast)
set_option maxHeartbeats 18000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

/-- All the numerical upper endpoints follow from the actual prefix test.
This lemma does not assume any bound on q beyond the one in Necessary. -/
theorem row_edges (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    (s < 40 → j ≤ 181) ∧ (s = 5 ∨ s = 6 → j ≤ 179) ∧
    (7 ≤ s → s ≤ 15 → j ≤ 178) ∧ j ≤ 189 := by
  have hg := Calc.Ray.CP49.edges s (Nat.zero_le _) hs
  have hj : j < Calc.Ray.stop s := lt_of_not_ge
    (fun le => Calc.Ray.Rows60Ray.stop_cell hp hg hr le hn.cuts)
  have hx := Calc.Ray.CP49.edge_table ⟨s,hs⟩
  dsimp only at hx
  exact ⟨fun h => Nat.le_of_lt_succ (hj.trans_le (hx.1 h)),
    fun h => Nat.le_of_lt_succ (hj.trans_le (hx.2.1 h)),
    fun h₁ h₂ => Nat.le_of_lt_succ (hj.trans_le (hx.2.2.1 h₁ h₂)),
    Nat.le_of_lt_succ (hj.trans_le hx.2.2.2)⟩

theorem outside_rows (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (h : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11))
    (hn : Necessary p false s i j k m L β ξ c y w) : j < i := by
  have hh := row_edges hp hs hr hn
  by_cases he : s ≤ 6
  · apply early_rows hp he _ hr hn
    have hu := hh.1 (by omega)
    by_cases h₄ : s ≤ 4
    · exact Or.inr ⟨h₄,hu⟩
    exact Or.inl (hh.2.1 (by omega))
  have hi := hn.indices.2.1
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short hₛ =>
    have h₀ : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    rcases le_or_gt s 15 with hl|hl
    · exact block hp (by omega) hl hj hj (hh.2.2.1 (by omega) hl) hi hij certifiedBackBandA h₀
    exact block hp hl (by omega) hj hj (hh.1 hₛ) hi hij certifiedBackBandB h₀
  | medium h' =>
    norm_num at h
    omega
  | long h' =>
    have he' : s ≤ 11 := by norm_num at h;omega
    apply block hp (Nat.zero_le s) he' hj hj (hh.1 h') hi hij Calc.BackProof.certifiedBackIII
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h' _ =>
    apply block hp h' (show s ≤ 59 by omega) hj hj hh.2.2.2 hi hij certifiedBackLast
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | late h' => omega

theorem outside_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (h : a < 11.75 ∨ a-r < 2.7 ∨ 20 ≤ a ∨ (3.65 < a-r ∧ a < 13))
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    0.025 ≤ u-(a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have h₁ := he.1
  unfold centerLo at h₁
  have hx : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11) := by
    rcases h with h|h|h|⟨hl,h⟩
    · have : s < 7 := by exact_mod_cast (show (s:ℝ)<7 by linarith only [h₁,h])
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl (hb.range.1.trans_lt h))
    · exact Or.inr (Or.inr (Or.inl (le_of_not_gt (fun h' => not_lt_of_ge h (h₄.mp h')))))
    have he : s < 12 := by exact_mod_cast (show (s:ℝ)<12 by linarith only [h₁,h])
    have hr' := hb.range.2
    refine Or.inr (Or.inr (Or.inr ⟨?_,by omega⟩))
    rcases hb.code with hx|hx|hx
    · linarith only [hx.2.1,hr',hl]
    · linarith only [hx.2.1,hr',hl]
    rcases hx.1 with hx|hx
    · exact hx.1.ge
    linarith only [hx.2,h]
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast outside_rows hp (h₆.mpr ha) hr hx hn
  have hd := hh.dCell.1
  unfold floorD node at hd
  linarith only [hd,hji]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: V14CP45Alternatives -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 5800000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q u r : ℝ}

/-- No backwards box survives below tier 35, for any incoming length. -/
theorem reject_backwards {i j k : ℕ} (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hij : i < j) : 35 ≤ k := by
  refine le_of_not_gt ?_
  intro htier
  have hx := hh.vCell.2
  have hy := hh.dCell.2
  have h1 : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 by omega)
  have h2 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold floorD node at hy
  unfold floorV at hx
  have h := forward_of_low ht hk ho hc (by linarith only [hx,h1])
  linarith only [h,hy,h2]

/-- An expensive optimizer that is not last must pay at least 0.35.
The exact charge difference compares it with the true right trace. -/
theorem interior_charge (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (hne : u ≠ T (a+q)) :
    let f := R (p.fit T)
    u < T (a+q) ∧ 0.35 ≤ f u ∧
    f u - f (T (a+q)) = 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q)) := by
  have hh := (Saving.pair ht).2.2.2 (a+q)
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hh
  have he := (hc.chosen (T (a+q))).antisymm (hh.1 u)
  unfold Wits.row at he
  exact ⟨lt_of_le_of_ne (hh.2 _ hc.chosen) hne,
    le_of_not_gt (fun hv => hne (low_is_last ht hk ho hc hv).1.symm),by linarith only [he]⟩

/-- Exact trichotomy for an expensive witness. In the middle tier there is
no need to examine other candidate positions to identify the right trace. -/
theorem expensive_cases (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    let D := u-(a+q)
    D^2+1.25 < q^2 ∧
      ((u = T (a+q) ∧ f u < 0.35 ∧ 0 < D ∧ deriv f u < 0) ∨
       (0.35 ≤ f u ∧ D^2+3.25 < q^2 ∧
         (u = T (a+q) ∨ (u < T (a+q) ∧
           f u-f (T (a+q)) = 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q)))))) := by
  dsimp only
  refine ⟨by linarith only [hi.risk,hc.high,hv],?_⟩
  rcases lt_or_ge (R (p.fit T) u) 0.35 with h|h
  · have he := low_is_last ht hk ho hc h
    exact Or.inl ⟨he.1.symm,h,sub_pos.mpr (forward_of_low ht hk ho hc h),he.2.1⟩
  refine Or.inr ⟨h,by linarith only [hi.risk,hc.high,h],?_⟩
  by_cases he : u = T (a+q)
  · exact Or.inl he
  have h' := interior_charge ht hk ho hc he
  exact Or.inr ⟨h'.1,h'.2.2⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP49Uniform -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (certifiedBackIIb certifiedBackIIIb)
set_option maxHeartbeats 18000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

/-- All 60 incoming rows below 25. The inequality applies to all
minimizers beyond the left trace, including any third tie. -/
theorem universal_rows (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (hn : Necessary p false s i j k m L β ξ c y w) : j < i := by
  by_cases h : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11)
  · exact outside_rows hp hs hr h hn
  have hi := hn.indices.2.1
  have hh := row_edges hp hs hr hn
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short h' => norm_num at h
  | medium h' =>
    have he : 7 ≤ s := by omega
    apply block hp he (show s ≤ 39 by omega) hj hj (hh.1 h') hi hij certifiedBackIIb
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | long h' =>
    have he : 12 ≤ s := by norm_num at h;omega
    apply block hp he (show s ≤ 39 by omega) hj hj (hh.1 h') hi hij certifiedBackIIIb
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h' _ => exact h (Or.inr (Or.inr (Or.inl h')))
  | late h' => omega

theorem separation (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    0.025 ≤ u-(a+q) ∧ q < 4.75 ∧ (a < 20 → q < 4.55) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast universal_rows hp (h₆.mpr ha) hr hn
  have htop := row_edges hp (h₆.mpr ha) hr hn
  have hd := hh.dCell.1
  have hq' := hh.qCell.2
  unfold floorD node at hd
  unfold node at hq'
  have hmax : (j:ℝ) ≤ 189 := by exact_mod_cast htop.2.2.2
  refine ⟨by linarith only [hd,hji],by linarith only [hq',hmax],?_⟩
  intro h
  have ha' : (j:ℝ) ≤ 181 := by exact_mod_cast htop.1 (h₄.mpr h)
  linarith only [hq',ha']

theorem all_candidates (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    let f := R (p.fit T)
    let v := T (a+q)
    0.025 ≤ u-(a+q) ∧ deriv f u ≤ -0.002 ∧
    f u+0.000025 ≤ f a+0.04*q^2 ∧
    (v = u ∨ (u < v ∧ 0.35 ≤ f u ∧ f v + 0.002*(v-u) < f u)) := by
  dsimp only
  have hd := (separation ht hp hk hi ho ha hm hq hu hc).1
  have hs := Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.025) hd 2
  refine ⟨hd,by linarith only [hd,hs],by linarith only [he,hc.high],?_⟩
  by_cases h : u = T (a+q)
  · exact Or.inl h.symm
  obtain ⟨hlt,hfloor,hcharge⟩ := Screen.interior_charge ht hk ho hc h
  have hpos := mul_pos (sub_pos.mpr hlt)
    (show 0 < T (a+q)+u-2*(a+q)-0.05 by linarith only [hd,hlt])
  exact Or.inr ⟨hlt,hfloor,by linarith only [hcharge,hpos]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
end
end

/- Source module: V14CP51Zone -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 90000000
set_option maxRecDepth 46000
set_option Elab.async false
def MidCell (s : Nat) := Range (Check s 5100) 181 190
theorem mid40 : MidCell 40 := fromFin (by decide +kernel)
theorem mid41 : MidCell 41 := fromFin (by decide +kernel)
theorem mid42 : MidCell 42 := fromFin (by decide +kernel)
theorem mid43 : MidCell 43 := fromFin (by decide +kernel)
theorem mid44 : MidCell 44 := fromFin (by decide +kernel)
theorem mid45 : MidCell 45 := fromFin (by decide +kernel)
theorem mid46 : MidCell 46 := fromFin (by decide +kernel)
theorem mid47 : MidCell 47 := fromFin (by decide +kernel)
theorem mid48 : MidCell 48 := fromFin (by decide +kernel)
theorem mid49 : MidCell 49 := fromFin (by decide +kernel)
theorem mid50 : MidCell 50 := fromFin (by decide +kernel)
theorem mid51 : MidCell 51 := fromFin (by decide +kernel)
theorem mid52 : MidCell 52 := fromFin (by decide +kernel)
theorem mid53 : MidCell 53 := fromFin (by decide +kernel)
theorem mid54 : MidCell 54 := fromFin (by decide +kernel)
theorem mid55 : MidCell 55 := fromFin (by decide +kernel)
theorem mid56 : MidCell 56 := fromFin (by decide +kernel)
theorem mid57 : MidCell 57 := fromFin (by decide +kernel)
theorem mid58 : MidCell 58 := fromFin (by decide +kernel)
theorem mid59 : MidCell 59 := fromFin (by decide +kernel)
theorem mid_zone : Range MidCell 40 60 := by
  intro s hs ht
  by_cases h40 : s=40
  · subst s;exact mid40
  by_cases h41 : s=41
  · subst s;exact mid41
  by_cases h42 : s=42
  · subst s;exact mid42
  by_cases h43 : s=43
  · subst s;exact mid43
  by_cases h44 : s=44
  · subst s;exact mid44
  by_cases h45 : s=45
  · subst s;exact mid45
  by_cases h46 : s=46
  · subst s;exact mid46
  by_cases h47 : s=47
  · subst s;exact mid47
  by_cases h48 : s=48
  · subst s;exact mid48
  by_cases h49 : s=49
  · subst s;exact mid49
  by_cases h50 : s=50
  · subst s;exact mid50
  by_cases h51 : s=51
  · subst s;exact mid51
  by_cases h52 : s=52
  · subst s;exact mid52
  by_cases h53 : s=53
  · subst s;exact mid53
  by_cases h54 : s=54
  · subst s;exact mid54
  by_cases h55 : s=55
  · subst s;exact mid55
  by_cases h56 : s=56
  · subst s;exact mid56
  by_cases h57 : s=57
  · subst s;exact mid57
  by_cases h58 : s=58
  · subst s;exact mid58
  have h : s=59 := by omega
  subst s;exact mid59
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- Source module: V14CP51Cap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem cap (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s) (hS : s < 60)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have hd := (FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn).le
  rcases le_or_gt j 180 with hj|hj
  · exact Rows60.gate_cap hn.gate hj hd
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have ht := Calc.Ray.Late.mid_zone s hs hS j (by omega) (by omega)
  apply lt_of_not_ge
  intro hx
  have he := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at he
  have hd' : ((i-j:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    apply le_max_of_le_left
    apply le_max_of_le_left
    rw [Nat.cast_sub hd]
    unfold floorD node
    linarith
  have hu : 0.04*(Calc.pt 5100)^2 ≤ minPrice i j k := by
    unfold minPrice
    apply le_max_of_le_right
    have hg := pow_le_pow_left₀ (by positivity) hd' 2
    unfold floorV minEffort Calc.pt
    linarith only [he,hg]
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hh := (full_bill hp (by omega) hr ht hu).trans_le hy
  linarith only [hh,hn.trial,hn.nonneg]


theorem marks {f : ℝ → ℝ} (hi : IncomingData T f r a) (ha : 11.8 < a) :
    Marked.ThreeBounds f a :=
  ⟨fun h => by linarith only [h,ha,le_abs_self a],
   fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
