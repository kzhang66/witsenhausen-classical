/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14NewRapidRows60Grid

public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14NewRapidRayP000_M
public import WitsBenchmark.V14NewRapidRows60Ray

public import WitsBenchmark.BWCP47BackLast
public import WitsBenchmark.V14CP51Cap

/- Source module: V14NewRapidRows60FastTest60 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem entry60row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=36) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  have hi := hn.indices.2.1
  by_cases h105 : i ≤ 105
  · exact smallCap (l:=101) (u:=105) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h125 : i ≤ 125
  · exact smallCap (l:=106) (u:=125) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h155 : i ≤ 155
  · exact smallCap (l:=126) (u:=155) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h182 : i ≤ 182
  · exact smallCap (l:=156) (u:=182) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h201 : i ≤ 201
  · exact smallCap (l:=183) (u:=201) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=202) (u:=216) (K:=22) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=217) (u:=231) (K:=14) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h264 : i ≤ 264
  · exact smallCap (l:=232) (u:=264) (K:=4) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact cap_end (a:=265) (by omega) hh (by decide) hn

theorem entry60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact entry60row48 hp hc hs (by omega) hh hn

private theorem rear60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 119) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h125 : i ≤ 125
  · exact smallCap (l:=106) (u:=125) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h165 : i ≤ 165
  · exact smallCap (l:=126) (u:=165) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=166) (u:=195) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h211 : i ≤ 211
  · exact smallCap (l:=196) (u:=211) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h220 : i ≤ 220
  · exact smallCap (l:=212) (u:=220) (K:=37) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=221) (u:=227) (K:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=228) (u:=231) (K:=29) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=232) (u:=233) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=234) (u:=236) (K:=25) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h238 : i ≤ 238
  · exact smallCap (l:=237) (u:=238) (K:=24) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=239) (u:=240) (K:=22) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h242 : i ≤ 242
  · exact smallCap (l:=241) (u:=242) (K:=21) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=243) (u:=243) (K:=20) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=244) (u:=244) (K:=19) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem rear60row120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 120 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=55) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h170 : i ≤ 170
  · exact smallCap (l:=125) (u:=170) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h203 : i ≤ 203
  · exact smallCap (l:=171) (u:=203) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h220 : i ≤ 220
  · exact smallCap (l:=204) (u:=220) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h230 : i ≤ 230
  · exact smallCap (l:=221) (u:=230) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=231) (u:=236) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=237) (u:=241) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h245 : i ≤ 245
  · exact smallCap (l:=242) (u:=245) (K:=24) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=246) (u:=247) (K:=22) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

theorem rear60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h119 : j ≤ 119
  · exact rear60row101 hp hc hs (by omega) h119 hd hu hn
  exact rear60row120 hp hc hs (by omega) hh hd hu hn

private theorem center60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h187 : i ≤ 187
  · exact discard (K:=43) (l:=133) (u:=187) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h216 : i ≤ 216
  · exact discard (K:=43) (l:=188) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=43) (l:=217) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact smallCap (l:=226) (u:=226) (K:=42) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

theorem center60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact center60row123 hp hc hs (by omega) hh hd hu ht hk hn

private theorem speed60row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 164) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h237 : i ≤ 237
  · exact discard (K:=43) (l:=232) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h238 : i ≤ 238
  · exact discard (K:=43) (l:=238) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem speed60row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 166) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h239 : i ≤ 239
  · exact discard (K:=43) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=240) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem speed60row167 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 167 ≤ j) (hh : j ≤ 167) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h240 : i ≤ 240
  · exact discard (K:=43) (l:=234) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=241) (u:=242) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem speed60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 167) (hd : j+37 ≤ i) (hu : i-j < 76) (hg : 1000 ≤ spanGap i j) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h164 : j ≤ 164
  · exact speed60row157 hp hc hs (by omega) h164 hd hu hg hk hn
  by_cases h166 : j ≤ 166
  · exact speed60row165 hp hc hs (by omega) h166 hd hu hg hk hn
  exact speed60row167 hp hc hs (by omega) hh hd hu hg hk hn

private theorem tier1020row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=43) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem tier1020row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h229 : i ≤ 229
  · exact discard (K:=43) (l:=227) (u:=229) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=230) (u:=230) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1020row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=43) (l:=228) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1020row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=43) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1020row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 160) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=43) (l:=231) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=43) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem tier1020 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 160) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j) (ht : spanGap i j < 1020) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h130 : j ≤ 130
  · exact tier1020row123 hp hc hs (by omega) h130 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact tier1020row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1020row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact tier1020row140 hp hc hs (by omega) h149 hd hu hg ht hk hn
  exact tier1020row150 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
end

/- Source module: V14NewRapidRows60Narrow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem frontier (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact entry60 hp hr hs hn.indices.2.2.2.1 (by omega) hn

theorem departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    2.525 ≤ q := by
  obtain ⟨s,_,j,_,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hj := frontier hp (.late hs) hs hn
  have hb : (101:ℝ) ≤ j := by exact_mod_cast hj
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hl,hb]

/-- The binary estimate eliminates i=101…110. Two direct pressure sums
then suffice through i=170, even for signed displacements. -/
theorem narrow (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 171 ≤ i := by
  by_contra! hi
  have hl : 111 ≤ i := by
    by_contra! hl
    have h₁ := first_ten (by omega) hn
    omega
  have hj := frontier hp hr hs hn
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hr <;> first | omega | norm_num
  rcases le_or_gt i 135 with ht|ht
  · exact FineGate.Force.Curved.Rows60Fine.discard (K:=43) (l:=111) (u:=135) (by decide) hl ht hw hm
      (by decide) hJ (by decide +kernel) hK (fromCell hn)
  exact FineGate.Force.Curved.Rows60Fine.discard (K:=43) (l:=136) (u:=170) (by decide) (by omega) (by omega) hw hm
      (by decide) hJ (by decide +kernel) hK (fromCell hn)

theorem displacement (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  have hi := narrow hp hr hs hK hJ hn
  by_contra! hx
  have hb : (162:ℤ) ≤ j := by omega
  have hl := pow_le_pow_left₀ (by norm_num : 0 ≤ (162:ℤ)) hb 2
  have hk : (k:ℤ)+1 ≤ 43 := by omega
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hn.gate.2.2
  split at hh
  · have hu := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
      (by omega : (i:ℤ)-j+1 ≤ 10) 2
    linarith only [hh,hl,hk,hu]
  have hu := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
    (by omega : (j:ℤ)-i ≤ 29) 2
  have hu' : ((i:ℤ)-j)^2 ≤ 29^2 := by
    rw [←neg_sq,neg_sub]
    exact hu
  linarith only [hh,hl,hk,hu']

theorem high_offset (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 123 ≤ j := by
  have h₀ := frontier hp hr hs hn
  have hd := displacement hp hr hs hK hJ hn
  by_contra! hj
  have hz : i-j < 126 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  exact rear60 hp hr hs h₀ (by omega) (by omega) hz hn

theorem departure_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) : 3.075 ≤ q := by
  obtain ⟨s,i,j,k,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hK : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  have hj : 123 ≤ j := by
    by_contra! hj
    exact not_le.mpr hj (high_offset hp (.late hs) hs (risk_cell hh hv.1) hK (by omega) hn)
  have hb : (123:ℝ) ≤ j := by exact_mod_cast hj
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hl,hb]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60FastTest61 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem tier1040row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 128) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=39) (l:=229) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact smallCap (l:=231) (u:=232) (K:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=233) (u:=233) (K:=37) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem tier1040row129 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 129 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=39) (l:=230) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact smallCap (l:=233) (u:=233) (K:=38) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem tier1040row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 132) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h233 : i ≤ 233
  · exact discard (K:=39) (l:=231) (u:=233) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=234) (u:=234) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1040row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 137) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=39) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=235) (u:=235) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1040row138 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 138 ≤ j) (hh : j ≤ 142) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=39) (l:=232) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1040row143 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 143 ≤ j) (hh : j ≤ 147) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=39) (l:=233) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=237) (u:=237) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1040row148 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 148 ≤ j) (hh : j ≤ 156) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h237 : i ≤ 237
  · exact discard (K:=39) (l:=234) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h238 : i ≤ 238
  · exact discard (K:=39) (l:=238) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1040row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 165) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=39) (l:=236) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=39) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem tier1040 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 165) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1020 ≤ spanGap i j) (ht : spanGap i j < 1040) (hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h128 : j ≤ 128
  · exact tier1040row123 hp hc hs (by omega) h128 hd hu hg ht hk hn
  by_cases h129 : j ≤ 129
  · exact tier1040row129 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h132 : j ≤ 132
  · exact tier1040row130 hp hc hs (by omega) h132 hd hu hg ht hk hn
  by_cases h137 : j ≤ 137
  · exact tier1040row133 hp hc hs (by omega) h137 hd hu hg ht hk hn
  by_cases h142 : j ≤ 142
  · exact tier1040row138 hp hc hs (by omega) h142 hd hu hg ht hk hn
  by_cases h147 : j ≤ 147
  · exact tier1040row143 hp hc hs (by omega) h147 hd hu hg ht hk hn
  by_cases h156 : j ≤ 156
  · exact tier1040row148 hp hc hs (by omega) h156 hd hu hg ht hk hn
  exact tier1040row157 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem tier1060row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 127) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=34) (l:=233) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h236 : i ≤ 236
  · exact discard (K:=34) (l:=236) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact smallCap (l:=237) (u:=237) (K:=33) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem tier1060row128 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 128 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=34) (l:=234) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=34) (l:=237) (u:=237) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1060row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h237 : i ≤ 237
  · exact discard (K:=34) (l:=235) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=34) (l:=238) (u:=238) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1060row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h238 : i ≤ 238
  · exact discard (K:=34) (l:=236) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=34) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1060row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=34) (l:=237) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=34) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1060row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=34) (l:=239) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact discard (K:=34) (l:=243) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=34) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1060row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=34) (l:=242) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem tier1060 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 170) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1040 ≤ spanGap i j) (ht : spanGap i j < 1060) (hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h127 : j ≤ 127
  · exact tier1060row123 hp hc hs (by omega) h127 hd hu hg ht hk hn
  by_cases h129 : j ≤ 129
  · exact tier1060row128 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact tier1060row130 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1060row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact tier1060row140 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact tier1060row150 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact tier1060row165 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem tier1080row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=29) (l:=237) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=29) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1080row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=29) (l:=239) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=29) (l:=243) (u:=243) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1080row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 153) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h244 : i ≤ 244
  · exact discard (K:=29) (l:=241) (u:=244) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · exact discard (K:=29) (l:=245) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=29) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1080row154 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 154 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h248 : i ≤ 248
  · exact discard (K:=29) (l:=243) (u:=248) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=29) (l:=249) (u:=249) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem tier1080row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 175) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=29) (l:=247) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem tier1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 175) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1060 ≤ spanGap i j) (ht : spanGap i j < 1080) (hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h129 : j ≤ 129
  · exact tier1080row123 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1080row130 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h153 : j ≤ 153
  · exact tier1080row140 hp hc hs (by omega) h153 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact tier1080row154 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact tier1080row170 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
end

/- Source module: V14NewRapidRows60FastMid61 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem rise960row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 141) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h216 : i ≤ 216
  · exact discard (K:=58) (l:=207) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=217) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h219 : i ≤ 219
  · exact discard (K:=58) (l:=219) (u:=219) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact smallCap (l:=220) (u:=220) (K:=57) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem rise960row142 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 142 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=209) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h221 : i ≤ 221
  · exact discard (K:=58) (l:=219) (u:=221) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=58) (l:=222) (u:=222) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise960row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 175) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h222 : i ≤ 222
  · exact discard (K:=58) (l:=212) (u:=222) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=58) (l:=223) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h226 : i ≤ 226
  · exact discard (K:=58) (l:=226) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=58) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise960row176 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 176 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=58) (l:=216) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=58) (l:=229) (u:=232) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem rise960 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 900 ≤ spanGap i j) (ht : spanGap i j < 960) (hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h141 : j ≤ 141
  · exact rise960row131 hp hc hs (by omega) h141 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact rise960row142 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h175 : j ≤ 175
  · exact rise960row155 hp hc hs (by omega) h175 hd hu hg ht hk hn
  exact rise960row176 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem rise980row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 138) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h221 : i ≤ 221
  · exact smallCap (l:=219) (u:=221) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=222) (u:=222) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=223) (u:=223) (K:=53) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem rise980row139 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 139 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h223 : i ≤ 223
  · exact discard (K:=55) (l:=220) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=55) (l:=224) (u:=224) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise980row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact discard (K:=55) (l:=222) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=55) (l:=226) (u:=226) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise980row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=55) (l:=224) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h228 : i ≤ 228
  · exact discard (K:=55) (l:=228) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=55) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise980row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 189) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h231 : i ≤ 231
  · exact discard (K:=55) (l:=227) (u:=231) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact discard (K:=55) (l:=232) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=55) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise980row190 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 190 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=55) (l:=231) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem rise980 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 960 ≤ spanGap i j) (ht : spanGap i j < 980) (hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : j ≤ 138
  · exact rise980row131 hp hc hs (by omega) h138 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact rise980row139 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact rise980row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact rise980row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h189 : j ≤ 189
  · exact rise980row170 hp hc hs (by omega) h189 hd hu hg ht hk hn
  exact rise980row190 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem rise1000row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=223) (u:=225) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=226) (u:=226) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem rise1000row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 136) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=224) (u:=226) (K:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=227) (u:=227) (K:=49) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem rise1000row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact discard (K:=51) (l:=224) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=51) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=228) (u:=228) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 149) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=51) (l:=226) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=51) (l:=227) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=51) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 184) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=51) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  by_cases h235 : i ≤ 235
  · exact discard (K:=51) (l:=235) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

private theorem rise1000row185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h239 : i ≤ 239
  · exact discard (K:=51) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by rwk) _hk (fromCell hn)
  exact discard (K:=51) (l:=240) (u:=240) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by rwk) _hk (fromCell hn)

theorem rise1000 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 980 ≤ spanGap i j) (ht : spanGap i j < 1000) (hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h134 : j ≤ 134
  · exact rise1000row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact rise1000row135 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact rise1000row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact rise1000row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact rise1000row145 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact rise1000row150 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact rise1000row160 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h184 : j ≤ 184
  · exact rise1000row170 hp hc hs (by omega) h184 hd hu hg ht hk hn
  exact rise1000row185 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
end

/- Source module: V14NewRapidRows60FastBarrier60 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem ridge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 152) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=141) (u:=175) (K:=81) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=176) (u:=195) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=196) (u:=204) (K:=76) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=205) (u:=208) (K:=74) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=209) (u:=209) (K:=73) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=210) (u:=210) (K:=73) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

private theorem ridge60row153 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 153 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h192 : i ≤ 192
  · exact smallCap (l:=163) (u:=192) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h206 : i ≤ 206
  · exact smallCap (l:=193) (u:=206) (K:=84) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=207) (u:=211) (K:=81) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

theorem ridge60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 159) (hd : j+10 ≤ i) (hu : i-j < 79) (ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h152 : j ≤ 152
  · exact ridge60row131 hp hc hs (by omega) h152 hd hu ht hn
  exact ridge60row153 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
end

/- Source module: V14NewRapidRows60Geometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

private theorem short_bound {K J Z : ℕ} (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+Z) (hk : k < K) (h : 2000*K+5*Z^2 ≤ 4*J^2) : j < J := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ Z) 2
  have ht := pow_le_pow_left₀ (by omega : 0 ≤ (J:ℤ))
    (by omega : (J:ℤ) ≤ j) 2
  have hs : 2000*(K:ℤ)+5*(Z:ℤ)^2 ≤ 4*(J:ℤ)^2 := by exact_mod_cast h
  have hk' : (k:ℤ)+1 ≤ K := by omega
  linarith only [hh,hb,ht,hk',hs]

theorem geometry (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200) (hd : j+10 ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ 1000 ≤ spanGap i j := by
  have hj := high_offset hp hr hs hk hK hJ hn
  rcases le_or_gt 126 (i-j) with hz|hz
  · have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hj : 133 ≤ j := by
      by_contra! hj
      have hb := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
      omega
    unfold spanGap
    omega
  refine ⟨hj,?_⟩
  rcases le_or_gt 131 j with hl|hl
  · have h900 : 900 ≤ spanGap i j := by
      by_contra! ht
      have hb : i < j+53 ∨ j < 160 := by unfold spanGap at ht; omega
      have hu : j < 160 := hb.elim
        (fun hd' => short_bound hn.gate (by omega) hd' hK (by decide)) id
      exact ridge60 hp hr hs hl (by omega) hd (by unfold spanGap at ht; omega) ht hn
    have h960 : 960 ≤ spanGap i j := by
      by_contra! ht
      exact rise960 hp hr hs hl hJ hd hz h900 ht (by omega) hn
    have h980 : 980 ≤ spanGap i j := by
      by_contra! ht
      exact rise980 hp hr hs hl hJ hd hz h960 ht (by omega) hn
    by_contra! ht
    exact rise1000 hp hr hs hl hJ hd hz h980 ht (by omega) hn
  by_contra! ht
  exact center60 hp hr hs hj (by omega) hd hz ht hK hn

theorem exact_thresholds (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200) (hd : j+10 ≤ i)
    (he : k < 42 ∨ j ≤ 167 ∨ j+76 ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j+76 ≤ i ∧ Thresholds k (5*i-(j+1)) := by
  obtain ⟨hj,hg⟩ := geometry hp hr hs hk hK hJ hd hn
  have hw : j+76 ≤ i := by
    by_contra! hl
    have hj₁ : j ≤ 167 := by
      rcases he with hx|hx|hx
      · have := short_bound (J:=168) hn.gate (by omega) hl hx (by decide)
        omega
      · exact hx
      omega
    exact speed60 hp hr hs (by unfold spanGap at hg; omega) hj₁
      (by unfold spanGap at hg; omega) (by omega) hg hK hn
  have hfar : spanGap i j < 1140 → i-j < 126 := by
    intro hx
    by_contra! hz
    exact not_le.mpr hx (corner (t:=133) hk hz (by decide) (by decide)
      (exact_price hn.gate (by omega)))
  have h1020 : 1020 ≤ spanGap i j := by
    by_contra! ht
    exact tier1020 hp hr hs hj (by unfold spanGap at ht; omega)
      hw (hfar (by omega)) hg ht hK hn
  have h1040 (ht : k < 39) : 1040 ≤ spanGap i j := by
    by_contra! hx
    exact tier1040 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) h1020 hx ht hn
  have h1060 (ht : k < 34) : 1060 ≤ spanGap i j := by
    by_contra! hx
    exact tier1060 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) (h1040 (by omega)) hx ht hn
  have h1080 (ht : k < 29) : 1080 ≤ spanGap i j := by
    by_contra! hx
    exact tier1080 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) (h1060 (by omega)) hx ht hn
  exact ⟨hj,hw,h1020,h1040,h1060,h1080⟩

/-- At k=42, j≥168 and width below 76, the signed price comparison
forces width 73…75. This small rectangle can use high994 as well. -/
private theorem thin42 : Band high994 42 29200 33500 1825 1875 1928 := by decide +kernel

theorem real_width_hit (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200)
    (hcap : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j+73 ≤ i ∧ i ≤ 416 ∧ Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  have hd := displacement hp hr hs hK hJ hn
  have hi : i ≤ 416 := by
    by_contra! hx
    have hx' := Nat.mul_le_mul (show 217 ≤ i-j by omega) (show 217 ≤ i-j by omega)
    omega
  by_cases he : k < 42 ∨ j ≤ 167 ∨ j+76 ≤ i
  · obtain ⟨hj,hz,hg⟩ := exact_thresholds hp hr hs hk hK hJ hd he hn
    exact ⟨hj,by omega,hi,necessary_hit hs hS hj hJ hz hk hK hcap hg hn⟩
  have hz : j+73 ≤ i := by
    by_contra! hx
    have := short_bound (J:=168) hn.gate (by omega) hx hK (by decide)
    omega
  refine ⟨by omega,hz,hi,?_⟩
  exact Hit.late .usehigh994 thin42 (by change 20*51 ≤ _; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by change k ≤ 42; omega)

theorem expensive_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43)
    (hc' : q < 4.525 ∨ q < 5.025 ∧ R (p.fit T) u + 0.04*(u-(a+q))^2 < 1.0404) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 200 ∧
      j+73 ≤ i ∧ i ≤ 416 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,_,_,hS,hh,_,hn⟩ :=
    late_grid ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  have hl := hh.qCell.1
  unfold node at hl
  have hq' : q < 5.025 := hc'.elim (fun h => by linarith only [h]) And.left
  have hJ : j ≤ 200 := by
    have h : j < 201 := by exact_mod_cast (show (j:ℝ)<201 by linarith only [hl,hq'])
    omega
  have hd := displacement hp (.late hs) hs hk' hJ hn
  have ht' : 250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
    rcases hc' with hx|hx
    · have h : j < 181 := by exact_mod_cast (show (j:ℝ)<181 by linarith only [hl,hx])
      exact gate_cap hn.gate (by omega) (by omega)
    exact real_cap hh (by omega) hx.2
  obtain ⟨hj,hz,he,hit⟩ := real_width_hit hp (.late hs) hs (hS ha.2) hK hk' hJ ht' hn
  exact ⟨s,i,j,k,y,w,hs,hS ha.2,hj,hJ,hz,he,hK,hk',hh,hn,hit⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidHighNextZone260 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Area2 (s : Nat) := Range (Check s 5100) 179 201

private theorem line60_179 : Range (Check 60 5100) 179 185 := fromFin (by decide +kernel)
private theorem line60_185 : Range (Check 60 5100) 185 191 := fromFin (by decide +kernel)
private theorem line60_191 : Range (Check 60 5100) 191 197 := fromFin (by decide +kernel)
private theorem line60_197 : Range (Check 60 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass60 : Area2 60 := (appendRange (appendRange line60_179 line60_185) (appendRange line60_191 line60_197))

private theorem line61_179 : Range (Check 61 5100) 179 185 := fromFin (by decide +kernel)
private theorem line61_185 : Range (Check 61 5100) 185 191 := fromFin (by decide +kernel)
private theorem line61_191 : Range (Check 61 5100) 191 197 := fromFin (by decide +kernel)
private theorem line61_197 : Range (Check 61 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass61 : Area2 61 := (appendRange (appendRange line61_179 line61_185) (appendRange line61_191 line61_197))

private theorem line62_179 : Range (Check 62 5100) 179 185 := fromFin (by decide +kernel)
private theorem line62_185 : Range (Check 62 5100) 185 191 := fromFin (by decide +kernel)
private theorem line62_191 : Range (Check 62 5100) 191 197 := fromFin (by decide +kernel)
private theorem line62_197 : Range (Check 62 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass62 : Area2 62 := (appendRange (appendRange line62_179 line62_185) (appendRange line62_191 line62_197))

private theorem line63_179 : Range (Check 63 5100) 179 185 := fromFin (by decide +kernel)
private theorem line63_185 : Range (Check 63 5100) 185 191 := fromFin (by decide +kernel)
private theorem line63_191 : Range (Check 63 5100) 191 197 := fromFin (by decide +kernel)
private theorem line63_197 : Range (Check 63 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass63 : Area2 63 := (appendRange (appendRange line63_179 line63_185) (appendRange line63_191 line63_197))

private theorem line64_179 : Range (Check 64 5100) 179 185 := fromFin (by decide +kernel)
private theorem line64_185 : Range (Check 64 5100) 185 191 := fromFin (by decide +kernel)
private theorem line64_191 : Range (Check 64 5100) 191 197 := fromFin (by decide +kernel)
private theorem line64_197 : Range (Check 64 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass64 : Area2 64 := (appendRange (appendRange line64_179 line64_185) (appendRange line64_191 line64_197))

private theorem line65_179 : Range (Check 65 5100) 179 185 := fromFin (by decide +kernel)
private theorem line65_185 : Range (Check 65 5100) 185 191 := fromFin (by decide +kernel)
private theorem line65_191 : Range (Check 65 5100) 191 197 := fromFin (by decide +kernel)
private theorem line65_197 : Range (Check 65 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass65 : Area2 65 := (appendRange (appendRange line65_179 line65_185) (appendRange line65_191 line65_197))

private theorem line66_179 : Range (Check 66 5100) 179 185 := fromFin (by decide +kernel)
private theorem line66_185 : Range (Check 66 5100) 185 191 := fromFin (by decide +kernel)
private theorem line66_191 : Range (Check 66 5100) 191 197 := fromFin (by decide +kernel)
private theorem line66_197 : Range (Check 66 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass66 : Area2 66 := (appendRange (appendRange line66_179 line66_185) (appendRange line66_191 line66_197))

private theorem line67_179 : Range (Check 67 5100) 179 185 := fromFin (by decide +kernel)
private theorem line67_185 : Range (Check 67 5100) 185 191 := fromFin (by decide +kernel)
private theorem line67_191 : Range (Check 67 5100) 191 197 := fromFin (by decide +kernel)
private theorem line67_197 : Range (Check 67 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass67 : Area2 67 := (appendRange (appendRange line67_179 line67_185) (appendRange line67_191 line67_197))

private theorem line68_179 : Range (Check 68 5100) 179 185 := fromFin (by decide +kernel)
private theorem line68_185 : Range (Check 68 5100) 185 191 := fromFin (by decide +kernel)
private theorem line68_191 : Range (Check 68 5100) 191 197 := fromFin (by decide +kernel)
private theorem line68_197 : Range (Check 68 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass68 : Area2 68 := (appendRange (appendRange line68_179 line68_185) (appendRange line68_191 line68_197))

private theorem line69_179 : Range (Check 69 5100) 179 185 := fromFin (by decide +kernel)
private theorem line69_185 : Range (Check 69 5100) 185 191 := fromFin (by decide +kernel)
private theorem line69_191 : Range (Check 69 5100) 191 197 := fromFin (by decide +kernel)
private theorem line69_197 : Range (Check 69 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass69 : Area2 69 := (appendRange (appendRange line69_179 line69_185) (appendRange line69_191 line69_197))

theorem window2_60 : Range Area2 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact pass60
  by_cases h61 : s=61
  · subst s; exact pass61
  by_cases h62 : s=62
  · subst s; exact pass62
  by_cases h63 : s=63
  · subst s; exact pass63
  by_cases h64 : s=64
  · subst s; exact pass64
  by_cases h65 : s=65
  · subst s; exact pass65
  by_cases h66 : s=66
  · subst s; exact pass66
  by_cases h67 : s=67
  · subst s; exact pass67
  by_cases h68 : s=68
  · subst s; exact pass68
  have he : s=69 := by omega
  subst s; exact pass69
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- Source module: V14NewRapidHighNextZone270 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem line70_179 : Range (Check 70 5100) 179 185 := fromFin (by decide +kernel)
private theorem line70_185 : Range (Check 70 5100) 185 191 := fromFin (by decide +kernel)
private theorem line70_191 : Range (Check 70 5100) 191 197 := fromFin (by decide +kernel)
private theorem line70_197 : Range (Check 70 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass70 : Area2 70 := (appendRange (appendRange line70_179 line70_185) (appendRange line70_191 line70_197))

private theorem line71_179 : Range (Check 71 5100) 179 185 := fromFin (by decide +kernel)
private theorem line71_185 : Range (Check 71 5100) 185 191 := fromFin (by decide +kernel)
private theorem line71_191 : Range (Check 71 5100) 191 197 := fromFin (by decide +kernel)
private theorem line71_197 : Range (Check 71 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass71 : Area2 71 := (appendRange (appendRange line71_179 line71_185) (appendRange line71_191 line71_197))

private theorem line72_179 : Range (Check 72 5100) 179 185 := fromFin (by decide +kernel)
private theorem line72_185 : Range (Check 72 5100) 185 191 := fromFin (by decide +kernel)
private theorem line72_191 : Range (Check 72 5100) 191 197 := fromFin (by decide +kernel)
private theorem line72_197 : Range (Check 72 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass72 : Area2 72 := (appendRange (appendRange line72_179 line72_185) (appendRange line72_191 line72_197))

private theorem line73_179 : Range (Check 73 5100) 179 185 := fromFin (by decide +kernel)
private theorem line73_185 : Range (Check 73 5100) 185 191 := fromFin (by decide +kernel)
private theorem line73_191 : Range (Check 73 5100) 191 197 := fromFin (by decide +kernel)
private theorem line73_197 : Range (Check 73 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass73 : Area2 73 := (appendRange (appendRange line73_179 line73_185) (appendRange line73_191 line73_197))

private theorem line74_179 : Range (Check 74 5100) 179 185 := fromFin (by decide +kernel)
private theorem line74_185 : Range (Check 74 5100) 185 191 := fromFin (by decide +kernel)
private theorem line74_191 : Range (Check 74 5100) 191 197 := fromFin (by decide +kernel)
private theorem line74_197 : Range (Check 74 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass74 : Area2 74 := (appendRange (appendRange line74_179 line74_185) (appendRange line74_191 line74_197))

private theorem line75_179 : Range (Check 75 5100) 179 185 := fromFin (by decide +kernel)
private theorem line75_185 : Range (Check 75 5100) 185 191 := fromFin (by decide +kernel)
private theorem line75_191 : Range (Check 75 5100) 191 197 := fromFin (by decide +kernel)
private theorem line75_197 : Range (Check 75 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass75 : Area2 75 := (appendRange (appendRange line75_179 line75_185) (appendRange line75_191 line75_197))

private theorem line76_179 : Range (Check 76 5100) 179 185 := fromFin (by decide +kernel)
private theorem line76_185 : Range (Check 76 5100) 185 191 := fromFin (by decide +kernel)
private theorem line76_191 : Range (Check 76 5100) 191 197 := fromFin (by decide +kernel)
private theorem line76_197 : Range (Check 76 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass76 : Area2 76 := (appendRange (appendRange line76_179 line76_185) (appendRange line76_191 line76_197))

private theorem line77_179 : Range (Check 77 5100) 179 185 := fromFin (by decide +kernel)
private theorem line77_185 : Range (Check 77 5100) 185 191 := fromFin (by decide +kernel)
private theorem line77_191 : Range (Check 77 5100) 191 197 := fromFin (by decide +kernel)
private theorem line77_197 : Range (Check 77 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass77 : Area2 77 := (appendRange (appendRange line77_179 line77_185) (appendRange line77_191 line77_197))

private theorem line78_179 : Range (Check 78 5100) 179 185 := fromFin (by decide +kernel)
private theorem line78_185 : Range (Check 78 5100) 185 191 := fromFin (by decide +kernel)
private theorem line78_191 : Range (Check 78 5100) 191 197 := fromFin (by decide +kernel)
private theorem line78_197 : Range (Check 78 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass78 : Area2 78 := (appendRange (appendRange line78_179 line78_185) (appendRange line78_191 line78_197))

private theorem line79_179 : Range (Check 79 5100) 179 185 := fromFin (by decide +kernel)
private theorem line79_185 : Range (Check 79 5100) 185 191 := fromFin (by decide +kernel)
private theorem line79_191 : Range (Check 79 5100) 191 197 := fromFin (by decide +kernel)
private theorem line79_197 : Range (Check 79 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass79 : Area2 79 := (appendRange (appendRange line79_179 line79_185) (appendRange line79_191 line79_197))

theorem window2_70 : Range Area2 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact pass70
  by_cases h71 : s=71
  · subst s; exact pass71
  by_cases h72 : s=72
  · subst s; exact pass72
  by_cases h73 : s=73
  · subst s; exact pass73
  by_cases h74 : s=74
  · subst s; exact pass74
  by_cases h75 : s=75
  · subst s; exact pass75
  by_cases h76 : s=76
  · subst s; exact pass76
  by_cases h77 : s=77
  · subst s; exact pass77
  by_cases h78 : s=78
  · subst s; exact pass78
  have he : s=79 := by omega
  subst s; exact pass79
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- Source module: V14NewRapidRows60RayData -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
open Late
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
theorem goodFrom0_60 : Range Good 60 70 := by
  intro s ha hb
  by_cases h60 : s=60
  · subst s;exact good60
  by_cases h61 : s=61
  · subst s;exact good61
  by_cases h62 : s=62
  · subst s;exact good62
  by_cases h63 : s=63
  · subst s;exact good63
  by_cases h64 : s=64
  · subst s;exact good64
  by_cases h65 : s=65
  · subst s;exact good65
  by_cases h66 : s=66
  · subst s;exact good66
  by_cases h67 : s=67
  · subst s;exact good67
  by_cases h68 : s=68
  · subst s;exact good68
  have he : s=69 := by omega
  subst s;exact good69

theorem goodFrom0_70 : Range Good 70 80 := by
  intro s ha hb
  by_cases h70 : s=70
  · subst s;exact good70
  by_cases h71 : s=71
  · subst s;exact good71
  by_cases h72 : s=72
  · subst s;exact good72
  by_cases h73 : s=73
  · subst s;exact good73
  by_cases h74 : s=74
  · subst s;exact good74
  by_cases h75 : s=75
  · subst s;exact good75
  by_cases h76 : s=76
  · subst s;exact good76
  by_cases h77 : s=77
  · subst s;exact good77
  by_cases h78 : s=78
  · subst s;exact good78
  have he : s=79 := by omega
  subst s;exact good79

theorem late_stop : Range Good 60 80 := appendRange goodFrom0_60 goodFrom0_70
theorem late_zone : Range Area2 60 80 := appendRange window2_60 window2_70
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
end

/- Source module: V14NewRapidRows60Bounded -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem upper_j (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s) (hS : s < 80)
    (hn : Necessary p false s i j k m L β ξ c y w) : j ≤ 200 := by
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hS⟩
  by_contra! hj
  exact stop_cell hp (late_stop s hs hS) hr (by omega) hn.cuts

theorem cap (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s) (hS : s < 80)
    (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  rcases le_or_gt j 180 with hj|hj
  · exact gate_cap hn.gate hj hd
  have hJ := upper_j hp hr hs hS hn
  have ht := late_zone s hs hS j (by omega) (by omega)
  by_contra! hx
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

theorem bounded_hit (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hk : 27 ≤ k) (hK : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ j+73 ≤ i ∧ i ≤ 416 ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  have hJ := upper_j hp hr hs (by omega) hn
  have hD := displacement hp hr hs hK hJ hn
  have hcap := cap hp hr hs (by omega) (by omega) hn
  obtain ⟨hj,hd,hi,he⟩ := real_width_hit hp hr hs hS hk hK hJ hcap hn
  exact ⟨hj,hJ,hd,hi,he⟩

theorem candidate_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 200 ∧
      j+73 ≤ i ∧ i ≤ 416 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,_,_,hS,hh,_,hn⟩ :=
    late_grid ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  obtain ⟨hj,hJ,hz,he,hit⟩ := bounded_hit hp (.late hs) hs (hS ha.2) hK hk' hn
  exact ⟨s,i,j,k,y,w,hs,hS ha.2,hj,hJ,hz,he,hK,hk',hh,hn,hit⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60Closed -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- The last center is covered by the closed cell s=74, so there is no
need to import any entry of the risk calculation for s=75. -/
theorem closed_grid (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w := by
  rcases ha.2.lt_or_eq with ha'|ha'
  · obtain ⟨s,i,j,k,y,w,hs,_,he,hS,hh,hg,hn⟩ :=
      late_grid ht hp hk hi ⟨ha.1,by linarith only [ha']⟩ ho hq hu hc
    exact ⟨s,i,j,k,y,w,hs,hS ha',he,hh,hg,hn⟩
  have he : a ∈ Icc (centerLo 74) (centerHi 74) := by
    rw [ha']
    norm_num [centerHi,centerLo]
  have h₄ : 74 < (40:ℕ) ↔ a < 20 := by rw [ha']; norm_num
  have h₆ : 74 < (60:ℕ) ↔ a < 25 := by rw [ha']; norm_num
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hm : Marked.ThreeBounds (R (p.fit T)) a := by
    exact ⟨fun h => by linarith only [h,ha.1,le_abs_self a],
      fun h => by linarith only [h,ha.1,le_abs_self a],fun _ => hi.risk⟩
  have hn := necessary ht hp hk hi ho (by decide : 74 < (124:ℕ)) he hb h₆ hm hq hu hc hh
    (next:=false) (by simp)
  refine ⟨74,i,j,k,(∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))),
    Packet.L p.source (Iic (a+q)) T (p.fit T),by decide,by decide,he,hh,hg,?_⟩
  cases row_code hb h₄ h₆ <;> first | omega | exact hn

theorem short_stop (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hn : Necessary p false s i j k m L β ξ c y w) : j ≤ 197 := by
  have he : ∀ t : Fin 75, Calc.Ray.stop t ≤ 198 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 198 := he ⟨s,hS⟩
  by_contra! hj
  exact stop_cell hp (late_stop s hs (by omega)) hr (by omega) hn.cuts

theorem band_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    q ∈ Ico (2.525:ℝ) 4.95 := by
  obtain ⟨s,_,j,_,_,_,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  have hl : (101:ℝ) ≤ j := by exact_mod_cast frontier hp (.late hs) hs hn
  have hr : (j:ℝ) ≤ 197 := by exact_mod_cast short_stop hp (.late hs) hs hS hn
  obtain ⟨hx,hy⟩ := hh.qCell
  unfold node at hx hy
  exact ⟨by linarith only [hl,hx],by linarith only [hr,hy]⟩

theorem closed_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) :
    q ∈ Ico (3.075:ℝ) 4.95 ∧ u-(a+q) ∈ Ico (1.825:ℝ) 4.4 ∧
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 197 ∧
      j+73 ≤ i ∧ i ≤ j+175 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  obtain ⟨hj,_,hz,_,hit⟩ := bounded_hit hp (.late hs) hs hS hK hk' hn
  have hJ := short_stop hp (.late hs) hs hS hn
  have hl := cap hp (.late hs) hs (by omega) (by omega) hn
  have ht' : i ≤ j+175 := by
    by_contra! hx
    have hu' : 176 ≤ i-j := by omega
    have := Nat.mul_le_mul hu' hu'
    omega
  refine ⟨⟨departure_expensive ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc hv,
      (band_departure ht hp hk hi ha ho hq hu hc).2⟩,?_,
    s,i,j,k,y,w,hs,hS,hj,hJ,hz,ht',hK,hk',hh,hn,hit⟩
  have hl' : (j:ℝ)+73 ≤ i := by exact_mod_cast hz
  have hu' : (i:ℝ) ≤ (j:ℝ)+175 := by exact_mod_cast ht'
  obtain ⟨hx,hy⟩ := hh.dCell
  unfold floorD node at hx hy
  exact ⟨by linarith only [hl',hx],by linarith only [hu',hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows40Windows -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.Rows40Window
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem winBackLast2_40_146 : Window 40 40 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_146
private theorem winBackLast2_40_151 : Window 40 40 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_151
private theorem winBackLast2_40_156 : Window 40 40 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_156
private theorem winBackLast2_40_161 : Window 40 40 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_161
private theorem winBackLast2_40_166 : Window 40 40 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_166
private theorem winBackLast2_40_171 : Window 40 40 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_171
private theorem winBackLast2_40_176 : Window 40 40 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_176
private theorem winBackLast2_40_181 : Window 40 40 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_181
private theorem winBackLast2_41_146 : Window 41 41 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_146
private theorem winBackLast2_41_151 : Window 41 41 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_151
private theorem winBackLast2_41_156 : Window 41 41 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_156
private theorem winBackLast2_41_161 : Window 41 41 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_161
private theorem winBackLast2_41_166 : Window 41 41 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_166
private theorem winBackLast2_41_171 : Window 41 41 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_171
private theorem winBackLast2_41_176 : Window 41 41 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_176
private theorem winBackLast2_41_181 : Window 41 41 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_181
private theorem winBackLast2_42_146 : Window 42 42 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_146
private theorem winBackLast2_42_151 : Window 42 42 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_151
private theorem winBackLast2_42_156 : Window 42 42 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_156
private theorem winBackLast2_42_161 : Window 42 42 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_161
private theorem winBackLast2_42_166 : Window 42 42 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_166
private theorem winBackLast2_42_171 : Window 42 42 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_171
private theorem winBackLast2_42_176 : Window 42 42 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_176
private theorem winBackLast2_42_181 : Window 42 42 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_181
private theorem winBackLast2_43_146 : Window 43 43 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_146
private theorem winBackLast2_43_151 : Window 43 43 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_151
private theorem winBackLast2_43_156 : Window 43 43 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_156
private theorem winBackLast2_43_161 : Window 43 43 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_161
private theorem winBackLast2_43_166 : Window 43 43 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_166
private theorem winBackLast2_43_171 : Window 43 43 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_171
private theorem winBackLast2_43_176 : Window 43 43 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_176
private theorem winBackLast2_43_181 : Window 43 43 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_181
private theorem winBackLast2_44_146 : Window 44 44 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_146
private theorem winBackLast2_44_151 : Window 44 44 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_151
private theorem winBackLast2_44_156 : Window 44 44 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_156
private theorem winBackLast2_44_161 : Window 44 44 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_161
private theorem winBackLast2_44_166 : Window 44 44 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_166
private theorem winBackLast2_44_171 : Window 44 44 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_171
private theorem winBackLast2_44_176 : Window 44 44 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_176
private theorem winBackLast2_44_181 : Window 44 44 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_181
private theorem winBackLast2_45_146 : Window 45 45 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_146
private theorem winBackLast2_45_151 : Window 45 45 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_151
private theorem winBackLast2_45_156 : Window 45 45 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_156
private theorem winBackLast2_45_161 : Window 45 45 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_161
private theorem winBackLast2_45_166 : Window 45 45 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_166
private theorem winBackLast2_45_171 : Window 45 45 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_171
private theorem winBackLast2_45_176 : Window 45 45 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_176
private theorem winBackLast2_45_181 : Window 45 45 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_181
private theorem winBackLast2_46_146 : Window 46 46 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_146
private theorem winBackLast2_46_151 : Window 46 46 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_151
private theorem winBackLast2_46_156 : Window 46 46 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_156
private theorem winBackLast2_46_161 : Window 46 46 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_161
private theorem winBackLast2_46_166 : Window 46 46 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_166
private theorem winBackLast2_46_171 : Window 46 46 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_171
private theorem winBackLast2_46_176 : Window 46 46 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_176
private theorem winBackLast2_46_181 : Window 46 46 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_181
private theorem winBackLast2_47_146 : Window 47 47 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_146
private theorem winBackLast2_47_151 : Window 47 47 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_151
private theorem winBackLast2_47_156 : Window 47 47 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_156
private theorem winBackLast2_47_161 : Window 47 47 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_161
private theorem winBackLast2_47_166 : Window 47 47 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_166
private theorem winBackLast2_47_171 : Window 47 47 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_171
private theorem winBackLast2_47_176 : Window 47 47 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_176
private theorem winBackLast2_47_181 : Window 47 47 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_181
private theorem winBackLast2_48_146 : Window 48 48 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_146
private theorem winBackLast2_48_151 : Window 48 48 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_151
private theorem winBackLast2_48_156 : Window 48 48 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_156
private theorem winBackLast2_48_161 : Window 48 48 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_161
private theorem winBackLast2_48_166 : Window 48 48 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_166
private theorem winBackLast2_48_171 : Window 48 48 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_171
private theorem winBackLast2_48_176 : Window 48 48 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_176
private theorem winBackLast2_48_181 : Window 48 48 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_181
private theorem winBackLast2_49_146 : Window 49 49 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_146
private theorem winBackLast2_49_151 : Window 49 49 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_151
private theorem winBackLast2_49_156 : Window 49 49 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_156
private theorem winBackLast2_49_161 : Window 49 49 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_161
private theorem winBackLast2_49_166 : Window 49 49 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_166
private theorem winBackLast2_49_171 : Window 49 49 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_171
private theorem winBackLast2_49_176 : Window 49 49 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_176
private theorem winBackLast2_49_181 : Window 49 49 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_181
private theorem winBackLast2_50_146 : Window 50 50 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_146
private theorem winBackLast2_50_151 : Window 50 50 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_151
private theorem winBackLast2_50_156 : Window 50 50 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_156
private theorem winBackLast2_50_161 : Window 50 50 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_161
private theorem winBackLast2_50_166 : Window 50 50 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_166
private theorem winBackLast2_50_171 : Window 50 50 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_171
private theorem winBackLast2_50_176 : Window 50 50 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_176
private theorem winBackLast2_50_181 : Window 50 50 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_181
private theorem winBackLast2_51_146 : Window 51 51 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_146
private theorem winBackLast2_51_151 : Window 51 51 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_151
private theorem winBackLast2_51_156 : Window 51 51 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_156
private theorem winBackLast2_51_161 : Window 51 51 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_161
private theorem winBackLast2_51_166 : Window 51 51 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_166
private theorem winBackLast2_51_171 : Window 51 51 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_171
private theorem winBackLast2_51_176 : Window 51 51 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_176
private theorem winBackLast2_51_181 : Window 51 51 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_181
private theorem winBackLast2_52_146 : Window 52 52 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_146
private theorem winBackLast2_52_151 : Window 52 52 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_151
private theorem winBackLast2_52_156 : Window 52 52 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_156
private theorem winBackLast2_52_161 : Window 52 52 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_161
private theorem winBackLast2_52_166 : Window 52 52 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_166
private theorem winBackLast2_52_171 : Window 52 52 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_171
private theorem winBackLast2_52_176 : Window 52 52 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_176
private theorem winBackLast2_52_181 : Window 52 52 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_181
private theorem winBackLast2_53_146 : Window 53 53 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_146
private theorem winBackLast2_53_151 : Window 53 53 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_151
private theorem winBackLast2_53_156 : Window 53 53 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_156
private theorem winBackLast2_53_161 : Window 53 53 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_161
private theorem winBackLast2_53_166 : Window 53 53 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_166
private theorem winBackLast2_53_171 : Window 53 53 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_171
private theorem winBackLast2_53_176 : Window 53 53 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_176
private theorem winBackLast2_53_181 : Window 53 53 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_181
private theorem winBackLast2_54_146 : Window 54 54 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_146
private theorem winBackLast2_54_151 : Window 54 54 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_151
private theorem winBackLast2_54_156 : Window 54 54 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_156
private theorem winBackLast2_54_161 : Window 54 54 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_161
private theorem winBackLast2_54_166 : Window 54 54 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_166
private theorem winBackLast2_54_171 : Window 54 54 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_171
private theorem winBackLast2_54_176 : Window 54 54 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_176
private theorem winBackLast2_54_181 : Window 54 54 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_181
private theorem winBackLast2_55_146 : Window 55 55 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_146
private theorem winBackLast2_55_151 : Window 55 55 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_151
private theorem winBackLast2_55_156 : Window 55 55 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_156
private theorem winBackLast2_55_161 : Window 55 55 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_161
private theorem winBackLast2_55_166 : Window 55 55 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_166
private theorem winBackLast2_55_171 : Window 55 55 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_171
private theorem winBackLast2_55_176 : Window 55 55 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_176
private theorem winBackLast2_55_181 : Window 55 55 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_181
private theorem winBackLast2_56_146 : Window 56 56 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_146
private theorem winBackLast2_56_151 : Window 56 56 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_151
private theorem winBackLast2_56_156 : Window 56 56 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_156
private theorem winBackLast2_56_161 : Window 56 56 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_161
private theorem winBackLast2_56_166 : Window 56 56 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_166
private theorem winBackLast2_56_171 : Window 56 56 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_171
private theorem winBackLast2_56_176 : Window 56 56 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_176
private theorem winBackLast2_56_181 : Window 56 56 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_181
private theorem winBackLast2_57_146 : Window 57 57 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_146
private theorem winBackLast2_57_151 : Window 57 57 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_151
private theorem winBackLast2_57_156 : Window 57 57 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_156
private theorem winBackLast2_57_161 : Window 57 57 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_161
private theorem winBackLast2_57_166 : Window 57 57 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_166
private theorem winBackLast2_57_171 : Window 57 57 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_171
private theorem winBackLast2_57_176 : Window 57 57 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_176
private theorem winBackLast2_57_181 : Window 57 57 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_181
private theorem winBackLast2_58_146 : Window 58 58 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_146
private theorem winBackLast2_58_151 : Window 58 58 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_151
private theorem winBackLast2_58_156 : Window 58 58 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_156
private theorem winBackLast2_58_161 : Window 58 58 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_161
private theorem winBackLast2_58_166 : Window 58 58 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_166
private theorem winBackLast2_58_171 : Window 58 58 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_171
private theorem winBackLast2_58_176 : Window 58 58 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_176
private theorem winBackLast2_58_181 : Window 58 58 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_181
private theorem winBackLast2_59_146 : Window 59 59 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_146
private theorem winBackLast2_59_151 : Window 59 59 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_151
private theorem winBackLast2_59_156 : Window 59 59 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_156
private theorem winBackLast2_59_161 : Window 59 59 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_161
private theorem winBackLast2_59_166 : Window 59 59 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_166
private theorem winBackLast2_59_171 : Window 59 59 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_171
private theorem winBackLast2_59_176 : Window 59 59 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_176
private theorem winBackLast2_59_181 : Window 59 59 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_181
theorem clock2 : Window 40 59 6 146 185 5013 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_40_146 winBackLast2_40_151) (windowJ winBackLast2_40_156 winBackLast2_40_161)) (windowJ (windowJ winBackLast2_40_166 winBackLast2_40_171) (windowJ winBackLast2_40_176 winBackLast2_40_181))) (windowJ (windowJ (windowJ winBackLast2_41_146 winBackLast2_41_151) (windowJ winBackLast2_41_156 winBackLast2_41_161)) (windowJ (windowJ winBackLast2_41_166 winBackLast2_41_171) (windowJ winBackLast2_41_176 winBackLast2_41_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_42_146 winBackLast2_42_151) (windowJ winBackLast2_42_156 winBackLast2_42_161)) (windowJ (windowJ winBackLast2_42_166 winBackLast2_42_171) (windowJ winBackLast2_42_176 winBackLast2_42_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_43_146 winBackLast2_43_151) (windowJ winBackLast2_43_156 winBackLast2_43_161)) (windowJ (windowJ winBackLast2_43_166 winBackLast2_43_171) (windowJ winBackLast2_43_176 winBackLast2_43_181))) (windowJ (windowJ (windowJ winBackLast2_44_146 winBackLast2_44_151) (windowJ winBackLast2_44_156 winBackLast2_44_161)) (windowJ (windowJ winBackLast2_44_166 winBackLast2_44_171) (windowJ winBackLast2_44_176 winBackLast2_44_181)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_45_146 winBackLast2_45_151) (windowJ winBackLast2_45_156 winBackLast2_45_161)) (windowJ (windowJ winBackLast2_45_166 winBackLast2_45_171) (windowJ winBackLast2_45_176 winBackLast2_45_181))) (windowJ (windowJ (windowJ winBackLast2_46_146 winBackLast2_46_151) (windowJ winBackLast2_46_156 winBackLast2_46_161)) (windowJ (windowJ winBackLast2_46_166 winBackLast2_46_171) (windowJ winBackLast2_46_176 winBackLast2_46_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_47_146 winBackLast2_47_151) (windowJ winBackLast2_47_156 winBackLast2_47_161)) (windowJ (windowJ winBackLast2_47_166 winBackLast2_47_171) (windowJ winBackLast2_47_176 winBackLast2_47_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_48_146 winBackLast2_48_151) (windowJ winBackLast2_48_156 winBackLast2_48_161)) (windowJ (windowJ winBackLast2_48_166 winBackLast2_48_171) (windowJ winBackLast2_48_176 winBackLast2_48_181))) (windowJ (windowJ (windowJ winBackLast2_49_146 winBackLast2_49_151) (windowJ winBackLast2_49_156 winBackLast2_49_161)) (windowJ (windowJ winBackLast2_49_166 winBackLast2_49_171) (windowJ winBackLast2_49_176 winBackLast2_49_181))))))) (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_50_146 winBackLast2_50_151) (windowJ winBackLast2_50_156 winBackLast2_50_161)) (windowJ (windowJ winBackLast2_50_166 winBackLast2_50_171) (windowJ winBackLast2_50_176 winBackLast2_50_181))) (windowJ (windowJ (windowJ winBackLast2_51_146 winBackLast2_51_151) (windowJ winBackLast2_51_156 winBackLast2_51_161)) (windowJ (windowJ winBackLast2_51_166 winBackLast2_51_171) (windowJ winBackLast2_51_176 winBackLast2_51_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_52_146 winBackLast2_52_151) (windowJ winBackLast2_52_156 winBackLast2_52_161)) (windowJ (windowJ winBackLast2_52_166 winBackLast2_52_171) (windowJ winBackLast2_52_176 winBackLast2_52_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_53_146 winBackLast2_53_151) (windowJ winBackLast2_53_156 winBackLast2_53_161)) (windowJ (windowJ winBackLast2_53_166 winBackLast2_53_171) (windowJ winBackLast2_53_176 winBackLast2_53_181))) (windowJ (windowJ (windowJ winBackLast2_54_146 winBackLast2_54_151) (windowJ winBackLast2_54_156 winBackLast2_54_161)) (windowJ (windowJ winBackLast2_54_166 winBackLast2_54_171) (windowJ winBackLast2_54_176 winBackLast2_54_181)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_55_146 winBackLast2_55_151) (windowJ winBackLast2_55_156 winBackLast2_55_161)) (windowJ (windowJ winBackLast2_55_166 winBackLast2_55_171) (windowJ winBackLast2_55_176 winBackLast2_55_181))) (windowJ (windowJ (windowJ winBackLast2_56_146 winBackLast2_56_151) (windowJ winBackLast2_56_156 winBackLast2_56_161)) (windowJ (windowJ winBackLast2_56_166 winBackLast2_56_171) (windowJ winBackLast2_56_176 winBackLast2_56_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_57_146 winBackLast2_57_151) (windowJ winBackLast2_57_156 winBackLast2_57_161)) (windowJ (windowJ winBackLast2_57_166 winBackLast2_57_171) (windowJ winBackLast2_57_176 winBackLast2_57_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_58_146 winBackLast2_58_151) (windowJ winBackLast2_58_156 winBackLast2_58_161)) (windowJ (windowJ winBackLast2_58_166 winBackLast2_58_171) (windowJ winBackLast2_58_176 winBackLast2_58_181))) (windowJ (windowJ (windowJ winBackLast2_59_146 winBackLast2_59_151) (windowJ winBackLast2_59_156 winBackLast2_59_161)) (windowJ (windowJ winBackLast2_59_166 winBackLast2_59_171) (windowJ winBackLast2_59_176 winBackLast2_59_181))))))))
private theorem winBackLast3_40_186 : Window 40 40 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_40_186
private theorem winBackLast3_41_186 : Window 41 41 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_41_186
private theorem winBackLast3_42_186 : Window 42 42 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_42_186
private theorem winBackLast3_43_186 : Window 43 43 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_43_186
private theorem winBackLast3_44_186 : Window 44 44 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_44_186
private theorem winBackLast3_45_186 : Window 45 45 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_45_186
private theorem winBackLast3_46_186 : Window 46 46 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_46_186
private theorem winBackLast3_47_186 : Window 47 47 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_47_186
private theorem winBackLast3_48_186 : Window 48 48 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_48_186
private theorem winBackLast3_49_186 : Window 49 49 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_49_186
private theorem winBackLast3_50_186 : Window 50 50 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_50_186
private theorem winBackLast3_51_186 : Window 51 51 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_51_186
private theorem winBackLast3_52_186 : Window 52 52 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_52_186
private theorem winBackLast3_53_186 : Window 53 53 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_53_186
private theorem winBackLast3_54_186 : Window 54 54 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_54_186
private theorem winBackLast3_55_186 : Window 55 55 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_55_186
private theorem winBackLast3_56_186 : Window 56 56 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_56_186
private theorem winBackLast3_57_186 : Window 57 57 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_57_186
private theorem winBackLast3_58_186 : Window 58 58 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_58_186
private theorem winBackLast3_59_186 : Window 59 59 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_59_186
theorem clock3 : Window 40 59 6 186 189 4502 :=
  (windowS (windowS (windowS (windowS winBackLast3_40_186 winBackLast3_41_186) (windowS winBackLast3_42_186 (windowS winBackLast3_43_186 winBackLast3_44_186))) (windowS (windowS winBackLast3_45_186 winBackLast3_46_186) (windowS winBackLast3_47_186 (windowS winBackLast3_48_186 winBackLast3_49_186)))) (windowS (windowS (windowS winBackLast3_50_186 winBackLast3_51_186) (windowS winBackLast3_52_186 (windowS winBackLast3_53_186 winBackLast3_54_186))) (windowS (windowS winBackLast3_55_186 winBackLast3_56_186) (windowS winBackLast3_57_186 (windowS winBackLast3_58_186 winBackLast3_59_186)))))
theorem region146_147 : Section 40 146 6 5013 147 172 179 130213 310 5550 := by decide +kernel
theorem region146_173 : Section 40 146 6 5013 173 186 179 130213 50 6850 := by decide +kernel
theorem region146_187 : Section 40 146 6 5013 187 192 179 130213 0 7460 := by decide +kernel
theorem region146_193 : Section 40 146 6 5013 193 194 179 130213 0 7700 := by decide +kernel
theorem region146_195 : Section 40 146 6 5013 195 195 179 130213 0 7780 := by decide +kernel
theorem region180_181 : Section 40 180 6 5013 181 197 185 306400 30 7190 := by decide +kernel
theorem region186_187 : Section 40 186 6 4502 187 197 189 357267 10 7450 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.Rows40Window
end

/- Source module: V14NewRapidRows40Gap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open FineGate.Force.Curved.CutBills
open Calc.BackProof.Rows40Window

private theorem pressure_upper {z l u h K : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h) (hd : j ≤ i)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h)) (hr : K ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < K := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem bill_upper {l u x h z d g t m' n' : ℕ}
    (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60) (hj : x ≤ j) (hj' : 101 ≤ j) (hh : j ≤ h)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hbill : Calc.Quick.Bill s 6 j m' n' t)
    (he : Calc.BackProof.Section 40 x 6 t l u h z d g)
    (hc : RowCode s m L β ξ c) (hn : Necessary p false s i j k m L β ξ c y w) :
    False := by
  cases hc with
  | short h => omega
  | medium h => omega
  | long h => omega
  | middle _ _ =>
    have hx : Necessary p false s i j k ((FineGate.Force.Curved.CutBills.width 6:ℝ)/40) (FineGate.Force.Curved.CutBills.span s 6) ((6:ℝ)/40)
        (FineGate.Force.Curved.CutBills.shift 6) (FineGate.Force.Curved.CutBills.pad 6) y w := by
      norm_num [FineGate.Force.Curved.CutBills.width,FineGate.Force.Curved.CutBills.span,FineGate.Force.Curved.CutBills.shift,FineGate.Force.Curved.CutBills.pad] at hn ⊢
      exact hn
    exact not_le_of_gt (FineGate.Force.Curved.CutBills.price hp hbill hx)
      (FineGate.Force.Curved.CutBills.lower hp hs hj hj' hl hi hu hh he hx)
  | late h => omega

private theorem forward146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 146 ≤ j) (hJ : j ≤ 179) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock2 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  by_cases h172 : i ≤ 172
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_147 hr hn
  by_cases h186 : i ≤ 186
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_173 hr hn
  by_cases h192 : i ≤ 192
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_187 hr hn
  by_cases h194 : i ≤ 194
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_193 hr hn
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_195 hr hn

private theorem forward180 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 180 ≤ j) (hJ : j ≤ 185) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock2 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region180_181 hr hn

private theorem forward186 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 186 ≤ j) (hJ : j ≤ 189) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock3 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region186_187 hr hn

private theorem forward131 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 131 ≤ j) (hJ : j ≤ 143) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h152 : i ≤ 152
  · exact pressure_upper (l:=132) (u:=152) (K:=74) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h169 : i ≤ 169
  · exact pressure_upper (l:=153) (u:=169) (K:=74) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h178 : i ≤ 178
  · exact pressure_upper (l:=170) (u:=178) (K:=73) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h183 : i ≤ 183
  · exact pressure_upper (l:=179) (u:=183) (K:=71) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h186 : i ≤ 186
  · exact pressure_upper (l:=184) (u:=186) (K:=70) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h187 : i ≤ 187
  · exact pressure_upper (l:=187) (u:=187) (K:=69) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  exact pressure_upper (l:=188) (u:=188) (K:=69) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn

private theorem forward144 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 144 ≤ j) (hJ : j ≤ 145) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h166 : i ≤ 166
  · exact pressure_upper (l:=145) (u:=166) (K:=76) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h180 : i ≤ 180
  · exact pressure_upper (l:=167) (u:=180) (K:=75) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  by_cases h187 : i ≤ 187
  · exact pressure_upper (l:=181) (u:=187) (K:=73) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn
  exact pressure_upper (l:=188) (u:=189) (K:=71) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by rwk) hn

theorem high_span (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 65 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    131 ≤ j ∧ 800 ≤ spanGap i j := by
  have hd := universal_rows hp hS hr hn
  have hJ := (row_edges hp hS hr hn).2.2.2
  have hj : 131 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h143 : j ≤ 143
  · exact forward131 hp hr hs hS hj h143 hd hg hn
  by_cases h145 : j ≤ 145
  · exact forward144 hp hr hs hS (by omega) h145 hd hg hn
  by_cases h179 : j ≤ 179
  · exact forward146 hp hr hs hS (by omega) h179 hd hg hn
  by_cases h185 : j ≤ 185
  · exact forward180 hp hr hs hS (by omega) h185 hd hg hn
  exact forward186 hp hr hs hS (by omega) hJ hd hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
