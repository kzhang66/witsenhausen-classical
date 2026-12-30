/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot017_T
@[expose] public section

/- V14NewAtlasEast26 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false
private theorem p94_321_partEast26V10 : Clear 19350 19975 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V11 : Clear 19975 21100 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V12 : Clear 21100 23225 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V13 : Clear 23225 25500 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V14 : Clear 19350 20350 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V15 : Clear 20350 22475 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V16 : Clear 22475 25500 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V17 : Clear 19350 21475 130 135 22 22 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V18 : Clear 21475 25500 130 135 22 22 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V19 : Clear 19350 20225 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V110 : Clear 20225 22100 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V111 : Clear 22100 25500 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V112 : Clear 19350 25500 149 151 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V113 : Clear 19350 21600 114 124 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V114 : Clear 21600 25500 114 124 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V115 : Clear 19350 25500 125 135 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V116 : Clear 19350 23475 136 151 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V117 : Clear 23475 25500 136 151 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V1 : Clear 19350 25500 114 151 22 23 940 :=
  (risk_split 22 (offset_split 120 (radius_split 19975 p94_321_partEast26V10 (radius_split 21100 p94_321_partEast26V11 (radius_split 23225 p94_321_partEast26V12 p94_321_partEast26V13))) (offset_split 129 (radius_split 20350 p94_321_partEast26V14 (radius_split 22475 p94_321_partEast26V15 p94_321_partEast26V16)) (offset_split 135 (radius_split 21475 p94_321_partEast26V17 p94_321_partEast26V18) (offset_split 148 (radius_split 20225 p94_321_partEast26V19 (radius_split 22100 p94_321_partEast26V110 p94_321_partEast26V111)) p94_321_partEast26V112)))) (offset_split 124 (radius_split 21600 p94_321_partEast26V113 p94_321_partEast26V114) (offset_split 135 p94_321_partEast26V115 (radius_split 23475 p94_321_partEast26V116 p94_321_partEast26V117))))
private theorem p94_321_partEast26V20 : Clear 20300 22175 152 168 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V21 : Clear 22175 25500 152 168 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V22 : Clear 20300 21800 169 185 22 22 940 :=
  cover mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V23 : Clear 21800 25500 169 185 22 22 940 :=
  cover mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V24 : Clear 20300 25500 186 191 22 22 940 :=
  cover mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V25 : Clear 20300 25500 152 154 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V26 : Clear 20300 25500 155 174 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V27 : Clear 20300 25500 175 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V2 : Clear 20300 25500 152 191 22 23 940 :=
  (risk_split 22 (offset_split 168 (radius_split 22175 p94_321_partEast26V20 p94_321_partEast26V21) (offset_split 185 (radius_split 21800 p94_321_partEast26V22 p94_321_partEast26V23) p94_321_partEast26V24)) (offset_split 154 p94_321_partEast26V25 (offset_split 174 p94_321_partEast26V26 p94_321_partEast26V27)))
private theorem p94_321_partEast26V30 : Clear 21300 22175 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V31 : Clear 22175 24050 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V32 : Clear 24050 25500 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V33 : Clear 21300 25500 192 202 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V3 : Clear 21300 25500 192 202 22 23 940 :=
  (risk_split 22 (radius_split 22175 p94_321_partEast26V30 (radius_split 24050 p94_321_partEast26V31 p94_321_partEast26V32)) p94_321_partEast26V33)
private theorem p94_321_partEast26V40 : Clear 21575 21700 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V41 : Clear 21700 21950 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V42 : Clear 21950 22575 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V43 : Clear 22575 23825 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V44 : Clear 23825 25500 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V45 : Clear 21575 25200 205 208 22 22 940 :=
  cover mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V46 : Clear 25200 25500 205 208 22 22 940 :=
  cover mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V47 : Clear 21575 25500 203 208 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V4 : Clear 21575 25500 203 208 22 23 940 :=
  (risk_split 22 (offset_split 204 (radius_split 21700 p94_321_partEast26V40 (radius_split 21950 p94_321_partEast26V41 (radius_split 22575 p94_321_partEast26V42 (radius_split 23825 p94_321_partEast26V43 p94_321_partEast26V44)))) (radius_split 25200 p94_321_partEast26V45 p94_321_partEast26V46)) p94_321_partEast26V47)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasWest26 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false
private theorem p94_322_partWest26V00 : Clear 18825 19450 76 93 22 22 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V01 : Clear 19450 21075 76 93 22 22 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V02 : Clear 21075 25500 76 93 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V03 : Clear 18825 20825 94 99 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V04 : Clear 20825 25500 94 99 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V05 : Clear 18825 19200 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V06 : Clear 19200 20075 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V07 : Clear 20075 21950 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V08 : Clear 21950 25500 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V09 : Clear 18825 19075 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V010 : Clear 19075 19575 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V011 : Clear 19575 20575 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V012 : Clear 20575 22450 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V013 : Clear 22450 25500 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V014 : Clear 18825 19575 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V015 : Clear 19575 21075 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V016 : Clear 21075 23950 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V017 : Clear 23950 25500 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V018 : Clear 18825 18950 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V019 : Clear 18950 19200 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V020 : Clear 19200 19575 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V021 : Clear 19575 20325 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V022 : Clear 20325 21700 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V023 : Clear 21700 24075 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V024 : Clear 24075 25500 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V025 : Clear 18825 20200 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V026 : Clear 20200 23450 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V027 : Clear 23450 25500 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V028 : Clear 18825 20700 76 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V029 : Clear 20700 25500 76 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V030 : Clear 18825 19450 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V031 : Clear 19450 20575 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V032 : Clear 20575 22575 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V033 : Clear 22575 25500 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V034 : Clear 18825 19325 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V035 : Clear 19325 20200 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V036 : Clear 20200 21575 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V037 : Clear 21575 23575 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V038 : Clear 23575 25500 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V039 : Clear 18825 24950 112 113 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V040 : Clear 24950 25500 112 113 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionWest26V0 : Clear 18825 25500 76 113 22 23 940 :=
  (risk_split 22 (offset_split 93 (radius_split 19450 p94_322_partWest26V00 (radius_split 21075 p94_322_partWest26V01 p94_322_partWest26V02)) (offset_split 99 (radius_split 20825 p94_322_partWest26V03 p94_322_partWest26V04) (offset_split 104 (radius_split 19200 p94_322_partWest26V05 (radius_split 20075 p94_322_partWest26V06 (radius_split 21950 p94_322_partWest26V07 p94_322_partWest26V08))) (offset_split 106 (radius_split 19075 p94_322_partWest26V09 (radius_split 19575 p94_322_partWest26V010 (radius_split 20575 p94_322_partWest26V011 (radius_split 22450 p94_322_partWest26V012 p94_322_partWest26V013)))) (offset_split 109 (radius_split 19575 p94_322_partWest26V014 (radius_split 21075 p94_322_partWest26V015 (radius_split 23950 p94_322_partWest26V016 p94_322_partWest26V017))) (offset_split 111 (radius_split 18950 p94_322_partWest26V018 (radius_split 19200 p94_322_partWest26V019 (radius_split 19575 p94_322_partWest26V020 (radius_split 20325 p94_322_partWest26V021 (radius_split 21700 p94_322_partWest26V022 (radius_split 24075 p94_322_partWest26V023 p94_322_partWest26V024)))))) (radius_split 20200 p94_322_partWest26V025 (radius_split 23450 p94_322_partWest26V026 p94_322_partWest26V027)))))))) (offset_split 97 (radius_split 20700 p94_322_partWest26V028 p94_322_partWest26V029) (offset_split 108 (radius_split 19450 p94_322_partWest26V030 (radius_split 20575 p94_322_partWest26V031 (radius_split 22575 p94_322_partWest26V032 p94_322_partWest26V033))) (offset_split 111 (radius_split 19325 p94_322_partWest26V034 (radius_split 20200 p94_322_partWest26V035 (radius_split 21575 p94_322_partWest26V036 (radius_split 23575 p94_322_partWest26V037 p94_322_partWest26V038)))) (radius_split 24950 p94_322_partWest26V039 p94_322_partWest26V040)))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasGuard26 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (_ : ℕ) (i j : ℕ) := if spanGap i j < 920 then 27 else 24

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 48, let j := 93 + u.val
                j+76 ≤ i → spanGap i j < 940 → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

/-- the fast test of a row -/
def rowF (a b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.force (raw% 400+10*a) fun O => BW.both (Nat.ble (Nat.succ w) O)
  (BW.Tab.cv (fun L z n => BW.Tab.lv O w L z n) BW.Tab.aT 409 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 93+u) fun j => BW.Tab.imp (Nat.ble (raw% j+76) i) (BW.force (raw% 5*i-(j+1)) fun s => BW.Tab.imp (Nat.ble (Nat.succ s) 940) (BW.Tab.ht i j (BW.pick (Nat.ble (Nat.succ s) 920) 27 24) fs))) 0 48) ms [])
theorem rowF_ok (a b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF a b w i ms = true) : ∃ xs, Tested a b w 0 i xs := by
  unfold rowF at hh; rw [BW.Debit.fe,BW.both_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.a_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1-t.2.2.1,t.2.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃,h₄⟩ := BW.Tab.lv_ok h₁
    refine ⟨hw,h₁,h₃,?_⟩
    show t.2.2.2 ≤ Aligned.score (t.2.1-t.2.2.1+t.2.2.1) (i+b)
    rw [h₄]; exact h₂
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff] at h
    intro j h₁ h₂
    have h := h h₁ h₂
    rw [BW.Tab.pick_if] at h
    simp only [BW.ble_iff,Nat.succ_le_iff] at h
    obtain ⟨t,ht,h₃,h₄⟩ := BW.Tab.ht_ok h
    exact ⟨_,List.mem_map_of_mem ht,h₃,h₄⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF a b w ) hi L lo = true) : Rows a b w h lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested a b w h i xs) (rowF_ok a b w ) L lo hh i h₁ h₂


theorem force_gap (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (ht : Rows a b w 0 169 216) (hn : Pressure p s i j k m β) :
    920 ≤ spanGap i j ∧ (k ≤ 23 → 940 ≤ spanGap i j) := by
  by_cases he : 940 ≤ spanGap i j
  · omega
  have hu : i ≤ 216 := by unfold spanGap at he;omega
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hu
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hl (not_le.mp he)
  obtain ⟨hw,hz,hmass,he'⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hj' hm')
  have hh : ask a i j ≤ k := by
    by_contra! hh
    exact fine hb hM hz le_rfl (hq.trans
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hh hn
  unfold ask at hh
  split at hh <;> omega


private theorem p94_323_cell5_169 : Rows 26 5 76 0 169 174 :=
  fast_rows [[(93,0,109)],[(93,0,112)],[(93,0,115)],[(93,0,118)],[(93,0,121)],[(93,0,124)]] (by decide +kernel)

private theorem p94_323_cell5_175 : Rows 26 5 76 0 175 180 :=
  fast_rows [[(93,0,127)],[(93,0,130)],[(93,0,133)],[(93,0,138)],[(93,0,142)],[(93,0,146)]] (by decide +kernel)

private theorem p94_323_cell5_181 : Rows 26 5 76 0 181 186 :=
  fast_rows [[(93,0,152)],[(93,0,156)],[(93,0,160)],[(93,0,165)],[(93,0,169)],[(93,0,173)]] (by decide +kernel)

private theorem p94_323_cell5_187 : Rows 26 5 76 0 187 192 :=
  fast_rows [[(93,0,177)],[(93,0,181)],[(93,0,185)],[(93,0,190)],[(93,0,195)],[(93,0,201)]] (by decide +kernel)

private theorem p94_323_cell5_193 : Rows 26 5 76 0 193 198 :=
  fast_rows [[(93,0,206)],[(93,0,211)],[(93,0,216)],[(93,0,220)],[(93,0,225)],[(93,0,230)]] (by decide +kernel)

private theorem p94_323_cell5_199 : Rows 26 5 76 0 199 204 :=
  fast_rows [[(93,0,235)],[(93,1,240)],[(93,1,245)],[(93,1,250)],[(95,2,255),(93,0,253)],[(100,2,260),(93,1,259)]] (by decide +kernel)

private theorem p94_323_cell5_205 : Rows 26 5 76 0 205 210 :=
  fast_rows [[(100,2,265),(93,1,264)],[(100,2,270),(93,1,269),(128,0,271)],[(105,2,275),(95,2,274)],[(110,2,280),(100,1,279)],[(105,1,284),(125,0,285)],[(110,0,288),(130,0,290)]] (by decide +kernel)

private theorem p94_323_cell5_211 : Rows 26 5 76 0 211 216 :=
  fast_rows [[(115,2,294)],[(120,0,297)],[(125,0,301)],[(130,0,306)],[(135,0,310)],[(140,0,315)]] (by decide +kernel)
theorem run5 : Rows 26 5 76 0 169 216 :=
  (add_rows p94_323_cell5_169 (add_rows p94_323_cell5_175 (add_rows p94_323_cell5_181 (add_rows p94_323_cell5_187 (add_rows p94_323_cell5_193 (add_rows p94_323_cell5_199 (add_rows p94_323_cell5_205 p94_323_cell5_211)))))))

private theorem p94_323_cell7_169 : Rows 26 7 108 0 169 174 :=
  fast_rows [[(93,0,115)],[(93,0,118)],[(93,0,121)],[(93,0,124)],[(93,0,127)],[(93,0,130)]] (by decide +kernel)

private theorem p94_323_cell7_175 : Rows 26 7 108 0 175 180 :=
  fast_rows [[(93,0,134)],[(93,0,138)],[(93,0,142)],[(93,0,147)],[(93,0,152)],[(93,0,156)]] (by decide +kernel)

private theorem p94_323_cell7_181 : Rows 26 7 108 0 181 186 :=
  fast_rows [[(93,0,161)],[(93,0,165)],[(93,0,169)],[(93,0,173)],[(93,0,177)],[(93,0,181)]] (by decide +kernel)

private theorem p94_323_cell7_187 : Rows 26 7 108 0 187 192 :=
  fast_rows [[(93,0,185)],[(93,0,190)],[(93,0,195)],[(93,0,201)],[(93,0,206)],[(93,0,211)]] (by decide +kernel)

private theorem p94_323_cell7_193 : Rows 26 7 108 0 193 198 :=
  fast_rows [[(93,0,216)],[(93,0,220)],[(93,0,225)],[(93,0,231)],[(93,0,235)],[(93,0,240)]] (by decide +kernel)

private theorem p94_323_cell7_199 : Rows 26 7 108 0 199 204 :=
  fast_rows [[(93,0,245)],[(93,2,251)],[(93,0,255)],[(93,0,260)],[(93,0,265)],[(93,2,271)]] (by decide +kernel)

private theorem p94_323_cell7_205 : Rows 26 7 108 0 205 210 :=
  fast_rows [[(93,0,275)],[(93,1,280)],[(95,1,285)],[(100,1,290)],[(105,1,295)],[(110,0,298)]] (by decide +kernel)

private theorem p94_323_cell7_211 : Rows 26 7 108 0 211 216 :=
  fast_rows [[(115,1,303)],[(120,0,306)],[(125,0,310)],[(130,0,315)],[(135,0,319)],[(140,0,324)]] (by decide +kernel)
theorem run7 : Rows 26 7 108 0 169 216 :=
  (add_rows p94_323_cell7_169 (add_rows p94_323_cell7_175 (add_rows p94_323_cell7_181 (add_rows p94_323_cell7_187 (add_rows p94_323_cell7_193 (add_rows p94_323_cell7_199 (add_rows p94_323_cell7_205 p94_323_cell7_211)))))))

private theorem p94_323_cell10_169 : Rows 26 10 146 0 169 174 :=
  fast_rows [[(93,0,124)],[(93,0,128)],[(93,0,131)],[(93,0,134)],[(93,0,138)],[(93,0,143)]] (by decide +kernel)

private theorem p94_323_cell10_175 : Rows 26 10 146 0 175 180 :=
  fast_rows [[(93,0,147)],[(93,0,152)],[(93,0,157)],[(93,0,161)],[(93,0,165)],[(93,0,169)]] (by decide +kernel)

private theorem p94_323_cell10_181 : Rows 26 10 146 0 181 186 :=
  fast_rows [[(93,0,173)],[(93,0,177)],[(93,0,181)],[(93,0,185)],[(93,0,190)],[(93,0,195)]] (by decide +kernel)

private theorem p94_323_cell10_187 : Rows 26 10 146 0 187 192 :=
  fast_rows [[(93,0,201)],[(93,0,206)],[(93,0,211)],[(93,0,216)],[(93,0,220)],[(93,0,226)]] (by decide +kernel)

private theorem p94_323_cell10_193 : Rows 26 10 146 0 193 198 :=
  fast_rows [[(93,0,231)],[(93,0,236)],[(93,0,240)],[(93,0,246)],[(93,0,251)],[(93,0,256)]] (by decide +kernel)

private theorem p94_323_cell10_199 : Rows 26 10 146 0 199 204 :=
  fast_rows [[(93,0,260)],[(93,0,266)],[(93,0,271)],[(93,0,276)],[(93,1,281)],[(93,0,285)]] (by decide +kernel)

private theorem p94_323_cell10_205 : Rows 26 10 146 0 205 210 :=
  fast_rows [[(93,0,290)],[(93,0,295)],[(95,0,298)],[(100,0,303)],[(105,0,307)],[(110,0,311)]] (by decide +kernel)

private theorem p94_323_cell10_211 : Rows 26 10 146 0 211 216 :=
  fast_rows [[(115,0,316)],[(120,0,320)],[(125,0,324)],[(130,0,329)],[(135,0,334)],[(140,0,339)]] (by decide +kernel)
theorem run10 : Rows 26 10 146 0 169 216 :=
  (add_rows p94_323_cell10_169 (add_rows p94_323_cell10_175 (add_rows p94_323_cell10_181 (add_rows p94_323_cell10_187 (add_rows p94_323_cell10_193 (add_rows p94_323_cell10_199 (add_rows p94_323_cell10_205 p94_323_cell10_211)))))))

theorem angle26 {next : Bool} (hp : p.σ=5) (hc : RowCode s m L β ξ e)
    (hs : 26 ≤ s) (hu : s < 40) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) :
    920 ≤ spanGap i j ∧ (k ≤ 23 → 940 ≤ spanGap i j) := by
  have he := fromCell hn
  cases hc with
  | short h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run5 he
  | medium h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run7 he
  | long h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run10 he
  | middle h _ => omega
  | late h => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard
end
end

/- V14NewAtlasInitial26 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short


theorem outer_26 (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 26 ≤ s) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 40 ≤ s
  · exact outer_low hp hr ht (by omega) hk hn
  by_contra! hv
  have hij : j ≤ i := by omega
  have hu : j ≤ 217 := by
    have he := hn.early (by omega)
    unfold node at he
    have hx : (j:ℝ) < 218 := by linarith only [he]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have he := Gain.Second.Risk27.offset_le hn.gate hij hv
  have hh : i-j ≤ 208 := by
    have hu' := Calc.Ray.length_limit hp hr hn
    unfold lengthMilli at hu'
    split_ifs at hu' <;> omega
  have hi : i < j+225 := by omega
  have hR : Gain.Rapid.radius s j ≤ 25500 := by unfold Gain.Rapid.radius;omega
  have ha : 16500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 18825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  obtain ⟨hM,hg⟩ := Guard.angle26 hp hr hs (by omega) hl hj hk hn
  by_cases h : k ≤ 23
  · have hM' := hg h
    by_cases t113 : i-j ≤ 113
    · exact sectionWest26V0 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t151 : i-j ≤ 151
    · exact sectionEast26V1 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t191 : i-j ≤ 191
    · exact sectionEast26V2 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t202 : i-j ≤ 202
    · exact sectionEast26V3 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    exact sectionEast26V4 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
  by_cases t113 : i-j ≤ 113
  · exact sectionNorth26V0 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t151 : i-j ≤ 151
  · exact sectionNorth26V1 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t191 : i-j ≤ 191
  · exact sectionNorth26V2 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t202 : i-j ≤ 202
  · exact sectionNorth26V3 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  exact sectionNorth26V4 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn

end Tight.Short

namespace Screen
theorem firstOK_true (hg : Key true s b i j k) : firstOK i j k := by
  have hh := (Finset.mem_Ico.mp hg.2.2.2.2.2.1).2.trans_le Fee.last_le
  unfold FineGate.hi at hh
  rw [if_pos rfl] at hh
  exact (one i j k).mpr (lt_min_iff.mp hh).2

theorem narrow (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 26 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  obtain ⟨_,hj,hl,_,hk⟩ := firstOK_true hg
  exact not_lt.mpr (above hp hg hn) (Tight.Short.outer_26 hp (pack hg.2.1) hs hl hj hk hh)

def TableInitial94 (p : Parameters) : Prop :=
  ∀ (s : Fin 26) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_initial (hp : p.σ=5) : Remaining p true ↔ TableInitial94 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,narrow hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasGuard14 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard14
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (a i j : ℕ) := if spanGap i j < (if a = 22 then 900 else 920) then 27
                       else if spanGap i j < (if a = 22 then 920 else 940) then 25
                       else if a = 14 then 23 else 0

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 54, let j := 93 + u.val
                j+76 ≤ i → spanGap i j < 960 → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

def askF (a s : Nat) : Nat := BW.pick (Nat.ble (Nat.succ s) (BW.pick (Nat.beq a 22) 900 920)) 27
  (BW.pick (Nat.ble (Nat.succ s) (BW.pick (Nat.beq a 22) 920 940)) 25 (BW.pick (Nat.beq a 14) 23 0))
theorem askF_eq (a i j : ℕ) : askF a (5*i-(j+1)) = ask a i j := by
  unfold askF ask spanGap
  simp only [BW.Tab.pick_if,BW.ble_iff,Nat.succ_le_iff,Nat.beq_eq]

/-- the fast test of a row -/
def rowF (a b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.force (raw% 400+10*a) fun O => BW.both (Nat.ble (Nat.succ w) O)
  (BW.Tab.cv (fun L z n => BW.Tab.lv O w L z n) BW.Tab.aT 409 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 93+u) fun j => BW.Tab.imp (Nat.ble (raw% j+76) i) (BW.force (raw% 5*i-(j+1)) fun s => BW.Tab.imp (Nat.ble (Nat.succ s) 960) (BW.Tab.ht i j (askF a s) fs))) 0 54) ms [])
theorem rowF_ok (a b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF a b w i ms = true) : ∃ xs, Tested a b w 0 i xs := by
  unfold rowF at hh; rw [BW.Debit.fe,BW.both_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.a_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1-t.2.2.1,t.2.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃,h₄⟩ := BW.Tab.lv_ok h₁
    refine ⟨hw,h₁,h₃,?_⟩
    show t.2.2.2 ≤ Aligned.score (t.2.1-t.2.2.1+t.2.2.1) (i+b)
    rw [h₄]; exact h₂
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff] at h
    intro j h₁ h₂
    have h := h h₁ h₂
    have e := askF_eq a i j
    have h : BW.Tab.ht i j (askF a (5*i-(j+1))) _ = true := h
    rw [e] at h
    obtain ⟨t,ht,h₃,h₄⟩ := BW.Tab.ht_ok h
    exact ⟨_,List.mem_map_of_mem ht,h₃,h₄⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF a b w ) hi L lo = true) : Rows a b w h lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested a b w h i xs) (rowF_ok a b w ) L lo hh i h₁ h₂


theorem force_gap (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (_hk : k < 27)
    (ht : Rows a b w 0 169 221) (hn : Pressure p s i j k m β) :
    960 ≤ spanGap i j ∨ ask a i j ≤ k := by
  by_cases he : 960 ≤ spanGap i j
  · exact Or.inl he
  right
  have hu : i ≤ 221 := by unfold spanGap at he;omega
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hu
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hl (not_le.mp he)
  obtain ⟨hw,hz,hmass,he'⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hj' hm')
  have hh : ask a i j ≤ k := by
    by_contra! hh
    exact fine hb hM hz le_rfl (hq.trans
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hh hn
  exact hh


private theorem p94_325_cell5_169 : Rows 22 5 76 0 169 174 :=
  fast_rows [[(93,0,109)],[(93,0,112)],[(93,0,115)],[(93,0,118)],[(93,0,121)],[(93,0,124)]] (by decide +kernel)

private theorem p94_325_cell5_175 : Rows 22 5 76 0 175 180 :=
  fast_rows [[(93,0,127)],[(93,0,130)],[(93,0,133)],[(93,0,138)],[(93,0,142)],[(93,0,146)]] (by decide +kernel)

private theorem p94_325_cell5_181 : Rows 22 5 76 0 181 186 :=
  fast_rows [[(93,0,152)],[(93,0,156)],[(93,0,160)],[(93,0,165)],[(93,0,169)],[(93,0,173)]] (by decide +kernel)

private theorem p94_325_cell5_187 : Rows 22 5 76 0 187 192 :=
  fast_rows [[(93,0,177)],[(93,0,181)],[(93,0,185)],[(93,0,190)],[(93,0,195)],[(93,0,201)]] (by decide +kernel)

private theorem p94_325_cell5_193 : Rows 22 5 76 0 193 198 :=
  fast_rows [[(93,0,206)],[(93,0,211)],[(93,1,216)],[(93,1,220)],[(93,1,225)],[(93,1,230)]] (by decide +kernel)

private theorem p94_325_cell5_199 : Rows 22 5 76 0 199 204 :=
  fast_rows [[(94,2,235),(93,0,234)],[(99,2,240),(93,1,239)],[(99,2,245),(93,1,244)],[(99,2,250),(93,1,249)],[(104,2,255),(95,2,254),(93,0,252)],[(100,2,259),(120,0,260),(93,0,257)]] (by decide +kernel)

private theorem p94_325_cell5_205 : Rows 22 5 76 0 205 210 :=
  fast_rows [[(109,2,265),(105,1,264),(93,0,262)],[(110,2,270),(130,1,271),(93,0,267)],[(115,2,275),(93,0,272)],[(120,2,280),(93,0,277)],[(125,2,285),(93,0,282)],[(130,0,289),(93,0,287)]] (by decide +kernel)

private theorem p94_325_cell5_211 : Rows 22 5 76 0 211 216 :=
  fast_rows [[(135,0,294),(95,0,291)],[(100,0,296)],[(105,0,300)],[(110,0,304)],[(115,0,308)],[(120,0,312)]] (by decide +kernel)

private theorem p94_325_cell5_217 : Rows 22 5 76 0 217 221 :=
  fast_rows [[(125,0,317)],[(130,0,322)],[(135,0,327)],[(140,0,332)],[(145,0,336)]] (by decide +kernel)
theorem run5 : Rows 22 5 76 0 169 221 :=
  (add_rows p94_325_cell5_169 (add_rows p94_325_cell5_175 (add_rows p94_325_cell5_181 (add_rows p94_325_cell5_187 (add_rows p94_325_cell5_193 (add_rows p94_325_cell5_199 (add_rows p94_325_cell5_205 (add_rows p94_325_cell5_211 p94_325_cell5_217))))))))

private theorem p94_325_cell7_169 : Rows 18 7 108 0 169 174 :=
  fast_rows [[(93,0,115)],[(93,0,118)],[(93,0,121)],[(93,0,124)],[(93,0,127)],[(93,0,130)]] (by decide +kernel)

private theorem p94_325_cell7_175 : Rows 18 7 108 0 175 180 :=
  fast_rows [[(93,0,134)],[(93,0,138)],[(93,0,142)],[(93,0,147)],[(93,0,152)],[(93,0,156)]] (by decide +kernel)

private theorem p94_325_cell7_181 : Rows 18 7 108 0 181 186 :=
  fast_rows [[(93,0,161)],[(93,0,165)],[(93,0,169)],[(93,0,173)],[(93,0,177)],[(93,0,181)]] (by decide +kernel)

private theorem p94_325_cell7_187 : Rows 18 7 108 0 187 192 :=
  fast_rows [[(93,0,185)],[(93,0,190)],[(93,0,195)],[(93,0,201)],[(93,0,206)],[(93,0,211)]] (by decide +kernel)

private theorem p94_325_cell7_193 : Rows 18 7 108 0 193 198 :=
  fast_rows [[(93,0,216)],[(93,0,220)],[(93,0,225)],[(93,0,230),(113,0,231)],[(93,0,235)],[(93,1,240)]] (by decide +kernel)

private theorem p94_325_cell7_199 : Rows 18 7 108 0 199 204 :=
  fast_rows [[(93,1,245)],[(93,1,250),(117,2,251)],[(93,2,255)],[(95,2,260),(93,1,259)],[(95,2,265),(93,1,264)],[(95,2,270),(118,1,271),(93,1,269)]] (by decide +kernel)

private theorem p94_325_cell7_205 : Rows 18 7 108 0 205 210 :=
  fast_rows [[(101,2,275),(93,2,274)],[(106,3,280),(93,2,279)],[(95,2,284),(115,2,285),(93,0,282)],[(117,3,290),(106,3,289),(100,2,288),(93,0,287)],[(112,2,294),(105,2,293),(127,2,295),(93,0,291)],[(110,2,297),(127,2,298),(93,0,296)]] (by decide +kernel)

private theorem p94_325_cell7_211 : Rows 18 7 108 0 211 216 :=
  fast_rows [[(115,2,302),(135,1,303),(95,0,300)],[(120,2,306),(100,0,304)],[(125,2,310),(105,0,308)],[(130,2,315),(110,0,312)],[(135,1,320),(115,0,317)],[(140,1,324),(120,0,322)]] (by decide +kernel)

private theorem p94_325_cell7_217 : Rows 18 7 108 0 217 221 :=
  fast_rows [[(125,0,327)],[(130,0,332)],[(135,0,336)],[(140,0,341)],[(145,0,345)]] (by decide +kernel)
theorem run7 : Rows 18 7 108 0 169 221 :=
  (add_rows p94_325_cell7_169 (add_rows p94_325_cell7_175 (add_rows p94_325_cell7_181 (add_rows p94_325_cell7_187 (add_rows p94_325_cell7_193 (add_rows p94_325_cell7_199 (add_rows p94_325_cell7_205 (add_rows p94_325_cell7_211 p94_325_cell7_217))))))))

private theorem p94_325_cell10_169 : Rows 14 10 146 0 169 174 :=
  fast_rows [[(93,0,124)],[(93,0,128)],[(93,0,131)],[(93,0,134)],[(93,0,138)],[(93,0,143)]] (by decide +kernel)

private theorem p94_325_cell10_175 : Rows 14 10 146 0 175 180 :=
  fast_rows [[(93,0,147)],[(93,0,152)],[(93,0,157)],[(93,0,161)],[(93,0,165)],[(93,0,169)]] (by decide +kernel)

private theorem p94_325_cell10_181 : Rows 14 10 146 0 181 186 :=
  fast_rows [[(93,0,173)],[(93,0,177)],[(93,0,181)],[(93,0,185)],[(93,0,190)],[(93,0,195)]] (by decide +kernel)

private theorem p94_325_cell10_187 : Rows 14 10 146 0 187 192 :=
  fast_rows [[(93,0,201)],[(93,0,206)],[(93,0,211)],[(93,0,216)],[(93,0,220)],[(93,2,226)]] (by decide +kernel)

private theorem p94_325_cell10_193 : Rows 14 10 146 0 193 198 :=
  fast_rows [[(93,2,231)],[(93,2,236)],[(93,0,240)],[(93,0,245),(113,3,246)],[(99,3,251),(93,0,250)],[(93,0,255),(114,2,256)]] (by decide +kernel)

private theorem p94_325_cell10_199 : Rows 14 10 146 0 199 204 :=
  fast_rows [[(93,1,260)],[(93,1,265),(115,3,266)],[(99,3,271),(93,1,270)],[(93,2,275),(115,3,276)],[(93,3,280),(125,3,281)],[(99,3,285),(93,1,284)]] (by decide +kernel)

private theorem p94_325_cell10_205 : Rows 14 10 146 0 205 210 :=
  fast_rows [[(104,3,290),(93,3,289)],[(110,3,295),(99,3,294),(93,2,293)],[(110,3,298),(93,3,297)],[(99,3,302),(120,2,303),(93,3,301)],[(104,3,306),(93,3,305),(125,3,307)],[(110,3,310),(93,3,309),(130,2,311)]] (by decide +kernel)

private theorem p94_325_cell10_211 : Rows 14 10 146 0 211 216 :=
  fast_rows [[(115,3,315),(99,3,314),(95,3,313),(135,2,316)],[(115,3,320),(100,3,318),(110,3,319)],[(105,3,323),(126,3,325),(120,2,324)],[(110,3,328),(129,3,329)],[(115,3,333),(135,3,334)],[(121,3,338),(120,2,337),(140,3,339)]] (by decide +kernel)

private theorem p94_325_cell10_217 : Rows 14 10 146 0 217 221 :=
  fast_rows [[(132,3,343),(125,3,342)],[(130,3,346),(142,3,347)],[(135,3,350)],[(140,3,353)],[(145,3,356)]] (by decide +kernel)
theorem run10 : Rows 14 10 146 0 169 221 :=
  (add_rows p94_325_cell10_169 (add_rows p94_325_cell10_175 (add_rows p94_325_cell10_181 (add_rows p94_325_cell10_187 (add_rows p94_325_cell10_193 (add_rows p94_325_cell10_199 (add_rows p94_325_cell10_205 (add_rows p94_325_cell10_211 p94_325_cell10_217))))))))

def Tier (s : ℕ) (m : ℝ) : Prop :=
  22 ≤ s ∨ 18 ≤ s ∧ 2.7 ≤ m ∨ 14 ≤ s ∧ 3.65 ≤ m

theorem angle14 {next : Bool} (hp : p.σ=5) (hc : RowCode s m L β ξ e)
    (hs : Tier s m) (hu : s < 26) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) :
    14 ≤ s ∧ 900 ≤ spanGap i j ∧ (k ≤ 24 → 920 ≤ spanGap i j) ∧
      (s < 22 → 920 ≤ spanGap i j ∧ (k ≤ 24 → 940 ≤ spanGap i j)) ∧
      (s < 18 → k ≤ 22 → 960 ≤ spanGap i j) := by
  have he := fromCell hn
  unfold Tier at hs
  cases hc with
  | short h =>
    have hs' : 22 ≤ s := by
      rcases hs with h|h|h <;> first | omega | norm_num at h
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run5 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega
  | medium h =>
    have hs' : 18 ≤ s := by
      rcases hs with h|h|h <;> first | omega | norm_num at h
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run7 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega
  | long h =>
    have hs' : 14 ≤ s := by
      rcases hs with h|h|h <;> omega
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run10 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega

  | middle h _ => omega
  | late h => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard14
end
end

/- V14NewAtlasEntryGrid5 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private theorem p94_326_block5_101 : Rows 25 5 76 0 101 105 :=
  fast_rows [[(66,1,0),(124,2,1)],[(66,1,2),(136,2,3)],[(66,1,4)],[(66,1,6)],[(66,1,7)]] (by decide +kernel)

private theorem p94_326_block5_106 : Rows 25 5 76 0 106 110 :=
  fast_rows [[(66,1,8)],[(66,1,9)],[(66,1,10)],[(66,1,11)],[(66,1,12)]] (by decide +kernel)

private theorem p94_326_block5_111 : Rows 25 5 76 0 111 115 :=
  fast_rows [[(66,1,13)],[(66,1,14)],[(66,1,15)],[(66,1,16)],[(66,1,17)]] (by decide +kernel)

private theorem p94_326_block5_116 : Rows 25 5 76 0 116 120 :=
  fast_rows [[(66,1,18)],[(66,1,19)],[(66,1,20)],[(66,1,21)],[(66,1,22)]] (by decide +kernel)

private theorem p94_326_block5_121 : Rows 25 5 76 0 121 125 :=
  fast_rows [[(66,1,23)],[(66,1,24)],[(66,1,25)],[(66,1,26)],[(66,1,27)]] (by decide +kernel)

private theorem p94_326_block5_126 : Rows 25 5 76 0 126 130 :=
  fast_rows [[(66,1,28)],[(66,1,29)],[(66,1,30)],[(66,1,31)],[(66,1,32)]] (by decide +kernel)

private theorem p94_326_block5_131 : Rows 25 5 76 0 131 135 :=
  fast_rows [[(66,1,33)],[(66,1,34)],[(66,1,35)],[(66,0,36)],[(66,0,38)]] (by decide +kernel)

private theorem p94_326_block5_136 : Rows 25 5 76 0 136 140 :=
  fast_rows [[(66,0,40)],[(66,0,42)],[(66,0,44)],[(66,0,46)],[(66,0,48)]] (by decide +kernel)

private theorem p94_326_block5_141 : Rows 25 5 76 0 141 145 :=
  fast_rows [[(66,0,50)],[(66,0,52)],[(66,0,54)],[(66,0,56)],[(66,0,58)]] (by decide +kernel)

private theorem p94_326_block5_146 : Rows 25 5 76 0 146 150 :=
  fast_rows [[(66,0,60)],[(66,0,62)],[(66,0,64)],[(66,0,66)],[(66,0,68)]] (by decide +kernel)

private theorem p94_326_block5_151 : Rows 25 5 76 0 151 155 :=
  fast_rows [[(66,0,70)],[(66,0,72)],[(66,0,74),(140,0,75)],[(66,0,76),(138,0,77)],[(66,0,78),(134,0,79)]] (by decide +kernel)

private theorem p94_326_block5_156 : Rows 25 5 76 0 156 160 :=
  fast_rows [[(66,0,80),(131,0,81)],[(77,2,83),(66,0,82)],[(77,2,85),(66,0,84)],[(67,1,87),(66,0,86)],[(66,1,89)]] (by decide +kernel)

private theorem p94_326_block5_161 : Rows 25 5 76 0 161 165 :=
  fast_rows [[(66,0,91)],[(66,0,93)],[(66,0,95)],[(66,0,97)],[(66,0,99)]] (by decide +kernel)

private theorem p94_326_block5_166 : Rows 25 5 76 0 166 170 :=
  fast_rows [[(66,0,101)],[(66,0,103)],[(66,0,106)],[(66,0,109)],[(66,0,112)]] (by decide +kernel)

private theorem p94_326_block5_171 : Rows 25 5 76 0 171 175 :=
  fast_rows [[(66,0,115)],[(66,0,118),(138,0,119)],[(66,0,121),(131,0,122)],[(72,2,125),(66,0,123)],[(66,1,128)]] (by decide +kernel)

private theorem p94_326_block5_176 : Rows 25 5 76 0 176 180 :=
  fast_rows [[(66,0,131)],[(66,0,134)],[(72,2,139),(66,0,136)],[(66,1,143)],[(66,0,147)]] (by decide +kernel)

private theorem p94_326_block5_181 : Rows 25 5 76 0 181 185 :=
  fast_rows [[(72,2,153),(66,0,149)],[(67,1,157)],[(68,0,161)],[(68,0,165),(131,0,166)],[(69,0,169)]] (by decide +kernel)

private theorem p94_326_block5_186 : Rows 25 5 76 0 186 190 :=
  fast_rows [[(69,0,173),(139,0,174)],[(70,1,177)],[(72,2,181),(71,0,179)],[(72,2,185),(71,0,182)],[(72,2,190)]] (by decide +kernel)

private theorem p94_326_block5_191 : Rows 25 5 76 0 191 195 :=
  fast_rows [[(73,1,195)],[(77,2,201),(73,0,197)],[(77,2,206),(74,0,203)],[(77,2,211),(140,0,212),(74,0,208)],[(82,2,216),(75,0,213)]] (by decide +kernel)

private theorem p94_326_block5_196 : Rows 25 5 76 0 196 200 :=
  fast_rows [[(82,2,220),(76,0,218),(143,0,221)],[(82,2,225),(133,0,226),(76,0,222)],[(123,0,231),(77,0,227)],[(124,0,236),(78,0,232)],[(92,2,240),(78,0,237)]] (by decide +kernel)

private theorem p94_326_block5_201 : Rows 25 5 76 0 201 205 :=
  fast_rows [[(127,2,246),(79,0,242),(126,0,245)],[(127,0,251),(79,0,247)],[(128,2,256),(80,0,252)],[(129,0,260),(81,0,257)],[(81,0,262),(132,2,266),(130,0,265)]] (by decide +kernel)

private theorem p94_326_block5_206 : Rows 25 5 76 0 206 210 :=
  fast_rows [[(131,0,271),(82,0,267)],[(132,2,276),(82,0,272)],[(133,0,280),(83,0,277)],[(134,0,285),(84,0,282)],[(84,0,287),(135,0,290)]] (by decide +kernel)

private theorem p94_326_block5_211 : Rows 25 5 76 0 211 215 :=
  fast_rows [[(85,0,291),(136,0,295)],[(85,0,296),(137,0,298)],[(86,0,300),(138,1,303)],[(87,0,304),(139,2,307)],[(87,0,308),(140,2,311)]] (by decide +kernel)

private theorem p94_326_block5_216 : Rows 25 5 76 0 216 220 :=
  fast_rows [[(88,0,312),(141,2,316)],[(88,0,317),(142,2,321)],[(89,0,322),(143,2,325)],[(90,0,327)],[(90,0,332)]] (by decide +kernel)

private theorem p94_326_block5_221 : Rows 25 5 76 0 221 224 :=
  fast_rows [[(91,0,336)],[(91,0,341)],[(92,0,345)],[(92,0,349)]] (by decide +kernel)
theorem cover5 : Rows 25 5 76 0 101 224 :=
  (add_rows p94_326_block5_101 (add_rows p94_326_block5_106 (add_rows p94_326_block5_111 (add_rows p94_326_block5_116 (add_rows p94_326_block5_121 (add_rows p94_326_block5_126 (add_rows p94_326_block5_131 (add_rows p94_326_block5_136 (add_rows p94_326_block5_141 (add_rows p94_326_block5_146 (add_rows p94_326_block5_151 (add_rows p94_326_block5_156 (add_rows p94_326_block5_161 (add_rows p94_326_block5_166 (add_rows p94_326_block5_171 (add_rows p94_326_block5_176 (add_rows p94_326_block5_181 (add_rows p94_326_block5_186 (add_rows p94_326_block5_191 (add_rows p94_326_block5_196 (add_rows p94_326_block5_201 (add_rows p94_326_block5_206 (add_rows p94_326_block5_211 (add_rows p94_326_block5_216 p94_326_block5_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasEntryGrid7 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private theorem p94_327_block7_101 : Rows 19 7 108 0 101 105 :=
  fast_rows [[(66,0,4),(134,2,5)],[(66,0,6)],[(66,0,7)],[(66,0,8)],[(66,0,9)]] (by decide +kernel)

private theorem p94_327_block7_106 : Rows 19 7 108 0 106 110 :=
  fast_rows [[(66,0,10)],[(66,0,11)],[(66,0,12)],[(66,0,13)],[(66,0,14)]] (by decide +kernel)

private theorem p94_327_block7_111 : Rows 19 7 108 0 111 115 :=
  fast_rows [[(66,0,15)],[(66,0,16)],[(66,0,17)],[(66,0,18)],[(66,0,19)]] (by decide +kernel)

private theorem p94_327_block7_116 : Rows 19 7 108 0 116 120 :=
  fast_rows [[(66,0,20)],[(66,0,21)],[(66,0,22)],[(66,0,23)],[(66,0,24)]] (by decide +kernel)

private theorem p94_327_block7_121 : Rows 19 7 108 0 121 125 :=
  fast_rows [[(66,0,25)],[(66,0,26)],[(66,0,27)],[(66,0,28)],[(66,0,29)]] (by decide +kernel)

private theorem p94_327_block7_126 : Rows 19 7 108 0 126 130 :=
  fast_rows [[(66,0,30)],[(66,0,31)],[(66,0,32)],[(66,0,33)],[(66,0,34)]] (by decide +kernel)

private theorem p94_327_block7_131 : Rows 19 7 108 0 131 135 :=
  fast_rows [[(66,0,35)],[(66,0,36)],[(66,0,38)],[(66,0,40)],[(66,0,42)]] (by decide +kernel)

private theorem p94_327_block7_136 : Rows 19 7 108 0 136 140 :=
  fast_rows [[(66,0,44)],[(66,0,46)],[(66,0,48)],[(66,0,50)],[(66,0,52)]] (by decide +kernel)

private theorem p94_327_block7_141 : Rows 19 7 108 0 141 145 :=
  fast_rows [[(66,0,54)],[(66,0,56)],[(66,0,58)],[(66,0,60)],[(66,0,62)]] (by decide +kernel)

private theorem p94_327_block7_146 : Rows 19 7 108 0 146 150 :=
  fast_rows [[(66,0,64),(143,2,65)],[(66,0,66),(140,3,67)],[(66,0,68),(138,2,69)],[(66,0,70),(136,3,71)],[(66,0,72),(134,0,73)]] (by decide +kernel)

private theorem p94_327_block7_151 : Rows 19 7 108 0 151 155 :=
  fast_rows [[(66,0,74),(130,0,75)],[(66,0,76),(128,0,77)],[(82,2,79),(66,0,78)],[(71,2,81),(66,0,80)],[(66,2,83)]] (by decide +kernel)

private theorem p94_327_block7_156 : Rows 19 7 108 0 156 160 :=
  fast_rows [[(66,2,85)],[(66,0,87)],[(66,0,89)],[(66,0,91)],[(66,0,93)]] (by decide +kernel)

private theorem p94_327_block7_161 : Rows 19 7 108 0 161 165 :=
  fast_rows [[(66,0,95)],[(66,0,97)],[(66,0,99)],[(66,0,101)],[(66,0,103)]] (by decide +kernel)

private theorem p94_327_block7_166 : Rows 19 7 108 0 166 170 :=
  fast_rows [[(66,0,106)],[(66,0,109)],[(66,0,112),(139,0,113)],[(66,0,115),(134,0,116)],[(66,0,118),(128,0,119)]] (by decide +kernel)

private theorem p94_327_block7_171 : Rows 19 7 108 0 171 175 :=
  fast_rows [[(71,2,122),(66,0,120)],[(66,1,125)],[(66,0,128)],[(66,0,131)],[(66,0,134)]] (by decide +kernel)

private theorem p94_327_block7_176 : Rows 19 7 108 0 176 180 :=
  fast_rows [[(66,1,139)],[(66,0,143)],[(66,0,147)],[(66,1,153)],[(66,0,157)]] (by decide +kernel)

private theorem p94_327_block7_181 : Rows 19 7 108 0 181 185 :=
  fast_rows [[(66,0,161)],[(71,2,166),(67,0,163)],[(68,0,169),(137,0,170)],[(76,2,174),(68,0,171)],[(69,0,177)]] (by decide +kernel)

private theorem p94_327_block7_186 : Rows 19 7 108 0 186 190 :=
  fast_rows [[(69,0,181)],[(70,0,185)],[(71,0,190),(143,0,191)],[(71,0,195),(134,0,196)],[(72,1,201)]] (by decide +kernel)

private theorem p94_327_block7_191 : Rows 19 7 108 0 191 195 :=
  fast_rows [[(73,1,206),(139,0,207)],[(82,2,212),(73,0,208)],[(74,1,216),(143,0,217)],[(82,2,221),(74,0,218)],[(120,0,226),(75,0,223)]] (by decide +kernel)

private theorem p94_327_block7_196 : Rows 19 7 108 0 196 200 :=
  fast_rows [[(121,0,231),(76,0,228)],[(122,0,236),(76,0,233)],[(82,2,240),(77,0,237),(139,2,241)],[(124,2,246),(78,0,243)],[(125,0,251),(78,0,248)]] (by decide +kernel)

private theorem p94_327_block7_201 : Rows 19 7 108 0 201 205 :=
  fast_rows [[(126,1,256),(79,0,252)],[(79,0,258),(127,0,260),(141,3,261)],[(128,2,266),(80,0,262)],[(129,0,271),(81,0,268)],[(130,2,276),(81,0,272)]] (by decide +kernel)

private theorem p94_327_block7_206 : Rows 19 7 108 0 206 210 :=
  fast_rows [[(131,3,281),(82,0,277)],[(132,0,285),(82,0,282)],[(133,0,290),(83,0,287)],[(134,0,295),(84,0,291)],[(84,0,296),(135,0,298)]] (by decide +kernel)

private theorem p94_327_block7_211 : Rows 19 7 108 0 211 215 :=
  fast_rows [[(85,0,300),(136,1,303)],[(85,0,304),(137,1,307)],[(86,0,308),(138,1,311)],[(87,0,312),(139,2,316)],[(87,0,317),(140,2,321)]] (by decide +kernel)

private theorem p94_327_block7_216 : Rows 19 7 108 0 216 220 :=
  fast_rows [[(88,0,322),(141,2,325)],[(88,0,327),(142,3,330)],[(89,0,332),(143,2,334)],[(90,0,336)],[(90,0,341)]] (by decide +kernel)

private theorem p94_327_block7_221 : Rows 19 7 108 0 221 224 :=
  fast_rows [[(91,0,345)],[(91,0,349)],[(92,0,351)],[(92,0,354)]] (by decide +kernel)
theorem cover7 : Rows 19 7 108 0 101 224 :=
  (add_rows p94_327_block7_101 (add_rows p94_327_block7_106 (add_rows p94_327_block7_111 (add_rows p94_327_block7_116 (add_rows p94_327_block7_121 (add_rows p94_327_block7_126 (add_rows p94_327_block7_131 (add_rows p94_327_block7_136 (add_rows p94_327_block7_141 (add_rows p94_327_block7_146 (add_rows p94_327_block7_151 (add_rows p94_327_block7_156 (add_rows p94_327_block7_161 (add_rows p94_327_block7_166 (add_rows p94_327_block7_171 (add_rows p94_327_block7_176 (add_rows p94_327_block7_181 (add_rows p94_327_block7_186 (add_rows p94_327_block7_191 (add_rows p94_327_block7_196 (add_rows p94_327_block7_201 (add_rows p94_327_block7_206 (add_rows p94_327_block7_211 (add_rows p94_327_block7_216 p94_327_block7_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end
