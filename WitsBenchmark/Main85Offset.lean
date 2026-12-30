/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.BoxConclusions
public import Wits.Bridge
public import Wits.RemoteIrregular
public import Wits.SharpContact
public import Wits.V13FiniteLog
import WitsBenchmark.V14Names
public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.P94Bare
public import WitsBenchmark.V14CP98SlabSound
public import Wits.BoxConclusions
public import Wits.Bridge
public import Wits.RemoteIrregular
public import Wits.SharpContact
public import Wits.V13FiniteLog





/- Source module: Main106Physical_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000
variable {S h : ℝ → ℝ} {x y z p g : ℝ} {i m j : ℕ}

/-- Work with the actual signed switch, reflecting the source coordinate
only. The mean gap is unchanged when a branch pair is reflected. -/
def Tracks106 (p g : ℝ) (i m j : ℕ) : Prop :=
  |p| ∈ Icc ((5*(i:ℝ)+m)/400) ((5*(i:ℝ)+m+1)/400) ∧
  g ∈ Icc ((2100+(j:ℝ))/500) ((2101+(j:ℝ))/500)

/-- Both inequalities in the physical mean gap are strict. The conclusion
holds for every covering cell, including alternative keys at boundaries. -/
theorem gap_keys106 (hg : g ∈ Ioo (5.932:ℝ) 7.565) (w : Tracks106 p g i m j) :
    866 ≤ j ∧ j ≤ 1682 := by
  constructor
  · by_contra! e
    have h : (j:ℝ) ≤ 865 := by exact_mod_cast (show j ≤ 865 by omega)
    linarith only [h,hg.1,w.2.2]
  by_contra! e
  have h : (1683:ℝ) ≤ j := by exact_mod_cast (show 1683 ≤ j by omega)
  linarith only [h,hg.2,w.2.1]

theorem choose_key106 (hp : |p| ≤ 6.15) (hg : g ∈ Ioo (5.932:ℝ) 7.565) :
    ∃ i m j : ℕ, i < 492 ∧ m < 5 ∧ Tracks106 p g i m j := by
  let u := 400*|p|
  let d := 500*g-2100
  let b := min ⌊u⌋₊ 2459
  have ub : b ≤ 2459 := min_le_right _ _
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : 0 ≤ d := by unfold d; linarith only [hg.1]
  have lo : (b:ℝ) ≤ u := le_trans
    (Nat.cast_le.mpr (min_le_left ⌊u⌋₊ 2459)) (Nat.floor_le hu)
  have hi : u ≤ (b:ℝ)+1 := by
    unfold b
    rcases le_total ⌊u⌋₊ 2459 with e|e
    · rw [min_eq_left e]
      exact (Nat.lt_floor_add_one u).le
    rw [min_eq_right e]
    unfold u
    norm_num
    linarith only [hp]
  have eq : 5*((b/5:ℕ):ℝ)+((b%5:ℕ):ℝ) = (b:ℝ) := by
    exact_mod_cast Nat.div_add_mod b 5
  have a := Nat.floor_le hd
  have c := Nat.lt_floor_add_one d
  unfold u at lo hi
  unfold d at a c
  refine ⟨b/5,b%5,⌊d⌋₊,by omega,by omega,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [eq,lo]
  · linarith only [eq,hi]
  · change (2100+(⌊500*g-2100⌋₊:ℝ))/500 ≤ g
    linarith only [a]
  change g ≤ (2101+(⌊500*g-2100⌋₊:ℝ))/500
  linarith only [c]



end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main85Offset -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

/-- A one-sided price comparison. Only the upper slope bound is needed. -/
theorem price_offset {L D : ℝ} (hl : 6.193 < L+D) (hr : L+D < 7.222)
    (hd : 0 ≤ D) (hp : 0.958*L^2-D^2 < 4) : L-D < 0.728 := by
  by_contra! h
  have t := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 0.979*(L+D)-0.0105*(L-D+0.728) by
      linarith only [hd,hl])
  nlinarith only [t,hp,hl,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)]

theorem junction_offset (ht : T ∈ p.canonical) (hj : Junction (R (p.fit T)) a b y)
    (hl : Regular (R (p.fit T)) a x y) (hr : Regular (R (p.fit T)) b y z)
    (hx : x ≤ a) (hz : b ≤ z) : |y-(a+b)/2| < 0.364 := by
  have hL := (packet_bill ht hj.pair.1 (left_mem_Icc.mpr hj.cut.1)
    (right_mem_Icc.mpr hj.cut.1) (fun u hu =>
      ⟨hj.lower u hu,(hl u ⟨hx.trans hu.1,hu.2⟩).2.1,(hl u ⟨hx.trans hu.1,hu.2⟩).2.2.1⟩)).2
  have hR := (packet_bill ht hj.pair.2.1 (right_mem_Icc.mpr hj.cut.2)
    (left_mem_Icc.mpr hj.cut.2) (fun u hu =>
      ⟨hj.higher u hu,(hr u ⟨hu.1,hu.2.trans hz⟩).2.1,(hr u ⟨hu.1,hu.2.trans hz⟩).2.2.1⟩)).2
  have l := hL.trans ((hj.lower y ⟨hj.cut.1,le_rfl⟩).1 b)
  have r := hR.trans ((hj.higher y ⟨le_rfl,hj.cut.2⟩).1 a)
  unfold row at l r
  obtain ⟨ha,hb,hs,hu⟩ := hj.close
  refine abs_lt.mpr ⟨?_,?_⟩
  · have e := price_offset (L:=b-y) (D:=y-a) (by linarith only [hs])
      (by linarith only [hu]) (sub_nonneg.mpr hj.cut.1) (by linarith only [r,ha])
    linarith only [e]
  have e := price_offset (L:=y-a) (D:=b-y) (by linarith only [hs])
    (by linarith only [hu]) (sub_nonneg.mpr hj.cut.2) (by linarith only [l,hb])
  linarith only [e]

end Wits.Gaussian.V14.Staircase.Central77
end
end
