/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81ArcInputs

public import WitsBenchmark.CP80ArcBridge
public import Lean.Elab.Command
public import Wits.Bridge
public import Wits.RemoteIrregular


public import WitsBenchmark.BpPure
public import WitsBenchmark.W19BridgeSum
public import WitsBenchmark.CP85TallyBase
public import WitsBenchmark.CP75Rapid
public import WitsBenchmark.P94Cover
public import WitsBenchmark.CP95AtlasBooks
public import WitsBenchmark.P94LinkPeak
public import WitsBenchmark.CP91CutFilter
public import WitsBenchmark.RWReserve
public import WitsBenchmark.BWCP87Proof
public import WitsBenchmark.V14NewRapidRowsLowerSchedule_T
public import WitsBenchmark.V14CP82General
public import WitsBenchmark.V14CP79Lift
public import WitsBenchmark.V14CP89Proof
public import WitsBenchmark.V14CP94Depot040
public import WitsBenchmark.RW34
public import WitsBenchmark.EQq
public import WitsBenchmark.BpRunB

/- Source module: CP86Measured_T -/
@[expose] public section

/-! The endpoint tests and the actual displacement rows on one checked graph. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Exact
open Parameters Reference V13.FixedPath Link Remote Outer.Debit
open Moving Moving.Trial Reference.Rule.Block.Half
open Outer.Arc.Endpoint.Right Phase
set_option maxHeartbeats 24000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3000


theorem twelve_of_boards
    {rows cost : List RayRow} {v : EndTargets} {a : ℤ} {d H K : ℕ}
    (hi : checkedList7 rows (headRow a :: exactBoard true v)) (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hr : receiverCheck7 d = (H,K,true))
    (hi' : checkedList7 cost (exactBoard false v))
    (hc' : ∀ p ∈ cost, passes7 attenuation.toNat H K p)
    (hp : 166922310095540764809621*d430 ≤ 10^24*billedSum v false)
    (hv : 2600002*d430 ≤ 10^22*billedSum v true ∧ 10^22*billedSum v true ≤ 2601998*d430) :
    1.17127e-16 < arcCost phase-benchmark ∧
      ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16 := by
  rw [←exact_board_eq] at hi hi'
  obtain ⟨f,hf,hex⟩ := restored_estimator hi hs hc hr hi' hc'
  have h₁ : 0.166922310095540764809621 ≤ val430 (billedSum v false) := by
    have h := (Int.cast_le (R:=ℝ)).mpr hp
    rw [val430,le_div_iff₀ d430_pos]
    push_cast at h
    linarith only [h]
  have h₂ : val430 (billedSum v true) ∈ Icc (2.600002e-16:ℝ) 2.601998e-16 := by
    have hl := (Int.cast_le (R:=ℝ)).mpr hv.1
    have hu := (Int.cast_le (R:=ℝ)).mpr hv.2
    rw [mem_Icc,val430,le_div_iff₀ d430_pos,div_le_iff₀ d430_pos]
    push_cast at hl hu
    constructor <;> linarith only [hl,hu]
  have hd := arc_regular (θ:=phase) (by norm_num [phase])
  have hp' : 0.166922310095540764809620 ≤ endRational f false := by
    linarith only [h₁,(abs_le.mp (billed_sum_error hex false)).2]
  have hv' : endRational f true ∈ Icc (2.600001e-16:ℝ) 2.601999e-16 :=
    ⟨by linarith only [h₂.1,(abs_le.mp (billed_sum_error hex true)).2],
      by linarith only [h₂.2,(abs_le.mp (billed_sum_error hex true)).1]⟩
  have hn := end12_strict hd (mesh_distance false ((rational_error hf false).trans (by norm_num)))
    (mesh_distance true ((rational_error hf true).trans (by norm_num))) hp' hv'
  exact ⟨hn.1,_,hd.hasDerivAt,hn.2⟩

open Phase.Twin.Finish in
theorem actual_twelve :
    1.17127e-16 < arcCost phase-benchmark ∧
      ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16 := by
  have hp := Phase.Twin.Finish.ledger
  rw [cooling_ok] at hp
  exact twelve_of_boards rows_checked rows_size hp.1 accepted back_checked hp.2 price_ok slope_ok


open Inward Inward.Reach Inward.Reach.Joint Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving.Zone






end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Exact
end
end

/- Source module: A61Pin -/
@[expose] public section

/-! The cost and the slope of the arc family at the phase itself, a premise of the price of E.18. The panels do not give it (the numbers are of
size 1e-16). They come from the exact rows CP81 (`actual_twelve`). -/
namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Reference (benchmark)
theorem arc_pin : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16 :=
  InnerPaper.Near.TrialGrid.Exact.actual_twelve
end Wits.Gaussian.V14.Split
end
