/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeCoreLong
public import WitsBenchmark.V14BridgeCoreEnter
public import WitsBenchmark.V14BridgeConcrete61

public import WitsBenchmark.V13EndPathACTrunc_M


public import WitsBenchmark.V13EndPathABCertificates
public import WitsBenchmark.V13EndPathADDerivative



public import WitsBenchmark.RWBpX

public import WitsBenchmark.RWBpS
public import WitsBenchmark.BpO5D_M
public import WitsBenchmark.BpFamS

public import WitsBenchmark.BpPhase
public import WitsBenchmark.CP48Integrated_T

public import WitsBenchmark.BpS6
public import WitsBenchmark.BpS5
public import WitsBenchmark.BpS4
public import WitsBenchmark.BpS3
public import WitsBenchmark.BpS2
public import WitsBenchmark.BpS1

/- Source module: V14BridgeCoreCentral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Link Remote Allocation
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
variable {θ a d : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

/-- Quadratic growth for the actual restricted objective, in the exact
    coordinates used to prove the action bounds. -/
theorem sharp_from_cells (ht : T ∈ classical.canonical) (b : Box θ v) (h : InCells T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d)
    (hd : phaseResiduals θ) (hi' : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T := by
  have hp := permit_from_cells b h hl hr
  have hx := inner_sharp b.small b.smallV b.first b.pin b.last ht.1.sig hp hd hi' hs he
  rw [central_identity,final_identity,cost_agree ht b,←v_agree,w_agree ht b hp] at hx
  rw [b.interior_eq,same_pin]
  exact hx

theorem sharp_of_cells (ht : T ∈ classical.canonical) (b : Box θ v) (h : Internal T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d)
    (hd : phaseResiduals θ) (hi' : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T := by
  refine sharp_from_cells ht b ?_ hl hr hd hi' hs he
  intro j hj y hy
  obtain ⟨hf,hc⟩ := branch_limit ht b h hj hy
  exact ⟨hf,hc.trans (by norm_num)⟩

theorem first_radius (ht : T ∈ classical.canonical)
    (hd : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hc : Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T) :
    benchmark-classical.optimum < 4.32139833e-23 ∧
    |θ-Arc.pinned| < 2.034e-8 ∧ radius T θ v ≤ 4.276e-11 := by
  have he := sub_nonneg.mpr ((discard ht.1 TwoPass.mass_D measurableSet_Icc).trans_eq ht.2.1)
  have hu := (sub_pos.mp eq_6_4_left).le
  have hh := TwoPass.ellipsoid hc hd he
  have ha : benchmark-classical.optimum +
      1.045e-7*(|θ-Arc.pinned|-2e-21/(2*1.045e-7))^2 < 4.32139833e-23 := by
    refine lt_of_le_of_lt ?_ (hh.trans_le (by rw [sub_zero]))
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ha,?_,
    TwoPass.radius hu hc hd he (by norm_num) (by norm_num)⟩
  by_contra! hbad
  linarith only [ha,hu,hbad,sq_nonneg (|θ-Arc.pinned|-2.034e-8)]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V13EndPathACDiscrete -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem g_disk (i : Fin 13) (j : Fin 48) : PhaseDisk (fun t => meshG t i j) := by
  exact disk_rescale (G:=fun z => cRow true true i z (ruleNode j))
    (fun _ hz => cRow_diff (phase_regular hz true) _ _ _)
    (fun _ hz => (cRow_bound hz (nodes_checked j).2.le _ _ _).le.trans (by norm_num))
    fun θ ht => by simp only [cRow_meshG ht,Complex.ofReal_re]

theorem jump_disk (k : Fin 12) : PhaseDisk (fun t => costJump true t k) := by
  exact disk_rescale (G:=cJump true k)
    (fun _ hz => cJump_diff (phase_regular hz true) k)
    (fun _ hz => (cJump_bound hz _ _).le.trans (by norm_num))
    fun θ ht => by rw [cJump_agree ht,Complex.ofReal_re]

theorem residuals_of_test (ht : |θ-pinned| ≤ 0.000000035) (hs : residualTest) :
    phaseResiduals θ :=
  residuals_from_samples ht g_disk jump_disk hs.1 hs.2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADConsequences -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_force_polynomial (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (deriv phaseCost) θ*0.000000035-dpoly7 force7 (unscale θ)| < 1/10^16 := by
  have he := (phase_tail_full ht).2
  have hp := force_slope truncForce_disk (fun _ h => (truncForce_error h).trans (by norm_num))
    (sweep_back ht).1
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add he hp).trans_lt (by norm_num))

theorem phase_of_test (hs : forceTest) :
    phaseCurvature ∧ |deriv phaseCost pinned| ≤ 2e-21 := by
  refine curvature_from_samples truncForce_disk (fun _ h => (truncForce_error h).trans
    (by norm_num)) ?_ (phase_first_variation (by norm_num)).deriv hs
  intro s ht
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  exact ⟨(phase_first_variation hh).differentiableAt,(phase_second_variation hh).differentiableAt,
    (phase_tail_full ht).2⟩

theorem nominal_E24_tests (hf : forceTest) (hr : residualTest)
    (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv phaseCost pinned| ≤ 5/10^18 ∧
    2/10^7 ≤ deriv (deriv phaseCost) θ ∧ phaseResiduals θ := by
  obtain ⟨hs,he⟩ := phase_of_test hf
  exact ⟨he.trans (by norm_num),le_trans (by norm_num) (hs θ ht).2.2,residuals_of_test ht hr⟩

theorem E25_remaining {T : ℝ → ℝ} {L : Fin 13 → ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)
    (hm : Measurable T) (ha : permitted θ v T L) (hi : allInclusions θ v)
    (hf : forceTest) (hr : residualTest) :
    phaseCost pinned-2.782e-27 ≤ finalCost θ v T := by
  obtain ⟨hs,he⟩ := phase_of_test hf
  exact conditional_E25 ht hv h₀ h₇ h₁ hm ha (residuals_of_test ht hr) hi hs he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: BpS0 -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace Bp.S0
open Wits.Gaussian.V14.Phase
theorem v1 : VL (value7 0) Ve Vc := V.vl_ok (Wits.Gaussian.V14.Phase.ct (ax7 0) den7) den7 1 (fun _ => (mul_one _).symm) (by decide +kernel)
theorem c1 : CChk scale7 Ve Vc Cs cs := by decide +kernel
theorem k1 : KShape ks := by decide +kernel
theorem s1 : Shape 50 gs es := by decide +kernel
theorem ok : check table zs50 qs48 Cs cs ks gs es = true := F.fastS_ok c1.1 k1 (by decide +kernel)
theorem got : Got (τ7 0) qs48 zs50 cs zr gs es := Bp.S.got v1 c1 k1 s1 ok
theorem r1 : VL (speed7 0) Re Rc := V.vl_ok (Wits.Gaussian.V14.Phase.cd (ax7 0) den7) den7 250 (fun _ => rfl) (by decide +kernel)
theorem f1 : FChk scale7 Ve Vc Re Rc cs gs es F := W.testQ_ok scale7 Ve Vc Re Rc cs gs (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem frc : |Wits.Gaussian.V13.FixedPath.val430 (Wits.Gaussian.V13.FixedPath.force430 (τ7 0))-(F:ℝ)/2^100| ≤ 2.5e-23 := Bp.S.frc got v1 r1 f1
end Bp.S0
end
end

/- Source module: BpChain -/
@[expose] public section

/-! The theorems between the phase tests and Theorem 6.1, restated with the two tests at the pin instead of the exact rows. Generated by genchain.py. -/
namespace Bp.S
open Wits.Gaussian.V13.FixedPath
/-- what the later proof uses of the seven phases -/
def PhaseFacts : Prop := forceTest ∧ residualTest
theorem facts_phase (h : PhaseFacts) {θ : ℝ} (ht : |θ-pinned| ≤ 0.000000035) : phaseCurvature ∧ |deriv phaseCost pinned| ≤ 2e-21 ∧ phaseResiduals θ :=
  ⟨(phase_of_test h.1).1,(phase_of_test h.1).2,residuals_of_test ht h.2⟩
end Bp.S
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Remote Allocation SplitTotals
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
variable {θ a d : ℝ} {v : Fin 14 → ℝ} {T S h : ℝ → ℝ}
theorem p_central (ha : Bp.S.PhaseFacts) (ht : T ∈ classical.canonical)
    (h : Entry T θ v a d) (hm : allInclusions θ v) :
    Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T := by
  obtain ⟨b,he,hl,hr⟩ := h.cells ht
  obtain ⟨hc,hd,hv⟩ := Bp.S.facts_phase ha b.small
  exact sharp_from_cells ht b he hl hr hv hm hc hd
theorem p_reduce_tests (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (ht : T ∈ classical.canonical) (hw : Witness T θ v) : Tests T θ v := by
  obtain ⟨a,d,hc⟩ := hw.enter
  exact tests_from_core hj (p_central ha ht hc hw.nodes) hw.first hw.second
theorem p_single (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (ht : T ∈ classical.canonical) (hw : Witness T θ v) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    |θ-Arc.pinned| < 9.685e-10 ∧ radius T θ v ≤ 2.344e-12 ∧ conclusion T :=
  from_tests ht (p_reduce_tests ha hj ht hw)
theorem p_all_tests (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : Global) : AllTests := by
  intro U hu
  obtain ⟨A,hA,he,φ,w,hh⟩ := hw U hu
  exact ⟨A,hA,he,φ,w,p_reduce_tests ha hj hA hh⟩
theorem p_end_to_end (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : Global) (hi : ReferenceInterval benchmark)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 :=
  theorem61 hi (p_all_tests ha hj hw) hs hp
end Wits.Gaussian.V14.Inward.Reach
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Remote Allocation SplitTotals
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
variable {θ a d : ℝ} {v : Fin 14 → ℝ} {T S h : ℝ → ℝ}
theorem p_single_v14 (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (ht : T ∈ classical.canonical) (hw : Witness T θ v) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    |θ-Arc.pinned| < 9.685e-10 ∧ radius T θ v ≤ 2.344e-12 ∧ conclusion T :=
  p_single ha hj ht hw
theorem p_theorem61_v14 (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : Global) (hi : ReferenceInterval benchmark)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 :=
  p_end_to_end ha hj hw hi hs hp
end Wits.Gaussian.V14.Inward.Reach
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {S T U h : ℝ → ℝ} {θ a b : ℝ} {z : Fin 14 → ℝ}
theorem p_every_canonical (ha : Bp.S.PhaseFacts)
    (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hw : Global)
    (hu : U ∈ classical.canonical) : ∃ d, Results U d := by
  obtain ⟨T,ht,he,θ,z,hc⟩ := hw U hu
  obtain ⟨_,_,hθ,hr,_⟩ := p_single_v14 ha hj ht hc
  obtain ⟨a,b,h⟩ := hc.enter
  have hh := (entry_result ht h hθ hr).1
  rcases he with h'|h'
  · rw [canonical_identical hu ht h']
    exact ⟨_,hh⟩
  exact ⟨_,results_rev ht hu h'.symm hh⟩
theorem p_all_outputs (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : Global) (hi : ReferenceInterval benchmark)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ ∃ d, Results U d) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25 := by
  obtain ⟨r,hr,he⟩ := classical.exact_optimal_rep hs hp
  have hu := (classical.in_canonical hr).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := p_theorem61_v14 ha hj hw hi hs hp
  exact ⟨⟨_,hu,he.1,p_every_canonical ha hj hw hu⟩,h₁,h₂,h₃,h₄,h₅,h₆,h₇,
    InlineTransfer.decimal_24 ⟨h₆,h₇⟩⟩
end Wits.Gaussian.V14.Inward.Jumps
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds Reach
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000
set_option Elab.async false
variable {S h : ℝ → ℝ}
theorem p_raw_actions (ha : Bp.S.PhaseFacts) (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : Global) (hs : Admissible classical.source S h)
    (hp : classical.cost S h = classical.optimum) :
    Admissible classical.source I94 h ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.29e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    classical.cost I94 h - classical.optimum ≤ 1.79e-14 := by
  obtain ⟨_,hf,hg,hk,hc⟩ := all_signals (p_all_tests ha hj hw) hs hp
  obtain ⟨hv,_,hm,hn⟩ := arbitrary_receiver hs hp
  have ht {U : ℝ → ℝ} (he : executed U h =ᵐ[Reference.law] executed U (classical.fit S)) :
      rms Reference.law (fun w => executed I94 (classical.fit I94) w - executed U h w) =
      rms Reference.law (fun w => executed U (classical.fit S) w - executed I94 (classical.fit I94) w) := by
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with w hw'
    rw [hw', sub_sq_comm]
  have hg' := (ht hm).trans_lt hg
  have hk' := (ht hn).trans_lt hk
  have he : classical.cost I94 h = classical.cost I94 (classical.fit S) :=
    same_cost ⟨.rfl,hn⟩ _
  rw [he]
  simp only [sub_sub_sub_cancel_right]
  exact ⟨hv,hf,hg',hk',max_lt (hf.trans (by norm_num)) hg',hc⟩
end Wits.Gaussian.V14.Inward.Jumps
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 11000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ b v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
theorem p_every_exact_six (ha : Bp.S.PhaseFacts)
    (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hw : Joint.Cover)
    (hu : U ∈ classical.canonical) : ∃ d, ClosedSix U d := by
  obtain ⟨T,ht,he,θ,c,u,a⟩ := hw U hu
  obtain ⟨_,_,hθ,hr,_⟩ := p_single_v14 ha hj ht (Joint.witness a ht)
  have hh := exact_six ht a.localData hθ hr
  rcases he with h'|h'
  · rw [canonical_identical hu ht h']
    exact ⟨_,hh⟩
  exact ⟨_,closed_rev ht hu h'.symm hh⟩
end Wits.Gaussian.V14.Inward.Jumps.Packet
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
set_option maxHeartbeats 9000000
set_option maxRecDepth 21000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U S h : ℝ → ℝ} {θ r v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
theorem p_all_comparisons (ha : Bp.S.PhaseFacts)
    (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hw : PriorCover) (hi : ReferenceInterval benchmark)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    Admissible classical.source I94 h ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25 := by
  have h₀ := Joint.covers (prior_to_cover hw)
  obtain ⟨⟨U,hu,he,_⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩ := p_all_outputs ha hj h₀ hi hs hp
  obtain ⟨d,hd⟩ := Packet.p_every_exact_six ha hj (prior_to_cover hw) hu
  obtain ⟨h₇,_,h₈,h₉,h₁₀,_⟩ := p_raw_actions ha hj h₀ hs hp
  exact ⟨⟨U,hu,he,⟨d,hd⟩,exact_count hd⟩,h₁,h₂,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₆⟩
end Wits.Gaussian.V14.Inward.Jumps
end
end
end
end

/- Source module: BpRunS_T -/
@[expose] public section

/-! The two tests at the pin from the seven phases. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option Elab.async false
noncomputable section
namespace Bp.S
open Wits.Gaussian.V13.FixedPath
open Wits.Gaussian.V14.Phase (τ7)
def F : Fin 7 → ℤ := ![S0.F,S1.F,S2.F,S3.F,S4.F,S5.F,S6.F]
def csA : Fin 7 → List ℕ := ![S0.cs,S1.cs,S2.cs,S3.cs,S4.cs,S5.cs,S6.cs]
def gsA : Fin 7 → List (List ℕ) := ![S0.gs,S1.gs,S2.gs,S3.gs,S4.gs,S5.gs,S6.gs]
def esA : Fin 7 → List (List ℕ) := ![S0.es,S1.es,S2.es,S3.es,S4.es,S5.es,S6.es]
theorem got_all : ∀ n, Got (τ7 n) qs48 zs50 (csA n) zr (gsA n) (esA n) := by
  intro n
  fin_cases n
  · exact S0.got
  · exact S1.got
  · exact S2.got
  · exact S3.got
  · exact S4.got
  · exact S5.got
  · exact S6.got
theorem frc_all : ∀ n, |val430 (force430 (τ7 n))-(F n:ℝ)/2^100| ≤ 2.5e-23 := by
  intro n
  fin_cases n
  · exact S0.frc
  · exact S1.frc
  · exact S2.frc
  · exact S3.frc
  · exact S4.frc
  · exact S5.frc
  · exact S6.frc
theorem ftest : FTest F := by decide +kernel
theorem rtest : RTest S3.cs gsA esA := by decide +kernel
/-- what the later proof uses of the seven phases -/
theorem facts : PhaseFacts := ⟨(force_test frc_all ftest).1,residual_test got_all (force_test frc_all ftest).2 rtest⟩
end Bp.S
end
end
