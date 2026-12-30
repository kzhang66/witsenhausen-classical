/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleAnchorFit
public import WitsBenchmark.PracRuleRounded

public import WitsBenchmark.PracBlockResult

public import WitsBenchmark.PracBlockJoin


public import WitsBenchmark.V14RefPrice_T

/- Source module: PracRuleAnchorPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Parameters

theorem core_formula (hf : Receiver f) : aggregate priceCell cellsD f = corePrice f := by
  have hd : MeasurableSet coreD := measurableSet_Icc
  rw [anchor_integral hf,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  change (∫ x in coreD, payAt anchorSignal f x) = _
  rw [corePrice,← integral_indicator hd,← integral_indicator hd,
    source,integral_gaussianReal_eq_integral_smul classical.Vpos]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ coreD
  · simp only [indicator_of_mem hx,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),
      smul_eq_mul]
    rfl
  simp [hx]

theorem core_j (ha : Admissible coreLaw anchorSignal f) :
    corePrice f = classical.source.real coreD * J coreLaw 0.04 anchorSignal f := by
  haveI := core_prob
  have hn := (ENNReal.toReal_pos core_pos (measure_ne_top _ _)).ne'
  rw [J_row ha,coreLaw,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,Measure.real,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

theorem core_minimal (ha : Admissible coreLaw anchorSignal f) : corePrice coreFit ≤ corePrice f := by
  haveI := core_prob
  rw [core_j (core_admissible core_receiver),core_j ha]
  exact mul_le_mul_of_nonneg_left (refit core_moment ha _) ENNReal.toReal_nonneg

theorem central_attained : centralOpt = corePrice coreFit := by
  apply le_antisymm
  · rw [← core_formula core_receiver]
    exact inf_below (price_nonnegative all_anchor.2) core_receiver
  apply below_inf
  intro f hf
  rw [core_formula hf]
  exact core_minimal (core_admissible hf)

def dPrice := {z | ∃ f, Admissible coreLaw anchorSignal f ∧ z = corePrice f}

theorem anchored_minimum : IsLeast dPrice centralOpt := by
  rw [central_attained]
  refine ⟨⟨coreFit,core_admissible core_receiver,rfl⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact core_minimal hf

theorem anchor_equality (ha : Admissible coreLaw anchorSignal f) :
    corePrice f = centralOpt ↔ f =ᵐ[volume] coreFit := by
  haveI := core_prob
  have hn : classical.source.real coreD ≠ 0 := (ENNReal.toReal_pos core_pos (measure_ne_top _ _)).ne'
  rw [central_attained,core_j ha,core_j (core_admissible core_receiver),mul_right_inj' hn]
  exact refit_eq core_moment ha _

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracBlockOrigin1 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option Elab.async false

theorem basis_Arc : psOf cellsD = basis1 := by
  rw [from_starts,atoms_Arc,launches_Arc]
  decide +kernel

theorem length_Arc : basis1.length = 624 := by decide +kernel

end Wits.Gaussian.Reference.Rule.Block
end
end

/- Source module: PracBlockSeal1 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

set_option maxRecDepth 8000
set_option maxHeartbeats 15000000

def LedgerArc :=
  Segment basis1 0 (List.replicate 624 0) 174720 (List.replicate 624 0)
    112153378135346661545809081679447247719581754899552170744375027404393326
    36683641051343959529858292977907228926531053567701378661738613040890306711285193122741039100608512715133733458394675150416317111328335019075716407249733144344509947635670838408404479417659680235158818206366155
    36641790791693020998054190370433208033375003312746318696977750529573279946625667940055263352990500148195445039432709445489627807171342107737171602570120801096244227263029902373820127498389226059463183303078463

theorem ledger_Arc (h : LedgerArc) : AnchorCheck := by
  have hw := packed_heads all_anchor inner_anchor
  rw [basis_Arc] at hw
  have hv := whole_segment hw.1 (by rw [length_Arc];decide) hw.2
    (d:=112153378135346661545809081679447247719581754899552170744375027404393326)
    (s:=36683641051343959529858292977907228926531053567701378661738613040890306711285193122741039100608512715133733458394675150416317111328335019075716407249733144344509947635670838408404479417659680235158818206366155)
    (f:=36641790791693020998054190370433208033375003312746318696977750529573279946625667940055263352990500148195445039432709445489627807171342107737171602570120801096244227263029902373820127498389226059463183303078463)
    (by rw [length_Arc];exact h)
  rw [← basis_Arc] at hv
  apply anchor_check_three.mpr
  exact account_from_blocks all_anchor inner_anchor hv
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Wits.Gaussian.Reference.Rule.Block
end
end

/- Source module: V14RefAnchor -/
@[expose] public section

/-! The exterior anchor ranges are empty once their inner cuts are zero.
The middle range is retained as an explicit, separately checkable premise. -/
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block.Half

set_option maxHeartbeats 300000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1600
set_option Elab.async false

def blank : List ℕ := List.replicate 624 0

theorem unpack_zero (b : ℕ) : unpack b 0 = (0,0,0,0) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    rw [unpack, show (0:ℕ) >>> 1440 = 0 by decide, ih]
    rfl

theorem empty_range {t b : ℕ} (h : collect b t basis1 blank blank = 0) :
    Segment basis1 t blank (t+b) blank 0 0 0 := by
  apply Segment.single
  rw [verify, h, unpack_zero]

theorem outside_left : Segment basis1 0 blank 24960 blank 0 0 0 :=
  empty_range (t:=0) (b:=24960) (by decide +kernel)

theorem outside_right : Segment basis1 149760 blank 174720 blank 0 0 0 :=
  empty_range (t:=149760) (b:=24960) (by decide +kernel)

def InteriorArc : Prop :=
  Segment basis1 24960 blank 149760 blank
    112153378135346661545809081679447247719581754899552170744375027404393326
    36683641051343959529858292977907228926531053567701378661738613040890306711285193122741039100608512715133733458394675150416317111328335019075716407249733144344509947635670838408404479417659680235158818206366155
    36641790791693020998054190370433208033375003312746318696977750529573279946625667940055263352990500148195445039432709445489627807171342107737171602570120801096244227263029902373820127498389226059463183303078463

theorem anchor_of_interior (h : InteriorArc) : AnchorCheck :=
  ledger_Arc (Segment.append (Segment.append outside_left h) outside_right)

def AnchorError : Prop := |anchorAccount.total-centralOpt| < 1/10^32

theorem price_of_interior (h : InteriorArc) : AnchorError :=
  anchor_link (anchor_of_interior h)

theorem core_scaled (ha : AnchorError) :
    166922310095540647682575056894767 < centralOpt*10^33 ∧
    centralOpt*10^33 < 166922310095540647682575056894788 := by
  obtain ⟨hu,hv⟩ := abs_lt.mp ha
  constructor <;> linarith only [hu,hv,stored_intervals.2.2.1,stored_intervals.2.2.2]

theorem delta_scaled (ha : AnchorError) :
    43211201151 < (benchmark-centralOpt)*10^33 ∧ (benchmark-centralOpt)*10^33 < 43211201192 := by
  have h0 : 43211201151/10^33 < referenceAccount.total-anchorAccount.total-2/10^32 ∧
      referenceAccount.total-anchorAccount.total+2/10^32 < 43211201192/10^33 := by
    norm_num [Account.total,referenceAccount,anchorAccount,S]
  obtain ⟨h1,h2⟩ := abs_lt.mp benchmark_error
  obtain ⟨h3,h4⟩ := abs_lt.mp ha
  constructor <;> linarith only [h1,h2,h3,h4,h0.1,h0.2]

theorem eq_S2_1 (ha : AnchorError) :
    4.32112011e-23 < benchmark-centralOpt ∧ benchmark-centralOpt < 4.32112013e-23 := by
  have he := delta_scaled ha
  constructor <;> linarith only [he.1,he.2]

theorem eq_S2_minimum (ha : AnchorError) :
    IsLeast dPrice centralOpt ∧ centralOpt = corePrice coreFit ∧
    4.32112011e-23 < benchmark-centralOpt ∧ benchmark-centralOpt < 4.32112013e-23 :=
  ⟨anchored_minimum,central_attained,eq_S2_1 ha⟩

theorem accounts_scaled (ha : AnchorError) :
    (166922310095540647682618268095939 < benchmark*10^33 ∧
      benchmark*10^33 < 166922310095540647682618268095960) ∧
    (166922310095540647682575056894767 < centralOpt*10^33 ∧
      centralOpt*10^33 < 166922310095540647682575056894788) ∧
    (43211201151 < (benchmark-centralOpt)*10^33 ∧
      (benchmark-centralOpt)*10^33 < 43211201192) :=
  ⟨full_scaled,core_scaled ha,delta_scaled ha⟩

open Wits.Fine

theorem cost_from_geometry (ha : AnchorError) {D t V W : ℝ}
    (hc : centralOpt+central t V W ≤ D) (he : Exterior V W classical.optimum D) :
    (0 < benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.82e-26) ∧
      FineInterval classical.optimum ∧
      benchmark-classical.optimum < 9.813892e-26 ∧
      Wits.Fine.size V W < 2.79e-12 ∧ t < 1.02e-9 :=
  theorem_6_2_cost eq_6_3 (eq_S2_1 ha).2 hc he

end Wits.Gaussian.Reference.Rule.Block.Half
end
end
