/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathABCertificates
public import Wits.Central

public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.PracRuleP13
public import WitsBenchmark.V13EndPathWGrid
public import WitsBenchmark.PracRulePhysical
public import Wits.Central
public import Wits.FineWeight
public import WitsBenchmark.V14NewGramSums
public import WitsBenchmark.V13EndPathZWeights
public import WitsBenchmark.PracRuleAnchorFit
public import WitsBenchmark.PracRuleConstant
public import WitsBenchmark.V14RefAnchor

public import WitsBenchmark.V14BridgeCoreBox
public import WitsBenchmark.V14BridgePhaseDrift
public import WitsBenchmark.V13EndPathZDerivative
public import Wits.GainMass
public import Wits.RemoteReflect
public import Wits.StateModulus




public import WitsBenchmark.V14BridgeCoreDyadic
public import Wits.Certificates
public import Wits.TracePosterior
public import Wits.TracePosterior


/- Source module: V13EndPathYPhysicalCost -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
  (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)

def finalReceiver (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (y : ℝ) :=
  whole θ v (fun _ x => T x*gauss (y-T x)) / whole θ v (fun _ x => gauss (y-T x))
def finalCost (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  whole θ v (fun _ x => 0.04*(T x-x)^2) +
    ∫ y, whole θ v (fun _ x =>
      (T x-finalReceiver θ v T y)^2*gauss (y-T x))

theorem final_identity (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :
    physicalF θ v T 1 = finalCost θ v T := by
  simp only [physicalF,finalCost,weightedReceiver,finalReceiver,onPath,one_mul,add_sub_cancel]

include ht hv h₀ h₇ h₁ in
theorem conditional_E25 (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned-2.782e-27 ≤ finalCost θ v T := by
  rw [←final_identity]
  exact inner_debit ht hv h₀ h₇ h₁ hm ha hr hi hs he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V14BridgeV14AnchorIntegers -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000
set_option Elab.async false

def literal (i : Fin 13) : Rule.IntegerCell :=
  (Rule.arcRows[i.val]?).getD (0,0,[])

theorem same_numbers : ∀ i : Fin 13,
    (literal i).1 = cutZ i.castSucc ∧ (literal i).2.1 = cutZ i.succ ∧
    (literal i).2.2 = List.ofFn (fun k : Fin 11 => FixedPath.central (coeffRow i k)) := by
  decide +kernel

theorem same_rows (i : Fin 13) :
    (Rule.atIndex i.val).1 = phaseCut pinned i.castSucc ∧
    (Rule.atIndex i.val).2.1 = phaseCut pinned i.succ ∧
    (Rule.atIndex i.val).2.2 = List.ofFn (fun k : Fin 11 => arcSeries (coeffRow i k) (phaseVar pinned)) := by
  change Rule.decimal (literal i).1 = _ ∧ Rule.decimal (literal i).2.1 = _ ∧
    (literal i).2.2.map Rule.decimal = _
  obtain ⟨hl,hr,hv⟩ := same_numbers i
  rw [hl,hr,hv,List.map_ofFn,switch_zero,switch_zero]
  refine ⟨rfl,rfl,congrArg _ ?_⟩
  funext k
  rw [Function.comp_apply,phaseVar,sub_self,zero_div,series_zero]
  rfl

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeV14AnchorPolicies -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
theorem basis (hz : x ∈ Icc (-1:ℝ) 1) (j : ℕ) :
    FixedPath.cheb j x = Real.cos (j*Real.arccos x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [FixedPath.cheb]
  | one => simp [FixedPath.cheb,Real.cos_arccos hz.1 hz.2]
  | more j h₁ h₂ => rw [FixedPath.recur,h₁,h₂,←Rule.cos_rec,Real.cos_arccos hz.1 hz.2]

theorem list_sum (n m : ℕ) (f : Fin n → ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    Reference.cheb m (List.ofFn f) x = ∑ j, f j * FixedPath.cheb (m+j.val) x := by
  induction n generalizing m with
  | zero => simp [Reference.cheb]
  | succ n ih =>
    rw [List.ofFn_succ,Reference.cheb,Fin.sum_univ_succ,ih]
    simp only [Function.comp_apply,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    rw [←basis hx]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show m+1+j.val=m+(j.val+1) by omega]

theorem mem_anchor (i : Fin 13) : Rule.atIndex i.val ∈ cellsD := by
  have hn : i.val < arcRows.length := by rw [arc_data.2.2.1];exact i.isLt
  rw [Rule.atIndex,List.getElem?_eq_getElem hn,Option.getD_some]
  exact List.mem_map_of_mem (List.getElem_mem hn)

theorem policy_agree (i : Fin 13)
    (hx : x ∈ Ioo (phaseCut pinned i.castSucc) (phaseCut pinned i.succ)) :
    realSignal pinned i x = anchorSignal x := by
  obtain ⟨hl,hr,ha⟩ := same_rows i
  have hm := anchor_match _ (mem_anchor i) (show x ∈ Ioo (Rule.atIndex i.val).1
      (Rule.atIndex i.val).2.1 from by rwa [hl,hr])
  have hp := sub_pos.mpr (lt_trans hx.1 hx.2)
  rw [hm,branch,hl,hr,ha]
  let a := phaseCut pinned i.castSucc
  let b := phaseCut pinned i.succ
  have he : localZ pinned i x = (2*x-a-b)/(b-a) := by
    unfold localZ phaseLength a b
    field_simp
    ring
  have hz : (2*x-a-b)/(b-a) ∈ Icc (-1:ℝ) 1 := by
    unfold a b
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hx.1,hx.2]
  rw [realSignal,cellSeries,he,list_sum _ _ _ hz]
  simp only [Nat.zero_add]

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeCoreWindowIdentity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule Central
variable {θ : ℝ} {v : Fin 14 → ℝ}

def ends (θ : ℝ) (v : Fin 14 → ℝ) :=
  displaced θ v 0 = -49.4 ∧ displaced θ v (Fin.last 13) = 49.4

theorem at_pinned : ends pinned 0 := by
  unfold ends displaced
  simp only [Pi.zero_apply,add_zero,switch_zero]
  norm_num [cutRef,cutZ,FixedPath.arcScale,Fin.last,Matrix.cons_val]

theorem pdf_eq (x : ℝ) : sourcePdf x = dens classical x := by
  rw [Wits.Gaussian.V14.density_identity,show classical.σ = 5 by rfl,sourcePdf,sourceShape,unitFactor,
    mul_inv_rev,div_eq_mul_inv,neg_div]
  norm_num
  ring

theorem join_intervals {f : ℝ → ℝ} (hi : Integrable f)
    (L : Fin 14 → ℝ) :
    (∑ j : Fin 13, ∫ x in L j.castSucc..L j.succ, f x) =
      ∫ x in (L 0)..L (Fin.last 13), f x := by
  let G := fun i : Fin 14 => ∫ x in (0:ℝ)..L i, f x
  have eq (i j : Fin 14) : (∫ x in L i..L j,f x) = G j - G i := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  have h := (Fin.sum_univ_succ G).symm.trans (Fin.sum_univ_castSucc G)
  simp only [eq,Finset.sum_sub_distrib]
  linarith

theorem whole_rule (he : ends θ v) (hi : Integrable F classical.source) :
    whole θ v (fun _ x => F x) = ∫ x in coreD, F x ∂classical.source := by
  have h := (Gain.to_density hi).1
  unfold whole
  simp_rw [pdf_eq]
  rw [join_intervals h,he.1,he.2,intervalIntegral.integral_of_le (by norm_num),
    ←integral_Icc_eq_integral_Ioc]
  have hs : MeasurableSet coreD := measurableSet_Icc
  change (∫ x in coreD, dens classical x*F x) = _
  rw [←integral_indicator hs,←integral_indicator hs,←(Gain.to_density (hi.indicator hs)).2]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ coreD <;> simp [hx]

theorem whole_ae {g : Fin 13 → ℝ → ℝ} (hi : Integrable F classical.source)
    (hg : ∀ i : Fin 13, ∀ x ∈ Ioo (phaseCut pinned i.castSucc) (phaseCut pinned i.succ),
      g i x = F x) :
    whole pinned 0 g = ∫ x in coreD, F x ∂classical.source := by
  rw [←whole_rule at_pinned hi]
  unfold whole
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := proper_interval (θ:=pinned) (v:=0) (by norm_num) (by intro;norm_num) i
  rw [intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [hg i x (by simpa only [displaced,Pi.zero_apply,add_zero] using hx)]

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeCoreWindowReceiver -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ} {U₀ : Fin 13 → ℝ → ℝ}
def mass := classical.source.real coreD

theorem positive_mass : 0 < mass := ENNReal.toReal_pos core_pos (measure_ne_top _ _)

theorem restricted (F : ℝ → ℝ) :
    (∫ x in coreD, F x ∂classical.source) = mass * ∫ x, F x ∂coreLaw := by
  have hn : (classical.source coreD).toReal ≠ 0 := positive_mass.ne'
  rw [coreLaw,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,mass,Measure.real,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

def represents (θ : ℝ) (v : Fin 14 → ℝ) (U₀ : Fin 13 → ℝ → ℝ) (T : ℝ → ℝ) :=
  ∀ f : ℝ → ℝ → ℝ, Integrable (fun x => f x (T x)) classical.source →
    whole θ v (fun i x => f x (U₀ i x)) = mass * ∫ x, f x (T x) ∂coreLaw

theorem represents_anchor :
    represents pinned 0 (onPath pinned 0 anchorSignal 0) anchorSignal := by
  intro f hf
  rw [←restricted]
  refine whole_ae hf (fun i x hx => ?_)
  simp only [onPath,zero_mul,add_zero,raised,lifted,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,policy_agree i hx]

theorem represents_final (he : ends θ v) (T : ℝ → ℝ) :
    represents θ v (onPath θ v T 1) T := by
  intro f hf
  rw [←restricted]
  simp only [onPath,one_mul,add_sub_cancel]
  exact whole_rule he hf

theorem posterior_formula (hm : Measurable T) (hr : represents θ v U₀ T) (y : ℝ) :
    whole θ v (fun i x => U₀ i x * gauss (y-U₀ i x)) /
      whole θ v (fun i x => gauss (y-U₀ i x)) = post (coreLaw.map T) y := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=classical.source) hm.aemeasurable).mpr inferInstance
  have hm' : Measurable (fun u => u * Gaussian.W y u) := (continuous_id.mul (Wcont y)).measurable
  have hb : Integrable (fun x => T x * Gaussian.W y (T x)) classical.source :=
    (integrable_map_measure hm'.aestronglyMeasurable hm.aemeasurable).mp (Mint _ _)
  have hz : Integrable (fun x => Gaussian.W y (T x)) classical.source :=
    (integrable_map_measure (Wcont y).aestronglyMeasurable hm.aemeasurable).mp (Zint _ _)
  simp_rw [gauss_eq,normalize,mul_left_comm _ unitFactor]
  have hn := hr (fun _ u => unitFactor * (u*Gaussian.W y u)) (hb.const_mul unitFactor)
  have hd := hr (fun _ u => unitFactor * Gaussian.W y u) (hz.const_mul unitFactor)
  rw [hn,hd,integral_const_mul,integral_const_mul,post,M,Z,
    integral_map hm.aemeasurable hm'.aestronglyMeasurable,
    integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable]
  rw [mul_div_mul_left _ _ positive_mass.ne',mul_div_mul_left _ _ norm_pos.ne']

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeCoreAnchorCost -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ} {A : ℝ → ℝ} {s : ℝ}

theorem physical_cost (he : represents θ v (onPath θ v A s) T)
    (ha : Admissible classical.source T (post (coreLaw.map T)))
    (hb : Admissible coreLaw T (post (coreLaw.map T))) :
    physicalF θ v A s = mass * J coreLaw 0.04 T (post (coreLaw.map T)) := by
  haveI := core_prob
  have hm := ha.sig
  let H := post (coreLaw.map T)
  have eq (y : ℝ) : weightedReceiver θ v A s y = H y :=
    posterior_formula hm he y
  have hv := he (fun x u => 0.04*(u-x)^2) (ha.effort.const_mul 0.04)
  have hw := weighted_int ha
  rw [physicalF,J,hv,integral_const_mul,(law_risk hb).2,mul_add,risk]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(integrable_prod_iff' hw.aestronglyMeasurable).mp hw |>.1] with y hy
  rw [law_density hm,eq]
  simp_rw [gauss_eq]
  exact he (fun _ u => (u-H y)^2*gaussianPDFReal u 1 y) hy

theorem phase_stationary (θ : ℝ) :
    actualL θ 0 1 = phaseCost θ := by
  simp only [phaseCost,actualL,Flow.fitted,payment,estimation,Flow.best,receiver,
    linear,total,inside,Flow.density,zed,square,slab,effort,Flow.loss,left,right,cut,val,
    trialCells,lifted,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

/-- The anchored value used by the two independent numerical proofs is identical. -/
theorem central_identity : phaseCost pinned = centralOpt := by
  rw [←phase_stationary,←join_cost pinned 0 anchorSignal,
    physical_cost represents_anchor (bounded_policy (choose_meas _ _) anchor_abs core_receiver)
      (core_admissible core_receiver),
    central_attained,core_j (core_admissible core_receiver)]
  rfl

theorem window_identity (he : ends θ v)
    (ha : Admissible classical.source T (post (coreLaw.map T)))
    (hb : Admissible coreLaw T (post (coreLaw.map T))) :
    finalCost θ v T = ∫ x in coreD, row 0.04 (R (post (coreLaw.map T))) x (T x) ∂classical.source := by
  haveI := core_prob
  rw [←final_identity,physical_cost (represents_final he T) ha hb,J_row hb,restricted]

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeCoreWindowSplit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem endpoint_pair (θ : ℝ) (h₀ : v 0 = 0) (h₁ : v 13 = 0) : ends θ v := by
  have he := anchored_switches θ
  change displaced θ v 0 = -49.4 ∧ displaced θ v 13 = 49.4
  simp only [displaced,h₀,h₁,add_zero,he.1,he.2.1,and_self]

theorem window_admissible (ht : T ∈ classical.canonical) :
    Admissible coreLaw T (classical.fit T) ∧
    Admissible classical.source T (post (coreLaw.map T)) ∧
    Admissible coreLaw T (post (coreLaw.map T)) := by
  haveI := core_prob
  have hm := ht.1.sig
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=classical.source) hm.aemeasurable).mpr inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=coreLaw) hm.aemeasurable).mpr inferInstance
  obtain ⟨h₂,hν,_⟩ := signal_moment classical.source_moment.1 ht.1
  have hc : Admissible coreLaw T (classical.fit T) :=
    Packet.moment_policy core_moment hm (Packet.cond_integrable core_pos h₂)
      (post_cont _) (Real.sqrt_nonneg _) (post_growth hν)
  have hr := (signal_moment core_moment hc).2.1
  exact ⟨hc,Packet.moment_policy classical.source_moment.1 hm h₂ (post_cont _)
    (Real.sqrt_nonneg _) (post_growth hr),fitted_admissible core_moment hc⟩

def outsideCost (T : ℝ → ℝ) :=
  ∫ x in coreDᶜ, row 0.04 (R (classical.fit T)) x (T x) ∂classical.source

def saving (T : ℝ → ℝ) :=
  mass * ∫ y, (classical.fit T y - post (coreLaw.map T) y)^2 * Gaussian.density (coreLaw.map T) y

theorem exact_split (he : ends θ v) (ht : T ∈ classical.canonical) :
    classical.optimum - finalCost θ v T = saving T + outsideCost T := by
  haveI := core_prob
  obtain ⟨ha,hb,hc⟩ := window_admissible ht
  have eq := ht.2.1
  rw [Parameters.cost,show classical.k^2=0.04 by norm_num [classical],J_row ht.1,
    ←integral_add_compl (show MeasurableSet coreD from measurableSet_Icc) (row_int ht.1 _),
    restricted,←J_row ha,projection_formula core_moment ha] at eq
  rw [←eq,window_identity he hb hc,restricted,←J_row hc,saving,outsideCost]
  ring

theorem first_pass (he : ends θ v) (ht : T ∈ classical.canonical) :
    finalCost θ v T ≤ classical.optimum := by
  haveI := core_prob
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=coreLaw) ht.1.sig.aemeasurable).mpr inferInstance
  rw [←sub_nonneg,exact_split he ht]
  refine add_nonneg (mul_nonneg positive_mass.le (integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (density_pos _ y).le)) ?_
  exact integral_nonneg fun x =>
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)

end Wits.Gaussian.V14.Link
end
end

/- Source module: V14BridgeCoreInterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

def internalCost (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∑ i : Fin 13, if i = 0 ∨ i = 12 then 0 else
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i)

structure Internal (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  slopes : ∀ i, Inner i → slope T (lo θ v i) (hi θ v i)
  distance : Real.sqrt (internalCost T θ v) ≤ 3.65e-10

theorem energy_cell (h : Internal T θ v) (hn : Inner i) :
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i) ≤ (3.65e-10:ℝ)^2 := by
  have hu := (Real.sqrt_le_iff.mp h.distance).2
  refine le_trans ?_ hu
  unfold internalCost
  let f := fun i : Fin 13 => if i = 0 ∨ i = 12 then 0 else
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i)
  have h0 (k : Fin 13) : 0 ≤ f k := by
    unfold f
    split
    · exact le_rfl
    · exact integral_nonneg fun _ => sq_nonneg _
  have hp := Finset.single_le_sum (f:=f) (fun k _ => h0 k) (Finset.mem_univ i)
  rw [show f i = cellError T (realSignal θ i) (lo θ v i) (hi θ v i)
    from if_neg (not_or.mpr hn)] at hp
  exact hp

def midpoint (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := (lo θ v i + hi θ v i)/2

theorem branch_limit (ht : T ∈ classical.canonical) (b : Box θ v)
    (h : Internal T θ v) (hn : Inner i) (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) :
    |T x-T (midpoint θ v i)| ≤ 0.179 ∧ |T x-phaseCenter θ i| < 0.361 := by
  obtain ⟨hw,hb,hc⟩ := b.spacing hn
  have hp : Continuous (realSignal θ i) := by
    have hh := real_continuous θ (0:Fin 14 → ℝ) i
    have e : raised θ (0:Fin 14 → ℝ) i = realSignal θ i := by funext z;simp [raised,lifted]
    rwa [e] at hh
  refine uniform_interior ht hp hw hb hc (h.slopes i hn) (energy_cell h hn) ?_ _ hx
  intro y hy
  have hm : y ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ) := by
    change y ∈ Icc (lo θ v i) (hi θ v i)
    exact ⟨by linarith only [hy.1,hw],by linarith only [hy.2,hw]⟩
  exact profile_deviation b.small ((extension_size b.small b.smallV hm).trans (by norm_num)) i

theorem interior_diameter (ht : T ∈ classical.canonical) (b : Box θ v)
    (h : Internal T θ v) (hn : Inner i) {y : ℝ}
    (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) (hy : y ∈ Ioo (lo θ v i) (hi θ v i)) :
    |T x-T y| ≤ 0.358 :=
  (abs_sub_le _ (T (midpoint θ v i)) _).trans (by
    rw [abs_sub_comm (T (midpoint θ v i)) (T y)]
    linarith only [(branch_limit ht b h hn hx).1,(branch_limit ht b h hn hy).1])

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCorePermitted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Link Remote
set_option maxHeartbeats 3800000
set_option maxRecDepth 11000
variable {θ x a d : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

/-- The two anchors need not be mirror images. -/
structure EndCell (T : ℝ → ℝ) (c a : ℝ) : Prop where
  anchor : a ∈ Icc (44.49:ℝ) 44.66
  band : ∀ x ∈ Ioo c 49.4, T x ∈ Icc a (a+0.50)

def offsets (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (a d : ℝ) (i : Fin 13) :=
  if i=0 then -(a+0.25) else if i=12 then d+0.25 else T (midpoint θ v i)


/-- Generic local condition shared by the original unlifted estimate and
    the direct test based on the error after the lift. -/
def InCells (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∀ i, Inner i → ∀ x ∈ Ioo (lo θ v i) (hi θ v i),
    |T x-T (midpoint θ v i)| ≤ 0.179 ∧ |T x-phaseCenter θ i| < 0.40

theorem permit_from_cells (b : Box θ v) (h : InCells T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d) :
    permitted θ v T (offsets T θ v a d) := by
  have he := endpoint_pair θ b.first b.last
  intro i
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ hi θ v i := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem (show MeasurableSet (switchSet θ v i) from measurableSet_Ioc),
    ae_restrict_of_ae hn] with x hx hx'
  have hm : x ∈ Ioo (lo θ v i) (hi θ v i) := ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩
  by_cases hi0 : i = 0
  · subst i
    have h0 : lo θ v 0 = -49.4 := he.1
    have hz := hl.band (-x) ⟨neg_lt_neg hm.2,by linarith only [hm.1,h0]⟩
    simp only [flipLaw,neg_neg] at hz
    simp only [offsets,if_pos,allowed]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,fun h0' => False.elim (h0' rfl),fun _ => ?_⟩ <;>
      linarith only [hz.1,hz.2,hl.anchor.1,b.edge_centers.1]
  by_cases hiN : i = 12
  · subst i
    have hN : hi θ v 12 = 49.4 := he.2
    have hz := hr.band x ⟨hm.1,hN ▸ hm.2⟩
    simp only [offsets,if_neg hi0,if_pos,allowed]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,fun _ => ?_,fun hn' => False.elim (hn' rfl)⟩ <;>
      linarith only [hz.1,hz.2,hr.anchor.1,b.edge_centers.2]
  obtain ⟨he',hc⟩ := h i ⟨hi0,hiN⟩ x hm
  rw [offsets,if_neg hi0,if_neg hiN]
  refine ⟨he'.trans (by norm_num),fun _ => ?_,fun _ => ?_⟩ <;>
    linarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2]

theorem localize (ht : T ∈ classical.canonical) (b : Box θ v) (h : Internal T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d) :
    permitted θ v T (offsets T θ v a d) := by
  refine permit_from_cells b ?_ hl hr
  intro j hj y hy
  obtain ⟨he,hc⟩ := branch_limit ht b h hj hy
  exact ⟨he,hc.trans (by norm_num)⟩

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreExit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote
set_option maxHeartbeats 3300000
set_option maxRecDepth 6000
variable {T h : ℝ → ℝ} {c u r v z : ℝ}

/-- Each ray may have its own outward receiver. This predicate also applies
    to the reflected representative at a discontinuity. -/
structure Best (T h : ℝ → ℝ) : Prop where
  selected : ∀ x, Opt 0.04 (R h) x (T x)
  cont : Continuous h
  growth : ∀ y, |h y| ≤ 2*|y|+8

theorem best_of_canonical (ht : T ∈ classical.canonical) : Best T (classical.fit T) :=
  ⟨fun x => by simpa only [show classical.k^2 = 0.04 by norm_num [classical]] using minimum ht x,
    fit_cont ht, fun y => (posterior ht y).2.2.2⟩

theorem Best.flip (ht : Best T h) : Best (flipLaw T) (flipLaw h) := by
  refine ⟨?_,by have hh := ht.cont; unfold flipLaw; fun_prop,?_⟩
  · intro x w
    have he := ht.selected (-x) (-w)
    rw [row,row,reflect_risk ht.cont.measurable,reflect_risk ht.cont.measurable,flipLaw,neg_neg]
    unfold row at he
    convert he using 1 <;> ring
  · intro y
    simpa only [flipLaw,abs_neg] using ht.growth (-y)

/-- Initial information on a terminal branch, including the large gap
    alternative. No rule excluding a seventh switch is assumed. -/
structure Start (T : ℝ → ℝ) (c u : ℝ) : Prop where
  near : c ∈ Icc (40.34:ℝ) 40.40
  anchor : u ∈ Icc (44.49:ℝ) 44.66
  lower : ∀ x ∈ Ioo c 49.4, u ≤ T x
  gap : ∀ x ∈ Ioo c 49.4, T x ≤ u+0.50 ∨ u+5.50 < T x
  early : ∀ x ∈ Ioo c 48.5, T x ≤ u+0.50

structure Exit (T h : ℝ → ℝ) (c u r v : ℝ) : Prop where
  where_at : r ∈ Ico (48.5:ℝ) 49.4
  high : u+5.50 ≤ v
  best : Opt 0.04 (R h) r v
  before : ∀ x ∈ Ioo c r, T x ∈ Icc u (u+0.50)
  after : ∀ x, r < x → v ≤ T x

theorem Start.alternative (hs : Start T c u) (hb : Best T h) :
    (∀ x ∈ Ioo c 49.4, T x ∈ Icc u (u+0.50)) ∨
    ∃ r v, Exit T h c u r v := by
  by_cases hall : ∀ x ∈ Ioo c 49.4, T x ≤ u+0.50
  · exact Or.inl (fun x hx => ⟨hs.lower _ hx, hall _ hx⟩)
  push_neg at hall
  obtain ⟨w,hw,hu⟩ := hall
  let S := {x | x ∈ Ioo c 49.4 ∧ u+0.50 < T x}
  have hne : S.Nonempty := ⟨w,hw,hu⟩
  have hlow (x) (hx : x ∈ S) : (48.5:ℝ) ≤ x := by
    by_contra! hl
    exact (not_lt_of_ge (hs.early x ⟨hx.1.1,hl⟩)) hx.2
  have hbd : BddBelow S := ⟨48.5,fun x hx => hlow x hx⟩
  let r := sInf S
  have hr : r ∈ Ico (48.5:ℝ) 49.4 :=
    ⟨le_csInf hne hlow,(csInf_le hbd (show w ∈ S from ⟨hw,hu⟩)).trans_lt hw.2⟩
  let v := sInf (T '' Ioi r)
  have hbest : Opt 0.04 (R h) r v :=
    (right_choice (by norm_num : (0:ℝ) < 0.04)
      (R_cont hb.cont (by norm_num) hb.growth) hb.selected r).1
  refine Or.inr ⟨r,v,hr,?_,hbest,?_,fun x hx =>
    ordered (by norm_num) hx hbest (hb.selected x)⟩
  · apply le_csInf (nonempty_Ioi.image T)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hne (show sInf S < y from hy)
    have hh := (hs.gap x hx.1).resolve_left (not_le_of_gt hx.2)
    exact hh.le.trans (ordered (by norm_num) hxy (hb.selected x) (hb.selected y))
  · intro x hx
    have hx' : x ∈ Ioo c 49.4 := ⟨hx.1,hx.2.trans hr.2⟩
    refine ⟨hs.lower _ hx',le_of_not_gt fun bad => ?_⟩
    exact not_le_of_gt hx.2 (csInf_le hbd (show x ∈ S from ⟨hx',bad⟩))

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreTable -/
@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Grid
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem grid4905_4999 : checked 4999 5150 1750000 1233 := by decide +kernel
theorem grid4905_5150 : checked 5150 5210 1750000 781 := by decide +kernel
theorem grid4905_5210 : checked 5210 5235 1750000 592 := by decide +kernel
theorem grid4905_5235 : checked 5235 5255 1750000 433 := by decide +kernel
theorem grid4905_5255 : checked 5255 5263 1750000 391 := by decide +kernel
theorem grid4940_4999 : checked 4999 5150 5200000 1667 := by decide +kernel
theorem grid4940_5150 : checked 5150 5210 5200000 1093 := by decide +kernel
theorem grid4940_5210 : checked 5210 5235 5200000 839 := by decide +kernel
theorem grid4940_5235 : checked 5235 5255 5200000 621 := by decide +kernel
theorem grid4940_5255 : checked 5255 5263 5200000 563 := by decide +kernel
end Wits.Gaussian.V14.Inward.Reach.Grid
end

/- Source module: V14BridgeCoreIncumbent -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference
set_option maxHeartbeats 3000000
variable {T h : ℝ → ℝ} {v r c u y b a : ℝ}

def Incumbent (h : ℝ → ℝ) := row 0.04 (R h) 49.4 44.864 < 0.9408

theorem row_ceiling (e : Exit T h c u r v) (ht : Incumbent h) (hr : r ≤ b) :
    row 0.04 (R h) r v < 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) := by
  have hx := e.best 44.864
  have hc : 0 ≤ r-44.864 := by linarith only [e.where_at.1]
  have hs := pow_le_pow_left₀ hc (sub_le_sub_right hr 44.864) 2
  unfold Incumbent at ht
  unfold row at ht hx ⊢
  linarith only [ht,hx,hs]

theorem impossible (e : Exit T h c u r v) (ht : Incumbent h) (hr : r ≤ b)
    (hy : y ≤ v) (hg : b ≤ y) (ha : a ≤ R h v)
    (hc : 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) ≤ 0.04*(y-b)^2+a) : False := by
  have hx := row_ceiling e ht hr
  unfold row at hx
  linarith only [ha,hx,hc,pow_le_pow_left₀ (sub_nonneg.mpr hg) (sub_le_sub hy hr) 2]

theorem effort_cap (e : Exit T h c u r v) (ht : Incumbent h) :
    v-r < 4.9 := by
  have hx := row_ceiling e ht e.where_at.2.le
  have hr : 0 ≤ R h v := integral_nonneg fun _ => sq_nonneg _
  unfold row at hx
  by_contra! hh
  linarith only [hr,hx,pow_le_pow_left₀ (by norm_num) hh 2]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreStation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote Cutoff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
variable {T h : ℝ → ℝ} {c u r v z : ℝ}

def scoreZ (h : ℝ → ℝ) (v z : ℝ) := 2*(v-h (v+z))+z*(v-h (v+z))^2
def tilted (h : ℝ → ℝ) (v l z : ℝ) :=
    (1-l*z)*(v-h (v+z))^2 - 2*l*(v-h (v+z))

theorem Best.score_int (b : Best T h) (v : ℝ) : Integrable (scoreZ h v) noise := by
  have hg : ∀ y, |h y| ≤ 2*|y|+2*4+1 := fun y => by linarith only [b.growth y]
  have hc := b.cont
  apply (M_integrable (2*|v|) 4).mono' (by apply Continuous.aestronglyMeasurable;unfold scoreZ;fun_prop)
  filter_upwards with z
  have hv := (global_residual (v:=v) (m:=2*|v|) (by linarith) hg z).1
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hp
  rw [Real.norm_eq_abs,scoreZ]
  unfold Cutoff.M
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (v-h (v+z)))]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem Best.tilted_formula (b : Best T h) (v l : ℝ) :
    Integrable (tilted h v l) noise ∧
    (∫ z, tilted h v l z ∂noise) = R h v - l * deriv (R h) v := by
  have he : tilted h v l = fun z => (v-h (v+z))^2 - l*scoreZ h v z := by
    funext z;unfold tilted scoreZ;ring
  have hi : Integrable (fun z => (v-h (v+z))^2) noise := R_integrable b.cont (by norm_num : (0:ℝ) ≤ 8) b.growth v
  have hj := (b.score_int v).const_mul l
  have hd : deriv (R h) v = ∫ z, scoreZ h v z ∂noise :=
    (formula_risk b.cont (by norm_num : (0:ℝ) ≤ 4) (fun y => by linarith only [b.growth y]) v).deriv
  rw [he,hd]
  simp only [integral_sub hi hj,integral_const_mul]
  exact ⟨hi.sub hj,rfl⟩

/-- The stationarity correction is exact at the outgoing trace, regardless
    of which minimizer was selected at the discontinuity. -/
theorem Best.row_identity (b : Best T h) (ho : Opt 0.04 (R h) r v) (l : ℝ) :
    row 0.04 (R h) r v = 0.04*(v-r)^2-0.08*l*(v-r) + ∫ z, tilted h v l z ∂noise := by
  have hs := stationary ho (formula_risk b.cont (by norm_num : (0:ℝ) ≤ 4)
    (fun y => by linarith only [b.growth y]) v).differentiableAt.hasDerivAt
  rw [row,(b.tilted_formula v l).2]
  linarith only [congrArg (fun x : ℝ => l*x) hs]

def testBand : Set ℝ := Icc (-5.8) (-1.5)
def onBand (h : ℝ → ℝ) (r v l : ℝ) :=
    0.04*(v-r)^2-0.08*l*(v-r) + ∫ z in testBand, tilted h v l z ∂noise
def offBand (h : ℝ → ℝ) (v l : ℝ) := ∫ z in testBandᶜ, tilted h v l z ∂noise

theorem Best.band_identity (b : Best T h) (ho : Opt 0.04 (R h) r v) (l : ℝ) :
    row 0.04 (R h) r v = onBand h r v l + offBand h v l := by
  rw [b.row_identity ho l,onBand,offBand,add_assoc,integral_add_compl
    (show MeasurableSet testBand from measurableSet_Icc) (b.tilted_formula v l).1]

theorem off_nonneg (h : ℝ → ℝ) (v : ℝ) : 0 ≤ offBand h v 0 :=
  integral_nonneg (fun z => by simp [tilted,sq_nonneg])

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreSlab -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Grid
open Packet
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {L U j m : ℕ} {v z : ℝ}

def side (j : ℕ) := -(j:ℝ)/20
def slab (j : ℕ) := Ioc (side (j+1)) (side j)
def level (L U m j : ℕ) : ℝ := (amp L U m j:ℝ)/10000
def span (U : ℕ) := (U:ℝ)/100-44.49

theorem edges (hz : z ∈ slab j) : -((j:ℝ)+1)/20 ≤ z ∧ z ≤ -(j:ℝ)/20 := by
  simpa only [slab,mem_Ioc,side,Nat.cast_add,Nat.cast_one] using And.intro hz.1.le hz.2

theorem likelihood (hu : 5150 ≤ U) (hj : j ≤ 69) (hz : z ∈ slab j) :
    (odds U m j:ℝ)/unit ≤ Real.exp (-span U*(span U/2+z))*m := by
  rw [odds,Nat.cast_mul,mul_div_assoc,mul_comm (m:ℝ)]
  refine mul_le_mul_of_nonneg_right ((exp_floor _).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
  rw [Nat.cast_mul,Nat.cast_sub (show 10*j ≤ U-4449 by omega),
    Nat.cast_sub (show 4449 ≤ U by omega)]
  push_cast
  have hh : (5150:ℝ) ≤ U := by exact_mod_cast hu
  unfold span
  linarith only [mul_nonneg (show 0 ≤ (U:ℝ)-4449 by linarith only [hh])
    (sub_nonneg.mpr (edges hz).2)]

theorem density (hz : z ∈ slab j) :
    0.3989*((down 16 (25*(j+1)^2):ℝ)/unit) ≤ φ 0 z := by
  rw [φ,normalize,W,zero_sub,neg_sq]
  have hc : (0.3989:ℝ) ≤ unitFactor := by
    simpa only [unitFactor,one_div] using Cert.normalizer.le
  refine mul_le_mul hc ((exp_floor _).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 0.3989).trans hc)
  push_cast
  have hp : 0 ≤ (j:ℝ) := by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr (edges hz).1)
    (show 0 ≤ ((j:ℝ)+1)/20-z by linarith only [(edges hz).2,hp])]

theorem level_bounds (hl : 4516 ≤ L) (hv : (L:ℝ) ≤ 100*v) (hu : 5150 ≤ U)
    (hj : j ≤ 69) (hz : z ∈ slab j) (ha : 200000 ≤ j*amp L U m j) :
    1 ≤ -z*level L U m j ∧ level L U m j ≤ v-45.16 ∧
    level L U m j ≤ (v-45.16-level L U m j)*Real.exp (-span U*(span U/2+z))*m := by
  have hb : (200000:ℝ) ≤ (j:ℝ)*amp L U m j := by exact_mod_cast ha
  have h₀ : 1 ≤ -z*level L U m j := by
    unfold level
    linarith only [hb,mul_le_mul_of_nonneg_right (edges hz).2
      (Nat.cast_nonneg (α:=ℝ) (amp L U m j))]
  have hw : 0 < level L U m j := by
    have hp : 0 < amp L U m j := Nat.pos_of_ne_zero (fun hh => by rw [hh,mul_zero] at ha;omega)
    unfold level; positivity
  have h := floor_le ((L-4516)*100*odds U m j) (unit+odds U m j)
  change (amp L U m j:ℝ) * ((unit+odds U m j:ℕ):ℝ) ≤ (((L-4516)*100*odds U m j:ℕ):ℝ) at h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl] at h
  push_cast at h
  have h₁ : level L U m j*unit ≤ (v-45.16-level L U m j)*odds U m j := by
    unfold level
    linarith only [h,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) (odds U m j))]
  have h₂ : 0 ≤ v-45.16-level L U m j := by
    by_contra! hh
    exact (not_le_of_gt (mul_pos hw unit_pos)) (h₁.trans
      (mul_nonpos_of_nonpos_of_nonneg hh.le (by positivity)))
  refine ⟨h₀,sub_nonneg.mp h₂,?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (likelihood (m:=m) hu hj hz) h₂)
  rwa [←mul_div_assoc,le_div_iff₀ unit_pos]

end Wits.Gaussian.V14.Inward.Reach.Grid
end
end

/- Source module: V14BridgeCorePosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Trace Parameters
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {T h : ℝ → ℝ} {c u r v z w L t : ℝ} {m : ℕ}

/-- Any additional source mass to the left of the observed packet
    contributes with the favourable sign. -/
theorem packet (hs : Start T c u) (hb : Best T h) (e : Exit T h c u r v)
    {x : ℝ} (hx : x < r) :
    T x ≤ 45.16 ∧ (40.4 < x → 44.49 ≤ T x) := by
  have hc : c < r := by linarith only [hs.near.2,e.where_at.1]
  obtain ⟨y,hy,hyr⟩ := exists_between (max_lt hx hc)
  have hm := mono_choice (by norm_num : (0:ℝ)<0.04) hb.selected
  have hxy := hm ((le_max_left x c).trans hy.le)
  have hyt := e.before y ⟨lt_of_le_of_lt (le_max_right _ _) hy,hyr⟩
  refine ⟨by linarith only [hxy,hyt.2,hs.anchor.2],fun h' => ?_⟩
  exact hs.anchor.1.trans (e.before x ⟨by linarith only [hs.near.2,h'],hx⟩).1

theorem suffix (ht : v ≤ t) (hw : 0 ≤ w) (hg : 1 ≤ -z*w) :
    -w ≤ term v z w t := by
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(t-v)*z+(t-v)^2/2)) hw
  have hz : t-v+w ≤ w*Real.exp (-(t-v)*z+(t-v)^2/2) := by
    linarith only [he,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ht),
      mul_nonneg hw (sq_nonneg (t-v))]
  rw [term_exp,show -(v-t)*z-(v-t)^2/2 = -(-(t-v)*z+(t-v)^2/2) by ring,Real.exp_neg,
    ←div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith only [hz]

theorem packet_term (ht : 44.49 ≤ t) (ht' : t ≤ 45.16) (hv : 49.99 ≤ v)
    (hz : -3.5 ≤ z) (hL : v-44.49 ≤ L) (hw : w ≤ v-45.16) :
    (v-45.16-w)*Real.exp (-L*(L/2+z)) ≤ term v z w t := by
  rw [term_exp]
  refine mul_le_mul (by linarith only [ht']) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (by linarith only [hw,ht'])
  have hp : 0 ≤ L-(v-t) := by linarith only [ht,hL]
  have hq : 0 ≤ L+(v-t)+2*z := by linarith only [hv,hL,ht',hz]
  linarith only [mul_nonneg hp hq]

theorem post_lower (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hz : -3.5 ≤ z) (hL : v-44.49 ≤ L)
    (hw : 0 ≤ w) (hg : 1 ≤ -z*w) (hw' : w ≤ v-45.16)
    (ho : w ≤ (v-45.16-w)*Real.exp (-L*(L/2+z))*m) :
    w ≤ v-classical.fit T (v+z) := by
  let H := (v-45.16-w)*Real.exp (-L*(L/2+z))
  have hp : 0 ≤ H := mul_nonneg (by linarith only [hw']) (Real.exp_pos _).le
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  have ht := term_formula (μ:=classical.source) hm v z w
  have h₀ : ∀ᵐ x ∂classical.source, x ≠ (40.4:ℝ) := by simp [ae_iff]
  have h₁ : ∀ᵐ x ∂classical.source, x ≠ r := by simp [ae_iff]
  have h₂ : Integrable ((Ico 40.4 r).indicator (fun _ => H)) classical.source :=
    (integrable_const H).indicator measurableSet_Ico
  have h₃ : Integrable ((Ici r).indicator (fun _ => w)) classical.source :=
    (integrable_const w).indicator measurableSet_Ici
  have hi : 0 ≤ ∫ x, term v z w (T x) ∂classical.source := by
    refine le_trans ?_ (integral_mono_ae (h₂.sub h₃) ht.1 ?_)
    · rw [integral_sub' h₂ h₃,integral_indicator measurableSet_Ico,integral_indicator measurableSet_Ici,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      change w ≤ H*m at ho
      unfold Ratio at hr
      linarith only [mul_le_mul_of_nonneg_right ho
        (measureReal_nonneg (μ:=classical.source) (s:=Ici r)),mul_le_mul_of_nonneg_left hr hp]
    · filter_upwards [h₀,h₁] with x h₀' h₁'
      rw [Pi.sub_apply]
      rcases lt_or_gt_of_ne h₁' with hx|hx
      · rw [indicator_of_notMem (show x ∉ Ici r from not_le.mpr hx),sub_zero]
        have hh := packet hs hb e hx
        by_cases ha : x ∈ Ico 40.4 r
        · rw [indicator_of_mem ha]
          exact packet_term (hh.2 (lt_of_le_of_ne ha.1 h₀'.symm)) hh.1 hv hz hL hw'
        · rw [indicator_of_notMem ha,term_exp]
          exact mul_nonneg (by linarith only [hh.1,hw']) (Real.exp_pos _).le
      · rw [indicator_of_notMem (show x ∉ Ico 40.4 r from fun hx' => not_le_of_gt hx hx'.2.le),
          indicator_of_mem (show x ∈ Ici r from hx.le),zero_sub]
        exact suffix (e.after x hx) hw hg
  rw [ht.2] at hi
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha := nonneg_of_mul_nonneg_left ((le_div_iff₀ (Wpos z 0)).mp hi |>.trans'
    (by rw [zero_mul])) (Zpos (classical.source.map T) (v+z))
  change 0 ≤ v-w-classical.fit T (v+z) at ha
  linarith only [ha]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreIntegrate -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Grid
open Packet Reference
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
variable {L U j m d : ℕ} {v z u c r : ℝ} {T h : ℝ → ℝ}

def loss (h : ℝ → ℝ) (v z : ℝ) := (v-h (v+z))^2 * φ 0 z

theorem scale (A F : ℕ) :
    20*((A^2*3989*F:ℕ):ℝ)/base ≤ ((A:ℝ)/10000)^2*(0.3989*((F:ℝ)/unit)) := by
  norm_num [base,unit]
  exact le_of_eq (by ring)

theorem slab_bound (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hl : 4516 ≤ L) (hu : 5150 ≤ U)
    (hv : (L:ℝ) ≤ 100*v) (hv' : 100*v ≤ (U:ℝ))
    (hj : j ≤ 69) (hz : z ∈ slab j) :
    20*(item L U m j:ℝ)/base ≤ loss (classical.fit T) v z := by
  have hn : (j:ℝ) ≤ 69 := by exact_mod_cast hj
  unfold item loss
  split
  next ha =>
    obtain ⟨hg,hw,ho⟩ := level_bounds hl hv hu hj hz ha
    have hw₀ : 0 ≤ level L U m j := by unfold level;positivity
    have hw' := post_lower hm hs hb e hr (by linarith only [(edges hz).1,hn])
      (show v-44.49 ≤ span U by unfold span;linarith only [hv']) hw₀ hg hw ho
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ hw₀ hw' 2) (density hz)
      (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) unit_pos.le)) (sq_nonneg _))
    exact scale (amp L U m j) (down 16 (25*(j+1)^2))
  next =>
    simpa only [Nat.cast_zero,mul_zero,zero_div] using
      mul_nonneg (sq_nonneg (v-classical.fit T (v+z))) (phi_pos 0 z).le

theorem sum_slabs {f : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ j ≤ 69, ∀ z ∈ slab j, 20*(item L U m j:ℝ)/base ≤ f z)
    (n : ℕ) (hn : n ≤ 50) :
    (total L U m n:ℝ)/base ≤ ∫ z in side (20+n)..side 20, f z := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h₀ : side (20+n+1) ≤ side (20+n) := by unfold side;push_cast;linarith
    have h₁ : (item L U m (20+n):ℝ)/base ≤ ∫ z in side (20+n+1)..side (20+n), f z := by
      rw [intervalIntegral.integral_of_le h₀]
      have hl : IntegrableOn (fun _ => 20*(item L U m (20+n):ℝ)/base) (slab (20+n)) :=
        continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine le_trans ?_ (setIntegral_mono_on hl hf.integrableOn measurableSet_Ioc
        (he (20+n) (by omega)))
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₀)]
      unfold side;push_cast
      exact le_of_eq (by ring)
    rw [total,Nat.cast_add,add_div,add_comm,Nat.add_succ,
      ←intervalIntegral.integral_add_adjacent_intervals
        (show IntervalIntegrable f volume (side (20+n+1)) (side (20+n)) from hf.intervalIntegrable) hf.intervalIntegrable]
    exact add_le_add h₁ (ih (by omega))

theorem risk_bound (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (ok : checked L U m d) (hl : 4516 ≤ L) (hu : 5150 ≤ U)
    (hv : (L:ℝ) ≤ 100*v) (hv' : 100*v ≤ (U:ℝ)) :
    (d:ℝ)/1000 ≤ R (classical.fit T) v := by
  let h := classical.fit T
  let g := fun z => h (v+z)-v
  have hc : Continuous h := hb.cont
  have hg : Measurable g := by unfold g;fun_prop
  have hi : Integrable (fun z => (0-g (0+z))^2) noise := by
    simpa [g,h,noise] using R_integrable hb.cont (by norm_num : (0:ℝ) ≤ 8) hb.growth v
  have hd : R (classical.fit T) v = R g 0 := by simp [R,g,h]
  have hloss : (fun z => (0-g z)^2 * φ 0 z) = loss h v := by
    funext z;simp [g,loss]
  have hf : Integrable (loss h v) := by rw [←hloss];exact translated_int 0 hg hi
  have he := sum_slabs (L:=L) (U:=U) (m:=m) hf
    (fun _ hj _ hz => slab_bound hm hs hb e hr hl hu hv hv' hj hz) 50 (by decide)
  rw [intervalIntegral.integral_of_le (by norm_num [side])] at he
  rw [hd,translated 0 hg]
  change (d:ℝ)/1000 ≤ ∫ z, (0-g z)^2 * φ 0 z
  rw [hloss]
  refine le_trans ?_ (he.trans (setIntegral_le_integral hf
    (.of_forall fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  rw [div_le_div_iff₀ (by norm_num) (by norm_num [base,unit])]
  unfold checked at ok
  exact_mod_cast ok

end Wits.Gaussian.V14.Inward.Reach.Grid
end
end

/- Source module: V14BridgeCoreShort -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 2800
variable {T : ℝ → ℝ} {v r c u : ℝ}

theorem short_4905 (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) (hr : r ≤ 49.05)
    (hmass : Ratio r 1750000) : 52.63 < v := by
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  by_contra! hend
  by_cases h5150 : v ≤ 51.5
  · have ha := risk_bound hm hs hb e hmass grid4905_4999 (by decide) (by decide)
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [h5150])
    exact impossible (y:=49.99) e ht hr (by linarith only [hv]) (by norm_num) ha (by norm_num)
  by_cases h5210 : v ≤ 52.1
  · have ha := risk_bound hm hs hb e hmass grid4905_5150 (by decide) (by decide)
      (by push_cast; linarith only [h5150]) (by push_cast; linarith only [h5210])
    exact impossible (y:=51.5) e ht hr (by linarith only [h5150]) (by norm_num) ha (by norm_num)
  by_cases h5235 : v ≤ 52.35
  · have ha := risk_bound hm hs hb e hmass grid4905_5210 (by decide) (by decide)
      (by push_cast; linarith only [h5210]) (by push_cast; linarith only [h5235])
    exact impossible (y:=52.1) e ht hr (by linarith only [h5210]) (by norm_num) ha (by norm_num)
  by_cases h5255 : v ≤ 52.55
  · have ha := risk_bound hm hs hb e hmass grid4905_5235 (by decide) (by decide)
      (by push_cast; linarith only [h5235]) (by push_cast; linarith only [h5255])
    exact impossible (y:=52.35) e ht hr (by linarith only [h5235]) (by norm_num) ha (by norm_num)
  · have ha := risk_bound hm hs hb e hmass grid4905_5255 (by decide) (by decide)
      (by push_cast; linarith only [h5255]) (by push_cast; linarith only [hend])
    exact impossible (y:=52.55) e ht hr (by linarith only [h5255]) (by norm_num) ha (by norm_num)

theorem short_4940 (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) (hr : r ≤ 49.4)
    (hmass : Ratio r 5200000) : 52.63 < v := by
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  by_contra! hend
  by_cases h5150 : v ≤ 51.5
  · have ha := risk_bound hm hs hb e hmass grid4940_4999 (by decide) (by decide)
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [h5150])
    exact impossible (y:=49.99) e ht hr (by linarith only [hv]) (by norm_num) ha (by norm_num)
  by_cases h5210 : v ≤ 52.1
  · have ha := risk_bound hm hs hb e hmass grid4940_5150 (by decide) (by decide)
      (by push_cast; linarith only [h5150]) (by push_cast; linarith only [h5210])
    exact impossible (y:=51.5) e ht hr (by linarith only [h5150]) (by norm_num) ha (by norm_num)
  by_cases h5235 : v ≤ 52.35
  · have ha := risk_bound hm hs hb e hmass grid4940_5210 (by decide) (by decide)
      (by push_cast; linarith only [h5210]) (by push_cast; linarith only [h5235])
    exact impossible (y:=52.1) e ht hr (by linarith only [h5210]) (by norm_num) ha (by norm_num)
  by_cases h5255 : v ≤ 52.55
  · have ha := risk_bound hm hs hb e hmass grid4940_5235 (by decide) (by decide)
      (by push_cast; linarith only [h5235]) (by push_cast; linarith only [h5255])
    exact impossible (y:=52.35) e ht hr (by linarith only [h5235]) (by norm_num) ha (by norm_num)
  · have ha := risk_bound hm hs hb e hmass grid4940_5255 (by decide) (by decide)
      (by push_cast; linarith only [h5255]) (by push_cast; linarith only [hend])
    exact impossible (y:=52.55) e ht hr (by linarith only [h5255]) (by norm_num) ha (by norm_num)

/-- No smoothness, small packet variance or moment enclosure is
    assumed for the continuation beyond the first exit. -/
theorem long_only (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) :
    52.63 < v ∧ 3.23 < v-r ∧ v-r < 4.9 := by
  have hv : 52.63 < v := by
    rcases le_total r 49.05 with h|h
    · exact short_4905 hm hs hb e ht h (ratio_lo e.where_at.1)
    · exact short_4940 hm hs hb e ht e.where_at.2.le (ratio_hi h)
  exact ⟨hv,by linarith only [hv,e.where_at.2],effort_cap e ht⟩

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreLong -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Remote V13.FixedPath
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {v r c u a d θ : ℝ}

/-- Residual *analytic* inequalities. These are not inferred from a
    finite mesh by this file. They concern only a possible long exit. -/
structure BandBounds (h : ℝ → ℝ) (r v : ℝ) : Prop where
  first : r ≤ 49.25 → 0.895 ≤ onBand h r v 0
  second : 49.25 ≤ r → r ≤ 49.35 → 0.927 ≤ onBand h r v 0
  third : 49.35 ≤ r → v-r ≤ 4.15 → 0.944 ≤ onBand h r v 0
  fourth : 49.35 ≤ r → 4.15 ≤ v-r → 0.9419 ≤ onBand h r v 0.125
  omitted : 49.35 ≤ r → 4.15 ≤ v-r → -0.0003 ≤ offBand h v 0.125

structure Outer (T : ℝ → ℝ) (c u : ℝ) : Prop where
  start : Start T c u
  old : ∀ r v, Exit T (classical.fit T) c u r v → Incumbent (classical.fit T)
  long : ∀ r v, Exit T (classical.fit T) c u r v →
    52.63 < v → 3.23 < v-r → v-r < 4.9 → BandBounds (classical.fit T) r v

theorem long_exclusion (hb : Best T h) (e : Exit T h c u r v)
    (h0 : Incumbent h) (ha : BandBounds h r v) : False := by
  have hh : onBand h r v 0 ≤ row 0.04 (R h) r v := by
    rw [hb.band_identity e.best 0]
    exact le_add_of_nonneg_right (off_nonneg h v)
  rcases le_total r 49.25 with h₁|h₁
  · linarith only [hh,ha.first h₁,row_ceiling e h0 h₁]
  rcases le_total r 49.35 with h₂|h₂
  · linarith only [hh,ha.second h₁ h₂,row_ceiling e h0 h₂]
  have hu := row_ceiling e h0 e.where_at.2.le
  rcases le_total (v-r) 4.15 with h₃|h₃
  · linarith only [hh,ha.third h₂ h₃,hu]
  rw [hb.band_identity e.best 0.125] at hu
  linarith only [ha.fourth h₂ h₃,ha.omitted h₂ h₃,hu]

theorem close_end (hm : Measurable T) (hb : Best T (classical.fit T))
    (hj : Outer T c u) : EndCell T c u := by
  refine ⟨hj.start.anchor,?_⟩
  rcases hj.start.alternative hb with h'|⟨r,v,e⟩
  · exact h'
  have ht := hj.old r v e
  obtain ⟨hv,hg,hk⟩ := long_only hm hj.start hb e ht
  exact False.elim (long_exclusion hb e ht (hj.long r v e hv hg hk))

theorem close_both {w : Fin 14 → ℝ} (ht : T ∈ classical.canonical)
    (hl : Outer (flipLaw T) (-(hi θ w 0)) a) (hr : Outer T (lo θ w 12) d) :
    EndCell (flipLaw T) (-(hi θ w 0)) a ∧ EndCell T (lo θ w 12) d := by
  have hb := best_of_canonical ht
  have hf := hb.flip
  rw [←reflect_fit classical ht.1.sig] at hf
  exact ⟨close_end (ht.1.sig.comp measurable_neg).neg hf hl,close_end ht.1.sig hb hr⟩

end Wits.Gaussian.V14.Inward.Reach
end
end
