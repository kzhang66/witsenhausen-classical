/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.GainMass
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast

public import WitsBenchmark.V14BridgeCellIndex

public import WitsBenchmark.V14BridgeCoreBox
public import WitsBenchmark.V13EndPathYComparison_T
public import WitsBenchmark.V14BridgeCoreLong
public import WitsBenchmark.V14BridgeResidualRegularity
public import WitsBenchmark.V14BridgeTwoPhysical




/- Source module: V14BridgeCoreBudget -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
variable {θ x a : ℝ} {v : Fin 14 → ℝ}

def extension (z D : ℝ) :=
  let t := (49.4-z)*z/25
  0.08*D*dens classical z*(25/z)^2*(1-(1+t)*Real.exp (-t))

theorem extension_bound :
    2*extension 48.5 11.2 + 4.394e-23 ≤ 1.18e-22 := by
  have h : dens classical 48.5 ∈ Icc 0 (2.978e-22:ℝ) := by
    apply density_window 47 0.045 0.045 <;> norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  have he := (exp_window (z:=1.746) 1 (x:=0) (y:=0.746)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have ht : 0.1744 ≤ Real.exp (-1.746) := by
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
    have ha : highExp 1 0.746 ≤ 5.732 := by norm_num [highExp,Finset.sum_range_succ,Nat.factorial]
    linarith only [he,ha]
  unfold extension
  dsimp only
  rw [show ((49.4:ℝ)-48.5)*48.5/25 = 1.746 by norm_num]
  linarith only [h.2,mul_le_mul_of_nonneg_left ht h.1]

theorem lower_density {q : ℝ} (h : q ≤ dens classical a) (hx : |x| ≤ a) :
    q ≤ dens classical x := by
  refine h.trans ?_
  rw [density_identity,density_identity]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))) (by have := classical.hs; positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem periphery : 5.545e-16 ≤ dens classical 40.373 := by
  have h : dens classical 40.373 ∈ Icc 5.545e-16 1 := by
    apply density_window 32 0.5995 0.5996 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact h.1

theorem inside_density : 1.051e-10 ≤ dens classical 31.974 := by
  have h : dens classical 31.974 ∈ Icc 1.051e-10 1 := by
    apply density_window 20 0.4467 0.4468 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact h.1

def weight (j : Fin 14) : ℝ := if j = 1 ∨ j = 12 then 0.060 else 0.017
def charge (θ : ℝ) (v : Fin 14 → ℝ) (j : Fin 14) :=
  weight j * dens classical (phaseCut θ j) * v j^2
def budget (θ : ℝ) (v : Fin 14 → ℝ) (w : ℝ) :=
  benchmark-classical.optimum+1e-7*(θ-pinned)^2 + (∑ j, charge θ v j) + 0.007*w^2 ≤
    2*extension 48.5 11.2 + 4.394e-23

theorem charge_nonneg (θ : ℝ) (v : Fin 14 → ℝ) (j : Fin 14) :
    0 ≤ charge θ v j := by
  rw [charge,weight,density_identity];have := classical.hs;split <;> positivity

theorem split_budget (h : budget θ v a) :
    |θ-pinned| ≤ 3.45e-8 ∧ |a| ≤ 1.30e-10 ∧ ∀ j, charge θ v j ≤ 1.18e-22 := by
  have hc := h.trans extension_bound
  have hj := eq_6_4_left
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => charge_nonneg θ v j)
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hn,hc,hj,sq_nonneg a]
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hn,hc,hj,sq_nonneg (θ-pinned)]
  intro j
  refine (Finset.single_le_sum (f:=charge θ v) (fun i _ => charge_nonneg θ v i)
    (Finset.mem_univ j)).trans ?_
  linarith only [hc,hj,sq_nonneg a,sq_nonneg (θ-pinned)]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference (classical)
open V13 V13.FixedPath V13.Flow ClassicalBounds Central
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

theorem same_pin : Arc.pinned = pinned := rfl
theorem same_columns : Arc.arcColumns = arcColumns := rfl
theorem same_rows : Arc.liftRows = liftRows := rfl
theorem same_series : Arc.arcSeries = arcSeries := by
  have hh : Arc.cheb = cheb := by
    funext n y
    induction n using Nat.twoStepInduction with
    | zero => simp [Arc.cheb,cheb]
    | one => simp [Arc.cheb,cheb]
    | more n h1 h2 => rw [Arc.cheb,cheb,h1,h2]
  funext r t
  rw [Arc.arcSeries,arcSeries,hh];rfl

theorem same_cut : Arc.phaseCut = phaseCut := by
  funext t k
  rw [Arc.phaseCut,phaseCut,same_series,same_columns];rfl

theorem same_displaced : Arc.displaced = displaced := by
  funext t w k
  rw [Arc.displaced,displaced,same_cut]

theorem same_profile : Arc.raised = raised := by
  have hs : Arc.cheb = cheb := by
    funext n y
    induction n using Nat.twoStepInduction with
    | zero => simp [Arc.cheb,cheb]
    | one => simp [Arc.cheb,cheb]
    | more n h1 h2 => rw [Arc.cheb,cheb,h1,h2]
  funext t w k x
  simp only [Arc.raised,raised,Arc.lifted,lifted,same_rows,Arc.realSignal,realSignal,
    Arc.cellSeries,cellSeries,Arc.coeffRow,coeffRow,Arc.localZ,localZ,Arc.phaseLength,
    phaseLength,same_columns,same_cut,same_series,hs]
  rfl

theorem Box.interior_eq (b : Box θ v) : Arc.interior v = v := by
  funext j
  rw [Arc.interior]
  split
  next h => rcases h with rfl|rfl;exact b.first.symm;exact b.last.symm
  rfl

theorem density_same (x : ℝ) : sourcePdf x = dens classical x := by
  rw [density_identity,show classical.σ = 5 by rfl,sourcePdf,sourceShape,unitFactor,
    mul_inv_rev,div_eq_mul_inv,neg_div]
  norm_num
  ring

theorem slots : Function.Bijective Arc.slot := by
  let l : Fin 12 → Fin 12 := ![11,10,9,8,7,6,0,1,2,3,4,5]
  have h : Function.LeftInverse l Arc.slot := by intro i;fin_cases i <;> apply Fin.ext <;> rfl
  have g : Function.Surjective Arc.slot := Finite.surjective_of_injective h.injective
  exact ⟨h.injective,g⟩

theorem v_agree (θ : ℝ) (v : Fin 14 → ℝ) : Arc.Vcost θ v = actualV θ v := by
  unfold Arc.Vcost actualV velSq
  congr 1
  apply Finset.sum_bijective Arc.slot slots (fun _ => by simp)
  intro k _
  simp only [Arc.rank,same_cut,switchWeight,Flow.left,Flow.cut,trialCells,
    zero_mul,add_zero,density_same]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreResidual -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference (classical)
open V13 V13.FixedPath V13.Flow Link ClassicalBounds Central
set_option maxHeartbeats 5800000
set_option maxRecDepth 16000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ} {L : Fin 13 → ℝ}

theorem core_mid : mid = Reference.Rule.coreD := by
  ext y;change (¬ (49.4:ℝ) < |y|) ↔ _
  rw [not_lt,abs_le];rfl

theorem Box.on_cell (b : Box θ v) (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) :
    x ∈ mid ∧ Arc.label θ v x = i := by
  have he := endpoint_pair θ b.first b.last
  have h0 : displaced θ v 0 ≤ x :=
    (b.ordered.monotone (Fin.zero_le i.castSucc)).trans hx.1.le
  have hN : x ≤ displaced θ v (Fin.last 13) :=
    hx.2.le.trans (b.ordered.monotone (Fin.le_last i.succ))
  have hm : x ∈ mid := by
    rw [core_mid]
    rw [he.1] at h0
    rw [he.2] at hN
    exact ⟨h0,hN⟩
  refine ⟨hm,?_⟩
  rw [Arc.label,b.interior_eq,same_displaced]
  let k := Arc.indexUpTo (displaced θ v) 12 (by decide) x
  have hk : x ∈ Icc (lo θ v k) (hi θ v k) := Arc.index_mem (displaced θ v) 12 (by decide) h0 hN
  change k = i
  apply le_antisymm
  · apply le_of_not_gt;intro ht
    have hh : i.succ ≤ k.castSucc := ht
    exact not_le_of_gt hx.2 ((b.ordered.monotone hh).trans hk.1)
  · apply le_of_not_gt;intro ht
    have hh : k.succ ≤ i.castSucc := ht
    exact not_le_of_gt hx.1 (hk.2.trans (b.ordered.monotone hh))

/-- Compare the unnormalised integral along the variational path to the
    signal error on the original Gaussian. The moving endpoints have zero
    mass and the rule at a shared endpoint is immaterial. -/
theorem w_agree (ht : T ∈ classical.canonical) (b : Box θ v)
    (ha : permitted θ v T L) :
    actualW θ v T = Arc.Wcost T θ v (Arc.label θ v) := by
  let e := Arc.residualD T θ v (Arc.label θ v)
  have hi : Integrable (fun x => e x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  have hm : (∫ x in Reference.Rule.coreD, e x^2 ∂classical.source) =
      ∫ x, e x^2 ∂classical.source := by
    rw [←core_mid,←integral_indicator mid_meas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hh : x ∈ mid
    · rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh];simp [e,Arc.residualD,hh]
  have he := endpoint_pair θ b.first b.last
  have hp := (path_data b.small b.smallV ht.1.sig ha).1
  have ht' : travelSq θ v T =
      whole θ v (fun i x => (T x-raised θ v i x)^2) :=
    test_labels b.small b.smallV hp (F:=fun p => p.2^2) (by fun_prop)
  unfold actualW Arc.Wcost Reference.rms
  congr 1
  rw [ht',←hm,←whole_rule he hi]
  unfold whole
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu := proper_interval b.small b.smallV j
  rw [intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_of_le hu.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  obtain ⟨hm',hj⟩ := b.on_cell (i:=j) hy
  simp only [e,Arc.residualD,indicator_of_mem hm',hj,same_profile]

theorem cost_agree (ht : T ∈ classical.canonical) (b : Box θ v) :
    finalCost θ v T = Allocation.inside classical TwoPass.D T := by
  obtain ⟨_,hb,hc⟩ := window_admissible ht
  rw [←final_identity,physical_cost (represents_final (endpoint_pair θ b.first b.last) T) hb hc,
    Allocation.inside,show classical.k^2 = 0.04 by norm_num [classical]]
  rfl

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreProjection -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {θ x w a b : ℝ} {v : Fin 14 → ℝ} {j : Fin 13} {T S : ℝ → ℝ}

/-- Only the true rows retained up to the second cutoff enter the norm. -/
def kept := Icc (-48.5:ℝ) 48.5
def err (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  Arc.residualD T θ v (Arc.label θ v)
def trimmed (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  Real.sqrt (∫ x in kept, err T θ v x ^ 2 ∂classical.source)
def Slopes (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∀ i, Inner i → slope T (lo θ v i) (hi θ v i)

/-- This implication allows either constant continuation in the paper
    or any other integrable continuation satisfying the same estimate. -/
theorem keep_budget (he : ∀ᵐ x ∂classical.source, x ∈ kept → T x = S x)
    (hi : Integrable (fun x => err S θ v x ^ 2) classical.source)
    (hb : budget θ v (Arc.Wcost S θ v (Arc.label θ v))) :
    budget θ v (trimmed T θ v) := by
  have hf : (∫ x in kept, err T θ v x ^ 2 ∂classical.source) =
      ∫ x in kept, err S θ v x ^ 2 ∂classical.source := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet kept from measurableSet_Icc),
      ae_restrict_of_ae he] with x hx he'
    by_cases hy : x ∈ mid
    · simp only [err,Arc.residualD,indicator_of_mem hy,he' hx]
    · simp only [err,Arc.residualD,indicator_of_notMem hy]
  have hm : trimmed T θ v ≤ Arc.Wcost S θ v (Arc.label θ v) := by
    rw [trimmed,hf]
    exact Real.sqrt_le_sqrt (setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _))
  apply le_trans _ hb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2) (by norm_num))

theorem kept_probe (ht : T ∈ classical.canonical)
    (h : trimmed T θ v ≤ 1.30e-10) (hc : |(a+b)/2| ≤ 36.9) :
    ∃ x ∈ middle a b, |err T θ v x| < 0.003 := by
  have hs : middle a b ⊆ kept := by
    have ha := abs_le.mp hc
    intro x hx
    constructor <;> linarith only [ha.1,ha.2,hx.1,hx.2]
  have hi : Integrable (fun x => err T θ v x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  by_contra! hn
  have h₀ : IntegrableOn (fun _ => (0.003:ℝ)^2) (middle a b) classical.source :=
    (integrable_const _).integrableOn
  have h₁ := setIntegral_mono_on h₀ hi.integrableOn (show MeasurableSet (middle a b) from measurableSet_Icc)
    (fun y hy => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.003) (hn y hy) 2)
  have h₂ := integral_mono_measure (Measure.restrict_mono hs (le_refl classical.source))
    (Eventually.of_forall fun y => sq_nonneg _) hi.integrableOn
  rw [setIntegral_const,smul_eq_mul] at h₁
  unfold trimmed at h
  linarith only [h₁,h₂,(Real.sqrt_le_iff.mp h).2,mass_middle hc]

theorem on_kept (ht : T ∈ classical.canonical) (g : Box θ v)
    (he : trimmed T θ v ≤ 1.30e-10) (hs : Slopes T θ v) (hj : Inner j)
    (hx : x ∈ Ioo (lo θ v j) (hi θ v j)) :
    |T x-T (midpoint θ v j)| ≤ 0.179 ∧ |T x-phaseCenter θ j| < 0.356 := by
  obtain ⟨hw,hb,hc⟩ := g.spacing hj
  obtain ⟨y,hy,he'⟩ := kept_probe ht he hc
  have hmid : midpoint θ v j ∈ Ioo (lo θ v j) (hi θ v j) := by
    unfold midpoint;constructor <;> linarith only [hw]
  have hy' : y ∈ Ioo (lo θ v j) (hi θ v j) := by
    constructor <;> linarith only [hw,hy.1,hy.2]
  have hm : |x-midpoint θ v j| ≤ 4.25 := by
    unfold midpoint;rw [abs_le];constructor <;> linarith only [hb,hx.1,hx.2]
  have hu : |x-y| ≤ 4.35 := by
    rw [abs_le];constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hb]
  refine ⟨((hs j hj).diff hx hmid).trans (by linarith only [hm]),?_⟩
  obtain ⟨hym,hyj⟩ := g.on_cell hy'
  rw [err,Arc.residualD,indicator_of_mem hym,hyj,same_profile] at he'
  have hp := profile_deviation g.small ((extension_size g.small g.smallV
    (i:=j) (x:=y) ⟨hy'.1.le,hy'.2.le⟩).trans (by norm_num)) j
  have hd := lift_size g.smallV j
  rw [raised,realSignal] at he'
  rw [abs_lt] at he' ⊢
  obtain ⟨ha,ha'⟩ := abs_le.mp ((hs j hj).diff hx hy')
  obtain ⟨hk,hk'⟩ := abs_le.mp hp
  obtain ⟨hl,hl'⟩ := abs_le.mp hd
  constructor <;> linarith only [ha,ha',hk,hk',hl,hl',he'.1,he'.2,hu]

theorem in_cells (ht : T ∈ classical.canonical) (g : Box θ v)
    (he : trimmed T θ v ≤ 1.30e-10) (hs : Slopes T θ v) : InCells T θ v := by
  intro i hi' y hy
  obtain ⟨h,k⟩ := on_kept ht g he hs hi' hy
  exact ⟨h,k.trans (by norm_num)⟩

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreWitness -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {θ x a b u c : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem light_mass (ha : -40.9 ≤ a) (hb : b ≤ 40.9) (hw : b-a = 0.45) :
    9e-17 ≤ classical.source.real (Icc a b) := by
  have hd : dens classical 40.9 ∈ Icc 2e-16 1 := by
    apply density_window 33 0.4562 0.4562 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  have hi : Integrable ((Icc a b).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Icc
  obtain ⟨hf,he⟩ := Gain.to_density (p:=classical) hi
  have h : (fun x => dens classical x * (Icc a b).indicator (fun _ => (1:ℝ)) x) =
      (Icc a b).indicator (dens classical) := by
    funext y;by_cases hy : y ∈ Icc a b <;> simp [hy]
  rw [h] at hf he
  rw [integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [←he]
  have hk : IntegrableOn (fun _ => (2e-16:ℝ)) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine le_trans ?_ (setIntegral_mono_on hk ((integrable_indicator_iff measurableSet_Icc).mp hf)
    measurableSet_Icc ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,hw];norm_num
  intro y hy
  exact lower_density hd.1 (abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩)

theorem tip_probe (ht : T ∈ classical.canonical)
    (h : trimmed T θ v ≤ 1.30e-10) (ha : -40.9 ≤ a) (hb : b ≤ 40.9) (hw : b-a = 0.45) :
    ∃ x ∈ Icc a b, |err T θ v x| < 0.014 := by
  have hs : Icc a b ⊆ kept := Icc_subset_Icc (by linarith only [ha]) (by linarith only [hb])
  have hi : Integrable (fun x => err T θ v x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  by_contra! hn
  have h₀ : IntegrableOn (fun _ => (0.014:ℝ)^2) (Icc a b) classical.source :=
    (integrable_const _).integrableOn
  have h₁ := setIntegral_mono_on h₀ hi.integrableOn measurableSet_Icc
    (fun y hy => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.014) (hn y hy) 2)
  have h₂ := integral_mono_measure (Measure.restrict_mono hs (le_refl classical.source))
    (Eventually.of_forall fun y => sq_nonneg _) hi.integrableOn
  rw [setIntegral_const,smul_eq_mul] at h₁
  unfold trimmed at h
  linarith only [h₁,h₂,(Real.sqrt_le_iff.mp h).2,light_mass ha hb hw]

/-- A local description of the incoming trace and the separated
    alternatives. No numerical range for the trace is included. -/
structure Seed (T : ℝ → ℝ) (c u : ℝ) : Prop where
  lower : ∀ y ∈ Ioo c 49.4, u ≤ T y
  close : ∀ y ∈ Ioo c (c+0.5), T y ≤ u+0.037
  gap : ∀ y ∈ Ioo c 49.4, T y ≤ u+0.50 ∨ u+5.50 < T y
  early : ∀ y ∈ Ioo c 48.5, T y ≤ u+0.50

theorem Seed.initialize (h : Seed T c u) (hc : c ∈ Icc (40.36966:ℝ) 40.37367)
    (hx : x ∈ Icc (40.38:ℝ) 40.83) (hy : T x ∈ Icc (44.536:ℝ) 44.654) :
    Start T c u := by
  have hu : c < x := by linarith only [hx.1,hc.2]
  have hl := h.lower x ⟨hu,by linarith only [hx.2]⟩
  have hh := h.close x ⟨hu,by linarith only [hc.1,hx.2]⟩
  exact ⟨⟨by linarith only [hc.1],by linarith only [hc.2]⟩,
    ⟨by linarith only [hy.1,hh],by linarith only [hy.2,hl]⟩,h.lower,h.gap,h.early⟩

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreLocation -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {θ x w : ℝ} {v : Fin 14 → ℝ} {j : Fin 14}

theorem cutoff_ref (h₀ : j ≠ 0) (h₁ : j ≠ 13) :
    |cutRef j| ≤ 40.372 ∧ ((¬ (j = 1 ∨ j = 12)) → |cutRef j| ≤ 31.973) := by
  have hc : ∀ k : Fin 14, k ≠ 0 → k ≠ 13 →
      (cutZ k).natAbs*1000 ≤ 40372*arcScale ∧
      ((¬ (k = 1 ∨ k = 12)) → (cutZ k).natAbs*1000 ≤ 31973*arcScale) := by decide +kernel
  obtain ⟨h,h'⟩ := hc j h₀ h₁
  rw [cutRef,abs_div,abs_of_pos arith_scale]
  constructor
  · have hh : (|(cutZ j:ℝ)|)*1000 ≤ 40372*(arcScale:ℝ) := by
      rw [←Int.cast_abs,←Int.natCast_natAbs];exact_mod_cast h
    rw [div_le_iff₀ arith_scale]
    linarith only [hh]
  intro ht
  have hh : (|(cutZ j:ℝ)|)*1000 ≤ 31973*(arcScale:ℝ) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs];exact_mod_cast h' ht
  rw [div_le_iff₀ arith_scale]
  linarith only [hh]

theorem cut_bounds (h : budget θ v w) (h₀ : j ≠ 0) (h₁ : j ≠ 13) :
    |v j| ≤ 0.00189 ∧ ((¬ (j=1 ∨ j=12)) → |v j| ≤ 8.15e-6) := by
  obtain ⟨ht,_,hb⟩ := split_budget h
  have hd := cut_drift (θ:=θ) (ht.trans (by norm_num)) j
  have hu := abs_sub_abs_le_abs_sub (phaseCut θ j) (cutRef j)
  obtain ⟨hc,hc'⟩ := cutoff_ref h₀ h₁
  specialize hb j
  rw [charge,weight] at hb
  split at hb
  next he =>
    have hf := lower_density (x:=phaseCut θ j) periphery (by linarith only [hc,hd,hu])
    refine ⟨?_,fun hh => (hh he).elim⟩
    rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hb,mul_le_mul_of_nonneg_right hf (sq_nonneg (v j))]
  next he =>
    have hf := lower_density (x:=phaseCut θ j) inside_density (by linarith only [hc' he,hd,hu])
    have hs : |v j| ≤ 8.15e-6 := by
      rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
      linarith only [hb,mul_le_mul_of_nonneg_right hf (sq_nonneg (v j))]
    exact ⟨hs.trans (by norm_num),fun _ => hs⟩

theorem box_of_budget (h : budget θ v w) (ha : v 0 = 0) (hb : v 7 = 0) (hc : v 13 = 0) :
    Box θ v := by
  refine ⟨(split_budget h).1,?_,ha,hb,hc⟩
  intro k
  by_cases h0 : k=0
  · rw [h0,ha];norm_num
  by_cases h1 : k=13
  · rw [h1,hc];norm_num
  exact (cut_bounds h h0 h1).1

theorem Box.endpoints (b : Box θ v) :
    -(hi θ v 0) ∈ Icc (40.36966:ℝ) 40.37367 ∧
    lo θ v 12 ∈ Icc (40.36966:ℝ) 40.37367 := by
  have hh : |cutRef 1+40.371663| ≤ 0.000001 ∧ |cutRef 12-40.371663| ≤ 0.000001 := by
    rw [cutRef,cutRef,show cutZ 1 = -32297330490771480672000 by decide +kernel,
      show cutZ 12 = 32297330490771661380800 by decide +kernel]
    norm_num [arcScale,abs_le]
  change -(phaseCut θ 1 + v 1) ∈ _ ∧ phaseCut θ 12 + v 12 ∈ _
  have hb (k : Fin 14) := abs_le.mp (cut_drift b.small k)
  have hd (k : Fin 14) := abs_le.mp (b.shift k)
  obtain ⟨h1,h2⟩ := abs_le.mp hh.1
  obtain ⟨h3,h4⟩ := abs_le.mp hh.2
  constructor
  · constructor <;> linarith only [h1,h2,(hb 1).1,(hb 1).2,(hd 1).1,(hd 1).2]
  · constructor <;> linarith only [h3,h4,(hb 12).1,(hb 12).2,(hd 12).1,(hd 12).2]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreTip -/
@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
variable {θ z x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def smallTerms (i : Fin 13) := ∑ k : Fin 9, absRow (coeffRow i k.succ.succ)

theorem tips : ∀ i : Fin 13, i=0 ∨ i=12 →
    135*(arcScale:ℤ) ≤ 1000*central (coeffRow i 1) ∧
    V13.FixedPath.movement (coeffRow i 1)*1000 ≤ 11*arcScale ∧
    smallTerms i*400 ≤ arcScale := by decide +kernel

theorem tip_coeff (g : Box θ v) (hi' : i=0 ∨ i=12) :
    0.134 ≤ arcSeries (coeffRow i 1) (phaseVar θ) := by
  have hd := arc_drift _ (normalized_phase g.small) (tips i hi').2.1
  rw [series_zero] at hd
  have hc : 135*(arcScale:ℝ) ≤ 1000*(central (coeffRow i 1):ℝ) := by
    exact_mod_cast (tips i hi').1
  have hh : 0.135 ≤ (central (coeffRow i 1):ℝ)/arcScale := by
    rw [le_div_iff₀ arith_scale]
    linarith only [hc]
  linarith only [hh,(abs_le.mp hd).1]

theorem tip_remainder (g : Box θ v) (hi' : i=0 ∨ i=12) (hz : |z| ≤ 1.001) :
    |cellSeries θ i z-phaseCenter θ i-arcSeries (coeffRow i 1) (phaseVar θ)*z| ≤ 0.003 := by
  have hs : |phaseVar θ| ≤ 1 := (normalized_phase g.small).trans (by norm_num)
  have hp := arith_scale
  have hb : (smallTerms i:ℝ)*400 ≤ arcScale := by exact_mod_cast (tips i hi').2.2
  have hh : (smallTerms i:ℝ)/arcScale*1.2 ≤ 0.003 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hb]
  rw [V13.FixedPath.residual,Fin.sum_univ_succ]
  change |arcSeries (coeffRow i 1) (phaseVar θ)*z + _ - _| ≤ _
  rw [add_sub_cancel_left]
  refine le_trans ?_ hh
  rw [smallTerms,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 => arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (real_coeff _ hs) (extended_range hz _ (by omega))
    (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hp.le)

theorem tip_centers (g : Box θ v) :
    phaseCenter θ 0 ∈ Icc (-44.726:ℝ) (-44.725) ∧
    phaseCenter θ 12 ∈ Icc (44.725:ℝ) 44.726 := by
  have h := center_drift g.small 0
  have k := center_drift g.small 12
  rw [centerRef,show centerN 0 = 4219865245248359439200 by decide +kernel] at h
  rw [centerRef,show centerN 12 = 75780134754751853474400 by decide +kernel] at k
  norm_num [arcScale,abs_le] at h k
  constructor <;> constructor <;> linarith

theorem tip_right (g : Box θ v) (hx : x ∈ Icc (40.38:ℝ) 40.83) :
    x ∈ Ioo (lo θ v 12) (hi θ v 12) ∧ raised θ v 12 x ∈ Icc 44.55 44.64 := by
  have he := (Link.endpoint_pair θ g.first g.last).2
  have hh : x ∈ Ioo (lo θ v 12) (hi θ v 12) := by
    exact ⟨by linarith only [hx.1,g.endpoints.2.2],lt_of_lt_of_eq (by linarith only [hx.2]) he.symm⟩
  have ha : |localZ θ 12 x| ≤ 1.001 :=
    (extension_size g.small g.smallV ⟨hh.1.le,hh.2.le⟩).trans (by norm_num)
  have hl : 6.58 < phaseLength θ 12 := (lengths g.small 12).1
  have hz : localZ θ 12 x ≤ -0.84 := by
    have h := g.endpoints.2.1
    change 40.36966 ≤ phaseCut θ 12 + v 12 at h
    rw [localZ,sub_le_iff_le_add,div_le_iff₀ (by linarith only [hl])]
    change 2*(x-phaseCut θ 12) ≤ _
    linarith only [h,(abs_le.mp (g.shift 12)).2,hx.2,hl]
  have h₁ := tip_coeff (i:=12) g (Or.inr rfl)
  have h₂ := tip_remainder g (Or.inr rfl) ha
  have h₃ := lift_size g.smallV 12
  have h₄ := profile_deviation g.small ha 12
  have h₅ := (tip_centers g).2
  refine ⟨hh,?_⟩
  rw [raised,realSignal]
  constructor
  · linarith only [(abs_le.mp h₄).1,(abs_le.mp h₃).1,h₅.1]
  · linarith only [(abs_le.mp h₂).2,(abs_le.mp h₃).2,h₅.2,hz,
      mul_le_mul_of_nonpos_right h₁ (hz.trans (by norm_num))]

theorem tip_left (g : Box θ v) (hx : x ∈ Icc (-40.83:ℝ) (-40.38)) :
    x ∈ Ioo (lo θ v 0) (hi θ v 0) ∧ -raised θ v 0 x ∈ Icc 44.55 44.64 := by
  have he := (Link.endpoint_pair θ g.first g.last).1
  have hh : x ∈ Ioo (lo θ v 0) (hi θ v 0) := by
    exact ⟨lt_of_eq_of_lt he (by linarith only [hx.1]),by linarith only [hx.2,g.endpoints.1.2]⟩
  have ha : |localZ θ 0 x| ≤ 1.001 :=
    (extension_size g.small g.smallV ⟨hh.1.le,hh.2.le⟩).trans (by norm_num)
  have hl : 6.58 < phaseLength θ 0 := (lengths g.small 0).1
  have hz : 0.84 ≤ localZ θ 0 x := by
    have h := g.endpoints.1.1
    change 40.36966 ≤ -(phaseCut θ 1 + v 1) at h
    rw [localZ,le_sub_iff_add_le,le_div_iff₀ (by linarith only [hl])]
    have hd : phaseLength θ 0 = phaseCut θ 1 - phaseCut θ 0 := rfl
    change _ ≤ 2*(x-phaseCut θ 0)
    linarith only [h,(abs_le.mp (g.shift 1)).1,hx.1,hl,hd]
  have h₁ := tip_coeff (i:=0) g (Or.inl rfl)
  have h₂ := tip_remainder g (Or.inl rfl) ha
  have h₃ := lift_size g.smallV 0
  have h₄ := profile_deviation g.small ha 0
  have h₅ := (tip_centers g).1
  refine ⟨hh,?_⟩
  rw [raised,realSignal]
  constructor
  · linarith only [(abs_le.mp h₄).2,(abs_le.mp h₃).2,h₅.2]
  · linarith only [(abs_le.mp h₂).1,(abs_le.mp h₃).1,h₅.1,hz,
      mul_le_mul_of_nonneg_right h₁ (le_trans (by norm_num) hz)]

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreEnter -/
@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Remote Allocation
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {θ x a d c u : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem first_traces (ht : T ∈ classical.canonical) (g : Box θ v)
    (hw : trimmed T θ v ≤ 1.30e-10)
    (hl : Seed (flipLaw T) (-(hi θ v 0)) a) (hr : Seed T (lo θ v 12) d) :
    Start (flipLaw T) (-(hi θ v 0)) a ∧ Start T (lo θ v 12) d := by
  constructor
  · obtain ⟨y,hy,he⟩ := tip_probe (a:=-40.83) (b:=-40.38) ht hw
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hy',hp⟩ := tip_left g hy
    obtain ⟨hm,hj⟩ := g.on_cell hy'
    rw [err,Arc.residualD,indicator_of_mem hm,hj,same_profile,abs_lt] at he
    refine hl.initialize (x:=-y) g.endpoints.1
      ⟨by linarith only [hy.2],by linarith only [hy.1]⟩ ?_
    rw [flipLaw,neg_neg]
    constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
  · obtain ⟨y,hy,he⟩ := tip_probe (a:=40.38) (b:=40.83) ht hw
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hy',hp⟩ := tip_right g hy
    obtain ⟨hm,hj⟩ := g.on_cell hy'
    rw [err,Arc.residualD,indicator_of_mem hm,hj,same_profile,abs_lt] at he
    refine hr.initialize g.endpoints.2 hy ?_
    constructor <;> linarith only [he.1,he.2,hp.1,hp.2]

/-- Assumptions on the two rays BEFORE using the joint cost comparison.
    In particular no bound on the location of the 6th cut, the height
    of its outgoing trace, or the absence of a later exit is presumed. -/
structure Ray (T : ℝ → ℝ) (c u : ℝ) : Prop where
  seed : Seed T c u
  old : ∀ r v, Exit T (classical.fit T) c u r v → Incumbent (classical.fit T)
  long : ∀ r v, Exit T (classical.fit T) c u r v →
    52.63 < v → 3.23 < v-r → v-r < 4.9 → BandBounds (classical.fit T) r v

structure Entry (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (a d : ℝ) : Prop where
  zero : v 0 = 0
  pin : v 7 = 0
  last : v 13 = 0
  price : budget θ v (trimmed T θ v)
  smooth : Slopes T θ v
  left : Ray (flipLaw T) (-(hi θ v 0)) a
  right : Ray T (lo θ v 12) d

theorem Entry.cells (h : Entry T θ v a d) (ht : T ∈ classical.canonical) :
    Box θ v ∧ InCells T θ v ∧ EndCell (flipLaw T) (-(hi θ v 0)) a ∧
    EndCell T (lo θ v 12) d := by
  have g := box_of_budget h.price h.zero h.pin h.last
  have hw := (le_abs_self _).trans (split_budget h.price).2.1
  obtain ⟨hl,hr⟩ := first_traces ht g hw h.left.seed h.right.seed
  exact ⟨g,in_cells ht g hw h.smooth,close_both ht
    ⟨hl,h.left.old,h.left.long⟩ ⟨hr,h.right.old,h.right.long⟩⟩

theorem Entry.permits (h : Entry T θ v a d) (ht : T ∈ classical.canonical) :
    permitted θ v T (offsets T θ v a d) := by
  obtain ⟨b,hc,hl,hr⟩ := h.cells ht
  exact permit_from_cells b hc hl hr

end Wits.Gaussian.V14.Inward.Reach
end
end
