/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13ActTriangle_T_M
public import WitsBenchmark.V14OuterE22Terminal

public import WitsBenchmark.V14OuterE22Region

public import Wits.Central
public import Wits.GainInverse
public import Wits.GainMass
public import Wits.GaussianRisk
public import Wits.Projection
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior

public import WitsBenchmark.V14OuterTangent
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14BridgeCoreDyadic
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast


public import WitsBenchmark.V14OuterNominalStart



public import WitsBenchmark.V14BridgeCoreEnter

/- Source module: V14OuterE22Minkowski -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {T S h g : ℝ → ℝ} {θ z x a q m w : ℝ} {c : Cut → ℝ}

theorem offset_norm (p : Parameters) (a z q : ℝ) :
    Real.sqrt (∫ _ in Ioc a z, q^2 ∂p.source) ≤ |q| *Real.sqrt (Q p a) := by
  rw [setIntegral_const,smul_eq_mul,mul_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (measureReal_mono Ioc_subset_Ioi_self)) (abs_nonneg _)

theorem terminal_minkowski (ht : Remote.Policy p T g) (alt : Bool) (θ a z q : ℝ) :
    Real.sqrt (∫ x in Ioc a z, (T x-edge alt θ x)^2 ∂p.source) ≤
      Real.sqrt (∫ x in Ioc a z, (T x-edge alt θ x-q)^2 ∂p.source)+|q| *Real.sqrt (Q p a) := by
  have hc : Continuous (edge alt θ) :=
    continuous_iff_continuousAt.mpr fun x => (edge_deriv alt θ x).continuousAt
  have hi := (memLp_two_iff_integrable_sq ((ht.adm.sig.sub hc.measurable).sub measurable_const).aestronglyMeasurable).mpr
    (at_terminal ht alt θ a z q)
  have hr := Tail.rms_triangle (f:=fun x => T x-edge alt θ x) (g:=fun _ => q)
    (h:=fun _ => 0) hi (by simp only [sub_zero]; exact memLp_const _)
  simp only [sub_zero] at hr
  exact hr.trans (add_le_add le_rfl (offset_norm _ _ _ _))

theorem norm_transfer (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (hs : Admissible (p.source.restrict (Icc (-49.4) 49.4)) S h)
    (ht : Remote.Policy p T g) (alt : Bool) (ha : 40.36 ≤ position alt c) (hz : z < 49.4)
    (he : EqOn (orient alt S) T (Ioc (position alt c) z))
    (hd : ∀ i, |diffcut c θ i| ≤ m) (hw : |norm p 49.4 (anchorSignal θ c) S| ≤ w) :
    Real.sqrt (∫ x in Ioc (position alt c) z, (T x-edge alt θ x)^2 ∂p.source) ≤
      w+1.10*m*1.89e-8 := by
  have hu := Real.sqrt_le_sqrt (observed hθ hc hs alt (by linarith only [ha]) hz he)
  rw [Real.sqrt_sq_eq_abs] at hu
  have hv : Real.sqrt (Q p (position alt c)) ≤ 1.89e-8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(small hp ha).trans (by norm_num)⟩
  have hm := (abs_nonneg _).trans (hd 0)
  exact (terminal_minkowski ht alt θ (position alt c) z (translate alt θ c)).trans
    (add_le_add (hu.trans hw) (mul_le_mul (offsets hd alt).2 hv (Real.sqrt_nonneg _) (by positivity)))
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Rows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ I : ℝ} {c : Cut → ℝ} {u : Bool → ℝ}

def lastError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (alt : Bool) (z : ℝ) :=
  Real.sqrt (∫ x in Ioc (position alt c) z, (orient alt T x-edge alt θ x)^2 ∂p.source)

namespace Region
variable (b : Region p T h θ I c u)
include b

theorem first_comparison (hg : gramBound p T θ c 47) :
    |θ-phase| < 1.76e-7 ∧ (∀ i, |diffcut c θ i| < 0.00965) ∧ |rowError p T θ c 47| < 6.63e-10 ∧
    ∀ alt, position alt c ∈ Ioo (40.36:ℝ) 40.382 ∧ lastError p T θ c alt 47 < 8.7e-10 ∧
      44.40 < u alt ∧ ∀ x ∈ Ioc (position alt c) 48.5, orient alt T x-u alt ∈ Ico (0:ℝ) 0.5 := by
  have hw (alt : Bool) : orient alt T 47-u alt < 0.5 :=
    (first_stop (b.terminal alt).1 b.cost (b.terminal alt).2.1.le
      ⟨by linarith only [(b.side alt).endcut.2],le_rfl⟩).2
  obtain ⟨hh,ha⟩ := b.end_budget le_rfl hw (d:=13.6) (fun _ => Or.inl ⟨rfl,rfl⟩) hg
  obtain ⟨hθ,hd,hh'⟩ := initial b.scale b.phaseBound (drop_term b.baseline hh)
  refine ⟨hθ,hd,hh',fun alt => ?_⟩
  have hpos := (offsets (fun i => (hd i).le) alt).1
  have hc := cut_first alt hθ.le hpos
  have he : lastError p T θ c alt 47 < 8.7e-10 :=
    (norm_transfer b.scale (b.phaseBound.trans (by norm_num)) b.moved ha (b.ray alt) alt
      hc.1.le (by norm_num : (47:ℝ) < 49.4) (terminal_kept T alt
        (by linarith only [hc.1]) (by norm_num)) (fun i => (hd i).le) hh'.le).trans_lt (by norm_num)
  exact ⟨hc,he,to_second (b.terminal alt).1 b.cost (b.terminal alt).2.1.le alt hθ.le hpos
    (Real.sqrt_le_iff.mp he.le).2⟩

theorem second_comparison (hg : gramBound p T θ c 47) (hg' : gramBound p T θ c 48.5) :
    |θ-phase| < 3.45e-8 ∧ (∀ i, |diffcut c θ i| < 0.00189) ∧ |rowError p T θ c 48.5| < 1.30e-10 ∧
    V p θ c < 8.35e-11 ∧ |rowError p T θ c 48.5|+2.8*V p θ c < 3.65e-10 ∧
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T 48.5) h ∧
    ∀ alt, lastError p T θ c alt 48.5 < 1.70e-10 ∧ position alt c ∈ Ioo (40.369:ℝ) 40.382 ∧
      u alt ∈ Ioo (44.49:ℝ) 44.66 ∧ ∀ x ∈ Ioc (position alt c) 48.5,
        orient alt T x ∈ Ioo (44.49:ℝ) 45.20 := by
  have hf := (b.first_comparison hg).2.2.2
  have hw (alt : Bool) : orient alt T 48.5-u alt < 0.5 :=
    ((hf alt).2.2.2 _ ⟨by linarith only [(hf alt).1.2],le_rfl⟩).2
  obtain ⟨hh,ha⟩ := b.end_budget (by norm_num) hw (d:=11.2)
    (fun alt => Or.inr ⟨rfl,by linarith only [(hf alt).2.2.1],rfl⟩) hg'
  obtain ⟨hθ,hd,hh',hv,hin⟩ := final b.scale b.phaseBound (drop_term b.baseline hh)
  refine ⟨hθ,hd,hh',hv,hin,ha,fun alt => ?_⟩
  have hpos := (offsets (fun i => (hd i).le) alt).1
  have hc := cut_second alt hθ.le hpos
  have he : lastError p T θ c alt 48.5 < 1.70e-10 :=
    (norm_transfer b.scale (b.phaseBound.trans (by norm_num)) b.moved ha (b.ray alt) alt
      (by linarith only [hc.1]) (by norm_num : (48.5:ℝ) < 49.4) (terminal_kept T alt
        (by linarith only [hc.1]) (by norm_num)) (fun i => (hd i).le) hh'.le).trans_lt (by norm_num)
  exact ⟨he,conclusion (b.terminal alt).1 b.cost (b.terminal alt).2.1.le alt hθ.le hpos
    (Real.sqrt_le_iff.mp he.le).2⟩
end Region
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14BridgeJointData -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem same_knots : ∀ i, Outer.Local13.cuts i = arcColumns (initial i) ∧
    (arcColumns (initial i)).length = 21 := by decide +kernel

theorem same_tables : ∀ i, (Outer.Local13.cells i).length = 11 ∧
    ∀ k : Fin 11, (Outer.Local13.cells i).getD k.val [] = coeffRow i k ∧
      (coeffRow i k).length = 21 ∧ Outer.Lift.matrix i k = atIndex (liftRows i) k.val := by
  decide +kernel

theorem chebyshev (k : ℕ) (x : ℝ) : Outer.cheb k x = V13.FixedPath.cheb k x := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h₁ h₂ => rw [Outer.recur,V13.FixedPath.recur,h₁,h₂]

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeJointLocalForm -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem evaluated {α : Type} (d : α) (x : ℝ) (u : α → ℝ) (xs : List α) (k : ℕ) :
    Outer.evaluate x u k xs =
    ∑ j ∈ Finset.range xs.length, V13.FixedPath.cheb (k+j) x * u (xs.getD j d) := by
  induction xs generalizing k with
  | nil => simp [Outer.evaluate]
  | cons c cs ih =>
    rw [Outer.evaluate,chebyshev,ih,List.length_cons,Finset.sum_range_succ',add_comm]
    simp only [Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i = k+(i+1) by omega]
    rfl

theorem curves (C : List ℤ) (hl : C.length = 21) (x : ℝ) :
    Outer.curve C x = arcSeries C x := by
  unfold Outer.curve arcSeries
  rw [evaluated 0,hl,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add,Outer.ordinate,←mul_div_assoc,mul_comm]
  rfl

theorem cuts_eq (θ : ℝ) : Outer.Debit.refcut θ = phaseCut θ := by
  funext i
  rw [Outer.Debit.refcut,Outer.Local13.location,(same_knots i).1,
    curves _ (same_knots i).2]
  rfl

theorem trial_eq (i : Fin 13) (θ z : ℝ) :
    Outer.trial (Outer.Local13.cells i) (Outer.Local13.argument θ) z = cellSeries θ i z := by
  rw [Outer.trial,evaluated [],(same_tables i).1,cellSeries,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.zero_add,((same_tables i).2 k).1,mul_comm]
  exact congrArg (fun a => a*V13.FixedPath.cheb k.val z)
    (curves _ ((same_tables i).2 k).2.1 _)

theorem local_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    localPoly Outer.Local13.cells (Outer.Local13.argument θ) (refcut θ) i x =
      realSignal θ i x := by
  rw [localPoly,trial_eq,cuts_eq]
  rfl

def moves (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 14) := c i - refcut θ i

theorem reroute (θ : ℝ) (c : Fin 14 → ℝ) :
    displaced θ (moves θ c) = c := by
  funext i
  rw [displaced,moves,cuts_eq,add_sub_cancel]

theorem shifts (c : Fin 14 → ℝ) (θ : ℝ) (i : Fin 13) :
    shift c (refcut θ) i = lifted (moves θ c) i := by
  unfold shift Outer.Lift.shift lifted
  apply Finset.sum_congr rfl
  intro k _
  rw [((same_tables i).2 k).2.2,liftScale,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div]
  rfl

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeJointCharges_M -/
@[expose] public section

/-! ### V14BridgeJointCharges -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Central

theorem immobile (hm : Moved c (refcut θ)) :
    moves θ c 0 = 0 ∧ moves θ c 7 = 0 ∧ moves θ c 13 = 0 := by
  have hb (i : Fin 14) (h : displacement i = 0) : moves θ c i = 0 := by
    apply abs_nonpos_iff.mp
    apply le_trans (hm.2.2 i)
    rw [Outer.Rows.coord,h]
    norm_num
  exact ⟨hb 0 rfl,hb 7 rfl,hb 13 rfl⟩

theorem free_list : ∀ i : Fin 14, i = 0 ∨ i = 7 ∨ i = 13 ∨ ∃ j, free j = i := by
  decide +kernel

theorem same_extreme : ∀ j, extreme j = true ↔ free j = 1 ∨ free j = 12 := by
  decide +kernel

theorem part_squared (c : Fin 14 → ℝ) (θ : ℝ) (s : Bool) :
    part classical θ c s ^ 2 =
      ∑ j : Fin 11, if extreme j = s then
      dens classical (refcut θ (free j)) * (diffcut c θ j)^2 else 0 := by
  unfold part
  apply Real.sq_sqrt
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  exact le_rfl

theorem payments (hm : Moved c (refcut θ)) :
    ∑ j, Reach.charge θ (moves θ c) j =
      0.017*part classical θ c false ^ 2 + 0.060*part classical θ c true ^ 2 := by
  have hi : ∀ i j, free i = free j → i = j := by decide +kernel
  obtain ⟨h₀,h₇,h₁⟩ := immobile hm
  have he : ∑ j, Reach.charge θ (moves θ c) j =
      ∑ k : Fin 11, Reach.charge θ (moves θ c) (free k) := by
    rw [←Finset.sum_image (f:=Reach.charge θ (moves θ c)) (s:=Finset.univ)
      (fun i _ j _ h => hi i j h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases free_list i with rfl|rfl|rfl|⟨k,rfl⟩
    · simp [Reach.charge,h₀]
    · simp [Reach.charge,h₇]
    · simp [Reach.charge,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  rw [he,part_squared,part_squared,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Reach.charge, weight, ←same_extreme, diffcut, moves, cuts_eq]
  cases h : extreme i <;> simp [h, mul_assoc]

theorem total_eq (hm : Moved c (refcut θ)) (w : ℝ) :
    benchmark-classical.optimum+1e-7*(θ-pinned)^2 + (∑ j, Reach.charge θ (moves θ c) j) + 0.007*w^2 =
      benchmark-classical.optimum+total classical θ c w := by
  rw [payments hm,total,Switches.energy]
  change _ = benchmark-classical.optimum+(1e-7*(θ-pinned)^2+_)
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeJointInterior -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

/-- Regularity is only needed separately on the seven middle intervals. -/
def Middle (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 → slope T (c i.castSucc) (c i.succ)

theorem transfer {a b : ℝ} (hf : Outer.Branch h a b) (he : EqOn T h (Ioo a b)) :
    slope T a b := by
  intro x hx
  have hh : T =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he hy
  obtain ⟨hd,hd₀,hd₁⟩ := hf.derivs x hx
  exact ⟨(hd.hasDerivAt.congr_of_eventuallyEq hh).differentiableAt,
      by rw [hh.deriv_eq,abs_of_nonneg hd₀];exact hd₁⟩

theorem turn {a b : ℝ} (hf : slope (flipLaw T) (-b) (-a)) : slope T a b := by
  intro x hx
  obtain ⟨hd,he⟩ := hf (-x) ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  have ha : HasDerivAt T (deriv (flipLaw T) (-x)) x := by
    have hh : HasDerivAt (fun t => -flipLaw T (-t)) (-(deriv (flipLaw T) (-x) * (-1))) x :=
      (hd.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
    simpa only [flipLaw,neg_neg,mul_neg_one] using hh
  exact ⟨ha.differentiableAt,by rw [ha.deriv];exact he⟩

theorem slopes (b : Region classical T h θ benchmark c u) (hm : Middle T c) :
    Slopes T θ (moves θ c) := by
  intro i hi'
  rw [lo,hi,reroute]
  have hl := b.side false
  have hr := b.side true
  have hcase : i = 1 ∨ i = 2 ∨ i = 10 ∨ i = 11 ∨ (3 ≤ i.val ∧ i.val ≤ 9) := by
    unfold Inner at hi'
    omega
  rcases hcase with rfl|rfl|rfl|rfl|hm'
  · exact turn (transfer hl.outward hl.full)
  · exact turn (transfer hl.inward hl.keep)
  · exact transfer hr.inward hr.keep
  · exact transfer hr.outward hr.full
  exact hm i hm'.1 hm'.2

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeJointRays -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Outer.Debit.Region

/-- The first stopped comparison, followed by the terminal dichotomy,
    supplies the two ray hypotheses without a later-phase estimate. -/
theorem seeds (b : Region classical T h θ benchmark c u)
    (g : gramBound classical T θ c 47) (s : Bool) :
    Seed (orient s T) (position s c) (u s) := by
  have ht := (b.terminal s).1
  have hd := (b.terminal s).2.1.le
  have hf := (b.first_comparison g).2.2.2 s
  constructor
  · intro y hy
    rcases ht.dichotomy b.cost hd ⟨hy.1,hy.2.le⟩ with h₁|h₂
    · exact sub_nonneg.mp h₁.1
    linarith only [h₂.1]
  · intro y hy
    have he := ht.near y ⟨hy.1,by linarith only [hy.2]⟩
    linarith only [he,hy.2]
  · intro y hy
    rcases ht.dichotomy b.cost hd ⟨hy.1,hy.2.le⟩ with h₁|h₂
    · exact Or.inl (by linarith only [h₁.2])
    exact Or.inr (by linarith only [h₂.1])
  intro y hy
  have he := hf.2.2.2 y ⟨hy.1,hy.2.le⟩
  linarith only [he.2]

theorem endpoints (b : Region classical T h θ benchmark c u)
    (g : gramBound classical T θ c 47) :
    Seed (Remote.flipLaw T) (-(hi θ (moves θ c) 0)) (u false) ∧
    Seed T (lo θ (moves θ c) 12) (u true) := by
  rw [hi,lo,reroute]
  exact ⟨seeds b g false,seeds b g true⟩

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeWideLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def nominal13 (θ : ℝ) := Outer.Debit.anchorSignal θ (refcut θ)

theorem nominal_cuts (θ : ℝ) : Moved (refcut θ) (refcut θ) := by
  rw [cuts_eq]
  refine ⟨(anchored_switches θ).1,(anchored_switches θ).2.1,fun i => ?_⟩
  rw [sub_self,abs_zero,Outer.Rows.coord]
  have hn : ∀ i, 0 ≤ Outer.Rows.Thirteen.displacement i := by decide +kernel
  exact div_nonneg (by exact_mod_cast hn i) (by norm_num)

theorem nominal_valid (ht : |θ-pinned| ≤ 0.003) :
    Cuts (refcut θ) :=
  (Outer.Local13.family (small_argument ht)).cuts (refcut θ) (nominal_cuts θ)

theorem nominal_interval (ht : |θ-pinned| ≤ 0.003) (i : Fin 13) :
    displaced θ 0 i.castSucc < displaced θ 0 i.succ := by
  have he : 6.58 < refcut θ i.succ - refcut θ i.castSucc :=
    Outer.Local13.nominal_width (small_argument ht) i
  rw [cuts_eq] at he
  simp only [displaced,Pi.zero_apply,add_zero]
  linarith only [he]

theorem same_nominal (ht : |θ-pinned| ≤ 0.003) (i : Fin 13)
    (hx : x ∈ Ioo (displaced θ 0 i.castSucc) (displaced θ 0 i.succ)) :
    nominal13 θ x = onPath θ 0 (nominal13 θ) 0 i x := by
  have hi : x ∈ Ioc (refcut θ i.castSucc) (refcut θ i.succ) := by
    rw [cuts_eq]
    simp only [displaced,Pi.zero_apply,add_zero] at hx
    exact ⟨hx.1,hx.2.le⟩
  have hz : moves θ (refcut θ) = 0 := by funext j; simp [moves]
  change Outer.Debit.anchorSignal θ (refcut θ) x = _
  rw [Outer.Debit.anchorSignal,piecewise_eq (nominal_valid ht) hi,local_eq,shifts,hz]
  simp only [onPath,zero_mul,add_zero,raised]

theorem represents_nominal (ht : |θ-pinned| ≤ 0.003) :
    Link.represents θ 0 (onPath θ 0 (nominal13 θ) 0) (nominal13 θ) := by
  intro f hf
  rw [←Link.restricted,←Link.whole_rule (Link.endpoint_pair (v:=0) θ rfl rfl) hf]
  unfold whole
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := nominal_interval ht i
  rw [intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [same_nominal ht i hx]

theorem normalize (F : ℝ → ℝ) :
    Link.mass * J Rule.coreLaw 0.04 F (Gaussian.post (Rule.coreLaw.map F)) =
      Outer.fittedJ (classical.source.restrict Rule.coreD) 0.04 F := by
  let a := (classical.source Rule.coreD)⁻¹
  have hn : a.toReal ≠ 0 := by
    unfold a;rw [ENNReal.toReal_inv]
    exact inv_ne_zero Link.positive_mass.ne'
  have hz : Gaussian.post (Rule.coreLaw.map F) =
      Gaussian.post ((classical.source.restrict Rule.coreD).map F) := by
    change Gaussian.post ((a • classical.source.restrict Rule.coreD).map F) = _
    have h0 : a ≠ 0 := fun h => hn (by rw [h];rfl)
    by_cases hF : AEMeasurable F (classical.source.restrict Rule.coreD)
    swap
    · have h1 : ¬AEMeasurable F (a • classical.source.restrict Rule.coreD) := fun h => hF ((aemeasurable_smul_measure_iff h0).mp h)
      by_cases hr : classical.source.restrict Rule.coreD = 0
      · rw [hr,smul_zero]
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hF hr,
        Measure.map_of_not_aemeasurable_of_ne_zero h1 (by simp [h0,hr])]
    funext y
    rw [Measure.map_smul _ hF, Gaussian.post, Gaussian.post, Gaussian.M, Gaussian.M,
      Gaussian.Z, Gaussian.Z, integral_smul_measure, integral_smul_measure,
      smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hn]
  rw [hz, Rule.coreLaw,ProbabilityTheory.cond,normalized_cost,ENNReal.toReal_inv,
    ←mul_assoc,show Link.mass = (classical.source Rule.coreD).toReal from rfl,
    mul_inv_cancel₀ (show (classical.source Rule.coreD).toReal ≠ 0 from Link.positive_mass.ne'),one_mul]
  rfl

theorem nominal_admissible (θ : ℝ) :
    Admissible classical.source (nominal13 θ) (Gaussian.post (Rule.coreLaw.map (nominal13 θ))) ∧
    Admissible Rule.coreLaw (nominal13 θ) (Gaussian.post (Rule.coreLaw.map (nominal13 θ))) := by
  haveI := Rule.core_prob
  have hm : Measurable (nominal13 θ) := trial_measurable .. 
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=Rule.coreLaw) hm.aemeasurable).mpr inferInstance
  have ha : Integrable (fun x => nominal13 θ x ^ 2) classical.source :=
    (anchor_lp classical θ (refcut θ)).integrable_sq
  have hh := Packet.cond_integrable Rule.core_pos ha
  have hr : Integrable (fun u : ℝ => u^2) (Rule.coreLaw.map (nominal13 θ)) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hh
  exact ⟨Packet.moment_policy classical.source_moment.1 hm ha (post_cont _)
    (Real.sqrt_nonneg _) (post_growth hr), Packet.moment_policy Rule.core_moment hm hh
      (post_cont _) (Real.sqrt_nonneg _) (post_growth hr)⟩

/-- The normalized variational cost and the cost used in both stopping
    comparisons describe exactly the same experiment throughout the panel. -/
theorem row_eq (ht : |θ-pinned| ≤ 0.003) : rowValue classical θ = phaseCost θ := by
  rw [←Link.phase_stationary,←join_cost θ 0 (nominal13 θ),
    Link.physical_cost (represents_nominal ht) (nominal_admissible θ).1 (nominal_admissible θ).2,
    normalize]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end
end
