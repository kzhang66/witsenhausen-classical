/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Moments
public import Wits.Smoothing
import WitsBenchmark.V14Names
public import WitsBenchmark.V14PhaseEllipseTail


public import WitsBenchmark.CP51Shell_T
public import WitsBenchmark.CP51Narrow_T

public import WitsBenchmark.V13EndPathZRule

public import WitsBenchmark.CP51CellE

/- Source module: V13EndFlowRebase -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

abbrev Direction (n : ℕ) := (Fin (n+1) → ℝ) × (Fin n → ℝ)

def rebase (C : Fin (n+1) → Cell) (t : ℝ) (w : Direction n) (i : Fin (n+1)) : Cell :=
  ⟨left (C i) t,right (C i) t,Fin.cases 0 w.2 i,Fin.lastCases 0 w.2 i,
    val (C i) t,(C i).hu.add continuous_const,w.1 i⟩

theorem linked (h : Joined C) (t : ℝ) (w : Direction n) : Joined (rebase C t w) := by
  exact ⟨by simp [rebase],by simp [rebase],fun k => common_cut h k t,
    fun k => by simp [rebase]⟩

theorem rebase_order (hs : ∀ i, left (C i) t < right (C i) t)
    (w : Direction n) (i : Fin (n+1)) : left (rebase C t w i) 0 < right (rebase C t w i) 0 := by
  simpa only [rebase,left,right,cut,zero_mul,add_zero] using hs i

theorem rebase_smooth (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (t : ℝ) (w : Direction n) (i : Fin (n+1)) : ContDiff ℝ 1 (rebase C t w i).u :=
  (hc i).add contDiff_const

theorem same_state (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (y : ℝ) :
    postAt (rebase C t w) f 0 y = postAt C f t y ∧
    total (rebase C t w) f y 0 0 = total C f y 0 t := by
  simp only [postAt,receiver,linear,total,slab,inside,density,zed,val,rebase,
    left,right,cut,zero_mul,mul_zero,add_zero,and_self]

def speed (C : Fin (n+1) → Cell) : Direction n :=
  (fun i => (C i).q,fun k => (C k.succ).vl)

def rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (y : ℝ) :=
  Hrow (rebase C t w) f y (w.1 i) 0

theorem rel_eq (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (y : ℝ) :
    rel C f t w i y =
      ((∑ j, (w.1 j-w.1 i)*(∫ x in left (C j) t..right (C j) t,
          D (postAt C f t y) y (val (C j) t x)*f x)) +
      ∑ k : Fin n, w.2 k*f (left (C k.succ) t)*jumpE C y (postAt C f t y) t k) /
        total C f y 0 t := by
  simp only [rel,Hrow,(same_state C f t w y).1,(same_state C f t w y).2]
  simp only [jumpE,rebase,Fin.cases_succ,val,left,right,cut,zero_mul,add_zero]

theorem actual_rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (i : Fin (n+1)) (y : ℝ) :
    rel C f t (speed C) i y = Hrow C f y (C i).q t := rel_eq C f t (speed C) i y

theorem linear_rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (w u : Direction n) (a b : ℝ) (i : Fin (n+1)) (y : ℝ) :
    rel C f t (a • w + b • u) i y = a*rel C f t w i y + b*rel C f t u i y := by
  simp only [rel_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowCombine -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def rD (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (v z : ℝ) :=
  D (postAt C f t (v+z)) (v+z) v * rel C f t w i (v+z)

def rE (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (v z : ℝ) :=
  E (postAt C f t (v+z)) (v+z) v * rel C f t w i (v+z)

theorem rate_rows (h : Joined C) (f : ℝ → ℝ) (t : ℝ)
    (w : Direction n) (i : Fin (n+1)) (v : ℝ) :
    rD C f t w i v = rowII (rebase C t w) f v (w.1 i) 0 ∧
    rE C f t w i v = valueII (rebase C t w) f v (w.1 i) 0 := by
  constructor <;> funext z <;>
    simp only [rD,rE,rowII,valueII,numerator_eq (linked h t w),pair_gap,rel,
      zero_mul,add_zero,(same_state C f t w _).1,D,E,add_sub_cancel_left]

theorem rate_int (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (w : Direction n) (i : Fin (n+1)) (v : ℝ) :
    Integrable (rD C f t w i v) ∧ Integrable (rE C f t w i v) := by
  obtain ⟨A,δ,hd,hh⟩ := uniform_row hf hp (rebase_order hs w) (rebase_smooth hc t w) v (w.1 i)
  have hu := (hh _ (Metric.mem_ball_self hd)).2
  obtain ⟨_,_,hd',he'⟩ := column_cont hf hp (rebase_order hs w) v (w.1 i)
  rw [(rate_rows h f t w i v).1,(rate_rows h f t w i v).2]
  constructor
  · exact (abs_int A).mono' hd'.aestronglyMeasurable
      (.of_forall fun z => by simpa only [norm_neg] using (hu z).2.2.1)
  · refine (abs_int A).mono' he'.aestronglyMeasurable (.of_forall fun z => ?_)
    have he := (hu z).2.2.2
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans he

theorem integrate_pair {U V W : ℝ → ℝ} (hu : Integrable U) (hv : Integrable V)
    (a b : ℝ) (h : ∀ z, W z = a*U z+b*V z) :
    ∫ z, W z = a*(∫ z, U z)+b*(∫ z, V z) := by
  rw [funext h,integral_add (hu.const_mul a) (hv.const_mul b),integral_const_mul,
    integral_const_mul]

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowLinearity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def slopeRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (x : ℝ) :=
  K*w.1 i - ∫ z, rD C f t w i (val (C i) t x) z

def priceRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (x : ℝ) :=
  K*(val (C i) t x-x)*w.1 i - ∫ z, rE C f t w i (val (C i) t x) z

theorem same_rates (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : Fin (n+1)) (x : ℝ) :
    slopeRate C f K t (speed C) i x = gRow C f K t ((C i).u x) (C i).q ∧
    priceRate C f K t (speed C) i x = bRow C f K t x ((C i).u x) (C i).q := by
  constructor
  · rw [gRow,←integral_add_left_eq_self _ (val (C i) t x)]
    simp only [slopeRate,rD,actual_rel];rfl
  · rw [bRow,←integral_add_left_eq_self _ (val (C i) t x)]
    simp only [priceRate,rE,actual_rel];rfl

theorem row_linear (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (w u : Direction n) (a b : ℝ) (i : Fin (n+1)) (x : ℝ) :
    slopeRate C f K t (a • w + b • u) i x =
      a*slopeRate C f K t w i x + b*slopeRate C f K t u i x ∧
    priceRate C f K t (a • w + b • u) i x =
      a*priceRate C f K t w i x + b*priceRate C f K t u i x := by
  have hu := rate_int h hf hp hs hc u i (val (C i) t x)
  have hw := rate_int h hf hp hs hc w i (val (C i) t x)
  simp only [slopeRate,priceRate,Prod.fst_add,Prod.smul_fst,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  constructor
  · rw [integrate_pair (W:=rD C f t (a • w + b • u) i (val (C i) t x)) hw.1 hu.1 a b
      (fun z => by simp only [rD,linear_rel];ring)]
    ring
  · rw [integrate_pair (W:=rE C f t (a • w + b • u) i (val (C i) t x)) hw.2 hu.2 a b
      (fun z => by simp only [rE,linear_rel];ring)]
    ring

def jumpRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (k : Fin n) :=
  let i := k.castSucc
  let j := k.succ
  let x := left (C j) t
  K*(val (C j) t x - val (C i) t x)*w.2 k +
    priceRate C f K t w i x - priceRate C f K t w j x +
    w.2 k*(rowSlope K (postAt C f t) x (val (C i) t x) * deriv (C i).u x -
       rowSlope K (postAt C f t) x (val (C j) t x) * deriv (C j).u x)

theorem same_jump (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :
    jumpRate C f K t (speed C) k = bCut C f K t k := by
  simp only [jumpRate,(same_rates C f K t _ _).2];rfl

theorem jump_linear (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (w u : Direction n) (a b : ℝ) (k : Fin n) :
    jumpRate C f K t (a • w + b • u) k =
      a*jumpRate C f K t w k + b*jumpRate C f K t u k := by
  simp only [jumpRate,(row_linear h hf hp hs hc K w u a b _ _).2,Prod.snd_add,
    Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Wits.Gaussian.V13.Flow
end
end

/- Source module: CP51Zero -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 11000000
set_option Elab.async false

theorem static_height (θ : ℝ) (i : Cell) : (state θ (refcut θ) i).q = 0 := by
  simp [state,shift,Lift.shift]

theorem static_cut (θ : ℝ) (i : Cell) : (state θ (refcut θ) i).vl = 0 := by
  simp [state]

theorem static_response (p : Parameters) (θ a : ℝ) (i : Cell) (x : ℝ) :
    V13.Flow.gfield (state θ (refcut θ)) (dens p) 0.04 a i x = 0 := by
  simp [V13.Flow.gfield,V13.Flow.gRow,V13.Flow.Hrow,static_cut,static_height]

theorem enclosure_diagonal (p : Parameters) (θ : ℝ) : Enclosure p θ (refcut θ) := by
  constructor
  · intro t _ a _
    simp [B,MovingPanels.form,vector,magnitude,diffcut,K,V13.Flow.gram,V13.Flow.pairing,
      V13.Flow.fieldQ,V13.Flow.atCut,static_cut,static_height]
  · intro a _
    simp [M,MovingPanels.form,vector,magnitude,diffcut,normG,V13.Flow.fieldNorm,
      V13.Flow.pairing,static_response]

theorem fixed_of_zero {θ : ℝ} {c : Cut → ℝ} (hc : Moved c (refcut θ))
    (h : ∀ i, diffcut c θ i = 0) : c = refcut θ := by
  have cases : ∀ j : Cut, displacement j = 0 ∨ ∃ k, free k = j := by decide +kernel
  funext j
  refine sub_eq_zero.mp ?_
  rcases cases j with hzero|⟨k,rfl⟩
  · refine abs_nonpos_iff.mp ((hc.2.2 j).trans ?_)
    rw [Rows.coord,hzero]
    norm_num
  · exact h k

theorem enclosure_of_nonzero {p : Parameters} {θ : ℝ} {c : Cut → ℝ}
    (hc : Moved c (refcut θ))
    (h : (∃ i, diffcut c θ i ≠ 0) → Enclosure p θ c) : Enclosure p θ c := by
  by_cases hv : ∃ i, diffcut c θ i ≠ 0
  · exact h hv
  push_neg at hv
  rw [fixed_of_zero hc hv]
  exact enclosure_diagonal p θ
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
end

/- Source module: CP51Nodes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 Interpolation
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ}

theorem phase_arg (s : ℝ) : argument (phasePoint s) = Real.cos s := by
  change (phase + 0.004 * Real.cos s - phase) / 0.004 = Real.cos s
  ring

/-- Some phase nodes lie outside the smaller coordinate interval used by
    nominal_width. We check all the original cut polynomials up to |t| = 1. -/
theorem full_phase_width (s : ℝ) (i : Cell) :
    6.58 < refcut (phasePoint s) i.succ - refcut (phasePoint s) i.castSucc := by
  have check : ∀ j : Cell, Outer.lower phaseB 10000 65800
      (minus (cuts j.succ) (cuts j.castSucc)) = true := by decide +kernel
  have ht := Real.abs_cos_le_one s
  have h := lower_curve (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) (check i)
  rw [curve_minus] at h
  simp only [refcut,location,phase_arg]
  refine lt_of_eq_of_lt ?_ h
  norm_num

theorem full_energy_nonneg (p : Parameters) (s : ℝ) :
    0 ≤ originalEnergy p (phasePoint s) := by
  refine Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ?_
    (fun x _ => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  exact sub_nonneg.mp (le_trans (by norm_num) (full_phase_width s i).le)

theorem all_jumps_nonneg (p : Parameters) (θ : ℝ) : 0 ≤ jumpEnergy p θ := by
  unfold jumpEnergy Weighted.normSq
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)

/-- A scalar phase approximation on the complex ellipse, with a separate
    bound for the real truncation error. -/
def PhaseApprox (a : ℝ → ℝ) (M ε : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Interpolation.Ellipse M 5 F ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, |a (phasePoint t)-(F (Real.cos t)).re| ≤ ε

theorem square_of_physical_nodes {a : ℝ → ℝ} {v : ℝ}
    (hna : ∀ s, 0 ≤ a (phasePoint s))
    (hp : PhaseApprox a 1e15 1e-33)
    (hn : ∀ j : ℕ, j ≤ 70 → a (phasePoint (node 70 j)) ≤ v) :
    ∃ f, SquareInput a v f := by
  obtain ⟨F,hF,he⟩ := hp
  refine ⟨_,hF.expands,?_,he⟩
  intro j hj
  refine ⟨Real.sqrt (a (phasePoint (node 70 j))),?_⟩
  rw [Real.sq_sqrt (hna _),abs_sub_comm]
  exact ⟨hn j hj,(he _ (node_angle (by decide) hj)).trans (by norm_num)⟩

def onCell (p : Parameters) (i : Cell) (θ z : ℝ) :=
  originalG p θ i (inCell i 1.15 θ z)

/-- Only 25 separate phase approximations are needed per cell. -/
theorem point_transfer (i : Cell) (k : ℕ)
    (hp : PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30)
    (hn : ∀ j : ℕ, j ≤ 70 →
      |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12)
    (ht : |θ-phase| ≤ 0.002) : |onCell p i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := hp
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 70) : |f (node 70 j)| ≤ 1.2e-12 + 1e-30 := by
    have hm : |onCell p i (phasePoint (node 70 j)) (node 24 k) - f (node 70 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hm
    obtain ⟨l,r⟩ := abs_le.mp (hn j hj)
    obtain ⟨a,b⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith only [a,l],by linarith only [r,b]⟩
  have h := transfer (norm70 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<70) hπ (by norm_num) (by norm_num) hF.expands).trans
      remainder5_70.le) (he t hπ)
  exact h.trans (by norm_num)

/-- Body of the cell interpolation estimate. The analytic input is only needed
    at the target phase. The phase interpolation has already run at 25 nodes. -/
theorem cell_from_nodes (i : Cell)
    (hp : ∀ k : ℕ, k ≤ 24 →
      PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30)
    (hn : ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
      |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12)
    (ht : |θ-phase| ≤ 0.002)
    (hc : ∀ z ∈ Icc (0:ℝ) Real.pi,
      |onCell p i θ z - interp 24 (onCell p i θ) z| ≤ 1e-13)
    (x : ℝ) (hx : x ∈ enlarged θ i) : |originalG p θ i x| < 5e-11 := by
  obtain ⟨z,hz,rfl⟩ := cell_coordinate ht (q:=1.15) (by norm_num) i x hx
  have h := transfer (f:=onCell p i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (fun k hk => point_transfer i k (hp k hk) (hn k hk) ht) (hc z hz)
    (show |onCell p i θ z - onCell p i θ z| ≤ 0 by simp)
  exact h.trans_lt (by norm_num)

structure PhysicalNodes (p : Parameters) : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → originalEnergy p (phasePoint (node 70 j)) ≤ 3e-30
  jumps : ∀ j : ℕ, j ≤ 70 → jumpEnergy p (phasePoint (node 70 j)) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12

structure PhaseApproximations (p : Parameters) : Prop where
  energy : PhaseApprox (originalEnergy p) 1e15 1e-33
  jumps : PhaseApprox (jumpEnergy p) 1e15 1e-33
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 →
    PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30

def CellError (p : Parameters) (θ : ℝ) : Prop :=
  ∀ i : Cell, ∀ z ∈ Icc (0:ℝ) Real.pi,
    |onCell p i θ z - interp 24 (onCell p i θ) z| ≤ 1e-13

theorem nominal_from_nodes (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (ht : |θ-phase| ≤ 0.002) (hc : CellError p θ) : NominalTests p θ := by
  obtain ⟨f,hf⟩ := square_of_physical_nodes (full_energy_nonneg p) hp.energy hn.energy
  obtain ⟨g,hg⟩ := square_of_physical_nodes (fun s => all_jumps_nonneg p (phasePoint s)) hp.jumps hn.jumps
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  exact ⟨hf.estimate le_rfl hπ,hg.estimate (by norm_num) hπ,
    fun i => cell_from_nodes i (hp.strips i) (hn.strips i) ht (hc i)⟩

theorem scalar_from_nodes (hσ : p.σ = 5) (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (hc : ∀ θ, |θ-phase| ≤ 0.00026 → CellError p θ)
    (hi : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      (∃ i, diffcut c θ i ≠ 0) → Enclosure p θ c) :
    ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) → required p θ c ≤ available p θ c :=
  scalar_on_region hσ
    (fun _ ht => nominal_from_nodes hp hn (ht.trans (by norm_num)) (hc _ ht))
    (fun _ _ ht hm => enclosure_of_nonzero hm (hi _ _ ht hm))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
end

/- Source module: V14NewGramAbstractArc -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option Elab.async false
open V13.FixedPath

/- The angle modes and polynomial approximants come from V14PhaseEllipse.
   Here the Fourier calculation is specialized to radius 28/5, as used in
   the moving-cut section. -/
def circle56 (t : ℝ) := (28/5:ℂ) * mode 1 t

theorem circle_norm (t : ℝ) : ‖circle56 t‖ = 28/5 := by
  rw [circle56,norm_mul,mode_norm,norm_div]
  norm_num

theorem circle_pos (t : ℝ) : circle56 t ≠ 0 :=
  norm_pos_iff.mp (by rw [circle_norm];norm_num)

theorem circle_pow (n : ℕ) (t : ℝ) :
    circle56 t ^ n = (28/5:ℂ)^n * mode n t ∧
    (circle56 t)⁻¹ ^ n = ((28/5:ℂ)^n)⁻¹ * mode (-n) t := by
  have he : (mode 1 t)^n = mode n t := by
    rw [mode,mode,←Complex.exp_nat_mul,Int.cast_one,Int.cast_natCast]
    ring_nf
  have hn : (mode n t)⁻¹ = mode (-n) t := by
    rw [mode,mode,←Complex.exp_neg,Int.cast_neg,neg_mul,neg_mul]
  rw [inv_pow,circle56,mul_pow,he,mul_inv,hn]
  exact ⟨rfl,rfl⟩

def response (a : ℂ) (j k : ℕ) (t : ℝ) :=
  a*T j (jouk (circle56 t))*mode (-k) t

theorem resolve (a : ℂ) (j k : ℕ) (t : ℝ) :
    response a j k t =
      a*((28/5:ℂ)^j/2)*mode (j + -(k:ℤ)) t +
      a*(((28/5:ℂ)^j)⁻¹/2)*mode (-(j:ℤ) + -(k:ℤ)) t := by
  rw [response,liftT j (circle_pos t),(circle_pow j t).1,(circle_pow j t).2,
    ←mode_add,←mode_add]
  ring

theorem response_cont (a : ℂ) (j k : ℕ) : Continuous (response a j k) := by
  simp_rw [show response a j k = _ from funext (resolve a j k)]
  exact (continuous_const.mul (mode_cont _)).add (continuous_const.mul (mode_cont _))

def alpha (k : ℕ) : ℝ := if k = 0 then 1 else (28/5)^k/2

theorem response_integral (a : ℂ) (j k : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, response a j k t) =
    if j=k then a * alpha k * ((2*Real.pi:ℝ):ℂ) else 0 := by
  simp_rw [resolve]
  erw [intervalIntegral.integral_add
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _)
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mode_integral,mode_integral]
  by_cases h : j = k
  · subst j
    by_cases hk : k=0
    · subst k
      simp [alpha]
      ring
    have he : -(k:ℤ) + -(k:ℤ) ≠ 0 := by omega
    simp [alpha,hk,he]
  have h₁ : (j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  have h₂ : -(j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  simp [h,h₁,h₂]

variable {P : ℂ → ℂ} {a : ℕ → ℂ} {N k : ℕ} {B : ℝ}

theorem coeff_integral (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) :
    (∫ t in (0:ℝ)..2*Real.pi, P (jouk (circle56 t))*mode (-k) t) =
    a k * alpha k * ((2*Real.pi:ℝ):ℂ) := by
  simp only [hp,Finset.sum_mul]
  change (∫ t in (0:ℝ)..2*Real.pi, ∑ j ∈ Finset.range N, response (a j) j k t) = _
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (response_cont (a j) j k).intervalIntegrable _ _)]
  simp [response_integral,hk]

theorem coefficient (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hb : ∀ t, ‖P (jouk (circle56 t))‖ ≤ B)
    (hk : k < N) : ‖a k‖ ≤ 2*B*((28/5:ℝ)⁻¹)^k := by
  have hh : ‖a k * alpha k * ((2*Real.pi:ℝ):ℂ)‖ ≤ B*|(2*Real.pi:ℝ)-0| := by
    rw [←coeff_integral hp hk]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  have ha : (28/5)^k/2 ≤ alpha k := by
    rw [alpha];split
    next h => rw [h];norm_num
    exact le_rfl
  have h0 : 0 < alpha k := lt_of_lt_of_le (by positivity) ha
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sub_zero,abs_of_pos Real.two_pi_pos,abs_of_pos h0] at hh
  have he := le_of_mul_le_mul_right hh Real.two_pi_pos
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (28/5:ℝ)^k)]
  linarith only [he,mul_le_mul_of_nonneg_left ha (norm_nonneg (a k))]

theorem circle_radius (t : ℝ) : ‖jouk (circle56 t)‖ ≤ 3.1 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

variable {F : ℂ → ℂ}

theorem finite_approx (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ (N : ℕ) (a : ℕ → ℂ),
      (∀ k < M+N, ‖a k‖ ≤ 2*(B+δ)*((28/5:ℝ)⁻¹)^k) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - ∑ k ∈ Finset.range (M+N), a k*T k z‖ < δ) := by
  obtain ⟨P,hP,hE⟩ := approximate hf hδ
  obtain ⟨N,a,ha⟩ := longer hP
  have he := ha (M+N) (by omega)
  have hh (t : ℝ) : ‖P (jouk (circle56 t))‖ ≤ B+δ := by
    refine (norm_le_norm_add_norm_sub (F (jouk (circle56 t))) _).trans ?_
    exact add_le_add (hb t) (hE _ (circle_radius t)).le
  exact ⟨N,a,fun _ hk => coefficient he hh hk,fun z hz => by rw [←he];exact hE z hz⟩

theorem terms_bound {x : ℝ} {a : ℕ → ℂ} (N : ℕ) (hx : |x| ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ k < N, ‖a k‖ ≤ B*((28/5:ℝ)⁻¹)^k) (M : ℕ) :
    ‖∑ k ∈ Finset.range N, a k*T (M+k) x‖ ≤ B*(28/23) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((geometric_sum (by norm_num : 0 ≤ (28/5:ℝ)⁻¹) (by norm_num) N).trans (by norm_num)) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (real_bound hx _)).trans
    (ha k (Finset.mem_range.mp hk))


end Wits.Gaussian.V14.Phase.Ellipse.Motion
end
end

/- Source module: CP52SourceNodes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ x : ℝ} {i : Cell}

def actualPost (p : Parameters) (θ : ℝ) :=
  V13.FixedPath.post (restricted p) (anchorSignal θ (refcut θ)) 0 0

theorem full_cut_delta (ht : |θ-phase| ≤ 0.004) (i : Cell) :
    0 < refcut θ i.succ - refcut θ i.castSucc := by
  rw [Inward.Reach.Joint.cuts_eq]
  exact wide_width_pos ht i

theorem full_identity (ht : |θ-phase| ≤ 0.004)
    (hx : x ∈ Ioo (refcut θ i.castSucc) (refcut θ i.succ)) :
    anchorSignal θ (refcut θ) x = realSignal θ i x := by
  have hm : Monotone (refcut θ) := Fin.monotone_iff_le_succ.mpr fun k =>
    (sub_pos.mp (full_cut_delta ht k)).le
  have hn : ∀ j, j ∈ (Finset.univ : Finset Cell) → j ≠ i →
      x ∉ Ioc (refcut θ j.castSucc) (refcut θ j.succ) := by
    intro j _ hji hh
    rcases lt_or_gt_of_ne hji with hlt|hlt
    · have he := hm (show j.succ ≤ i.castSucc from hlt)
      exact not_le_of_gt hx.1 (hh.2.trans he)
    · have he := hm (show i.succ ≤ j.castSucc from hlt)
      exact not_le_of_gt hh.1 (hx.2.le.trans he)
  have hv : shift (refcut θ) (refcut θ) i = 0 := static_height θ i
  unfold anchorSignal Rows.Thirteen.piecewise
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    indicator_of_mem (Ioo_subset_Ioc_self hx),hv,add_zero,Inward.Reach.Joint.local_eq]
  intro j hj hji
  exact indicator_of_notMem (hn j hj hji) _

theorem full_signal (ht : |θ-phase| ≤ 0.004)
    (hx : x ∈ Ioo (refcut θ i.castSucc) (refcut θ i.succ)) :
    |anchorSignal θ (refcut θ) x| ≤ 45 := by
  rw [full_identity ht hx]
  rw [Inward.Reach.Joint.cuts_eq] at hx
  exact wide_cell_signal ht (Ioo_subset_Icc_self hx)

theorem full_post (p : Parameters) (ht : |θ-phase| ≤ 0.004) :
    Measurable (actualPost p θ) ∧ ∀ y, |actualPost p θ y| ≤ 45 := by
  have he := actual_ends (argument θ)
  have hd : Data (restricted p) (anchorSignal θ (refcut θ)) 0 45 := by
    refine ⟨nonzero p,by norm_num,trial_measurable _ _ _ _,measurable_const,?_⟩
    have hsplit : restricted p = ∑ i, laws p (refcut θ) i :=
      split_closed p (n:=13) (refcut θ) (fun i => (sub_pos.mp (full_cut_delta ht i)).le) he.1 he.2
    rw [hsplit,←Measure.sum_fintype,Measure.ae_sum_iff]
    intro i
    filter_upwards [cell_ae p (refcut θ i.castSucc) (refcut θ i.succ)] with x hx
    exact ⟨full_signal ht hx,by norm_num⟩
  refine ⟨(observation_cont hd 0).2.1.measurable,mean_bound hd ?_⟩
  intro q hq
  rw [atTime,zero_mul,add_zero]
  exact abs_le.mpr hq.1

theorem physical_source_row (p : Parameters) (ht : |θ-phase| ≤ 0.004) (i : Cell) (z : ℝ) :
    originalG p θ i (pointW (phaseCut θ) i z) = rowG (actualPost p θ) θ i z := by
  rw [originalG,Inward.Reach.Joint.local_eq,wide_from_cell ht]
  rfl

theorem physical_reference (ht : |θ-phase| ≤ 0.004) (i : Cell) :
    referenceW (sourceTest true (actualPost classical θ) θ i) =
      ∫ x in refcut θ i.castSucc..refcut θ i.succ, originalG classical θ i x ^ 2 * dens classical x := by
  let t := phaseCut θ
  let f := fun x => originalG classical θ i x ^ 2 * dens classical x
  have hp : 0 < spanW t i := wide_width_pos ht i
  have hh : spanW t i/2 ≠ 0 := by positivity
  have h₁ : spanW t i/2*(-1)+(t i.succ+t i.castSucc)/2 = t i.castSucc := by unfold spanW;ring
  have h₂ : spanW t i/2*1+(t i.succ+t i.castSucc)/2 = t i.succ := by unfold spanW;ring
  have he : sourceTest true (actualPost classical θ) θ i =
      fun z => spanW t i/2*f (pointW t i z) := by
    funext z
    dsimp only [t,f]
    rw [physical_source_row classical ht,←Inward.Reach.density_same]
    simp only [sourceTest,sourceW,sourcePdf,if_true]
    ring
  rw [he,Inward.Reach.Joint.cuts_eq]
  change (∫ z in (-1:ℝ)..1, spanW t i/2*f (spanW t i/2*z+(t i.succ+t i.castSucc)/2)) =
    ∫ x in t i.castSucc..t i.succ, f x
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
    h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]

def sourceEnergy (θ : ℝ) :=
  ∑ i : Cell, discreteW (sourceTest true (actualPost classical θ) θ i)

theorem source_energy_error (ht : |θ-phase| ≤ 0.004) :
    |sourceEnergy θ-originalEnergy classical θ| < 3/10^39 := by
  obtain ⟨hm,hr⟩ := full_post classical ht
  have h := wide_quadrature_rows ht hm hr true
  simp_rw [physical_reference ht] at h
  rw [sourceEnergy,originalEnergy,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt h

theorem energy_node_transfer
    (h : ∀ j : ℕ, j ≤ 70 → sourceEnergy (phasePoint (node 70 j)) ≤ 3e-30-3/10^39) :
    ∀ j : ℕ, j ≤ 70 → originalEnergy classical (phasePoint (node 70 j)) ≤ 3e-30 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (source_energy_error ht)).1,h j hj]

theorem full_cell_error (p : Parameters) (ht : |θ-phase| ≤ 0.004) : CellError p θ := by
  obtain ⟨hm,hr⟩ := full_post p ht
  intro i z hz
  let F := functionRow true (actualPost p θ) θ i
  have hh (u : ℂ) (hu : ‖u‖ < 3.5) : DifferentiableAt ℂ F u ∧ ‖F u‖ ≤ 1e5 :=
    ⟨function_row_diff true hm hr θ i u,
      (wide_complex_row_limit ht hr hu.le i true).le.trans (by norm_num)⟩
  have he : onCell p i θ = fun u => (F (((1.15:ℝ):ℂ)*Real.cos u)).re := by
    funext u
    have hi : inCell i 1.15 θ u = pointW (phaseCut θ) i (1.15*Real.cos u) := by
      rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
      ring
    rw [onCell,hi,physical_source_row p ht,←Complex.ofReal_mul]
    unfold F
    rw [real_G,Complex.ofReal_re]
  rw [he]
  exact (error_from_modes (by decide) hz (by norm_num) (by norm_num)
    (cell_expansion (by norm_num [abs_div]) hh)).trans remainder5_24.le
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x : ℝ}

/-- A change of measure for the reference receiver on the entire interval
    visited by the 71 phase nodes. -/
theorem reference_change (ht : |θ-phase| ≤ 0.004) (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (anchorSignal θ (refcut θ) x) ∂restricted classical) =
      ∑ i : Cell, ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ,
        sourcePdf x * F (realSignal θ i x) := by
  have he := actual_ends (argument θ)
  have hl : ∀ i : Cell, refcut θ i.castSucc ≤ refcut θ i.succ :=
    fun i => (sub_pos.mp (full_cut_delta ht i)).le
  have hd : restricted classical = ∑ i, laws classical (refcut θ) i :=
    split_closed classical (n:=13) (refcut θ) hl he.1 he.2
  have hle (i : Cell) : laws classical (refcut θ) i ≤ restricted classical := by
    have m : Monotone (refcut θ) := Fin.monotone_iff_le_succ.mpr hl
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    have h0 := m (Fin.zero_le i.castSucc)
    have h1 := m (Fin.le_last i.succ)
    have h0' : refcut θ 0 = -49.4 := he.1
    have h1' : refcut θ (Fin.last 13) = 49.4 := he.2
    rw [h0'] at h0
    rw [h1'] at h1
    exact ⟨h0.trans hx.1.le,hx.2.trans h1⟩
  have hi := avg_signal classical θ (refcut θ) F hf
  rw [hd,integral_finsetSum_measure (fun i _ => hi.mono_measure (hle i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Inward.Reach.Joint.cuts_eq]
  simp_rw [Inward.Reach.density_same, mul_comm (dens classical _)]
  rw [←integrate_density classical (fun x => F (realSignal θ i x)) (hl i)]
  exact integral_congr_ae ((cell_ae classical _ _).mono fun x hx => congrArg F (full_identity ht hx))

theorem actual_fitted (ht : |θ-phase| ≤ 0.004) : actualPost classical θ = fitted0 θ := by
  funext y
  have h₁ := reference_change ht (fun u => u * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  have h₀ := reference_change ht (fun u => V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  rw [←wide_fit_is_physical ht]
  simp only [actualPost,V13.FixedPath.post,avg,V13.FixedPath.mass,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,
    sub_zero,nominalReceiver,h₁,h₀]

def meshEnergy (θ : ℝ) :=
  ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j * meshG θ i j ^ 2

theorem source_grid (ht : |θ-phase| ≤ 0.004) :
    sourceEnergy θ = ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j * fullG θ i j ^ 2 := by
  rw [sourceEnergy,actual_fitted ht]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sourceTest,if_true,nodeWeight,sourceW,sourcePdf,spanW,phaseLength,nodePoint,
    fullG,nodeSignal,wide_from_cell ht,row0,rowG]
  ring

theorem square_node_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    |nodeWeight θ i j*fullG θ i j^2-nodeWeight θ i j*meshG θ i j^2| ≤ 1.44e-36 := by
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu := (wide_grid_amplitude ht i j).le
  have hf : |fullG θ i j| ≤ 9700 := real_row_range (wide_fitted_range ht) hu hx true
  have hg : |meshG θ i j| < 10^4 :=
    short_range (measurable_grid θ) (wide_grid_fit_range ht) hu hx true
  rw [←mul_sub,sq_sub_sq,mul_comm (fullG θ i j + meshG θ i j),←mul_assoc,abs_mul,
    abs_mul,abs_of_pos (wide_small_weight ht i j).1]
  exact (mul_le_mul (wide_grid_error ht i j) ((abs_add_le _ _).trans (add_le_add hf hg.le))
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mesh_energy_error (ht : |θ-phase| ≤ 0.004) :
    |meshEnergy θ-originalEnergy classical θ| < 1e-33 := by
  have h : |sourceEnergy θ-meshEnergy θ| ≤ 624*1.44e-36 := by
    rw [source_grid ht,meshEnergy,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (1.44e-36:ℝ)) ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      square_node_error ht i j)
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (sourceEnergy θ) _).trans_lt
    ((add_lt_add_of_le_of_lt h (source_energy_error ht)).trans (by norm_num))

theorem mesh_energy_transfer
    (h : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33) :
    ∀ j : ℕ, j ≤ 70 → originalEnergy classical (phasePoint (node 70 j)) ≤ 3e-30 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (mesh_energy_error ht)).1,h j hj]
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
end

/- Source module: CP51Local_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
variable {m n : ℕ}
structure Grid (C : Fin (m+1) → V13.Flow.Cell) (sel : Fin n → Fin m)
    (c v : Fin n → ℝ) : Prop where
  join : V13.Flow.Joined C
  ordered : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, V13.Flow.left (C i) a < V13.Flow.right (C i) a
  smooth : ∀ i, ContDiff ℝ 1 (C i).u
  injective : Function.Injective sel
  pin : ∀ k, (∀ i, sel i ≠ k) → (C k.succ).vl = 0
  base : ∀ i, (C (sel i).succ).l = c i
  dir : ∀ i, (C (sel i).succ).vl = v i

def longSel : Fin 11 → Fin 12 := ![0,1,2,3,4,5,7,8,9,10,11]

def localCuts (θ : ℝ) (i : Fin 11) := refcut θ (Rows.Thirteen.free i)

end Wits.Gaussian.V14.Outer.Debit.Moving
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open MovingPanels
set_option maxHeartbeats 115000000
set_option maxRecDepth 48000
set_option Elab.async false

def component (P : Panel) (i j : ℕ) := MovingPanels.get P.lifts i j
def qentry {m n : ℕ} (P : Panel) (i : Fin m) (j : Fin n) : ℝ :=
  (component P i.val j.val:ℝ)/MovingPanels.D

theorem local_register : ∀ i : Fin 13, ∀ j : Fin 11,
    component panel_local_0 i.val j.val * 2^105 =
      Lift.matrix i j * MovingPanels.D := by decide +kernel

theorem extraction {m n : ℕ} (P : Panel) (i : Fin m) (j : Fin n)
    {A : ℤ} {d : ℕ} (h : component P i.val j.val * 2^d = A * MovingPanels.D) :
    qentry P i j = (A : ℝ)/2^d := by
  rw [qentry,div_eq_div_iff D_positive.ne' (by positivity)]
  exact_mod_cast h

theorem local_shift (i : Fin 13) (v : Fin 11 → ℝ) :
    Lift.shift v i = ∑ j, qentry panel_local_0 i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (local_register i j),div_mul_eq_mul_div]

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow
set_option maxRecDepth 24000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {m n : ℕ} {f : ℝ → ℝ}

/- Generalization of V14BridgeMatrixPair to any number of cells,
   free cuts, and any continuous source density. -/
def mix (U : Fin n → V13.Flow.Rows m) (w : Fin n → ℝ) (i : Fin (m+1)) (x : ℝ) :=
  ∑ k, U k i x * w k

theorem mix_cont {U : Fin n → V13.Flow.Rows m} (hu : ∀ k i, Continuous (U k i)) (w : Fin n → ℝ)
    (i : Fin (m+1)) : Continuous (mix U w i) :=
  continuous_finsetSum _ fun k _ => (hu k i).mul continuous_const

theorem pairing_left (hf : Continuous f) {U : Fin n → V13.Flow.Rows m} {P : V13.Flow.Rows m}
    (C : Fin (m+1) → Cell) (t : ℝ) (w : Fin n → ℝ)
    (hu : ∀ k i, Continuous (U k i)) (hp : ∀ i, Continuous (P i)) :
    pairing (n:=m) C f t (mix U w) P =
    ∑ k, pairing (n:=m) C f t (U k) P * w k := by
  simp only [pairing,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F (k : Fin n) (x : ℝ) := (U k i x*P i x*f x)*w k
  have he (x : ℝ) : mix U w i x * P i x * f x = ∑ k, F k x := by
    rw [mix,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [F];ring
  have hi (k : Fin n) (_ : k ∈ Finset.univ) :
      IntervalIntegrable (F k) volume (left (C i) t) (right (C i) t) :=
    ((((hu k i).mul (hp i)).mul hf).mul continuous_const).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_congr rfl fun k _ => by dsimp only [F];rw [intervalIntegral.integral_mul_const]

theorem pairing_flip (f : ℝ → ℝ) (C : Fin (m+1) → Cell) (t : ℝ) (U P : V13.Flow.Rows m) :
    pairing (n:=m) C f t U P = pairing (n:=m) C f t P U := by
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun x _ => ?_
  try dsimp only
  rw [mul_comm (U i x) (P i x)]

theorem pairing_both (hf : Continuous f) {U P : Fin n → V13.Flow.Rows m} (C : Fin (m+1) → Cell) (t : ℝ)
    (w : Fin n → ℝ) (hu : ∀ k i, Continuous (U k i)) (hp : ∀ k i, Continuous (P k i)) :
    pairing (n:=m) C f t (mix U w) (mix P w) =
    MovingPanels.form (fun k l => pairing (n:=m) C f t (U k) (P l)) w := by
  rw [pairing_left hf C t w hu (mix_cont hp w),MovingPanels.form]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairing_flip f,pairing_left hf C t w hp (hu k),Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairing_flip f]
  ring

theorem sum_columns {E : Type} [AddCommMonoid E] [Module ℝ E] (u : Fin n → E)
    (x : Fin n → ℝ) (g : E → ℝ)
    (h : ∀ w v : E, ∀ a b : ℝ, g (a • w + b • v) = a*g w + b*g v) :
    g (∑ j, x j • u j) = ∑ j, g (u j) * x j := by
  let G : E →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := fun w v => by simpa only [one_smul,one_mul] using h w v 1 1
      map_smul' := fun a w => by
        simpa only [zero_smul,add_zero,zero_mul,RingHom.id_apply,smul_eq_mul] using h w w a 0 }
  change G _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]; rfl

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow Central Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ}

def coord (l v : Fin n → ℝ) (j : Fin n) := l j*v j

/-- Basis velocity in the scaled coordinates, evaluated while
    keeping the state, row partition, and posterior fixed. -/
def column (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (j : Fin n) : Direction m :=
  (fun i => A i j/l j, fun k => if sel j = k then 1/l j else 0)

theorem decompose (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    speed C = ∑ j, coord l v j • column sel A l j := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    funext i
    simp only [speed,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,column,coord,hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn := (hl j).ne'
    field_simp
  rw [Prod.snd_sum]
  funext k
  simp only [speed,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,column,coord]
  by_cases h : ∃ j, sel j = k
  · obtain ⟨j,rfl⟩ := h
    rw [r.dir,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),if_pos rfl]
    · have hn := (hl j).ne'
      field_simp
    intro i _ hi
    rw [if_neg (fun he => hi (r.injective he)),mul_zero]
  have h' : ∀ j, sel j ≠ k := not_exists.mp h
  rw [r.pin k h']
  exact (Finset.sum_eq_zero (fun j _ => by rw [if_neg (h' j),mul_zero])).symm

def qcol (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1))
    (_ : ℝ) := A i j/l j

def gcol (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (a : ℝ) (j : Fin n) :=
  slopeRate C (dens p) 0.04 a (column sel A l j)

def bcol (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (a : ℝ) (j : Fin n) :=
  jumpRate C (dens p) 0.04 a (column sel A l j)

theorem q_expand (C : Fin (m+1) → Cell) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    fieldQ C = mix (qcol A l) (coord l v) := by
  funext i x
  rw [fieldQ,hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qcol,coord,←mul_assoc,div_mul_cancel₀ _ (hl j).ne']

theorem g_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    gfield C (dens p) 0.04 a = mix (gcol p C sel A l a) (coord l v) := by
  funext i x
  rw [gfield,← (same_rates C (dens p) 0.04 a i x).1,decompose r hl hq]
  exact sum_columns _ _ (fun w => slopeRate C (dens p) 0.04 a w i x) fun w u b d =>
    (row_linear r.join (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
      (r.ordered a ha) r.smooth 0.04 w u b d i x).1

theorem b_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (k : Fin m) :
    bCut C (dens p) 0.04 a k = ∑ j, bcol p C sel A l a j k * coord l v j := by
  rw [← same_jump C (dens p) 0.04 a k,decompose r hl hq]
  exact sum_columns _ _ (fun w => jumpRate C (dens p) 0.04 a w k) fun w u b d =>
    jump_linear r.join (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
      (r.ordered a ha) r.smooth 0.04 w u b d k

theorem gcol_cont (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1)) :
    Continuous (gcol p C sel A l a j i) := by
  let w := column sel A l j
  have he : gcol p C sel A l a j i = gfield (rebase C a w) (dens p) 0.04 0 i := by
    funext x
    unfold gcol slopeRate gfield
    rw [shift_D (linked r.join a w)]
    rw [(rate_rows r.join (dens p) a w i (val (C i) a x)).1]
    rfl
  rw [he]
  exact rate_cont (linked r.join a w) (continuous_dens hp)
    (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (rebase_order (r.ordered a ha) w)
    (rebase_smooth r.smooth a w) 0.04 i

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters MovingPanels
set_option maxHeartbeats 11800000
set_option maxRecDepth 25000
set_option Elab.async false
variable {n : ℕ} {P : Panel} {F G : Fin n → Fin n → ℝ}

def center (P : Panel) (i j : Fin n) := (MovingPanels.signed P i.val j.val:ℝ)/MovingPanels.D
def err (P : Panel) (i j : Fin n) := (MovingPanels.rad P i.val j.val:ℝ)/MovingPanels.D + 1e-25
def ceiling (P : Panel) (i j : Fin n) := (MovingPanels.gram P i.val j.val:ℝ)/MovingPanels.D + 1e-25

/-- The diagonal cut term in the signed center uses only its lower endpoint. -/
def LowerEntry (P : Panel) (F : Fin n → Fin n → ℝ) :=
  ∀ i j, center P i j - err P i j ≤ F i j ∧
    (i ≠ j → F i j ≤ center P i j + err P i j)

def UpperEntry (P : Panel) (G : Fin n → Fin n → ℝ) :=
  ∀ i j, |G i j| ≤ ceiling P i j

def avg (F : Fin n → Fin n → ℝ) (i j : Fin n) := (F i j + F j i)/2

theorem central_eq (P : Panel) (i j : Fin n) :
    MovingPanels.lower P i j =
      (if i = j then avg (center P) i j else
       -max (avg (center P) i j) (-(avg (center P) i j))) - avg (err P) i j := by
  have hd := D_positive
  unfold MovingPanels.lower MovingPanels.central avg center err
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,Int.cast_sub,Int.cast_add]
    ring
  have h' : i.val ≠ j.val := fun he => h (Fin.ext he)
  simp only [h,h',↓reduceIte,Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_max]
  rw [show ∀ a b : ℝ, (a/(MovingPanels.D:ℝ)+b/MovingPanels.D)/2 =
      (a+b)/(2*MovingPanels.D) from fun a b => by ring]
  rw [←neg_div,max_div_div_right (by positivity : 0 ≤ 2*(MovingPanels.D:ℝ))]
  ring

theorem symmetric_form (F : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    form (avg F) x = form F x := by
  have h : (∑ i, ∑ j, F j i*x j*x i) = form F x := Finset.sum_comm
  calc
    _ = ((∑ i, ∑ j, F i j*x i*x j)+(∑ i, ∑ j, F j i*x j*x i))/2 := by
      rw [←Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold avg
      ring
    _ = _ := by rw [h]; unfold form; ring

theorem lower (h : LowerEntry P F) (x : Fin n → ℝ) :
    form (MovingPanels.lower P) (fun i => |x i|) ≤ form F x := by
  rw [←symmetric_form F x]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [central_eq,mul_assoc,mul_assoc,←abs_mul]
  rcases le_or_gt 0 (x i*x j) with hp|hp
  · rw [abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_right _ hp
    have he : (if i = j then avg (center P) i j else
       -max (avg (center P) i j) (-(avg (center P) i j))) ≤ avg (center P) i j := by
      split
      · exact le_rfl
      · exact neg_le.mp (le_max_right _ _)
    refine le_trans (sub_le_sub he le_rfl) ?_
    unfold avg
    linarith only [(h i j).1,(h j i).1]
  have hn : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge (mul_self_nonneg _)) hp
  rw [if_neg hn,abs_of_neg hp,mul_neg,←neg_mul]
  apply mul_le_mul_of_nonpos_right _ hp.le
  have hm := le_max_left (avg (center P) i j) (-(avg (center P) i j))
  unfold avg at hm ⊢
  linarith only [hm,(h i j).2 hn,(h j i).2 hn.symm]

theorem upper (h : UpperEntry P G) (x : Fin n → ℝ) :
    form G x ≤ form (MovingPanels.upper P) (fun i => |x i|) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((h i j).trans ?_) (abs_nonneg _)) (abs_nonneg _)
  unfold ceiling MovingPanels.upper MovingPanels.symmetric
  refine add_le_add ?_ le_rfl
  exact div_le_div_of_nonneg_right
    ((Int.cast_le (R:=ℝ)).mpr (le_max_left _ _)) D_positive.le

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow Central Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ}

def bulk (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  pairing C (dens p) t (qcol A l i) (gcol p C sel A l a j)

def boundary (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  dens p (left (C (sel i).succ) t) / l i * bcol p C sel A l a j (sel i)

def mixed (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  bulk p C sel A l t a i j + boundary p C sel A l t a i j

def squares (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  pairing C (dens p) t (gcol p C sel A l a i) (gcol p C sel A l a j)

theorem cut_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (t : ℝ) :
    (∑ k : Fin m, atCut C (dens p) t k * bCut C (dens p) 0.04 a k) =
      MovingPanels.form (boundary p C sel A l t a) (coord l v) := by
  let w := fun k => atCut C (dens p) t k * bCut C (dens p) 0.04 a k
  have h : (∑ k, w k) = ∑ i, w (sel i) := by
    have hj : Set.InjOn sel (↑(Finset.univ : Finset (Fin n))) := fun _ _ _ _ h => r.injective h
    rw [← Finset.sum_image hj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hn => ?_
    have hz : (C k.succ).vl = 0 :=
      r.pin k (fun i he => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    simp only [w,atCut,hz,mul_zero,zero_mul]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  unfold w
  rw [atCut,r.dir,b_expand hp r ha hl hq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn := (hl i).ne'
  unfold boundary coord
  field_simp

theorem mixed_eq (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (t : ℝ) :
    gram C (dens p) 0.04 t a = MovingPanels.form (mixed p C sel A l t a) (coord l v) := by
  rw [gram,q_expand C hl hq,g_expand hp r ha hl hq,
    pairing_both (U:=qcol A l) (continuous_dens hp) C t (coord l v)
      (fun _ _ => continuous_const) (gcol_cont hp r ha A l),cut_expand hp r ha hl hq]
  simp only [MovingPanels.form,mixed,bulk,add_mul,Finset.sum_add_distrib]

theorem square_eq (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j)
    (ht : t ∈ Icc (0:ℝ) 1) :
    fieldNorm C (dens p) t (gfield C (dens p) 0.04 a)^2 =
      MovingPanels.form (squares p C sel A l t a) (coord l v) := by
  rw [fieldNorm,Real.sq_sqrt (nonnegative_pair (f:=dens p) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (r.ordered t ht) _),g_expand hp r ha hl hq]
  exact pairing_both (continuous_dens hp) C t _ (gcol_cont hp r ha A l) (gcol_cont hp r ha A l)

/-- Signed-center and absolute Gram inclusions for the exact scaled columns.
    All times, including the two independent cell partitions, are explicit. -/
def Entries (p : Parameters) (P : MovingPanels.Panel) (l : Fin n → ℝ) (sel : Fin n → Fin m)
    (C : Fin (m+1) → Cell) :=
  (∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    LowerEntry P (mixed p C sel (Zone.qentry P) l t a)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    UpperEntry P (squares p C sel (Zone.qentry P) l t a))

variable {P : MovingPanels.Panel}

theorem coords (hl : ∀ j, 0 < l j) (v : Fin n → ℝ) :
    MovingPanels.magnitude l v = fun j => |coord l v j| := by
  funext j
  rw [MovingPanels.magnitude,coord,abs_mul,abs_of_pos (hl j)]

theorem both (hp : p.σ = 5) (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, Zone.qentry P i j*v j) (h : Entries p P l sel C)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l v) ≤
      gram C (dens p) 0.04 t a ∧
    fieldNorm C (dens p) t (gfield C (dens p) 0.04 a)^2 ≤
      MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l v) := by
  rw [mixed_eq hp r ha hl hq,square_eq hp r ha hl hq ht,coords hl]
  exact ⟨lower (h.1 t ht a ha) _,upper (h.2 t ht a ha) _⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
set_option Elab.async false
open Central Parameters
variable {m n : ℕ} {θ : ℝ} {v : Fin n → ℝ}
    {C : Fin (m+1) → V13.Flow.Cell}

def Widths (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ i, (C i).r - (C i).l < 12.2 ∧
    ((C i).r - (C i).l > 6.5 ∨
      (3.5 < (C i).r - (C i).l ∧ (C i).vl = 0 ∧ (C i).vr = 0)) ∧
    |(C i).vl| ≤ 0.45 ∧ |(C i).vr| ≤ 0.45

theorem motion {s t : ℝ} (hs : |s| ≤ 0.45) (ht : t ∈ Icc (0:ℝ) 1) :
    |t*s| ≤ 0.45 := by
  rw [abs_mul,abs_of_nonneg ht.1]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2) hs

theorem Widths.moved (h : Widths C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    V13.Flow.left (C i) t < V13.Flow.right (C i) t ∧
    V13.Flow.right (C i) t - V13.Flow.left (C i) t < 13.1 := by
  obtain ⟨hu,hl,ha,hb⟩ := h i
  obtain ⟨h₀,h₁⟩ := abs_le.mp (motion ha ht)
  obtain ⟨h₂,h₃⟩ := abs_le.mp (motion hb ht)
  unfold V13.Flow.left V13.Flow.right V13.Flow.cut
  rcases hl with he|⟨he,_,_⟩ <;> constructor <;> linarith only [hu,he,h₀,h₁,h₂,h₃]

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- Reconstruct the unscaled grid directly on the actual shifted cells. -/
theorem physical_grid (ht : |θ-phase| ≤ 0.00026) (hc : Moved c (refcut θ)) :
    Moving.Grid (state θ c) Moving.longSel (Moving.localCuts θ) (diffcut c θ) := by
  have hf : ∀ i : Fin 11, (Moving.longSel i).succ.castSucc = free i := by decide +kernel
  refine ⟨join hc,fun _ h => separated ht hc h,smooth_polynomial θ,?_,?_,?_,?_⟩
  · have h : ∀ i j, Moving.longSel i = Moving.longSel j → i = j := by decide +kernel
    exact fun i j => h i j
  · intro k hk
    have hpin : ∀ k : Fin 12, (∀ i, Moving.longSel i ≠ k) →
        displacement k.succ.castSucc = 0 := by decide +kernel
    change c k.succ.castSucc - refcut θ k.succ.castSucc = 0
    refine abs_nonpos_iff.mp ((hc.2.2 _).trans ?_)
    rw [Rows.coord,hpin k hk]
    norm_num
  · intro i
    change refcut θ (Moving.longSel i).succ.castSucc = refcut θ (free i)
    rw [hf]
  · intro i
    change c (Moving.longSel i).succ.castSucc-refcut θ (Moving.longSel i).succ.castSucc =
      c (free i)-refcut θ (free i)
    rw [hf]

theorem physical_velocity (θ : ℝ) (c : Cut → ℝ) (i : Cell) :
    (state θ c i).q =
      ∑ j : Fin 11, Moving.Zone.qentry panel_local_0 i j * diffcut c θ j :=
  Moving.Zone.local_shift i (diffcut c θ)

/-- The source-rule width assumptions hold on the whole displacement box.
    Neither of the two component tests needs a smaller velocity bound. -/
theorem physical_widths (ht : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ)) :
    Moving.Trial.Widths (state θ c) := by
  have hx := small_argument ht
  have chk : ∀ i : Cell, Outer.lower phaseB 7500 (-122000)
      (minus (cuts i.castSucc) (cuts i.succ)) = true := by decide +kernel
  intro i
  refine ⟨?_,Or.inl (lt_trans (by norm_num) (nominal_width hx i)),
    move_limit hc i.castSucc,move_limit hc i.succ⟩
  have e := lower13 hx (chk i)
  change location i.succ (argument θ) - location i.castSucc (argument θ) < 12.2
  unfold location
  norm_num at e
  linarith only [e]

theorem physical_coefficients (i : Cell) (j : Fin 11) :
    |Moving.Zone.qentry panel_local_0 i j / lam j| ≤ 1e19 := by
  have chk : ∀ a : Cell, ∀ b : Fin 11,
      |Moving.Zone.component panel_local_0 a.val b.val| ≤ 10^19 * rawScale b := by
    decide +kernel
  rw [abs_div,abs_of_pos (lam_pos j),div_le_iff₀ (lam_pos j),Moving.Zone.qentry,lam,
      abs_div,abs_of_pos D_positive,←mul_div_assoc,div_le_div_iff_of_pos_right D_positive]
  have e := (Int.cast_le (R:=ℝ)).mpr (chk i j)
  norm_num at e ⊢
  exact e

/-- The true first matrix is needed only in the open time triangle and the
    second one only at the terminal partition. No column tests at t = a. -/
structure PhysicalEntries (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    Moving.Matrix.LowerEntry panel_local_0
      (Moving.Matrix.mixed p (state θ c) Moving.longSel
        (Moving.Zone.qentry panel_local_0) lam t a)
  gram : ∀ a ∈ Icc (0:ℝ) 1, Moving.Matrix.UpperEntry panel_local_0
      (Moving.Matrix.squares p (state θ c) Moving.longSel
        (Moving.Zone.qentry panel_local_0) lam 1 a)

theorem physical_of_full_entries
    (he : Moving.Matrix.Entries p panel_local_0 lam Moving.longSel (state θ c)) :
    PhysicalEntries p θ c :=
  ⟨fun _ ht _ ha => he.1 _ (Ioo_subset_Icc_self ht) _ ⟨ha.1.le,(ha.2.trans ht.2).le⟩,
    fun a ha => he.2 1 (by norm_num) a ha⟩

theorem enclosure_from_entries (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : PhysicalEntries p θ c) : Enclosure p θ c := by
  have r := physical_grid ht hc
  have hq := physical_velocity θ c
  constructor
  · intro t htt a ha
    have h : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans htt.2).le⟩
    rw [K,Moving.Matrix.mixed_eq hσ r h lam_pos hq,B,vector,Moving.Matrix.coords lam_pos]
    exact Moving.Matrix.lower (he.mixed t htt a ha) _
  intro a ha
  rw [normG,Moving.Matrix.square_eq hσ r ha lam_pos hq (by norm_num),
    M,vector,Moving.Matrix.coords lam_pos]
  exact Moving.Matrix.upper (he.gram a ha) _

theorem scalar_from_entries (hσ : p.σ = 5) (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (hc : ∀ θ, |θ-phase| ≤ 0.00026 → CellError p θ)
    (hi : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      (∃ i, diffcut c θ i ≠ 0) → PhysicalEntries p θ c) :
    ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) → required p θ c ≤ available p θ c :=
  scalar_from_nodes hσ hp hn hc fun _ _ ht hm he =>
    enclosure_from_entries hσ ht hm (hi _ _ ht hm he)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP52Mesh_T -/
@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
open V13.FixedPath

theorem sharpened :
    (∀ j : Fin 48, 3*meshScale < 1000*weightW j) ∧
    800*(rootW 0+meshScale) < meshScale ∧
    800*(meshScale-rootW 47) < meshScale := by decide +kernel

theorem nodes (j : Fin 48) : 0.003 < ruleCoeff j ∧ |ruleNode j| < 1 := by
  have h : 3*(meshScale:ℝ) < 1000*weightW j := by exact_mod_cast sharpened.1 j
  refine ⟨?_,(nodes_checked j).2⟩
  rw [ruleCoeff,lt_div_iff₀ ruleScale_pos]
  linarith only [h]

theorem endpoints : ruleNode 0-(-1) < 1/800 ∧ 1-ruleNode 47 < 1/800 := by
  have hw : 800*((rootW 0:ℝ)+meshScale) < (meshScale:ℝ) ∧
      800*((meshScale:ℝ)-rootW 47) < (meshScale:ℝ) := by
    exact_mod_cast sharpened.2
  rw [ruleNode,ruleNode,sub_lt_iff_lt_add,sub_lt_comm,div_lt_iff₀ ruleScale_pos,
    lt_div_iff₀ ruleScale_pos]
  constructor <;> linarith only [hw.1,hw.2]

theorem weights : ∑ j, |ruleCoeff j| ≤ 2.001 := by
  have hm := (abs_lt.mp (rule_moments 0 (by decide))).2
  rw [monomial_exact] at hm
  unfold discreteW at hm
  simp only [pow_zero,mul_one] at hm
  have hw (j) : |ruleCoeff j| = ruleCoeff j :=
    abs_of_pos (lt_trans (by norm_num) (nodes j).1)
  simp only [hw]
  norm_num [targetMoment] at hm
  linarith only [hm]

theorem exact_rule :
    (∀ j : Fin 48, 0.003 < ruleCoeff j ∧ |ruleNode j| < 1) ∧
    (∀ j : Fin 47, 0 < ruleNode j.succ-ruleNode j.castSucc ∧
      ruleNode j.succ-ruleNode j.castSucc < 1/13) ∧
    (ruleNode 0-(-1) < 1/800 ∧ 1-ruleNode 47 < 1/800) ∧
    (∀ k : ℕ, k < 96 → |discrepancy ruleNode ruleCoeff (fun z => z^k)| < 1/10^76) :=
  ⟨nodes,rule_steps,endpoints,rule_moments⟩

theorem error_abs {f : ℝ → ℝ} {b : ℝ} (hf : ∀ z, |z| ≤ 1 → |f z| ≤ b) :
    |discrepancy ruleNode ruleCoeff f| ≤ 4.001*b := by
  have hb := (abs_nonneg (f 0)).trans (hf 0 (by norm_num))
  have hi : |∫ z in (-1:ℝ)..1, f z| ≤ b*2 := by
    rw [←Real.norm_eq_abs,show (2:ℝ) = |(1:ℝ) - -1| by norm_num]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro z hz
    rw [Real.norm_eq_abs]
    refine hf z ?_
    rw [abs_le,←Set.mem_Icc,←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact uIoc_subset_uIcc hz
  have hs : |∑ j, ruleCoeff j*f (ruleNode j)| ≤ 2.001*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right weights hb)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (nodes j).2.le) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [hi,hs])

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 27000
set_option maxHeartbeats 17000000
set_option Elab.async false
open V13.FixedPath
variable {B : ℝ} {F : ℂ → ℂ}

def ratio : ℝ := (28/5:ℝ)⁻¹
def poly (a : ℕ → ℂ) (x : ℝ) := ∑ k ∈ Finset.range 96, (a k).re*cheb k x

theorem poly_discrepancy (hB : 0 < B) (a : ℕ → ℂ)
    (h : ∀ k < 96, ‖a k‖ ≤ 2.00002*B*ratio^k) :
    |discrepancy ruleNode ruleCoeff (poly a)| ≤ 4*B/10^76 := by
  have he : discrepancy ruleNode ruleCoeff (poly a) =
      ∑ k ∈ Finset.range 96, (a k).re * discrepancy ruleNode ruleCoeff (cheb k) :=
    linear_comb _ _ cheb_cont
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hg : 0 < growth := lt_of_lt_of_le zero_lt_one growth_bounds.1
  have hp : 0 < ratio := by norm_num [ratio]
  have hr : growth*ratio < 1 := by unfold ratio; norm_num; linarith only [growth_bounds.2]
  have hs : ∑ k ∈ Finset.range 96, (growth*ratio)^k ≤ 1.9 := by
    refine (geometric_sum (by positivity) hr 96).trans ?_
    rw [←one_div,div_le_iff₀ (by linarith only [hr] : 0 < 1-growth*ratio)]
    unfold ratio
    norm_num
    linarith only [growth_bounds.2]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2.00002*B/10^76 by positivity)).trans (by linarith only [hB]))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  refine (mul_le_mul ((Complex.abs_re_le_norm _).trans (h k (Finset.mem_range.mp hk)))
    (basis_error rule_checked (Finset.mem_range.mp hk)) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem approximate96 (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B) :
    ∃ a : ℕ → ℂ,
      (∀ k < 96, ‖a k‖ ≤ 2.00002*B*ratio^k) ∧
      ∀ x : ℝ, |x| ≤ 1 → |(F x).re-poly a x| ≤
        (B*ratio^96)/100000 + 2.00002*(B*ratio^96)*(28/23) := by
  let δ := B*ratio^96/100000
  have hp : 0 < ratio := by norm_num [ratio]
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ B/100000 := by
    unfold δ
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hB.le (pow_le_one₀ hp.le (by norm_num [ratio]))) (by norm_num)
  obtain ⟨N,a,h₁,h₂⟩ := finite_approx hf hb hd 96
  have hh (k) (hk : k < 96+N) : ‖a k‖ ≤ 2.00002*B*ratio^k :=
    le_trans (h₁ k hk) (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity))
  refine ⟨a,fun k hk => hh k (by omega),?_⟩
  intro x hx
  have h₃ := h₂ (x:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hx.trans (by norm_num))
  have h₄ : ‖∑ k ∈ Finset.range N, a (96+k)*T (96+k) x‖ ≤ 2.00002*(B*ratio^96)*(28/23) := by
    refine terms_bound (a:=fun k => a (96+k)) N hx (by positivity) ?_ 96
    intro k hk
    refine (hh (96+k) (by omega)).trans_eq ?_
    unfold ratio
    rw [pow_add]
    ring
  rw [Finset.sum_range_add,←sub_sub] at h₃
  have ht := norm_add_le (F x-(∑ k ∈ Finset.range 96, a k*T k x) -
      (∑ k ∈ Finset.range N, a (96+k)*T (96+k) x))
      (∑ k ∈ Finset.range N, a (96+k)*T (96+k) x)
  rw [sub_add_cancel] at ht
  have he : (F x).re-poly a x = (F x-(∑ k ∈ Finset.range 96, a k*T k x)).re := by
    simp only [Complex.sub_re,poly,Complex.re_sum,realT,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (ht.trans (add_le_add h₃.le h₄))

theorem error56 (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B) :
    |discrepancy ruleNode ruleCoeff (fun z => (F z).re)| ≤
      B*(8.01*ratio^96/(1-ratio)+4/10^76) ∧
    B*(8.01*ratio^96/(1-ratio)+4/10^76) < 3e-71*B := by
  obtain ⟨a,ha,ht⟩ := approximate96 hf hb hB
  let f := fun z : ℝ => (F z).re
  have hi : IntervalIntegrable f volume (-1:ℝ) 1 := by
    have hc := hf.continuousOn.comp (Complex.continuous_ofReal.continuousOn
      (s:=uIcc (-1:ℝ) 1)) (by
        intro y hy
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
        rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
        exact (abs_le.mpr hy).trans (by norm_num))
    exact (Complex.continuous_re.comp_continuousOn hc).intervalIntegrable
  have hp : IntervalIntegrable (poly a) volume (-1:ℝ) 1 := by
    have hc : Continuous (poly a) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (cheb_cont k)
    exact hc.intervalIntegrable _ _
  have he := error_abs (f:=fun z => f z-poly a z) ht
  rw [discrepancy_sub hi hp] at he
  have hs := abs_add_le
    (discrepancy ruleNode ruleCoeff f - discrepancy ruleNode ruleCoeff (poly a))
    (discrepancy ruleNode ruleCoeff (poly a))
  rw [sub_add_cancel] at hs
  constructor
  · refine hs.trans ((add_le_add he (poly_discrepancy hB a ha)).trans ?_)
    unfold ratio
    norm_num
    linarith only [hB]
  rw [mul_comm B]
  exact mul_lt_mul_of_pos_right (by norm_num [ratio]) hB

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
open V13.FixedPath

/- V14PhaseEllipseMap, with the bounds and displacements on the
   moving comparison ellipse. -/
theorem wide_radius (t : ℝ) : ‖jouk (circle56 t)‖ ≤ 2.89 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,Motion.circle_norm]
  norm_num

theorem narrow_radius (t : ℝ) : |(jouk (circle56 t)).im| ≤ (759/280) := by
  have he : (jouk (circle56 t)).im = (759/280)*(mode 1 t).im := by
    rw [jouk,circle56,mul_inv,Complex.inv_eq_conj (mode_norm 1 t)]
    rw [show (28/5:ℂ) = ((28/5:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      ←Complex.ofReal_inv,Complex.div_ofReal_im]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<(759/280))]
  exact mul_le_of_le_one_right (by norm_num)
    ((Complex.abs_im_le_norm _).trans_eq (mode_norm 1 t))

variable {a b : ℝ}

variable {a b : ℝ}

theorem affine_bounds (ha : a < b) (hl : b-a < 13.1) (t : ℝ) :
    |(affine a b (jouk (circle56 t))).im| < 17.8 ∧
    a-12.5 < (affine a b (jouk (circle56 t))).re ∧
    (affine a b (jouk (circle56 t))).re < b+12.5 := by
  have hp : 0 < (b-a)/2 := by linarith
  simp only [affine,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,abs_mul,abs_of_pos hp]
  have hm := mul_le_mul_of_nonneg_left (narrow_radius t) hp.le
  obtain ⟨hx,hy⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (wide_radius t))
  have hs := mul_le_mul_of_nonneg_left hx hp.le
  have hu := mul_le_mul_of_nonneg_left hy hp.le
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hm,hs,hu]

theorem back_radius (hl : 6.5 < b-a) {r s : ℝ} (hr : |r| ≤ 0.45)
    (hs : |s| ≤ 0.45) (t : ℝ) :
    ‖back a b (affine (a+r) (b+s) (jouk (circle56 t)))‖ < 3.5 := by
  have hp : 0 < b-a := by linarith
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
  let z := jouk (circle56 t)
  have he : back a b (affine (a+r) (b+s) z) =
      z+((((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ))/((b-a:ℝ):ℂ)) := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  have hr' := (abs_sub s r).trans (add_le_add hs hr)
  have hs' := (abs_add_le s r).trans (add_le_add hs hr)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₁ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖ ≤ (0.45+0.45)*(2.89)+(0.45+0.45) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hr' (wide_radius t) (norm_nonneg _) (by norm_num)) hs'
  have h₂ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖/(b-a) ≤ 0.54 := by
    rw [div_le_iff₀ hp]
    linarith only [h₁,hl]
  exact (add_le_add (wide_radius t) h₂).trans_lt (by norm_num)


theorem back_fixed (hl : 3.5 < b-a) (t : ℝ) :
    ‖back a b (affine a b (jouk (circle56 t)))‖ < 3.5 := by
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast (lt_trans (by norm_num) hl).ne'
  have he (z : ℂ) : back a b (affine a b z) = z := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  rw [he]
  exact (wide_radius t).trans_lt (by norm_num)

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters MovingPanels
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option Elab.async false

/-- The real input and output at each bulk quadrature node. Rows of
    the lifted matrix have already been divided by their own scales. -/
structure Samples (n r : ℕ) where
  mass : Fin r → ℝ
  dev : Fin r → ℝ
  lift : Fin r → Fin n → ℝ
  mid : Fin r → Fin n → ℝ
  radius : Fin r → Fin n → ℝ

variable {n r : ℕ} {P : Panel} {S : Samples n r} {w : Fin r → ℝ}
    {g : Fin r → Fin n → ℝ} {U F B G : Fin n → Fin n → ℝ}

def Fits (S : Samples n r) (w : Fin r → ℝ) (g : Fin r → Fin n → ℝ) :=
  ∀ b, 0 ≤ S.mass b ∧ |w b-S.mass b| ≤ S.dev b ∧ ∀ j, |g b j-S.mid b j| ≤ S.radius b j

def mixedSum (w : Fin r → ℝ) (A g : Fin r → Fin n → ℝ) (i j : Fin n) :=
  ∑ b, w b * g b j * A b i

def devSum (S : Samples n r) (i j : Fin n) :=
  ∑ b, |S.lift b i| * (S.mass b * S.radius b j + S.dev b * (|S.mid b j|+S.radius b j))

def height (S : Samples n r) (b : Fin r) (j : Fin n) := |S.mid b j|+S.radius b j
def squareSum (S : Samples n r) (i j : Fin n) :=
  ∑ b, (S.mass b + S.dev b) * height S b i * height S b j

theorem Fits.height (h : Fits S w g) (b : Fin r) (i : Fin n) : |g b i| ≤ height S b i := by
  have h' := abs_add_le (S.mid b i) (g b i-S.mid b i)
  rw [show S.mid b i + (g b i-S.mid b i) = g b i by ring] at h'
  exact h'.trans (add_le_add le_rfl ((h b).2.2 i))

theorem Fits.mixed (h : Fits S w g) (i j : Fin n) :
    |mixedSum w S.lift g i j - mixedSum S.mass S.lift S.mid i j| ≤ devSum S i j := by
  unfold mixedSum devSum
  rw [←Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  rw [←sub_mul,abs_mul,mul_comm _ |S.lift b i|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show w b*g b j-S.mass b*S.mid b j =
    S.mass b*(g b j-S.mid b j)+(w b-S.mass b)*g b j by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (h b).1]
    exact mul_le_mul_of_nonneg_left ((h b).2.2 j) (h b).1
  rw [abs_mul]
  exact mul_le_mul (h b).2.1 (h.height b j) (abs_nonneg _) ((abs_nonneg _).trans (h b).2.1)

theorem Fits.squares (h : Fits S w g) (i j : Fin n) :
    |mixedSum w g g i j| ≤ squareSum S i j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hw : |w b| ≤ S.mass b + S.dev b := by
    have h' := abs_add_le (S.mass b) (w b-S.mass b)
    rw [show S.mass b + (w b-S.mass b) = w b by ring,abs_of_nonneg (h b).1] at h'
    exact h'.trans (add_le_add le_rfl (h b).2.1)
  rw [abs_mul,abs_mul,mul_right_comm]
  have hw' := (abs_nonneg _).trans hw
  exact mul_le_mul (mul_le_mul hw (h.height b i) (abs_nonneg _) hw') (h.height b j)
    (abs_nonneg _) (mul_nonneg hw' ((abs_nonneg _).trans (h.height b i)))

/-- A one-sided price at the diagonal and absolute off-diagonal bounds
    for the cut terms. They do not include any bulk entry. -/
def Cuts (B R : Fin n → Fin n → ℝ) :=
  ∀ i j, if i = j then R i j ≤ B i j else |B i j| ≤ R i j

def Recorded (P : Panel) (S : Samples n r) (R : Fin n → Fin n → ℝ) :=
  ∀ i j, let M := mixedSum S.mass S.lift S.mid i j
         let δ := devSum S i j
         let ρ := (MovingPanels.rad P i.val j.val:ℝ)/MovingPanels.D
         (center P i j - ρ ≤ M - δ + (if i = j then R i j else -R i j)) ∧
         (i ≠ j → M + δ + R i j ≤ center P i j + ρ) ∧
         squareSum S i j ≤ (MovingPanels.gram P i.val j.val:ℝ)/MovingPanels.D

theorem from_samples {R : Fin n → Fin n → ℝ}
    (h : Fits S w g) (hr : Recorded P S R) (hb : Cuts B R)
    (hu : ∀ i j, |U i j - mixedSum w S.lift g i j| ≤ 1e-25)
    (hg : ∀ i j, |G i j - mixedSum w g g i j| ≤ 1e-25) :
    LowerEntry P (fun i j => U i j+B i j) ∧ UpperEntry P G := by
  constructor
  · intro i j
    have h₀ : (if i = j then R i j else -R i j) ≤ B i j := by
      specialize hb i j
      split
      · next e => simpa only [e,↓reduceIte] using hb
      next e =>
        rw [if_neg e] at hb
        exact (abs_le.mp hb).1
    constructor
    · unfold err
      linarith only [(hr i j).1,h₀,(abs_le.mp (hu i j)).1,(abs_le.mp (h.mixed i j)).1]
    intro hn
    specialize hb i j
    rw [if_neg hn] at hb
    unfold err
    linarith only [(hr i j).2.1 hn,(abs_le.mp hb).2,
      (abs_le.mp (hu i j)).2,(abs_le.mp (h.mixed i j)).2]
  intro i j
  have he := abs_add_le (mixedSum w g g i j) (G i j - mixedSum w g g i j)
  rw [show mixedSum w g g i j + (G i j - mixedSum w g g i j) = G i j by ring] at he
  exact he.trans (add_le_add ((h.squares i j).trans (hr i j).2.2) (hg i j))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow V13.FixedPath Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 28000
set_option maxHeartbeats 14200000
set_option Elab.async false
variable {n m : ℕ} {p : Parameters} {t : ℝ} {C : Fin (m+1) → Cell}

def span (l r : ℝ) := (r-l)/2
def mapped (l r x : ℝ) := span l r * x + (l+r)/2

def AnalyticRow (l r : ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.closedBall 0 3.5) ∧
    (∀ a, ‖F (Phase.Ellipse.jouk (circle56 a))‖ ≤ 1e42) ∧
    ∀ x : ℝ, (F x).re = span l r * f (mapped l r x)

theorem source_rule {l r : ℝ} {f : ℝ → ℝ} (hl : l < r) (h : AnalyticRow l r f) :
    |(∫ x in l..r, f x) -
      ∑ j : Fin 48, ruleCoeff j * (span l r * f (mapped l r (ruleNode j)))| < 3e-29 := by
  obtain ⟨F,hf,hb,he⟩ := h
  have h' := error56 hf hb (by norm_num)
  have ha : span l r ≠ 0 := (div_pos (sub_pos.mpr hl) (by norm_num : (0:ℝ)<2)).ne'
  have h₁ : span l r*(-1)+(l+r)/2 = l := by unfold span; ring
  have h₂ : span l r*1+(l+r)/2 = r := by unfold span; ring
  have hi : (∫ x in (-1:ℝ)..1, span l r * f (mapped l r x)) = ∫ x in l..r, f x := by
    unfold mapped
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f ha,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ ha]
  have HH := h'.1.trans_lt h'.2
  unfold Phase.Ellipse.discrepancy at HH
  simp only [he,hi] at HH
  rw [abs_sub_comm]
  exact HH.trans_le (by norm_num : (3e-71:ℝ)*1e42 ≤ 3e-29)

abbrev Site (m : ℕ) := Fin ((m+1)*48)
def ix (b : Site m) : Fin (m+1) × Fin 48 := finProdFinEquiv.symm b

def location (C : Fin (m+1) → Cell) (t : ℝ) (b : Site m) :=
  mapped (left (C (ix b).1) t) (right (C (ix b).1) t) (ruleNode (ix b).2)

def mass (p : Parameters) (C : Fin (m+1) → Cell) (t : ℝ) (b : Site m) :=
  ruleCoeff (ix b).2 * span (left (C (ix b).1) t) (right (C (ix b).1) t) *
    dens p (location C t b)

def samples (C : Fin (m+1) → Cell) (t : ℝ) (U : Fin n → V13.Flow.Rows m)
    (b : Site m) (i : Fin n) := U i (ix b).1 (location C t b)

def AnalyticPair (p : Parameters) (C : Fin (m+1) → Cell) (t : ℝ)
    (U V : Fin n → V13.Flow.Rows m) :=
  ∀ i j k, AnalyticRow (left (C k) t) (right (C k) t) (fun x => U i k x*V j k x*dens p x)

theorem pair_rule (hm : m ≤ 12) (hs : ∀ k, left (C k) t < right (C k) t)
    {U V : Fin n → V13.Flow.Rows m} (h : AnalyticPair p C t U V) (i j : Fin n) :
    |pairing C (dens p) t (U i) (V j) -
      mixedSum (mass p C t) (samples C t U) (samples C t V) i j| ≤ 1e-25 := by
  let f (k : Fin (m+1)) (x : ℝ) := U i k x*V j k x*dens p x
  let data (k : Fin (m+1)) (a : Fin 48) := ruleCoeff a *
    (span (left (C k) t) (right (C k) t) *
      f k (mapped (left (C k) t) (right (C k) t) (ruleNode a)))
  have he : mixedSum (mass p C t) (samples C t U) (samples C t V) i j =
      ∑ k, ∑ a, data k a := by
    unfold mixedSum
    rw [← Fintype.sum_prod_type (fun b : Fin (m+1) × Fin 48 => data b.1 b.2)]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun b => ?_
    dsimp only [mass,samples,location,data,ix,f]
    ring
  rw [he,pairing,←Finset.sum_sub_distrib]
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun k _ => (source_rule (hs k) (h i j k)).le) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 29000
set_option maxHeartbeats 17500000
set_option Elab.async false
variable {n m : ℕ} {l r : ℝ} {p : Parameters} {t : ℝ} {C : Fin (m+1) → Cell}

def normal : ℝ := (Real.sqrt (2*Real.pi))⁻¹/5

def jac (l r : ℝ) (z : ℂ) :=
  ((span l r * normal : ℝ):ℂ)*Complex.exp (-(affine l r z ^ 2)/50)

theorem jac_diff (l r : ℝ) : Differentiable ℂ (jac l r) := by
  unfold jac affine
  fun_prop

theorem jac_real (hp : p.σ = 5) (l r x : ℝ) :
    jac l r x = ((span l r * dens p (mapped l r x) : ℝ):ℂ) := by
  rw [dens_eq hp,←mul_assoc,jac]
  have he : affine l r x = ((mapped l r x:ℝ):ℂ) := by
    rw [mapped,span,affine,add_comm l r]
    push_cast
    rfl
  simp only [he,normal,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem jac_bound (hl : l < r) (hu : r-l < 13.1) (a : ℝ) :
    ‖jac l r (jouk (circle56 a))‖ < 1e4 := by
  have hs : 0 < span l r := div_pos (sub_pos.mpr hl) (by norm_num)
  have hm : span l r < 6.55 := by unfold span; linarith only [hu]
  have h₀ : 0 < normal := by unfold normal; positivity
  have h₁ : normal < 0.08 := by unfold normal; linarith only [Gap.Lift.normal_high]
  let z := affine l r (jouk (circle56 a))
  have hz : |z.im| < 17.8 := (Motion.affine_bounds hl hu a).1
  have hi : (-(z^2)/50).re < 7 := by
    rw [show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.neg_re,pow_two,Complex.mul_re]
    have h := pow_le_pow_left₀ (abs_nonneg _) hz.le 2
    rw [sq_abs] at h
    nlinarith only [h,sq_nonneg z.re]
  have h₂ : Real.exp 7 ≤ 3^7 := by
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  rw [jac,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp]
  have hh : span l r * normal ≤ 6.55*0.08 := mul_le_mul hm.le h₁.le h₀.le (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul hh ((Real.exp_le_exp.mpr hi.le).trans h₂)
    (Real.exp_pos _).le (by norm_num)) (by norm_num)

def AnalyticColumn (l r : ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.closedBall 0 3.5) ∧
    (∀ a, ‖F (jouk (circle56 a))‖ ≤ 1e19) ∧ ∀ x : ℝ, F x = (f (mapped l r x) : ℂ)

theorem constant_column (l r : ℝ) {q : ℝ} (hq : |q| ≤ 1e19) :
    AnalyticColumn l r (fun _ => q) := by
  refine ⟨fun _ => (q:ℂ),differentiableOn_const _,fun _ => ?_,fun _ => rfl⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hq

theorem product_columns (hp : p.σ = 5) (hl : l < r) (hu : r-l < 13.1)
    {u v : ℝ → ℝ} (h : AnalyticColumn l r u) (h' : AnalyticColumn l r v) :
    AnalyticRow l r (fun x => u x*v x*dens p x) := by
  obtain ⟨U,hU,bU,eU⟩ := h
  obtain ⟨V,hV,bV,eV⟩ := h'
  refine ⟨fun z => U z*V z*jac l r z,(hU.mul hV).mul (jac_diff _ _).differentiableOn,?_,?_⟩
  · intro a
    rw [norm_mul,norm_mul]
    exact le_trans (mul_le_mul
      (mul_le_mul (bU a) (bV a) (norm_nonneg _) (by norm_num))
      (jac_bound hl hu a).le (norm_nonneg _) (by norm_num)) (by norm_num)
  intro x
  dsimp only
  rw [eU,eV,jac_real hp,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

def Columns (C : Fin (m+1) → Cell) (t : ℝ) (U : Fin n → V13.Flow.Rows m) :=
  ∀ i k, AnalyticColumn (left (C k) t) (right (C k) t) (U i k)

theorem from_columns (hp : p.σ = 5) (hw : Trial.Widths C) (ht : t ∈ Icc (0:ℝ) 1)
    {U V : Fin n → V13.Flow.Rows m} (hu : Columns C t U) (hv : Columns C t V) :
    AnalyticPair p C t U V := by
  intro i j k
  have hh := hw.moved ht k
  exact product_columns hp hh.1 hh.2 (hu i k) (hv j k)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel}

/-- Only the scaled derivative columns still require analytic continuation.
    The samples are evaluated using the continuous posterior on actual
    source nodes, before an observation discretization is introduced. -/
def Evaluation (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) (t a : ℝ) :=
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  let g := gcol p C sel A l a
  Columns C t g ∧
    ∃ (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
      S.lift = samples C t (qcol A l) ∧
      Fits S (mass p C t) (samples C t g) ∧
      Cuts (boundary p C sel A l t a) R ∧ Recorded P S R

def AllNodes (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, Evaluation p P l sel C t a

theorem from_nodes (hp : p.σ = 5) (hm : m ≤ 12) (hw : Trial.Widths C)
    (hh : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j / l j| ≤ 1e19)
    (ht : t ∈ Icc (0:ℝ) 1) (h : Evaluation p P l sel C t a) :
    LowerEntry P (mixed p C sel (qentry P) l t a) ∧
    UpperEntry P (squares p C sel (qentry P) l t a) := by
  obtain ⟨hg,S,R,he,hf,hb,hr⟩ := h
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  have hq : Columns C t (qcol A l) := fun i k => constant_column _ _ (hh k i)
  have hs (k) := (hw.moved ht k).1
  refine from_samples (U:=bulk p C sel A l t a) hf hr hb ?_ ?_
  · rw [he]
    exact pair_rule hm hs (from_columns hp hw ht hq hg)
  exact pair_rule hm hs (from_columns hp hw ht hg hg)

theorem entries (hp : p.σ = 5) (hm : m ≤ 12) (hw : Trial.Widths C)
    (hh : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j / l j| ≤ 1e19)
    (h : AllNodes p P l sel C) : Entries p P l sel C :=
  ⟨fun t ht a ha => (from_nodes hp hm hw hh ht (h t ht a ha)).1,
    fun t ht a ha => (from_nodes hp hm hw hh ht (h t ht a ha)).2⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 29000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- Each evaluation uses 13*48 actual source nodes and the true posterior.
    The second coordinate is the time of differentiation. -/
def PhysicalEvaluation (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop :=
  (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    Moving.Matrix.Evaluation p panel_local_0 lam Moving.longSel (state θ c) t a) ∧
  (∀ a ∈ Icc (0:ℝ) 1,
    Moving.Matrix.Evaluation p panel_local_0 lam Moving.longSel (state θ c) 1 a)

theorem entries_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.003)
    (hc : Moved c (refcut θ)) (he : PhysicalEvaluation p θ c) : PhysicalEntries p θ c := by
  have hw := physical_widths ht hc
  constructor
  · intro t htt a ha
    exact (Moving.Matrix.from_nodes hσ (by decide) hw physical_coefficients
      (Ioo_subset_Icc_self htt) (he.1 t htt a ha)).1
  intro a ha
  exact (Moving.Matrix.from_nodes hσ (by decide) hw physical_coefficients
    (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) (he.2 a ha)).2

theorem enclosure_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : PhysicalEvaluation p θ c) : Enclosure p θ c :=
  enclosure_from_entries hσ ht hc
    (entries_from_evaluation hσ (ht.trans (by norm_num)) hc he)

theorem physical_box_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : (∃ i, diffcut c θ i ≠ 0) → PhysicalEvaluation p θ c) :
    Enclosure p θ c :=
  enclosure_of_nonzero hc fun hv => enclosure_from_evaluation hσ ht hc (he hv)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x : ℝ}

def boundaryActual (θ : ℝ) (i : Cell) (x : ℝ) :=
  row0 false (fitted0 θ) x (realSignal θ i x)

def boundaryMesh (θ : ℝ) (i : Cell) (x : ℝ) :=
  shortRow false (gridFit θ) x (realSignal θ i x)

def edgeGap (f : ℝ → Cell → ℝ → ℝ) (θ : ℝ) (k : Fin 11) :=
  f θ (leftCell k) (phaseCut θ (free k)) - f θ (rightCell k) (phaseCut θ (free k))

def meshJump (θ : ℝ) :=
  ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryMesh θ k ^ 2

theorem boundary_cost (ht : |θ-phase| ≤ 0.004) (i : Cell) (x : ℝ) :
    trialCost classical θ (refcut θ) 0 i x = boundaryActual θ i x := by
  have hz : moved θ (refcut θ) 0 = refcut θ := by funext j; simp [moved]
  have he : receiverAt classical θ (refcut θ) 0 = fitted0 θ := by
    rw [receiverAt,hz]
    exact actual_fitted ht
  rw [trialCost,signalAt,zero_mul,add_zero,Inward.Reach.Joint.local_eq,he]
  rfl

theorem gap_actual (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    difference classical θ (refcut θ) 0 k = edgeGap boundaryActual θ k := by
  have hz : moved θ (refcut θ) 0 = refcut θ := by funext j; simp [moved]
  simp only [difference,hz,boundary_cost ht]
  rw [edgeGap,Inward.Reach.Joint.cuts_eq]

theorem boundary_cap (ht : |θ-phase| ≤ 0.004) (i : Cell)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |boundaryActual θ i x| ≤ 9700 ∧ |boundaryMesh θ i x| ≤ 10000 := by
  have hm := (wide_near_node ht i he).1
  have hu := wide_cell_signal ht hm
  have hx := (wide_cell_radius ht hm).le
  exact ⟨real_row_range (wide_fitted_range ht) hu hx false,
    (short_range (measurable_grid θ) (wide_grid_fit_range ht) hu hx false).le.trans (by norm_num)⟩

theorem square_gap_error (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    |sourcePdf (phaseCut θ (free k))*edgeGap boundaryMesh θ k^2-
      sourcePdf (phaseCut θ (free k))*edgeGap boundaryActual θ k^2| ≤ 2.27e-35 := by
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨h₁,h₂⟩ := boundary_cap ht _ hl
  obtain ⟨h₃,h₄⟩ := boundary_cap ht _ hr
  have hsum : |edgeGap boundaryMesh θ k + edgeGap boundaryActual θ k| ≤ 39400 :=
    (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₂ h₄))
      ((abs_sub _ _).trans (add_le_add h₁ h₃))).trans (by norm_num))
  have hd : sourcePdf x*|edgeGap boundaryMesh θ k-edgeGap boundaryActual θ k| ≤ 576/10^42 := by
    rw [abs_sub_comm,edgeGap,edgeGap,sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sourcePdf_pos x).le).trans ?_
    rw [mul_add]
    exact (add_le_add (wide_cut_row_error ht _ hl)
      (wide_cut_row_error ht _ hr)).trans (by norm_num)
  rw [←mul_sub,sq_sub_sq,mul_comm (edgeGap boundaryMesh θ k+edgeGap boundaryActual θ k),
    ←mul_assoc,abs_mul,abs_mul,abs_of_pos (sourcePdf_pos _)]
  exact (mul_le_mul hd hsum (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mesh_jump_error (ht : |θ-phase| ≤ 0.004) :
    |meshJump θ-jumpEnergy classical θ| < 2.5e-34 := by
  have he : jumpEnergy classical θ =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryActual θ k ^ 2 := by
    unfold jumpEnergy Weighted.normSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gap_actual ht,nodal,Inward.Reach.Joint.cuts_eq,Inward.Reach.density_same]
  rw [he,meshJump,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  exact (Finset.sum_le_sum (fun k _ => square_gap_error ht k)).trans_lt (by norm_num)

theorem mesh_jump_transfer
    (h : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34) :
    ∀ j : ℕ, j ≤ 70 → jumpEnergy classical (phasePoint (node 70 j)) ≤ 1.5e-31 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (mesh_jump_error ht)).1,h j hj]

structure MeshRows : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33
  jumps : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |onCell classical i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12

theorem MeshRows.physical (h : MeshRows) : PhysicalNodes classical :=
  ⟨mesh_energy_transfer h.energy,mesh_jump_transfer h.jumps,h.strips⟩

theorem nominal_from_mesh (ha : PhaseApproximations classical) (h : MeshRows)
    (ht : |θ-phase| ≤ 0.002) : NominalTests classical θ :=
  nominal_from_nodes ha h.physical ht (full_cell_error classical (ht.trans (by norm_num)))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false


end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP52Strip -/
@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {m : ℕ} {x l r : ℝ}

theorem crossing {B : Fin (m+1) → ℝ} (hl : B 0 < x) (hr : x ≤ B (Fin.last m)) :
    ∃ i : Fin m, x ∈ Icc (B i.castSucc) (B i.succ) := by
  by_contra hn
  have h (i : Fin (m+1)) : B i < x := by
    induction i using Fin.induction with
    | zero => exact hl
    | succ i ih =>
      apply lt_of_not_ge
      intro hi
      exact hn ⟨i,ih.le,hi⟩
  exact not_le_of_gt (h _) hr

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
end
end
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}

open Phase.Ellipse.Motion

theorem real_slope (k : ℕ) (p : Outer.Polynomial) (x z : ℝ) :
    slope x k p z = (total (productValue (valuesAt x) (tangent z 1)) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [slope,total]
  | cons l p ih =>
    rw [slope,total,productValue,real_derivative,phase_on_real,ih,cut_value,cutPos]
    push_cast
    rfl

theorem spatial_bound (hs : strip p x) (hz : |z| ≤ 1.25) :
    |spatial p x z| < 0.25 := by
  have hh := hs z hz
  rw [(path_deriv _ _ _ _).deriv,real_slope,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem spatial_lip (hs : strip p x) (hz : |z| ≤ 1.25) (hw : |w| ≤ 1.25) :
    |Outer.trial p x z-Outer.trial p x w| ≤ 0.25*|z-w| := by
  have hd (t : ℝ) : HasDerivAt (Outer.trial p x) (spatial p x t) t := trial_derivative 0 p x t
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hd t).differentiableAt)
    (C:=0.25) (fun t ht => by
      rw [(hd t).deriv,Real.norm_eq_abs]
      exact (spatial_bound hs (abs_le.mpr ht)).le)
    (convex_Icc (-1.25:ℝ) 1.25) (abs_le.mp hw) (abs_le.mp hz)
  simpa only [Real.norm_eq_abs] using hh

theorem spot (hz : |z| ≤ 1.15) : ∃ j, |z-ruleNode j| < 0.152 := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hz
  obtain ⟨h₂,h₃⟩ := extreme_nodes
  by_cases h : ruleNode 0 < z
  · by_cases h' : z ≤ ruleNode 47
    · obtain ⟨j,ha,hb⟩ := Outer.Debit.Moving.Matrix.Translate.crossing
        (B:=fun i : Fin (47+1) => ruleNode i) h h'
      exact ⟨j.castSucc,by rw [abs_of_nonneg (sub_nonneg.mpr ha)]
                           linarith only [hb,(rule_steps j).2]⟩
    exact ⟨47,abs_lt.mpr ⟨by linarith only [h'],by linarith only [h₁,h₃]⟩⟩
  exact ⟨0,abs_lt.mpr ⟨by linarith only [h₂,h₀],by linarith only [h]⟩⟩

theorem nearby (hg : EncoderFacts n x d χ₀ c e p) (hz : |z| ≤ 1.15) :
    ∃ j, |Outer.trial p x z-Outer.trial p x (ruleNode j)| < 0.038 := by
  obtain ⟨j,hj⟩ := spot hz
  exact ⟨j,(spatial_lip hg.spatial (hz.trans (by norm_num))
    ((nodes j).2.le.trans (by norm_num))).trans_lt (by linarith only [hj])⟩

theorem raw_local : controls 4495 455 (fun _ => 10) offsetLocal
    Outer.Local13.cuts Outer.Local13.cells = true := by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Tables
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w z y : ℝ}

theorem local_center_bound (hx : |x| ≤ 1.05) (i : Cell) (hz : |z| ≤ 1) :
    |Outer.trial (Local13.cells i) x z-0.004*x| ≤ 44.95 := by
  have hh := all_control hx local13 (real_local hx) (by decide +kernel) raw_local i
  rw [offsetLocal,Bernstein.Tables.offset_value] at hh
  have he : Outer.ordinate 0+x*Outer.ordinate 3200000000000000000 = 0.004*x := by
    norm_num [Outer.ordinate,Outer.scale];ring
  rw [he] at hh
  exact (hh.signal z hz).le.trans (by norm_num)

theorem extended_node_near (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |z| ≤ 1.15) :
    |cellSeries θ i z| ≤ 45 ∧ ∃ j, |cellSeries θ i z-nodeSignal θ i j| ≤ 0.038 := by
  have hx : |argument θ| ≤ 1 := wide_phase_bound ht
  have hx' : |argument θ| ≤ 1.05 := hx.trans (by norm_num)
  obtain ⟨j,hj⟩ := nearby (fixed_local hx' i).facts hz
  have hd : |cellSeries θ i z-nodeSignal θ i j| ≤ 0.038 := by
    rw [nodeSignal,nodePoint,wide_from_cell ht,←Inward.Reach.Joint.trial_eq,←Inward.Reach.Joint.trial_eq]
    exact hj.le
  refine ⟨?_,j,hd⟩
  have hc := local_center_bound hx' i (nodes_checked j).2.le
  rw [Inward.Reach.Joint.trial_eq] at hc
  have hw : |0.004*argument θ| ≤ 0.004 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
    exact mul_le_of_le_one_right (by norm_num) hx
  have hb := (abs_sub_abs_le_abs_sub _ _).trans hc
  rw [nodeSignal,nodePoint,wide_from_cell ht] at hd
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd,hb,hw]

theorem weight_floor (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    9e-26 ≤ nodeWeight θ i j := by
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu : (0.39:ℝ) ≤ unitFactor := (by norm_num : (0.39:ℝ) ≤ 0.3989422804014326).trans normal_hull.1.le
  have he : Real.exp 50 ≤ (2.72:ℝ)^50 := by
    rw [show (50:ℝ)=(50:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have hh : 1/(2.72:ℝ)^50 ≤ V13.FixedPath.sourceShape (nodePoint θ i j) := by
    rw [V13.FixedPath.sourceShape,Real.exp_neg,←one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr ?_).trans he)
    nlinarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have h := mul_le_mul (wide_grid_weight ht i j).le (mul_le_mul
    (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 5)) hh (by positivity) (by positivity))
      (by positivity) (le_trans (by norm_num) (wide_grid_weight ht i j).le)
  exact (le_trans (by norm_num) h)

theorem ratio_60 (hu : |u| ≤ 45) (hw : |w| ≤ 45) (huw : |u-w| ≤ 0.038) (hy : |y| ≤ 60) :
    V13.Flow.gauss (y-u) ≤ 60*V13.Flow.gauss (y-w) := by
  have h : |2*y-u-w| ≤ 210 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hw).1,
      (abs_le.mp hw).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hh : |(u-w)*(2*y-u-w)| ≤ 0.038*210 := by
    rw [abs_mul];exact mul_le_mul huw h (abs_nonneg _) (by norm_num)
  have he : Real.exp 4 ≤ 60 := by
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have ha : -((y-u)^2/2) ≤ 4 + -((y-w)^2/2) := by linarith only [(abs_le.mp hh).2]
  rw [V13.Flow.gauss,V13.Flow.gauss,mul_left_comm (60:ℝ)]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ha).trans ?_) norm_pos.le
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

theorem near_gap (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48)
    (hu : |u| ≤ 45) (huw : |u-nodeSignal θ i j| ≤ 0.038) (hy : |y| ≤ 60) :
    nodeWeight θ i j * |factorGap true θ u y| ≤ 60*(10^4*(6/10^47)) := by
  have h := ratio_60 hu (wide_grid_amplitude ht i j).le huw hy
  have hn := (wide_small_weight ht i j).1.le
  have hd : nodeWeight θ i j*V13.Flow.gauss (y-u) ≤ 60*gridDensity θ y := by
    refine (mul_le_mul_of_nonneg_left h hn).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wide_retain_one ht y i j) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (wide_part_gap ht hu hy true) hn
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  simp only [if_true]
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 10^4*|gridFit θ y-fitted0 θ y|)).trans ?_
  rw [mul_assoc,mul_left_comm (gridDensity θ y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wide_refit_bound ht y).le
    (by norm_num)) (by norm_num)

def stripMesh (θ : ℝ) (i : Cell) (z : ℝ) :=
  shortRow true (gridFit θ) (pointW (phaseCut θ) i z) (cellSeries θ i z)

theorem strip_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |z| ≤ 1.15) :
    |rowG (fitted0 θ) θ i z - stripMesh θ i z| ≤ 5e-14 := by
  obtain ⟨hu,j,hj⟩ := extended_node_near ht i hz
  obtain ⟨hm,h₁⟩ := wide_small_weight ht i j
  have he := wide_combined_error ht hu hm h₁ true (pointW (phaseCut θ) i z)
    (fun _ => near_gap ht i j hu hj)
  refine le_of_mul_le_mul_left (he.trans ?_) hm
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (weight_floor ht i j)
    (by norm_num : (0:ℝ) ≤ 5e-14))

theorem sample_strip_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (z : ℝ) :
    |onCell classical i θ z - stripMesh θ i (1.15*Real.cos z)| ≤ 5e-14 := by
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i (1.15*Real.cos z) := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    ring
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht]
  apply strip_error ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

structure MeshSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33
  jumps : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |stripMesh (phasePoint (node 70 j)) i (1.15*Real.cos (node 24 k))| ≤ 1.15e-12

theorem MeshSamples.rows (h : MeshSamples) : MeshRows := by
  refine ⟨h.energy,h.jumps,?_⟩
  intro i k hk j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans (sample_strip_error ht i (node 24 k)),
    h.strips i k hk j hj]

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
end
