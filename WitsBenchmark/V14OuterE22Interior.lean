/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterE22Floor_M
public import Wits.BoxConclusions

public import WitsBenchmark.V14OuterTangent

public import WitsBenchmark.V14OuterE22Region
public import WitsBenchmark.V13ActTriangle_T_M

/- Source module: V14OuterE22Matrix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Lift13
open Central Parameters Rows Rows.Thirteen Local13

def weight : Fin 11 → ℤ := ![16,12,8,6,5,4,4,4,5,6,8]
def rowCount (i : Cell) := ∑ j, Lift.matrix i j * weight j
def colCount (j : Fin 11) := ∑ i, (upper i:ℤ) * rowCount i * Lift.matrix i j
theorem check_weights : ∀ j, 0 < weight j ∧ ∀ i, 0 < Lift.matrix i j := by decide +kernel
theorem check_price : ∀ j, 100*colCount j ≤ 784*floorD j*(2:ℤ)^210*weight j := by decide +kernel

def entry (i : Cell) (j : Fin 11) : ℝ :=
  (rowCount i:ℝ)*(Lift.matrix i j:ℝ)/((2:ℝ)^210*(weight j:ℝ))

theorem pos_weight (j : Fin 11) : 0 < (weight j:ℝ) := by exact_mod_cast (check_weights j).1
theorem pos_matrix (i : Cell) (j : Fin 11) : 0 < (Lift.matrix i j:ℝ) := by
  exact_mod_cast (check_weights j).2 i
theorem row_sum (i : Cell) :
    (rowCount i:ℝ) = ∑ j, (Lift.matrix i j:ℝ) * (weight j:ℝ) := by
  unfold rowCount
  push_cast
  rfl

theorem pos_row (i : Cell) : 0 < (rowCount i:ℝ) := by
  rw [row_sum]
  exact Finset.sum_pos (fun j _ => mul_pos (pos_matrix i j) (pos_weight j)) Finset.univ_nonempty

theorem pos_entry (i : Cell) (j : Fin 11) : 0 < entry i j :=
  div_pos (mul_pos (pos_row i) (pos_matrix i j)) (mul_pos (by positivity) (pos_weight j))

theorem weighted_square (v : Fin 11 → ℝ) (i : Cell) :
    (Lift.shift v i)^2 ≤ ∑ j, entry i j * (v j)^2 := by
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun j => (Lift.matrix i j:ℝ)*v j) (g:=fun j => (Lift.matrix i j:ℝ)*(weight j:ℝ))
    (fun j _ => mul_pos (pos_matrix i j) (pos_weight j))
  rw [←row_sum,div_le_iff₀ (pos_row i)] at hc
  rw [Lift.shift,←Finset.sum_div,div_pow,←pow_mul,show (105:ℕ)*2 = 210 from rfl]
  apply le_trans (div_le_div_of_nonneg_right hc (by positivity))
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  apply le_of_eq
  have hm := pos_matrix i j
  have hw := pos_weight j
  unfold entry
  field_simp

theorem column (j : Fin 11) : (∑ i, (upper i:ℝ) * entry i j) ≤ 2.8^2*(floorD j:ℝ) := by
  have hh : 100*(colCount j:ℝ) ≤ 784*(floorD j:ℝ)*(2:ℝ)^210*(weight j:ℝ) := by
    exact_mod_cast check_price j
  have hw := pos_weight j
  refine le_trans (b:=(colCount j:ℝ)/((2:ℝ)^210*(weight j:ℝ))) ?_ ?_
  · rw [colCount,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    unfold entry
    push_cast
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]
end Debit.Lift13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Lift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Lift13
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

theorem price_column (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c)
    (j : Fin 11) :
    (∑ i, weights (laws p c) i * entry i j) ≤ 2.8^2*dens p (refcut θ (free j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priced hp hθ j) (by norm_num))
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (column j) (massUnit_pos p).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (weights_bounds hp hc i).2 (pos_entry i j).le

theorem full_bound (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c) (v : Fin 11 → ℝ) :
    (∑ i, weights (laws p c) i * (Lift.shift v i)^2) ≤
      2.8^2*∑ j, dens p (refcut θ (free j)) * (v j)^2 := by
  refine le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (weighted_square v i) (show 0 ≤ weights (laws p c) i from
      measureReal_nonneg))) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp only [←mul_assoc,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (price_column hp hθ hc j) (sq_nonneg _)

theorem squared (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    (V p θ c)^2 = ∑ j, dens p (refcut θ (free j)) * (diffcut c θ j)^2 := by
  have ht (q : Bool) : 0 ≤ (∑ i : Fin 11, if extreme i = q then
      dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [V,Real.sq_sqrt (by positivity),part,part,Real.sq_sqrt (ht false),
    Real.sq_sqrt (ht true),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hh : extreme j <;> simp

theorem exact_lift (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c) :
    (∑ i, weights (laws p c) i * (shift c (refcut θ) i)^2) ≤ (2.8*V p θ c)^2 := by
  rw [mul_pow,squared]
  exact full_bound hp hθ hc (diffcut c θ)
end Debit.Lift13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Continued -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ x : ℝ} {c : Cut → ℝ}

def correction (θ : ℝ) (c : Cut → ℝ) (x : ℝ) :=
  ∑ i : Cell, (Ioc (c i.castSucc) (c i.succ)).indicator (fun _ => shift c (refcut θ) i) x

def continued (θ : ℝ) (c : Cut → ℝ) (x : ℝ) :=
  anchorSignal θ c x - correction θ c x

theorem correction_eq (hc : Cuts c) {i : Cell} (hx : x ∈ Ioc (c i.castSucc) (c i.succ))
    (θ : ℝ) : correction θ c x = shift c (refcut θ) i := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hc j]
  unfold correction
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : c j.succ ≤ c i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hx.1 (h.2.trans he)
  have he : c i.succ ≤ c j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
  exact not_le_of_gt h.1 (hx.2.trans he)

theorem continued_eq (hc : Cuts c) {i : Cell} (hx : x ∈ Ioc (c i.castSucc) (c i.succ))
    (θ : ℝ) : continued θ c x = localPoly cells (argument θ) (refcut θ) i x := by
  rw [continued,anchorSignal,piecewise_eq hc hx,correction_eq hc hx,add_sub_cancel_right]

theorem correction_lp (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : ℝ) (c : Cut → ℝ) :
    MemLp (correction θ c) 2 μ := by
  unfold correction
  apply memLp_finsetSum
  intro i _
  exact MemLp.indicator (measurableSet_Ioc).nullMeasurableSet (memLp_const _)

theorem lift_cost (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ)) :
    (∫ x in Icc (-49.4) 49.4, (correction θ c x)^2 ∂p.source) ≤ (2.8*V p θ c)^2 := by
  have hd : Cuts c := (family (small_argument hθ)).cuts c hc
  have he : p.source.restrict (Icc (-49.4) 49.4) = ∑ i, laws p c i :=
    split_closed p (n:=13) c (fun i => by linarith only [cell_length hd i]) hc.1 hc.2.1
  rw [he,integral_finsetSum_measure (fun i _ => (correction_lp (laws p c i) θ c).integrable_sq)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (Lift13.exact_lift hp hθ hd)
  intro i _
  rw [weights,←smul_eq_mul,←setIntegral_const,Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [cell_ae p (c i.castSucc) (c i.succ)] with y hy
  rw [correction_eq hd (i:=i) (Ioo_subset_Ioc_self hy)]
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Interior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ x : ℝ} {c : Cut → ℝ} {T h : ℝ → ℝ}

theorem anchor_distance (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    MemLp (fun x => anchorSignal θ c x-continued θ c x) 2 p.source := by
  simp only [continued,sub_sub_cancel]
  exact correction_lp p.source θ c

theorem lift_distance (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) T h) :
    norm p 49.4 (continued θ c) T ≤ |norm p 49.4 (anchorSignal θ c) T|+2.8*V p θ c := by
  have hi := (signal_moment p.source_moment.1.integrableOn ht).1
  have hh := (memLp_two_iff_integrable_sq ht.sig.aestronglyMeasurable).mpr hi
  have hl := Tail.rms_triangle (μ:=p.source.restrict (Icc (-49.4) 49.4))
    (f:=T) (g:=anchorSignal θ c) (h:=continued θ c) (hh.sub ((anchor_lp p θ c).restrict _))
    ((anchor_distance p θ c).restrict _)
  refine hl.trans (add_le_add (le_abs_self _) ?_)
  simp only [continued,sub_sub_cancel]
  exact Real.sqrt_le_iff.mpr ⟨by unfold V;positivity,lift_cost hp hθ hc⟩

def innerError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt (∫ x in Ioc (c 1) (c 12), (T x - continued θ c x)^2 ∂p.source)

theorem interior_transfer (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T 48.5) h) :
    innerError p T θ c ≤ |rowError p T θ c 48.5|+2.8*V p θ c := by
  have hi := (signal_moment p.source_moment.1.integrableOn ht).1
  have hh := (memLp_two_iff_integrable_sq ht.sig.aestronglyMeasurable).mpr hi
  have hc' : MemLp (continued θ c) 2 p.source :=
    (anchor_lp p θ c).sub (correction_lp _ θ c)
  have he : IntegrableOn (fun x => (stopped T 48.5 x - continued θ c x)^2)
      (Icc (-49.4) 49.4) p.source := (hh.sub (hc'.restrict _)).integrable_sq
  have hd := final_coordinates ((family (small_argument hθ)).cuts c hc)
  have hs : Ioc (c 1) (c 12) ⊆ Icc (-49.4) 49.4 := fun x hx =>
    ⟨by linarith only [hd.1.2,hx.1],by linarith only [hd.2.2,hx.2]⟩
  refine le_trans ?_ (lift_distance hp hθ hc ht)
  apply Real.sqrt_le_sqrt
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set he (.of_forall fun _ =>
    sq_nonneg _) (Eventually.of_forall hs))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (T x-continued θ c x)^2 = (stopped T 48.5 x-continued θ c x)^2
  rw [stop_kept _ ⟨by linarith only [hd.1.2,hx.1],by linarith only [hd.2.2,hx.2]⟩]
end Debit

end Wits.Gaussian.V14.Outer
end
end
