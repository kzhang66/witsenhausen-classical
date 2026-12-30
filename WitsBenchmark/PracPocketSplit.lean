/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol
public import Wits.Benchmark
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior





/- Source module: PracPocketQuantiles -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

theorem at30000 : 0.38208 ≤ TableBound.Q 0.3 := by
  have ht : 382080000000000 ≤ lowerQ 30000 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (Q_box _).1
  rw [show val 30000=0.3 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at130000 : TableBound.Q 1.3 ≤ 0.09681 := by
  have ht : upperQ 130000 ≤ 96810000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 130000=1.3 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at123000 : TableBound.Q 1.23 ≤ 0.10935 := by
  have ht : upperQ 123000 ≤ 109350000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 123000=1.23 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at178000 : 0.03753 ≤ TableBound.Q 1.78 := by
  have ht : 37530000000000 ≤ lowerQ 178000 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (Q_box _).1
  rw [show val 178000=1.78 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at271000 : TableBound.Q 2.71 ≤ 0.00337 := by
  have ht : upperQ 271000 ≤ 3370000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 271000=2.71 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketSplit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {E : Set ℝ}
def group (p : Parameters) (T : ℝ → ℝ) (E : Set ℝ) :=
  (ProbabilityTheory.cond p.source E).map T

theorem regroup (hp : p.source E ≠ 0) (T : ℝ → ℝ) (ht : Measurable T) :
    ENNReal.ofReal (p.source.real E) • group p T E = (p.source.restrict E).map T := by
  change ENNReal.ofReal (p.source E).toReal • group p T E = _
  rw [group,ProbabilityTheory.cond,Measure.map_smul _ ht.aemeasurable,smul_smul,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.mul_inv_cancel hp (measure_ne_top _ _),one_smul]

theorem grp_prob (hp : p.source E ≠ 0) (ht : Measurable T) :
    IsProbabilityMeasure (group p T E) := by
  letI := cond_isProbabilityMeasure hp
  exact (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance

theorem open_mass (p : Parameters) (hx : l < r) : p.source (Ioo l r) ≠ 0 := by
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at h'
  exact (not_le.mpr (sub_pos.mpr hx)) h'

theorem plus_mass (p : Parameters) (r : ℝ) : p.source (Ioi r) ≠ 0 := by
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem minus_mass (p : Parameters) (l : ℝ) : p.source (Iio l) ≠ 0 := by
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem regroup_all (p : Parameters) (ht : Measurable T) (hlr : l < r)
    (hw : 0.034 ≤ p.source.real (Ioo l r)) :
    Mix (p.source.map T) (group p T (Ioo l r)) (group p T (Ioi r)) (group p T (Iio l))
      (p.source.real (Ioo l r)) (p.source.real (Ioi r)) (p.source.real (Iio l)) := by
  refine ⟨hw,measureReal_nonneg,measureReal_nonneg,?_⟩
  have hd : Disjoint (Ioc l r) (Ioi r) := disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
  have hs : Ioc l r ∪ Ioi r = Ioi l := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      exact hlr.trans h
    intro h
    exact (le_or_gt x r).imp (fun hh => ⟨h,hh⟩) id
  rw [regroup (open_mass p hlr) _ ht,regroup (plus_mass p _) _ ht,regroup (minus_mass p _) _ ht,
    ← Measure.map_add _ _ ht,← Measure.map_add _ _ ht,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_congr_set Iio_ae_eq_Iic,
    ← Measure.restrict_union hd measurableSet_Ioi,hs,← compl_Ioi,
    Measure.restrict_add_restrict_compl measurableSet_Ioi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end
