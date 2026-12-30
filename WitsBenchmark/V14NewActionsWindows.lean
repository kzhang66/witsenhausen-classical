/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Wits.Benchmark
public import Wits.Compactness
public import Wits.I94
public import Wits.Packets
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeSplitTotals
public import WitsBenchmark.V14BridgePhaseDrift
public import Wits.I94






public import WitsBenchmark.V14NewGramSums
public import WitsBenchmark.V14BridgeStaticData

/- Source module: V14BridgePhaseRadius -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
variable {θ : ℝ} {v : Fin 14 → ℝ} {V W : ℝ} {x : ℝ}

def offset (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 12) :=
  displaced θ v (rank k) - center k

def Vcost (θ : ℝ) (v : Fin 14 → ℝ) := Real.sqrt (∑ k : Fin 12,
  dens classical (phaseCut θ (rank k))*(v (rank k))^2)

theorem budget (i : Fin 6) :
    0 < 0.999 * lowD i ∧ driftCap i < 1e-8 ∧ driftCap i ≤ width i ∧
    (2.344e-12:ℝ)^2 ≤ (0.999 * lowD i) * (width i - driftCap i)^2 := by
  fin_cases i <;> norm_num [lowD,driftCap,width,Matrix.cons_val]

theorem nearby_density {i : Fin 6} (hh : |x| ≤ cut i + 1e-8) :
    0.999 * lowD i ≤ dens classical x := by
  let y := cut i-width i
  have hy : 0 ≤ y := sub_nonneg.mpr (signs i).2.1.le
  have ha : |x| ≤ y + 0.00012 := by unfold y;linarith only [hh,(cut_range i).2.2]
  have hb : y ≤ 41 := by unfold y;linarith only [(cut_range i).2.1,(signs i).1]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  have he : 0.999 ≤ Real.exp ((y^2-x^2)/50) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [show (y+0.00012)^2 = y^2+0.00024*y+0.0000000144 by ring] at hs
    have ht : 0.00024*y+0.0000000144 ≤ (0.05:ℝ) :=
      (add_le_add_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00024))
        (0.0000000144:ℝ)).trans (by norm_num)
    rw [add_assoc] at hs
    have hh' := hs.trans (add_le_add_right ht (y^2))
    rw [← sub_le_iff_le_add,le_div_iff₀ (by norm_num : (0:ℝ) < 50),le_sub_iff_add_le]
    linarith only [hh']
  have hi : dens classical x = Real.exp ((y^2-x^2)/50)*dens classical y := by
    rw [density_identity,density_identity,show classical.σ = 5 by rfl,mul_left_comm,←Real.exp_add]
    congr 2
    ring
  rw [hi]
  exact mul_le_mul he (density_checks i).1
    (by have := (budget i).1;linarith) (Real.exp_pos _).le

theorem lower_at_cut (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    0.999 * lowD (level k) ≤ dens classical (phaseCut θ (rank k)) := by
  apply nearby_density
  have h := total_drift ht k
  have hb := abs_sub_abs_le_abs_sub (phaseCut θ (rank k)) (center k)
  have hc : |center k| = cut (level k) := by
    have hp := lt_trans (show (0:ℝ)<3 by norm_num) (cut_range (level k)).1
    rw [Strips.center]; split <;> simp [abs_of_pos hp]
  linarith only [h,hb,hc,(budget (level k)).2.1]

theorem one_cut (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 12) :
    dens classical (phaseCut θ (rank k))*(v (rank k))^2 ≤ Vcost θ v ^ 2 := by
  unfold Vcost
  rw [Real.sq_sqrt]
  · exact Finset.single_le_sum (f:=fun i => dens classical (phaseCut θ (rank i))*(v (rank i))^2)
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) (Finset.mem_univ k)
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
theorem narrow_for_phase (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) : narrow (offset θ v) := by
  intro k
  obtain ⟨hl,_,hn,hw⟩ := budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut ht k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 := by
    unfold Fine.size at hs
    exact (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (width (level k)-driftCap (level k))^2) (sub_nonneg.mpr hn)
  rw [offset,displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [total_drift ht k,h₄])

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeRadius45 -/
@[expose] public section

open MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Reference
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
private theorem radius0 : size pc0.2.2 ≤ 45 := by norm_num [pc0,size,abs_div]
private theorem radius1 : size pc1.2.2 ≤ 45 := by norm_num [pc1,size,abs_div]
private theorem radius2 : size pc2.2.2 ≤ 45 := by norm_num [pc2,size,abs_div]
private theorem radius3 : size pc3.2.2 ≤ 45 := by norm_num [pc3,size,abs_div]
private theorem radius4 : size pc4.2.2 ≤ 45 := by norm_num [pc4,size,abs_div]
private theorem radius5 : size pc5.2.2 ≤ 45 := by norm_num [pc5,size,abs_div]
private theorem radius6 : size pc6.2.2 ≤ 45 := by norm_num [pc6,size,abs_div]

theorem reference45 {x : ℝ} (hx : |x| ≤ 49.4) : |I94 x| ≤ 45 := by
  have H : |choose tail pieces (|x|)| ≤ 45 := by
    have hh : |x| < pc6.2.1 := hx.trans_lt (by norm_num [pc6])
    simp only [pieces,choose,if_pos hh]
    split
    · exact (cheb_abs _ _ _).trans radius0
    split
    · exact (cheb_abs _ _ _).trans radius1
    split
    · exact (cheb_abs _ _ _).trans radius2
    split
    · exact (cheb_abs _ _ _).trans radius3
    split
    · exact (cheb_abs _ _ _).trans radius4
    split
    · exact (cheb_abs _ _ _).trans radius5
    exact (cheb_abs _ _ _).trans radius6
  unfold I94 Reference.odd
  split
  · norm_num
  split
  next h => rwa [abs_of_pos h] at H
  next h => rw [abs_neg]; rwa [abs_of_nonpos (le_of_not_gt h)] at H

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeSixChebTrace -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

def sameCuts (x y : ℝ) := ∀ i : Fin 6, x < cut i ↔ y < cut i

theorem branch_pair (hx : x ∈ Icc (0:ℝ) 49.4) (hy : y ∈ Icc (0:ℝ) 49.4)
    (h : sameCuts x y) :
    |choose tail pieces x| ≤ 46 ∧ |choose tail pieces x - choose tail pieces y| ≤ 0.04*|x-y| := by
  have finish (c : Piece) (hs : safePiece c) (h₁ : x ∈ Icc c.1 c.2.1)
      (h₂ : y ∈ Icc c.1 c.2.1) :
      |branch c x| ≤ 46 ∧ |branch c x - branch c y| ≤ 0.04*|x-y| :=
    ⟨(cheb_abs _ _ _).trans hs.2.1,branch_change hs h₁ h₂⟩
  have ax₀ : pc0.1 ≤ x := by rw [show pc0.1 = 0 by norm_num [pc0]]; exact hx.1
  have ay₀ : pc0.1 ≤ y := by rw [show pc0.1 = 0 by norm_num [pc0]]; exact hy.1
  simp only [pieces,choose]
  have e0 : x < pc0.2.1 ↔ y < pc0.2.1 := h 0
  by_cases h0 : x < pc0.2.1
  · rw [if_pos h0,if_pos (e0.mp h0)]
    exact finish _ safe0 ⟨ax₀,h0.le⟩ ⟨ay₀,(e0.mp h0).le⟩
  rw [if_neg h0,if_neg (mt e0.mpr h0)]
  have ax₁ : pc1.1 ≤ x := le_of_not_gt h0
  have ay₁ : pc1.1 ≤ y := le_of_not_gt (mt e0.mpr h0)
  have e1 : x < pc1.2.1 ↔ y < pc1.2.1 := h 1
  by_cases h1 : x < pc1.2.1
  · rw [if_pos h1,if_pos (e1.mp h1)]
    exact finish _ safe1 ⟨ax₁,h1.le⟩ ⟨ay₁,(e1.mp h1).le⟩
  rw [if_neg h1,if_neg (mt e1.mpr h1)]
  have ax₂ : pc2.1 ≤ x := le_of_not_gt h1
  have ay₂ : pc2.1 ≤ y := le_of_not_gt (mt e1.mpr h1)
  have e2 : x < pc2.2.1 ↔ y < pc2.2.1 := h 2
  by_cases h2 : x < pc2.2.1
  · rw [if_pos h2,if_pos (e2.mp h2)]
    exact finish _ safe2 ⟨ax₂,h2.le⟩ ⟨ay₂,(e2.mp h2).le⟩
  rw [if_neg h2,if_neg (mt e2.mpr h2)]
  have ax₃ : pc3.1 ≤ x := le_of_not_gt h2
  have ay₃ : pc3.1 ≤ y := le_of_not_gt (mt e2.mpr h2)
  have e3 : x < pc3.2.1 ↔ y < pc3.2.1 := h 3
  by_cases h3 : x < pc3.2.1
  · rw [if_pos h3,if_pos (e3.mp h3)]
    exact finish _ safe3 ⟨ax₃,h3.le⟩ ⟨ay₃,(e3.mp h3).le⟩
  rw [if_neg h3,if_neg (mt e3.mpr h3)]
  have ax₄ : pc4.1 ≤ x := le_of_not_gt h3
  have ay₄ : pc4.1 ≤ y := le_of_not_gt (mt e3.mpr h3)
  have e4 : x < pc4.2.1 ↔ y < pc4.2.1 := h 4
  by_cases h4 : x < pc4.2.1
  · rw [if_pos h4,if_pos (e4.mp h4)]
    exact finish _ safe4 ⟨ax₄,h4.le⟩ ⟨ay₄,(e4.mp h4).le⟩
  rw [if_neg h4,if_neg (mt e4.mpr h4)]
  have ax₅ : pc5.1 ≤ x := le_of_not_gt h4
  have ay₅ : pc5.1 ≤ y := le_of_not_gt (mt e4.mpr h4)
  have e5 : x < pc5.2.1 ↔ y < pc5.2.1 := h 5
  by_cases h5 : x < pc5.2.1
  · rw [if_pos h5,if_pos (e5.mp h5)]
    exact finish _ safe5 ⟨ax₅,h5.le⟩ ⟨ay₅,(e5.mp h5).le⟩
  rw [if_neg h5,if_neg (mt e5.mpr h5)]
  have ax₆ : pc6.1 ≤ x := le_of_not_gt h5
  have ay₆ : pc6.1 ≤ y := le_of_not_gt (mt e5.mpr h5)
  have hg : 49.4 < pc6.2.1 := by norm_num [pc6]
  rw [if_pos (hx.2.trans_lt hg),if_pos (hy.2.trans_lt hg)]
  exact finish _ safe6 ⟨ax₆,hx.2.trans hg.le⟩ ⟨ay₆,hy.2.trans hg.le⟩

theorem reference_inside (hx : x ∈ mid) : |I94 x| ≤ 46 := by
  have hh : |x| ≤ 49.4 := le_of_not_gt hx
  have H : |choose tail pieces (|x|)| ≤ 46 :=
    (branch_pair ⟨abs_nonneg _,hh⟩ ⟨abs_nonneg _,hh⟩ (fun _ => Iff.rfl)).1
  unfold I94 Reference.odd
  split
  · norm_num
  split
  next h => rwa [abs_of_pos h] at H
  next h => rw [abs_neg]; rwa [abs_of_nonpos (le_of_not_gt h)] at H

theorem reference_change (hx : x ∈ mid) (hy : y ∈ mid)
    (hb : x = y ∨ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))
    (h : sameCuts |x| |y|) : |I94 x - I94 y| ≤ 0.04*|x-y| := by
  have H := (branch_pair ⟨abs_nonneg x,le_of_not_gt hx⟩
    ⟨abs_nonneg y,le_of_not_gt hy⟩ h).2
  rcases hb with hxy|⟨u,v⟩|⟨u,v⟩
  · simp [hxy]
  · rw [abs_of_pos u,abs_of_pos v] at H
    simpa only [I94,Reference.odd,if_neg u.ne',if_neg v.ne',if_pos u,if_pos v] using H
  · rw [abs_of_neg u,abs_of_neg v,neg_sub_neg,abs_sub_comm y x] at H
    simp only [I94,Reference.odd,if_neg u.ne,if_neg v.ne,if_neg (not_lt.mpr u.le),if_neg (not_lt.mpr v.le),
      neg_sub_neg,abs_sub_comm (choose tail pieces (-y))]
    exact H

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixCutAlign -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Strips
variable {d : Fin 12 → ℝ} {k : Fin 12}

theorem same (hd : narrow d) (hx : x ∈ band d k) :
    |I94 x - I94 (x+d k)| ≤ 0.04 * |x-(x+d k)| := by
  obtain ⟨h₁,h₂,_,he⟩ := nearby hd hx
  obtain ⟨ha,⟨hb,hc⟩,hu⟩ := near k h₁
  obtain ⟨hf,⟨hg,hh⟩,hv⟩ := near k h₂
  refine reference_change hu hv ?_ ?_
  · rcases ha with ⟨hi,hx⟩|⟨hi,hx⟩ <;> rcases hf with ⟨hj,hy⟩|⟨hj,hy⟩
    · exact Or.inr (Or.inl ⟨hx,hy⟩)
    · simp [hi] at hj
    · simp [hi] at hj
    · exact Or.inr (Or.inr ⟨hx,hy⟩)
  intro i
  rcases cut_dist i (level k) with hi|hi|hi
  · rw [hi]
    rcases ha with ⟨h,hx'⟩|⟨h,hx'⟩
    · have hy := hf.resolve_right (fun t => by simp [h] at t)
      rw [abs_of_pos hx',abs_of_pos hy.2]
      simp only [center,h,if_true] at he
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact iff_of_true l r
      · exact iff_of_false (not_lt_of_ge l.le) (not_lt_of_ge r.le)
    · have hy := hf.resolve_left (fun t => by simp [h] at t)
      rw [abs_of_neg hx',abs_of_neg hy.2]
      simp only [center,h,Bool.false_eq_true,if_false] at he
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact iff_of_false (by linarith) (by linarith)
      · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

theorem meas_band (d : Fin 12 → ℝ) (i : Fin 12) : MeasurableSet (band d i) :=
  measurableSet_Ioo

theorem translate (hd : narrow d) (hx : x ∈ band d k) : align d x = x+d k := by
  unfold align
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k),indicator_of_mem hx]
  exact fun j _ hn => indicator_of_notMem (fun hj =>
    hn (separate j k x (nearby hd hj).1 (nearby hd hx).1)) _

theorem in_band (h : x ≠ align d x) : ∃ i, x ∈ band d i := by
  by_contra! hn
  apply h
  unfold align
  rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hn i) _,add_zero]

theorem covers (hd : narrow d) : Cover (align d) (patch d) := by
  refine ⟨measurable_id.add ?_,fun _ _ => meas_band _ _,?_,?_,?_,?_⟩
  · exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (meas_band d i))
  · intro s i
    rw [patch,band,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · intro s i
    rw [patch,band,Real.volume_real_Ioo]
    have h := hd (key s i)
    rw [level_key,abs_le] at h
    have hw := (signs i).1
    rw [max_le_iff,max_def,min_def]
    split <;> constructor <;> linarith [h.1,h.2]
  · intro s i x hx
    change x ∈ band d (key s i) at hx
    have h := hd (key s i)
    rw [level_key,abs_le] at h
    have e : |center (key s i)| = cut i := by
      rw [center,level_key]
      split <;> simp [abs_of_pos (lt_trans (signs i).1 (signs i).2.1)]
    have hh : |center (key s i)-x| ≤ width i := by
      rcases band_cases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [abs_le] <;>
        constructor <;> linarith [h.1,h.2]
    linarith only [hh,e,abs_sub_abs_le_abs_sub (center (key s i)) x]
  · intro x h
    obtain ⟨i,hx⟩ := in_band h
    refine ⟨side i,level i,by rwa [patch,key_round],?_⟩
    rw [translate hd hx,sub_add_cancel_left,abs_neg]
    exact hd i

theorem targets (hd : narrow d) : Translations (align d) zone d := by
  refine ⟨fun _ => measurableSet_Icc,separate,fun i => (hd i).trans (cut_range _).2.2,?_⟩
  filter_upwards with x _ hx
  obtain ⟨k,hk⟩ := in_band hx
  rw [translate hd hk]
  exact ⟨k,rfl,(nearby hd hk).2.1⟩

theorem to_clean (hd : narrow d) (hx : x ∈ mid) :
    align d x ∈ mid \ moved (align d) ∧
    |I94 x-I94 (align d x)| ≤ 0.04 * |x-align d x| := by
  by_cases he : x = align d x
  · rw [←he]
    exact ⟨⟨hx,not_not.mpr he⟩,by simp⟩
  obtain ⟨k,hk⟩ := in_band he
  rw [translate hd hk]
  obtain ⟨_,hy,hneg,_⟩ := nearby hd hk
  refine ⟨⟨(near k hy).2.2,?_⟩,same hd hk⟩
  intro hbad
  obtain ⟨j,hj⟩ := in_band hbad
  exact hneg ((separate j k _ (nearby hd hj).1 hy) ▸ hj)
end Strips

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixNoiseMotion -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {v w : ℝ}
def move (T : ℝ → ℝ) (u v z : ℝ) := classical.fit T (u+z)-classical.fit T (v+z)

theorem fit_slope (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hv : |v| ≤ 46) (z : ℝ)
    (hlt : v < u) :
    |move T u v z| ≤ (2258+24*z^2)*|u-v| := by
  have hd : Differentiable ℝ (classical.fit T) := by
    letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    exact fun x => (posterior_variance _ x).differentiableAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (classical.fit T) (add_lt_add_left hlt z)
    (fit_cont ht).continuousOn hd.differentiableOn
  rw [show u+z-(v+z) = u-v by ring,eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have hx' : |x| ≤ 46+|z| := abs_le.mpr
    ⟨by linarith [(abs_le.mp hv).1,neg_le_abs z,hx.1],by linarith [(abs_le.mp hu).2,le_abs_self z,hx.2]⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have h := posterior ht x
  unfold move
  rw [← he,abs_mul,abs_of_nonneg h.1]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [h.2.1,hh,sq_abs x,sq_abs z,sq_nonneg (|z|-2)]

theorem move_bound (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hv : |v| ≤ 46) :
    Bound noise (move T u v) (2400*|u-v|) := by
  have hm : Measurable (move T u v) := by
    have hh := (fit_cont ht).measurable
    unfold move;fun_prop
  have h (z) : |move T u v z| ≤ (2258+24*z^2)*|u-v| := by
    rcases lt_trichotomy v u with h|h|h
    · exact fit_slope ht hu hv z h
    · subst v;simp [move]
    have hh := fit_slope ht hv hu z h
    unfold move at *
    rwa [abs_sub_comm,abs_sub_comm u v]
  have i2 := (noise_int 2).const_mul (2*2258*24:ℝ)
  have i4 := (noise_int 4).const_mul (24^2:ℝ)
  have ii : Integrable (fun z => 2258^2+2*2258*24*z^2) noise := (integrable_const _).add i2
  let g := fun z : ℝ => 2258^2+2*2258*24*z^2+24^2*z^4
  have ig : Integrable g noise := ii.add i4
  have hg (z) : move T u v z ^ 2 ≤ g z * |u-v|^2 := by
    have hj := pow_le_pow_left₀ (abs_nonneg _) (h z) 2
    rw [sq_abs,mul_pow] at hj
    unfold g
    exact hj.trans (le_of_eq (by ring))
  have hi : Integrable (fun z => move T u v z ^ 2) noise := by
    apply (ig.mul_const (|u-v|^2)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hg z
  refine ⟨hm,hi,?_⟩
  apply (integral_mono hi (ig.mul_const (|u-v|^2)) hg).trans
  have h2 : (∫ z, z^2 ∂noise) = 1 := unit_second.2
  rw [integral_mul_const,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold g
  rw [integral_add ii i4,integral_add (integrable_const _) i2,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul,h2,noise_four]
  norm_num

theorem between_branches (ht : T ∈ classical.canonical) (hd : |u-v| ≤ 10)
    (hu : R (classical.fit T) u ≤ 1.5^2) (hv : R (classical.fit T) v ≤ 1.5^2) :
    Bound noise (move T u v) 13 := by
  let h := classical.fit T
  have hm : Measurable h := ht.1.recv
  have hi (x) : Integrable (fun z => (x-h (x+z))^2) noise :=
    R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8) (fun y => (posterior ht y).2.2.2) x
  have ha : Bound noise (fun z => h (u+z)-u) 1.5 := by
    refine ⟨by fun_prop,?_,?_⟩
    · simp_rw [sub_sq_comm _ u];exact hi u
    simp_rw [sub_sq_comm _ u];exact hu
  have hb : Bound noise (fun _ => u-v) 10 := by
    refine ⟨measurable_const,integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hc : Bound noise (fun z => v-h (v+z)) 1.5 := ⟨by fun_prop,hi v,hv⟩
  have he := (ha.add hb (by norm_num) (by norm_num)).add hc (by norm_num) (by norm_num)
  rw [show (fun z => h (u+z)-u+(u-v)+(v-h (v+z))) = move T u v by
    funext z;unfold move h;ring,show (1.5:ℝ)+10+1.5=13 by norm_num] at he
  exact he

theorem joined (ht : T ∈ classical.canonical) (hi : |w| ≤ 46) (hv : |v| ≤ 46)
    (hd : |u-v| ≤ 10) (hr : R (classical.fit T) u ≤ 1.5^2)
    (hr' : R (classical.fit T) v ≤ 1.5^2) :
    Bound noise (move T u w) (2400*|w-v|+13) := by
  have h := between_branches ht hd hr hr'
  by_cases he : v = w
  · subst v;simpa using h
  have ha := move_bound ht hv hi
  rw [abs_sub_comm] at ha
  have hh := ha.add h (by have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he));positivity)
    (by norm_num)
  rwa [show (fun z => move T v w z + move T u v z) = move T u w by
    funext z;unfold move;ring] at hh
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixActionConclusion -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ} {a b : ℝ}
def envelope (T Y : ℝ → ℝ) (a b x : ℝ) :=
  a*|aligned T Y x| + (moved Y).indicator (fun _ => b) x

theorem Center.envelope_bound (H : Center T Y D) (ht : T ∈ classical.canonical)
    (ha : 0 < a) (hb : 0 < b) :
    Bound classical.source (envelope T Y a b) (a*2.1e-9+b*1.261e-5) := by
  have hd := H.delta ht
  have h1 : Bound classical.source (fun x => a*|aligned T Y x|) (a*2.1e-9) := by
    refine ⟨measurable_const.mul hd.meas.abs,?_,?_⟩
    · simp_rw [mul_pow,sq_abs]
      exact hd.int.const_mul _
    simp_rw [mul_pow,sq_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd.sq (sq_nonneg _)
  have h2 : Bound classical.source ((moved Y).indicator (fun _ => b)) (b*1.261e-5) := by
    apply bound_mask measurable_const H.cover.moved_meas (integrable_const _)
    rw [setIntegral_const,smul_eq_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (H.cover.budgets.1.le.trans (by norm_num)) (sq_nonneg _)
  exact h1.add h2 (by positivity) (by positivity)

theorem masked_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {I : Set Ω} (hi : MeasurableSet I) (hb : Bound μ (I.indicator F) a) :
    (∫ x in I, F x ^ 2 ∂μ) ≤ a^2 := by
  rw [← integral_indicator hi,show I.indicator (fun x => (F x)^2) =
    (fun x => (I.indicator F x)^2) by funext x;by_cases h : x ∈ I <;> simp [h]]
  exact hb.sq

theorem Center.first (H : Center T Y D) (ht : T ∈ classical.canonical) :
    rms classical.source (firstError T) < 1.3e-4 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)
  have hb := H.envelope_bound ht (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 10)
  have hm : (∫ x in mid, (firstError T x)^2 ∂classical.source) ≤
      (1*2.1e-9+10*1.261e-5)^2 := by
    rw [← integral_indicator mid_meas]
    apply le_trans _ hb.sq
    apply integral_mono_ae (hk.indicator mid_meas) hb.int
    filter_upwards [H.ranges] with x hx
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold envelope aligned firstError
      rw [indicator_of_mem h,one_mul]
      by_cases hm : x ∈ moved Y
      · rw [indicator_of_mem hm]
        linarith only [((hx h).2.2 hm).1,abs_nonneg (I94 x-T (Y x))]
      have he : Y x = x := (not_ne_iff.mp hm).symm
      rw [indicator_of_notMem hm,add_zero,he]
    rw [indicator_of_notMem h]
    exact sq_nonneg _
  have he := masked_integral outside_meas (first_tail ht)
  unfold rms
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.3e-4)).mpr
  rw [← integral_add_compl outside_meas hk]
  exact (add_le_add he hm).trans_lt (by norm_num)

theorem Center.row_bound (H : Center T Y D) (ht : T ∈ classical.canonical) :
    ∀ᵐ x ∂classical.source, x ∈ mid →
    (∫ z, compare T (classical.fit T) (x,z)^2 ∂noise) ≤ (envelope T Y 2400 13 x)^2 := by
  filter_upwards [H.ranges] with x hx
  intro h
  obtain ⟨h1,h2,h3⟩ := hx h
  change (∫ z, move T (T x) (I94 x) z ^ 2 ∂noise) ≤ _
  unfold envelope aligned
  rw [indicator_of_mem h]
  by_cases hm : x ∈ moved Y
  · rw [indicator_of_mem hm]
    obtain ⟨_,h4,h5,h6⟩ := h3 hm
    exact (joined ht h1 h2 h4 h5 h6).sq
  have he : Y x = x := (not_ne_iff.mp hm).symm
  rw [indicator_of_notMem hm,add_zero,he]
  rw [he] at h2
  rw [abs_sub_comm]
  exact (move_bound ht h2 h1).sq

theorem Center.movement (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound Reference.law (compare T (classical.fit T)) 1.69e-4 := by
  let g := compare T (classical.fit T)
  have hm : Measurable g := by
    have hg := ht.1.recv
    have hs := ht.1.sig
    have hr := reference_meas
    unfold g compare executed;fun_prop
  have hi : Integrable (fun w => (g w)^2) Reference.law :=
    second_moment ht (feasible_cross ht)
  have hb := H.envelope_bound ht (by norm_num : (0:ℝ) < 2400) (by norm_num : (0:ℝ) < 13)
  let f := fun x => ∫ z, g (x,z)^2 ∂noise
  have hf : Integrable f classical.source := hi.integral_prod_left
  have hc : (∫ x in mid, f x ∂classical.source) ≤ (2400*2.1e-9+13*1.261e-5)^2 := by
    rw [← integral_indicator mid_meas]
    apply le_trans _ hb.sq
    apply integral_mono_ae (hf.indicator mid_meas) hb.int
    filter_upwards [H.row_bound ht] with x hx
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h];exact hx h
    rw [indicator_of_notMem h];exact sq_nonneg _
  have he : (∫ x in outside, f x ∂classical.source) ≤ (2.41e-9)^2 := by
    rw [show (∫ x in outside, f x ∂classical.source) =
      (∫ w in pairs, (g w)^2 ∂Reference.law) from (by_source hi).symm]
    exact masked_integral (show MeasurableSet pairs from measurable_fst outside_meas) (moving_tail ht)
  refine ⟨hm,hi,?_⟩
  rw [Reference.law,integral_prod _ hi]
  change (∫ x, f x ∂classical.source) ≤ _
  rw [← integral_add_compl outside_meas hf]
  exact (add_le_add he hc).trans (by norm_num)

/-- The three quoted action thresholds, without any of the old
per-piece RMS or shared-cost bounds as hypotheses. The
central geometry and the aligned-error estimate are hypotheses. -/
theorem actions (ht : T ∈ classical.canonical) (H : Center T Y D) :
    rms classical.source (firstError T) < 1.3e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.7e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  obtain ⟨h1,h2⟩ := H.observation ht
  have h := (H.movement ht).add h1 (by norm_num) (by norm_num)
  have he : (fun w => compare T (classical.fit T) w + obsDiff (classical.fit T) w) =
      secondError T (classical.fit T) := by
    funext w; unfold secondError compare obsDiff;ring
  rw [he] at h
  exact ⟨H.first ht,(h.rms_le (by norm_num)).trans_lt (by norm_num),h2⟩
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixClassicalInputs -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ} {image : Fin 12 → Set ℝ} {step : Fin 12 → ℝ}

def offStrip (T Y : ℝ → ℝ) := (mid \ moved Y).indicator (firstError T)

/-- The hypotheses on the branches. No action bound or integrated cost
estimate for the reference/optimal mixed pair is included. -/
structure BranchData (T Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ)
    (image : Fin 12 → Set ℝ) (step : Fin 12 → ℝ) : Prop where
  cover : Cover Y D
  translations : Translations Y image step
  off : Bound classical.source (offStrip T Y) 1.47e-9
  maps : ∀ᵐ x ∂classical.source, x ∈ mid →
    Y x ∈ mid \ moved Y ∧ |I94 x-I94 (Y x)| ≤ 0.04*|x-Y x|
  ranges : ∀ᵐ x ∂classical.source, x ∈ mid →
    |I94 x| ≤ 46 ∧ |T (Y x)| ≤ 46 ∧ (x ≠ Y x →
    |I94 x-T x| ≤ 10 ∧ |T x-T (Y x)| ≤ 10 ∧
    R (classical.fit T) (T x) ≤ 1.5^2 ∧ R (classical.fit T) (T (Y x)) ≤ 1.5^2)

theorem Cover.displacement (H : Cover Y D) :
    Integrable (fun x => (x-Y x)^2) classical.source := by
  have hi := (H.budgets.2.1.const_mul (1.19e-4:ℝ))
  apply hi.mono' ((measurable_id.sub H.meas).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  change |x - Y x| ≤ 1.19e-4
  by_cases h : x = Y x
  · rw [sub_eq_zero.mpr h,abs_zero];norm_num
  obtain ⟨s,i,_,hh⟩ := H.moves _ h
  exact hh.trans (by fin_cases i <;> norm_num [width,Matrix.cons_val])

theorem BranchData.toCenter (B : BranchData T Y D image step) (ht : T ∈ classical.canonical) :
    Center T Y D := by
  let g := mid.indicator (offStrip T Y ∘ Y)
  let e := fun x => aligned T Y x - g x
  have hm : Measurable g := (B.off.meas.comp B.cover.meas).indicator mid_meas
  have hi : Integrable (fun x => g x^2) classical.source := by
    apply (integrable_const (122^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [B.ranges,B.maps] with x hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,Function.comp_apply,offStrip,indicator_of_mem (hy h).1,firstError]
      exact (abs_sub _ _).trans (by linarith only [(hx h).2.1,reference_bound (Y x)])
    rw [indicator_of_notMem h,abs_zero];norm_num
  have hg : Bound classical.source g (Real.sqrt 2.001*1.47e-9) := by
    refine ⟨hm,hi,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.001)]
    exact (transfer B.translations B.off.int hi).trans
      (mul_le_mul_of_nonneg_left B.off.sq (by norm_num))
  have he : Measurable e :=
    ((reference_meas.sub (ht.1.sig.comp B.cover.meas)).indicator mid_meas).sub hm
  have hl : ∀ᵐ x ∂classical.source, e x^2 ≤ 0.04^2*(x-Y x)^2 := by
    filter_upwards [B.maps] with x hx
    unfold e aligned g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,indicator_of_mem h,Function.comp_apply,
        offStrip,indicator_of_mem (hx h).1,firstError,sub_sub_sub_cancel_right]
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx h).2 2
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hsq := B.cover.displacement
  have hei : Integrable (fun x => e x ^ 2) classical.source := by
    apply (hsq.const_mul (0.04^2:ℝ)).mono' (he.pow_const _).aestronglyMeasurable
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hb : Bound classical.source e (0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)) := by
    refine ⟨he,hei,?_⟩
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),← integral_const_mul]
    exact integral_mono_ae hei (hsq.const_mul _) hl
  refine ⟨B.cover,?_,B.ranges⟩
  have h := rms_triangle hg hb (by positivity) (by positivity)
  rwa [show (fun x => g x+e x) = aligned T Y by funext x;unfold e;ring] at h

theorem from_branches (ht : T ∈ classical.canonical)
    (B : BranchData T Y D image step) :
    rms classical.source (firstError T) < 1.3e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.7e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 :=
  actions ht (B.toCenter ht)
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeRowEnergy -/
@[expose] public section

/- Converting a bound on the local conditional cost into a bound on
   the actual coupled receiver difference. No conditional risk cap. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x y u v : ℝ}

def line (T : ℝ → ℝ) (x v : ℝ) :=
  row (classical.k^2) (R (classical.fit T)) x v

def loss (T : ℝ → ℝ) (x : ℝ) := line T x (I94 x) - line T x (T x)
def pair (T : ℝ → ℝ) (x : ℝ) :=
  ∫ z, (compare T (classical.fit T) (x,z))^2 ∂noise

theorem loss_nn (ht : T ∈ classical.canonical) (x : ℝ) : 0 ≤ loss T x :=
  sub_nonneg.mpr (best ht x _)

theorem small_signal (ht : T ∈ classical.canonical) (hx : x ∉ outside) : |T x| ≤ 100 := by
  have h₀ : |x| ≤ 49.4 := le_of_not_gt hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [(signal_and_risk ht x).1,hh]

theorem estimate (ht : T ∈ classical.canonical) (hx : x ∉ outside) (hu : |u| ≤ 45) :
    line T x u ≤ 3500 := by
  have hr : R (classical.fit T) u ≤ (2+53)^2 := by
    rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable 53)
    filter_upwards with z
    exact major_bound (by norm_num : (0:ℝ) ≤ 53)
      (show |u-classical.fit T (u+z)| ≤ 2*|z|+53 by linarith only [residual ht u z,hu])
  have ha : |x| ≤ 49.4 := le_of_not_gt hx
  have hc : |u-x| ≤ 94.4 := (abs_sub u x).trans (by linarith only [hu,ha])
  have hq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hq
  rw [line,row,show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [hr,hq]

theorem unit_separation (hu : |u| ≤ 45) (hv : ¬ |v| ≤ 46) : 1 ≤ (u-v)^2 := by
  have h : 1 ≤ |u-v| := by
    linarith only [hu,lt_of_not_ge hv,abs_sub_abs_le_abs_sub v u,abs_sub_comm u v]
  simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2

theorem charge_loss (ht : T ∈ classical.canonical) (hx : x ∉ outside)
    (hi : |I94 x| ≤ 45) (y : ℝ) :
    loss T x ≤ 4000*(I94 x - T y)^2 + 12*|x-y| := by
  by_cases hy : |T y| ≤ 46
  · have hh := upper_row ht (hi.trans (by norm_num)) hy
    have hm := best ht y (T x)
    have he := exchange 0.04 (R (classical.fit T)) x y (I94 x) (T x)
    have hd : |I94 x-T x| ≤ 150 := (abs_sub _ _).trans
      (by linarith only [hi,small_signal ht hx])
    have ha := mul_le_mul_of_nonneg_left hd (abs_nonneg (x-y))
    rw [← abs_mul] at ha
    unfold loss line
    rw [show classical.k^2 = 0.04 by norm_num [classical]] at hm ⊢
    rw [sq_abs] at hh
    linarith only [he,hh,hm,(abs_le.mp ha).1]
  have hn : 0 ≤ line T x (T x) :=
    add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
  unfold loss
  linarith only [hn,estimate ht hx hi,unit_separation hi hy,abs_nonneg (x-y)]

theorem first_by_rows (T : ℝ → ℝ) (x : ℝ) :
    firstError T x ^ 2 ≤ 50*(line T x (T x) + line T x (I94 x)) := by
  unfold firstError line row
  rw [show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [sq_nonneg (I94 x + T x - 2*x),R_nn (classical.fit T) (I94 x),
    R_nn (classical.fit T) (T x)]

theorem norm_row (x u v : ℝ) : (v-x)^2 ≤ 26*(0.04*(u-x)^2 + (u-v)^2) := by
  linarith only [sq_nonneg (u-x+25*(u-v))]

theorem second_by_rows (ht : T ∈ classical.canonical) (x : ℝ) :
    pair T x ≤ 52*(line T x (T x) + line T x (I94 x)) := by
  let h := classical.fit T
  let e := fun u z : ℝ => 0.04*(u-x)^2 + (u-h (u+z))^2
  have he (u : ℝ) : Integrable (e u) noise :=
    (integrable_const _).add (R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) u)
  have hh (u : ℝ) : (∫ z, e u z ∂noise) = line T x u := by
    have hr := R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) u
    change Integrable (fun z => (u-h (u+z))^2) noise at hr
    unfold e
    rw [integral_add (integrable_const _) hr,integral_const,probReal_univ,one_smul,
      line,row,show classical.k^2 = 0.04 by norm_num [classical]]
    rfl
  apply le_trans (b := ∫ z, 52*(e (T x) z + e (I94 x) z) ∂noise)
  · apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (((he _).add (he _)).const_mul _)
    refine .of_forall fun z => ?_
    change (h (T x+z)-h (I94 x+z))^2 ≤ 52*(e (T x) z+e (I94 x) z)
    unfold e
    linarith only [norm_row x (T x) (h (T x+z)),norm_row x (I94 x) (h (I94 x+z)),
      sq_nonneg (h (T x+z)+h (I94 x+z)-2*x)]
  rw [integral_const_mul,integral_add (he _) (he _),hh,hh]

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeCleanAlignment -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central TableBound Transfer
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}


def clean (T : ℝ → ℝ) (d : Fin 12 → ℝ) :=
  Bound classical.source (offStrip T (align d)) 1.47e-9

theorem aligned_small (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound classical.source (aligned T (align d)) 2.1e-9 := by
  let Y := align d
  have hf : Bound classical.source (offStrip T Y) 1.47e-9 := hoff
  have hc : Cover Y (patch d) := covers hd
  have hb' : ∀ᵐ x ∂classical.source, x ∈ mid →
      Y x ∈ mid \ moved Y ∧ |I94 x-I94 (Y x)| ≤ 0.04 * |x-Y x| :=
    .of_forall fun _ hx => to_clean hd hx
  let g := mid.indicator (offStrip T Y ∘ Y)
  let e := fun x => aligned T Y x - g x
  have hm : Measurable g := (hf.meas.comp hc.meas).indicator mid_meas
  have hi : Integrable (fun x => g x^2) classical.source := by
    apply (integrable_const (176^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [hb'] with x hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,Function.comp_apply,offStrip,indicator_of_mem (hy h).1,firstError]
      exact (abs_sub _ _).trans (by linarith only [small_signal ht (hy h).1.1,reference_bound (Y x)])
    rw [indicator_of_notMem h,abs_zero];norm_num
  have hg : Bound classical.source g (Real.sqrt 2.001*1.47e-9) := by
    refine ⟨hm,hi,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.001)]
    exact (transfer (targets hd) hf.int hi).trans
      (mul_le_mul_of_nonneg_left hf.sq (by norm_num))
  have he : Measurable e :=
    ((reference_meas.sub (ht.1.sig.comp hc.meas)).indicator mid_meas).sub hm
  have hl : ∀ᵐ x ∂classical.source, e x^2 ≤ 0.04^2*(x-Y x)^2 := by
    filter_upwards [hb'] with x hx
    unfold e aligned g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,indicator_of_mem h,Function.comp_apply,
        offStrip,indicator_of_mem (hx h).1,firstError,sub_sub_sub_cancel_right]
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx h).2 2
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hsq := hc.displacement
  have hei : Integrable (fun x => e x ^ 2) classical.source := by
    apply (hsq.const_mul (0.04^2:ℝ)).mono' (he.pow_const _).aestronglyMeasurable
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hb : Bound classical.source e (0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)) := by
    refine ⟨he,hei,?_⟩
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),← integral_const_mul]
    exact integral_mono_ae hei (hsq.const_mul _) hl

  have h₁ : Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source) ≤ 4.6e-14 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hc.budgets.2.2.2]⟩
  have h₂ : Real.sqrt 2.001 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ := hb.weaken (b:=0.04*4.6e-14) (by positivity) (by linarith only [h₁])
  have h := hg.add h₃ (by positivity) (by norm_num)
  rw [show (fun x => g x+e x) = aligned T Y by funext x;unfold e;ring] at h
  exact h.weaken (by positivity) (by linarith only [h₂])

theorem loss_total (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Integrable (loss T) classical.source ∧
    (∫ x, loss T x ∂classical.source) = classical.cost I94 (classical.fit T)-classical.optimum ∧
    (∫ x, loss T x ∂classical.source) ≤ 1.79e-14 := by
  let Y := align d
  let f := fun x => row (classical.k^2) (R (classical.fit T)) x (I94 x)
  let g := fun x => row (classical.k^2) (R (classical.fit T)) x (T x)
  let q := fun x => 4000*aligned T Y x^2+12*|x-Y x|
  have hf : Integrable f classical.source := row_int (feasible_cross ht) _
  have hg : Integrable g classical.source := row_int ht.1 _
  have hδ : Bound classical.source (aligned T Y) 2.1e-9 := aligned_small ht hd hoff
  obtain ⟨_,hy,h1,_⟩ := (covers hd).budgets
  have hq : Integrable q classical.source := (hδ.int.const_mul 4000).add (hy.const_mul 12)
  have h2 : (∫ x, f x - g x ∂classical.source) ≤
      ∫ x, q x + outside.indicator f x ∂classical.source := by
    apply integral_mono_ae (hf.sub hg) (hq.add (hf.indicator outside_meas))
    filter_upwards with x
    change f x - g x ≤ q x + outside.indicator f x
    by_cases h : x ∈ outside
    · rw [indicator_of_mem h]
      have hg0 : 0 ≤ g x := add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
      have hq0 : 0 ≤ q x := by unfold q;positivity
      linarith only [hg0,hq0]
    have hm : x ∈ mid := h
    rw [indicator_of_notMem h,add_zero]
    unfold q aligned
    rw [indicator_of_mem hm]
    exact charge_loss ht h (reference45 (le_of_not_gt h)) (Y x)
  have he : (∫ x, f x - g x ∂classical.source) =
      classical.cost I94 (classical.fit T) - classical.optimum := by
    rw [integral_sub hf hg,← ht.2.1,Parameters.cost,J_row (feasible_cross ht),J_row ht.1]
  refine ⟨hf.sub hg,he,?_⟩
  rw [integral_add hq (hf.indicator outside_meas),integral_indicator outside_meas] at h2
  apply h2.trans
  apply le_trans (add_le_add le_rfl (cross_tail ht).le)
  unfold q
  rw [integral_add (hδ.int.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [h1,hδ.sq]

theorem obs_small (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound Reference.law (obsDiff (classical.fit T)) 1.34e-7 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  have ha := feasible_cross ht
  obtain ⟨_,heq,h0⟩ := loss_total ht hd hoff
  rw [heq] at h0
  have hs : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) =
      classical.cost I94 (classical.fit T)-benchmark :=
    shared_projection classical.source_moment.1 ha _
  have he : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) < (1.34e-7)^2 := by
    linarith only [hs,h0,eq_6_4_left]
  have hm : Measurable (obsDiff (classical.fit T)) := by
    have hh := ha.recv
    have hd := (reference_feasible classical).recv
    have hi := ha.sig
    unfold obsDiff executed;fun_prop
  refine ⟨⟨hm,diffSq_int ha (reference_feasible classical),he.le⟩,?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr he

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeSixOffBand -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}
namespace Strips
def remote := {x : ℝ | 40.36 < |x|}
theorem remote_meas : MeasurableSet remote :=
  measurableSet_lt measurable_const measurable_id.abs

private theorem double_tail (F : ℝ → ℝ) (hm : Measurable F) (hi : Integrable F classical.source)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x) :
    (∫ x in remote, F x ∂classical.source) ≤ 2 * ∫ x in Ici 8.072, F (5*x) ∂noise := by
  let A := fun x : ℝ => 5*x
  let G := (Ici 8.072).indicator (fun x => F (5*x))
  have ha : Measurable A := by unfold A;fun_prop
  have hs : noise.map A = classical.source := rescaled classical
  have hg : Measurable G := (hm.comp ha).indicator measurableSet_Ici
  have hg' : Integrable G noise := by
    have hi' : Integrable F (noise.map A) := hs.symm ▸ hi
    exact ((integrable_map_measure hm.aestronglyMeasurable ha.aemeasurable).mp hi').indicator
      measurableSet_Ici
  have hg'' : Integrable (fun x => G (-x)) noise := by
    have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_neg.aemeasurable).mp (by rwa [hx])
  have hng (x : ℝ) : 0 ≤ G x := indicator_nonneg (fun _ _ => hn _) x
  rw [← integral_indicator remote_meas,← hs,integral_map ha.aemeasurable
    (hm.indicator remote_meas).aestronglyMeasurable]
  have hj := (integrable_map_measure (hm.indicator remote_meas).aestronglyMeasurable
    ha.aemeasurable (μ := noise)).mp (by rw [hs];exact hi.indicator remote_meas)
  apply le_trans _ (le_of_eq (show (∫ x, G x + G (-x) ∂noise) =
    2 * ∫ x in Ici 8.072, F (5*x) ∂noise by
    have heq : (∫ x, G (-x) ∂noise) = ∫ x, G x ∂noise := Remote.reflect_int 1 hg
    rw [integral_add hg' hg'',heq,two_mul]
    unfold G;rw [integral_indicator measurableSet_Ici]))
  apply integral_mono hj (hg'.add hg'')
  intro x
  change remote.indicator F (5*x) ≤ G x + G (-x)
  by_cases h : 5*x ∈ remote
  · rw [indicator_of_mem h]
    change 40.36 < |5*x| at h
    rcases lt_abs.mp h with h|h
    · exact le_add_of_le_of_nonneg (by
        unfold G;rw [indicator_of_mem (show x ∈ Ici (8.072:ℝ) from by change 8.072 ≤ x;linarith)])
        (hng (-x))
    exact le_add_of_nonneg_of_le (hng x) (by
      unfold G
      rw [indicator_of_mem (show -x ∈ Ici (8.072:ℝ) from by change 8.072 ≤ -x;linarith),mul_neg,he])
  rw [indicator_of_notMem h]
  exact add_nonneg (hng _) (hng _)


theorem remote_probability : classical.source.real remote ≤ 2e-12 := by
  have h : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : (1e12:ℝ) ≤ Real.exp (8.072^2/2) := by
    calc
      _ ≤ (2.718:ℝ)^30 := by norm_num
      _ ≤ Real.exp 1^30 := pow_le_pow_left₀ (by norm_num) h _
      _ ≤ _ := by rw [←Real.exp_nat_mul,Real.exp_le_exp];norm_num
  have hb : bell 8.072 < 1e-12 := by
    rw [bell_eq,Quad.shape,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [V13.Fin.factor,he]
  have hm : 8.072 * TableBound.Q 8.072 ≤ bell 8.072 := by
    rw [←moment_tail,TableBound.Q,mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun x hx => hx)
  have h0 := double_tail (fun _ => 1) measurable_const (integrable_const _)
    (fun _ => zero_le_one) (fun _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h0
  unfold TableBound.Q at hm
  linarith only [h0,hm,hb]

def farCharge := remote.indicator (fun _ => (7e-8:ℝ))
theorem far_bound : Bound classical.source farCharge 1.4e-13 := by
  have hm : Measurable farCharge := measurable_const.indicator remote_meas
  have eq : (fun x => farCharge x ^2) = remote.indicator (fun _ => (7e-8:ℝ)^2) := by
    funext x; by_cases h : x ∈ remote <;> simp [farCharge,h]
  refine ⟨hm,?_,?_⟩
  · rw [eq];exact (integrable_const _).indicator remote_meas
  rw [eq,integral_indicator remote_meas,setIntegral_const,smul_eq_mul]
  linarith only [remote_probability]

variable {d : Fin 12 → ℝ} {g : ℝ → ℝ}

/-- g bounds the remaining variation of the optimal branch. The phase coefficient,
the interior polynomial error and the two outer cells are charged separately. -/
theorem off_bound (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (4*2.79e-12))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (3e-13+1.42*1.02e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.47e-9 := by
  have hg' : Bound classical.source (fun x => |g x|) (4*2.79e-12) :=
    ⟨hg.meas.abs,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.sq⟩
  have hc : Bound classical.source (fun _ => (3e-13+1.42*1.02e-9:ℝ)) (3e-13+1.42*1.02e-9) :=
    ⟨measurable_const,integrable_const _,by simp [Measure.real]⟩
  have hb := ((hg'.add hc (by norm_num) (by norm_num)).add far_bound (by norm_num) (by norm_num))
  have hf : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi : ∀ᵐ x ∂classical.source, (offStrip T (align d) x)^2 ≤
      (|g x| + (3e-13+1.42*1.02e-9) + farCharge x)^2 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ mid \ moved (align d)
    · rw [offStrip,indicator_of_mem h,firstError,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx h) 2
    rw [offStrip,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hint : Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
    apply hb.int.mono' (hf.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hf,hint,(integral_mono_ae hint hb.int hi).trans (hb.sq.trans (by norm_num))⟩
end Strips

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeBranchLift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def localZ (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*(x-phaseCut θ i.castSucc)/phaseLength θ i-1
def cellSeries (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val z
def realSignal (θ : ℝ) (i : Fin 13) (x : ℝ) := cellSeries θ i (localZ θ i x)

def freeIndex (k : Fin 11) : Fin 14 :=
  if k.val < 6 then ⟨k.val+1, by omega⟩ else ⟨k.val+2, by omega⟩
def lifted (v : Fin 14 → ℝ) (i : Fin 13) :=
  ∑ k : Fin 11, ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k)
def raised (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :=
  realSignal θ i x + lifted v i

open Reference
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13}

def adjustment (v : Fin 14 → ℝ) (l : ℝ → Fin 13) := mid.indicator (fun x => lifted v (l x))
def residualD (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  mid.indicator (fun x => T x - raised θ v (l x) x)
def Wcost (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  rms classical.source (residualD T θ v l)

/-- Remaining cell tests. The first three concern modeling on the central
    interval. The lift energy and polynomial comparison are explicit inputs.
    The last comparison uses no value of the unknown optimizer. -/
structure Cells (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) : Prop where
  sig : Measurable (residualD T θ v l)
  sq : Integrable (fun x => residualD T θ v l x ^ 2) classical.source
  labels : Measurable l
  lift_energy : (∫ x, adjustment v l x ^ 2 ∂classical.source) ≤ 6.24/0.99 * Vcost θ v ^ 2
  poly : |θ-pinned| ≤ 1.02e-9 → narrow (offset θ v) →
    ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align (offset θ v)) →
        |I94 x-realSignal θ (l x) x| ≤ (3e-13+1.42*1.02e-9) + farCharge x

theorem adjustment_square (v : Fin 14 → ℝ) (hl : Measurable l) :
    Measurable (adjustment v l) ∧ Integrable (fun x => adjustment v l x ^ 2) classical.source := by
  have hm : Measurable (adjustment v l) :=
    ((measurable_of_finite (lifted v)).comp hl).indicator mid_meas
  refine ⟨hm,?_⟩
  let M := ∑ i, lifted v i ^ 2
  apply (integrable_const M).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),adjustment]
  by_cases h : x ∈ mid
  · rw [indicator_of_mem h]
    exact Finset.single_le_sum (f:=fun i => lifted v i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (l x))
  rw [indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem clean_of_cells (ht : T ∈ classical.canonical) (hc : Cells T θ v l)
    (hθ : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) := by
  have hd := narrow_for_phase hθ hs
  refine ⟨hd,?_⟩
  have hr := (Real.sqrt_le_iff.mp hs).2
  have hq : Bound classical.source (adjustment v l) 6e-12 := by
    obtain ⟨hm,hi⟩ := adjustment_square v hc.labels
    exact ⟨hm,hi,by linarith only [hr,hc.lift_energy,sq_nonneg (Wcost T θ v l)]⟩
  have hw : Bound classical.source (residualD T θ v l) 2.344e-12 := by
    refine ⟨hc.sig,hc.sq,?_⟩
    have he : Wcost T θ v l ^ 2 = ∫ x, residualD T θ v l x ^ 2 ∂classical.source :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← he]
    exact (le_add_of_nonneg_left (sq_nonneg (Vcost θ v))).trans hr
  have hg := (hw.add hq (by norm_num) (by norm_num)).weaken
    (b:=4*2.79e-12) (by norm_num) (by norm_num)
  apply off_bound ht hd hg
  filter_upwards [hc.poly hθ hd] with x hx
  intro h
  rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,sub_add_eq_sub_sub,sub_add_cancel]
  rw [abs_sub_comm (T x)]
  linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeLiftCaps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

/- Exact integer sums on all 143 lift entries. Both tables are in units 10^(-14).
   The central pin has no lift column. -/
def inputCap : Fin 6 → ℕ := ![2000,3500,17600,340000,27200000,11900000000]
def edge : Fin 11 → Fin 12 := ![11,10,9,8,7,6,1,2,3,4,5]
def liftCap : Fin 13 → ℕ :=
  ![5000000000,11000000,150000,10000,3000,2000,1300,
    2000,3000,10000,150000,11000000,5000000000]

theorem edge_eq : ∀ j, rank (edge j) = freeIndex j := by decide +kernel

theorem caps (i : Fin 6) : width i-driftCap i ≤ (inputCap i:ℝ)/10^14 := by
  fin_cases i <;> norm_num [width,driftCap,inputCap,Matrix.cons_val]

theorem velocity (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (k : Fin 12) :
    |v (rank k)| ≤ (inputCap (level k):ℝ)/10^14 := by
  obtain ⟨hl,_,hn,hw⟩ := budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut ht k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 :=
    (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (width (level k)-driftCap (level k))^2) (sub_nonneg.mpr hn)
  exact h₄.trans (caps _)

set_option maxHeartbeats 50000000 in
theorem row_sums : ∀ i : Fin 13,
    (∑ j : Fin 11, (atIndex (liftRows i) j.val).natAbs * inputCap (level (edge j))) ≤
      liftScale * liftCap i := by decide +kernel

theorem lift_bound (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (i : Fin 13) :
    |lifted v i| ≤ (liftCap i:ℝ)/10^14 := by
  have hL : 0 < (liftScale:ℝ) := by norm_num [liftScale]
  have h : (∑ j : Fin 11, ((atIndex (liftRows i) j.val).natAbs:ℝ) *
      (inputCap (level (edge j)):ℝ)) ≤ (liftScale:ℝ) * liftCap i := by exact_mod_cast row_sums i
  unfold lifted
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := (∑ j : Fin 11, ((atIndex (liftRows i) j.val).natAbs:ℝ) *
      (inputCap (level (edge j)):ℝ))/((liftScale:ℝ)*10^14))
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_div,abs_of_pos hL,← edge_eq j,Nat.cast_natAbs,Int.cast_abs]
    apply (mul_le_mul_of_nonneg_left (velocity ht hs (edge j))
      (div_nonneg (abs_nonneg _) hL.le)).trans
    rw [div_mul_div_comm]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  rw [mul_div_mul_left _ _ (ne_of_gt hL)]

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeLiftDensity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

def nearEdge : Fin 13 → Fin 12 := ![11,10,9,8,7,6,0,0,1,2,3,4,5]
def capDensity (i : Fin 13) : ℝ :=
  if i.val = 6 then 0.08 else highD (level (nearEdge i))

def labelsOk (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  ∀ x ∈ mid, x ∈ Icc (displaced θ v (l x).castSucc) (displaced θ v (l x).succ)

theorem edge_rule : ∀ i : Fin 13, i.val ≠ 6 →
    (rank (nearEdge i) = i.castSucc ∧ side (nearEdge i) = true) ∨
    (rank (nearEdge i) = i.succ ∧ side (nearEdge i) = false) := by decide +kernel

theorem weighted_caps (i : Fin 13) :
    capDensity i * ((liftCap i:ℝ)/10^14)^2 ≤ 3e-23 := by
  fin_cases i
  · change (5.65e-16:ℝ) * (((5000000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (1.07e-10:ℝ) * (((11000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (6.8e-7:ℝ) * (((150000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (2.71e-4:ℝ) * (((10000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0111:ℝ) * (((3000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0645:ℝ) * (((2000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.08:ℝ) * (((1300:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0645:ℝ) * (((2000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (0.0111:ℝ) * (((3000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (2.71e-4:ℝ) * (((10000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (6.8e-7:ℝ) * (((150000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (1.07e-10:ℝ) * (((11000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
  · change (5.65e-16:ℝ) * (((5000000000:ℕ):ℝ)/10^14)^2 ≤ 3e-23
    norm_num
theorem density_at_label (hd : narrow (offset θ v)) (hl : labelsOk θ v l) (hx : x ∈ mid) :
    dens classical x ≤ capDensity (l x) := by
  unfold capDensity
  split
  next h =>
    apply (dens_in (show |(0:ℝ)| ≤ |x| by rw [abs_zero];exact abs_nonneg _)).trans
    rw [density_identity,show classical.σ = 5 by rfl]
    have hc : unitFactor ≤ 0.4 := (V13.Fin.factor).le
    unfold unitFactor at hc
    norm_num [mul_inv_rev] at *
    linarith only [hc]
  next h =>
    apply high_on
    have hc := abs_le.mp (hd (nearEdge (l x)))
    rw [offset,Strips.center] at hc
    have H := hl x hx
    rcases edge_rule (l x) h with ⟨hr,hb⟩|⟨hr,hb⟩
    · rw [hr,if_pos hb] at hc
      linarith only [H.1,hc.1,le_abs_self x]
    rw [hr,if_neg (by simp [hb])] at hc
    linarith only [H.2,hc.2,neg_le_abs x]

/-- Bound the lift on a label by its exact coefficient row and the
    continuous Gaussian density there. The estimate permits unequal cells. -/
theorem integrated_lift (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l)
    (hm : Measurable l) :
    Bound classical.source (adjustment v l) 5.5e-11 := by
  have hd := narrow_for_phase ht hs
  obtain ⟨ha,hi⟩ := adjustment_square v hm
  refine ⟨ha,hi,?_⟩
  obtain ⟨hf,he⟩ := Gain.to_density hi
  have heq : mid = Icc (-49.4:ℝ) 49.4 := by
    ext y;change (¬ (49.4:ℝ) < |y|) ↔ _
    rw [not_lt,abs_le,mem_Icc]
  have hg : Integrable (mid.indicator (fun _ => (3e-23:ℝ))) := by
    rw [heq,integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  rw [← he]
  apply le_trans (b:=∫ x, mid.indicator (fun _ => (3e-23:ℝ)) x)
  · apply integral_mono hf hg
    intro x
    change dens classical x * (adjustment v l x)^2 ≤ _
    by_cases hx : x ∈ mid
    · rw [indicator_of_mem hx,adjustment,indicator_of_mem hx]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (lift_bound ht hs (l x)) 2
      rw [sq_abs] at hp
      have hb := density_at_label hd hl hx
      exact (mul_le_mul hb hp (sq_nonneg _) ((gaussianPDFReal_nonneg ..).trans hb)).trans
        (weighted_caps (l x))
    rw [indicator_of_notMem hx,adjustment,indicator_of_notMem hx]
    norm_num
  rw [integral_indicator mid_meas,setIntegral_const,smul_eq_mul,heq,Real.volume_real_Icc]
  norm_num

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14NewActionsSample -/
@[expose] public section

/-! Section 6.3 and Appendix E.19.  Work with the original source measure,
    without conditioning on the side or on a cell.  Both orientations use the
    same displacement vector.  No symmetry of the compared signal is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option Elab.async false

def published : Fin 6 → ℝ :=
  ![3.294624624,9.963610305,16.872317121,24.168841239,31.97209689,40.371663]
def locationError : Fin 6 → ℝ := ![2e-9,2e-9,2e-9,5e-9,3e-7,0.00012]
def span : Fin 6 → ℝ := ![0.0001,0.0001,0.0001,0.0001,0.01,0.2]
def densityMin : Fin 6 → ℝ := ![0.063,0.0108,0.00026,6.6e-7,1.02e-10,3.95e-16]
def probeError : Fin 6 → ℝ := ![6e-7,1.45e-6,9.2e-6,0.000182,0.00146,0.166]

def mirror (s : Bool) (x : ℝ) := if s then x else -x
def outward (T : ℝ → ℝ) (s : Bool) (x : ℝ) := mirror s (T (mirror s x))
def location (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :=
  cut i + mirror s (d (key s i))

variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {x a b : ℝ}

theorem location_close (hd : narrow d) (s : Bool) (i : Fin 6) :
    |location d s i - cut i| ≤ width i := by
  have h := hd (key s i)
  rw [level_key] at h
  cases s <;> simpa only [location,add_sub_cancel_left,mirror,Bool.false_eq_true,
    if_false,if_true,abs_neg] using h

theorem location_table (hd : narrow d) (s : Bool) (i : Fin 6) :
    |location d s i - published i| < locationError i := by
  apply (abs_sub_le _ (cut i) _).trans_lt
  apply (add_le_add (location_close hd s i) le_rfl).trans_lt
  rw [← lt_sub_iff_add_lt',abs_lt]
  fin_cases i <;> norm_num [abs_div,width,cut,locationError,published,Matrix.cons_val,pc1,pc2,pc3,pc4,pc5,pc6]

theorem location_order (hd : narrow d) (s : Bool) :
    StrictMono (location d s) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h : published i.castSucc + locationError i.castSucc <
      published i.succ - locationError i.succ := by
    fin_cases i
    · change (3.294624624:ℝ) + 2e-9 < 9.963610305 - 2e-9
      norm_num
    · change (9.963610305:ℝ) + 2e-9 < 16.872317121 - 2e-9
      norm_num
    · change (16.872317121:ℝ) + 2e-9 < 24.168841239 - 5e-9
      norm_num
    · change (24.168841239:ℝ) + 5e-9 < 31.97209689 - 3e-7
      norm_num
    · change (31.97209689:ℝ) + 3e-7 < 40.371663 - 0.00012
      norm_num
  linarith only [h,(abs_lt.mp (location_table hd s i.castSucc)).2,
    (abs_lt.mp (location_table hd s i.succ)).1]

theorem sample_table (i : Fin 6) :
    0 < span i ∧ span i ≤ 0.2 ∧ 0 < probeError i ∧ 0 < densityMin i ∧
    (1.47e-9:ℝ)^2 < span i * (densityMin i * (probeError i)^2) := by
  fin_cases i <;> norm_num [span,probeError,densityMin,Matrix.cons_val]

theorem density_sample (i : Fin 6) (hx : |x| ≤ cut i + width i + span i) :
    densityMin i ≤ dens classical x := by
  have hh : dens classical (cut i + width i + span i) ∈ Icc (densityMin i) 1 := by
    fin_cases i
    · apply density_window 0 0.2171 0.2172 <;>
        norm_num [cut,width,span,densityMin,pc1,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 1 0.9855 0.9856 <;>
        norm_num [cut,width,span,densityMin,pc2,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 5 0.6935 0.6936 <;>
        norm_num [cut,width,span,densityMin,pc3,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 11 0.6827 0.6828 <;>
        norm_num [cut,width,span,densityMin,pc4,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 20 0.4570 0.4571 <;>
        norm_num [cut,width,span,densityMin,pc5,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 32 0.9213 0.9214 <;>
        norm_num [cut,width,span,densityMin,pc6,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact hh.1.trans (dens_in (hx.trans (le_abs_self _)))

/-- The witness comes from the unconditioned squared error and the exact
    Gaussian density.  Use open intervals so endpoint selections are irrelevant. -/
theorem sample (hc : clean T d) (i : Fin 6) (hlen : b-a = span i)
    (hs : ∀ x ∈ Ioo a b, |x| ≤ cut i + width i + span i ∧ x ∈ mid \ moved (align d)) :
    ∃ x ∈ Ioo a b, |I94 x - T x| < probeError i := by
  obtain ⟨hl,_,he,hd,ht⟩ := sample_table i
  obtain ⟨hi,heq⟩ := Gain.to_density (p:=classical) hc.int
  by_contra! hn
  have hf : IntegrableOn (fun _ => densityMin i * (probeError i)^2) (Ioo a b) :=
    integrableOn_const (ne_of_lt ((by rw [Real.volume_Ioo];finiteness)))
  have hu := setIntegral_mono_on hf hi.integrableOn measurableSet_Ioo (fun x hx => by
    have hh := hs x hx
    rw [offStrip,indicator_of_mem hh.2,firstError]
    exact mul_le_mul (density_sample i hh.1)
      (by simpa only [sq_abs] using pow_le_pow_left₀ he.le (hn x hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hv := integral_mono_measure (Measure.restrict_le_self (s:=Ioo a b) (μ:=volume))
    (.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,hlen,max_eq_left hl.le] at hu
  exact (not_le_of_gt ht) (hu.trans (hv.trans (heq.trans_le hc.sq)))

end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: V14NewActionsWindows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Arc.Ledger
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {x a b : ℝ}

theorem side_key (s : Bool) (i : Fin 6) : side (key s i) = s := by
  cases s <;> fin_cases i <;> rfl

theorem mirror_abs (s : Bool) (x : ℝ) : |mirror s x| = |x| := by
  cases s <;> simp [mirror]

theorem no_overlap (hd : narrow d) (s : Bool) (i : Fin 6)
    (hh : |x - cut i| ≤ 0.21) (hr : x < min (cut i) (location d s i) ∨
      max (cut i) (location d s i) < x) :
    mirror s x ∈ mid \ moved (align d) := by
  have ⟨ha,hb⟩ := abs_le.mp hh
  have hp : 0 < x := by linarith only [ha,(cut_range i).1]
  have hm : |mirror s x| = x := (mirror_abs s x).trans (abs_of_pos hp)
  refine ⟨?_,?_⟩
  · change ¬49.4 < |mirror s x|
    linarith only [hm,hb,(cut_range i).2.1]
  intro hn
  obtain ⟨j,hj⟩ := in_band hn
  obtain ⟨hc,⟨he,hf⟩,_⟩ := near j (nearby hd hj).1
  have hl : level j = i := by
    rcases cut_dist (level j) i with h|h|h
    · exact h
    · linarith only [h,hm,hf,ha]
    · linarith only [h,hm,he,hb]
  have hs : side j = s := by
    cases s <;> simp only [mirror,Bool.false_eq_true,if_false,if_true] at hc
    · exact (hc.resolve_left fun h => by linarith only [h.2,hp]).1
    · exact (hc.resolve_right fun h => by linarith only [h.2,hp]).1
  have hu : j = key s i := (key_round j).symm.trans (congrArg₂ key hs hl)
  rw [hu] at hj
  have hv := band_cases hj
  rw [lt_min_iff,max_lt_iff] at hr
  cases s <;>
    simp only [Strips.center,side_key,level_key,location,mirror,Bool.false_eq_true,if_false,if_true] at hr hv <;>
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hv with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem ray_sample (hd : narrow d) (hc : clean T d) (s : Bool) (i : Fin 6)
    (hlen : b-a = span i) (hs : ∀ x ∈ Ioo a b, |x-cut i| ≤ width i + span i ∧
      (x < min (cut i) (location d s i) ∨ max (cut i) (location d s i) < x)) :
    ∃ x ∈ Ioo a b, |choose tail pieces x - outward T s x| < probeError i := by
  have hx (y : ℝ) (hy : y ∈ Ioo a b) : 0 < y ∧
      |mirror s y| ≤ cut i + width i + span i ∧ mirror s y ∈ mid \ moved (align d) := by
    obtain ⟨h₁,h₂⟩ := hs y hy
    have h₃ : |y-cut i| ≤ 0.21 := by
      linarith only [h₁,(cut_range i).2.2,(sample_table i).2.1]
    have hp : 0 < y := by linarith only [(abs_le.mp h₃).1,(cut_range i).1]
    refine ⟨hp,?_,no_overlap hd s i h₃ h₂⟩
    rw [mirror_abs,abs_of_pos hp]
    linarith only [(abs_le.mp h₁).2]
  cases s
  · have hlen' : -a- -b = span i := by linarith only [hlen]
    obtain ⟨y,hy,hu⟩ := sample hc i hlen' (fun y hy => by
      have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
      simpa only [mirror,Bool.false_eq_true,if_false,neg_neg] using (hx (-y) hk).2)
    have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have hn : y < 0 := neg_pos.mp (hx (-y) hk).1
    refine ⟨-y,hk,?_⟩
    rw [I94,Reference.odd,if_neg hn.ne,if_neg (not_lt.mpr hn.le),
      show -choose tail pieces (-y) - T y = -(choose tail pieces (-y) - -T y) by ring,
      abs_neg] at hu
    simpa only [outward,mirror,Bool.false_eq_true,if_false,neg_neg] using hu
  obtain ⟨y,hy,hu⟩ := sample hc i hlen (fun y hy => (hx y hy).2)
  have hp := (hx y hy).1
  rw [I94,Reference.odd,if_neg hp.ne',if_pos hp] at hu
  exact ⟨y,hy,hu⟩

def left (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := min (cut i) (location d s i)
def right (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := max (cut i) (location d s i)

theorem nearby_samples (hd : narrow d) (hc : clean T d) (s : Bool) (i : Fin 6) :
    (∃ x ∈ Ioo (left d s i - span i) (left d s i),
      |choose tail pieces x - outward T s x| < probeError i) ∧
    (∃ y ∈ Ioo (right d s i) (right d s i + span i),
      |choose tail pieces y - outward T s y| < probeError i) := by
  have hw := abs_le.mp (location_close hd s i)
  have hw' := (abs_nonneg _).trans (location_close hd s i)
  constructor
  · refine ray_sample hd hc s i (by ring) ?_
    intro x hx
    refine ⟨?_,Or.inl hx.2⟩
    rw [abs_le]
    rw [mem_Ioo,left,min_def] at hx
    split at hx <;> constructor <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',(sample_table i).1]
  refine ray_sample hd hc s i (by ring) ?_
  intro x hx
  refine ⟨?_,Or.inr hx.1⟩
  rw [abs_le]
  rw [mem_Ioo,right,max_def] at hx
  split at hx <;> constructor <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',(sample_table i).1]

end Wits.Gaussian.V14.Inward.Jumps
end
end
