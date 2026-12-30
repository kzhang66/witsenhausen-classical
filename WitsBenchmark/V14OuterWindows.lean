/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterArc_M



/- Source module: V14OuterWide13Geometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Wide13

def constant (i : Fin 13) := (cells i).headD []
def location (i : Fin 14) := curve (cuts i)
def value (i : Fin 13) := curve (constant i)

theorem nominal_width {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 13) :
    6.58 < location i.succ t - location i.castSucc t := by
  have hc : ∀ (i : Fin 13), lower phaseB 7500 65800 (minus (cuts i.succ) (cuts i.castSucc)) = true := by
    decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem nominal_gap {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 12) :
    6.53 < value i.succ t - value i.castSucc t := by
  have hc : ∀ i : Fin 12, lower phaseB 7500 65300
      (minus (constant i.succ) (constant i.castSucc)) = true := by decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem outer_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 2)) (m:=318240) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 2)) (D:=[]) (m:=-321195) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 11)) (D:=[]) (m:=318240) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 11)) (m:=-321195) ht (by decide +kernel)
  change (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem last_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 1)) (m:=402120) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 1)) (D:=[]) (m:=-405310) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 12)) (D:=[]) (m:=402120) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 12)) (m:=-405310) ht (by decide +kernel)
  change (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem outer_gaps {t : ℝ} (ht : |t| ≤ 0.75) :
    (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t) := by
  have h0 := lower13 (C:=(constant 1)) (D:=(constant 0)) (m:=86500) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=(constant 11)) (m:=86500) ht (by decide +kernel)
  have h2 := lower13 (C:=(constant 2)) (D:=(constant 1)) (m:=80700) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 11)) (D:=(constant 10)) (m:=80700) ht (by decide +kernel)
  change (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t)
  unfold value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem end_values {t : ℝ} (ht : |t| ≤ 0.75) :
    (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t) := by
  have h0 := lower13 (C:=[]) (D:=(constant 0)) (m:=445600) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=[]) (m:=445600) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 1)) (D:=(constant 0)) (m:=0) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 12)) (D:=(cuts 12)) (m:=0) ht (by decide +kernel)
  change (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

end Wide13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterWindows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

structure Window where
  l₀ : ℝ
  h₀ : ℝ
  l₁ : ℝ
  h₁ : ℝ

def Window.range (w : Window) (t : ℝ) :=
  Icc ((1-t)*w.l₀+t*w.l₁) ((1-t)*w.h₀+t*w.h₁)

def Window.fits (w : Window) (u v : ℝ) : Prop :=
  u ∈ Icc w.l₀ w.h₀ ∧ v ∈ Icc w.l₁ w.h₁

def Window.short (w : Window) (d : ℝ) : Prop :=
  w.h₀-w.l₀ ≤ d ∧ w.h₁-w.l₁ ≤ d

def Window.right (w z : Window) (d : ℝ) : Prop :=
  d ≤ z.l₀-w.h₀ ∧ d ≤ z.l₁-w.h₁

def Window.size (w : Window) := |w.l₀| + |w.h₀| + |w.l₁| + |w.h₁|

variable {w z : Window} {d u v t : ℝ}

theorem Window.size_nonneg (w : Window) : 0 ≤ w.size := by unfold size;positivity

theorem Window.bounded (hs : w.fits u v) : |u| ≤ w.size ∧ |v-u| ≤ w.size := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hs
  unfold size
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith [le_abs_self w.h₀,le_abs_self w.h₁,
    neg_le_abs w.l₀,neg_le_abs w.l₁,abs_nonneg w.l₀,abs_nonneg w.l₁,
    abs_nonneg w.h₀,abs_nonneg w.h₁]

theorem Window.between (hs : w.fits u v) (ht : t ∈ Icc (0:ℝ) 1) :
    u+t*(v-u) ∈ w.range t := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hs
  have hl := segment_gap (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) ht
  have hr := segment_gap (sub_nonneg.mpr hu') (sub_nonneg.mpr hv') ht
  constructor <;> linarith only [hl,hr]

theorem Window.radius (hs : w.short d) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ m, ∀ u ∈ w.range t, |u-m| ≤ d/2 := by
  let a := (1-t)*w.l₀+t*w.l₁
  let b := (1-t)*w.h₀+t*w.h₁
  have he : b-a ≤ d := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hs.2 ht.1]
  refine ⟨(a+b)/2,?_⟩
  intro u hu
  change u ∈ Icc a b at hu
  have hh {u a b : ℝ} (ha : a ≤ u) (hb : u ≤ b) (hd : b-a ≤ d) : |u-(a+b)/2| ≤ d/2 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hd]
  exact hh hu.1 hu.2 he

theorem Window.separated (hr : w.right z d ∨ z.right w d) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ w.range t) (hv : v ∈ z.range t) : d ≤ |v-u| := by
  rcases hr with hr|hr
  · exact ((segment_gap hr.1 hr.2 ht).trans (sub_le_sub hv.1 hu.2)).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact ((segment_gap hr.1 hr.2 ht).trans (sub_le_sub hu.1 hv.2)).trans (le_abs_self _)

variable {ι : Type} [Fintype ι] {μ : Measure ℝ} {ν : ι → Measure ℝ}
    {U T : ℝ → ℝ} {D : ι → ι → ℝ} {W : ι → ℝ} {B : ι → Window}

structure Partition (μ : Measure ℝ) (ν : ι → Measure ℝ) (U T : ℝ → ℝ)
    (B : ι → Window) (D : ι → ι → ℝ) (W : ι → ℝ) : Prop where
  split : μ = ∑ i, ν i
  positive : ∀ i, ν i ≠ 0
  initial : Measurable U
  finalSignal : Measurable T
  fits : ∀ i, ∀ᵐ x ∂ν i, (B i).fits (U x) (T x)
  narrow : ∀ i, (B i).short (W i)
  distant : ∀ i j, j ≠ i → 5.39 ≤ D i j ∧
    ((B i).right (B j) (D i j) ∨ (B j).right (B i) (D i j))
  widths : ∀ i, W i = 0.42 ∨ W i = 0.52

theorem Partition.cap (h : Partition μ ν U T B D W) (i : ι) :
    ∀ᵐ x ∂ν i, |U x| ≤ 1+∑ j, (B j).size ∧ |T x-U x| ≤ 1+∑ j, (B j).size := by
  have hs : (B i).size ≤ 1+∑ j, (B j).size :=
    (Finset.single_le_sum (f:=fun j => (B j).size) (fun _ _ => Window.size_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact (h.fits i).mono fun _ hx =>
    ⟨(Window.bounded hx).1.trans hs,(Window.bounded hx).2.trans hs⟩

end Wits.Gaussian.V14.Outer
end
end
