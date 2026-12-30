/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Suffix
public import Wits.TraceCheck
import WitsBenchmark.V14Names
public import WitsBenchmark.PracGapResidual





/- Source module: PracMarkedStart -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ}

def goal : ℝ := 16694897767
def steps (a z t : ℝ) : ℤ := index z t - index a t
def spacing (a z t : ℝ) := site (steps a z t)

theorem ceiling_value :
    ⌈(10:ℝ)^11*(0.166922311+1/37500)⌉=16694897767 ∧
      (10:ℝ)^11*(0.166922311+1/37500)<goal := by
  rw [Int.ceil_eq_iff];norm_num [goal]

theorem rounded_range (a z t : ℝ) :
    z-a-0.04 < spacing a z t ∧ spacing a z t < z-a+0.04 := by
  have h := abs_lt.mp (gap_error a z t)
  rw [spacing,steps]
  constructor <;> linarith only [h.1,h.2]

theorem rounded_low (hm : site i ≤ z-a) (t : ℝ) : i ≤ steps a z t :=
  adjacent_floor hm t

theorem rounded_high (hm : z-a ≤ site i) (t : ℝ) : steps a z t ≤ i := by
  have h := adjacent_floor (a:=z) (z:=a) (m:=-i) (by
    rw [site,Int.cast_neg];rw [site] at hm;linarith only [hm]) t
  unfold steps;omega

theorem mean_spacing (a z : ℝ) : Integrable (spacing a z) uniform ∧
    (∫ t, spacing a z t ∂uniform) = z-a := by
  have he : spacing a z = fun t => move z t-move a t := by
    funext t;exact Table.delta_site _ _ _
  rw [he];exact ⟨(move_mean z).1.sub (move_mean a).1,(gap_round a z).1⟩

structure Budget (C : ℝ → ℝ) : Prop where
  summable : Integrable C uniform
  below : (∫ t, C t ∂uniform) < goal

variable {C : ℝ → ℝ}

theorem Budget.no_flat (h : Budget C) (hh : ∀ t ∈ Ico (0:ℝ) 1, goal ≤ C t) : False := by
  apply not_le.mpr h.below
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono_ae (integrable_const goal) h.summable (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht
      exact hh t ht))

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedPosition -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ} {C : ℝ → ℝ}

theorem budget_of_upper (hi : Integrable C uniform)
    (hu : (∫ t, C t ∂uniform) ≤ 10^11*(v+1/37500)) (hv : v ≤ 0.166922311) : Budget C :=
  ⟨hi,by linarith only [hu,hv,ceiling_value.2]⟩

theorem zero_index (ht : t ∈ Ico (0:ℝ) 1) : index 0 t = 0 := by
  rw [index,zero_div,zero_add,Int.floor_eq_iff]
  simpa using ht

theorem index_high (ha : a ≤ site i) (ht : t ∈ Ico (0:ℝ) 1) : index a t ≤ i := by
  have hx := rounded_high (a:=0) (z:=a) (i:=i) (by simpa using ha) t
  rwa [steps,zero_index ht,sub_zero] at hx

theorem index_low (ha : site i ≤ a) (ht : t ∈ Ico (0:ℝ) 1) : i ≤ index a t := by
  have hx := rounded_low (a:=0) (z:=a) (i:=i) (by simpa using ha) t
  rwa [steps,zero_index ht,sub_zero] at hx

theorem mark_node (ha : |a| ≤ site i) (ht : t ∈ Ico (0:ℝ) 1) : |index a t| ≤ i := by
  have hh : site (-i) ≤ a := by
    rw [site,Int.cast_neg,mul_neg];exact (abs_le.mp ha).1
  exact abs_le.mpr ⟨index_low hh ht,index_high (abs_le.mp ha).2 ht⟩

theorem mark_meets (ha : a ≤ site i) (hz : -(site i) ≤ z) (ht : t ∈ Ico (0:ℝ) 1) :
    index a t ≤ i ∧ -i ≤ index z t := by
  refine ⟨index_high ha ht,index_low ?_ ht⟩
  rw [site,Int.cast_neg,mul_neg];exact hz

theorem no_marked_node (h : Budget C) (ha : |a| ≤ site i)
    (hr : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ i → r ≤ f a → goal ≤ C t) : f a < r := by
  by_contra! h1
  exact h.no_flat (fun _ ht => hr _ ht (mark_node ha ht) h1)

theorem no_marked_pair (h : Budget C) (ha : site i ≤ a) (hb : a ≤ site j) {q : ℤ}
    (hr : ∀ t ∈ Ico (0:ℝ) 1, i ≤ index a t → index a t ≤ j →
      steps a z t ≤ q → goal ≤ C t) : site q < z-a := by
  by_contra! hx
  exact h.no_flat fun t ht => hr t ht (index_low ha ht) (index_high hb ht) (rounded_high hx t)

end Wits.Gaussian.Local.Marked
end
end

/- Source module: PracMarkedRamp -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i : ℤ} {C : ℝ → ℝ} {A B : ℝ}

def ramp (i : ℤ) (A B d : ℝ) := A+(B-A)*25*(d-site i)

theorem site_step (i : ℤ) : site (i+1)=site i+0.04 := by
  rw [site,site,Int.cast_add,Int.cast_one];ring

theorem ramp_lo (i : ℤ) (A B : ℝ) : ramp i A B (site i)=A := by simp [ramp]
theorem ramp_hi (i : ℤ) (A B : ℝ) : ramp i A B (site (i+1))=B := by
  rw [ramp,site_step];ring

theorem ramp_mean (a z : ℝ) (i : ℤ) (A B : ℝ) :
    Integrable (fun t => ramp i A B (spacing a z t)) uniform ∧
      (∫ t, ramp i A B (spacing a z t) ∂uniform) = ramp i A B (z-a) := by
  have hi : Integrable (fun t => spacing a z t-site i) uniform := (mean_spacing a z).1.sub (integrable_const (site i))
  have hj := hi.const_mul ((B-A)*25)
  refine ⟨(integrable_const A).add hj,?_⟩
  unfold ramp
  rw [integral_add (integrable_const A) hj,integral_const_mul,integral_sub
    (mean_spacing a z).1 (integrable_const (site i)),(mean_spacing a z).2]
  simp only [integral_const,probReal_univ,one_smul]

def PairPrices (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
    ∀ t ∈ Ico (0:ℝ) 1, (steps a z t=i → A ≤ C t) ∧ (steps a z t=i+1 → B ≤ C t)

theorem Budget.ramp (hc : Budget C) (h1 : site i ≤ z-a) (h2 : z-a ≤ site (i+1))
    (hp : PairPrices C a z i A B) : Marked.ramp i A B (z-a) < goal := by
  obtain ⟨h3,h4⟩ := ramp_mean a z i A B
  rw [← h4]
  refine lt_of_le_of_lt (integral_mono_ae h3 hc.summable ?_) hc.below
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht
  have hl := rounded_low h1 t
  have hu := rounded_high h2 t
  change Marked.ramp i A B (site (steps a z t)) ≤ _
  rcases (show steps a z t=i ∨ steps a z t=i+1 by omega) with h|h
  · rw [h,ramp_lo];exact (hp t ht).1 h
  rw [h,ramp_hi];exact (hp t ht).2 h

end Wits.Gaussian.Local.Marked
end
end
