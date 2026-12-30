/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Projection
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterEndpoints

public import WitsBenchmark.V14OuterGapSwitch
public import WitsBenchmark.V14OuterFold13
public import WitsBenchmark.V14OuterPressure
public import Wits.Central
public import Wits.Projection

public import WitsBenchmark.V14OuterSelected

public import WitsBenchmark.V14OuterTraces12

public import WitsBenchmark.V14TrialSeries









public import WitsBenchmark.V14OuterLimits
public import WitsBenchmark.V14OuterExcessDebit

public import WitsBenchmark.V14OuterNominalStart




/- Source module: V14OuterRestricted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {T h : ℝ → ℝ} {D : Set ℝ}

theorem scale_prod (μ : Measure ℝ) (c : ENNReal) :
    (c • μ).prod noise = c • μ.prod noise := by
  ext A hA
  rw [Measure.prod_apply hA,Measure.smul_apply,Measure.prod_apply hA,lintegral_smul_measure]

theorem normalized_cost (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ)
    (T h : ℝ → ℝ) (c : ENNReal) :
    J (c • μ) K T h = c.toReal * J μ K T h := by
  rw [J,J,scale_prod,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul]
  ring

theorem finite_refit (hp : p.source D ≠ 0)
    (ht : Admissible (p.source.restrict D) T h) (K : ℝ) :
    fittedJ (p.source.restrict D) K T ≤ J (p.source.restrict D) K T h := by
  let c := (p.source D)⁻¹
  have hc : 0 < c.toReal := by
    unfold c
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hp (measure_ne_top _ _))
  have he : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hp
  letI := cond_isProbabilityMeasure hp
  have ha : Admissible (ProbabilityTheory.cond p.source D) T h := by
    refine ⟨ht.sig,ht.recv,ht.effort.smul_measure he,?_⟩
    rw [ProbabilityTheory.cond,scale_prod]
    exact ht.est.smul_measure he
  have hx : Integrable (fun x : ℝ => x^2) (ProbabilityTheory.cond p.source D) :=
    p.source_moment.1.integrableOn.smul_measure he
  have hh := refit hx ha K
  change J (c • p.source.restrict D) K T (post ((c • p.source.restrict D).map T)) ≤
    J (c • p.source.restrict D) K T h at hh
  have hz : post ((c • p.source.restrict D).map T) = post ((p.source.restrict D).map T) := by
    funext y
    rw [Measure.map_smul _ ht.sig.aemeasurable, post, post, M, M, Z, Z, integral_smul_measure, integral_smul_measure,
      smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc.ne']
  rw [normalized_cost,normalized_cost,hz] at hh
  exact le_of_mul_le_mul_left hh hc

end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterRetained13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

structure Traces (p : Parameters) (c : Cut → ℝ) (u l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ x ∂laws p c i, T x ∈ Icc (l i) (h i)
  width : ∀ i, h i-l i ≤ if i = 0 ∨ i = 12 then 0.52 else 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 10 → u i-0.57 ≤ l i ∧ h i ≤ u i+0.57
  left : Incident p (-c 2) (-l 2) (-h 1) 7.84
  right : Incident p (c 11) (h 10) (l 11) 7.84
  first : h 0 ≤ u 0 ∨ TailGap p (-c 2) (-c 1) (l 1 - h 0)
  last : u 12 ≤ l 12 ∨ TailGap p (c 11) (c 12) (l 12 - h 11)

theorem of_traces (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (ht : Traces p c (centers P t) l h T) : Candidate p c (centers P t) l h T := by
  have hd := hf.cuts _ hc
  have hr := second_coordinates hd
  have ha := ht.left.gap13 hp hr.1.1
  have hb := ht.right.gap13 hp hr.2.1
  have hw₁ := ht.width 1
  have hw₂ := ht.width 11
  rw [if_neg (by decide)] at hw₁ hw₂
  have hl : 7.40 ≤ l 1-h 0 ∧
      (7.80 ≤ l 1-h 0 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) := by
    rcases ht.first with h₀|h₀
    · have hx := hc.2.2 2
      rw [coord,show displacement 2 = 350 by decide] at hx
      push_cast at hx
      have he : 7.80 < l 1-h 0 := by linarith only [(abs_le.mp hx).1,h₀,hf.synthetic.1,ha.2,hw₁]
      exact ⟨by linarith only [he],Or.inl he.le⟩
    · exact left_tail hp hd h₀
  have hh : 7.40 ≤ l 12-h 11 ∧
      (7.80 ≤ l 12-h 11 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100) := by
    rcases ht.last with h₀|h₀
    · have hx := hc.2.2 11
      rw [coord,show displacement 11 = 350 by decide] at hx
      push_cast at hx
      have he : 7.80 < l 12-h 11 := by linarith only [(abs_le.mp hx).2,h₀,hf.synthetic.2,hb.2,hw₂]
      exact ⟨by linarith only [he],Or.inl he.le⟩
    · exact right_tail hp hd h₀
  exact ⟨ht.measurable,ht.range,ht.width,ht.inner,⟨by linarith only [ha.1],hb.1.le⟩,
    ⟨hl.1,hh.1⟩,hl.2,hh.2⟩

theorem from_traces (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (hs : Traces p c (centers P t) l h T) : Curvature p (piecewise P t a c) T :=
  from_family hp hf hc (of_traces hp hf hc hs)

theorem wide_traces {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Traces p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) l h T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply from_traces hp (Wide13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem local_traces {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Traces p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) l h T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply from_traces hp (Local13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterRays12_M -/
@[expose] public section

/-! ### V14OuterRays12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve
variable {p : Parameters} {c : Cut → ℝ} {T : ℝ → ℝ} {x : ℝ}

theorem rays (hx : |x| ≤ phaseA.value) (hc : Moved c x)
    (q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-Arc.value 2 x))
    (t : Ray p T (c 9) (c 10) (c 11) (Arc.value 9 x))
    (he : q.Last12 (-Arc.value 0 x) (-c 0)) (he' : t.Last12 (Arc.value 11 x) (c 12))
    (ht : Measurable T) (hm : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 8 →
      Core (laws p c i) T (Arc.value i x)) :
    ∃ l h, Traces p c x l h T := by
  have hs := second_coordinates hx hc
  obtain ⟨a,b,ha,hb₁,hg⟩ := q.last12 he
  obtain ⟨u,v,hu,hv,hg'⟩ := t.last12 he'
  have hcore : ∀ i : Cell, ∃ l h, 3 ≤ i.val → i.val ≤ 8 →
      (∀ᵐ y ∂laws p c i, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧
      Arc.value i x-0.57 ≤ l ∧ h ≤ Arc.value i x+0.57 := by
    intro i
    by_cases h : 3 ≤ i.val ∧ i.val ≤ 8
    · obtain ⟨l,h,hh⟩ := (hm i h.1 h.2).band
      exact ⟨l,h,fun _ _ => hh⟩
    exact ⟨0,0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose l h hh using hcore
  let low : Cell → ℝ := ![-b, -q.g q.z, -q.f (-c 2), l 3, l 4, l 5, l 6, l 7, l 8, t.f (c 9), t.g (c 10), u]
  let high : Cell → ℝ := ![-a, -q.g (-c 2), -q.f (-c 3), h 3, h 4, h 5, h 6, h 7, h 8, t.f (c 10), t.g t.z, v]
  refine ⟨low,high,ht,?_,?_,?_,?_,t.incident (retained12 le_rfl),?_,hg'⟩
  · intro i
    fin_cases i
    · exact ha.left p
    · exact q.penultimate.left p
    · exact q.previous.left p
    · exact (hh 3 (by decide) (by decide)).1
    · exact (hh 4 (by decide) (by decide)).1
    · exact (hh 5 (by decide) (by decide)).1
    · exact (hh 6 (by decide) (by decide)).1
    · exact (hh 7 (by decide) (by decide)).1
    · exact (hh 8 (by decide) (by decide)).1
    · exact t.previous.right p
    · exact t.penultimate.right p
    · exact hu.right p
  · intro i
    fin_cases i
    · change -a - -b ≤ 0.42
      linarith only [hb₁]
    · change -q.g (-c 2) - -q.g q.z ≤ 0.42
      linarith only [q.width]
    · change -q.f (-c 3) - -q.f (-c 2) ≤ 0.42
      linarith only [q.narrow]
    · exact (hh 3 (by decide) (by decide)).2.1
    · exact (hh 4 (by decide) (by decide)).2.1
    · exact (hh 5 (by decide) (by decide)).2.1
    · exact (hh 6 (by decide) (by decide)).2.1
    · exact (hh 7 (by decide) (by decide)).2.1
    · exact (hh 8 (by decide) (by decide)).2.1
    · exact t.narrow
    · exact t.width
    · exact hv
  · intro i h₁ h₂
    fin_cases i
    · exact False.elim (by nlinarith)
    · exact False.elim (by grind)
    · change Arc.value 2 x-0.57 ≤ -q.f (-c 2) ∧ -q.f (-c 3) ≤ Arc.value 2 x+0.57
      constructor <;> linarith only [q.close.1,q.close.2]
    · exact (hh 3 (by decide) (by decide)).2.2
    · exact (hh 4 (by decide) (by decide)).2.2
    · exact (hh 5 (by decide) (by decide)).2.2
    · exact (hh 6 (by decide) (by decide)).2.2
    · exact (hh 7 (by decide) (by decide)).2.2
    · exact (hh 8 (by decide) (by decide)).2.2
    · exact t.close
    · exact False.elim (by norm_num at h₁ h₂)
    · exact False.elim (by norm_num at h₁ h₂)
  · change Incident p (-c 2) (- -q.f (-c 2)) (- -q.g (-c 2)) 7.18
    rw [neg_neg,neg_neg];exact q.incident (retained12 le_rfl)
  · change -a ≤ Arc.value 0 x ∨ 7.35 ≤ -q.g q.z - -a
    rw [neg_sub_neg]
    exact hg.imp_left (fun h => by linarith only [h])

end Rows.Twelve

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterRays13 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {p : Parameters} {c : Cut → ℝ} {T : ℝ → ℝ} {A : Cell → ℝ}

theorem rays (hp : p.σ = 5) (hc : Cuts c)
    (q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-A 2))
    (t : Ray p T (c 10) (c 11) (c 12) (A 10))
    (he : q.Last13 (-A 0) (-c 0)) (he' : t.Last13 (A 12) (c 13))
    (ht : Measurable T) (hm : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 →
      Core (laws p c i) T (A i)) :
    ∃ l h, Traces p c A l h T := by
  have hs := second_coordinates hc
  have hb := final_coordinates hc
  obtain ⟨a,b,ha,hb₁,hg⟩ := q.last13 he hp hs.1 hb.1
  obtain ⟨u,v,hu,hv,hg'⟩ := t.last13 he' hp hs.2 hb.2
  have hcore : ∀ i : Cell, ∃ l h, 3 ≤ i.val → i.val ≤ 9 →
      (∀ᵐ y ∂laws p c i, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧
      A i-0.57 ≤ l ∧ h ≤ A i+0.57 := by
    intro i
    by_cases h : 3 ≤ i.val ∧ i.val ≤ 9
    · obtain ⟨l,h,hh⟩ := (hm i h.1 h.2).band
      exact ⟨l,h,fun _ _ => hh⟩
    exact ⟨0,0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose l h hh using hcore
  let low : Cell → ℝ := ![-b, -q.g q.z, -q.f (-c 2), l 3, l 4, l 5, l 6, l 7, l 8, l 9, t.f (c 10), t.g (c 11), u]
  let high : Cell → ℝ := ![-a, -q.g (-c 2), -q.f (-c 3), h 3, h 4, h 5, h 6, h 7, h 8, h 9, t.f (c 11), t.g t.z, v]
  refine ⟨low,high,ht,?_,?_,?_,?_,t.incident (retained13 hs.2 le_rfl),?_,hg'⟩
  · intro i
    fin_cases i
    · exact ha.left p
    · exact q.penultimate.left p
    · exact q.previous.left p
    · exact (hh 3 (by decide) (by decide)).1
    · exact (hh 4 (by decide) (by decide)).1
    · exact (hh 5 (by decide) (by decide)).1
    · exact (hh 6 (by decide) (by decide)).1
    · exact (hh 7 (by decide) (by decide)).1
    · exact (hh 8 (by decide) (by decide)).1
    · exact (hh 9 (by decide) (by decide)).1
    · exact t.previous.right p
    · exact t.penultimate.right p
    · exact hu.right p
  · intro i
    fin_cases i
    · change -a - -b ≤ 0.52
      linarith only [hb₁]
    · change -q.g (-c 2) - -q.g q.z ≤ 0.42
      linarith only [q.width]
    · change -q.f (-c 3) - -q.f (-c 2) ≤ 0.42
      linarith only [q.narrow]
    · exact (hh 3 (by decide) (by decide)).2.1
    · exact (hh 4 (by decide) (by decide)).2.1
    · exact (hh 5 (by decide) (by decide)).2.1
    · exact (hh 6 (by decide) (by decide)).2.1
    · exact (hh 7 (by decide) (by decide)).2.1
    · exact (hh 8 (by decide) (by decide)).2.1
    · exact (hh 9 (by decide) (by decide)).2.1
    · exact t.narrow
    · exact t.width
    · exact hv
  · intro i h₁ h₂
    fin_cases i
    · exact False.elim (by nlinarith)
    · exact False.elim (by grind)
    · change A 2-0.57 ≤ -q.f (-c 2) ∧ -q.f (-c 3) ≤ A 2+0.57
      constructor <;> linarith only [q.close.1,q.close.2]
    · exact (hh 3 (by decide) (by decide)).2.2
    · exact (hh 4 (by decide) (by decide)).2.2
    · exact (hh 5 (by decide) (by decide)).2.2
    · exact (hh 6 (by decide) (by decide)).2.2
    · exact (hh 7 (by decide) (by decide)).2.2
    · exact (hh 8 (by decide) (by decide)).2.2
    · exact (hh 9 (by decide) (by decide)).2.2
    · exact t.close
    · exact False.elim (by norm_num at h₁ h₂)
    · exact False.elim (by norm_num at h₁ h₂)
  · change Incident p (-c 2) (- -q.f (-c 2)) (- -q.g (-c 2)) 7.84
    rw [neg_neg,neg_neg];exact q.incident (retained13 hs.1 le_rfl)
  · change -a ≤ A 0 ∨ TailGap p (-c 2) (-c 1) (-q.g q.z - -a)
    rw [neg_sub_neg]
    exact hg.imp_left (fun h => by linarith only [h])

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V14OuterDebit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {L : ℝ} {U T : ℝ → ℝ}

def path (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (a : ℝ) :=
  fittedJ (p.source.restrict (Icc (-L) L)) 0.04 (along U T a)

def norm (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :=
  Real.sqrt (∫ x in Icc (-L) L, (T x-U x)^2 ∂p.source)

theorem norm_sq (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :
    (norm p L U T)^2 = ∫ x in Icc (-L) L, (T x-U x)^2 ∂p.source :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

def Curved (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :=
  Variation.Curvature (path p L U T) (0.08*(norm p L U T)^2)

theorem twelve (h : Rows.Twelve.Curvature p U T) : Curved p 44 U T := by
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := h a ha
  refine ⟨h₁,h₂,?_⟩
  rw [norm_sq]
  unfold path
  linarith only [h₃]

theorem thirteen (h : Rows.Thirteen.Curvature p U T) : Curved p 49.4 U T := by
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := h a ha
  refine ⟨h₁,h₂,?_⟩
  rw [norm_sq]
  unfold path
  linarith only [h₃]

structure Gram (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (j u v V A dc ζ : ℝ) : Prop where
  forms : ∃ B M g : ℝ, g^2 ≤ M ∧ 0.020*u^2+0.063*v^2 ≤ B-M/(0.04-0.008) ∧
    j+B-5.6*A*V-dc*ζ*V ≤ path p L U T 0 ∧ -2*(A+g)*norm p L U T ≤ deriv (path p L U T) 0

variable {j I u v V A dc ζ η β δ ε : ℝ}

theorem lower (h : Curved p L U T) (hg : Gram p L U T j u v V A dc ζ) :
    j+0.020*u^2+0.063*v^2+0.008*(norm p L U T)^2-5.6*A*V-2*A*norm p L U T-dc*ζ*V ≤
      fittedJ (p.source.restrict (Icc (-L) L)) 0.04 T := by
  obtain ⟨_,_,_,hg',hb,hl,hs⟩ := hg.forms
  have h₁ := Variation.moving_gram h (by norm_num : (0.008:ℝ) < 0.04) hg' hb hl hs
  rw [path,show along U T 1 = T by ext; simp [along]] at h₁
  exact h₁

theorem energy (h : Curved p L U T) (hg : Gram p L U T j u v V A dc ζ)
    (he : V^2 = u^2+v^2) (ha : A^2 = η^2+2.3*β^2*V)
    (hε : 4920*η^2+(11316*β^2+dc*ζ)^2/0.004 ≤ ε)
    (hu : fittedJ (p.source.restrict (Icc (-L) L)) 0.04 T ≤ p.optimum+δ) :
    I-p.optimum+Switches.energy u v (norm p L U T) ≤ I-j+ε+δ := by
  have hl := lower h hg
  let W := norm p L U T
  change I-p.optimum+Switches.energy u v W ≤ _
  unfold Switches.energy W
  ring_nf at hε
  linarith only [he,ha,hε,hu,hl,sq_nonneg (0.002*V-2.8*A),
    sq_nonneg (0.001*norm p L U T-A),sq_nonneg (0.002*V-(11316*β^2+dc*ζ))]

end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterComparison -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit

variable {p : Parameters} {T h U : ℝ → ℝ} {L A j I u v dc ζ η δ ε : ℝ}

theorem restricted (p : Parameters) (hL : 0 < L) :
    p.source (Icc (-L) L) ≠ 0 := by
  intro hn
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos hn
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hh
  linarith only [hh,hL]

structure Costs (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (j u v dc ζ η δ : ℝ) : Prop where
  lift : ∃ A, A^2 = η^2+2.3*(5e-11)^2*Real.sqrt (u^2+v^2) ∧
    Gram p L U T j u v (Real.sqrt (u^2+v^2)) A dc ζ
  receiver : ∃ h, Admissible (p.source.restrict (Icc (-L) L)) T h ∧
    J (p.source.restrict (Icc (-L) L)) 0.04 T h ≤ p.optimum+δ

theorem Costs.bound (hh : Costs p L U T j u v dc ζ η δ) (hL : 0 < L) (hc : Curved p L U T)
    (hε : 4920*η^2+(11316*(5e-11)^2+dc*ζ)^2/0.004 ≤ ε) :
    I-p.optimum+Switches.energy u v (norm p L U T) ≤ I-j+ε+δ := by
  obtain ⟨_,ha,hg⟩ := hh.lift
  obtain ⟨_,ht,hu⟩ := hh.receiver
  exact energy hc hg (Real.sq_sqrt (by positivity)) ha hε
    ((finite_refit (restricted p hL) ht _).trans hu)

theorem Costs.twelve (hh : Costs p 44 U T j u v 1.35 1e-11 1e-12 δ)
    (hc : Rows.Twelve.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 44 U T) ≤ I-j+6e-20+δ :=
  hh.bound (by norm_num) (Debit.twelve hc) Switches.phase_budget.1

theorem Costs.wide (hh : Costs p 49.4 U T j u v 1.5 3e-12 3e-12 δ)
    (hc : Rows.Thirteen.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 49.4 U T) ≤ I-j+6e-20+δ :=
  hh.bound (by norm_num) (Debit.thirteen hc) Switches.phase_budget.2.1

theorem Costs.local_family (hh : Costs p 49.4 U T j u v 1.5 1e-14 1e-14 δ)
    (hc : Rows.Thirteen.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 49.4 U T) ≤ I-j+7e-25+δ :=
  hh.bound (by norm_num) (Debit.thirteen hc) Switches.phase_budget.2.2

end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterRays -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows
variable {p : Parameters} {T : ℝ → ℝ} {θ I j u v δ : ℝ}

namespace Twelve
variable {c : Cut → ℝ}

def Eligible (p : Parameters) (c : Cut → ℝ) (x : ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧
  (∀ i : Cell, 3 ≤ i.val → i.val ≤ 8 → Core (laws p c i) T (Arc.value i x)) ∧
  ∃ q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-Arc.value 2 x),
  ∃ t : Ray p T (c 9) (c 10) (c 11) (Arc.value 9 x),
    q.Last12 (-Arc.value 0 x) (-c 0) ∧ t.Last12 (Arc.value 11 x) (c 12)

theorem Eligible.arc (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel) :
    Curvature p (piecewise n c (2*θ/3.29462462351828166-1)) T := by
  obtain ⟨ht,hm,q,t,hq,hv⟩ := hs
  obtain ⟨_,_,hr⟩ := rays (phase_ellipse hθ he) hc q t hq hv ht hm
  exact arc_traces hp hθ he hc hr n

theorem compare_arc (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel) :
    let P := piecewise n c (2*θ/3.29462462351828166-1)
    Debit.Costs p 44 P T j u v 1.35 1e-11 1e-12 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 44 P T) ≤ I-j+6e-20+δ :=
  fun hh => hh.twelve (hs.arc hp hθ he hc n)

end Twelve

namespace Thirteen
variable {c : Cut → ℝ}

def Eligible (p : Parameters) (c : Cut → ℝ) (A : Cell → ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧
  (∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 → Core (laws p c i) T (A i)) ∧
  ∃ q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-A 2),
  ∃ t : Ray p T (c 10) (c 11) (c 12) (A 10),
    q.Last13 (-A 0) (-c 0) ∧ t.Last13 (A 12) (c 13)

theorem Eligible.fold {P : Cell → Polynomial} {s : ℝ} {a : Cut → ℝ}
    (hp : p.σ = 5) (hf : Family P s a) (hc : Moved c a)
    (hs : Eligible p c (centers P s) T) : Curvature p (piecewise P s a c) T := by
  obtain ⟨ht,hm,q,t,hq,hv⟩ := hs
  obtain ⟨_,_,hr⟩ := rays hp (hf.cuts _ hc) q t hq hv ht hm
  exact from_traces hp hf hc hr

theorem Eligible.wide (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Eligible p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply hs.fold hp (Wide13.family _) hc
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem Eligible.local_family (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Eligible p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply hs.fold hp (Local13.family _) hc
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

theorem compare_wide (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Eligible p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) T) :
    let P := piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c
    Debit.Costs p 49.4 P T j u v 1.5 3e-12 3e-12 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 49.4 P T) ≤ I-j+6e-20+δ :=
  fun hh => hh.wide (hs.wide hp hθ hc)

theorem compare_local (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.002)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Eligible p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) T) :
    let P := piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c
    Debit.Costs p 49.4 P T j u v 1.5 1e-14 1e-14 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 49.4 P T) ≤ I-j+7e-25+δ :=
  fun hh => hh.local_family (hs.local_family hp (by linarith) hc)

end Thirteen
end Rows

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterCharge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters
variable {p : Parameters} {r z d b f a g : ℝ}

theorem fine (hp : dens p z ≤ f) (hd : 0 ≤ d)
    (hb : (49.4-z)*z/25 = b) (hb' : 0 ≤ b)
    (ha : a ≤ Real.exp (-b)) (he : (1+b)*a ≤ 1) :
    charge p z d ≤ 0.08*d*f*(25/z)^2*(1-(1+b)*a) := by
  have hn : 0 ≤ dens p z := gaussianPDFReal_nonneg ..
  unfold charge
  rw [hb]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ha (by positivity)) _) (by positivity))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (sq_nonneg _)) (sub_nonneg.mpr he))

theorem limit47 (hp : p.σ = 5) : 2*charge p 47 13.6 + 4.394e-23 < 3.06e-21 := by
  have h : (0.01097:ℝ) ≤ Real.exp (-4.512) := by
    have hi := exp_floor (-9024000) 10970000000000 (by decide +kernel)
    norm_num at hi ⊢
    exact hi
  have he := fine (dens47 hp) (by norm_num : (0:ℝ) ≤ 13.6) (by norm_num)
    (by norm_num) h (by norm_num)
  linarith only [he]

theorem limit485 (hp : p.σ = 5) : 2*charge p 48.5 11.2 + 4.394e-23 < 1.18e-22 := by
  have h : (0.1744:ℝ) ≤ Real.exp (-1.746) := by
    have hi := exp_floor (-3492000) 174400000000000 (by decide +kernel)
    norm_num at hi ⊢
    exact hi
  have he := fine (dens485 hp) (by norm_num : (0:ℝ) ≤ 11.2) (by norm_num)
    (by norm_num) h (by norm_num)
  linarith only [he]

theorem mills (hp : p.σ = 5) (hr : r ≤ 49.4) :
    r*(Q p r-Q p 49.4) ≤ 25*dens p r := by
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => (-25)*dens p y) (x*dens p x) x := by
    convert (source_d hp x).const_mul (-25) using 1
    ring
  have hh : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
    rfl
  rw [←hh,mul_comm,←smul_eq_mul,←setIntegral_const,integrate_density p _ hr]
  have hi : IntervalIntegrable (fun x => x*dens p x) volume r 49.4 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine le_trans (b:=∫ x in r..49.4, x*dens p x)
    (intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _) hi ?_) ?_
  · intro x hx
    exact mul_le_mul_of_nonneg_right hx.1 (gaussianPDFReal_nonneg ..)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  linarith only [show 0 ≤ dens p 49.4 from gaussianPDFReal_nonneg ..]

theorem small (hp : p.σ = 5) (hr : 40.36 ≤ r) : Q p r ≤ 3.54e-16 := by
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p 40.36 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  have h₃ : Q p r ≤ Q p 40.36 := measureReal_mono (Ioi_subset_Ioi hr)
  linarith only [h₁,h₂,h₃,mills hp (by norm_num : (40.36:ℝ) ≤ 49.4),dens4036 hp]
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Floor_M -/
@[expose] public section

/-! ### V14OuterE22Floor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Lift13
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ : ℝ}

def span : Fin 11 → ℤ := ![40378,31978,24175,16878,9969,3300,9969,16878,24175,31978,40378]
def floorD : Fin 11 → ℤ :=
  ![6759277513,1285584462573633,8221028728143627264,3287787649637062017024,
    134280829792911613755392,788200557181704521908224,134280829792911613755392,
    3287787649637062017024,8221028728143627264,1285584462573633,6759277513]
def exponentD (i : Fin 11) : ℤ := -((span i)^2+99)/100

theorem check_span : ∀ i : Fin 11,
    Outer.lower phaseB 7500 (-10*span i) (minus (cuts (free i)) []) = true ∧
    Outer.lower phaseB 7500 (-10*span i) (minus [] (cuts (free i))) = true := by decide +kernel

theorem check_floor : ∀ i : Fin 11,
    100*exponentD i ≤ -(span i)^2 ∧ 0 ≤ Gap.Lift.e (exponentD i) ∧
    floorD i * 1000000000000000^4 ≤ (unitsH:ℤ)*(Gap.Lift.e (exponentD i))^4 := by decide +kernel

theorem interval (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    |refcut θ (free i)| ≤ (span i:ℝ)/1000 := by
  have h₁ := lower13 (small_argument hθ) (check_span i).1
  have h₂ := lower13 (small_argument hθ) (check_span i).2
  rw [show curve [] (argument θ) = 0 from rfl] at h₁ h₂
  change |curve (cuts (free i)) (argument θ)| ≤ _
  push_cast at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

theorem floor_lower (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    (floorD i:ℝ)/(unitsH:ℝ) ≤ Real.exp (-((refcut θ (free i))^2)/50) := by
  have hk := (Int.cast_le (R:=ℝ)).mpr (check_floor i).1
  have hn := (Int.cast_le (R:=ℝ)).mpr (check_floor i).2.1
  have hc := (Int.cast_le (R:=ℝ)).mpr (check_floor i).2.2
  push_cast at hk hn hc
  have hh := pow_le_pow_left₀ (div_nonneg hn (by norm_num : (0:ℝ) ≤ 1000000000000000))
    (Gap.Lift.down (exponentD i)) 4
  rw [←Real.exp_nat_mul,div_pow] at hh
  push_cast at hh
  refine le_trans ?_ (hh.trans (Real.exp_le_exp.mpr ?_))
  · rw [div_le_div_iff₀ units_positive (by positivity)]
    linarith only [hc]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (interval hθ i) 2
  rw [sq_abs] at hs
  linarith only [hk,hs]

theorem priced (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    massUnit p*(floorD i:ℝ) ≤ dens p (refcut θ (free i)) := by
  have h := dens_change hp 0 (refcut θ (free i))
  rw [zero_add,mul_zero,zero_mul,zero_add] at h
  have hh := mul_le_mul_of_nonneg_right (floor_lower hθ i)
    (show 0 ≤ dens p 0 from gaussianPDFReal_nonneg ..)
  rw [h,massUnit]
  exact le_trans (le_of_eq (by ring)) hh
end Debit.Lift13

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterEnergy -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {θ z d I j w : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ}

def anchorSignal (θ : ℝ) (c : Cut → ℝ) := piecewise cells (argument θ) (refcut θ) c

def total (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (w : ℝ) :=
  1e-7*(θ-phase)^2+Switches.energy (part p θ c false) (part p θ c true) w

theorem budget (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ht : Eligible p c (centers cells (argument θ)) T)
    (hh : Costs p 49.4 (anchorSignal θ c) T j (part p θ c false) (part p θ c true)
      1.5 1e-14 1e-14 (2*charge p z d))
    (hj : I-4.324e-23+1e-7*(θ-phase)^2 ≤ j) :
    I-p.optimum+total p θ c (norm p 49.4 (anchorSignal θ c) T) ≤
      2*charge p z d + 4.394e-23 := by
  have he : I-p.optimum+Switches.energy (part p θ c false) (part p θ c true)
      (norm p 49.4 (anchorSignal θ c) T) ≤ I-j+7e-25+2*charge p z d :=
    compare_local hp (θ:=θ) (hθ.trans (by norm_num)) hc ht hh
  unfold total
  linarith only [he,hj]

theorem drop_term (hi : p.optimum ≤ I)
    (h : I-p.optimum+total p θ c w ≤ 2*charge p z d + 4.394e-23) :
    total p θ c w ≤ 2*charge p z d + 4.394e-23 := by
  linarith only [h,hi]

theorem growth (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (w : ℝ)
    (c : Cut → ℝ) (i : Fin 11) :
    0.06*5.53e-16*(diffcut c θ i)^2 ≤ total p θ c w := by
  unfold total Switches.energy
  linarith only [part_cost hp hθ c i,sq_nonneg (θ-phase),sq_nonneg w]

theorem initial (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (h : total p θ c w ≤ 2*charge p 47 13.6 + 4.394e-23) :
    |θ-phase| < 1.76e-7 ∧ (∀ i : Fin 11, |diffcut c θ i| < 0.00965) ∧ |w| < 6.63e-10 := by
  have hh := h.trans_lt (limit47 hp)
  have hg (i : Fin 11) := (growth hp hθ w c i).trans_lt hh
  unfold total Switches.energy at hh
  have hm : 1e-7*(θ-phase)^2+0.007*w^2 < 3.06e-21 := by
    linarith only [hh,sq_nonneg (part p θ c false),sq_nonneg (part p θ c true)]
  refine ⟨?_,fun i => ?_,?_⟩
  · by_contra! hn
    linarith only [hm,sq_nonneg w,sq_abs (θ-phase),pow_le_pow_left₀ (by norm_num) hn 2]
  · by_contra! hn
    linarith only [hg i,sq_abs (diffcut c θ i),pow_le_pow_left₀ (by norm_num) hn 2]
  by_contra! hn
  linarith only [hm,sq_nonneg (θ-phase),sq_abs w,pow_le_pow_left₀ (by norm_num) hn 2]

def V (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt ((part p θ c false)^2+(part p θ c true)^2)

theorem final (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (h : total p θ c w ≤ 2*charge p 48.5 11.2 + 4.394e-23) :
    |θ-phase| < 3.45e-8 ∧ (∀ i : Fin 11, |diffcut c θ i| < 0.00189) ∧ |w| < 1.30e-10 ∧
    V p θ c < 8.35e-11 ∧ |w|+2.8*V p θ c < 3.65e-10 := by
  have hh := h.trans_lt (limit485 hp)
  have hr := Switches.transfer_end hh.le
  refine ⟨hr.1,fun i => ?_,hr.2⟩
  have hg := (growth hp hθ w c i).trans_lt hh
  by_contra! hn
  linarith only [hg,sq_abs (diffcut c θ i),pow_le_pow_left₀ (by norm_num) hn 2]
end Debit

end Wits.Gaussian.V14.Outer
end
end
end
