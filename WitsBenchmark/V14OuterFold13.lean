/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterTraces12
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterEndpoints


public import WitsBenchmark.V14OuterWindows
public import WitsBenchmark.V14OuterFamily13




public import WitsBenchmark.V14BridgeStripTraces



/- Source module: V14OuterWindows13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen

def offsets : Cell → ℕ := ![0, 740, 1480, 2118, 2710, 3269, 3811, 4353, 4912, 5504, 6142, 6882, 7622]

theorem steps : ∀ k : Fin 12, offsets k.castSucc + adjacent k = offsets k.succ := by
  decide +kernel

theorem subsums : ∀ i j : Cell, i < j → offsets i + nominal i j ≤ offsets j ∧
    offsets i + nominal j i ≤ offsets j := by decide +kernel

theorem end_pairs : ∀ i j : Cell, last i j = true →
    (i = 0 ∧ j = 1) ∨ (i = 12 ∧ j = 11) := by decide +kernel

variable {c : Cut → ℝ} {p : Parameters} {B : Cell → Window} {U T : ℝ → ℝ}

theorem all_pairs {b : Cell → Bool} (ho : ∀ i, Ordered (B i))
    (ha : ∀ k : Fin 12, (B k.castSucc).right (B k.succ) (pick (adjacent k)))
    (hl : b 0 = true → (B 0).right (B 1) 7.80)
    (hr : b 12 = true → (B 11).right (B 12) 7.80)
    (i j : Cell) (hne : j ≠ i) :
    (B i).right (B j) ((design b).D i j) ∨ (B j).right (B i) ((design b).D i j) := by
  simp only [Input.D,design]
  split
  · next ht =>
    obtain ⟨he,hb⟩ := Bool.and_eq_true _ _ |>.mp ht
    rw [show pick 780 = 7.80 by norm_num [pick]]
    rcases end_pairs i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (hl hb)
    · exact Or.inr (hr hb)
  · rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inr (chain steps ho ha h (subsums _ _ h).2)
    · exact Or.inl (chain steps ho ha h (subsums _ _ h).1)

def terminal (p : Parameters) (c : Cut → ℝ) (B : Cell → Window) : Prop :=
    ((B 0).right (B 1) 7.80 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) ∧
    ((B 11).right (B 12) 7.80 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100)

theorem adaptive (hp : p.σ = 5) (hc : Cuts c) (hu : Measurable U) (hv : Measurable T)
    (hf : ∀ i, ∀ᵐ x ∂laws p c i, (B i).fits (U x) (T x))
    (hw : ∀ i, (B i).short ((design (fun _ => false)).W i))
    (ha : ∀ k : Fin 12, (B k.castSucc).right (B k.succ) (pick (adjacent k)))
    (hend : terminal p c B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let φ := fun a => fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (along U T a)
    DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      (1/2)*deriv (deriv φ) t ≥ 0.04*(∫ x in Icc (-49.4) 49.4, (T x-U x)^2 ∂p.source) := by
  classical
  let b : Cell → Bool := fun i => if i = 0 then decide ((B 0).right (B 1) 7.80)
    else decide ((B 11).right (B 12) 7.80)
  have hb₀ : b 0 = true ↔ (B 0).right (B 1) 7.80 := by simp [b]
  have hb₁ : b 12 = true ↔ (B 11).right (B 12) 7.80 := by simp [b]
  have hr : shortRatio p c b := by
    intro i j he hi
    rcases end_pairs i j he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hend.1.resolve_left (fun h => by have := hb₀.mpr h;simp [hi] at this)
    · exact hend.2.resolve_left (fun h => by have := hb₁.mpr h;simp [hi] at this)
  have ho (i : Cell) : Ordered (B i) := by
    have : NeZero (laws p c i) := ⟨positive hp hc i⟩
    obtain ⟨x,hx⟩ := (hf i).exists
    exact ⟨hx.1.1.trans hx.1.2,hx.2.1.trans hx.2.2⟩
  apply fold_along (B:=B) (by norm_num) _ (all_tables hp hc hr) ht
  refine ⟨?_,positive hp hc,hu,hv,hf,hw,?_,width b⟩
  · apply split_closed p c (fun i => by linarith [cell_length hc i])
    · have h := hc 0
      norm_num [coord,bottom,top] at h
      linarith
    · have h := hc (Fin.last 13)
      norm_num [coord,bottom,top,Fin.last] at h ⊢
      linarith
  · exact fun i j hj => ⟨floor b hj,all_pairs ho ha hb₀.mp hb₁.mp i j hj⟩

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterWide13Family -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Wide13
open Rows.Thirteen

theorem allCuts : Checked cuts := by decide +kernel
theorem allGaps : GapCheck constant := by decide +kernel

theorem terminal_offset {t : ℝ} (h : |t| ≤ 0.75) :
    12.73 < location 2 t - value 0 t ∧ 12.73 < value 12 t - location 11 t := by
  constructor
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=cuts 2) (D:=constant 0) (m:=127300) h (by decide +kernel))
    norm_num
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=constant 12) (D:=cuts 11) (m:=127300) h (by decide +kernel))
    norm_num

theorem family {t : ℝ} (h : |t| ≤ 0.75) : Family cells t (fun i => location i t) := by
  refine ⟨fun _ hc => moved_bounds h hc allCuts,nominal_width h,?_,
    gaps h allGaps,outer_gaps h,terminal_offset h⟩
  intro i z hz
  apply deviation i (by linarith)
  exact hz.trans (by norm_num [cellB,Axis.value])

end Wide13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterSide13 -/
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

def interval (P : Cell → Polynomial) (t : ℝ) (a c : Cut → ℝ) (l h : Cell → ℝ) (i : Cell) :
    Window :=
  ⟨centers P t i + shift c a i - 0.17,centers P t i + shift c a i + 0.17,l i,h i⟩

structure Candidate (p : Parameters) (c : Cut → ℝ) (u l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ x ∂laws p c i, T x ∈ Icc (l i) (h i)
  width : ∀ i, h i-l i ≤ if i = 0 ∨ i = 12 then 0.52 else 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 10 → u i-0.57 ≤ l i ∧ h i ≤ u i+0.57
  second : 7.40 ≤ l 2-h 1 ∧ 7.40 ≤ l 11-h 10
  first : 7.40 ≤ l 1-h 0 ∧ 7.40 ≤ l 12-h 11
  left : 7.80 ≤ l 1-h 0 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100
  right : 7.80 ≤ l 12-h 11 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100

theorem envelope (hf : Family P t a) (hc : Moved c a) (i : Fin 12) :
    pick (adjacent i) ≤ (centers P t i.succ + shift c a i.succ - 0.17) -
      (centers P t i.castSucc + shift c a i.castSucc + 0.17) := by
  have hs := (abs_lt.mp (shift_step hc i)).1
  have out := hf.outer
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ 9
  · linarith only [hs,hf.gaps i hi.1 hi.2]
  have he : i = 0 ∨ i = 1 ∨ i = 10 ∨ i = 11 := by omega
  have hm : pick (adjacent i) = 7.40 := by
    have hv : adjacent i = 740 := by
      rcases he with rfl|rfl|rfl|rfl <;> decide
    rw [hv];norm_num [pick]
  rw [hm]
  have hu : 8.07 < centers P t i.succ - centers P t i.castSucc := by
    rcases he with rfl|rfl|rfl|rfl
    · exact lt_trans (by norm_num : (8.07:ℝ) < 8.65) out.1.1
    · exact out.2.1
    · exact out.2.2
    · exact lt_trans (by norm_num : (8.07:ℝ) < 8.65) out.1.2
  linarith only [hs,hu]

theorem final_gap (hf : Family P t a) (hs : Candidate p c (centers P t) l h T)
    (i : Fin 12) : pick (adjacent i) ≤ l i.succ - h i.castSucc := by
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ 9
  · have hl := (hs.inner i.succ (show 2 ≤ i.val+1 by omega) (show i.val+1 ≤ 10 by omega)).1
    have hh := (hs.inner i.castSucc hi.1 (show i.val ≤ 10 by omega)).2
    linarith only [hf.gaps i hi.1 hi.2,hl,hh]
  have he : i = 0 ∨ i = 1 ∨ i = 10 ∨ i = 11 := by omega
  have hm : pick (adjacent i) = 7.40 := by
    have hv : adjacent i = 740 := by
      rcases he with rfl|rfl|rfl|rfl <;> decide
    rw [hv];norm_num [pick]
  rw [hm]
  rcases he with rfl|rfl|rfl|rfl
  · exact hs.first.1
  · exact hs.second.1
  · exact hs.second.2
  · exact hs.first.2

theorem terminal_side (hf : Family P t a) (hc : Moved c a)
    (hs : Candidate p c (centers P t) l h T) :
    terminal p c (interval P t a c l h) := by
  constructor
  · refine hs.left.imp_left (fun he => ⟨?_,he⟩)
    change 7.80 ≤ (centers P t 1 + shift c a 1 - 0.17) - (centers P t 0 + shift c a 0 + 0.17)
    have hh : |shift c a 1 - shift c a 0| < 0.29 := shift_step hc 0
    linarith only [(abs_lt.mp hh).1,hf.outer.1.1]
  · refine hs.right.imp_left (fun he => ⟨?_,he⟩)
    change 7.80 ≤ (centers P t 12 + shift c a 12 - 0.17) - (centers P t 11 + shift c a 11 + 0.17)
    have hh : |shift c a 12 - shift c a 11| < 0.29 := shift_step hc 11
    linarith only [(abs_lt.mp hh).1,hf.outer.1.2]

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterFold13 -/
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

def Curvature (p : Parameters) (U T : ℝ → ℝ) : Prop :=
    ∀ α ∈ Icc (0:ℝ) 1,
    let φ := fun s => fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (along U T s)
    DifferentiableAt ℝ φ α ∧ DifferentiableAt ℝ (deriv φ) α ∧
      (1/2)*deriv (deriv φ) α ≥ 0.04*(∫ x in Icc (-49.4) 49.4, (T x-U x)^2 ∂p.source)

theorem from_family (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (hs : Candidate p c (centers P t) l h T) :
    Curvature p (piecewise P t a c) T := by
  intro α hα
  apply adaptive (B:=interval P t a c l h) hp (hf.cuts c hc) (trial_measurable _ _ _ _)
    hs.measurable _ _ _ (terminal_side hf hc hs) hα
  · intro i
    have hm : ∀ᵐ x ∂laws p c i, x ∈ Ioc (c i.castSucc) (c i.succ) :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm,hs.range i] with x hx ht
    refine ⟨⟨?_,?_⟩,ht⟩
    · change centers P t i + shift c a i - 0.17 ≤ piecewise P t a c x
      linarith only [(abs_lt.mp (trial_fit hf hc hx)).1]
    · change piecewise P t a c x ≤ centers P t i + shift c a i + 0.17
      linarith only [(abs_lt.mp (trial_fit hf hc hx)).2]
  · intro i
    have hi := hs.width i
    simp only [Window.short,interval,Input.W,design,pick,Bool.or_eq_true,beq_iff_eq]
    split <;> rename_i he <;> simp only [he,if_true,if_false] at hi <;>
      push_cast <;> constructor <;> linarith
  · exact fun i => ⟨envelope hf hc i,final_gap hf hs i⟩

theorem wide {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Candidate p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) l h T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply from_family hp (Wide13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem local_arc {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Candidate p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) l h T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply from_family hp (Local13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end
