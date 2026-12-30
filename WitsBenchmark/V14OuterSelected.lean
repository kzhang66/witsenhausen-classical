/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.GainInverse
public import Wits.GaussianRisk
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterPressure
public import WitsBenchmark.V14OuterGapCheck
public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12




public import WitsBenchmark.V14OuterGapSwitch

/- Source module: V14OuterGapTraces -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r : ℝ} {T f h : ℝ → ℝ}

theorem traces (ht : Remote.Policy p T h) (hs : s < r)
    (hf : Branch f s r) (he : EqOn T f (Ioo s r)) :
    f r = Trace.leftSignal T r ∧ ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x) := by
  have hn : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
    (hf.continuous r ⟨hs.le,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
        with x hx hx' using ⟨le_of_lt hx',le_of_lt hx⟩))
  have hh : f =ᶠ[𝓝[<] r] T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
      with x hx hx' using (he ⟨hx',hx⟩).symm
  refine ⟨tendsto_nhds_unique (hn.congr' hh) ((mono_choice p.Kpos ht.opt).tendsto_nhdsLT r),?_⟩
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hr := R_cont hc (show 0 ≤ 2*p.σ by linarith [p.hs]) ht.recv
  intro x hx
  have hcl : x ∈ closure (Ioo s r) := by rwa [closure_Ioo hs.ne]
  haveI : NeBot (𝓝[Ioo s r] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine closed_choice hr (tendsto_id.mono_left nhdsWithin_le_nhds)
    ((hf.continuous x hx).mono Ioo_subset_Icc_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [←he hz];exact ht.opt z

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterRay -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def leftward (T : ℝ → ℝ) (x : ℝ) := -T (-x)

structure Ray (p : Parameters) (T : ℝ → ℝ) (a s b A : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  r : ℝ
  z : ℝ
  first : a < s
  next : s < r
  length : s-a ≤ 8.35
  before : z ∈ Icc s r
  cutoff : z ≤ b
  inward : Branch f a s
  outward : Branch g s r
  gap : retainedLower s ≤ intervalMean p g s r - intervalMean p f a s
  offset : intervalMean p g s r-s ≤ 4.15
  near : ∀ y ∈ Ioo a s, |T y-A| ≤ 0.57
  width : g z-g s ≤ 0.42
  keep : EqOn T f (Ioo a s)
  fill : ∀ x ∈ Ioo s b, T x = g (min x z)

variable {p : Parameters} {a b A s x y w m l h : ℝ} {T : ℝ → ℝ}

theorem cell_ae (p : Parameters) (a b : ℝ) : ∀ᵐ x ∂cellLaw p a b, x ∈ Ioo a b := by
  have h₀ : ∀ᵐ x ∂p.source, x ≠ b := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h₀.filter_mono ae_restrict_le] with x hx hx'
  exact ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩

def InBand (T : ℝ → ℝ) (a b l h : ℝ) := ∀ x ∈ Ioo a b, T x ∈ Icc l h
theorem InBand.right (hr : InBand T a b l h) (p : Parameters) :
    ∀ᵐ x ∂cellLaw p a b, T x ∈ Icc l h :=
  (cell_ae _ _ _).mono hr

theorem InBand.left (hr : InBand (leftward T) (-b) (-a) l h) (p : Parameters) :
    ∀ᵐ x ∂cellLaw p a b, T x ∈ Icc (-h) (-l) := by
  filter_upwards [cell_ae p a b] with x hx
  have hh := hr (-x) ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  simp only [leftward,neg_neg] at hh
  constructor <;> linarith only [hh.1,hh.2]

namespace Ray
variable (q : Ray p T a s b A)

theorem incident (hl : w ≤ retainedLower s) : Incident p s (q.f s) (q.g s) w :=
  branch_incident q.first q.next q.length q.inward q.outward (hl.trans q.gap) q.offset

theorem last_value (hx : x ∈ Ioo s b) : T x ∈ Icc (q.g s) (q.g q.z) := by
  rw [q.fill x hx]
  exact ⟨sub_nonneg.mp (q.outward.difference le_rfl ((min_le_right x q.z).trans q.before.2)
    (le_min hx.1.le q.before.1)).1,sub_nonneg.mp (q.outward.difference (le_min hx.1.le q.before.1)
      q.before.2 (min_le_right _ _)).1⟩

theorem penultimate : InBand T s b (q.g s) (q.g q.z) := fun _ => q.last_value

theorem previous : InBand T a s (q.f a) (q.f s) := by
  intro x hx
  rw [q.keep hx]
  exact ⟨sub_nonneg.mp (q.inward.difference le_rfl hx.2.le hx.1.le).1,
    sub_nonneg.mp (q.inward.difference hx.1.le le_rfl hx.2.le).1⟩

theorem narrow : q.f s-q.f a ≤ 0.42 := by
  linarith only [q.length,(q.inward.difference le_rfl le_rfl q.first.le).2]

theorem close : A-0.57 ≤ q.f a ∧ q.f s ≤ A+0.57 := by
  have hn (x : ℝ) (hx : x ∈ Icc a s) : |q.f x-A| ≤ 0.57 := by
    have hcl : x ∈ closure (Ioo a s) := by rwa [closure_Ioo q.first.ne]
    haveI : NeBot (𝓝[Ioo a s] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    apply le_of_tendsto (((q.inward.continuous x hx).mono Ioo_subset_Icc_self).tendsto.sub_const A).abs
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [←q.keep hy]
    exact q.near _ hy
  constructor
  · linarith only [(abs_le.mp (hn a ⟨le_rfl,q.first.le⟩)).1]
  · linarith only [(abs_le.mp (hn s ⟨q.first.le,le_rfl⟩)).2]

end Ray
end Rows

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterSelected -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows
variable {T : ℝ → ℝ} {a s b B A r U d g : ℝ} {p : Parameters} {μ : Measure ℝ}

def Diameter (E : Set ℝ) (δ : ℝ) := ∀ x ∈ E, ∀ y ∈ E, x-y ≤ δ

theorem Diameter.band {E : Set ℝ} (h : Diameter E d) (hl : ∀ x ∈ E, g ≤ x) :
    ∃ v, g ≤ v ∧ ∀ x ∈ E, x ∈ Icc v (v+d) := by
  rcases E.eq_empty_or_nonempty with h₀|h₀
  · exact ⟨g,le_rfl,by simp [h₀]⟩
  have hb : BddBelow E := ⟨g,hl⟩
  refine ⟨sInf E,le_csInf h₀ hl,fun x hx => ⟨csInf_le hb hx,?_⟩⟩
  rw [←sub_le_iff_le_add]
  exact le_csInf h₀ (fun y hy => by linarith only [h x hx y hy])

def Core (μ : Measure ℝ) (T : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ᵐ y ∂μ, |T y-A| ≤ 0.57) ∧ ∃ E, Diameter E 0.42 ∧ ∀ᵐ y ∂μ, T y ∈ E

theorem Core.band (h : Core μ T A) :
    ∃ l h, (∀ᵐ y ∂μ, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧ A-0.57 ≤ l ∧ h ≤ A+0.57 := by
  obtain ⟨ha,E,hd,he⟩ := h
  let F := E ∩ Icc (A-0.57) (A+0.57)
  have ht : Diameter F 0.42 := fun x hx y hy => hd x hx.1 y hy.1
  obtain ⟨v,hv,hh⟩ := ht.band (g:=A-0.57) (fun _ hx => hx.2.1)
  refine ⟨v,min (v+0.42) (A+0.57),?_,by linarith only [min_le_left (v+0.42) (A+0.57)],hv,
    min_le_right _ _⟩
  filter_upwards [ha,he] with y hy hy'
  have hm := abs_le.mp hy
  have he' := hh (T y) ⟨hy',by constructor <;> linarith only [hm.1,hm.2]⟩
  exact ⟨he'.1,le_min he'.2 (by linarith only [hm.2])⟩

namespace Ray
variable (q : Ray p T a s b A)

def Last12 (U B : ℝ) : Prop :=
  EqOn T (fun _ => U) (Ioo b B) ∨
    (Diameter (T '' Ioo b B) 0.42 ∧ ∀ x ∈ Ioo b B, 7.35 ≤ T x-q.g q.z)

theorem last12 (he : q.Last12 U B) :
    ∃ l h, InBand T b B l h ∧ h-l ≤ 0.42 ∧ (U ≤ l ∨ 7.35 ≤ l-q.g q.z) := by
  rcases he with he|⟨hd,hg⟩
  · exact ⟨U,U,fun x hx => by rw [he hx];exact ⟨le_rfl,le_rfl⟩,
      by norm_num,Or.inl le_rfl⟩
  have hl : ∀ y ∈ T '' Ioo b B, 7.35+q.g q.z ≤ y := by
    rintro _ ⟨x,hx,rfl⟩
    linarith only [hg x hx]
  obtain ⟨v,hv,hh⟩ := hd.band hl
  exact ⟨v,v+0.42,fun x hx => hh _ ⟨x,hx,rfl⟩,by linarith,Or.inr (by linarith)⟩

def Last13 (U B : ℝ) : Prop :=
  EqOn T (fun _ => U) (Ioo b B) ∨
    (q.r = b ∧ q.z = b ∧ ∃ P h w, Remote.Policy p P h ∧ EqOn P q.g (Ioo s b) ∧
      Opt (p.k^2) (R h) b w ∧ 4.2 ≤ w-q.g b ∧ R h w < 0.22 ∧ InBand T b B w (w+0.52))

theorem last13 (he : q.Last13 U B) (hp : p.σ = 5) (hs : s ∈ Icc (31.47:ℝ) 32.47)
    (hb : b ∈ Icc (39.76:ℝ) 40.99) :
    ∃ l h, InBand T b B l h ∧ h-l ≤ 0.52 ∧ (U ≤ l ∨ Thirteen.TailGap p s b (l-q.g q.z)) := by
  rcases he with he|⟨hr,hz,P,h,w,ht,hq,ho,hd,hu,hw⟩
  · exact ⟨U,U,fun x hx => by rw [he hx];exact ⟨le_rfl,le_rfl⟩,
      by norm_num,Or.inl le_rfl⟩
  have hg := q.outward
  rw [hr] at hg
  have hi := (Gap.traces ht (by linarith only [hs.2,hb.1] : s < b) hg hq).2
  refine ⟨w,w+0.52,hw,by linarith,Or.inr ?_⟩
  rw [hz]
  exact Gap.jump hp ht hs hb hg hi ho hd hu

end Ray
end Rows

end Wits.Gaussian.V14.Outer
end
end
