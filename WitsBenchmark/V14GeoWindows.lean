/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracSpan
public import WitsBenchmark.PracSidesFull
public import WitsBenchmark.PracEscape


/- Source module: V14GeoFar -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
variable {f : ℝ → ℝ} {x u v s : ℝ}

/-- The minimum is taken on the branch at b up through b, allowing a tie at r. -/
def follows (f : ℝ → ℝ) (r b : ℝ) :=
  ∀ x ∈ Icc r b, ∃ u ∈ basin f b, Opt 0.04 f x u

theorem tracked (hb : ∀ x ∈ Ioc r b, OneSide f b x)
    (hu : u ∈ basin f b) (ho : Opt 0.04 f r u) : follows f r b := by
  intro x hx
  rcases hx.1.eq_or_lt with he|he
  · subst x
    exact ⟨u,hu,ho⟩
  have h := hb x ⟨he,hx.2⟩
  obtain ⟨v,hv,_⟩ := h.1
  exact ⟨v,h.2 v hv,hv⟩

/-- Equation (E.25) holds for every tested signal. -/
theorem far (hf : Forced (R h)) (hb : Center (R h) b) (ht : follows (R h) r b)
    (hd : 8.30 ≤ b-a) (hs : 0 ≤ s) (v : ℝ) :
    0.036 * max (8.30-(r-a)-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) v := by
  rcases le_total (r+s) b with h1|h1
  · obtain ⟨u,hu,ho⟩ := ht _ ⟨by linarith,h1⟩
    apply le_trans _ ((coarse_row hf hb hu (r+s)).trans (ho v))
    rw [sub_sq_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith) (by linarith)) 2) (by norm_num)
  rw [max_eq_right (by linarith : 8.30-(r-a)-s ≤ 0)]
  unfold row
  linarith [R_nn h v,sq_nonneg (v-(r+s))]

theorem far_cell (hro : r-a ≤ q) (hf : Forced (R h)) (hb : Center (R h) b)
    (ht : follows (R h) r b) (hd : 8.30 ≤ b-a) (hs : 0 ≤ s) (v : ℝ) :
    0.036 * max (8.30-q-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) v := by
  apply le_trans _ (far hf hb ht hd hs v)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith : 8.30-q-s ≤ 8.30-(r-a)-s) le_rfl) 2) (by norm_num)

theorem center_same (hf : Forced f) (ha : Center f a) (hx : Center f x)
    (hu : x ∈ basin f a) : x=a :=
  (hf.grad a).injOn hu (mem_connectedComponentIn ha.1) (hx.2.trans ha.2.symm)

theorem continuous_switch (h1 : ∀ x ∈ Ico a r, OneSide f a x)
    (h2 : ∀ x ∈ Ioc r b, OneSide f b x)
    (h3 : ExactlyTwo f a b r) (x : ℝ) (hx : x ∈ Icc a b) : Tie f x ↔ x=r := by
  constructor
  · intro ht
    rcases lt_trichotomy x r with he|he|he
    · exact (no_second (h1 x ⟨hx.1,he⟩) ht).elim
    · exact he
    exact (no_second (h2 x ⟨he,hx.2⟩) ht).elim
  rintro rfl
  obtain ⟨u,_,v,_,huv,ho⟩ := h3
  exact ⟨u,v,huv,(ho u).mpr (Or.inl rfl),(ho v).mpr (Or.inr rfl)⟩

theorem position (ha : a ∈ Ioo (4:ℝ) 11.222)
    (h1 : a ∈ Ioc (4:ℝ) 5.20 → 6.134 < b-a)
    (h2 : a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < b-a)
    (h3 : a ∈ Ioc (6.52:ℝ) 8 → 5.60 < b-a)
    (h4 : b-a ∈ Ioo (4.60:ℝ) 8.30) : b ∈ Ioo (10.134:ℝ) 19.70 := by
  refine ⟨?_,by linarith [ha.2,h4.2]⟩
  rcases le_or_gt a 5.20 with h5|h5
  · linarith only [ha.1,h1 ⟨ha.1,h5⟩]
  rcases le_or_gt a 6.52 with h6|h6
  · linarith only [h5,h2 ⟨h5,h6⟩]
  rcases le_or_gt a 8 with h7|h7
  · linarith only [h6,h3 ⟨h6,h7⟩]
  linarith only [h7,h4.1]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoSuccessor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def Next (f : ℝ → ℝ) (a b : ℝ) :=
  Center f a ∧ Center f b ∧ a<b ∧ ∀ x, Center f x → a<x → b≤x

theorem next_unique (hb : Next f a b) (hz : Next f a z) : b=z :=
  le_antisymm (hb.2.2.2 z hz.2.1 hz.2.2.1) (hz.2.2.2 b hb.2.1 hb.2.2.1)

theorem own (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hx : Center (R (p.fit T)) x) :
    T x=x ∧ Opt 0.04 (R (p.fit T)) x x ∧
      ∀ v, Opt 0.04 (R (p.fit T)) x v → v=x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hr := (Remote.canonical_policy ht).recv
  have hw (v) := wins_every (u:=v) (post_cont _) (post_mono _) (by have := p.hs; positivity) hr hx
  have ho := (Remote.canonical_policy ht).opt x
  rw [hk] at ho
  have he := hw _ ho
  rw [he] at ho
  exact ⟨he,ho,hw⟩

theorem no_intermediate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hb : Center (R (p.fit T)) b)
    (hcut : OutCut (R (p.fit T)) T a r) (hr : r<b)
    (hw : ∀ x ∈ Ioc r b, OneSide (R (p.fit T)) b x)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hu : r<u) : Next (R (p.fit T)) a b := by
  refine ⟨ha,hb,by linarith [hcut.1.1],?_⟩
  intro x hx hax
  obtain ⟨_,h1,h2⟩ := own ht hk hx
  rcases lt_trichotomy x r with h|h|h
  · have h3 := center_same (actual ht) ha hx ((hcut.2.1 x ⟨hax.le,h⟩).2 x h1)
    exact (hax.ne h3.symm).elim
  · subst x
    exact (hu.ne (h2 u ho).symm).elim
  rcases le_total b x with hb'|hb'
  · exact hb'
  exact (center_same (actual ht) hb hx ((hw x ⟨h,hb'⟩).2 x h1)).ge

structure Incoming (f : ℝ → ℝ) (a b r u : ℝ) : Prop where
  next : Next f a b
  member : u ∈ basin f b
  length : b-u ∈ Ioo (0:ℝ) 0.972
  lower : f b < f u
  right : ∀ x ∈ Ioc r b, OneSide f b x
  smooth : ∀ y ∈ Icc r b, AnalyticAt ℝ (inverseBranch f b) y ∧ 0 < deriv (inverseBranch f b) y
  first : inverseBranch f b r = u
  last : inverseBranch f b b = b

theorem immediate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hcut : OutCut (R (p.fit T)) T a r)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hu : r<u) (hv : R (p.fit T) u < 0.35) :
    ∃ b, Incoming (R (p.fit T)) a b r u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨b,h1,h2,h3,h4,h5,h6,h7,h8⟩ := trace_advance (post_cont _) (post_mono _)
    (by have := p.hs; positivity) (Remote.canonical_policy ht).recv ho hu hv
  exact ⟨b,no_intermediate ht hk ha h1 hcut (by linarith [h3.1]) h5 ho hu,h2,h3,h4,h5,h6,h7,h8⟩

theorem incoming_strict (hi : Incoming f a b r u) : StrictMonoOn (inverseBranch f b) (Icc r b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hi.smooth x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hi.smooth x (interior_subset hx)).2)

theorem outgoing_piece (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16)
    (hcut : OutCut (R (p.fit T)) T a r) (hr : r-a ≤ 4.15) :
    (∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x) ∧
    StrictMonoOn (inverseBranch (R (p.fit T)) a) (Icc a r) ∧
    inverseBranch (R (p.fit T)) a a = a ∧
    inverseBranch (R (p.fit T)) a r = leftSignal T r := by
  obtain ⟨h1,h2,_,hu,ho,_⟩ := hcut
  have hall (x) (hx : x ∈ Icc a r) : BranchData (R (p.fit T)) a x := by
    have hs : |x-a| ≤ 4.15 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rcases hx.2.eq_or_lt with h|h
    · subst x
      exact on_both_sides ht ha hm ho hu hs
    have hh := h2 x ⟨hx.1,h⟩
    obtain ⟨u,hv,_⟩ := hh.1
    exact on_both_sides ht ha hm hv (hh.2 u hv) hs
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc := (hall a ⟨le_rfl,by linarith [h1.1]⟩).1
  exact ⟨hall,strict_piece (actual ht) hall,
    wins_every (post_cont _) (post_mono _) (by have := p.hs; positivity)
      (Remote.canonical_policy ht).recv ha hc,(physical_branch ht hu ho).1⟩

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoWindows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

structure Windows (T : ℝ → ℝ) (a q : ℝ) : Prop where
  remote : ∀ x ≤ a+(-4.1), T x-a ≤ -5.59
  prior : ∀ x ≤ a, T x-a ≤ 0
  near : ∀ x ∈ Icc (a-2.5) a, -gamma (a-x) ≤ T x-a
  active : ∀ x ∈ Ico a (a+q), 0 ≤ T x-a ∧ T x-a ≤ gamma (x-a)

theorem windows (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hb : Center (R (p.fit T)) b) (hm : R (p.fit T) b < 0.16)
    (ha : Center (R (p.fit T)) a) (hn : R (p.fit T) a < 0.16)
    (hl : 6.193 ≤ a-b) (hu : a-b ≤ 7.222)
    (hx : OutCut (R (p.fit T)) T a r) : Windows T a (r-a) := by
  obtain ⟨_,c,_,hcb,hca,⟨u,h1,v,_,_,ho⟩,_,_,hr⟩ := switch_of_gap_bounds ht hb hm ha hn hl hu
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hw := (Remote.canonical_policy ht).opt
  rw [hk] at hw
  have hc := (ho u).mpr (Or.inl rfl)
  have he := (physical_branch ht h1 hc).1
  have hd := on_both_sides ht hb hm hc h1
    (by rw [abs_le];constructor <;> linarith [hcb.1,hcb.2] : |c-b| ≤ 4.15)
  have hd' := hd.2.2.1
  rw [he] at hd'
  have hv := (Remote.canonical_policy ht).recv
  have hn' : 0 ≤ 2*p.σ := by have := p.hs; positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro x h
    have hu' := ordered (by norm_num) (by linarith [hca.2] : x<c) (hw x) hc
    linarith [le_abs_self (u-b)]
  · intro x h
    have hτ := mono_choice (by norm_num) hw h
    linarith [(own ht hk ha).1]
  · intro x h
    have hi := (hr x ⟨by linarith [h.1,hca.1],h.2⟩).2 (T x) (hw x)
    have hs : a-x ∈ Icc (0:ℝ) 4.2 := by constructor <;> linarith [h.1,h.2]
    have h1' : a+(-1)*(a-x) = x := by ring
    have h2' : a+(-1)*(a-T x) = T x := by ring
    have hh := move_bound (post_cont _) (post_mono _) hn' hv ha hn
      (by norm_num : |(-1:ℝ)|=1) hs (d:=a-T x) (by rw [h1',h2']; exact hw x) (by rwa [h2'])
    linarith [hh.2.2.1]
  intro x h
  rw [add_sub_cancel] at h
  have hi := (hx.2.1 x h).2 (T x) (hw x)
  have hs : x-a ∈ Icc (0:ℝ) 4.2 := by constructor <;> linarith [h.1,h.2,hx.1.2]
  have hh := move_bound (post_cont _) (post_mono _) hn' hv ha hn
    (by norm_num : |(1:ℝ)|=1) hs (d:=T x-a)
    (by rw [one_mul,add_sub_cancel,one_mul,add_sub_cancel]; exact hw x)
    (by rwa [one_mul,add_sub_cancel])
  exact ⟨hh.1,hh.2.2.1⟩

end Wits.Gaussian.V14.Geo
end
end
