/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.Main84Contact
public import WitsBenchmark.Main82Adaptive
public import WitsBenchmark.V14CP98Proof014_T

public import WitsBenchmark.CP91CutFilter
public import WitsBenchmark.Main80Entry_T
public import WitsBenchmark.Main81Regular



public import WitsBenchmark.Main85Reflect

public import WitsBenchmark.CP90CutSource
public import WitsBenchmark.Main85Cover

/- Source module: Main90Contacts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h f : ℝ → ℝ} {a b l r x y : ℝ}

theorem next_center90 (hc : Geo.Locations f) (e : Geo.Exterior f T a b r) :
    10.134 < b := by
  obtain ⟨l,m,n⟩ := hc.bounds a b e.incoming.next
  rcases le_or_gt a 5.20 with h|h
  · linarith only [e.start.1,l ⟨e.start.1,h⟩]
  rcases le_or_gt a 6.52 with j|j
  · linarith only [h,m ⟨h,j⟩]
  rcases le_or_gt a 8 with k|k
  · linarith only [j,n ⟨j,k⟩]
  linarith only [k,e.spacing.1]

theorem contact_wing90 (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hp : p.σ=5) (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r b, Wing p S (R (p.fit T)) c l r ∧ (∀ x ∈ Ioo l r, Gentle T x) ∧ Contact T r b ∧ 10.134 < b := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,b,⟨hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩,fun _ hx => gentle_arc ha hx,contact_of_exterior ht hk hb,
      next_center90 (E5.located ht hk hp).2.2 hb⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

theorem contacts90 (hk : p.k=0.2) (hp : p.σ=5) (hw : BothPackets p S h) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧
      ∃ u v l r, Adaptive p S T u v l r ∧
        ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
          ∃ A B, Contact U (-u) A ∧ Contact T r B ∧ 10.134 < A ∧ 10.134 < B := by
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,B,hr,gR,hB,hBR⟩ := contact_wing90 ht hk hp he hm
  obtain ⟨d,v,u,A,hl,gL,hA,hAL⟩ := contact_wing90 hu hk hp he' (middle_of_packet hu hk he' hd'.core)
  have er : R (p.fit U) = fun x => R (p.fit T) (-x) := by
    obtain ⟨V,_,hv,hv'⟩ := Geo.reflected ht
    have ef : p.fit U = p.fit V := congrArg post (Measure.map_congr (hflip.trans hv.symm))
    rw [ef]
    exact funext hv'
  rw [er] at hl
  have hL := reverse_window hl.window
  have hv := (window_cuts hL).2
  have hℓ := (window_cuts hr.window).1
  have hd₀ := (center_reflected _ _).mp hl.center
  have hd₁ : |-d| ≤ 4 := by simpa only [abs_neg] using hl.inside
  have hdc := hr.last _ hd₀ hd₁
  refine ⟨T,ht,he,hh,-u,-v,l,r,⟨⟨by linarith only [hl.right.2],by linarith only [hl.right.1]⟩,
    ⟨by linarith only [hl.left.2],by linarith only [hl.left.1]⟩,hr.left,hr.right,
    hL,hr.window,core_pattern ht hk he hd.core hr hl,?_⟩,U,hu,hflip,A,B,by simpa only [neg_neg] using hA,hB,hAL,hBR⟩
  intro x hx hn
  rcases lt_trichotomy x (-v) with h|eq|hlx
  · exact gentle_flip ht hflip gL ⟨by linarith only [h],
      by linarith only [hx.1]⟩
  · exact (hn (eq.symm ▸ hv)).elim
  rcases lt_trichotomy x l with hxl|eq|h
  · have hhx : x ∈ Ioo (-v) l := ⟨hlx,hxl⟩
    rcases core_pattern ht hk he hd.core hr hl with ⟨_,hn'⟩ | ⟨q,_,hv',hl',hj,hm'⟩
    · exact gentle_arc (consecutive_arc ht hk he hm hr.center hr.inside
        ⟨by linarith only [hl.offset.1,hdc],by linarith only [hr.offset.1]⟩ hv hℓ hn') hhx
    have hi : Irremovable p S q := fun V hV => (hj V hV).1
    have hq₁ : -v < q := by linarith only [hv'.1]
    have hq₂ : q < l := by linarith only [hl'.1]
    rcases lt_or_gt_of_ne (show x ≠ q from fun e => hn (e.symm ▸ hi)) with h|h
    · have hdq : -d < q := by
        apply lt_of_not_ge
        intro hle
        exact hl.clear (-q) ⟨by linarith only [hle],by linarith only [hq₁]⟩ (reverse_irremovable hi)
      exact gentle_arc (consecutive_arc ht hk he hm hd₀ hd₁
        ⟨by linarith only [hl.offset.1],hdq⟩ hv hi
        (fun z hz hi' => hz.2.ne ((hm' z ⟨hz.1,hz.2.trans hq₂⟩).mp hi'))) ⟨hlx,h⟩
    have hqc : q < c := lt_of_not_ge fun hle => hr.clear q ⟨hle,hq₂⟩ hi
    exact gentle_arc (consecutive_arc ht hk he hm hr.center hr.inside
      ⟨hqc,by linarith only [hr.offset.1]⟩ hi hℓ
      (fun z hz hi' => hz.1.ne' ((hm' z ⟨hq₁.trans hz.1,hz.2⟩).mp hi'))) ⟨h,hxl⟩
  · exact (hn (eq.symm ▸ hℓ)).elim
  exact gR _ ⟨h,hx.2⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main95Anchor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b r x l : ℝ}

/-- The first positive center strictly beyond 4, its successor and the tie
    between the two. Minimality is among all centers, independent of labels. -/
def Anchor95 (T f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  Geo.Exterior f T a b r ∧ (∀ y, Center f y → 4 < y → a ≤ y)

theorem anchor95_of_junction (hx : |x| ≤ 4) (hj : Junction f x a l)
    (e : Geo.Exterior f T a b r) : Anchor95 T f a b r :=
  ⟨e, fun y hy hy' => hj.pair.2.2.2 y hy ((abs_le.mp hx).2.trans_lt hy')⟩

theorem anchor95_unique {c d s : ℝ} (u : Anchor95 T f a b r)
    (v : Anchor95 T f c d s) : a=c ∧ b=d ∧ r=s := by
  have hac := le_antisymm (u.2 c v.1.incoming.next.1 v.1.start.1)
    (v.2 a u.1.incoming.next.1 u.1.start.1)
  subst c
  have hbd := Geo.next_unique u.1.incoming.next v.1.incoming.next
  subst d
  have hr : r ∈ Icc a b :=
    ⟨by linarith only [u.1.distance.1], by linarith only [u.1.distance.2,u.1.spacing.1]⟩
  exact ⟨rfl,rfl,(v.1.unique r hr).mp ((u.1.unique r hr).mpr rfl)⟩

def FirstSite95 (S T : ℝ → ℝ) : Prop :=
  ∃! w : ℝ × ℝ × ℝ,
    Anchor95 T (R (classical.fit T)) w.1 w.2.1 w.2.2 ∧
    w.2.1 ∈ Ioo (10.134:ℝ) 19.522 ∧ w.2.2 ∈ Ioo (6.15:ℝ) 15.372 ∧
    Contact T w.2.2 w.2.1 ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V w.2.2 4.2

theorem first_site95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T) :
    FirstSite95 S T := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_⟩ := (canonical_main T ht).2.2
  have u := anchor95_of_junction hx hj e
  have hb := next_center90 (E5.located ht hk (by norm_num [classical])).2.2 e
  have w := contact_of_exterior ht hk e
  have hr : r ∈ Ioo (6.15:ℝ) 15.372 :=
    ⟨by linarith only [e.start.1,e.distance.1],by linarith only [e.start.2,e.distance.2]⟩
  refine ⟨(a,b,r),⟨u,⟨hb,w.fixed_range.2⟩,hr,w,?_⟩,?_⟩
  · intro V hv
    apply transfer_jump ht (hv.trans he) (by norm_num)
    change (4.2 : ℝ) < T r - leftSignal T r
    linarith only [e.jump]
  · rintro ⟨c,d,s⟩ ⟨v,_⟩
    change Anchor95 T (R (classical.fit T)) c d s at v
    obtain ⟨h₁,h₂,h₃⟩ := anchor95_unique v u
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem every_optimal_sites95 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      FirstSite95 S T ∧ ∃ U ∈ classical.canonical, U =ᵐ[classical.source] Remote.flipLaw T ∧
        FirstSite95 (Remote.flipLaw S) U := by
  obtain ⟨T,ht,he,hh,_,_,_,U,hu,hf,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨T,ht,he,hh,first_site95 ht he,U,hu,hf,first_site95 hu he'⟩

/-- The quantitative entry data suffice. The location of the next center
    and its incoming estimates are consequences, not additional inputs. -/
theorem passage95_of_entry (ht : T ∈ classical.canonical)
    (u : Anchor95 T (R (classical.fit T)) a b r)
    (hen : Saving.Entered (R (classical.fit T)) T a b r)
    (adv : Advances T (R (classical.fit T))) : Passage classical T := by
  obtain ⟨x,c,d,_,l,s,hx,hj,e,_,hr,hsep⟩ := (canonical_main T ht).2.2
  obtain ⟨h₁,h₂,h₃⟩ := anchor95_unique (anchor95_of_junction hx hj e) u
  subst c
  subst d
  subst s
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hb := next_center90 (E5.located ht hk (by norm_num [classical])).2.2 e
  have hd : b < 19.70 := by linarith only [e.start.2,e.spacing.2]
  have hi := base_step hen hb hd
  refine ⟨x,a,b,l,r,hx,hj,e,hr,hsep,hen,⟨hb,hd⟩,hi,reaches_41 adv hi,?_⟩
  intro z hz hc
  rcases hz.1.eq_or_lt with hza|hza
  · subst z
    exact Or.inl ⟨rfl,e.incoming.next,e.two,e.unique⟩
  have hl := e.incoming.next.2.2.2 z hc hza
  exact Or.inr ⟨hl,all_after adv hi hc ⟨hl,hz.2⟩⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main95Scope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b c d q r x l : ℝ}

theorem split_cuts95 (S : ℝ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    CutSet classical S a c = CutSet classical S a b ∪ CutSet classical S b c := by
  ext z
  change (z ∈ Icc a c ∧ Irremovable classical S z) ↔
    (z ∈ Icc a b ∧ Irremovable classical S z) ∨ (z ∈ Icc b c ∧ Irremovable classical S z)
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    rcases le_total z b with hz|hz
    · exact Or.inl ⟨⟨u,hz⟩,h⟩
    · exact Or.inr ⟨⟨hz,v⟩,h⟩
  · rintro (⟨⟨u,v⟩,h⟩|⟨⟨u,v⟩,h⟩)
    · exact ⟨⟨u,v.trans hbc⟩,h⟩
    · exact ⟨⟨hab.trans u,v⟩,h⟩

theorem single_cut95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (huniq : ∀ y ∈ Icc a b, Tie (R (classical.fit T)) y ↔ y=r)
    (hr : r ∈ Icc a b) (hj : leftSignal T r < T r) :
    CutSet classical S a b = {r} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz,hi⟩
    obtain ⟨hl,hu⟩ := extreme_choices ht z
    rw [show classical.k^2=0.04 by norm_num [classical]] at hl hu
    exact (huniq z hz).mp ⟨_,_,(irremovable_iff ht he).mp hi,hl.1,hu.1⟩
  · rintro rfl
    exact ⟨hr,(irremovable_iff ht he).mpr hj⟩

theorem step_cuts95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hs : Step T (R (classical.fit T)) a q b) :
    CutSet classical S a b = {a+q} ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V (a+q) 4.2 := by
  have hq := (limits b).1.trans hs.incoming.length.1
  refine ⟨single_cut95 ht he hs.unique ⟨by linarith only [hs.advance.1],
    by linarith only [hq]⟩ (by linarith only [hs.incoming.jump]),?_⟩
  exact fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) hs.incoming.jump

theorem two_cuts95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hj : Junction (R (classical.fit T)) x a l)
    (e : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Separated (R (classical.fit T)) x a l) :
    CutSet classical S x b = {l,r} ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2 := by
  have w := true_height ht (by norm_num [classical]) he hj hs
  have h₁ := single_cut95 ht he hj.unique hj.cut (by linarith only [w.2.2.1])
  have h₂ := single_cut95 ht he e.unique
    ⟨by linarith only [e.distance.1],by linarith only [e.distance.2,e.spacing.1]⟩
    (by linarith only [e.jump])
  refine ⟨?_,fun V hv => ⟨w.2.2.2.2 V hv,transfer_jump ht (hv.trans he) (by norm_num) (by linarith only [e.jump])⟩⟩
  rw [split_cuts95 S hj.pair.2.2.1.le e.incoming.next.2.2.1.le,h₁,h₂]
  ext z
  simp [or_comm]

/-- The closed interval starts at the last central center and ends at the
    first fixed point following the exterior switch. -/
theorem exact_pair95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T) :
    ∃ x a b l r : ℝ, |x| ≤ 4 ∧ Anchor95 T (R (classical.fit T)) a b r ∧
      b ∈ Ioo (10.134:ℝ) 19.522 ∧ l ∈ Ioo (0:ℝ) 8 ∧
      r ∈ Ioo (6.15:ℝ) 15.372 ∧ r-l ∈ Ioo (4.85:ℝ) 8.15 ∧
      CutSet classical S x b = {l,r} ∧
      ∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2 := by
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_,_,hs⟩ := (canonical_main T ht).2.2
  have hb := next_center90 (E5.located ht (by norm_num [classical]) (by norm_num [classical])).2.2 e
  refine ⟨x,a,b,l,r,hx,anchor95_of_junction hx hj e,
    ⟨hb,by linarith only [e.start.2,e.spacing.2]⟩,
    ⟨by linarith only [hj.right.2,e.start.1],by linarith only [hj.left.2,(abs_le.mp hx).2]⟩,
    ⟨by linarith only [e.start.1,e.distance.1],by linarith only [e.start.2,e.distance.2]⟩,
    ⟨by linarith only [hs.2.2,e.distance.1],by linarith only [hj.right.2,e.distance.2]⟩,
    two_cuts95 ht he hj e hs⟩

end Wits.Gaussian.V14.Staircase.Central77

end


open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7500000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T U f h : ℝ → ℝ} {a b c d q r x l : ℝ}

def FourSites95 (S : ℝ → ℝ) : Prop :=
  ∃ x d l r s t : ℝ, |x| ≤ 4 ∧ 0 < l ∧ l < r ∧ r < s ∧ s < t ∧ t < d ∧
    l < 8 ∧ r < 15.372 ∧ s < 25.272 ∧ t < 36.672 ∧
    r-l ∈ Ioo (5.15:ℝ) 8.15 ∧ s-r ∈ Ioo (4.2:ℝ) 10.53 ∧
    t-s ∈ Ioo (4.2:ℝ) 11.40 ∧ CutSet classical S x d = {l,r,s,t} ∧
    ∀ V, V =ᵐ[classical.source] S →
      EssentialJump V l 5.843 ∧ EssentialJump V r 5.075 ∧
      EssentialJump V s 4.2 ∧ EssentialJump V t 4.2

theorem step_spacing95 (hi : IncomingData T f l a) (hs : Step T f a q b) :
    4.2 < a+q-l ∧ a+q-l < maxLength a + 5.75 ∧ b < a + 5.75 + maxLength b := by
  have lo := (limits a).1.trans hi.length.1
  exact ⟨by linarith only [lo,hs.advance.1],
    by linarith only [hi.length.2,hs.advance.2],
    by linarith only [hs.incoming.length.2,hs.advance.2]⟩

/-- An exact count on the closed interval bounded by two realized centers.
    The inequality for the third center uses both its length regimes. -/
theorem four_sites95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hp : Passage classical T) : FourSites95 S := by
  obtain ⟨x,a,b,l,r,hx,hj,e,_,hsep,hen,hb,hi,⟨_,_,v,H,hv⟩,_⟩ := hp
  have hb' : b < 19.522 := by linarith only [e.start.2,e.spacing.2]
  obtain ⟨q,c,u⟩ := each_center H hi.center le_rfl (lt_trans (by linarith only [hb']) hv)
  obtain ⟨lo,up,g⟩ := step_spacing95 hi u
  have hc : c ≤ 34 := by linarith only [g,(limits c).2.1,hb']
  have hw : maxLength c ≤ 5.65 := (limits_monotone hc).trans (by norm_num [maxLength])
  have hc' : c < 30.922 := by linarith only [g,hb',hw]
  obtain ⟨w,d,z⟩ := each_center H u.incoming.center u.next.2.2.1.le
    (lt_trans (by linarith only [hc']) hv)
  obtain ⟨lo',up',_⟩ := step_spacing95 u.incoming z
  have hw' : maxLength b ≤ 4.78 :=
    (limits_monotone (by linarith only [hb'] : b ≤ 20)).trans (by norm_num [maxLength])
  have lpos : 0 < l := by linarith only [hj.right.2,e.start.1]
  have hlr : 5.15 < r-l := by linarith only [hsep.2.2,hen.1.1]
  obtain ⟨ab,J⟩ := two_cuts95 ht he hj e hsep
  obtain ⟨bc,K⟩ := step_cuts95 ht he u
  obtain ⟨cd,L⟩ := step_cuts95 ht he z
  have hr : 0 < b+q-r := by linarith only [lo]
  have hxt : x ≤ b := (hj.pair.2.2.1.trans e.incoming.next.2.2.1).le
  refine ⟨x,d,l,r,b+q,c+w,hx,lpos,by linarith only [hlr],sub_pos.mp hr,
    by linarith only [lo'],by linarith only [z.incoming.length.1,(limits d).1],
    by linarith only [(abs_le.mp hx).2,hj.left.2],by linarith only [e.start.2,e.distance.2],
    by linarith only [hb',u.advance.2],by linarith only [hc',z.advance.2],
    ⟨hlr,by linarith only [hj.right.2,e.distance.2]⟩,
    ⟨lo,by linarith only [up,hw']⟩,⟨lo',by linarith only [up',hw]⟩,?_,?_⟩
  · rw [split_cuts95 S (hxt.trans u.next.2.2.1.le) z.next.2.2.1.le,
      split_cuts95 S hxt u.next.2.2.1.le,ab,bc,cd]
    ext y
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  · exact fun V hV => ⟨(J V hV).1,transfer_jump ht (hV.trans he) (by norm_num) hen.2.2.1,
      K V hV,L V hV⟩

theorem both_four_sites95 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (hp : ∀ V ∈ classical.canonical, Passage classical V) :
    FourSites95 S ∧ FourSites95 (Remote.flipLaw S) := by
  obtain ⟨T,ht,he,_,_,_,_,U,hu,_,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨four_sites95 ht he (hp _ ht),four_sites95 hu he' (hp _ hu)⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main131Rays_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 36000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b d : ℝ} {n : ℕ}

def Spread131 (S : ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ x ∈ CutSet classical S a d, ∀ y ∈ CutSet classical S a d, x < y → 4.2 < y-x

/-- All cuts of a continuation chain, including the first and last, have
the stated margins at its two ends. Distinct cuts need not be adjacent. -/
theorem chain_margins131 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (w : Saving.Near.Chain T (R (classical.fit T)) n a d)
    (ha : ¬ Irremovable classical S a) :
    (∀ x ∈ CutSet classical S a d, a+2.30 < x ∧ x+1.9 < d) ∧ Spread131 S a d := by
  induction w with
  | start a =>
    have empty (x : ℝ) (hx : x ∈ CutSet classical S a a) : False := by
      have e := le_antisymm hx.1.2 hx.1.1
      exact ha (e ▸ hx.2)
    exact ⟨fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim⟩
  | @add n a q b d u w ih =>
    have hab := u.next.2.2.1
    have hbd : b ≤ d := by
      have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
      linarith only [chain_gain w,hn]
    have hr : a+q+1.9 < b := by linarith only [u.displacement.1,u.incoming.offset.1]
    have pair := (step_cuts95 ht he u).1
    have hb : ¬ Irremovable classical S b := by
      intro hv
      have j : b ∈ CutSet classical S a b := ⟨⟨hab.le,le_rfl⟩,hv⟩
      rw [pair,Set.mem_singleton_iff] at j
      linarith only [hr,j]
    obtain ⟨ends,sep⟩ := ih hb
    have split (x : ℝ) (hx : x ∈ CutSet classical S a d) :
        x = a+q ∨ x ∈ CutSet classical S b d := by
      rwa [split_cuts95 S hab.le hbd,pair,Set.mem_union,Set.mem_singleton_iff] at hx
    constructor
    · intro x hx
      rcases split x hx with h|h
      · exact ⟨by linarith only [h,u.advance.1],by linarith only [h,hr,hbd]⟩
      exact ⟨by linarith only [(ends x h).1,hab],(ends x h).2⟩
    intro x hx y hy xy
    rcases split y hy with g|g
    · rcases split x hx with t|t
      · linarith only [g,t,xy]
      linarith only [g,(ends x t).1,hr,xy]
    rcases split x hx with t|t
    · linarith only [t,hr,(ends y g).1]
    exact sep x t y g xy


end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main85Pair -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option Elab.async false
variable {S T U : ℝ → ℝ} {x a y b z : ℝ}

theorem intrinsic_neighbors (w : AtSwitch classical S T x a y b z) :
    Neighbors85 S x y z :=
  ⟨⟨by linarith only [w.leftWidth.1],by linarith only [w.leftWidth.2]⟩,w.rightWidth,
   w.prev,w.jump,w.nextCut,fun _ h => (w.leftArc.interior _ h).2.1,
   fun _ h => (w.rightArc.interior _ h).2.1⟩

theorem unique_neighbors {l r : ℝ} (w : Neighbors85 S x y z)
    (h₁ : l < y) (h₂ : y < r) (il : Irremovable classical S l)
    (ir : Irremovable classical S r)
    (nl : ∀ t ∈ Ioo l y, ¬ Irremovable classical S t)
    (nr : ∀ t ∈ Ioo y r, ¬ Irremovable classical S t) : l=x ∧ r=z := by
  have hx : x < y := by linarith only [w.left.1]
  have hz : y < z := by linarith only [w.right.1]
  exact ⟨le_antisymm (le_of_not_gt fun h => w.leftClear l ⟨h,h₁⟩ il)
    (le_of_not_gt fun h => nl x ⟨h,hx⟩ w.prev),
    le_antisymm (le_of_not_gt fun h => nr z ⟨hz,h⟩ w.nextCut)
    (le_of_not_gt fun h => w.rightClear r ⟨h₂,h⟩ ir)⟩

theorem reflect_height (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : U =ᵐ[classical.source] Remote.flipLaw T) (y : ℝ) :
    T (-y) - leftSignal T (-y) = U y - leftSignal U y := by
  have h₁ : Tendsto (fun t : ℝ => -t) (𝓝[<] (-y)) (𝓝[>] y) := by
    simpa using (tendsto_neg_nhdsLT (a := -y))
  have h₂ : Tendsto (fun t : ℝ => -t) (𝓝[>] (-y)) (𝓝[<] y) := by
    simpa using (tendsto_neg_nhdsGT (a := -y))
  have hl : Tendsto U (𝓝[<] y) (𝓝 (leftSignal U y)) :=
    (mono_choice classical.Kpos (Remote.canonical_policy hu).opt).tendsto_nhdsLT y
  have ef : Remote.flipLaw U =ᵐ[classical.source] T := by
    have e := reflected_ae he
    rwa [show Remote.flipLaw (Remote.flipLaw T) = T by funext t;simp [Remote.flipLaw]] at e
  have h : SideLimits classical T (-y) (-U y) (-leftSignal U y) :=
    ⟨_,ef,((hu.2.2 y).comp h₁).neg,(hl.comp h₂).neg⟩
  obtain ⟨h₃,h₄⟩ := (side_limits_iff ht (Filter.EventuallyEq.rfl)).mp h
  rw [← h₃,← h₄,neg_sub_neg]

def PairBounds (S T : ℝ → ℝ) (y : ℝ) : Prop :=
  T y-leftSignal T y ∈ Ioo (5.932:ℝ) 7.222 ∧
  ∃ x z, Neighbors85 S x y z ∧ MeanBox y (arcMean classical S x y) (arcMean classical S y z)

theorem negative_pair (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : U =ᵐ[classical.source] Remote.flipLaw T)
    (w : AtSwitch classical (Remote.flipLaw S) U x a y b z) : PairBounds S T (-y) := by
  have h := intrinsic_neighbors w
  refine ⟨by rw [reflect_height ht hu he y];exact trace_enclosure hu w,
    -z,-x,reflected_neighbors h,?_⟩
  have hb := flip_box w.means
  rw [flip_mean S (show x < y by linarith only [h.left.1]),
      flip_mean S (show y < z by linarith only [h.right.1]),neg_neg,neg_neg] at hb
  exact hb

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main96Chain_M -/
@[expose] public section

/-! ### Main96Chain -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 44000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b c d q r x l : ℝ} {n : ℕ}

/-- Exact count, including both endpoints. The initial no-jump condition
    matters only in the empty chain. Each subsequent center is certified
    by the preceding step. -/
theorem chain_cuts96 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (w : Saving.Near.Chain T (R (classical.fit T)) n a d)
    (ha : ¬ Irremovable classical S a) :
    let J := CutSet classical S a d
    J.Finite ∧ J.ncard = n ∧
      ∀ z ∈ J, z ∈ Ioo a d ∧ ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.2 := by
  induction w with
  | start a =>
    have h0 : CutSet classical S a a = ∅ := by
      ext z
      constructor
      · rintro ⟨⟨u,v⟩,hz⟩
        exact (ha ((le_antisymm v u) ▸ hz)).elim
      · exact fun h => h.elim
    simp [h0]
  | @add n a q b d u w ih =>
    have hab := u.next.2.2.1
    have hbd : b ≤ d := by
      have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
      linarith only [chain_gain w,hn]
    have har : a < a+q := by linarith only [u.advance.1]
    have hrb : a+q < b := by linarith only [u.incoming.length.1,(limits b).1]
    obtain ⟨one,jump⟩ := step_cuts95 ht he u
    have hb : ¬ Irremovable classical S b := by
      intro h
      have hz : b ∈ CutSet classical S a b := ⟨⟨hab.le,le_rfl⟩,h⟩
      rw [one,Set.mem_singleton_iff] at hz
      exact hrb.ne' hz
    obtain ⟨fin,card,all⟩ := ih hb
    have hnew : a+q ∉ CutSet classical S b d := fun hz => (not_le_of_gt hrb) hz.1.1
    have heq : CutSet classical S a d = insert (a+q) (CutSet classical S b d) := by
      rw [split_cuts95 S hab.le hbd,one]
      ext z
      simp [or_comm, or_left_comm, or_assoc]
    dsimp only
    rw [heq]
    refine ⟨fin.insert _,?_,?_⟩
    · rw [Set.ncard_insert_of_notMem hnew fin,card]
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨⟨har,hrb.trans_le hbd⟩,jump⟩
      obtain ⟨hz',hv⟩ := all z hz
      exact ⟨⟨hab.trans hz'.1,hz'.2⟩,hv⟩

/-- A chain containing zero or one step cannot get from the first
    exterior fixed point to a center strictly beyond 41. -/
theorem chain_min96 (w : Saving.Near.Chain T f n b d)
    (hb : b < 19.522) (hd : 41 < d) : 2 ≤ n := by
  have upper : ∀ {k : ℕ} {s t : ℝ}, Saving.Near.Chain T f k s t → t ≤ s + 11.85*k := by
    intro k s t H
    induction H with
    | start => simp
    | @add j x q c z hs _ ih =>
      rw [Nat.cast_succ]
      linarith only [hs.advance.2,hs.incoming.length.2,(limits c).2.1,ih]
  by_contra h
  have hn : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  linarith only [upper w,hb,hd,hn]

def TailCount96 (S : ℝ → ℝ) : Prop :=
  ∃ x b d l r : ℝ, |x| ≤ 4 ∧ b ∈ Ioo (10.134:ℝ) 19.522 ∧ 41 < d ∧
    0 < l ∧ 5.15 < r-l ∧ r < b ∧ CutSet classical S x b = {l,r} ∧
    (CutSet classical S b d).Finite ∧ (CutSet classical S b d).ncard ∈ Icc 2 8 ∧
    (CutSet classical S x d).Finite ∧
    (CutSet classical S x d).ncard = (CutSet classical S b d).ncard + 2 ∧
    (∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 5.075) ∧
    ∀ z ∈ CutSet classical S b d, z ∈ Ioo b d ∧
      ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.2

theorem passage_count96 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hp : Passage classical T) : TailCount96 S := by
  obtain ⟨x,a,b,l,r,hx,hj,e,_,hs,hen,hb,hi,⟨n,hn,d,w,hd⟩,_⟩ := hp
  have hhi : b < 19.522 := by linarith only [e.start.2,e.spacing.2]
  have hxb := (hj.pair.2.2.1.trans e.incoming.next.2.2.1).le
  have hbd : b ≤ d := by linarith only [hd,hhi]
  have hlr : 5.15 < r-l := by linarith only [hs.2.2,hen.1.1]
  have hrb : r < b := by linarith only [e.spacing.1,e.distance.2]
  have hl : l < r := by linarith only [hlr]
  obtain ⟨pair,jumps⟩ := two_cuts95 ht he hj e hs
  have hclear : ¬ Irremovable classical S b := by
    intro hv
    have hz : b ∈ CutSet classical S x b := ⟨⟨hxb,le_rfl⟩,hv⟩
    rw [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    exact hz.elim (hl.trans hrb).ne' hrb.ne'
  obtain ⟨fin,card,g⟩ := chain_cuts96 ht he w hclear
  have hr : r ∉ CutSet classical S b d := fun hz => (not_le_of_gt hrb) hz.1.1
  have hn' : l ∉ insert r (CutSet classical S b d) := by
    intro hz
    exact (Set.mem_insert_iff.mp hz).elim hl.ne
      (fun hv => (not_le_of_gt (hl.trans hrb)) hv.1.1)
  have heq : CutSet classical S x d = insert l (insert r (CutSet classical S b d)) := by
    rw [split_cuts95 S hxb hbd,pair]
    ext z
    simp [or_comm, or_left_comm, or_assoc]
  refine ⟨x,b,d,l,r,hx,⟨hb.1,hhi⟩,hd,by linarith only [hj.right.2,e.start.1],
    hlr,hrb,pair,fin,?_,?_,?_,?_,g⟩
  · rw [card]
    exact ⟨chain_min96 w hhi hd,hn⟩
  · rw [heq]
    exact (fin.insert _).insert _
  · rw [heq,Set.ncard_insert_of_notMem hn' (fin.insert _),Set.ncard_insert_of_notMem hr fin]
  · exact fun V hv => ⟨(jumps V hv).1,transfer_jump ht (hv.trans he) (by norm_num) hen.2.2.1⟩

theorem both_counts96 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (hp : ∀ V ∈ classical.canonical, Passage classical V) :
    TailCount96 S ∧ TailCount96 (Remote.flipLaw S) := by
  obtain ⟨T,ht,he,_,_,_,_,U,hu,_,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨passage_count96 ht he (hp _ ht),passage_count96 hu he' (hp _ hu)⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/-! ### Main105Central -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Gain
open Geo.OuterTrial.FineGate Saving.Near
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a b x y z : ℝ}

/-- The open-arc conditional expectation agrees with the half-open
    normalization used by the propagation state. No endpoint convention
    on the signal is needed. -/
theorem same_mean105 (T : ℝ → ℝ) (x y : ℝ) :
    arcMean classical T x y = μ T x y := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  change arcMean classical T x y = Outer.intervalMean classical T x y
  rw [arcMean,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,Outer.intervalMean,integral_Ioc_eq_integral_Ioo,
    ← measureReal_congr Ioo_ae_eq_Ioc,measureReal_def,div_eq_inv_mul]

/-- The actual neighbors in the propagation problem are forced by the two
    open arcs. This also identifies both conditional means. -/
theorem identify105 (ht : T ∈ classical.canonical)
    (hx : x ∈ jumps T) (hz : z ∈ jumps T)
    (hl : MatrixProof.Next T x y) (hr : MatrixProof.Next T y z)
    {l r : ℝ} (w : AtSwitch classical T T l a y b r) :
    x = l ∧ z = r ∧ MeanBox y (μ T x y) (μ T y z) := by
  have jump (t : ℝ) : Irremovable classical T t ↔ t ∈ jumps T :=
    irremovable_iff ht Filter.EventuallyEq.rfl
  obtain ⟨hle,hre⟩ := unique_neighbors (intrinsic_neighbors w) hl.1 hr.1
    ((jump _).mpr hx) ((jump _).mpr hz)
    (fun t h i => hl.2 t h ((jump _).mp i)) (fun t h i => hr.2 t h ((jump _).mp i))
  refine ⟨hle,hre,?_⟩
  rw [hle,hre,←same_mean105,←same_mean105]
  exact w.means

/-- Four real coordinates already follow from global optimality on [0,6.15].
    The widths use the bounds available before the first exterior price test. -/
theorem inner_stats105 :
    Actual (fun u => u.c ≤ 6.15 →
      u.g ∈ Ioo (5.932:ℝ) 7.565 ∧ |u.e| < 0.520 ∧
      u.dl ∈ Ioo (2.617:ℝ) 4.150 ∧ u.dr ∈ Ioo (2.617:ℝ) 4.150 ∧
      u.L ∈ Ioo (5:ℝ) 8 ∧ u.R ∈ Ioo (4.85:ℝ) 8.15) := by
  intro T ht x y z hy hx hj hz hl hr h
  obtain ⟨l,a,b,r,w⟩ := right_cover ht (by norm_num [classical]) Filter.EventuallyEq.rfl
    (canonical_main T ht) y ⟨hy.1,h⟩ ((irremovable_iff ht Filter.EventuallyEq.rfl).mpr hj)
  obtain ⟨h₁,h₂,m⟩ := identify105 ht hx hz hl hr w
  have off : |y-(μ T y z+μ T x y)/2| < 0.520 := by rw [add_comm];exact m.offset
  refine ⟨m.gap,off,m.left,m.right,?_,?_⟩
  · change y-x ∈ Ioo (5:ℝ) 8
    rw [h₁];exact w.leftWidth
  change z-y ∈ Ioo (4.85:ℝ) 8.15
  rw [h₂];exact w.rightWidth

/-- A lower bound on the first exterior exit is enough to cover the longer
    central interval. No conditions on later exterior steps are used. -/
theorem cover645_105 (ht : T ∈ classical.canonical)
    (exit : ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i)
    (h : y ∈ Icc (0:ℝ) 6.45) (hcut : Irremovable classical T y) :
    ∃ l a b r, AtSwitch classical T T l a y b r ∧ 5.15 < y-l ∧ 5.15 < r-y := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have he : T =ᵐ[classical.source] T := Filter.EventuallyEq.rfl
  have hc := canonical_main T ht
  have hm := middle_of_packet ht hk he hc
  obtain ⟨a,b,c,_,p,z,ha,hj,hb,_,hreg,hs⟩ := hc.2.2
  have length := exit (anchor95_of_junction ha hj hb)
  obtain ⟨d,x,hx,hL⟩ := branch_before hm hj ha
  have hR := arc_of_junction ht hk he hj hreg
    (show b < z by linarith only [hb.distance.1]) hb.outgoing
    (fun t H => (hb.unique t ⟨H.1,H.2.trans (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp)
  have hi := cut_from_junction ht hk he hx
  have hj' := cut_from_junction ht hk he hj
  have hz : Irremovable classical T z :=
    fun V hv => (transfer_jump ht (hv.trans he) (by norm_num) hb.jump).1
  rcases lt_trichotomy y p with hty|e|hyt
  · have htx : y ≤ x := le_of_not_gt fun hxt => (hL.interior y ⟨hxt,hty⟩).2.1 hcut
    have hd : |d| ≤ 4 := abs_le.mpr
      ⟨by linarith only [h.1,htx,hx.left.2],by linarith only [(abs_le.mp ha).2,hx.close.2.2.1]⟩
    have eq := switch_unique ht hk he hx
      ⟨by linarith only [h.1,hx.close.2.2.1,(abs_le.mp ha).2],htx.trans hx.cut.2⟩ hcut
    subst y
    obtain ⟨_,w,hw,hA⟩ := branch_before hm hx hd
    have sep := hc.2.1 d a x hx hd ha
    exact ⟨w,d,a,p,at_switch ht hk he hx hA hL (cut_from_junction ht hk he hw) hj'
      hw.right ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩ sep,
      by linarith only [hw.right.1,sep.2.1],by linarith only [sep.2.2,hj.left.1]⟩
  · subst y
    exact ⟨x,a,b,z,at_switch ht hk he hj hL hR hi hz hx.right hb.distance hs,
      by linarith only [hx.right.1,hs.2.1],by linarith only [hs.2.2,length]⟩
  exact ((hR.interior y ⟨hyt,by linarith only [h.2,hb.start.1,length]⟩).2.1 hcut).elim

theorem central_stats105
    (exit : ∀ T ∈ classical.canonical, ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i) :
    Actual (fun u => u.c ≤ 6.45 → central.holds u) := by
  intro T ht x y z hy hx hj hz hl hr h
  obtain ⟨l,a,b,r,w,dl,dr⟩ := cover645_105 ht (exit T ht) ⟨hy.1,h⟩
    ((irremovable_iff ht Filter.EventuallyEq.rfl).mpr hj)
  obtain ⟨h₁,h₂,m⟩ := identify105 ht hx hz hl hr w
  have off := abs_lt.mp m.offset
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change μ T y z - μ T x y ∈ Icc (5.843:ℝ) 7.572
    exact ⟨by linarith only [m.gap.1],by linarith only [m.gap.2]⟩
  · change y-(μ T y z + μ T x y)/2 ∈ Icc (-0.535:ℝ) 0.535
    exact ⟨by linarith only [off.1],by linarith only [off.2]⟩
  · change y-μ T x y ∈ Icc (2.52:ℝ) 4.325
    exact ⟨by linarith only [m.left.1],by linarith only [m.left.2]⟩
  · change μ T y z-y ∈ Icc (2.52:ℝ) 4.325
    exact ⟨by linarith only [m.right.1],by linarith only [m.right.2]⟩
  · change y-x ∈ Icc (5.15:ℝ) 8.30
    rw [h₁]
    exact ⟨dl.le,by linarith only [w.leftWidth.2]⟩
  change z-y ∈ Icc (5.15:ℝ) 8.30
  rw [h₂]
  exact ⟨dr.le,by linarith only [w.rightWidth.2]⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end
end
