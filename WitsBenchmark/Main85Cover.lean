/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.Main82Mean
public import WitsBenchmark.Main85Offset

public import WitsBenchmark.Main81Regular


/- Source module: Main85Radius -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

theorem inverse_fixed (ht : T ∈ p.canonical) (hc : Center (R (p.fit T)) a)
    (h : BranchData (R (p.fit T)) a a) : inverseBranch (R (p.fit T)) a a = a := by
  have h₁ := (actual ht).minimal hc h.2.1
  have h₂ := h.1 a
  unfold row at h₂
  by_contra hn
  linarith only [h₁,h₂,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem mean_radius (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (w : CentralArc S T f x a y p) (hf : inverseBranch f a a = a) :
    a-0.042*(a-x) < arcMean p S x y ∧ arcMean p S x y < a+0.042*(y-a) := by
  obtain ⟨hx,hy⟩ := w.order
  have h := arc_mean_inside ht he (hx.trans hy) (fun _ h => gentle_arc w h)
  rw [w.endpoints.1,w.endpoints.2] at h
  have l := (w.growth x a le_rfl hx hy.le).2
  have r := (w.growth a y hx.le hy le_rfl).2
  constructor <;> linarith only [l,r,hf,h.1,h.2]

/-- Both traces are included by using the branch value at the endpoint. -/
theorem risk_on_arc (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (w : CentralArc S T (R (p.fit T)) x a y p)
    (hl : a-x ≤ 4.15) (hr : y-a ≤ 4.15) (hc : R (p.fit T) a < 0.16)
    (hz : z ∈ Icc x y) :
    R (p.fit T) (inverseBranch (R (p.fit T)) a z) < 0.219 := by
  let F := inverseBranch (R (p.fit T)) a
  have h : Opt 0.04 (R (p.fit T)) z (F z) := by
    rw [← show p.k^2=0.04 by rw [hk];norm_num]
    rcases hz.1.eq_or_lt with h|h
    · subst z
      unfold F
      rw [← w.endpoints.1]
      exact (extreme_choices ht x).2.1
    rcases hz.2.eq_or_lt with h'|h'
    · subst z
      unfold F
      rw [← w.endpoints.2]
      exact (extreme_choices ht y).1.1
    unfold F
    rw [← (w.interior z ⟨h,h'⟩).1]
    exact (extreme_choices ht z).2.1
  have h₁ := h a
  unfold row at h₁
  have hz' : |z-a| ≤ 4.15 := abs_le.mpr
    ⟨by linarith only [hl,hz.1],by linarith only [hr,hz.2]⟩
  have hu : |F z-a| < 0.175 := (w.regular z hz).2.1
  have hb := mul_le_mul hz' hu.le (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb
  change R (p.fit T) (F z) < _
  linarith only [h₁,hc,(abs_le.mp hb).2,sq_nonneg (F z-a)]

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main85Box -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3400000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {a b x y z : ℝ}

/-- The four mean coordinates of the initial interval enclosure. -/
structure MeanBox (c m n : ℝ) : Prop where
  gap : n-m ∈ Ioo (5.932:ℝ) 7.565
  offset : |c-(m+n)/2| < 0.520
  left : c-m ∈ Ioo (2.617:ℝ) 4.150
  right : n-c ∈ Ioo (2.617:ℝ) 4.150

theorem mean_box {m n : ℝ} (hl : a-x ≤ 4.15) (hr : z-b ≤ 4.15)
    (hw : (a-x)+(z-b) ≤ 8.15) (hs : 6.193 < b-a) (hu : b-a < 7.222)
    (ho : |y-(a+b)/2| < 0.364)
    (hm : a-0.042*(a-x) < m ∧ m < a+0.042*(y-a))
    (hn : b-0.042*(b-y) < n ∧ n < b+0.042*(z-b)) : MeanBox y m n := by
  obtain ⟨he,hf⟩ := abs_lt.mp ho
  refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hm.2,hn.1,hs]
  · linarith only [hm.1,hn.2,hu,hw]
  · linarith only [hm.2,hn.2,hr,he,hu]
  · linarith only [hm.1,hn.1,hl,hf,hu]
  · linarith only [hm.2,he,hs]
  · linarith only [hm.1,hl,hf,hu]
  · linarith only [hn.1,hf,hs]
  · linarith only [hn.2,hr,he,hu]

def ArcRisk (f : ℝ → ℝ) (x a y : ℝ) : Prop :=
  ∀ t ∈ Icc x y, f (inverseBranch f a t) < 0.219

structure AtSwitch (p : Parameters) (S T : ℝ → ℝ) (x a y b z : ℝ) : Prop where
  prev : Irremovable p S x
  jump : Irremovable p S y
  nextCut : Irremovable p S z
  junction : Junction (R (p.fit T)) a b y
  leftArc : CentralArc S T (R (p.fit T)) x a y p
  rightArc : CentralArc S T (R (p.fit T)) y b z p
  leftWidth : y-x ∈ Ioo (5:ℝ) 8
  rightWidth : z-y ∈ Ioo (4.85:ℝ) 8.15
  centerOffset : |y-(a+b)/2| < 0.364
  means : MeanBox y (arcMean p S x y) (arcMean p S y z)
  leftRisk : ArcRisk (R (p.fit T)) x a y
  rightRisk : ArcRisk (R (p.fit T)) y b z
  traceGap : 5.843 < T y-leftSignal T y

theorem at_switch (ht : T ∈ p.canonical) (hk : p.k=0.2) (he : S =ᵐ[p.source] T)
    (hj : Junction (R (p.fit T)) a b y)
    (hL : CentralArc S T (R (p.fit T)) x a y p)
    (hR : CentralArc S T (R (p.fit T)) y b z p)
    (hx : Irremovable p S x) (hz : Irremovable p S z)
    (hl : a-x ∈ Ioo (2.5:ℝ) 4) (hr : z-b ∈ Ioo (2.15:ℝ) 4.15)
    (hs : Separated (R (p.fit T)) a b y) : AtSwitch p S T x a y b z := by
  have h := junction_offset ht hj hL.regular hR.regular hL.order.1.le hR.order.2.le
  have m := mean_radius ht he hL (inverse_fixed ht hj.pair.1 (hj.lower a ⟨le_rfl,hj.cut.1⟩))
  have n := mean_radius ht he hR (inverse_fixed ht hj.pair.2.1 (hj.higher b ⟨hj.cut.2,le_rfl⟩))
  have hjump := true_height ht hk he hj hs
  refine ⟨hx,hjump.2.2.2.1,hz,hj,hL,hR,
    ⟨by linarith only [hl.1,hj.left.1],by linarith only [hl.2,hj.left.2]⟩,
    ⟨by linarith only [hr.1,hs.2.2],by linarith only [hr.2,hj.right.2]⟩,h,?_,?_,?_,hjump.2.2.1⟩
  · exact mean_box (by linarith only [hl.2] : a-x ≤ 4.15) hr.2.le
      (by linarith only [hl.2,hr.2]) hj.close.2.2.1 hj.close.2.2.2 h m n
  · exact fun _ ht' => risk_on_arc ht hk hL (by linarith only [hl.2])
      (by linarith only [hj.left.2]) hj.close.1 ht'
  exact fun _ ht' => risk_on_arc ht hk hR (by linarith only [hj.right.2]) hr.2.le hj.close.2.1 ht'

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main80Spans -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T h : ℝ → ℝ} {a b l r x y : ℝ}

theorem cut_from_junction (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) a b x) :
    Irremovable p S x := by
  apply (intrinsic_tie_iff ht he).mpr
  rw [show p.k^2=0.04 by rw [hk];norm_num]
  exact (hj.unique x hj.cut).mpr rfl

/-- Match the two cuts defining an analytic branch with the intrinsic
successive switches of the original law. -/
theorem consecutive_arc (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T)))
    (ha : Center (R (p.fit T)) a) (hi : |a| ≤ 4)
    (ha' : a ∈ Ioo l r) (hl : Irremovable p S l) (hr : Irremovable p S r)
    (hn : ∀ z ∈ Ioo l r, ¬ Irremovable p S z) :
    CentralArc S T (R (p.fit T)) l a r p := by
  obtain ⟨x,L,y,U,hj,hj',_,_,hw⟩ := hm.1 a ha hi
  have el : L=l := by
    rcases lt_trichotomy L l with h|e|h
    · exact ((hw.interior l ⟨h,ha'.1.trans hw.order.2⟩).2.1 hl).elim
    · exact e
    exact (hn L ⟨h,hw.order.1.trans ha'.2⟩ (cut_from_junction ht hk he hj)).elim
  have er : U=r := by
    rcases lt_trichotomy U r with h|e|h
    · exact (hn U ⟨ha'.1.trans hw.order.2,h⟩ (cut_from_junction ht hk he hj')).elim
    · exact e
    exact ((hw.interior r ⟨hw.order.1.trans ha'.2,h⟩).2.1 hr).elim
  rw [el,er] at hw
  exact hw

/-- The two quantitative exterior windows enclose either one full analytic
branch or two full analytic branches of a common canonical law. -/
def AnalyticCore (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u < -6.15 ∧ v < 0 ∧ 0 < l ∧ 6.15 < r ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    ((∃ c, |c| ≤ 4 ∧ l-v ∈ Ioo (5.4:ℝ) 8 ∧ CentralArc S T (R (p.fit T)) v c l p) ∨
     ∃ q d c, q ∈ Ioo (-1.3:ℝ) 1.3 ∧ |d| ≤ 4 ∧ |c| ≤ 4 ∧
       q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
       (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
       CentralArc S T (R (p.fit T)) v d q p ∧ CentralArc S T (R (p.fit T)) q c l p)

theorem spans_of_packets (hk : p.k=0.2) (hw : BothPackets p S h) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧ AnalyticCore p S T := by
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,hr⟩ := wing_of_middle ht hk he hm
  obtain ⟨d,v,u,hl⟩ := wing_of_middle hu hk he' (middle_of_packet hu hk he' hd'.core)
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
  refine ⟨T,ht,he,hh,-u,-v,l,r,by linarith only [hl.right.1],
    by linarith only [hl.left.1],hr.left.1,hr.right.1,hL,hr.window,?_⟩
  rcases core_pattern ht hk he hd.core hr hl with ⟨hs,hn⟩ | ⟨q,hq,hv',hl',hj,hn⟩
  · exact Or.inl ⟨c,hr.inside,hs,consecutive_arc ht hk he hm hr.center hr.inside
      ⟨by linarith only [hl.offset.1,hdc],by linarith only [hr.offset.1]⟩ hv hℓ hn⟩
  have hi : Irremovable p S q := fun V hV => (hj V hV).1
  have hq₁ : -v < q := by linarith only [hv'.1]
  have hq₂ : q < l := by linarith only [hl'.1]
  have hdq : -d < q := by
    apply lt_of_not_ge
    intro hle
    exact hl.clear (-q) ⟨by linarith only [hle],by linarith only [hq₁]⟩ (reverse_irremovable hi)
  have hqc : q < c := lt_of_not_ge fun hle => hr.clear q ⟨hle,hq₂⟩ hi
  right
  refine ⟨q,-d,c,hq,hd₁,hr.inside,hv',hl',hj,
    consecutive_arc ht hk he hm hd₀ hd₁ ⟨by linarith only [hl.offset.1],hdq⟩ hv hi ?_,
    consecutive_arc ht hk he hm hr.center hr.inside ⟨hqc,by linarith only [hr.offset.1]⟩ hi hℓ ?_⟩
  · exact fun z hz hi' => hz.2.ne ((hn z ⟨hz.1,hz.2.trans hq₂⟩).mp hi')
  exact fun z hz hi' => hz.1.ne' ((hn z ⟨hq₁.trans hz.1,hz.2⟩).mp hi')

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main85Cover -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

theorem branch_before (hm : MiddleBounds p S T f)
    (hj : Junction f a b y) (ha : |a| ≤ 4) :
    ∃ d x, Junction f d a x ∧ CentralArc S T f x a y p := by
  obtain ⟨d,x,c,t,hx,ht,_,_,hw⟩ := hm.1 a hj.pair.1 ha
  have e := Geo.next_unique ht.pair hj.pair
  subst c
  have eq := (hj.unique t ht.cut).mp ((ht.unique t ht.cut).mpr rfl)
  subst t
  exact ⟨d,x,hx,hw⟩

def RightCover (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 6.15, Irremovable p S y → ∃ x a b z, AtSwitch p S T x a y b z

/-- No enumeration of the global jumps is assumed. The last central
center and its predecessor suffice to cover this entire half interval. -/
theorem right_cover (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) : RightCover p S T := by
  have hm := middle_of_packet ht hk he hc
  obtain ⟨a,b,c,_,y,z,ha,hj,hb,_,hreg,hs⟩ := hc.2.2
  obtain ⟨d,x,hx,hL⟩ := branch_before hm hj ha
  have hR := arc_of_junction ht hk he hj hreg
    (show b < z by linarith only [hb.distance.1]) hb.outgoing
    (fun t h => (hb.unique t ⟨h.1,h.2.trans
      (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp)
  have hi := cut_from_junction ht hk he hx
  have hj' := cut_from_junction ht hk he hj
  have hz : Irremovable p S z := fun V hv => (transfer_jump ht (hv.trans he) (by norm_num) hb.jump).1
  intro t h hcut
  rcases lt_trichotomy t y with hty|e|hyt
  · have htx : t ≤ x := le_of_not_gt fun hxt => (hL.interior t ⟨hxt,hty⟩).2.1 hcut
    have hd : |d| ≤ 4 := abs_le.mpr
      ⟨by linarith only [h.1,htx,hx.left.2],by linarith only [(abs_le.mp ha).2,hx.close.2.2.1]⟩
    have eq := switch_unique ht hk he hx
      ⟨by linarith only [h.1,hx.close.2.2.1,(abs_le.mp ha).2],htx.trans hx.cut.2⟩ hcut
    subst t
    obtain ⟨_,w,hw,hA⟩ := branch_before hm hx hd
    exact ⟨w,d,a,y,at_switch ht hk he hx hA hL (cut_from_junction ht hk he hw) hj'
      hw.right ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩ (hc.2.1 d a x hx hd ha)⟩
  · subst t
    exact ⟨x,a,b,z,at_switch ht hk he hj hL hR hi hz hx.right hb.distance hs⟩
  exact ((hR.interior t ⟨hyt,by linarith only [h.2,hb.start.1,hb.distance.1]⟩).2.1 hcut).elim

end Wits.Gaussian.V14.Staircase.Central77
end
end
