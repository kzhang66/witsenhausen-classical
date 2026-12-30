/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP118Traces
public import WitsBenchmark.WarmReplayAffine_T

public import WitsBenchmark.WarmReplayGeoTables
public import WitsBenchmark.V14CP98Proof014_T


/- Source module: Main77Arcs_M -/
@[expose] public section

/-! ### Main77Arcs -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f h : ℝ → ℝ} {a b l r x y : ℝ}

/-- Quantitative bounds for the inverse branch at the two interior traces.
The value at the right end is the left limit, not the next branch's value. -/
structure CentralArc (S T f : ℝ → ℝ) (l a r : ℝ) (p : Parameters) : Prop where
  order : l < a ∧ a < r
  regular : Regular f a l r
  endpoints : T l = inverseBranch f a l ∧ leftSignal T r = inverseBranch f a r
  interior : ∀ x ∈ Ioo l r, T x = inverseBranch f a x ∧ ¬ Irremovable p S x ∧
    AnalyticAt ℝ T x ∧ deriv T x ∈ Ioo (0:ℝ) 0.042
  diameter : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
    |inverseBranch f a x - inverseBranch f a y| < 0.35
  growth : ∀ x y, l ≤ x → x < y → y ≤ r →
    0 < inverseBranch f a y - inverseBranch f a x ∧
    inverseBranch f a y - inverseBranch f a x < 0.042*(y-x)

theorem arc_from_interior (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hl : l < a) (hr : a < r) (hreg : Regular f a l r)
    (hm : ∀ x ∈ Ioo l r, T x = inverseBranch f a x) :
    CentralArc S T f l a r p := by
  have hlr := hl.trans hr
  have hlim : Tendsto T (𝓝[<] r) (𝓝 (leftSignal T r)) :=
    (mono_choice p.Kpos (Remote.canonical_policy ht).opt).tendsto_nhdsLT r
  have hright : T =ᶠ[𝓝[>] l] inverseBranch f a := by
    filter_upwards [Ioo_mem_nhdsGT hlr] with z hz using hm z hz
  have hleft : T =ᶠ[𝓝[<] r] inverseBranch f a := by
    filter_upwards [Ioo_mem_nhdsLT hlr] with z hz using hm z hz
  have el := tendsto_nhds_unique ((ht.2.2 l).congr' hright)
    ((hreg l ⟨le_rfl,hlr.le⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have er := tendsto_nhds_unique (hlim.congr' hleft)
    ((hreg r ⟨hlr.le,le_rfl⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨⟨hl,hr⟩,hreg,⟨el,er⟩,?_,?_,?_⟩
  · intro z hz
    have heq : T =ᶠ[𝓝 z] inverseBranch f a := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with v hv using hm v hv
    have hz' := hreg z ⟨hz.1.le,hz.2.le⟩
    have ha : AnalyticAt ℝ T z := hz'.1.congr heq.symm
    have hd := hz'.1.differentiableAt.hasDerivAt.congr_of_eventuallyEq heq
    exact ⟨hm z hz,fun hj => hj T he.symm ha.continuousAt,ha,hd.deriv.symm ▸ hz'.2.2.2⟩
  · intro u hu v hv
    have hu' := abs_lt.mp (hreg u hu).2.1
    have hv' := abs_lt.mp (hreg v hv).2.1
    rw [abs_lt]
    constructor <;> linarith only [hu'.1,hu'.2,hv'.1,hv'.2]
  intro u v hlu huv hvr
  have sub : Icc u v ⊆ Icc l r := Icc_subset_Icc hlu hvr
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (inverseBranch f a)
    (deriv (inverseBranch f a)) huv
    (fun z h => (hreg z (sub h)).1.continuousAt.continuousWithinAt)
    (fun z h => (hreg z (sub ⟨h.1.le,h.2.le⟩)).1.differentiableAt.hasDerivAt)
  have hdz : deriv (inverseBranch f a) z ∈ Ioo (0:ℝ) 0.042 :=
    (hreg z (sub ⟨hz.1.le,hz.2.le⟩)).2.2.2
  rw [heq] at hdz
  exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr huv)).mp hdz.1,
    (div_lt_iff₀ (sub_pos.mpr huv)).mp hdz.2⟩

theorem true_height (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) a b r)
    (hs : Separated (R (p.fit T)) a b r) :
    2.7 < r-a ∧ 2.7 < b-r ∧ 5.843 < T r-leftSignal T r ∧
    Irremovable p S r ∧ ∀ V, V =ᵐ[p.source] S → EssentialJump V r 5.843 := by
  obtain ⟨hlo,hhi⟩ := extreme_choices ht r
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hlo hhi
  have a₁ := hlo.2 (hj.lower r ⟨hj.cut.1,le_rfl⟩).1
  have b₁ := hhi.2 (hj.higher r ⟨le_rfl,hj.cut.2⟩).1
  have hh := hs.1.trans_le (sub_le_sub b₁ a₁)
  refine ⟨hs.2.1,hs.2.2,hh,(irremovable_iff ht he).mpr ?_,?_⟩
  · linarith only [hh]
  exact fun V hv => transfer_jump ht (hv.trans he) (by norm_num) hh

theorem arc_of_junction (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) b a l)
    (hreg : Regular (R (p.fit T)) a l r) (har : a < r)
    (hrow : ∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x)
    (hu : ∀ x ∈ Icc a r, Tie (R (p.fit T)) x → x=r) :
    CentralArc S T (R (p.fit T)) l a r p := by
  apply arc_from_interior ht he (by linarith only [hj.right.1]) har hreg
  intro z hz
  have chose (hv : Opt 0.04 (R (p.fit T)) z (inverseBranch (R (p.fit T)) a z))
      (hnot : ¬ Tie (R (p.fit T)) z) : T z = inverseBranch (R (p.fit T)) a z := by
    have h := (extreme_choices ht z).2
    rw [show p.k^2=0.04 by rw [hk]; norm_num] at h
    exact le_antisymm (le_of_not_gt fun hh => hnot ⟨_,_,hh,hv,h.1⟩) (h.2 hv)
  rcases le_total z a with h|h
  · exact chose (hj.higher z ⟨hz.1.le,h⟩).1 fun v =>
      hz.1.ne' ((hj.unique z ⟨hj.cut.1.trans hz.1.le,h⟩).mp v)
  exact chose (hrow z ⟨h,hz.2.le⟩).1 fun v => hz.2.ne (hu z ⟨h,hz.2.le⟩ v)
end Wits.Gaussian.V14.Staircase.Central77
end
end

/-! ### Main77Packets -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f h : ℝ → ℝ} {a b l r x y g : ℝ}

theorem reflected_ae (he : S =ᵐ[p.source] T) :
    Remote.flipLaw S =ᵐ[p.source] Remote.flipLaw T := by
  have hm : S =ᵐ[p.source.map (fun x => -x)] T := by
    have hz : p.source.map (fun x => -x) = p.source := Remote.reflect_map _
    rw [hz]
    exact he
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hm] with z hz
  exact congrArg Neg.neg hz

theorem reflected_jump (hj : EssentialJump (Remote.flipLaw S) r g) :
    EssentialJump S (-r) g := by
  constructor
  · intro hc
    apply hj.1
    have hn : ContinuousAt (fun t : ℝ => -t) r := continuousAt_id.neg
    exact (hc.comp hn).neg
  intro l u hl hu
  obtain ⟨x,hx,y,hy,hd⟩ := hj.2 (-u) (-l) (by linarith only [hu]) (by linarith only [hl])
  refine ⟨-y,⟨by linarith only [hy.2],by linarith only [hy.1]⟩,
    -x,⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  unfold Remote.flipLaw at hd
  linarith only [hd]

/-- All the inputs from the central estimates needed by the entry argument. -/
structure PacketData (p : Parameters) (T : ℝ → ℝ) : Prop where
  loc : Location.Located (R (p.fit T))
  number : Geo.Count (R (p.fit T))
  windows : Geo.Locations (R (p.fit T))
  core : MainAndOuter (R (p.fit T)) T

/-- The two active choices and the quantitative jumps transfer to every version
    of the raw signal. The incoming and outgoing cuts are strictly positive. -/
def EntryWitness (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∃ c a b l r, |c| ≤ 4 ∧ Junction (R (p.fit T)) c a l ∧
    Geo.Exterior (R (p.fit T)) T a b r ∧
    0 < l ∧ 2.7 < l-c ∧ 2.7 < a-l ∧ 2.15 < r-a ∧ 4.85 < r-l ∧
    5.843 < T l-leftSignal T l ∧ 4.2 < T r-leftSignal T r ∧
    ∀ V, V =ᵐ[p.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2

theorem witnessed (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) :
    EntryWitness p S T := by
  obtain ⟨c,a,b,_,l,r,hc',hj,hb,_,_,hs⟩ := hc.2.2
  obtain ⟨hl,hu⟩ := extreme_choices ht l
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hl hu
  have h₁ : leftSignal T l ≤ inverseBranch (R (p.fit T)) c l :=
    hl.2 (hj.lower l ⟨hj.cut.1,le_rfl⟩).1
  have h₂ : inverseBranch (R (p.fit T)) a l ≤ T l :=
    hu.2 (hj.higher l ⟨le_rfl,hj.cut.2⟩).1
  have hh := hs.1.trans_le (sub_le_sub h₂ h₁)
  have hpos : 0 < l := by linarith only [hb.start.1,hj.right.2]
  have hw : 4.85 < r-l := by linarith only [hs.2.2,hb.distance.1]
  have hjump : 4.2 < T r - leftSignal T r := by linarith only [hb.jump]
  refine ⟨c,a,b,l,r,hc',hj,hb,hpos,hs.2.1,hs.2.2,hb.distance.1,hw,hh,hjump,?_⟩
  intro V hv
  exact ⟨transfer_jump ht (hv.trans he) (by norm_num) hh,
    transfer_jump ht (hv.trans he) (by norm_num) hjump⟩

def BothPackets (p : Parameters) (S h : ℝ → ℝ) : Prop :=
  ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧ p.fit S = p.fit T ∧
    PacketData p T ∧ EntryWitness p S T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Remote.flipLaw S =ᵐ[p.source] U ∧ PacketData p U ∧ EntryWitness p (Remote.flipLaw S) U

theorem packets_of_checks (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k=0.2) (hp : p.σ=5) {D : Route.Vertex → ℤ} {F : ℤ → ℤ → ℕ → ℝ}
    (hi : Chain.IntegerChecks D) (hr : Geo.RealTables p F) : BothPackets p S h := by
  obtain ⟨t,ht,hst⟩ := p.exact_optimal_rep ha ho
  have hc := (p.in_canonical ht).1
  have hfit : p.fit S = p.fit (p.T t) := congrArg post (Measure.map_congr hst.1)
  have hh : h =ᵐ[volume] p.fit (p.T t) := by
    rw [← hfit]
    apply (refit_eq p.source_moment.1 ha (p.k^2)).mp
    exact le_antisymm (ho.le.trans (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha)))
      (refit p.source_moment.1 ha _)
  obtain ⟨hcore,U,hu,hflip,hcore'⟩ := Geo.regular_by_integer hc hk hp hi hr
  have he' : Remote.flipLaw S =ᵐ[p.source] U := (reflected_ae hst.1).trans hflip.symm
  obtain ⟨hl,hn,hw⟩ := Geo.located_by_integer hc hk hp hi
  obtain ⟨hl',hn',hw'⟩ := Geo.located_by_integer hu hk hp hi
  exact ⟨p.T t,hc,hst.1,hh,hfit,⟨hl,hn,hw,hcore⟩,witnessed hc hk hst.1 hcore,
    U,hu,hflip,he',⟨hl',hn',hw',hcore'⟩,witnessed hu hk he' hcore'⟩

/-- Two distinct jumps on each side, with no symmetry assumption on the signal. -/
def FourJumps (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u < v ∧ v < 0 ∧ 0 < l ∧ l < r ∧ 4.85 < v-u ∧ 4.85 < r-l ∧
    ∀ V, V =ᵐ[p.source] S → EssentialJump V u 4.2 ∧ EssentialJump V v 5.843 ∧
      EssentialJump V l 5.843 ∧ EssentialJump V r 4.2

theorem four_of_packets (hp : BothPackets p S h) : FourJumps p S := by
  obtain ⟨_,_,_,_,_,_,hR,_,_,_,_,_,hL⟩ := hp
  obtain ⟨_,_,_,l,r,_,_,_,hl,_,_,_,hw,_,_,h1⟩ := hR
  obtain ⟨_,_,_,v,u,_,_,_,hv,_,_,_,hd,_,_,h2⟩ := hL
  refine ⟨-u,-v,l,r,by linarith only [hd],by linarith only [hv],hl,
    by linarith only [hw],by linarith only [hd],hw,?_⟩
  intro V he
  obtain ⟨hv',hu'⟩ := h2 _ (reflected_ae he)
  exact ⟨reflected_jump hu',reflected_jump hv',h1 V he⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end
end

/- Source module: Main77Central -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S h : ℝ → ℝ}

theorem every_optimal_central (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k=0.2) (hp : p.σ=5) : BothPackets p S h ∧ FourJumps p S := by
  have w := packets_of_checks ha ho hk hp E5.integer_checks (Geo.tables_checked hp)
  exact ⟨w,four_of_packets w⟩

theorem classical_four (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) : FourJumps classical S :=
  (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).2

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main77Middle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ}

def JumpBounds (p : Parameters) (S T : ℝ → ℝ) (a b r : ℝ) : Prop :=
  2.7 < r-a ∧ 2.7 < b-r ∧ 5.843 < T r-leftSignal T r ∧
    Irremovable p S r ∧ ∀ V, V =ᵐ[p.source] S → EssentialJump V r 5.843

def MiddleBounds (p : Parameters) (S T f : ℝ → ℝ) : Prop :=
  (∀ a, Center f a → |a| ≤ 4 →
    ∃ x l y r, Junction f x a l ∧ Junction f a y r ∧ 5 < r-l ∧ r-l < 8 ∧
      CentralArc S T f l a r p) ∧
  (∀ a b r, Junction f a b r → |a| ≤ 4 → |b| ≤ 4 → JumpBounds p S T a b r) ∧
  (∃ c a b l r, |c| ≤ 4 ∧ Junction f c a l ∧ Geo.Exterior f T a b r ∧
    JumpBounds p S T c a l ∧ 4.85 < r-l ∧ r-l < 8.15 ∧ CentralArc S T f l a r p)

theorem middle_of_packet (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) :
    MiddleBounds p S T (R (p.fit T)) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha ha'
    obtain ⟨x,l,y,r,hj,hj',hr⟩ := hc.1 a ha ha'
    have ha₀ : a < r := by linarith only [hj'.left.1]
    refine ⟨x,l,y,r,hj,hj',by linarith only [hj.right.1,hj'.left.1],
      by linarith only [hj.right.2,hj'.left.2],arc_of_junction ht hk he hj hr ha₀ hj'.lower ?_⟩
    intro z hz
    exact (hj'.unique z ⟨hz.1,hz.2.trans hj'.cut.2⟩).mp
  · intro a b r hj ha hb
    exact true_height ht hk he hj (hc.2.1 a b r hj ha hb)
  obtain ⟨c,a,b,_,l,r,hc',hj,hb,_,hr,hs⟩ := hc.2.2
  have ha₀ : a < r := by linarith only [hb.distance.1]
  refine ⟨c,a,b,l,r,hc',hj,hb,true_height ht hk he hj hs,
    by linarith only [hs.2.2,hb.distance.1],by linarith only [hj.right.2,hb.distance.2],
    arc_of_junction ht hk he hj hr ha₀ hb.outgoing ?_⟩
  intro z hz
  exact (hb.unique z ⟨hz.1,hz.2.trans (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main77Windows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U : ℝ → ℝ}

/-- A full branch and its bounding switches, stated on the original probability space. -/
structure AdjacentWindow (p : Parameters) (S : ℝ → ℝ) (l r g₁ g₂ : ℝ) : Prop where
  spacing : r-l ∈ Ioo (4.85:ℝ) 8.15
  atEnds : ∀ V, V =ᵐ[p.source] S → EssentialJump V l g₁ ∧ EssentialJump V r g₂
  noInteriorJump : ∀ x ∈ Ioo l r, ¬ Irremovable p S x

theorem right_window (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ l r : ℝ, l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
      AdjacentWindow p S l r 5.843 4.2 := by
  obtain ⟨c,a,b,l,r,_,hj,hb,hsep,hd,hD,ha⟩ := hm.2.2
  have hl : 0 < l := by linarith only [hj.right.2,hb.start.1]
  have hu : l < 8.522 := by linarith only [hsep.2.1,hb.start.2]
  have hv : 6.15 < r := by linarith only [hb.start.1,hb.distance.1]
  have hw : r < 15.372 := by linarith only [hb.start.2,hb.distance.2]
  refine ⟨l,r,⟨hl,hu⟩,⟨hv,hw⟩,⟨hd,hD⟩,?_,?_⟩
  · intro V hV
    exact ⟨hsep.2.2.2.2 V hV, transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  exact fun x hx => (ha.interior x hx).2.1

theorem reverse_window {l r a b : ℝ} (hw : AdjacentWindow p (Remote.flipLaw S) l r a b) :
    AdjacentWindow p S (-r) (-l) b a := by
  refine ⟨⟨by linarith only [hw.spacing.1],by linarith only [hw.spacing.2]⟩,?_,?_⟩
  · intro V hV
    obtain ⟨h1,h2⟩ := hw.atEnds _ (reflected_ae hV)
    exact ⟨reflected_jump h2,reflected_jump h1⟩
  intro x hx hj
  apply hw.noInteriorJump (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  intro V hV hc
  have e : Remote.flipLaw (Remote.flipLaw S) = S := by
    funext z
    simp only [Remote.flipLaw,neg_neg]
  have he := reflected_ae hV
  rw [e] at he
  apply hj _ he
  have hn : ContinuousAt (fun t : ℝ => -t) x := continuousAt_id.neg
  exact (hc.comp hn).neg

theorem windows_of_packets (ht : T ∈ p.canonical) (hu : U ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (he' : Remote.flipLaw S =ᵐ[p.source] U)
    (hc : MainAndOuter (R (p.fit T)) T) (hc' : MainAndOuter (R (p.fit U)) U) :
    ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
      l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
      AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 := by
  obtain ⟨l,r,hl,hr,hR⟩ := right_window ht he (middle_of_packet ht hk he hc)
  obtain ⟨v,u,hv,hu',hL⟩ := right_window hu he' (middle_of_packet hu hk he' hc')
  exact ⟨-u,-v,l,r,⟨by linarith only [hu'.2],by linarith only [hu'.1]⟩,
    ⟨by linarith only [hv.2],by linarith only [hv.1]⟩,hl,hr,reverse_window hL,hR⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main77Core -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U f : ℝ → ℝ} {x y z q : ℝ}

theorem switch_unique (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) x y q)
    (hz : z ∈ Icc x y) (hi : Irremovable p S z) : z = q := by
  obtain ⟨h1,h2⟩ := extreme_choices ht z
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at h1 h2
  exact (hj.unique z hz).mp ⟨_,_,(irremovable_iff ht he).mp hi,h1.1,h2.1⟩

/-- Any two distinct interior centers must be adjacent. A third would
require two gaps above 6.193 in a segment of length eight. -/
theorem between_centers (hc : MainAndOuter f T) (hx : Center f x)
    (hy : Center f y) (hx' : |x| ≤ 4) (hy' : |y| ≤ 4) (hxy : x < y) :
    ∃ r, Junction f x y r ∧ Separated f x y r := by
  obtain ⟨_,_,w,r,_,hj,_⟩ := hc.1 x hx hx'
  have hw := hj.pair.2.2.2 y hy hxy
  have hn : w = y := by
    by_contra h
    have hw' : |w| ≤ 4 := abs_le.mpr ⟨(abs_le.mp hx').1.trans hj.pair.2.2.1.le,
      hw.trans (abs_le.mp hy').2⟩
    obtain ⟨_,_,v,_,_,hj',_⟩ := hc.1 w hj.pair.2.1 hw'
    have hv := hj'.pair.2.2.2 y hy (lt_of_le_of_ne hw h)
    linarith only [(abs_le.mp hx').1,(abs_le.mp hy').2,hj.close.2.2.1,hj'.close.2.2.1,hv]
  subst w
  exact ⟨r,hj,hc.2.1 x y r hj hx' hy'⟩

structure Wing (p : Parameters) (S f : ℝ → ℝ) (c l r : ℝ) : Prop where
  center : Center f c
  inside : |c| ≤ 4
  last : ∀ x, Center f x → |x| ≤ 4 → x ≤ c
  offset : l-c ∈ Ioo (2.7:ℝ) 4
  left : l ∈ Ioo (0:ℝ) 8.522
  right : r ∈ Ioo (6.15:ℝ) 15.372
  window : AdjacentWindow p S l r 5.843 4.2
  clear : ∀ z ∈ Ico c l, ¬ Irremovable p S z

theorem wing_of_middle (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r, Wing p S (R (p.fit T)) c l r := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

theorem reverse_irremovable (hi : Irremovable p S z) :
    Irremovable p (Remote.flipLaw S) (-z) := by
  intro V hV hc
  have e : Remote.flipLaw (Remote.flipLaw S) = S := by
    funext t
    simp only [Remote.flipLaw,neg_neg]
  have he := reflected_ae hV
  rw [e] at he
  apply hi _ he
  have hn : ContinuousAt (fun t : ℝ => -t) z := continuousAt_id.neg
  exact (hc.comp hn).neg

/-- The two innermost switches enclose one complete branch, or two
complete branches separated by exactly one further genuine switch. -/
def CorePattern (p : Parameters) (S : ℝ → ℝ) (v l : ℝ) : Prop :=
  (l-v ∈ Ioo (5.4:ℝ) 8 ∧ ∀ z ∈ Ioo v l, ¬ Irremovable p S z) ∨
  ∃ q ∈ Ioo (-1.3:ℝ) 1.3, q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
    (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
    ∀ z ∈ Ioo v l, Irremovable p S z ↔ z=q

theorem core_pattern {c d l r u v : ℝ} (ht : T ∈ p.canonical)
    (hk : p.k=0.2) (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T)
    (hw : Wing p S (R (p.fit T)) c l r)
    (hw' : Wing p (Remote.flipLaw S) (fun x => R (p.fit T) (-x)) d v u) :
    CorePattern p S (-v) l := by
  have hd := (center_reflected _ _).mp hw'.center
  have hd' : |-d| ≤ 4 := by simpa only [abs_neg] using hw'.inside
  have hdc := hw.last _ hd hd'
  have hz {z : ℝ} (h : z ∈ Ioo (-v) l) (hi : Irremovable p S z) :
      z ∈ Ioo (-d) c := by
    constructor
    · apply lt_of_not_ge
      intro hle
      exact hw'.clear (-z) ⟨by linarith only [hle],by linarith only [h.1]⟩
        (reverse_irremovable hi)
    exact lt_of_not_ge fun hle => hw.clear z ⟨hle,h.2⟩ hi
  rcases hdc.eq_or_lt with e|h
  · left
    refine ⟨⟨by linarith only [e,hw.offset.1,hw'.offset.1],
      by linarith only [e,hw.offset.2,hw'.offset.2]⟩,?_⟩
    intro z h hi
    have hh := hz h hi
    exact (hh.1.trans hh.2).ne e
  obtain ⟨q,hj,hs⟩ := between_centers hc hd hw.center hd' hw.inside h
  have hq := true_height ht hk he hj hs
  right
  refine ⟨q,⟨by linarith only [hq.1,(abs_le.mp hd').1],
    by linarith only [hq.2.1,(abs_le.mp hw.inside).2]⟩,
    ⟨by linarith only [hq.1,hw'.offset.1],by linarith only [hj.left.2,hw'.offset.2]⟩,
    ⟨by linarith only [hq.2.1,hw.offset.1],by linarith only [hj.right.2,hw.offset.2]⟩,
    hq.2.2.2.2,?_⟩
  intro z h
  constructor
  · intro hi
    have hh := hz h hi
    exact switch_unique ht hk he hj ⟨hh.1.le,hh.2.le⟩ hi
  rintro rfl
  exact hq.2.2.2.1


/-- On a certified interval containing [-6.15, 6.15] there are exactly
four or five irremovable jumps, with all five thresholds explicit. -/
def CentralBlock (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
    l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    CorePattern p S v l

theorem block_of_packets {h : ℝ → ℝ} (hk : p.k=0.2) (hw : BothPackets p S h) :
    CentralBlock p S := by
  obtain ⟨T,ht,he,_,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  obtain ⟨c,l,r,hr⟩ := wing_of_middle ht hk he (middle_of_packet ht hk he hd.core)
  obtain ⟨d,v,u,hl⟩ := wing_of_middle hu hk he' (middle_of_packet hu hk he' hd'.core)
  have er : R (p.fit U) = fun x => R (p.fit T) (-x) := by
    obtain ⟨V,_,hv,hv'⟩ := Geo.reflected ht
    have ef : p.fit U = p.fit V := congrArg post (Measure.map_congr (hflip.trans hv.symm))
    rw [ef]
    exact funext hv'
  rw [er] at hl
  exact ⟨-u,-v,l,r,⟨by linarith only [hl.right.2],by linarith only [hl.right.1]⟩,
    ⟨by linarith only [hl.left.2],by linarith only [hl.left.1]⟩,hr.left,hr.right,
    reverse_window hl.window,hr.window,core_pattern ht hk he hd.core hr hl⟩


end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main77Census -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S : ℝ → ℝ} {u v l r a b z : ℝ}

/-- A closed interval, including switches exactly on its boundary. -/
def CutSet (p : Parameters) (S : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Icc a b ∧ Irremovable p S x}

theorem window_cuts (hw : AdjacentWindow p S u v a b) :
    Irremovable p S u ∧ Irremovable p S v :=
  ⟨fun V hv => (hw.atEnds V hv).1.1,fun V hv => (hw.atEnds V hv).2.1⟩

theorem bracketed (h1 : AdjacentWindow p S u v 4.2 5.843)
    (h2 : AdjacentWindow p S l r 5.843 4.2) (hvl : v < l) :
    z ∈ CutSet p S u r ↔ z = u ∨ z = v ∨ z = l ∨ z = r ∨
      z ∈ Ioo v l ∧ Irremovable p S z := by
  have huv : u < v := by linarith only [h1.spacing.1]
  have hlr : l < r := by linarith only [h2.spacing.1]
  constructor
  · rintro ⟨⟨huz,hzr⟩,hi⟩
    rcases huz.eq_or_lt with he|hu
    · exact Or.inl he.symm
    right
    rcases lt_trichotomy z v with hz|he|hz
    · exact (h1.noInteriorJump z ⟨hu,hz⟩ hi).elim
    · exact Or.inl he
    right
    rcases lt_trichotomy z l with hh|he|hh
    · exact Or.inr (Or.inr ⟨⟨hz,hh⟩,hi⟩)
    · exact Or.inl he
    right
    rcases hzr.eq_or_lt with he|hr
    · exact Or.inl he
    exact (h2.noInteriorJump z ⟨hh,hr⟩ hi).elim
  rintro (rfl|rfl|rfl|rfl|⟨hz,hi⟩)
  · exact ⟨⟨le_rfl,(huv.trans (hvl.trans hlr)).le⟩,(window_cuts h1).1⟩
  · exact ⟨⟨huv.le,(hvl.trans hlr).le⟩,(window_cuts h1).2⟩
  · exact ⟨⟨(huv.trans hvl).le,hlr.le⟩,(window_cuts h2).1⟩
  · exact ⟨⟨(huv.trans (hvl.trans hlr)).le,le_rfl⟩,(window_cuts h2).2⟩
  exact ⟨⟨(huv.trans hz.1).le,(hz.2.trans hlr).le⟩,hi⟩

def ClosedCensus (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
    l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧ u < v ∧ l < r ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    ((CutSet p S u r = {u,v,l,r} ∧ l-v ∈ Ioo (5.4:ℝ) 8) ∨
    ∃ q ∈ Ioo (-1.3:ℝ) 1.3, q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
      (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
      CutSet p S u r = {u,v,q,l,r})

theorem closed_census (hw : CentralBlock p S) : ClosedCensus p S := by
  obtain ⟨u,v,l,r,hu,hv,hl,hr,h1,h2,hc⟩ := hw
  have hvl := hv.2.trans hl.1
  refine ⟨u,v,l,r,hu,hv,hl,hr,by linarith only [h1.spacing.1],
    by linarith only [h2.spacing.1],h1,h2,?_⟩
  rcases hc with ⟨hg,hn⟩|⟨q,hq,hv',hl',hj,hn⟩
  · left
    refine ⟨?_,hg⟩
    ext z
    have hnot : ¬(z ∈ Ioo v l ∧ Irremovable p S z) := fun h => hn z h.1 h.2
    rw [bracketed h1 h2 hvl]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hnot,or_false]
  right
  refine ⟨q,hq,hv',hl',hj,?_⟩
  ext z
  have he : z ∈ Ioo v l ∧ Irremovable p S z ↔ z=q := by
    constructor
    · exact fun h => (hn z h.1).mp h.2
    rintro rfl
    exact ⟨⟨by linarith only [hv'.1],by linarith only [hl'.1]⟩,
      fun V hV => (hj V hV).1⟩
  rw [bracketed h1 h2 hvl,he]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Source module: Main81Regular -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h f : ℝ → ℝ} {a b l r x y : ℝ}

def Gentle (T : ℝ → ℝ) (x : ℝ) : Prop :=
  AnalyticAt ℝ T x ∧ deriv T x ∈ Ioo (0:ℝ) 0.042

theorem gentle_arc (ha : CentralArc S T f l a r p) (hx : x ∈ Ioo l r) : Gentle T x :=
  (ha.interior x hx).2.2

theorem continuous_version (ht : T ∈ p.canonical) (he : U =ᵐ[p.source] T)
    (hc : ContinuousAt U x) : U x = T x :=
  tendsto_nhds_unique_of_frequently_eq (hc.continuousWithinAt (s := Ioi x))
    (ht.2.2 x) (p.freq_right he x)

/-- Reflection of a canonical law need not have the canonical values at
switches. On an open analytic interval equality holds at every point. -/
theorem gentle_flip (ht : T ∈ p.canonical) (he : U =ᵐ[p.source] Remote.flipLaw T)
    (hg : ∀ y ∈ Ioo l r, Gentle U y) (hx : -x ∈ Ioo l r) : Gentle T x := by
  have hneg : AnalyticAt ℝ (fun z : ℝ => -z) x := analyticAt_id.neg
  have hr : Remote.flipLaw U =ᵐ[p.source] T := by
    have h₁ := reflected_ae he
    have hh : Remote.flipLaw (Remote.flipLaw T) = T := by
      funext z
      simp only [Remote.flipLaw,neg_neg]
    rwa [hh] at h₁
  have eq : Remote.flipLaw U =ᶠ[𝓝 x] T := by
    filter_upwards [hneg.continuousAt (isOpen_Ioo.mem_nhds hx)] with z hz
    apply continuous_version ht hr
    have hc : ContinuousAt U (-z) := (hg _ hz).1.continuousAt
    have hn : ContinuousAt (fun t : ℝ => -t) z := continuousAt_id.neg
    exact (hc.comp hn).neg
  have hu := hg _ hx
  have ha : AnalyticAt ℝ (Remote.flipLaw U) x := (hu.1.comp hneg).neg
  have hd : HasDerivAt (Remote.flipLaw U) (-(deriv U (-x) * (-1))) x :=
    (hu.1.differentiableAt.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
  have hd' := (hd.congr_of_eventuallyEq eq.symm).deriv
  rw [mul_neg_one,neg_neg] at hd'
  exact ⟨ha.congr eq,hd'.symm ▸ hu.2⟩

theorem gentle_wing (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r, Wing p S (R (p.fit T)) c l r ∧ (∀ x ∈ Ioo l r, Gentle T x) := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,⟨hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩,fun _ hx => gentle_arc ha hx⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

end Wits.Gaussian.V14.Staircase.Central77
end
end
