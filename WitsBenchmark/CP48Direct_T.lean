/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.SharpContact
import WitsBenchmark.V14Names
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.RemoteReflect
public import Wits.V13FiniteLog

public import WitsBenchmark.V14BridgeStripTraces
public import WitsBenchmark.V14OuterE22Restriction
public import WitsBenchmark.V14BridgeMatrixNearest
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.ClipError
public import Wits.FineWeight
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.TraceRisk
public import Wits.V11SwapAverage
public import Wits.V13FiniteLog

public import WitsBenchmark.V14SavingNearInduction
public import Wits.SharpContact

public import WitsBenchmark.V14OuterE22Region
public import Mathlib.Tactic.Linarith
public import Wits.AffineRigidity
public import Wits.GainMass
public import Wits.TracePosterior
public import WitsBenchmark.V14BridgeWideGrid
public import WitsBenchmark.V14BridgeCoreDyadic
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.CP48Prior_T
public import WitsBenchmark.CP48Later
public import WitsBenchmark.V14BridgeWideApply_T

/- Source module: V14BridgeMatrixNeighbors -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Reference Trace Gain Remote
variable {T : ℝ → ℝ}

/-- The remote jumps and local finiteness provide actual neighbors on both
    sides of every point, regardless of whether that point is a switch. -/
theorem straddling (ht : T ∈ classical.canonical) (x : ℝ) :
    ∃ l r, l ∈ jumps T ∧ r ∈ jumps T ∧ l < x ∧ x < r := by
  have hh := theorem_3_2 (p:=classical) (by norm_num [classical]) (by norm_num [classical]) ht
  obtain ⟨s,hs,⟨r,hr,hj⟩,⟨l,hl,hk⟩⟩ := ((eventually_gt_atTop |x|).and hh).exists
  have hp (u : ℝ) : 0 ≤ 1.075/classical.σ^2*|u| := by positivity
  exact ⟨l,r,show leftSignal T l < T l from sub_pos.mp ((hp _).trans_lt hk),
    show leftSignal T r < T r from sub_pos.mp ((hp _).trans_lt hj),
    hl.2.trans (by linarith only [hs,neg_le_abs x]),((le_abs_self x).trans_lt hs).trans hr.1⟩

theorem finite_jumps (ht : T ∈ classical.canonical) (a b : ℝ) :
    (jumps T ∩ Icc a b).Finite := by
  obtain ⟨C,hC⟩ := Sharp.compact_jumps ht (max |a| |b|)
  refine (C.finite_toSet.image (fun q : jumps T => q.val)).subset ?_
  intro z hz
  refine ⟨⟨z,hz.1⟩,hC ⟨z,hz.1⟩ ?_,rfl⟩
  change |z| ≤ max |a| |b|
  rw [abs_le]
  exact ⟨(neg_le.mpr ((neg_le_abs a).trans (le_max_left _ _))).trans hz.2.1,
    hz.2.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

def Next (T : ℝ → ℝ) (a b : ℝ) :=
  a < b ∧ ∀ x ∈ Ioo a b, x ∉ jumps T

theorem neighbors (ht : T ∈ classical.canonical) (x : ℝ) :
    (∃ l ∈ jumps T, Next T l x) ∧ (∃ r ∈ jumps T, Next T x r) := by
  obtain ⟨l,r,hl,hr,ha,hb⟩ := straddling ht x
  constructor
  · have hf : (jumps T ∩ Ico l x).Finite :=
      (finite_jumps ht l x).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
    obtain ⟨w,hw,hmax⟩ := hf.toFinset.exists_max_image id
      ⟨l,hf.mem_toFinset.mpr ⟨hl,le_rfl,ha⟩⟩
    simp only [Set.Finite.mem_toFinset,id_eq] at hw hmax
    refine ⟨w,hw.1,hw.2.2,?_⟩
    intro z hz hj
    exact not_le_of_gt hz.1 (hmax z ⟨hj,hw.2.1.trans hz.1.le,hz.2⟩)
  have hf : (jumps T ∩ Ioc x r).Finite :=
    (finite_jumps ht x r).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)
  obtain ⟨w,hw,hmin⟩ := hf.toFinset.exists_min_image id
    ⟨r,hf.mem_toFinset.mpr ⟨hr,hb,le_rfl⟩⟩
  simp only [Set.Finite.mem_toFinset,id_eq] at hw hmin
  refine ⟨w,hw.1,hw.2.1,?_⟩
  intro z hz hj
  exact not_le_of_gt hz.2 (hmin z ⟨hj,hz.1,hz.2.le.trans hw.2.2⟩)

theorem next_cont (ht : T ∈ classical.canonical) {a b : ℝ} (he : Next T a b) :
    ContinuousOn T (Ioo a b) := by
  have hm := (target ht).inc.monotone
  intro x hx
  have hh : leftSignal T x ≤ T x := by
    apply csSup_le (Set.Nonempty.image T nonempty_Iio)
    rintro _ ⟨y,hy,rfl⟩
    exact hm (le_of_lt hy)
  have hs : leftSignal T x = T x :=
    hh.antisymm (not_lt.mp (show ¬leftSignal T x < T x from he.2 x hx))
  have hl : Tendsto T (𝓝[<] x) (𝓝 (leftSignal T x)) := hm.tendsto_nhdsLT x
  rw [hs] at hl
  exact (continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp hl,continuousWithinAt_Ioi_iff_Ici.mp
      (ht.2.2 x)⟩).continuousWithinAt
end Wits.Gaussian.V14.MatrixProof
end
end

/- Source module: V14BridgeMatrixOrder -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Reference Trace Gain Remote
variable {T : ℝ → ℝ}

def leftN (ht : T ∈ classical.canonical) (x : ℝ) : ℝ :=
  Classical.choose (neighbors ht x).1
def rightN (ht : T ∈ classical.canonical) (x : ℝ) : ℝ :=
  Classical.choose (neighbors ht x).2

theorem leftN_spec (ht : T ∈ classical.canonical) (x : ℝ) :
    leftN ht x ∈ jumps T ∧ Next T (leftN ht x) x :=
  Classical.choose_spec (neighbors ht x).1

theorem rightN_spec (ht : T ∈ classical.canonical) (x : ℝ) :
    rightN ht x ∈ jumps T ∧ Next T x (rightN ht x) :=
  Classical.choose_spec (neighbors ht x).2

def walk (ht : T ∈ classical.canonical) (x : ℝ) : ℤ → ℝ
  | .ofNat n => (rightN ht)^[n] x
  | .negSucc n => (leftN ht)^[n+1] x

theorem walk_next (ht : T ∈ classical.canonical) (x : ℝ) (k : ℤ) :
    Next T (walk ht x k) (walk ht x (k+1)) := by
  cases k with
  | ofNat n =>
    change Next T ((rightN ht)^[n] x) ((rightN ht)^[n+1] x)
    rw [Function.iterate_succ_apply']
    exact (rightN_spec ht _).2
  | negSucc n =>
    cases n with
    | zero => exact (leftN_spec ht x).2
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      change Next T ((leftN ht)^[n+2] x) ((leftN ht)^[n+1] x)
      rw [Function.iterate_succ_apply']
      exact (leftN_spec ht _).2

theorem walk_at (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) (k : ℤ) :
    walk ht x k ∈ jumps T := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact hx
    | succ n =>
      change (rightN ht)^[n+1] x ∈ jumps T
      rw [Function.iterate_succ_apply']
      exact (rightN_spec ht _).1
  | negSucc n =>
    change (leftN ht)^[n+1] x ∈ jumps T
    rw [Function.iterate_succ_apply']
    exact (leftN_spec ht _).1

theorem walk_strict (ht : T ∈ classical.canonical) (x : ℝ) : StrictMono (walk ht x) :=
  strictMono_int_of_lt_succ fun k => (walk_next ht x k).1

theorem walk_limits (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) (z : ℝ) :
    (∃ k, walk ht x k < z) ∧ (∃ k, z < walk ht x k) := by
  have hm := walk_strict ht x
  constructor
  · by_contra! h
    have hi : Function.Injective (fun n : ℕ => walk ht x (-n)) :=
      fun i j he => by
        have := hm.injective he
        omega
    apply (Set.infinite_range_of_injective hi)
    apply (finite_jumps ht z (walk ht x 0)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨walk_at ht hx _,h _,hm.monotone (by omega)⟩
  by_contra! h
  have hi : Function.Injective (fun n : ℕ => walk ht x n) :=
    fun i j he => by
      have := hm.injective he
      omega
  apply (Set.infinite_range_of_injective hi)
  apply (finite_jumps ht (walk ht x 0) z).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨walk_at ht hx _,hm.monotone (by omega),h _⟩

theorem walk_range (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) :
    Set.range (walk ht x) = jumps T := by
  refine Set.Subset.antisymm (by rintro _ ⟨k,rfl⟩; exact walk_at ht hx k) ?_
  intro z hz
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := walk_limits ht hx z
  obtain ⟨k,hk,hm⟩ := Int.exists_least_of_bdd (P:=fun k => z ≤ walk ht x k)
    ⟨l,fun j hj => ((walk_strict ht x).lt_iff_lt.mp (hl.trans_le hj)).le⟩ ⟨r,hr.le⟩
  refine ⟨k,le_antisymm ?_ hk⟩
  have hw : walk ht x (k-1) < z := lt_of_not_ge (fun h => by have := hm (k-1) h;omega)
  have hnext := walk_next ht x (k-1)
  rw [sub_add_cancel] at hnext
  exact not_lt.mp fun h => hnext.2 z ⟨hw,h⟩ hz
end Wits.Gaussian.V14.MatrixProof
end
end

/- Source module: V14BridgeMatrixGrid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- Index 7 is the chosen switch. The first and last entries are clipping
    boundaries. Other entries follow the genuine switch order. -/
def grid (ht : T ∈ classical.canonical) (r : ℝ) (i : Fin 14) : ℝ :=
  if i = 0 then -49.4 else if i = 13 then 49.4 else walk ht r (i.val-7 : ℤ)

theorem grid_inside (ht : T ∈ classical.canonical) (r : ℝ) (j : Fin 14)
    (h₀ : 0 < j.val) (h₁ : j.val < 13) :
    grid ht r j = walk ht r (j.val-7 : ℤ) := by
  rw [grid,if_neg (show j ≠ 0 by omega),if_neg (show j ≠ 13 by omega)]

theorem grid_anchor (ht : T ∈ classical.canonical) (r : ℝ) : grid ht r 7 = r := by
  rw [grid_inside ht r 7 (by decide) (by decide)]
  rfl

theorem grid_jump (ht : T ∈ classical.canonical) (hr : oriented T θ) (j : Fin 14)
    (h₀ : 0 < j.val) (h₁ : j.val < 13) : grid ht θ j ∈ jumps T := by
  rw [grid_inside ht θ j h₀ h₁]
  exact walk_at ht hr.1.1 _

theorem consecutive (ht : T ∈ classical.canonical) (r : ℝ) (i : Fin 13)
    (hl : 1 ≤ i.val) (hu : i.val ≤ 11) :
    Next T (grid ht r i.castSucc) (grid ht r i.succ) := by
  rw [grid_inside ht r i.castSucc hl (show i.val < 13 by omega),
    grid_inside ht r i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)]
  rw [show (i.succ.val:ℤ)-7 = (i.castSucc.val:ℤ)-7+1 by change ((i.val+1:ℕ):ℤ)-7=(i.val:ℤ)-7+1; omega]
  exact walk_next ht r _

theorem neighbor_phase (ht : T ∈ classical.canonical) (hr : oriented T θ) :
    grid ht θ 6 ≤ -θ ∧ 2*θ ≤ grid ht θ 7 - grid ht θ 6 := by
  have he : grid ht θ 6 < grid ht θ 7 := (consecutive ht θ 6 (by decide) (by decide)).1
  rw [grid_anchor] at he ⊢
  have hu := hr.1.2 _ (grid_jump ht hr 6 (by decide) (by decide))
  rw [abs_of_nonneg hr.2.1] at hu
  rcases le_or_gt (grid ht θ 6) 0 with h|h
  · rw [abs_of_nonpos h] at hu
    constructor <;> linarith only [hu]
  rw [abs_of_pos h] at hu
  exact (not_le_of_gt he hu).elim

def sideLaw (s : Bool) (T : ℝ → ℝ) (x : ℝ) :=
  if s then T x else -leftSignal T (-x)

theorem side_valid (ht : T ∈ classical.canonical) (s : Bool) :
    sideLaw s T ∈ classical.canonical ∧ orient s T =ᵐ[classical.source] sideLaw s T := by
  cases s
  · obtain ⟨U,hu,he⟩ := reflect_rep ht
    have hf : sideLaw false T = U := funext fun x => (reflected_value ht hu he x).symm
    rw [hf]
    exact ⟨hu,he⟩
  exact ⟨ht,EventuallyEq.rfl⟩

theorem side_fit (ht : T ∈ classical.canonical) (s : Bool) :
    classical.fit (sideLaw s T) = orient s (classical.fit T) := by
  have hh : classical.fit (sideLaw s T) = classical.fit (orient s T) :=
    congrArg post (Measure.map_congr (side_valid ht s).2.symm)
  rw [hh]
  cases s
  · exact reflect_fit classical ht.1.sig
  rfl

theorem side_le (ht : T ∈ classical.canonical) (s : Bool) (x : ℝ) :
    orient s T x ≤ sideLaw s T x := by
  cases s
  · change -T (-x) ≤ -leftSignal T (-x)
    apply neg_le_neg
    apply csSup_le (Set.Nonempty.image T nonempty_Iio)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered_policy ht (le_of_lt hy)
  exact le_rfl

theorem side_eq (ht : T ∈ classical.canonical) (s : Bool) (hx : x ∉ jumps (sideLaw s T)) :
    orient s T x = sideLaw s T x := by
  cases s
  · change -T (-x) = sideLaw false T x
    rw [←reflected_left ht (side_valid ht false).1 (side_valid ht false).2 x]
    exact le_antisymm (by rw [reflected_left ht (side_valid ht false).1
      (side_valid ht false).2];exact side_le ht false x)
      (not_lt.mp hx)
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V13StageCurveEqual_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide Transfer Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Central
variable {α δ l m q : ℝ} {f g : ℝ → ℝ} {n : ℕ} {G : Set ℝ} {C : Finset ℝ}
open Local.Low
variable {B L M ε γ : ℝ} {h₀ : ℝ → ℝ}

theorem left_opt (ht : T ∈ p.canonical) (r : ℝ) :
    Opt (p.k^2) (R (p.fit T)) r (leftSignal T r) := by
  intro z
  exact (p.branch_conditions ht r).2.le.trans ((Remote.canonical_policy ht).opt r z)


end Wits.Gaussian.V13.Expansion
end
end

/- Source module: V14StableStep -/
@[expose] public section

/-! E.16 with the two actual cuts retained. The lower and upper bounds
are precisely the two fields in the definition of OneSided.LaterOnly
in V14SlopeThrough. The proof follows the actual tie along Chain. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {p q r x y z b c s : ℝ}

theorem positioned_tie (ht : T ∈ classical.canonical) (hj : q ∈ jumps T) :
    Tie (R (classical.fit T)) q := by
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have h₀ := V13.Expansion.left_opt ht q
  have h₁ := (Remote.canonical_policy ht).opt q
  rw [hk] at h₀ h₁
  exact ⟨leftSignal T q,T q,hj,h₀,h₁⟩

/-- Once the right cut has been identified, the trace at the left cut
is forced by uniqueness in the incoming basin and uniqueness of the outgoing tie. -/
theorem positioned_left (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) r x)
    (hs : Step T (R (classical.fit T)) x s y)
    (hp : p ∈ jumps T) (hn : MatrixProof.Next T p (x+s)) : p=r := by
  have hr : r ∈ jumps T := by
    change leftSignal T r < T r
    linarith only [hi.jump]
  have hlt : r < x+s := by linarith only [(limits x).1,hi.length.1,hs.advance.1]
  rcases lt_trichotomy p r with h|h|h
  · exact (hn.2 r ⟨h,hlt⟩ hr).elim
  · exact h
  rcases le_total p x with hpx|hpx
  · obtain ⟨_,hprof⟩ := hi.profile
    obtain ⟨u,v,huv,hu,hv⟩ := positioned_tie ht hp
    have hside := (hprof.2.2.2.2.2.2.1 p ⟨h,hpx⟩).2
    have e₁ := (physical_branch ht (hside _ hu) hu).1
    have e₂ := (physical_branch ht (hside _ hv) hv).1
    exact (huv.ne (e₁.symm.trans e₂)).elim
  have hxy : x+s ≤ y := by linarith only [(limits y).1,hs.incoming.length.1]
  have he := (hs.unique p ⟨hpx,hn.1.le.trans hxy⟩).mp (positioned_tie ht hp)
  exact (hn.1.ne he).elim

/-- Locate the reached step using only Passage, before using any
numerical estimates of curvature. Both endpoints are those of Next. -/
theorem positioned_step (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∃ x s y, 6.45 ≤ p ∧ x ≤ 41 ∧ IncomingData T (R (classical.fit T)) p x ∧
      Step T (R (classical.fit T)) x s y ∧ q=x+s := by
  induction H generalizing r with
  | start => exact (not_lt_of_ge (hx.le.trans hw) hv).elim
  | @add n x s y c hs _ ih =>
    rcases le_or_gt q y with h|h
    · have hq' := (hs.unique q ⟨hx.le,h⟩).mp (positioned_tie ht hq)
      subst q
      have hp' := positioned_left ht hi hs hp hn
      subst p
      exact ⟨x,s,y,hl,hx.le.trans hw,hi,hs,rfl⟩
    exact ih hs.incoming (by linarith only [hi.first,hs.advance.1]) hv h

/-- The E.16 condition LaterOnly with arc, LowBound and HighBound
unfolded. No test on arbitrary grid intervals is assumed. -/
def LaterPremise (T : ℝ → ℝ) : Prop :=
  ∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
    Step T (R (classical.fit T)) a d z →
    (∀ t ∈ Icc ℓ (a+d), 23959/26025 < deriv (deriv (R (classical.fit T)))
      (if t=a+d then leftSignal T (a+d) else T t)/2) ∧
    (∀ t ∈ Icc ℓ (a+d), deriv (deriv (R (classical.fit T)))
      (if t=a+d then leftSignal T (a+d) else T t)/2 < 979/525)

theorem positioned_half (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c) (hc : LaterPremise T)
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∀ t ∈ Ioo p q, 0.92 ≤ deriv (deriv (R (classical.fit T))) (T t)/2 := by
  obtain ⟨a,d,y,h₀,h₁,hi',hs,h₂⟩ := positioned_step ht H hi hl hv hx hw hp hq hn
  subst q
  intro t ht'
  have h := (hc h₀ h₁ hi' hs).1 t (Ioo_subset_Icc_self ht')
  rw [if_neg ht'.2.ne] at h
  exact (by norm_num : (0.92:ℝ) ≤ 23959/26025).trans h.le

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14StableFour -/
@[expose] public section

/-! Four positive ties are already forced by the first two links of E.10.
No mesh enclosure, ranking, or side-price hypothesis enters this argument. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q x y r : ℝ}

def Four (T : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 37.3 ∧
    a ∈ jumps T ∧ b ∈ jumps T ∧ c ∈ jumps T ∧ d ∈ jumps T

theorem jump_of_tie (ht : T ∈ classical.canonical)
    (h : Tie (R (classical.fit T)) x) : x ∈ jumps T := by
  obtain ⟨u,v,huv,hu,hv⟩ := h
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have ho (y : ℝ) : Opt 0.04 (R (classical.fit T)) y (T y) := by
    rw [←hk]
    exact (Remote.canonical_policy ht).opt y
  have hl : leftSignal T x ≤ u := by
    refine csSup_le (nonempty_Iio.image T) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact Wits.ordered (by norm_num) hw (ho w) hu
  have hr : v ≤ T x := by
    apply ge_of_tendsto (ht.2.2 x)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Wits.ordered (by norm_num) hy hv (ho y)
  exact hl.trans_lt (huv.trans_le hr)

theorem tie_of_jump (ht : T ∈ classical.canonical) (hj : r ∈ jumps T) :
    Tie (R (classical.fit T)) r := by
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have h₀ := V13.Expansion.left_opt ht r
  have h₁ := (Remote.canonical_policy ht).opt r
  rw [hk] at h₀ h₁
  exact ⟨leftSignal T r,T r,hj,h₀,h₁⟩

theorem next_step {n : ℕ} {f : ℝ → ℝ} (h : Chain T f n x c) (hx : x < c) :
    ∃ q y m, Step T f x q y ∧ Chain T f m y c := by
  cases h with
  | start => exact (lt_irrefl _ hx).elim
  | add hs hn => exact ⟨_,_,_,hs,hn⟩

theorem four {n : ℕ} (ht : T ∈ classical.canonical)
    (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hb : b < 19.70)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (h : Chain T (R (classical.fit T)) n b c) (hc : 41 < c) :
    Four T := by
  obtain ⟨q,y,m,hy,hm⟩ := next_step h (by linarith only [hb,hc])
  have hy' : y-(b+q) ≤ 6.1 := hy.incoming.length.2.trans (limits y).2.1
  have hy₀ : 1.9 ≤ y-(b+q) := (limits y).1.trans hy.incoming.length.1
  obtain ⟨u,z,k,hz,_⟩ := next_step hm (by linarith only [hb,hc,hy',hy.advance.2])
  have hr' := (limits b).1.trans hi.length.1
  refine ⟨ℓ,r,b+q,y+u,?_,?_,?_,?_,?_,jump_of_tie ht ((hj.unique ℓ hj.cut).mpr rfl),?_,?_,?_⟩
  · linarith only [hr.start.1,hj.right.2]
  · linarith only [hj.right.1,hr.distance.1]
  · linarith only [hr',hy.advance.1]
  · linarith only [hy₀,hz.advance.1]
  · linarith only [hb,hy.advance.2,hy',hz.advance.2]
  · exact sub_pos.mp (lt_trans (by norm_num) hi.jump)
  · exact sub_pos.mp (lt_trans (by norm_num) hy.incoming.jump)
  exact sub_pos.mp (lt_trans (by norm_num) hz.incoming.jump)

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

/- Source module: V14BridgeBranchHull -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}

def highRisk (T : ℝ → ℝ) := {z | 0.92 ≤ deriv (deriv (R (classical.fit T))) z / 2}

theorem closed_risk (ht : T ∈ classical.canonical) : IsClosed (highRisk T) := by
  have h : Continuous (deriv (deriv (R (classical.fit T)))) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_row ht z).deriv.deriv.continuousAt
  exact isClosed_le continuous_const (h.div_const 2)

theorem attained_interior (ht : T ∈ classical.canonical) (hc : ContinuousOn T (Ioo a b))
    (hy : y ∈ Ioo (T a) (upperTrace T b)) : y ∈ T '' Ioo a b := by
  have hm := ordered_policy ht
  obtain ⟨_,⟨s,hs,rfl⟩,h₁⟩ := exists_lt_of_lt_csSup
    (show (T '' Iio b).Nonempty from nonempty_Iio.image _) hy.2
  have has : a < s := lt_of_not_ge (fun h => not_le_of_gt (hy.1.trans h₁) (hm h))
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht.2.2 a).eventually (gt_mem_nhds hy.1))
  obtain ⟨r,hra,hr⟩ := exists_between (lt_min hu has)
  have hr₀ : T r < y := hU (show r ∈ Ioo a u from ⟨hra,(lt_min_iff.mp hr).1⟩)
  have hh : Icc r s ⊆ Ioo a b := fun z hz => ⟨hra.trans_le hz.1,hz.2.trans_lt hs⟩
  exact Set.image_mono hh (intermediate_value_Icc (lt_min_iff.mp hr).2.le
    (hc.mono hh) (show y ∈ Icc (T r) (T s) from ⟨hr₀.le,h₁.le⟩))

/-- On a nonempty cell this gives precisely the extra condition needed
    when curvature is known only on the realized branch. -/
theorem bending_iff (ht : T ∈ classical.canonical) (hab : a < b) :
    bending T (T a) (upperTrace T b) ↔
    ContinuousOn T (Ioo a b) ∧
      (∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ highRisk T) := by
  constructor
  · intro h
    have hm := trace_mass (a:=a) (b:=b) ht
    exact ⟨fun x hx => (regular_cell ht hm h x hx).1.continuousAt.continuousWithinAt,
      hm.mono (fun _ hz => h _ hz)⟩
  rintro ⟨hc,ha⟩
  have hx : T '' Ioo a b ⊆ highRisk T := by
    rw [Outer.Rows.cellLaw,ae_restrict_iff' measurableSet_Ioc] at ha
    rintro _ ⟨z,hz,rfl⟩
    by_contra hn
    obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((ht.2.2 z).eventually ((closed_risk ht).isOpen_compl.mem_nhds hn))
    have h₀ : classical.source (Ioo z (min b u)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp ha)
      intro w hw
      obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw.2
      exact fun hf => hs (show w ∈ Ioo z u from ⟨hw.1,hw₂⟩) (hf ⟨hz.1.trans hw.1,hw₁.le⟩)
    have h₁ := gaussianReal_absolutelyContinuous' 0 classical.Vpos h₀
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at h₁
    exact not_le_of_gt (sub_pos.mpr (lt_min hz.2 hu)) h₁
  have him : Ioo (T a) (upperTrace T b) ⊆ highRisk T :=
    fun _ hy => hx (attained_interior ht hc hy)
  obtain ⟨z,hz⟩ := Set.nonempty_Ioo.mpr hab
  have h₁ := trace_range ht hz
  have h₂ : T a < T z := lt_of_le_of_ne h₁.1 (fun he =>
    hz.1.ne ((state_identity ht a).symm.trans ((congrArg (state T) he).trans (state_identity ht z))))
  have h₃ := closure_minimal him (closed_risk ht)
  rw [closure_Ioo (h₂.trans_le h₁.2).ne] at h₃
  exact fun _ hy => h₃ hy
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatrixBranch -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- Extend a single continuous branch to the right endpoint from below. -/
def pieceAt (T : ℝ → ℝ) (b : ℝ) (x : ℝ) := if x = b then leftSignal T b else T x

theorem piece_inner (hx : x < b) : pieceAt T b x = T x := if_neg hx.ne

theorem piece_right (T : ℝ → ℝ) (b : ℝ) : pieceAt T b b = leftSignal T b := if_pos rfl

theorem piece_cont (ht : T ∈ classical.canonical) (hn : Next T a b) :
    ContinuousOn (pieceAt T b) (Icc a b) := by
  intro x hx
  rcases hx.2.eq_or_lt with h|h
  · subst x
    have hl : Tendsto T (𝓝[<] b) (𝓝 (leftSignal T b)) := (ordered_policy ht).tendsto_nhdsLT b
    have h₁ : ContinuousWithinAt (pieceAt T b) (Iio b) b := by
      unfold ContinuousWithinAt
      rw [piece_right]
      exact hl.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (piece_inner hy).symm)
    exact (continuousWithinAt_Iio_iff_Iic.mp h₁).mono Icc_subset_Iic_self
  have he : pieceAt T b =ᶠ[𝓝 x] T := (gt_mem_nhds h).mono (fun _ hy => piece_inner hy)
  rcases hx.1.eq_or_lt with h₀|h₀
  · subst x
    have hc : ContinuousWithinAt T (Ici a) a := continuousWithinAt_Ioi_iff_Ici.mp (ht.2.2 a)
    exact (hc.mono Icc_subset_Ici_self).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
  have h₁ := (next_cont ht hn).continuousAt (isOpen_Ioo.mem_nhds ⟨h₀,h⟩)
  exact (h₁.congr he.symm).continuousWithinAt

def stableOn (T : ℝ → ℝ) (a b : ℝ) :=
  ∀ᵐ x ∂Outer.Rows.cellLaw classical a b, T x ∈ highRisk T

theorem piece_branch (ht : T ∈ classical.canonical) (hn : Next T a b)
    (hc : stableOn T a b) : Outer.Branch (pieceAt T b) a b := by
  have hb := (bending_iff ht hn.1).mpr ⟨next_cont ht hn,hc⟩
  have hd := regular_cell ht (trace_mass ht) hb
  refine ⟨piece_cont ht hn,?_⟩
  intro x hx
  have he : pieceAt T b =ᶠ[𝓝 x] T := (gt_mem_nhds hx.2).mono (fun _ hy => piece_inner hy)
  have hf := (hd x hx).1.hasDerivAt.congr_of_eventuallyEq he
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.deriv]
  have hr := state_rate ht hb (trace_range ht hx)
  have hp : 0 < deriv (state T) (T x) := lt_of_lt_of_le (by norm_num) hr
  have hs := (Wits.Dual.analytic_state 0.04 (analytic_row ht) (T x)).differentiableAt.hasDerivAt
  have hi := hs.of_local_left_inverse (hd x hx).1.continuousAt hp.ne' (Eventually.of_forall (state_identity ht))
  exact ⟨by rw [hi.deriv];exact (inv_pos.mpr hp).le,(le_abs_self _).trans (hd x hx).2⟩

theorem piece_mean (T : ℝ → ℝ) (a b : ℝ) :
    Outer.intervalMean classical (pieceAt T b) a b = Outer.intervalMean classical T a b := by
  unfold Outer.intervalMean
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hx => piece_inner hx.2)
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatrixCenter_M -/
@[expose] public section

/-! ### V14BridgeMatrixCenter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- A coarse bound suffices. The integer inequalities use the full [-.75,.75]
    polynomial argument domain. -/
theorem outer_nominal (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) :
    25.3 < outgoing k θ := by
  have ht := small_argument (θ:=θ) (hθ.trans (by norm_num))
  cases k
  · have hh : Outer.lower Outer.phaseB 7500 253000
        (Outer.minus [] ((Outer.Local13.cells 2).headD [])) = true := by decide +kernel
    have hl := Outer.lower13 ht hh
    rw [show Outer.curve [] (Outer.Local13.argument θ) = 0 by rfl,zero_sub] at hl
    exact lt_of_eq_of_lt (by norm_num : (25.3:ℝ)=(253000:ℤ)/((10000:ℝ))) hl
  have hh : Outer.lower Outer.phaseB 7500 253000
      (Outer.minus ((Outer.Local13.cells 10).headD []) []) = true := by decide +kernel
  have hl := Outer.lower13 ht hh
  rw [show Outer.curve [] (Outer.Local13.argument θ) = 0 by rfl,sub_zero] at hl
  exact lt_of_eq_of_lt (by norm_num : (25.3:ℝ)=(253000:ℤ)/((10000:ℝ))) hl

variable {f g : ℝ → ℝ} {s r A : ℝ}

theorem mean_le_end (hr : s < r) (hg : Outer.Branch g s r) :
    Outer.intervalMean classical g s r ≤ g r := by
  have hw : ∀ᵐ x ∂classical.source.restrict (Ioc s r), g x ≤ g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hg.difference hx.1.le le_rfl hx.2).1
  have hh := integral_mono_ae (hg.integrable classical) (integrable_const (g r)) hw
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
  exact (div_le_iff₀ (Outer.interval_mass_pos classical hr)).mpr hh

theorem mean_ge_start (hr : s < r) (hg : Outer.Branch g s r) :
    g s ≤ Outer.intervalMean classical g s r := by
  apply Outer.mean_lower hr (hg.integrable classical)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact sub_nonneg.mp (hg.difference le_rfl hx.2 hx.1.le).1

theorem center_exists (ha : a < s) (hs : s ∈ Icc (31.90:ℝ) 32.04)
    (hr : r ∈ Ioc (39.93:ℝ) 40.81) (hf : Outer.Branch f a s) (hg : Outer.Branch g s r)
    (hn : ∀ x ∈ Ioo a s, |f x-A| ≤ 0.57) (hA : 25.3 < A)
    (hd : Outer.retainedLower s ≤ Outer.intervalMean classical g s r -
      Outer.intervalMean classical f a s)
    (hu : Outer.intervalMean classical g s r-s ≤ 4.15) :
    ∃ x ∈ Ioo s r, g x = x := by
  have hl : A-0.57 ≤ Outer.intervalMean classical f a s := by
    apply Outer.mean_lower ha (hf.integrable classical)
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    linarith only [(abs_le.mp (hn x hx)).1]
  have he : Outer.retainedLower s = 7.85 := by
    rw [Outer.retainedLower,if_neg (by linarith only [hs.1]),if_neg (by linarith only [hs.1])]
  rw [he] at hd
  have hsr : s < r := by linarith only [hs.2,hr.1]
  have hv := (hg.difference le_rfl le_rfl hsr.le).2
  have h₀ : 0 < g s-s := by
    linarith only [mean_le_end hsr hg,hs.1,hs.2,hr.2,hl,hv,hA,hd]
  have h₁ : g r-r < 0 := by
    linarith only [mean_ge_start hsr hg,hs.2,hr.1,hu,hv]
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc' hsr.le
    (hg.continuous.sub continuousOn_id) (show (0:ℝ) ∈ Icc (g r-r) (g s-s) from ⟨h₁.le,h₀.le⟩)
  change g x-x = 0 at heq
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,sub_eq_zero.mp heq⟩
  · rintro rfl;exact h₀.ne' heq
  · rintro rfl;exact h₁.ne heq
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeMatrixOuter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
theorem next_reflected (ht : T ∈ classical.canonical) (hn : Next T a b) :
    Next (sideLaw false T) (-b) (-a) := by
  obtain ⟨hh,he⟩ := side_valid ht false
  refine ⟨neg_lt_neg hn.1,?_⟩
  intro z hz hj
  exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    ((jump_reflect ht hh he z).mp hj)

theorem grid_out (ht : T ∈ classical.canonical) (θ : ℝ) (s : Bool) :
    Next (sideLaw s T) (fourth s (grid ht θ)) (previous s (grid ht θ)) ∧
    Next (sideLaw s T) (previous s (grid ht θ)) (position s (grid ht θ)) := by
  cases s
  · exact ⟨next_reflected ht (consecutive ht θ 2 (by decide) (by decide)),
      next_reflected ht (consecutive ht θ 1 (by decide) (by decide))⟩
  exact ⟨consecutive ht θ 10 (by decide) (by decide),
    consecutive ht θ 11 (by decide) (by decide)⟩

theorem fourth_low (hθ : |θ-pinned| ≤ 0.00026) (hm : Moved c (refcut θ)) (s : Bool) :
    23.87 ≤ fourth s c := by
  have hc : Cuts c :=
    (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hm
  cases s
  · have hh := (hc 3).2
    rw [show top 3 = -23870 by decide,Outer.Rows.coord] at hh
    change 23.87 ≤ -c 3
    norm_num at hh
    linarith only [hh]
  have hh := (hc 10).1
  rw [show bottom 10 = 23870 by decide,Outer.Rows.coord] at hh
  change 23.87 ≤ c 10
  norm_num at hh
  linarith only [hh]

theorem grid_regular (ht : T ∈ classical.canonical) (i : Fin 13) (hl : 1 ≤ i.val)
    (hu : i.val ≤ 11) (hc : stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ)) :
    Outer.Branch (pieceAt T (grid ht θ i.succ)) (grid ht θ i.castSucc) (grid ht θ i.succ) :=
  piece_branch ht (consecutive ht θ i hl hu) hc

theorem strip_from_endpoints (ht : T ∈ classical.canonical)
    {A : ℝ} (hl : A-0.57 ≤ T a) (hu : leftSignal T b ≤ A+0.57)
    (x : ℝ) (hx : x ∈ Ioo a b) : |T x-A| ≤ 0.57 := by
  have hh : T a ≤ T x ∧ T x ≤ leftSignal T b := trace_range ht hx
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

def rayEnd (T : ℝ → ℝ) (c : Fin 14 → ℝ) (s : Bool) :=
  sideLaw s T (position s c)

theorem outgoing_optimal (ht : T ∈ classical.canonical) (c : Fin 14 → ℝ) (s : Bool) :
    Opt (classical.k^2) (R (orient s (classical.fit T))) (position s c) (rayEnd T c s) := by
  rw [←side_fit ht s]
  exact (Remote.canonical_policy (side_valid ht s).1).opt _
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end
end

/- Source module: V14BridgeMatrixRays -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
variable {s r A : ℝ}
structure SideTests (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  slope₁ : stableOn V a s
  slope₂ : stableOn V s r
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57
  jump : 0.84 ≤ V r-r ∨ 4.2 ≤ V r-leftSignal V r
  risk : R (classical.fit V) (V r) < 0.22
  incoming : 3.25 < V r-r → ∀ x ∈ Ioc r (r+3.25), V x ≤ V r+0.074*(x-r)

theorem last_jump (ht : T ∈ classical.canonical) (h : Next T s r)
    (d : SideTests T a s r A) : 4.2 ≤ T r-leftSignal T r := by
  rcases d.jump with hl|hl
  · have hg := piece_branch ht h d.slope₂
    have he := mean_ge_start h.1 hg
    rw [piece_mean,piece_inner h.1] at he
    have hw := (hg.difference le_rfl le_rfl h.1.le).2
    rw [piece_right,piece_inner h.1] at hw
    linarith only [d.previous.2,d.last.1,d.offset,hl,he,hw]
  exact hl

theorem actual_side (ht : T ∈ classical.canonical) (k : Bool)
    (ha : 23.87 ≤ a) (hn : Next (sideLaw k T) a s) (hn' : Next (sideLaw k T) s r)
    (hA : 25.3 < A) (d : SideTests (sideLaw k T) a s r A) :
    Nonempty (Active classical (orient k T) (orient k (classical.fit T)) a s r A (sideLaw k T r)) := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hf := piece_branch hv hn d.slope₁
  have hg := piece_branch hv hn' d.slope₂
  have he : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt V r) s r -
      Outer.intervalMean classical (pieceAt V s) a s := by
    rw [piece_mean,piece_mean]
    exact d.gap
  have hh : Outer.intervalMean classical (pieceAt V r) s r - s ≤ 4.15 := by
    rw [piece_mean];exact d.offset
  have hw := strip_from_endpoints hv d.lo d.hi
  have hs : ∀ x ∈ Ioo a s, |pieceAt V s x-A| ≤ 0.57 := by
    intro z hz
    rw [piece_inner hz.2]
    exact hw z hz
  rw [←side_fit ht k]
  refine ⟨⟨pieceAt V s,pieceAt V r,hn.1,d.previous,d.last,by linarith only [d.previous.2,ha],
    hf,hg,he,hh,?_,?_,?_,center_exists hn.1 d.previous d.last hf hg hs hA he hh,
    (Remote.canonical_policy hv).opt r,?_,d.risk,?_⟩⟩
  · intro x hx
    rw [side_eq ht k (hn.2 _ hx)]
    exact hw x hx
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hn'.2 _ hx)).trans (piece_inner hx.2).symm
  · rw [piece_right]
    exact last_jump hv hn' d
  intro he x hx
  exact (side_le ht k x).trans (d.incoming he x hx)
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatrixBudget_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain
open Outer.Debit
/-- The common value at parameter zero is independent of the stopped signal. -/
def basePrice (θ : ℝ) (c : Fin 14 → ℝ) :=
  Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 (anchorSignal θ c)

def allowance (w : ℝ) := (1e-14:ℝ)^2+2.3*(5e-11)^2*w
def spare (w j u v I : ℝ) :=
  I-j+5.6*Real.sqrt (allowance w)*w+1.5*1e-14*w-(0.020*u^2+0.063*v^2)

theorem eliminate {w j u v I d n : ℝ} (hw : 0 ≤ w) (hn : 0 ≤ n) :
    (∃ A : ℝ, A^2 = allowance w ∧
     ∃ B M g : ℝ, g^2 ≤ M ∧ 0.020*u^2+0.063*v^2 ≤ B-M/(0.04-0.008) ∧
       j+B-5.6*A*w-1.5*1e-14*w ≤ I ∧ -2*(A+g)*n ≤ d) ↔
    0 ≤ spare w j u v I ∧
    -2*(Real.sqrt (allowance w)+Real.sqrt (0.032*spare w j u v I))*n ≤ d := by
  have hq : 0 ≤ allowance w := by unfold allowance;positivity
  constructor
  · rintro ⟨A,ha,B,M,g,hg,hb,hi,hd⟩
    have he : A ≤ Real.sqrt (allowance w) := Real.le_sqrt_of_sq_le ha.le
    have hm : g^2 ≤ 0.032*spare w j u v I := by
      unfold spare
      have hB : M ≤ (B-(0.020*u^2+0.063*v^2))*(0.04-0.008) :=
        (div_le_iff₀ (by norm_num : (0:ℝ)<0.04-0.008)).mp (by linarith only [hb])
      linarith only [hg,hB,hi,mul_le_mul_of_nonneg_right he hw]
    have ht := Real.le_sqrt_of_sq_le hm
    refine ⟨by linarith only [hm,sq_nonneg g],?_⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (add_le_add he ht)
      (by norm_num : (-2:ℝ) ≤ 0)) hn).trans hd
  rintro ⟨hs,hd⟩
  refine ⟨_,Real.sq_sqrt hq,spare w j u v I+(0.020*u^2+0.063*v^2),
    0.032*spare w j u v I,Real.sqrt (0.032*spare w j u v I),
    (Real.sq_sqrt (by positivity)).le,?_,?_,hd⟩
  · exact le_of_eq (by ring)
  · unfold spare
    exact le_of_eq (by ring)

def surplus (θ : ℝ) (c : Fin 14 → ℝ) :=
  spare (V classical θ c) (rowValue classical θ) (part classical θ c false)
    (part classical θ c true) (basePrice θ c)

def slopeTest (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :=
  -2*(Real.sqrt (allowance (V classical θ c))+Real.sqrt (0.032*surplus θ c)) *
    rowError classical T θ c z ≤
    deriv (Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z)) 0

theorem price_zero (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :
    Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z) 0 = basePrice θ c := by
  rw [Outer.Debit.path,show Outer.along (anchorSignal θ c) (stopped T z) 0 =
    anchorSignal θ c by funext x;simp [Outer.along]]
  rfl

theorem cost_slope_iff (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :
    gramBound classical T θ c z ↔ 0 ≤ surplus θ c ∧ slopeTest T θ c z := by
  unfold surplus slopeTest
  have h := eliminate (w:=V classical θ c) (j:=rowValue classical θ)
    (u:=part classical θ c false) (v:=part classical θ c true)
    (I:=basePrice θ c)
    (d:=deriv (Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z)) 0)
    (n:=rowError classical T θ c z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine Iff.trans ?_ h
  rw [←price_zero T θ c z]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨Gram.forms,fun h => ⟨h⟩⟩

theorem two_screen_iff (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :
    (gramBound classical T θ c 47 ∧ gramBound classical T θ c 48.5) ↔
    0 ≤ surplus θ c ∧ slopeTest T θ c 47 ∧ slopeTest T θ c 48.5 := by
  rw [cost_slope_iff,cost_slope_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: CP48Direct_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper
open Parameters Reference Remote V13.FixedPath MatrixProof Inward Inward.Reach Inward.Reach.Joint Inward.Jumps Trace
end Wits.Gaussian.V14.InnerPaper
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T S h : ℝ → ℝ} {θ a b A : ℝ} {c : Fin 14 → ℝ}

variable {s r : ℝ}
structure Endpoints (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  branches : 23.87 ≤ a → Outer.Branch (pieceAt V s) a s ∧ Outer.Branch (pieceAt V r) s r
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57
  jump : 4.2 ≤ V r-leftSignal V r
  risk : R (classical.fit V) (V r) < 0.22
  incoming : 3.25 < V r-r → ∀ x ∈ Ioc r (r+3.25), V x ≤ V r+0.074*(x-r)

theorem endpoint_side (ht : T ∈ classical.canonical) (k : Bool)
    (ha : 23.87 ≤ a) (hn : Next (sideLaw k T) a s) (hn' : Next (sideLaw k T) s r)
    (hA : 25.3 < A) (d : Endpoints (sideLaw k T) a s r A) :
    Nonempty (Active classical (orient k T) (orient k (classical.fit T)) a s r A (sideLaw k T r)) := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  obtain ⟨hf,hg⟩ := d.branches ha
  have he : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt V r) s r -
      Outer.intervalMean classical (pieceAt V s) a s := by
    rw [piece_mean,piece_mean]
    exact d.gap
  have hh : Outer.intervalMean classical (pieceAt V r) s r - s ≤ 4.15 := by
    rw [piece_mean];exact d.offset
  have hw := strip_from_endpoints hv d.lo d.hi
  have hs : ∀ x ∈ Ioo a s, |pieceAt V s x-A| ≤ 0.57 := by
    intro z hz
    rw [piece_inner hz.2]
    exact hw z hz
  rw [←side_fit ht k]
  refine ⟨⟨pieceAt V s,pieceAt V r,hn.1,d.previous,d.last,by linarith only [d.previous.2,ha],
    hf,hg,he,hh,?_,?_,?_,center_exists hn.1 d.previous d.last hf hg hs hA he hh,
    (Remote.canonical_policy hv).opt r,?_,d.risk,?_⟩⟩
  · intro x hx
    rw [side_eq ht k (hn.2 _ hx)]
    exact hw x hx
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hn'.2 _ hx)).trans (piece_inner hx.2).symm
  · rw [piece_right]
    exact d.jump
  intro he x hx
  exact (side_le ht k x).trans (d.incoming he x hx)

structure Sides (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, Endpoints (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)
  payment : 0 ≤ surplus θ c
  stop47 : slopeTest T θ c 47
  stop485 : slopeTest T θ c 48.5

def Short (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    leftSignal T (c i.succ) - T (c i.castSucc) ≤ 0.42 ∨
      stableOn T (c i.castSucc) (c i.succ)

def Stable (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 → stableOn T (c i.castSucc) (c i.succ)

theorem fifth_near (hθ : |θ-pinned| ≤ 0.00026) (s : Bool) :
    |previous s (refcut θ)-31.9721| ≤ 0.00038 := by
  have hm : |previous s (refcut θ)-previous s (refcut phase)| ≤ 1.34*|θ-phase| := by
    cases s
    · change |-refcut θ 2 - -refcut phase 2| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (Align.movement hθ 2 0).1
    exact (Align.movement hθ 11 0).1
  have hz : |previous s (refcut phase)-31.9721| ≤ 0.000004 := by
    have hL : Align.val 0 (Outer.Local13.cuts 2) = -25577677512590724224800 := by decide +kernel
    have hR : Align.val 0 (Outer.Local13.cuts 11) = 25577677512590866040800 := by decide +kernel
    cases s <;>
      norm_num [previous,refcut,Align.arguments.2,Outer.Local13.location,Outer.curve,
        Align.zero_curve,hL,hR,Outer.ordinate,Outer.scale,abs_le]
  have hp : |θ-phase| ≤ 0.00026 := hθ
  exact (abs_sub_le _ _ _).trans ((add_le_add hm hz).trans (by linarith only [hp]))

theorem four_cuts (d : Sides T θ c) (s : Bool) :
    |previous s c-previous s (refcut θ)| ≤ 0.35 ∧
    |Outer.Debit.position s c-Outer.Debit.position s (refcut θ)| ≤ 0.45 := by
  have h := d.outward s
  constructor
  · obtain ⟨ha,hb⟩ := abs_le.mp (fifth_near d.close s)
    rw [abs_le]
    constructor <;> linarith only [ha,hb,h.previous.1,h.previous.2]
  have hw := (Align.local_radius d.close s ⟨h.last.1.le,h.last.2⟩).le
  cases s <;> exact hw

theorem real_grid (ht : T ∈ classical.canonical) (d : Sides T θ (grid ht θ)) :
    Moved (grid ht θ) (refcut θ) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  by_cases h₀ : i = 0
  · subst i
    rw [cuts_eq,(anchored_switches θ).1,show grid ht θ 0 = -49.4 by rfl,
      sub_self,abs_zero,show displacement 0 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₇ : i = 7
  · subst i
    rw [cuts_eq,(anchored_switches θ).2.2,grid_anchor,sub_self,abs_zero,
      show displacement 7 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₁ : i = 13
  · subst i
    rw [cuts_eq,(anchored_switches θ).2.1,show grid ht θ 13 = 49.4 by rfl,
      sub_self,abs_zero,show displacement 13 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₁' : i = 1
  · subst i
    have h := (four_cuts d false).2
    change |-grid ht θ 1 - -refcut θ 1| ≤ 0.45 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 1=450 by decide +kernel]
    simpa only [show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]] using h
  by_cases h₂ : i = 2
  · subst i
    have h := (four_cuts d false).1
    change |-grid ht θ 2 - -refcut θ 2| ≤ 0.35 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 2=350 by decide +kernel]
    simpa only [show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]] using h
  by_cases h₃ : i = 11
  · subst i
    rw [show displacement 11=350 by decide +kernel,
        show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]]
    exact (four_cuts d true).1
  by_cases h₄ : i = 12
  · subst i
    rw [show displacement 12=450 by decide +kernel,
        show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]]
    exact (four_cuts d true).2
  have h0 : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have h1 : i.val ≠ 1 := fun h => h₁' (Fin.ext h)
  have h2 : i.val ≠ 2 := fun h => h₂ (Fin.ext h)
  have h11 : i.val ≠ 11 := fun h => h₃ (Fin.ext h)
  have h12 : i.val ≠ 12 := fun h => h₄ (Fin.ext h)
  have h13 : i.val ≠ 13 := fun h => h₁ (Fin.ext h)
  exact d.seven i (by omega) (by omega) h₇

theorem by_traces (ht : T ∈ classical.canonical) (hl : A-0.57 ≤ T a)
    (hu : leftSignal T b ≤ A+0.57) (hw : leftSignal T b-T a ≤ 0.42) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) T A := by
  have h : ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc (T a) (leftSignal T b) :=
    trace_mass ht
  refine ⟨?_,Icc (T a) (leftSignal T b),?_,h⟩
  · filter_upwards [h] with y hy
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hy.1,hy.2]
  intro x hx y hy
  linarith only [hx.2,hy.1,hw]

theorem start_from_tariff (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hc : PanelPrice)
    (ht : T ∈ classical.canonical) (d : Sides T θ (grid ht θ)) (w : Short T (grid ht θ)) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) := by
  have hm := real_grid ht d
  obtain ⟨hb,hf⟩ := (two_screen_iff T θ (grid ht θ)).mpr ⟨d.payment,d.stop47,d.stop485⟩
  refine ⟨d.close,hm,?_,?_,early_tariff hj hc d.close,hb,hf⟩
  · intro i hl hu
    obtain ⟨h₁,h₂⟩ := d.tips i hl hu
    rcases w i hl hu with h|h
    · exact by_traces ht h₁ h₂ h
    have hn := consecutive ht θ i (by omega) (by omega)
    exact (trace_cell ht ⟨h₁,h₂,(bending_iff ht hn.1).mpr ⟨next_cont ht hn,h⟩⟩
      (central_width d.close hm i hl hu)).1
  intro s
  obtain ⟨ha,hb⟩ := grid_out ht θ s
  exact endpoint_side ht s (fourth_low d.close hm s) ha hb (outer_nominal d.close s) (d.outward s)

theorem regular (ht : T ∈ classical.canonical) (w : Stable T (grid ht θ)) :
    Middle T (grid ht θ) := by
  intro i hl hu
  have hn := consecutive ht θ i (by omega) (by omega)
  exact regular_cell ht (trace_mass ht) ((bending_iff ht hn.1).mpr ⟨next_cont ht hn,w i hl hu⟩)

def ChecksAt (P : (ℝ → ℝ) → (Fin 14 → ℝ) → Prop) : Prop :=
  ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    Sides T θ (grid ht θ) ∧ P T (grid ht θ)

end Wits.Gaussian.V14.InnerPaper.Near
end

section
/-! Put the realized positive and reflected negative arcs on the seven
unclipped middle cells. The bounds for the fourth cut in either
direction use four jumps obtained from E.10 alone. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Outer.Debit
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q x y θ : ℝ}

theorem right_cut (h : Next T a b) (hj : x ∈ jumps T) (hx : a < x) :
    b ≤ x := le_of_not_gt fun h' => h.2 x ⟨hx,h'⟩ hj

theorem left_cut (h : Next T a b) (hj : x ∈ jumps T) (hx : x < b) :
    x ≤ a := le_of_not_gt fun h' => h.2 x ⟨h',hx⟩ hj

theorem right_three (ht : T ∈ classical.canonical) (ho : oriented T θ) (hp : Four T) :
    walk ht θ 3 < 37.3 := by
  obtain ⟨a,b,c,d,h₀,hab,hbc,hcd,hd,ha,hb,hc,hd'⟩ := hp
  have hθ : θ ≤ a := by
    simpa only [abs_of_nonneg ho.2.1,abs_of_pos h₀] using ho.1.2 a ha
  have h₁ : walk ht θ 1 ≤ b := right_cut (walk_next ht θ 0) hb (hθ.trans_lt hab)
  have h₂ : walk ht θ 2 ≤ c := right_cut (walk_next ht θ 1) hc (h₁.trans_lt hbc)
  exact (right_cut (walk_next ht θ 2) hd' (h₂.trans_lt hcd)).trans_lt hd

theorem left_four (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : Four (sideLaw false T)) : -37.3 < walk ht θ (-4) := by
  obtain ⟨a,b,c,d,h₀,hab,hbc,hcd,hd,ha,hb,hc,hd'⟩ := hp
  have ret (t : ℝ) (h : t ∈ jumps (sideLaw false T)) : -t ∈ jumps T :=
    (jump_reflect ht (side_valid ht false).1 (side_valid ht false).2 t).mp h
  have hθ : -a < θ := (neg_lt_zero.mpr h₀).trans_le ho.2.1
  have h₁ : -a ≤ walk ht θ (-1) := left_cut (walk_next ht θ (-1)) (ret a ha) hθ
  have h₂ : -b ≤ walk ht θ (-2) :=
    left_cut (walk_next ht θ (-2)) (ret b hb) ((neg_lt_neg hab).trans_le h₁)
  have h₃ : -c ≤ walk ht θ (-3) :=
    left_cut (walk_next ht θ (-3)) (ret c hc) ((neg_lt_neg hbc).trans_le h₂)
  exact (neg_lt_neg hd).trans_le
    (left_cut (walk_next ht θ (-4)) (ret d hd') ((neg_lt_neg hcd).trans_le h₃))

theorem locate (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : Four T) (hn : Four (sideLaw false T))
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    -37.3 < grid ht θ i.castSucc ∧ grid ht θ i.succ < 37.3 := by
  rw [grid_inside ht θ i.castSucc (show 0 < i.val by omega) (show i.val < 13 by omega),
    grid_inside ht θ i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)]
  exact ⟨(left_four ht ho hn).trans_le ((walk_strict ht θ).monotone
    (show (-4:ℤ) ≤ (i.castSucc.val:ℤ)-7 by change (-4:ℤ) ≤ (i.val : ℤ)-7; omega)),
    ((walk_strict ht θ).monotone
      (show (i.succ.val:ℤ)-7 ≤ 3 by simp only [Fin.val_succ]; omega)).trans_lt (right_three ht ho hp)⟩

theorem reflected_curvature (ht : T ∈ classical.canonical) (z : ℝ) :
    deriv (deriv (R (classical.fit (sideLaw false T)))) (-z) =
      deriv (deriv (R (classical.fit T))) z := by
  have h : R (classical.fit (sideLaw false T)) = fun t => R (classical.fit T) (-t) := by
    rw [side_fit ht false]
    exact funext (reflect_risk ht.1.recv)
  have h' : deriv (R (classical.fit (sideLaw false T))) =
      fun t => -deriv (R (classical.fit T)) (-t) := by
    funext t
    rw [h,deriv_comp_neg]
  erw [h',deriv.neg,deriv_comp_neg,neg_neg,neg_neg]

theorem reflected_stable (ht : T ∈ classical.canonical)
    (hn : Next T a b) (hs : stableOn (sideLaw false T) (-b) (-a)) :
    stableOn T a b := by
  obtain ⟨hu,he⟩ := side_valid ht false
  have hn' : Next (sideLaw false T) (-b) (-a) := by
    refine ⟨neg_lt_neg hn.1,?_⟩
    intro z hz hj
    exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      ((jump_reflect ht hu he z).mp hj)
  have hb := (bending_iff hu hn'.1).mpr ⟨next_cont hu hn',hs⟩
  filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
  have hx' : -x ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  have hr := hb _ (trace_range hu hx')
  have hEq : -T x = sideLaw false T (-x) := by
    have h₀ := side_eq ht false (hn'.2 (-x) hx')
    change -T (- -x) = _ at h₀
    rwa [neg_neg] at h₀
  rw [←hEq,reflected_curvature ht] at hr
  exact hr

theorem to_grid (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : ∀ V ∈ classical.canonical, Four V)
    (hs : ∀ V ∈ classical.canonical, ∀ p q : ℝ, q ∈ Icc (0:ℝ) 41 →
      p ∈ jumps V → q ∈ jumps V → Next V p q → stableOn V p q)
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ) := by
  obtain ⟨hu',he⟩ := side_valid ht false
  obtain ⟨h₁,h₂⟩ := locate ht ho (hp T ht) (hp _ hu') i hl hu
  have ha := grid_jump ht ho i.castSucc (show 0 < i.val by omega) (show i.val < 13 by omega)
  have hb := grid_jump ht ho i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)
  have hn := consecutive ht θ i (by omega) (by omega)
  rcases le_or_gt 0 (grid ht θ i.succ) with h|h
  · exact hs T ht _ _ ⟨h,by linarith only [h₂]⟩ ha hb hn
  have hm (t : ℝ) (hj : t ∈ jumps T) : -t ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu' he,neg_neg]
  apply reflected_stable ht hn
  refine hs _ hu' _ _ ⟨by linarith only [h,hn.1],by linarith only [h₁]⟩ (hm _ hb) (hm _ ha) ?_
  refine ⟨neg_lt_neg hn.1,?_⟩
  intro z hz hj
  exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    ((jump_reflect ht hu' he z).mp hj)

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

section
/-! A canonical branch determines the half-curvature on its actual open
interval. Endpoints are excluded only using the original Gaussian cell law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference Parameters Trace Local Local.Low Packet PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option Elab.async false
set_option autoImplicit false
variable {T f : ℝ → ℝ} {a b c ℓ r x : ℝ}

theorem slope_to_half {d h : ℝ} (hd : 0 < d) (hs : d < 0.04164)
    (he : (0.04+h)*d = 0.04) : 0.9206 < h := by
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [hs,he]

theorem stable_of_interior
    (hh : ∀ x ∈ Ioo ℓ r, 0.92 ≤ deriv (deriv (R (classical.fit T))) (T x)/2) :
    stableOn T ℓ r := by
  filter_upwards [Outer.Rows.cell_ae classical ℓ r] with x hx
  exact hh x hx

theorem stable_of_complete (ht : T ∈ classical.canonical)
    (ha : Adjacent.CompleteArc classical T a ℓ r)
    (hs : Adjacent.BranchResult classical (classical.fit T)
      (inverseBranch (R (classical.fit T)) a) ℓ r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  have hc := Ioo_subset_Icc_self hx
  have hd := physical_branch ht (ha x hc).2 (ha x hc).1
  rw [←he hx]
  exact (by norm_num : (0.92:ℝ) ≤ 0.9206).trans
    (slope_to_half hd.2.2.1 (hs.slope x hc).2 hd.2.2.2).le

/-- The state identity also supplies the same equation on an arbitrary
positive-slope canonical branch. This avoids reconstructing a basin when
a located E.16 result already provides the slope and the realized branch. -/
theorem half_at (ht : T ∈ classical.canonical)
    (hs : deriv T x ∈ Ioo (0.021:ℝ) 0.04164) :
    0.9206 < deriv (deriv (R (classical.fit T))) (T x)/2 := by
  have hp : 0 < deriv T x := (by norm_num : (0:ℝ)<0.021).trans hs.1
  have hd : DifferentiableAt ℝ T x := by
    by_contra hn
    exact hp.ne' (deriv_zero_of_not_differentiableAt hn)
  have hr := ((analytic_row ht (T x)).deriv).differentiableAt.hasDerivAt
  have hh : HasDerivAt (state T)
      (1+(2*0.04)⁻¹*deriv (deriv (R (classical.fit T))) (T x)) (T x) :=
    (hasDerivAt_id' (T x)).add (hr.const_mul (2*0.04)⁻¹)
  have he := hh.comp x hd.hasDerivAt
  rw [show state T ∘ T = id by exact funext (state_identity ht)] at he
  have hw := he.unique (hasDerivAt_id x)
  exact slope_to_half hp hs.2 (by linarith only [hw])

theorem stable_of_result (ht : T ∈ classical.canonical)
    (hs : Adjacent.BranchResult classical (classical.fit T) f ℓ r)
    (he : EqOn f T (Ioo ℓ r)) : stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  have h : f =ᶠ[𝓝 x] T := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he hy
  have h₀ := hs.slope x (Ioo_subset_Icc_self hx)
  rw [h.deriv_eq] at h₀
  exact (by norm_num : (0.92:ℝ) ≤ 0.9206).trans (half_at ht h₀).le

theorem stable_of_regular (hs : Regular (R (classical.fit T)) a ℓ r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  rw [←he hx]
  exact (by norm_num : (0.92:ℝ) ≤ 0.9294).trans (hs x (Ioo_subset_Icc_self hx)).2.2.1.le

theorem packet_regular (hp : MainAndOuter (R (classical.fit T)) T)
    (ha : Center (R (classical.fit T)) a) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r) :
    Regular (R (classical.fit T)) a ℓ r := by
  obtain ⟨u,l,v,t,hu,hv,h⟩ := hp.1 a ha hw
  have hvb := Geo.next_unique hv.pair hr.pair
  subst v
  have huc : u=c := by
    rcases lt_trichotomy u c with he|he|he
    · exact (not_le_of_gt hl.pair.2.2.1 (hu.pair.2.2.2 c hl.pair.1 he)).elim
    · exact he
    exact (not_le_of_gt hu.pair.2.2.1 (hl.pair.2.2.2 u hu.pair.1 he)).elim
  subst u
  have he := (hl.unique l hu.cut).mp ((hu.unique l hu.cut).mpr rfl)
  have hf := (hr.unique t hv.cut).mp ((hv.unique t hv.cut).mpr rfl)
  subst l
  subst t
  exact h

theorem stable_of_packet (hp : MainAndOuter (R (classical.fit T)) T)
    (ha : Center (R (classical.fit T)) a) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  exact stable_of_regular (packet_regular hp ha hw hl hr) he

theorem packet_eq (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hb : r ≤ b)
    (hr : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z = r)
    (ho : ∀ z ∈ Icc a r, BranchData (R (classical.fit T)) a z) :
    EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r) := by
  intro w hw
  have hnt : ¬Tie (R (classical.fit T)) w := by
    intro h
    rcases le_total w a with ha|ha
    · exact hw.1.ne' ((hl.unique w ⟨hl.cut.1.trans hw.1.le,ha⟩).mp h)
    exact hw.2.ne ((hr w ⟨ha,hw.2.le.trans hb⟩).mp h)
  have hd : BranchData (R (classical.fit T)) a w :=
    (le_total w a).elim (fun h => hl.higher w ⟨hw.1.le,h⟩) (fun h => ho w ⟨h,hw.2.le⟩)
  have hopt : Opt 0.04 (R (classical.fit T)) w (T w) := by
    rw [←show classical.k^2=0.04 by norm_num [classical]]
    exact (Remote.canonical_policy ht).opt w
  rcases lt_trichotomy (inverseBranch (R (classical.fit T)) a w) (T w) with h|h|h
  · exact (hnt ⟨_,_,h,hd.1,hopt⟩).elim
  · exact h
  exact (hnt ⟨_,_,h,hopt,hd.1⟩).elim

theorem stable_packet (ht : T ∈ classical.canonical)
    (hp : MainAndOuter (R (classical.fit T)) T) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r) : stableOn T ℓ r :=
  stable_of_regular (packet_regular hp hr.pair.1 hw hl hr) (packet_eq ht hl hr.cut.2 hr.unique hr.lower)

theorem stable_exterior (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Regular (R (classical.fit T)) a ℓ r) : stableOn T ℓ r :=
  stable_of_regular hs (packet_eq ht hl
    (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique hr.outgoing)


theorem stable_pair (ht : T ∈ classical.canonical)
    (hp : MainAndOuter (R (classical.fit T)) T) :
    ∃ d c a b l r y, |c| ≤ 4 ∧
      Junction (R (classical.fit T)) d c l ∧ Junction (R (classical.fit T)) c a r ∧
      Geo.Exterior (R (classical.fit T)) T a b y ∧
      stableOn T l r ∧ stableOn T r y ∧ Separated (R (classical.fit T)) c a r := by
  obtain ⟨c,a,b,_,r,y,hw,hj,he,_,hs,hsep⟩ := hp.2.2
  obtain ⟨d,l,_,_,hl,_,_⟩ := hp.1 c hj.pair.1 hw
  exact ⟨d,c,a,b,l,r,y,hw,hl,hj,he,stable_packet ht hp hw hl hj,
    stable_exterior ht hj he hs,hsep⟩

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
/-! E.16 with the two actual cuts retained. The lower and upper bounds
are precisely the two fields in the definition of OneSided.LaterOnly
in V14SlopeThrough. The proof follows the actual tie along Chain. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near Adjacent Adjacent.OneSided MatrixProof
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {p q r x y z b c s : ℝ}

theorem later_encoded (T : ℝ → ℝ) :
    LaterPremise T =
      (∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
       Step T (R (classical.fit T)) a d z →
       LowBound (classical.fit T) (arc T a d) ℓ (a+d) ∧
         HighBound (classical.fit T) (arc T a d) ℓ (a+d)) := rfl

/-- The unprojected version of EachRay. The bound on curvature is imposed
only along reached steps, exactly as in the published E.16 premise. -/
theorem positioned_later (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c)
    (hc : ∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
      Step T (R (classical.fit T)) a d z →
      LowBound (classical.fit T) (arc T a d) ℓ (a+d) ∧
        HighBound (classical.fit T) (arc T a d) ℓ (a+d))
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∃ a ∈ Ioo p q, 10.134 < a ∧ a ≤ 41 ∧ Center (R (classical.fit T)) a ∧
      EqOn (inverseBranch (R (classical.fit T)) a)
        (fun t => if t=q then leftSignal T q else T t) (Icc p q) ∧
      CompleteArc classical T a p q ∧
      BranchResult classical (classical.fit T) (inverseBranch (R (classical.fit T)) a) p q ∧
      4.6 < T q-leftSignal T q := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨a,d,y,h₀,h₁,hi',hs,h₂⟩ := positioned_step ht H hi hl hv hx hw hp hq hn
  subst q
  obtain ⟨hLow,hHigh⟩ := hc h₀ h₁ hi' hs
  obtain ⟨he,h⟩ := OneSided.later_complete ht hk rfl hi' hs.reached h₀ hLow
  refine ⟨a,h.domain,hi'.first,h₁,hi'.center,he,h.opt,(h.complete_iff ht).mpr ?_,
    OneSided.later_jump ht hk rfl hi' hs.reached h₀ hLow hs.advance.1.le
      hs.incoming.jump hs.nextRisk.le⟩
  intro t ht'
  rw [he ht']
  exact hHigh t ht'

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate

def Reaches (T f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧
  IncomingData T f r b ∧
  (∃ n ≤ 8, ∃ v, Chain T f n b v ∧ 41 < v) ∧
  (∀ z ∈ Icc a 41, Center f z →
    (z=a ∧ Next f z b ∧ ExactlyTwo f z b r ∧ (∀ y ∈ Icc z b, Tie f y ↔ y=r)) ∨
    (b ≤ z ∧ ∃! w : ℝ × ℝ, Step T f z w.1 w.2))

def Passage (p : Parameters) (T : ℝ → ℝ) : Prop :=
  let f := R (p.fit T)
  ∃ x a b l r, |x| ≤ 4 ∧ Junction f x a l ∧ Exterior f T a b r ∧
    Regular f a l r ∧ PacketEstimate.Separated f x a l ∧ Reaches T f a b r

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
end
end

section
/-!
The center of E.12 may sit to the left of zero. Inspect the preceding
junction as well. Uniqueness of the tie on each half-interval recovers
both endpoints of the actual open canonical cell.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q x y r : ℝ}

theorem passage_four (ht : T ∈ classical.canonical) (h : Passage classical T) : Four T := by
  obtain ⟨_,_,_,_,_,_,hj,hr,_,_,_,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  exact four ht hj hr hb.2 hi H hv

theorem anchored (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hr : a < r) (hb : r ≤ b)
    (hu : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z=r)
    (hs : stableOn T ℓ r) (hw : q ∈ Ioc ℓ b)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  have ha : ℓ < a := by linarith only [hl.right.1]
  have huniq (w : ℝ) (hw' : w ∈ Ioc ℓ b) (hx : Tie (R (classical.fit T)) w) : w=r := by
    rcases le_total w a with h|h
    · have he := (hl.unique w ⟨hl.cut.1.trans hw'.1.le,h⟩).mp hx
      exact (hw'.1.ne he.symm).elim
    exact (hu w ⟨h,hw'.2⟩).mp hx
  have he := huniq q hw (tie_of_jump ht hq)
  subst q
  have hj : ℓ ∈ jumps T := jump_of_tie ht ((hl.unique ℓ hl.cut).mpr rfl)
  have hp' : p=ℓ := by
    rcases lt_trichotomy p ℓ with h|h|h
    · exact (hn.2 ℓ ⟨h,ha.trans hr⟩ hj).elim
    · exact h
    exact (hn.1.ne (huniq p ⟨h,hn.1.le.trans hb⟩ (tie_of_jump ht hp))).elim
  rwa [hp']

theorem preceding (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |a| ≤ 4) (hj : Junction (R (classical.fit T)) a b r) :
    ∃ x l, Junction (R (classical.fit T)) x a l := by
  obtain ⟨x,l,_,_,h,_⟩ := hc.1 a hj.pair.1 hw
  exact ⟨x,l,h⟩

theorem central_arc (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |a| ≤ 4) (hj : Junction (R (classical.fit T)) a b r)
    (h : q ∈ Icc (0:ℝ) r) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨x,l,h₁⟩ := preceding hc hw hj
  rcases lt_or_ge l q with hl|hl
  · exact anchored ht h₁ (by linarith only [hj.left.1]) hj.cut.2 hj.unique
      (stable_packet ht hc hw h₁ hj) ⟨hl,h.2.trans hj.cut.2⟩ hp hq hn
  have hx : |x| ≤ 4 := abs_le.mpr ⟨by linarith only [h.1,hl,h₁.left.2],
    h₁.pair.2.2.1.le.trans (abs_le.mp hw).2⟩
  obtain ⟨y,z,h₂⟩ := preceding hc hx h₁
  have hz : z<q := by linarith only [h.1,h₂.right.1,h₁.left.1,h₁.right.1,(abs_le.mp hw).2]
  exact anchored ht h₂ (by linarith only [h₁.left.1]) h₁.cut.2 h₁.unique
    (stable_packet ht hc hx h₂ h₁) ⟨hz,hl.trans h₁.cut.2⟩ hp hq hn

theorem initial (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |x| ≤ 4) (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Regular (R (classical.fit T)) a ℓ r)
    (h : q ∈ Icc (0:ℝ) b) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  rcases le_or_gt q ℓ with hl|hl
  · exact central_arc ht hc hw hj ⟨h.1,hl⟩ hp hq hn
  exact anchored ht hj (by linarith only [hr.distance.1])
    (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique
    (stable_exterior ht hj hr hs) ⟨hl,h.2⟩ hp hq hn

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters
def Orientations (p : Parameters) : Prop :=
  ∀ T ∈ p.canonical, Passage p T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Passage p U


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
namespace Wits.Gaussian.V14.Adjacent
open Parameters Trace Saving.Near
namespace OneSided
def LaterOnly (p : Parameters) (T : ℝ → ℝ) :=
  ∀ {ℓ a q b}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (p.fit T)) ℓ a →
    Step T (R (p.fit T)) a q b →
    LowBound (p.fit T) (arc T a q) ℓ (a+q) ∧ HighBound (p.fit T) (arc T a q) ℓ (a+q)


end OneSided
end Wits.Gaussian.V14.Adjacent
end

section
/-! The realized interval from a downstream E.16 step has exactly the
given cuts. Convert the physical branch identity and the E.16 slope
bound to the new curvature threshold, without any grid side hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof Adjacent Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {r b c : ℝ}

theorem stable_late_branch (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b) (hl : 6.45 ≤ r) (hv : 41 < c)
    (hc : LaterOnly classical T)
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨a,_,_,_,_,he,hc',hs,_⟩ :=
    positioned_later ht H hi hl hv hc p q hx hw hp hq hn
  apply stable_of_complete ht hc' hs
  intro t ht'
  exact (he (Ioo_subset_Icc_self ht')).trans (if_neg ht'.2.ne)

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
/-! The premise on every actual canonical signal in E.10 is used also
on its reflected representative. E.12 and E.16 supply only their
existing central and reached-branch estimates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate Adjacent.OneSided
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p q θ : ℝ}

theorem positive (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (h₀ : q ∈ Icc (0:ℝ) 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨x,a,b,l,r,hw,hj,hr,hs,_,hen,_,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  rcases le_or_gt q b with hq'|hq'
  · exact initial ht hc hw hj hr hs ⟨h₀.1,hq'⟩ hp hq hn
  have hl : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  exact stable_late_branch ht H hi hl hv he p q hq' h₀.2 hp hq hn

theorem seven (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ) :=
  to_grid ht ho
    (fun V hV => passage_four hV (h V hV).1)
    (fun V hV _ _ => positive hV (h V hV).1 (hc V hV) (he V hV))
    i hl hu

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false

theorem stable_at_grid (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Stable T (grid ht θ) :=
  Stability.seven h hc he ht ho

theorem short_at_grid (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Short T (grid ht θ) :=
  fun i hl hu => Or.inr (stable_at_grid h hc he ht ho i hl hu)

theorem checks_stable_iff (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔
      ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Sides T θ (grid ht θ) := by
  exact ⟨fun hs V hV t ho => (hs V hV t ho).1,
    fun hs V hV t ho => ⟨hs V hV t ho,stable_at_grid h hc he hV ho⟩⟩

end Wits.Gaussian.V14.InnerPaper.Near
end
end

section

/-! The last two intervals on a side. No positive-curvature, analytic,
or slope hypothesis is inserted in the six remaining comparisons. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Remote Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof Geo.OuterTrial.FineGate
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {a s r A b : ℝ}

/-- The interval after the last jump uses only the incoming trace profile,
even if the next center is larger than 41. -/
theorem incoming_from_profile (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hr : 20 ≤ r) (hD : 3.25 < T r-r) :
    ∀ x ∈ Ioc r (r+3.25), T x ≤ T r+0.074*(x-r) := by
  let G := inverseBranch (R (classical.fit T)) b
  have hb : T r < b := sub_pos.mp hi.offset.1
  obtain ⟨_,hprof⟩ := hi.profile
  have ha (y : ℝ) (hy : y ∈ Icc r b) :
      G y = T y ∧ AnalyticAt ℝ G y ∧ deriv G y < 0.074 := by
    obtain ⟨hy₁,_,hy₂⟩ := hprof.2.2.2.2.2.2.2.1 y hy
    rw [boundSlope,if_neg (by linarith only [hr,hb,hD] : ¬ b < 20)] at hy₂
    refine ⟨?_,hy₁,hy₂⟩
    rcases hy.1.eq_or_lt with h|h
    · subst y
      exact hprof.2.2.2.2.1
    have ho : Opt 0.04 (R (classical.fit T)) y (T y) := by
      rw [← show classical.k^2=0.04 by norm_num [classical]]
      exact (Remote.canonical_policy ht).opt y
    exact (physical_branch ht ((hprof.2.2.2.2.2.2.1 y ⟨h,hy.2⟩).2 _ ho) ho).1
  intro x hx
  have hxb : x ≤ b := by linarith only [hx.2,hD,hb]
  have hm : Icc r x ⊆ Icc r b := Icc_subset_Icc le_rfl hxb
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope G (deriv G) hx.1
    (fun y h => (ha y (hm h)).2.1.continuousAt.continuousWithinAt)
    (fun y h => (ha y (hm (Ioo_subset_Icc_self h))).2.1.differentiableAt.hasDerivAt)
  have hh := hz'.symm.trans_lt (ha z (hm (Ioo_subset_Icc_self hz))).2.2
  rw [div_lt_iff₀ (sub_pos.mpr hx.1),(ha x ⟨hx.1.le,hxb⟩).1,
    (ha r ⟨le_rfl,hx.1.le.trans hxb⟩).1] at hh
  linarith only [hh]

/-- The positional and mean comparisons still needed at the edge. -/
structure SideNumbers (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57

theorem side_of_numbers (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hr : r ∈ jumps T)
    (h₁ : MatrixProof.Next T a s) (h₂ : MatrixProof.Next T s r)
    (d : SideNumbers T a s r A) :
    SideTests T a s r A ∧ 4.2 < T r-leftSignal T r := by
  obtain ⟨_,_,b,_,ℓ,_,_,he,_,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  have hl : 6.45 ≤ ℓ := by linarith only [he.start.1,hen.1.1]
  have hbs : b < s := by linarith only [hb.2,d.previous.1]
  have hbr : b < r := hbs.trans h₂.1
  have h₀ : r ≤ 41 := by linarith only [d.last.2]
  have hs₁ := stable_late_branch ht H hi hl hv hc a s hbs (h₂.1.le.trans h₀) ha hs h₁
  have hs₂ := stable_late_branch ht H hi hl hv hc s r hbr h₀ hs hr h₂
  obtain ⟨_,_,_,_,_,_,hj,hj'⟩ := positioned_step ht H hi hl hv hbr h₀ hs hr h₂
  subst r
  exact ⟨⟨d.previous,d.last,hs₁,hs₂,d.gap,d.offset,d.lo,d.hi,Or.inr hj.incoming.jump.le,
    hj.nextRisk,incoming_from_profile ht hj.incoming (by linarith only [d.last.1])⟩,
    hj.incoming.jump⟩

end Wits.Gaussian.V14.Inward.Reach.Joint

end
end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Trace Gain Inward.Reach.Joint MatrixProof Geo.OuterTrial.FineGate
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {a s r A : ℝ}

theorem endpoints_of_numbers (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hr : r ∈ jumps T)
    (h₁ : MatrixProof.Next T a s) (h₂ : MatrixProof.Next T s r)
    (d : SideNumbers T a s r A) : Endpoints T a s r A := by
  obtain ⟨hh,hj⟩ := side_of_numbers ht h hc ha hs hr h₁ h₂ d
  exact ⟨d.previous,d.last,fun _ => ⟨piece_branch ht h₁ hh.slope₁,
    piece_branch ht h₂ hh.slope₂⟩,d.gap,d.offset,d.lo,d.hi,hj.le,hh.risk,hh.incoming⟩

end Wits.Gaussian.V14.InnerPaper.Near

end
end

section

/-! Which early comparisons are still needed to fill Front and Sides?
These equivalences preserve the original fields and both quantifiers
on the possible long exits. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ}

theorem side_positions (ht : T ∈ classical.canonical) (ho : oriented T θ) (k : Bool) :
    fourth k (grid ht θ) ∈ jumps (sideLaw k T) ∧
    previous k (grid ht θ) ∈ jumps (sideLaw k T) ∧
    Outer.Debit.position k (grid ht θ) ∈ jumps (sideLaw k T) := by
  have hh (t : ℝ) (h : t ∈ jumps T) : -t ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht (side_valid ht false).1 (side_valid ht false).2,neg_neg]
  cases k
  · exact ⟨hh _ (grid_jump ht ho 3 (by decide) (by decide)),
      hh _ (grid_jump ht ho 2 (by decide) (by decide)),
      hh _ (grid_jump ht ho 1 (by decide) (by decide))⟩
  exact ⟨grid_jump ht ho 10 (by decide) (by decide),
    grid_jump ht ho 11 (by decide) (by decide),grid_jump ht ho 12 (by decide) (by decide)⟩

structure Comparisons (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, SideNumbers (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)
  payment : 0 ≤ surplus θ c
  stop47 : slopeTest T θ c 47
  stop485 : slopeTest T θ c 48.5

theorem sides_iff_comparisons (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Sides T θ (grid ht θ) ↔ Comparisons T θ (grid ht θ) := by
  constructor
  · intro d
    refine ⟨d.close,d.seven,d.tips,?_,d.payment,d.stop47,d.stop485⟩
    intro k
    have u := d.outward k
    exact ⟨u.previous,u.last,u.gap,u.offset,u.lo,u.hi⟩
  intro d
  refine ⟨d.close,d.seven,d.tips,?_,d.payment,d.stop47,d.stop485⟩
  intro k
  have hv := (side_valid ht k).1
  obtain ⟨ha,hs,hr⟩ := side_positions ht ho k
  obtain ⟨h₁,h₂⟩ := grid_out ht θ k
  exact endpoints_of_numbers hv (h _ hv).1 (he _ hv) ha hs hr h₁ h₂ (d.outward k)

theorem checks_iff_comparisons (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔
      ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ) := by
  rw [checks_stable_iff h hc he]
  exact ⟨fun g _ hV _ ho => (sides_iff_comparisons h he hV ho).mp (g _ hV _ ho),
    fun g _ hV _ ho => (sides_iff_comparisons h he hV ho).mpr (g _ hV _ ho)⟩


end Wits.Gaussian.V14.InnerPaper.Near

end
end

section

/-! The bound at the two prescribed stopping points is equivalent to
the common value comparison and the two directional slope comparisons. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ}

structure Numerics (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, SideNumbers (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)

theorem comparisons_iff_grams :
    Comparisons T θ c ↔ Numerics T θ c ∧
      gramBound classical T θ c 47 ∧ gramBound classical T θ c 48.5 := by
  rw [two_screen_iff]
  exact ⟨fun d => ⟨⟨d.close,d.seven,d.tips,d.outward⟩,d.payment,d.stop47,d.stop485⟩,
    fun ⟨d,hw,h₁,h₂⟩ => ⟨d.close,d.seven,d.tips,d.outward,hw,h₁,h₂⟩⟩

theorem checks_iff_grams (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔ ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
      Numerics T θ (grid ht θ) ∧ gramBound classical T θ (grid ht θ) 47 ∧
        gramBound classical T θ (grid ht θ) 48.5 := by
  rw [checks_iff_comparisons h hc he]
  exact ⟨fun g _ hV _ ho => comparisons_iff_grams.mp (g _ hV _ ho),
    fun g _ hV _ ho => comparisons_iff_grams.mpr (g _ hV _ ho)⟩

end Wits.Gaussian.V14.InnerPaper.Near

end
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open Inward.Jumps V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen SplitTotals
open Phase.Hessian Phase.Hessian.Tight
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
set_option Elab.async false
variable (h : Orientations classical)
  (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
  (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
  (hj : benchmark - Rule.centralOpt < 4.32112013e-23)
  (hp : PanelPrice)

include h hc he hj hp

theorem earlier_middle {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : Comparisons T θ (grid ht θ)) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) ∧ Middle T (grid ht θ) := by
  have hs := (sides_iff_comparisons h he ht ho).mpr d
  exact ⟨start_from_tariff hj hp ht hs (short_at_grid h hc he ht ho),
    regular ht (stable_at_grid h hc he ht ho)⟩

variable (d : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ))
  (b : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    (radius T θ (moves θ (grid ht θ)) ≤ 4.276e-11 → TwoPass.comparisons T row1) ∧
    (radius T θ (moves θ (grid ht θ)) ≤ 3.263e-12 → TwoPass.comparisons T row2))
include d b

theorem geometry_rows_from_comparisons : PriorGeometryAndRows := by
  intro S hs
  obtain ⟨T,ht,heq,r,hr⟩ := choose_side hs
  obtain ⟨a,m⟩ := earlier_middle h hc he hj hp ht hr (d T ht r hr)
  exact ⟨T,ht,heq,r,_,_,a,m,b T ht r hr⟩

end Wits.Gaussian.V14.InnerPaper.Near
end
end
