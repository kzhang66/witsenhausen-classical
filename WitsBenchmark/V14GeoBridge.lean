/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoEnvelope
public import WitsBenchmark.PracJoin


public import WitsBenchmark.V14GeoWindows
public import Wits.Benchmark
public import Wits.BoxMoment


public import WitsBenchmark.PracVol

/- Source module: V14GeoTests -/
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

def margin (p : Parameters) (T : ℝ → ℝ) (r v : ℝ) :=
    let h := p.fit T
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    ((∫ x, row 0.04 (R h) x (T x) ∂ν) + Packet.L p.source (Iic r) T h) -
    (0.04*(∫ x, (v-x)^2 ∂ν)+∫ y, harm (Packet.P p.source (Iic r) T y) (φ v y)*
        (v-Packet.H p.source (Iic r) T y)^2)

theorem margin_nonpos (hc : ComparisonAt p T a r) (v : ℝ) : margin p T r v ≤ 0 :=
  sub_nonpos.mpr (hc.2.1 v)

def offset (A Q : ℝ) := 6.74+0.36*(Q-3)+0.025*(A-4)

theorem offset_le (ha : a ∈ Icc (4:ℝ) 11.4) (hq : q ∈ Icc (1.5:ℝ) 4.2) :
    offset a q ∈ Icc (6.19:ℝ) 7.4 ∧ 0 < offset a q-q := by
  unfold offset
  rcases ha with ⟨ha,hb⟩
  rcases hq with ⟨h1,h2⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

def testSignal (a i j : ℝ) := a + offset ((i+1)/10) ((j+1)/40)

def aCell (a i : ℝ) := i ∈ Icc (40:ℝ) 113 ∧ 10*a ∈ Icc i (i+1)

theorem a_cover (ha : a ∈ Ioo (4:ℝ) 11.222) : ∃ i : ℤ, aCell a i := by
  obtain ⟨h1,h2,h3⟩ := lower_index (l:=40) (r:=114) (x:=10*a)
    (by norm_num;linarith [ha.1]) (by norm_num;linarith [ha.2])
  norm_num at h1
  exact ⟨⌊10*a⌋,h1,h2,h3.le⟩

theorem incident (hx : OutCut (R h) T a r) (hf : FutureAt h T a r)
    (hu : Outgoing (R h) a r u) : active (r-a) (u-r) (R h u) := by
  have h1 := (hf.2 u hu.2.1).1
  exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,by linarith [hu.1],R_nn h _,h1⟩

def FarFloor (h T : ℝ → ℝ) (a r : ℝ) :=
    ∀ s : ℝ, 0 ≤ s → 0.036 * max (8.30-(r-a)-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) (T (r+s))

/-- The three numerical comparisons on lines 3339–3346, as distinct obligations. -/
structure Comparisons (p : Parameters) (T : ℝ → ℝ) (a r : ℝ) : Prop where
  cutoff : ∀ i : ℤ, aCell a i → r=a+4.2 →
    0.0220 ≤ margin p T r (testSignal a i 167)
  excludedCells : ∀ u, Outgoing (R (p.fit T)) a r u → ∀ i j α k : ℤ, aCell a i →
    covered (r-a) (u-r) (R (p.fit T) u) j α k → retained j α k → excluded j α k →
    0.0035 ≤ margin p T r (testSignal a i j)
  farCells : ∀ i j : ℤ, aCell a i → (j:ℝ) ∈ Icc (60:ℝ) 167 →
    40*(r-a) ∈ Icc (j:ℝ) (j+1) → FarFloor (p.fit T) T a r →
    0.0150 ≤ margin p T r (testSignal a i j)

theorem genuine (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hn : Comparisons p T a r) : r < a+4.2 := by
  obtain ⟨i,hi⟩ := a_cover ha
  apply lt_of_le_of_ne hx.1.2
  intro he
  exact (by norm_num : ¬(0.0220:ℝ) ≤ 0) ((hn.cutoff i hi he).trans (margin_nonpos hc _))

theorem passed (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hf : FutureAt (p.fit T) T a r)
    (hn : Comparisons p T a r) (hu : Outgoing (R (p.fit T)) a r u) :
    r-a ∈ Ioo (2.15:ℝ) 4.15 ∧ u-a ∈ Ioo (4.60:ℝ) 8.15 ∧
    0 < u-r ∧ R (p.fit T) u < 0.32 ∧ 4.20 < u-a-gamma (r-a) := by
  obtain ⟨i,hi⟩ := a_cover ha
  have ht := incident hx hf hu
  obtain ⟨j,α,k,hk⟩ := cover ht
  have hex : ¬ excluded j α k := by
    intro he
    have hm := hn.excludedCells u hu i j α k hi hk (retain ht hk) he
    exact (by norm_num : ¬(0.0035:ℝ) ≤ 0) (hm.trans (margin_nonpos hc _))
  have hp := safe_outcome hk hex
  rwa [show r-a+(u-r)=u-a by ring] at hp

theorem no_far_floor (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hn : Comparisons p T a r) :
    ¬ FarFloor (p.fit T) T a r := by
  obtain ⟨i,hi⟩ := a_cover ha
  obtain ⟨j,hj,hj',_⟩ := q_index (show r-a ∈ Icc (1.5:ℝ) 4.2 from
    ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩)
  intro he
  have hm := hn.farCells i j hi hj hj' he
  exact (by norm_num : ¬(0.0150:ℝ) ≤ 0) (hm.trans (margin_nonpos hc _))

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoExterior -/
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

structure Exterior (f T : ℝ → ℝ) (a b r : ℝ) : Prop where
  start : a ∈ Ioo (4:ℝ) 11.222
  incoming : Incoming f a b r (T r)
  spacing : b-a ∈ Ioo (4.60:ℝ) 8.30
  two : ExactlyTwo f a b r
  unique : ∀ x ∈ Icc a b, Tie f x ↔ x=r
  preceding : ∀ x ∈ Ico a r, OneSide f a x
  outgoing : ∀ x ∈ Icc a r, BranchData f a x
  strict : StrictMonoOn (inverseBranch f a) (Icc a r)
  fixed : inverseBranch f a a = a
  left : inverseBranch f a r = leftSignal T r
  distance : r-a ∈ Ioo (2.15:ℝ) 4.15
  displacement : T r-a ∈ Ioo (4.60:ℝ) 8.15
  positive : 0 < T r-r
  risk : f (T r) < 0.32
  jump : 4.20 < T r-leftSignal T r

theorem exterior_at (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16) (hp : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hc : ComparisonAt p T a r)
    (hf : FutureAt (p.fit T) T a r) (hn : Comparisons p T a r) :
    ∃ b, Exterior (R (p.fit T)) T a b r := by
  have hu := hx.2.2.2.2.2.2.2.2.2 (genuine hc hp hx hn)
  have ho := hu.2.1
  obtain ⟨h1,h2,h3,h4,h5⟩ := passed hc hp hx hf hn hu
  obtain ⟨b,hb⟩ := immediate ht hk ha hx ho (sub_pos.mp h3) (by linarith)
  have hj : 4.20 < T r-leftSignal T r := by
    linarith only [h5,hx.2.2.2.2.2.2.1]
  have htwo : ExactlyTwo (R (p.fit T)) a b r := by
    refine ⟨leftSignal T r,hx.2.2.2.1,T r,hb.member,by linarith,fun v => ⟨?_,?_⟩⟩
    · intro hv
      rcases hx.2.2.2.2.2.2.2.2.1 v hv with h|h
      · exact Or.inl h
      obtain ⟨_,_,hv1,hv2,_⟩ := passed hc hp hx hf hn h
      obtain ⟨c,hc'⟩ := immediate ht hk ha hx hv (sub_pos.mp hv1) (by linarith)
      have he := next_unique hb.next hc'.next
      subst c
      exact Or.inr (unique_branch (actual ht) hc'.member hb.member hv ho)
    rintro (rfl|rfl)
    · exact hx.2.2.2.2.1
    exact ho
  have hg : b-a < 8.30 := by
    apply lt_of_not_ge
    intro hh
    apply no_far_floor hc hp hx hn
    intro s hs
    exact far (actual ht) hb.next.2.1 (tracked hb.right hb.member ho) hh hs _
  obtain ⟨h6,h7,h8,h9⟩ := outgoing_piece ht ha hm hx h1.2.le
  exact ⟨b,hp,hb,⟨by linarith [hb.length.1,h2.1],hg⟩,htwo,
    continuous_switch hx.2.1 hb.right htwo,hx.2.1,h6,h7,h8,h9,h1,h2,h3,h4,hj⟩

theorem exterior (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16) (hp : a ∈ Ioo (4:ℝ) 11.222)
    (hn : ∀ r, OutCut (R (p.fit T)) T a r → Comparisons p T a r) :
    ∃ r b, Exterior (R (p.fit T)) T a b r := by
  obtain ⟨r,hx,hc,hf⟩ := actual_comparison ht hk ha hm
  exact ⟨r,exterior_at ht hk ha hm hp hx hc hf (hn r hx)⟩

/-- Equation (E.26) in the canonical right-continuous convention. -/
theorem coordinates (f T : ℝ → ℝ) (a b r : ℝ) :
    let q := r-a
    let u := T r
    let d := u-a
    let D := d-q
    let V := f u
    let L := b-r
    r=a+q ∧ u=a+d ∧ u=r+D ∧ V=f u ∧ L=b-r ∧ D=u-r ∧ L=b-a-q := by
  dsimp only
  exact ⟨by ring,by ring,by ring,rfl,rfl,by ring,by ring⟩

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoBridge -/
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

def NearPair (f : ℝ → ℝ) (b a : ℝ) :=
  f b < 0.16 ∧ f a < 0.16 ∧ 6.193 < a-b ∧ a-b < 7.222

def FullSwitch (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ r ∈ Icc a b, r-a ∈ Ioo (2.5:ℝ) 4 ∧ b-r ∈ Ioo (2.5:ℝ) 4 ∧
    ExactlyTwo f a b r ∧ (∀ y ∈ Icc a b, Tie f y ↔ y=r) ∧
    (∀ x ∈ Icc a r, BranchData f a x) ∧ StrictMonoOn (inverseBranch f a) (Icc a r) ∧
    (∀ x ∈ Icc r b, BranchData f b x) ∧ StrictMonoOn (inverseBranch f b) (Icc r b)

structure Locations (f : ℝ → ℝ) : Prop where
  first : ∃ b a, Next f b a ∧ b ≤ 4 ∧ 4 < a ∧ a < 11.222
  central : ∀ b a, Next f b a → b ≤ 4 → -4 ≤ a → NearPair f b a
  bounds : ∀ a b, Next f a b →
    (a ∈ Ioc (4:ℝ) 5.20 → 6.134 < b-a) ∧
    (a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < b-a) ∧
    (a ∈ Ioc (6.52:ℝ) 8 → 5.60 < b-a)

theorem inner (ht : T ∈ p.canonical) (hl : Locations (R (p.fit T)))
    (hn : Next (R (p.fit T)) b a) (hb : b ≤ 4) (ha : -4 ≤ a) :
    SingleSwitch (R (p.fit T)) b a ∧ FullSwitch (R (p.fit T)) b a := by
  obtain ⟨h1,h2,h3,h4⟩ := hl.central b a hn hb ha
  exact ⟨switch_of_gap_bounds ht hn.1 h1 hn.2.1 h2 h3.le h4.le,
    full_pair ht hn.1 h1 hn.2.1 h2 h3.le h4.le⟩

def Numerical (p : Parameters) (T : ℝ → ℝ) :=
  ∀ b a r, Next (R (p.fit T)) b a → b ≤ 4 → a ∈ Ioo (4:ℝ) 11.222 →
  NearPair (R (p.fit T)) b a → OutCut (R (p.fit T)) T a r → Comparisons p T a r

def Side (f T : ℝ → ℝ) :=
  (∀ b a, Next f b a → b ≤ 4 → -4 ≤ a →
    NearPair f b a ∧ SingleSwitch f b a ∧ FullSwitch f b a) ∧
  ∃ c a r b, Next f c a ∧ c ≤ 4 ∧ FullSwitch f c a ∧ Exterior f T a b r ∧
    b ∈ Ioo (10.134:ℝ) 19.70 ∧ StrictMonoOn (inverseBranch f b) (Icc r b)

theorem right_side (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : Locations (R (p.fit T))) (hn : Numerical p T) : Side (R (p.fit T)) T := by
  refine ⟨fun b a hx hb ha => ⟨hl.central _ _ hx hb ha,inner ht hl hx hb ha⟩,?_⟩
  obtain ⟨c,a,h1,h2,h3,h4⟩ := hl.first
  have h5 : -4 ≤ a := by linarith
  have hm := hl.central _ _ h1 h2 h5
  obtain ⟨r,b,he⟩ := exterior ht hk h1.2.1 hm.2.1 ⟨h3,h4⟩
    (fun r => hn c a r h1 h2 ⟨h3,h4⟩ hm)
  obtain ⟨hl1,hl2,hl3⟩ := hl.bounds _ _ he.incoming.next
  exact ⟨c,a,r,b,h1,h2,(inner ht hl h1 h2 h5).2,he,position he.start hl1 hl2 hl3 he.spacing,
    incoming_strict he.incoming⟩

theorem reflected (ht : T ∈ p.canonical) :
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      ∀ x, R (p.fit U) x = R (p.fit T) (-x) := by
  have h := Remote.reflect_policy (Remote.canonical_policy ht)
  obtain ⟨r,hr,hu⟩ := p.exact_optimal_rep h.adm h.best
  refine ⟨p.T r,(p.in_canonical hr).1,hu.1.symm,fun x => ?_⟩
  have he : p.fit (p.T r) = Remote.flipLaw (p.fit T) := by
    rw [h.fit]
    exact congrArg post (Measure.map_congr hu.1).symm
  rw [he,Remote.reflect_risk ht.1.recv]

theorem both (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : ∀ U ∈ p.canonical, Locations (R (p.fit U)))
    (hn : ∀ U ∈ p.canonical, Numerical p U) :
    Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U := by
  obtain ⟨U,hu,h1,h2⟩ := reflected ht
  rw [← funext h2]
  exact ⟨right_side ht hk (hl T ht) (hn T ht),U,hu,h1,right_side hu hk (hl U hu) (hn U hu)⟩

end Wits.Gaussian.V14.Geo
end
end
