/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP90CutSource

public import WitsBenchmark.CP91CutFilter
public import WitsBenchmark.E17LightNum
public import WitsBenchmark.Main132Cover_T


public import WitsBenchmark.P94LinkEntire
public import WitsBenchmark.E17SharpMoment_M
public import WitsBenchmark.E17RiskTail

/- Source module: CP105RankSource_T -/
@[expose] public section

-- V14RankSource.lean

/-! E.17. Exact monotone bounds on the source force after one, two or
three surviving cuts. The extension beyond the table is used only for dl. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a b c u v y z F : ℝ} {A B C D E : Span} {x m n : Cut} {V W : Band} {G : Book}

def Span.prod (a b : Span) : Span :=
  ⟨min (a.lo*b.lo) (a.hi*b.lo),max (a.lo*b.hi) (a.hi*b.hi)⟩

theorem Span.has.prod (hu : A.has u) (hv : B.has v) (hp : 0 ≤ u) : (A.prod B).has (u*v) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hv.1 hp)
    rcases le_total 0 B.lo with hl|hl
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hu.1 hl)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right hu.2 hl)
  refine le_trans (mul_le_mul_of_nonneg_left hv.2 hp) ?_
  rcases le_total 0 B.hi with hl|hl
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hu.2 hl)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_right hu.1 hl)

def nextFrac (a b : Span) : Span :=
  ⟨ratioQ a.hi (a.hi+b.hi),ratioQ a.lo (a.lo+b.lo)⟩
def decay (a : Span) : Span := ⟨τ a.hi,τ a.lo⟩

theorem probability_down (hx : a ≤ c) (hh : 0 ≤ u) (hl : u ≤ v) :
    ratioQ c (c+v) ≤ ratioQ a (a+u) := by
  have hm : Geo.tail classical (c+v) ≤ Geo.tail classical (c+u) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith only [hl]))
  exact (div_le_div_of_nonneg_right hm (Geo.tpos _ _).le).trans
    (Geo.excess_order (p:=classical) rfl hx hh)

theorem next_bound (ha : A.has a) (hb : B.has b) (hl : 0 ≤ B.lo) :
    (nextFrac A B).has (ratioQ a (a+b)) :=
  ⟨probability_down ha.2 (hl.trans hb.1) hb.2,probability_down ha.1 hl hb.1⟩

theorem decay_bound (ha : A.has a) : (decay A).has (τ a) :=
  ⟨excess_mono (p:=classical) rfl ha.2,excess_mono (p:=classical) rfl ha.1⟩

def forwardQ (x : Cut) := ratioQ x.c (x.c+x.R)

theorem forwardQ_pos (x : Cut) : 0 ≤ forwardQ x :=
  (div_pos (Geo.tpos classical _) (Geo.tpos classical _)).le

def shortEnd : Span := ⟨1.9,14.6⟩
def longEnd : Span := ⟨3.9,21⟩

/-- Projections needed to evaluate the three nested powers of the survival
ratio. There is no assumption on the sign of the proposed result. -/
structure Future (G : Book) (x m n : Cut) (F : ℝ) : Prop where
  next : m.c=x.c+x.R
  second : n.c=m.c+m.R
  front : Forward (hit G) m
  near : x.c ≤ 21 → hit G m ∧ Forward (hit G) n
  core : x.c ≤ 10 → hit G n
  one : 8.4 ≤ m.c → ∃ K, shortEnd.has K ∧ F-x.dr+τ x.c=forwardQ x*(m.dl+K)
  two : x.c ≤ 21 → ∃ K, shortEnd.has K ∧
    F-x.dr+τ x.c=forwardQ x*(m.g+forwardQ m*(n.dl+K))
  three : x.c ≤ 10 → ∃ K, longEnd.has K ∧
    F-x.dr+τ x.c=forwardQ x*(m.g+forwardQ m*(n.g+forwardQ n*K))

def ReadBand (G : Book) (A : Span) (V : Band) :=
  ∀ i : ℕ, i < 2760 → A.hits (sourceCell i) → (G i).valid V

theorem ReadBand.sound (h : ReadBand G A V) (hc : A.has x.c) (h₀ : hit G x) : V.holds x := by
  obtain ⟨i,hi,hl,hr⟩ := h₀
  exact hr.enlarge (h i hi (hc.meet hl))

def nested (A B D : Span) := ((nextFrac A B).prod D).minus (decay A)
def more (A : Span) (V : Band) (D : Span) := V.gap.plus ((nextFrac A V.right).prod D)

/-- These tests have only chart values, source data and arithmetic as inputs. -/
inductive Source (G : Book) (A B D : Span) : Prop where
  | one (hB : 0 ≤ B.lo) (h₀ : 8.4 ≤ (A.plus B).lo)
      (L : Span) (hL : ReadRight G (A.plus B) L)
      (pay : (nested A B (L.plus shortEnd)).within D)
  | two (hB : 0 ≤ B.lo) (h₀ : A.hi ≤ 21)
      (U : Band) (hU : ReadBand G (A.plus B) U) (hp : 0 ≤ U.right.lo)
      (L : Span) (hL : ReadRight G ((A.plus B).plus U.right) L)
      (pay : (nested A B (more (A.plus B) U (L.plus shortEnd))).within D)
  | three (hB : 0 ≤ B.lo) (h₀ : A.hi ≤ 10)
      (U : Band) (hU : ReadBand G (A.plus B) U) (hp : 0 ≤ U.right.lo)
      (W : Band) (hW : ReadBand G ((A.plus B).plus U.right) W) (hq : 0 ≤ W.right.lo)
      (pay : (nested A B (more (A.plus B) U
        (more ((A.plus B).plus U.right) W longEnd))).within D)

theorem nested_sound (ha : A.has x.c) (hb : B.has x.R) (hp : 0 ≤ B.lo)
    (hc : C.has y) (he : F-x.dr+τ x.c=forwardQ x*y) (h : (nested A B C).within D) :
    D.has (F-x.dr) := by
  have hh := ((next_bound ha hb hp).prod hc (forwardQ_pos x)).minus (decay_bound ha)
  have he' : forwardQ x*y-τ x.c=F-x.dr := by linarith only [he]
  change (nested A B C).has (forwardQ x*y-τ x.c) at hh
  rw [he'] at hh
  exact hh.enlarge h

theorem more_sound (ha : A.has x.c) (hb : V.holds x) (hp : 0 ≤ V.right.lo)
    (hc : C.has y) : (more A V C).has (x.g+forwardQ x*y) :=
  hb.1.plus ((next_bound ha hb.2.2.2.2.2 hp).prod hc (forwardQ_pos x))

theorem Source.sound (h : Source G A B D) (hf : Future G x m n F) (ha : A.has x.c)
    (hb : B.has x.R) : D.has (F-x.dr) := by
  have hm : (A.plus B).has m.c := by rw [hf.next];exact ha.plus hb
  cases h with
  | one hB h₀ L hL pay =>
    obtain ⟨K,hK,he⟩ := hf.one (h₀.trans hm.1)
    exact nested_sound ha hb hB ((hL.sound hm hf.front).plus hK) he pay
  | two hB h₀ U hU hp L hL pay =>
    obtain ⟨h₁,h₂⟩ := hf.near (ha.2.trans h₀)
    have hu := hU.sound hm h₁
    have hn : ((A.plus B).plus U.right).has n.c := by
      rw [hf.second];exact hm.plus hu.2.2.2.2.2
    obtain ⟨K,hK,he⟩ := hf.two (ha.2.trans h₀)
    exact nested_sound ha hb hB (more_sound hm hu hp ((hL.sound hn h₂).plus hK)) he pay
  | three hB h₀ U hU hp W hW hq pay =>
    have hx := ha.2.trans h₀
    have hu := hU.sound hm (hf.near (hx.trans (by norm_num))).1
    have hn : ((A.plus B).plus U.right).has n.c := by
      rw [hf.second];exact hm.plus hu.2.2.2.2.2
    have hw := hW.sound hn (hf.core hx)
    obtain ⟨K,hK,he⟩ := hf.three hx
    exact nested_sound ha hb hB (more_sound hm hu hp (more_sound hn hw hq hK)) he pay

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankFuture.lean
/-! The actual survival expansion at a cut uses only estimates from the
previous round. No force or position on the next round is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {T : ℝ → ℝ} {a p q F : ℝ} {G : Book} {s : Run} {k : ℕ} {x m n : Cut}
    {t : Trial} {d : Mark}

theorem forwardQ_stats (T : ℝ → ℝ) (a p q : ℝ) : forwardQ (stats T a p q)=ratioQ p q := by
  simp only [forwardQ,stats,atCut,show p+(q-p)=q by ring]

theorem future_of_book (hb : Actual (hit G)) (ht : T ∈ classical.canonical)
    (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    Future G (stats T a p q) (stats T p q (rightN ht q))
      (stats T q (rightN ht q) (rightN ht (rightN ht q))) (averageForce classical T p) := by
  obtain ⟨_,_,hr,_,_,h₁,h₂⟩ := hb.neighbors ht ho hc he hw ha hp hq hn hm
  obtain ⟨hr',hr''⟩ := rightN_spec ht q
  obtain ⟨hs',hs''⟩ := rightN_spec ht (rightN ht q)
  have hq' := hw.1.trans hm.1.le
  have hᵣ := hq'.trans hr''.1.le
  have hₛ := hᵣ.trans hs''.1.le
  have z := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hq' hw.2 hp hq hm
  have v (h : p ≤ 21) := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hᵣ
    (show q ≤ 34.5 by linarith only [z.width,h]) hq hr' hr''
  have w (h : p ≤ 10) := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hₛ
    (show rightN ht q ≤ 34.5 by
      linarith only [z.width,(v (by linarith only [h])).width,h]) hr' hs' hs''
  refine ⟨by simp only [stats,atCut];ring,by simp only [stats,atCut];ring,hr,h₁,h₂,?_,?_,?_⟩
  · intro h
    obtain ⟨K,hK,hf⟩ := first_expansion ht z h
    refine ⟨K,hK,?_⟩
    rw [forwardQ_stats]
    simp only [stats,atCut]
    linarith only [hf]
  · intro h
    obtain ⟨K,hK,hf⟩ := second_expansion ht z (v h) hw.1
    refine ⟨K,hK,?_⟩
    rw [forwardQ_stats,forwardQ_stats]
    simp only [stats,atCut]
    linarith only [hf]
  intro h
  obtain ⟨K,hK,hf⟩ := third_expansion ht z (v ((show p ≤ 10 from h).trans (by norm_num))) (w h) hw.1
  refine ⟨K,hK,?_⟩
  rw [forwardQ_stats,forwardQ_stats,forwardQ_stats]
  simp only [stats,atCut]
  linarith only [hf]

structure SourceTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) : Prop where
  first : (t.trim (G d.row)).live →
    Source G (d.zone k) (t.trim (G d.row)).right t.first.source
  last : 12 ≤ k → ∀ i : ℕ, i<t.count → (t.subpiece (G d.row) d i).live →
    Source G (d.zone k) (t.subpiece (G d.row) d i).right (t.last i).source

structure ForceTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) (x : Cut) (F : ℝ) : Prop where
  first : t.first.pressure.has F
  tie : t.tie.has x.e
  last : 12 ≤ k → ∀ i : ℕ, i<t.count →
    (t.subpiece (G d.row) d i).holds x → (t.last i).pressure.has F

theorem SourceTests.paid (h : SourceTests G t k d) (hp : ForceTests G t k d x F)
    (hf : Future G x m n F) (hd : d.tracks x) (ht : (t.trim (G d.row)).holds x) :
    Measured t k (G d.row) d x F := by
  refine ⟨⟨hp.first,(h.first ht.live).sound hf (hd.zone k) ht.2.2.2.2.2⟩,hp.tie,?_⟩
  intro h₀ i hi hx
  exact ⟨hp.last h₀ i hi hx,(h.last h₀ i hi hx.live).sound hf (hd.zone k) hx.2.2.2.2.2⟩

def Run.sourceTests (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
      SourceTests (s.book k) (s.trial k d) k d

def Run.forceTests (s : Run) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q →
    ∀ k : ℕ, k<20 → Actual (hit (s.book k)) →
    ∀ d : Mark, d.tracks (stats T a p q) → s.admitted d →
      (s.book k d.row).holds (stats T a p q) →
      ForceTests (s.book k) (s.trial k d) k d (stats T a p q) (averageForce classical T p)



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankExport.lean
/-! The last book is obtained by decoding the released entries, so a
submission provides only the intermediate books, not a second target. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false

def selectRow (i : ℕ) : List Outer.Ranking.Entry → Option Outer.Ranking.Entry
  | [] => none
  | r::rs => if r.index=i then some r else selectRow i rs

theorem selectRow_found {i : ℕ} {rs : List Outer.Ranking.Entry} (h : ∃ r ∈ rs, r.index=i) :
    ∃ r ∈ rs, r.index=i ∧ selectRow i rs = some r := by
  induction rs with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a.index=i
    · exact ⟨a,List.mem_cons_self,ha,by rw [selectRow,if_pos ha]⟩
    obtain ⟨r,hr,e⟩ := h
    have hm : r ∈ as := by
      rcases List.mem_cons.mp hr with rfl|h
      · exact False.elim (ha e)
      exact h
    obtain ⟨u,hu,f,g⟩ := ih ⟨r,hm,e⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,f,by rw [selectRow,if_neg ha,g]⟩

def entryBand (r : Outer.Ranking.Entry) : Band :=
  ⟨⟨(2100+(r.first:ℝ))/500,(2101+(r.last:ℝ))/500⟩,
    ⟨Outer.Ranking.read Den r.el/1000000-1,Outer.Ranking.read Den r.eh/1000000-1⟩,
    broad.dl,
    ⟨Outer.Ranking.read Den r.dl/1000000,Outer.Ranking.read Den r.dh/1000000⟩,
    ⟨4.2,Outer.Ranking.read Den r.lh/1000000⟩,
    ⟨Outer.Ranking.read Den r.rl/1000000,Outer.Ranking.read Den r.rh/1000000⟩⟩


theorem entry_projection {r : Outer.Ranking.Entry} (h : r.first ≤ r.last) : Project (entryBand r) r := by
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [entryBand];apply le_of_eq;ring



def Transitions (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
    Checked (s.trial k d) (s.book k) k d (s.book (k+1) d.row)


end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: CP93CutFrame -/
@[expose] public section

-- frames of the cuts
-- V14AdjacentExtended.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit.Source

theorem dens_symmetric (hp : p.σ=5) (x : ℝ) : dens p (-x)=dens p x := by
  rw [Geo.dens_exp hp,Geo.dens_exp hp,neg_sq]

theorem mean_center (hp : p.σ=5) (h : a < b) (hc : 0 ≤ a+b) :
    0 ≤ meanX p a b ∧ meanX p a b ≤ (a+b)/2 := by
  have hm := mean_moves hp (neg_lt_neg h) h (by linarith) (by linarith)
  rw [reverse_id hp h] at hm
  refine ⟨?_,by linarith only [hm]⟩
  rw [mean_formula hp h,← Geo.span p h.le]
  apply div_nonneg _ (interval_mass_pos p h).le
  apply mul_nonneg (by norm_num)
  rw [sub_nonneg,Geo.dens_exp hp,Geo.dens_exp hp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) hc])) (div_nonneg norm_pos.le (by norm_num))

theorem second_extended (hp : p.σ = 5) (hab : a < b) (hm : 0 < a+2*Outer.Debit.Source.mean p a b) :
    moment p a b ≤ 2*(Outer.Debit.Source.mean p a b)^2 := by
  let s := 2*Outer.Debit.Source.mean p a b
  have hi := excess_integrable p a b
  have hq := sample p a b
  have hn := normalized p hab
  apply le_of_mul_le_mul_right _ (pos p hab)
  by_cases hs : s ≤ b-a
  · have he := centered hp hab.le hs
    have h₀ : Integrable (fun x => (x-a)^2-s*(x-a)) (p.source.restrict (Ioc a b)) :=
      hq.sub (hi.const_mul s)
    have h₁ : Integrable (fun x => 50*(x-a)-25*s) (p.source.restrict (Ioc a b)) :=
      (hi.const_mul 50).sub (integrable_const _)
    rw [integral_sub (h₀.const_mul (a+s)) h₁,integral_const_mul,
      integral_sub hq (hi.const_mul s),integral_sub (hi.const_mul 50) (integrable_const _),
      integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,hn.1,hn.2] at he
    have hh : 0 < a+s := hm
    apply le_of_mul_le_mul_left _ hh
    unfold s mass at he ⊢
    linarith only [he]
  have hi' : (∫ x in Ioc a b, (x-a)^2 ∂p.source) ≤ ∫ x in Ioc a b, s*(x-a) ∂p.source := by
    apply integral_mono_ae hq (hi.const_mul s)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx.2,not_le.mp hs]) (sub_nonneg.mpr hx.1.le)
  rw [integral_const_mul,hn.1,hn.2] at hi'
  unfold s at hi'
  linarith only [hi']


theorem scatter_left (hp : p.σ=5) (hab : a < b) :
    Outer.Debit.Source.variance p a b ≤ (meanX p a b-a)^2 := by
  by_cases hc : 0 ≤ a+b
  · have hm := mean_center hp hab hc
    have hi := mean_inside hp hab
    rw [mean_eq p hab] at hm hi ⊢
    rw [Outer.Debit.Source.variance_formula p hab]
    linarith only [second_extended hp hab (by linarith only [hm.1,hi.1])]
  have hm := mean_center hp (neg_lt_neg hab) (by linarith)
  rw [reverse_id hp hab] at hm
  rw [scatter_density hp hab]
  refine (normal_variance hp hab).trans ?_
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ (b-a)/2)
    (by linarith only [hm.2] : (b-a)/2 ≤ meanX p a b-a) 2
  linarith only [hh,sq_nonneg (b-a)]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSkew.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit

def third (p : Parameters) (a b : ℝ) :=
  (∫ x in a..b, (x-meanX p a b)^3*dens p x)

theorem balanced (h : a < b) (p : Parameters) :
    (∫ x in a..b, (x-meanX p a b)*dens p x) = 0 := by
  rw [← integrate_density p _ h.le,mean_eq p h]
  simp_rw [← sub_sub]
  exact source_center p h

theorem centred_sq (h : a < b) (p : Parameters) :
    (∫ x in a..b, (x-meanX p a b)^2*dens p x) = Source.variance p a b*Source.mass p a b := by
  rw [← integrate_density p _ h.le,Source.variance,div_mul_cancel₀ _ (Source.pos p h).ne',mean_eq p h]
  simp_rw [← sub_sub]

theorem skew_bound (hp : p.σ=5) (h : a < b) :
    |third p a b| ≤ (b-a)*(Source.variance p a b*Source.mass p a b) := by
  have hm := mean_inside hp h
  have hc := continuous_dens hp
  rw [← centred_sq h,third,← intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun x => (x-meanX p a b)^3*dens p x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj : IntervalIntegrable (fun x => (b-a)*((x-meanX p a b)^2*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hh (x : ℝ) : 0 ≤ (x-meanX p a b)^2*dens p x :=
    mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  rw [abs_le,← intervalIntegral.integral_neg]
  constructor
  · apply intervalIntegral.integral_mono_on h.le hj.neg hi
    intro x hx
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right (show -(b-a) ≤ x-meanX p a b by
      linarith only [hx.1,hm.2]) (hh x)]
  apply intervalIntegral.integral_mono_on h.le hi hj
  intro x hx
  linarith only [mul_le_mul_of_nonneg_right (show x-meanX p a b ≤ b-a by
    linarith only [hx.2,hm.1]) (hh x)]

theorem skew_value (hp : p.σ=5) (h : a < b) :
    third p a b = 25*((a-meanX p a b)^2*dens p a - (b-meanX p a b)^2*dens p b)-
      meanX p a b*(Source.variance p a b*Source.mass p a b) := by
  let m := meanX p a b
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => -25*((y-m)^2*dens p y))
      ((x-m)^3*dens p x+m*((x-m)^2*dens p x)-50*((x-m)*dens p x)) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).sub_const m).fun_pow 2).fun_mul (Geo.dens_diff hp x)).const_mul (-25)) (Eq.symm ?_)
    ring
  have h₁ : IntervalIntegrable (fun x => (x-m)^3*dens p x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun x => m*((x-m)^2*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₃ : IntervalIntegrable (fun x => 50*((x-m)*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  unfold m at hh
  rw [balanced h,centred_sq h] at hh
  unfold third
  linarith only [hh]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSign.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit
def cubicDiff (m a x : ℝ) := ((x-m)^3 - (m-a)^2*(x-m))

theorem cubic_reflect (m a x : ℝ) : cubicDiff m a (2*m-x)= -cubicDiff m a x := by
  unfold cubicDiff;ring

theorem cubic_sign (ha : a ≤ m) (hx : m ≤ x) :
    (x ≤ 2*m-a → cubicDiff m a x ≤ 0) ∧ (2*m-a ≤ x → 0 ≤ cubicDiff m a x) := by
  rw [show cubicDiff m a x=(x-m)*(x-a)*(x-(2*m-a)) by unfold cubicDiff;ring]
  have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (ha.trans hx))
  exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h),
    fun h => mul_nonneg hh (sub_nonneg.mpr h)⟩

theorem cubic_inner (hp : p.σ=5) (ha : a < m) (hm : 0 ≤ m) :
    0 ≤ ∫ x in a..2*m-a, cubicDiff m a x*dens p x := by
  let f := fun x => cubicDiff m a x*dens p x
  have hc := continuous_dens hp
  have hf : Continuous f := by unfold f cubicDiff;fun_prop
  have he := intervalIntegral.integral_comp_sub_left (a:=m) (b:=2*m-a) f (2*m)
  rw [show 2*m-(2*m-a)=a by ring,show 2*m-m=m by ring] at he
  change 0 ≤ ∫ x in a..2*m-a, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a m)
    (hf.intervalIntegrable m (2*m-a)),← he,← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  have hd : dens p x ≤ dens p (2*m-x) := by
    rw [Geo.dens_exp hp,Geo.dens_exp hp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
    linarith only [mul_nonneg hm (sub_nonneg.mpr hx.1)]
  unfold f
  rw [cubic_reflect]
  linarith only [mul_le_mul_of_nonpos_left hd ((cubic_sign ha.le hx.1).1 hx.2)]

theorem third_sign (hp : p.σ=5) (h : a < b) (hc : 0 ≤ a+b) :
    0 ≤ third p a b := by
  let m := meanX p a b
  have ha : a < m := (mean_inside hp h).1
  have hm : 0 ≤ m ∧ m ≤ (a+b)/2 := mean_center hp h hc
  have hd := continuous_dens hp
  have hf : Continuous (fun x => cubicDiff m a x*dens p x) := by unfold cubicDiff;fun_prop
  have hr : 0 ≤ ∫ x in 2*m-a..b, cubicDiff m a x*dens p x := by
    apply intervalIntegral.integral_nonneg (by linarith [hm.2])
    intro x hx
    exact mul_nonneg ((cubic_sign ha.le (by linarith only [hx.1,ha])).2 hx.1)
      (gaussianPDFReal_nonneg ..)
  have hh := add_nonneg (cubic_inner hp ha hm.1) hr
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at hh
  have he (x : ℝ) : cubicDiff m a x*dens p x =
      (x-m)^3*dens p x-(m-a)^2*((x-m)*dens p x) := by unfold cubicDiff;ring
  simp_rw [he] at hh
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul] at hh
  unfold m at hh
  rw [balanced h,mul_zero,sub_zero] at hh
  exact hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDerivatives.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit
def changeVar (p : Parameters) (a b A B : ℝ) :=
  (B*dens p b*((b-meanX p a b)^2-Source.variance p a b)-
   A*dens p a*((a-meanX p a b)^2-Source.variance p a b))/Source.mass p a b

theorem deriv_moments (hp : p.σ=5) (hf : HasDerivAt f A t) (hg : HasDerivAt g B t) :
    HasDerivAt (fun x => Geo.tail p (f x)-Geo.tail p (g x))
      (B*dens p (g t)-A*dens p (f t)) t ∧
    HasDerivAt (fun x => 25*(dens p (f x)-dens p (g x)))
      (B*dens p (g t)*g t - A*dens p (f t)*f t) t ∧
    HasDerivAt (fun x => 25*(Geo.tail p (f x)-Geo.tail p (g x))+
      25*(f x*dens p (f x)-g x*dens p (g x)))
      (B*dens p (g t)*(g t)^2 - A*dens p (f t)*(f t)^2) t := by
  have h₀ := ((Geo.tail_diff hp _).comp t hf).sub ((Geo.tail_diff hp _).comp t hg)
  have h₁ := (Geo.dens_diff hp _).comp t hf
  have h₂ := (Geo.dens_diff hp _).comp t hg
  refine ⟨?_,?_,?_⟩
  · convert h₀ using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    ring
  · convert (h₁.sub h₂).const_mul 25 using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    ring
  convert (h₀.const_mul 25).add (((hf.mul h₁).sub (hg.mul h₂)).const_mul 25) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  try simp only [Function.comp_apply]
  ring

theorem deriv_variance (hp : p.σ=5) (hf : HasDerivAt f A t) (hg : HasDerivAt g B t)
    (h : f t < g t) :
    HasDerivAt (fun x => Source.variance p (f x) (g x)) (changeVar p (f t) (g t) A B) t := by
  obtain ⟨h₀,h₁,h₂⟩ := deriv_moments hp hf hg
  have hn : Geo.tail p (f t)-Geo.tail p (g t) ≠ 0 := by
    rw [← Geo.span p h.le]
    exact (interval_mass_pos p h).ne'
  have hd := (h₂.div h₀ hn).sub ((h₁.div h₀ hn).pow 2)
  have hx := hf.continuousAt.eventually_lt hg.continuousAt h
  refine (HasDerivAt.congr_of_eventuallyEq (f:=fun x =>
    (25*(Geo.tail p (f x)-Geo.tail p (g x))+25*(f x*dens p (f x)-g x*dens p (g x)))/
    (Geo.tail p (f x)-Geo.tail p (g x))-(25*(dens p (f x)-dens p (g x))/
    (Geo.tail p (f x)-Geo.tail p (g x)))^2) ?_ ?_)
  · refine HasDerivAt.congr_deriv hd ?_
    simp only [Pi.div_apply,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one]
    rw [changeVar,variance_formula hp h,mean_formula hp h,Source.mass,Geo.span p h.le]
    field_simp
    ring
  filter_upwards [hx] with x hxy
  rw [variance_formula hp hxy,mean_formula hp hxy,add_div,
    mul_div_cancel_right₀ _ (by rw [← Geo.span p hxy.le];exact (interval_mass_pos p hxy).ne')]

theorem left_derivative (hp : p.σ=5) (h : a < b) :
    HasDerivAt (fun u => Source.variance p u b)
      (-(dens p a*((a-meanX p a b)^2-Source.variance p a b))/Source.mass p a b) a := by
  have he := deriv_variance hp (hasDerivAt_id' a) (hasDerivAt_const a b) h
  simpa only [changeVar,zero_mul,zero_sub,one_mul] using he

theorem longer (hp : p.σ=5) (b : ℝ) : AntitoneOn (fun u => Source.variance p u b) (Iio b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iio _)
  · exact fun x hx => (left_derivative hp hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (left_derivative hp ((show x ∈ Iio b from interior_subset hx))).differentiableAt.differentiableWithinAt
  intro x hx
  have h : x < b := (show x ∈ Iio b from interior_subset hx)
  rw [(left_derivative hp h).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (Source.pos p h).le
  apply neg_nonpos.mpr
  apply mul_nonneg (gaussianPDFReal_nonneg ..)
  have hv := scatter_left hp h
  linarith only [hv]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentTranslation.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit

theorem change_eq (hp : p.σ=5) (h : a < b) : changeVar p a b 1 1 =
    -third p a b/(25*Source.mass p a b) := by
  have hm := mean_formula hp h
  rw [← Geo.span p h.le,eq_div_iff (interval_mass_pos p h).ne'] at hm
  rw [changeVar,skew_value hp h]
  have hn := Source.pos p h
  field_simp
  unfold Source.mass
  grind

def trVar (p : Parameters) (L c : ℝ) := Source.variance p (c-L/2) (c+L/2)

theorem translation_deriv (hp : p.σ=5) (hl : 0 < L) (c : ℝ) :
    HasDerivAt (trVar p L)
      (-third p (c-L/2) (c+L/2)/(25*Source.mass p (c-L/2) (c+L/2))) c := by
  have he := deriv_variance hp ((hasDerivAt_id' c).sub_const (L/2))
    ((hasDerivAt_id' c).add_const (L/2)) (by linarith)
  rw [change_eq hp (by linarith)] at he
  exact he

theorem translation_lip (hp : p.σ=5) (hl : 0 < L) (c : ℝ) : |deriv (trVar p L) c| ≤ L^3/300 := by
  have h : c-L/2 < c+L/2 := by linarith
  have hv := normal_variance hp h
  rw [← scatter_density hp h] at hv
  have hm := Source.pos p h
  rw [(translation_deriv hp hl c).deriv,abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num) hm),
    div_le_iff₀ (mul_pos (by norm_num) hm)]
  refine (skew_bound hp h).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv (mul_pos hl hm).le]

theorem translate_down (hp : p.σ=5) (hl : 0 < L) : AntitoneOn (trVar p L) (Ici 0) := by
  have hd : Differentiable ℝ (trVar p L) := fun _ => (translation_deriv hp hl _).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
  intro x hx
  have hx' : x ∈ Ici (0:ℝ) := interior_subset hx
  have h : x-L/2 < x+L/2 := by linarith
  rw [(translation_deriv hp hl x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (third_sign hp h (by linarith only [show 0 ≤ x from hx'])))
    (mul_nonneg (by norm_num) (Source.pos p h).le)

theorem mirror_variance (hp : p.σ=5) (h : a < b) :
    Source.variance p (-b) (-a)=Source.variance p a b := by
  have hm := reverse_int hp h (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hm
  rw [variance_formula hp (neg_lt_neg h),variance_formula hp h,reverse_id hp h,neg_sq,
    ← Geo.span p (neg_le_neg h.le),← Geo.span p h.le,hm,dens_symmetric hp,dens_symmetric hp]
  ring

theorem translate_order (hp : p.σ=5) (hl : 0 < L) (hc : |c| ≤ |d|) :
    trVar p L d ≤ trVar p L c := by
  have he (x : ℝ) : trVar p L |x|=trVar p L x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,trVar,trVar,show -x-L/2= -(x+L/2) by ring,
      show -x+L/2= -(x-L/2) by ring,mirror_variance hp (by linarith)]
  rw [← he d,← he c]
  exact translate_down hp hl (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hc
end Wits.Gaussian.V14.Adjacent

end
end
-- V14RankPriceSpan.lean
section
/-! Scalar bounds for the tails, valid on a whole gap and source box. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 12700000
set_option Elab.async false
set_option autoImplicit false
variable {x y p q g G H d D b B j J : ℝ}

theorem price_bell (x : ℝ) : 0 ≤ bell x := by
  simpa only [translated_bell,sub_zero] using gaussianPDFReal_nonneg 0 1 x

theorem bell_transport (x y : ℝ) :
    bell x = Real.exp ((y^2-x^2)/2)*bell y := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm (Real.exp _),←Real.exp_add]
  ring_nf

theorem short_arc_decreasing (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y+2/y)*bell y ≤ (x+2/x)*bell x := by
  have h₀ : 0 < x := by linarith only [hx]
  have h₁ : 1 ≤ x+2/x := by linarith only [hx,show 0 ≤ 2/x by positivity]
  have h₂ : 2/y ≤ 2/x := div_le_div_of_nonneg_left (by norm_num) h₀ hxy
  have h₃ : y-x+1 ≤ Real.exp ((y^2-x^2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ y+x-2 by linarith only [hx,hxy])]
  rw [bell_transport x y,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (price_bell _)
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ x+2/x by positivity)
  linarith only [h₄,h₂,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxy)]

theorem long_arc_decreasing (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y^2+3)*bell y ≤ (x^2+3)*bell x := by
  rw [bell_transport x y,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (price_bell _)
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((y^2-x^2)/2))
    (show 0 ≤ x^2+3 by positivity)
  have h₂ := pow_le_pow_left₀ hx hxy 2
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x^2+1 by positivity)]

theorem contact_box (hg : 0 ≤ G) (hG : G ≤ H) (hd : 3.2 ≤ d) (hD : d ≤ D)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hB : b ≤ B) (hJ : j ≤ J) :
    contactLoss G b j D ≤ contactLoss H B J d := by
  have h₀ : 0 < D-0.26 := by linarith only [hd,hD]
  have h₁ := short_arc_decreasing (show 1 ≤ d-0.26 by linarith only [hd]) (sub_le_sub_right hD 0.26)
  have h₂ : (G+1)*(b+j)/0.08 ≤ (H+1)*(B+J)/0.08 := by gcongr <;> linarith only [hg,hG]
  have h₃ : 0 ≤ (G+1)*(b+j)/0.08 := by positivity
  rw [contactLoss,contactLoss,mul_assoc (_/0.08),mul_assoc (_/0.08)]
  exact mul_le_mul h₂ h₁ (mul_nonneg (by positivity) (price_bell _)) (h₃.trans h₂)

theorem charge_box (hg : 4.2 ≤ g) (hG : G ∈ Icc g H)
    (hb : 0 ≤ b) (hj : 0 ≤ j) :
    chargePrice G b j ≤ contactLoss H b j (g-1) := by
  have h₁ := contact_box (show 0 ≤ G by linarith only [hG.1,hg]) hG.2
    (show 3.2 ≤ g-1 by linarith only [hg]) (sub_le_sub_right hG.1 1) hb hj le_rfl le_rfl
  rw [contactLoss,show G-1-0.26=G-1.26 by ring] at h₁
  exact h₁

theorem exterior_box (hd : 8.4 ≤ d) (hD : d ≤ D) (hp : p ≤ q) :
    exteriorLoss p D ≤ exteriorLoss q d := by
  refine le_trans ?_ (exterior_weaker hp d)
  rw [exteriorLoss,exteriorLoss,mul_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (long_arc_decreasing (by linarith only [hd]) (sub_le_sub_right hD _)) (by norm_num))
    (Geo.tpos _ _).le

def outsideBox (b g H : ℝ) :=
  b*(H+1)*1.451/0.08*capKernel (g-Adjacent.margin g)

theorem outside_box (hb : 0 ≤ b) (hg : 4.2 ≤ g) (hG : G ∈ Icc g H) :
    outsidePrice b G ≤ outsideBox b g H := by
  have hl : 0.5 ≤ g-Adjacent.margin g := by linarith only [margin_one hg,hg]
  have h₁ : Adjacent.margin G ≤ Adjacent.margin g := by
    unfold Adjacent.margin
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
      (by linarith only [hg]) (sub_le_sub_right hG.1 1.4))
  have hp : 0 ≤ G := by linarith only [hg,hG.1]
  have hh := hp.trans hG.2
  rw [outsidePrice,mul_assoc (_/0.08),←capKernel,outsideBox]
  have hv : 0 ≤ capKernel (G-Adjacent.margin G) := by
    unfold capKernel
    exact mul_nonneg (price_bell _) (by positivity)
  refine mul_le_mul ?_ (cap_less hl (sub_le_sub hG.1 h₁)) hv (by positivity)
  gcongr
  exact hG.2

theorem separation_le {a c : ℝ} (hg : g ≤ G) (ha : a ≤ c) :
    separation g a ≤ separation G c := by
  unfold separation
  exact max_le_max le_rfl (sub_le_sub
    (add_le_add hg (max_le_max le_rfl (sub_le_sub ha le_rfl))) le_rfl)

theorem jump_le (hp : p ≤ q) (hg : g ≤ G) : baseJump p g ≤ baseJump q G := by
  unfold baseJump
  refine max_le_max ?_ (sub_le_sub hg ?_)
  all_goals split_ifs <;> linarith

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFrame.lean
section
/-! Corner pressures with separate predecessor and successor distances.
All of the bounds below use closed boxes, including at a source boundary. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 14500000
set_option Elab.async false
set_option autoImplicit false

structure ForceFrame where
  l : ℝ
  h : ℝ
  g : ℝ
  H : ℝ
  L : ℝ
  U : ℝ
  R : ℝ
  S : ℝ
  K : ℝ
  leftGap : ℝ
  rightGap : ℝ
  b : ℝ
  B : ℝ
  j : ℝ
  J : ℝ

def ForceFrame.valid (s : ForceFrame) :=
  4.2 ≤ s.g ∧ 0 ≤ s.L ∧ 0 ≤ s.R ∧ 0 < s.b ∧ 0 < s.j ∧ s.B ≤ 7*10^6 ∧ s.J ≤ 1 ∧
  s.b ≤ priorRatio (s.l-s.L) s.l ∧ blockPrior s.l s.h s.g s.H s.U ≤ s.B ∧
  s.j ≤ 1-ratioQ s.l (s.l+s.R) ∧ 1-ratioQ s.h (s.h+s.S) ≤ s.J

def ForceFrame.hit (s : ForceFrame) (m a p q G u v : ℝ) :=
  p ∈ Icc s.l s.h ∧ G ∈ Icc s.g s.H ∧
  p-a ∈ Icc s.L s.U ∧ q-p ∈ Icc s.R s.S ∧ a-m ≤ s.K ∧
  s.leftGap ≤ u ∧ s.rightGap ≤ v

def ForceFrame.external (s : ForceFrame) :=
  let D := separation s.g s.leftGap
  let E := separation s.g s.rightGap
  omittedMass (priorRatio (s.h-s.L-s.K) (s.h-s.L)*(1+s.B)) D +
  omittedMass (1/Q₀ s.h) (D+4.2) +
  omittedMass (s.B*ratioQ s.l (s.l+s.R)) E

def ForceFrame.added (s : ForceFrame) :=
  contactLoss s.H s.B s.J (s.g-1) + s.external + 10^(-11:ℤ)

def ForceFrame.deducted (s : ForceFrame) :=
  let D := min (separation s.g s.leftGap) (separation s.g s.rightGap)
  contactLoss s.H s.B s.J (baseJump s.l s.g) +
  exteriorLoss s.h D + outsideBox s.j s.g s.H + outsideBox s.b s.g s.H + 10^(-11:ℤ)

variable {s : ForceFrame} {T : ℝ → ℝ} {m a p q G u v : ℝ}

theorem ForceFrame.costs (hs : s.valid) (hx : s.hit m a p q G u v)
    (hB : priorRatio a p ≤ 7*10^6)
    (ht : priorRatio a p < traceCap (observationMin p G) G) :
    priorRatio a p ∈ Icc s.b s.B ∧ 1-ratioQ p q ∈ Icc s.j s.J := by
  obtain ⟨h₁,h₂,h₃,_,_,_,_,h₄,h₅,h₆,h₇⟩ := hs
  obtain ⟨hp,hG,hL,hR,_⟩ := hx
  have hb := traced_box hp hG h₁ hL h₂ hB ht
  have hj := next_box hp hR h₃
  exact ⟨⟨h₄.trans hb.1,hb.2.trans h₅⟩,h₆.trans (sub_le_sub_left hj.2 _),
    (sub_le_sub_left hj.1 _).trans h₇⟩

theorem ForceFrame.external_bound (hs : s.valid) (hx : s.hit m a p q G u v)
    (hma : m < a) (hb : 0 ≤ priorRatio a p) (hB : priorRatio a p ≤ s.B) :
    exteriorPrice m a p q G u v ≤ s.external := by
  obtain ⟨hp,hG,hL,hR,hK,hu,hv⟩ := hx
  have hh : a ≤ s.h-s.L := by linarith only [hp.2,hL.1]
  have hm := (prior_box ⟨le_refl a,hh⟩
    (show a-m ∈ Icc (0:ℝ) s.K from ⟨sub_nonneg.mpr hma.le,hK⟩) le_rfl).2
  have hm' : 0 ≤ priorRatio m a := div_nonneg
    (sub_nonneg.mpr (measureReal_mono (Ioi_subset_Ioi hma.le))) (Geo.tpos _ _).le
  have h₁ := mul_le_mul hm (add_le_add (le_refl (1:ℝ)) hB)
    (by positivity) (hm'.trans hm)
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (Geo.tpos classical s.h)
    (measureReal_mono (Ioi_subset_Ioi hp.2))
  have h₃ := mul_le_mul hB (next_box hp hR hs.2.2.1).2
    (show 0 ≤ ratioQ p q from div_nonneg (Geo.tpos _ _).le (Geo.tpos _ _).le) (hb.trans hB)
  have h₄ := separation_le hG.1 hu
  have h₅ := separation_le hG.1 hv
  have hd : 8.4 ≤ separation s.g s.leftGap := le_max_left _ _
  exact add_le_add (add_le_add (omitted_less hd h₄ h₁)
    (omitted_less (by linarith only [hd]) (add_le_add h₄ le_rfl) h₂))
    (omitted_less (le_max_left _ _) h₅ h₃)

theorem ForceFrame.corner_bounds (hs : s.valid) (hx : s.hit m a p q (μ T p q-μ T a p) u v)
    (hma : m < a) (hb : priorRatio a p ∈ Icc s.b s.B) (hj : 1-ratioQ p q ∈ Icc s.j s.J) :
    mesh T a p q s.b s.j-s.deducted ≤ basement T a p q u v s.b s.j ∧
    ceiling T m a p q u v s.B s.J ≤ mesh T a p q s.B s.J+s.added := by
  have ha := hs.2.2.2.1.le
  have hn := hs.2.2.2.2.1.le
  have h₁ := ha.trans hb.1
  have h₂ := hn.trans hj.1
  have h₃ := h₁.trans hb.2
  have h₄ := h₂.trans hj.2
  have he := ForceFrame.external_bound hs hx hma h₁ hb.2
  obtain ⟨hp,hG,_,_,_,hu,hv⟩ := hx
  have hd : 3.2 ≤ baseJump s.l s.g := le_max_of_le_left (by split <;> norm_num)
  have h₅ := contact_box (show 0 ≤ μ T p q-μ T a p by linarith only [hs.1,hG.1]) hG.2 hd
    (jump_le hp.1 hG.1) h₁ h₂ hb.2 hj.2
  have h₆ := exterior_box (le_min (le_max_left _ _) (le_max_left _ _))
    (min_le_min (separation_le hG.1 hu) (separation_le hG.1 hv)) hp.2
  have h₇ := outside_box ha hs.1 hG
  have h₈ := outside_box hn hs.1 hG
  have h₉ := charge_box hs.1 hG h₃ h₄
  dsimp only [basement,ceiling,ForceFrame.deducted,ForceFrame.added]
  constructor
  · dsimp only [separation] at h₆ ⊢
    linarith only [h₅,h₆,h₇,h₈]
  linarith only [h₉,he]

theorem ForceFrame.physical (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (Wits.Gaussian.R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : s.valid)
    (hx : s.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a)
      (Wits.Gaussian.V14.Inward.Reach.Joint.CutData.rightGap ht p q)) :
    averageForce classical T p ∈
      Icc (mesh T a p q s.b s.j-s.deducted) (mesh T a p q s.B s.J+s.added) := by
  have hb := (coefficient_range (pair ht (ho T ht).1 (hc _ ht) (he _ ht)
    hw ha hp hq hn hm).1 hw.2).2
  have h₁ := actual_trace ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  obtain ⟨h₂,h₃⟩ := ForceFrame.costs hs hx hb h₁
  obtain ⟨h₄,h₅⟩ := ForceFrame.corner_bounds hs hx (leftN_spec ht a).2.1 h₂ h₃
  obtain ⟨_,_,_,h₆,h₇,h₈,h₉,_⟩ := hs
  have h := physical_corners ht ho hc he hw ha hp hq hn hm h₆ h₇ h₈ h₉ h₂ h₃
  exact ⟨h₄.trans h.1,h.2.trans h₅⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankDistribution.lean
section
/-! Sharp real envelopes for the two input variances. The far endpoint
supplies the smaller variance and projection onto the source interval
supplies the larger one. Only the right-hand cell is reflected. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Outer.Debit Local.Low.Incoming
set_option maxRecDepth 38000
set_option maxHeartbeats 12500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {l h a p q L U x y : ℝ} {s : ForceFrame}

def spanVar (c w : ℝ) := Source.variance classical (c-w) c
def minVar (l h L : ℝ) := min (spanVar l L) (spanVar h L)
def maxVar (l h U : ℝ) := spanVar (max l (min h (U/2))) U

theorem span_shift (p L : ℝ) : spanVar p L = trVar classical L (p-L/2) := by
  rw [trVar,spanVar,show p-L/2-L/2=p-L by ring,show p-L/2+L/2=p by ring]

theorem farther_variance (hp : p ∈ Icc l h) (hL : 0 < L) : minVar l h L ≤ spanVar p L := by
  rw [minVar,span_shift,span_shift,span_shift]
  rcases le_total p (L/2) with hc|hc
  · have hv : |p-L/2| ≤ |l-L/2| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc),abs_of_nonpos (sub_nonpos.mpr (hp.1.trans hc))]
      linarith only [hp.1]
    exact (min_le_left _ _).trans (translate_order rfl hL hv)
  have hv : |p-L/2| ≤ |h-L/2| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc),abs_of_nonneg (sub_nonneg.mpr (hc.trans hp.2))]
    linarith only [hp.2]
  exact (min_le_right _ _).trans (translate_order rfl hL hv)

theorem nearer_variance (hp : p ∈ Icc l h) (hU : 0 < U) : spanVar p U ≤ maxVar l h U := by
  rw [maxVar,span_shift,span_shift]
  apply translate_order rfl hU
  rcases le_total h (U/2) with hc|hc
  · rw [min_eq_left hc,max_eq_right (hp.1.trans hp.2),abs_of_nonpos (sub_nonpos.mpr hc),
      abs_of_nonpos (sub_nonpos.mpr (hp.2.trans hc))]
    linarith only [hp.2]
  rw [min_eq_right hc]
  rcases le_total l (U/2) with hl|hl
  · rw [max_eq_right hl,sub_self,abs_zero]
    exact abs_nonneg _
  rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sub_nonneg.mpr (hl.trans hp.1))]
  linarith only [hp.1]

theorem source_variance_box (hp : p ∈ Icc l h) (hw : p-a ∈ Icc L U) (hl : 0 < L) :
    Source.variance classical a p ∈ Icc (minVar l h L) (maxVar l h U) := by
  have h₁ : a < p := by linarith only [hl,hw.1]
  have h₂ := (hl.trans_le hw.1).trans_le hw.2
  have h₃ := longer (p:=classical) rfl p
  have h₄ : spanVar p L ≤ Source.variance classical a p :=
    h₃ (mem_Iio.mpr h₁) (mem_Iio.mpr (sub_lt_self p hl)) (by linarith only [hw.1])
  have h₅ : Source.variance classical a p ≤ spanVar p U :=
    h₃ (mem_Iio.mpr (sub_lt_self p h₂)) (mem_Iio.mpr h₁) (by linarith only [hw.2])
  exact ⟨(farther_variance hp hl).trans h₄,h₅.trans (nearer_variance hp h₂)⟩

def minPacket (l h L : ℝ) := max 0 (0.021^2*minVar l h L)
def maxPacket (l h U : ℝ) := min 0.0102 (0.042^2*maxVar l h U)

theorem packet_variances (ht : T ∈ classical.canonical) (w : Window T a p)
    (hs : steeper T a p) (hw : Source.variance classical a p ∈ Icc (minVar l h L) (maxVar l h U)) :
    rawMoment (centered T a p) 2 ∈ Icc (minPacket l h L) (maxPacket l h U) := by
  have h₁ := independent_copy classical w.order w.branch hs
  have h₂ : rawMoment (centered T a p) 2 = Late.signalVar classical (pieceAt T p) a p :=
    center_integral ht a p (show Continuous (fun x : ℝ => x^2) by fun_prop)
  have h₃ := (w.narrow ht).variance
  refine ⟨max_le (raw_pos _) ?_,le_min h₃ ?_⟩
  · rw [h₂]
    exact (mul_le_mul_of_nonneg_left hw.1 (sq_nonneg _)).trans h₁.1
  rw [h₂]
  exact h₁.2.trans (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg _))

theorem turned_variances (ht : T ∈ classical.canonical) (w : Window T p q)
    (hs : steeper T p q) (hp : p ∈ Icc l h) (hw : q-p ∈ Icc L U) (hl : 0 < L) :
    rawMoment (Adjacent.turn (centered T p q) 0) 2 ∈ Icc
      (minPacket (-h) (-l) L) (maxPacket (-h) (-l) U) := by
  have hw' : -p- -q ∈ Icc L U := by rwa [show -p- -q=q-p by ring]
  have hv := source_variance_box ⟨neg_le_neg hp.2,neg_le_neg hp.1⟩ hw' hl
  rw [mirror_variance (p:=classical) rfl w.order] at hv
  have he : rawMoment (Adjacent.turn (centered T p q) 0) 2 = rawMoment (centered T p q) 2 := by
    rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
    simp only [zero_sub,neg_sq,rawMoment]
  rw [he]
  exact packet_variances ht w hs hv

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankStencil.lean
section
/-! From certified Hermite columns to a pressure interval for use in
the propagation. Both columns are independently valid over the whole
gap cell. The two mass corners may use different adjacent columns. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Local.Low.Incoming
set_option maxRecDepth 38000
set_option maxHeartbeats 13700000
set_option Elab.async false
set_option autoImplicit false

structure Stencil where
  t : ℝ
  c : Column
  d : Column

def Stencil.valid (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  0 < b ∧ 0 < j ∧ Real.log (b/j) ∈ Icc z.t (z.t+0.1) ∧
  ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ],
    Narrow ρ 0.0102 → Narrow ξ 0.0102 → ∀ G ∈ Icc s.g s.H,
      z.c.holds ρ ξ G z.t ∧ z.d.holds ρ ξ G (z.t+0.1)

def Stencil.floor (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  lowMesh z.c z.d (Real.log (b/j)) z.t b j
    (minPacket s.l s.h s.L) (maxPacket s.l s.h s.U)
    (minPacket (-s.h) (-s.l) s.R) (maxPacket (-s.h) (-s.l) s.S)

def Stencil.roof (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  highMesh z.c z.d (Real.log (b/j)) z.t b j
    (minPacket s.l s.h s.L) (maxPacket s.l s.h s.U)
    (minPacket (-s.h) (-s.l) s.R) (maxPacket (-s.h) (-s.l) s.S)

variable {T : ℝ → ℝ} {a p q b j : ℝ} {s : ForceFrame} {z u v : Stencil}

theorem stencil_mesh (ht : T ∈ classical.canonical)
    (w : Window T a p) (x : Window T p q)
    (hw : steeper T a p) (hx : steeper T p q)
    (hp : p ∈ Icc s.l s.h)
    (hG : μ T p q-μ T a p ∈ Icc s.g s.H)
    (hL : p-a ∈ Icc s.L s.U) (hR : q-p ∈ Icc s.R s.S)
    (hl : 0 < s.L) (hr : 0 < s.R)
    (hz : z.valid s b j) :
    mesh T a p q b j ∈ Icc (z.floor s b j) (z.roof s b j) := by
  letI := w.probability ht
  letI := x.probability ht
  have hμ := w.narrow ht
  have hν := narrow_turn_tight (x.narrow ht)
  have hμ' : Narrow (centered T a p) 0.011 := ⟨hμ.strip,hμ.zero,hμ.variance.trans (by norm_num)⟩
  have hν' := narrow_turn (x.narrow ht)
  have h₁ := packet_variances ht w hw (source_variance_box hp hL hl)
  have h₂ := turned_variances ht x hx hp hR hr
  obtain ⟨hb,hj,ht',hc⟩ := hz
  obtain ⟨h₃,h₄⟩ := hc _ _ hμ hν _ hG
  exact interpolated_force hμ' hν' hb hj ht' h₃ h₄ h₁ h₂

def ForceFrame.pressureLo (s : ForceFrame) (u : Stencil) := u.floor s s.b s.j-s.deducted
def ForceFrame.pressureHi (s : ForceFrame) (v : Stencil) := v.roof s s.B s.J+s.added

theorem stencil_force (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : s.valid) (hl : 0 < s.L) (hr : 0 < s.R)
    (hx : s.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a)
      (rightGap ht p q)) (hu : u.valid s s.b s.j) (hv : v.valid s s.B s.J) :
    averageForce classical T p ∈ Icc (s.pressureLo u) (s.pressureHi v) := by
  have h₀ := ForceFrame.physical ht ho hc he hw ha hp hq hn hm hs hx
  obtain ⟨w,x⟩ := pair ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have h₁ := all_slopes ht (ho _ ht).1 (hc _ ht) (he _ ht)
    hw.1 (hn.1.le.trans hw.2) ha hp hn
  have h₂ := all_slopes ht (ho _ ht).1 (hc _ ht) (he _ ht)
    (hw.1.trans hm.1.le) hw.2 hp hq hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh ht w x h₁ h₂ hc' hg hL hR hl hr hu).1
  have h₄ := (stencil_mesh ht w x h₁ h₂ hc' hg hL hR hl hr hv).2
  exact ⟨(sub_le_sub_right h₃ _).trans h₀.1,h₀.2.trans (add_le_add h₄ le_rfl)⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
end

/- Source module: E17ColReal_M -/
@[expose] public section

/-! ### E17ColReal -/
section
/-! E.17, force columns: bounds of one ordinate for all gaps of a block.
The third to fifth scaled moments of a packet are common to all ordinates, so every ordinate
contributes the same linear form `mix` of its four signed numerators plus a small error. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-! ### Weights -/
def W1 (a b : ℝ) := a^2*b/(a+b)^2
def W0 (a b : ℝ) := a*b^2/(a+b)^2
def E (x : ℝ) := exp (-x^2/2)
def front (t : ℝ) := bell 0*exp (-t/2)

theorem E_pos (x : ℝ) : 0 < E x := Real.exp_pos _
theorem bell_pos (x : ℝ) : 0 < bell x := gaussianPDFReal_pos _ _ _ one_ne_zero
theorem bell_E (x : ℝ) : bell x = bell 0*E x := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,E,mul_assoc,←Real.exp_add]
  congr 3
  ring
theorem front_pos (t : ℝ) : 0 < front t := mul_pos (bell_pos 0) (Real.exp_pos _)
theorem W1_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < W1 a b := by unfold W1;positivity
theorem W0_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < W0 a b := by unfold W0;positivity

theorem scale_split (z s t : ℝ) :
    centerScale z s t*centerMass z s t = front t*W1 (exp t*E z) (E s) ∧
    centerScale z s t*(1-centerMass z s t) = front t*W0 (exp t*E z) (E s) := by
  have hu := bell_pos 0
  have hz := E_pos z
  have hs := E_pos s
  have ht := Real.exp_pos (t/2)
  have h₁ : exp t = exp (t/2)^2 := by rw [sq,←Real.exp_add];congr 1;ring
  have h₂ : exp (-t/2) = (exp (t/2))⁻¹ := by rw [←Real.exp_neg];congr 1;ring
  unfold centerScale centerMass front W1 W0
  rw [bell_E z,bell_E s,h₁,h₂]
  constructor
  · field_simp
  field_simp
  ring

theorem scale_total (z s t : ℝ) :
    centerScale z s t = front t*(W1 (exp t*E z) (E s)+W0 (exp t*E z) (E s)) := by
  obtain ⟨h₁,h₂⟩ := scale_split z s t
  linarith only [h₁,h₂]

theorem ratio_abs {x y c : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (h₁ : y ≤ c*x)
    (h₂ : x ≤ c*y) : |y-x| ≤ (c-1)*x := by
  have h₃ : 0 ≤ c*(y-(2-c)*x) := by
    have := mul_nonneg (sq_nonneg (c-1)) hx.le
    linarith only [this,h₂]
  have h₄ : 0 ≤ y-(2-c)*x := nonneg_of_mul_nonneg_right h₃ (by linarith)
  exact abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₁]⟩

theorem weight_move {a q κ c : ℝ} (ha : 0 < a) (hq : 0 < q) (hκ : 0 < κ) (hc : 1 ≤ c)
    (h₁ : κ ≤ c) (h₂ : 1 ≤ c*κ) :
    |W1 a (κ*q)-W1 a q| ≤ (c-1)*W1 a q ∧ |W0 a (κ*q)-W0 a q| ≤ (c^2-1)*W0 a q := by
  have hb : 0 < κ*q := mul_pos hκ hq
  have hp : 0 < a+q := by positivity
  have hp' : 0 < a+κ*q := by positivity
  have haq := mul_pos ha hq
  have hc0 : 0 ≤ c-1 := sub_nonneg.mpr hc
  have hk0 : 0 ≤ c-κ := sub_nonneg.mpr h₁
  have hk1 : 0 ≤ c*κ-1 := sub_nonneg.mpr h₂
  constructor
  · refine ratio_abs hc (W1_pos ha hq) ?_ ?_
    · unfold W1
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have h : 0 ≤ a^2*q*(a^2*(c-κ)+2*(a*q)*κ*(c-1)+q^2*κ*(c*κ-1)) := by positivity
      linarith only [h]
    unfold W1
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ a^2*q*(a^2*(c*κ-1)+2*(a*q)*κ*(c-1)+κ*q^2*(c-κ)) := by positivity
    linarith only [h]
  have hc2 : 1 ≤ c^2 := one_le_pow₀ hc
  have h₃ : κ*(a+q) ≤ c*(a+κ*q) := by
    have h : 0 ≤ a*(c-κ)+q*κ*(c-1) := by positivity
    linarith only [h]
  have h₄ : a+κ*q ≤ c*(κ*(a+q)) := by
    have h : 0 ≤ a*(c*κ-1)+q*κ*(c-1) := by positivity
    linarith only [h]
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  have h₆ := pow_le_pow_left₀ (by positivity) h₄ 2
  refine ratio_abs hc2 (W0_pos ha hq) ?_ ?_
  · unfold W0
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ a*q^2 by positivity)
    linarith only [h]
  unfold W0
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ a*q^2 by positivity)
  linarith only [h]

theorem weights {r s s₀ L e₁ e₀ a : ℝ} (ha : 0 < a) (h : |s-s₀| ≤ r)
    (hL : r*(|s₀|+r/2) ≤ L) (hl : 2*L ≤ 1) (h₁ : L+L^2 ≤ e₁) (h₀ : 2*L+(2*L)^2 ≤ e₀) :
    |W1 a (E s)-W1 a (E s₀)| ≤ e₁*W1 a (E s₀) ∧ |W0 a (E s)-W0 a (E s₀)| ≤ e₀*W0 a (E s₀) := by
  have hr := (abs_nonneg _).trans h
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have he : E s = exp ((s₀^2-s^2)/2)*E s₀ := by
    unfold E
    rw [←Real.exp_add]
    congr 1
    ring
  have hd : |(s₀^2-s^2)/2| ≤ L := by
    refine le_trans ?_ hL
    have h₃ : (s₀^2-s^2)/2 = -((s-s₀)*(s₀+(s-s₀)/2)) := by ring
    rw [h₃,abs_neg,abs_mul]
    refine mul_le_mul h ((abs_add_le _ _).trans ?_) (abs_nonneg _) hr
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hw := weight_move (c:=exp L) ha (E_pos s₀) (Real.exp_pos ((s₀^2-s^2)/2))
    (Real.one_le_exp hL0) (Real.exp_le_exp.mpr hd₂)
    (by rw [←Real.exp_add];exact Real.one_le_exp (by linarith only [hd₁]))
  rw [←he] at hw
  have hb₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=L)
    (by rw [abs_of_nonneg hL0];linarith only [hl,hL0]))).2
  have hb₀ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=2*L)
    (by rw [abs_of_nonneg (by linarith only [hL0])];exact hl))).2
  have hsq : exp L^2 = exp (2*L) := by rw [sq,←Real.exp_add];congr 1;ring
  rw [hsq] at hw
  exact ⟨hw.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₁,h₁]) (W1_pos ha (E_pos _)).le),
    hw.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₀,h₀]) (W0_pos ha (E_pos _)).le)⟩

/-! ### Hermite polynomials on a ball -/
def rad (r s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r*((n:ℝ)+1)*(|hermite n s|+rad r s n)

theorem rad_succ (r s : ℝ) (n : ℕ) : rad r s (n+1) = r*((n:ℝ)+1)*(|hermite n s|+rad r s n) := rfl

theorem rad_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (n : ℕ) : 0 ≤ rad r s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => unfold rad;positivity

theorem hermite_ball {r s₀ : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∀ s, |s-s₀| ≤ r → |hermite n s-hermite n s₀| ≤ rad r s₀ n := by
  induction n with
  | zero => intro s _;simp [hermite,rad]
  | succ n ih =>
    intro s hs
    have hm : ∀ x, x ∈ Icc (s₀-r) (s₀+r) → |x-s₀| ≤ r := fun x hx =>
      abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hd : ∀ x ∈ Icc (s₀-r) (s₀+r),
        HasDerivWithinAt (hermite (n+1)) (((n:ℝ)+1)*hermite n x) (Icc (s₀-r) (s₀+r)) x :=
      fun x _ => (hermite_deriv n x).2.hasDerivWithinAt
    have hb : ∀ x ∈ Icc (s₀-r) (s₀+r),
        ‖((n:ℝ)+1)*hermite n x‖ ≤ ((n:ℝ)+1)*(|hermite n s₀|+rad r s₀ n) := by
      intro x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := ih x (hm x hx)
      have h' := abs_sub_abs_le_abs_sub (hermite n x) (hermite n s₀)
      linarith only [h,h']
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have h := (convex_Icc (s₀-r) (s₀+r)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (x:=s₀) (y:=s) ⟨by linarith only [hr],by linarith only [hr]⟩
      ⟨by linarith only [h₁],by linarith only [h₂]⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ ((n:ℝ)+1)*(|hermite n s₀|+rad r s₀ n) from
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (rad_nonneg hr _ _)))
    rw [rad_succ]
    linarith only [h']

/-! ### The common linear form of the moments -/
def mix (u v w : ℝ) (L : ℕ → ℝ) := L 0/2+u*L 1/6+v*L 2/24+w*L 3/120
def wt (L : ℕ → ℝ) := L 0/2+L 1/12+L 2/96+L 3/960

theorem mix_abs {u v w : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/4) (hw : |w| ≤ 1/8) (L : ℕ → ℝ) :
    |mix u v w L| ≤ wt (fun i => |L i|) := by
  have h₁ := mul_le_mul_of_nonneg_right hu (abs_nonneg (L 1))
  have h₂ := mul_le_mul_of_nonneg_right hv (abs_nonneg (L 2))
  have h₃ := mul_le_mul_of_nonneg_right hw (abs_nonneg (L 3))
  rw [←abs_mul] at h₁ h₂ h₃
  have a₀ := abs_le.mp (le_refl |L 0|)
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  unfold mix wt
  exact abs_le.mpr ⟨by linarith only [a₀.1,a₁.1,a₂.1,a₃.1],by linarith only [a₀.2,a₁.2,a₂.2,a₃.2]⟩

theorem mix_sub (u v w : ℝ) (L K : ℕ → ℝ) :
    mix u v w (fun i => L i-K i) = mix u v w L-mix u v w K := by unfold mix;ring
theorem mix_smul (u v w c : ℝ) (L : ℕ → ℝ) :
    mix u v w (fun i => c*L i) = c*mix u v w L := by unfold mix;ring
theorem mix_add (u v w : ℝ) (L K : ℕ → ℝ) :
    mix u v w (fun i => L i+K i) = mix u v w L+mix u v w K := by unfold mix;ring
theorem wt_mono {L K : ℕ → ℝ} (h : ∀ i < 4, L i ≤ K i) : wt L ≤ wt K := by
  have h₀ := h 0 (by norm_num)
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  unfold wt
  linarith only [h₀,h₁,h₂,h₃]

/-- Moments of a packet as they occur in `mix`. -/
structure Mom (u v w : ℝ) : Prop where
  third : |u| ≤ 1/2
  fourth : |v| ≤ 1/4
  pos : 0 ≤ v
  fifth : |w| ≤ 1/8

theorem moments {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (h : Narrow ν V) :
    Mom (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) := by
  obtain ⟨h₁,h₂,h₃⟩ := moment_box h
  refine ⟨h₁.trans (by norm_num),?_,h₂.1,h₃.trans (by norm_num)⟩
  rw [abs_of_nonneg h₂.1]
  exact h₂.2.trans (by norm_num)

theorem coeffMean_mix (ν : Measure ℝ) (n : ℕ) (z : ℝ) :
    coeffMean ν n z = mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5)
      (fun i => hermite (n+2+i) z) := rfl

/-- The four numerators; `β = 1` belongs to the weight that carries the mass. -/
def num (x y β : ℝ) (i : ℕ) :=
  hermite (i+3) x*(y^2-1)+hermite (i+4) x*y-β*(Adjacent.poly x y*hermite (i+2) x)

theorem lead_split {ν : Measure ℝ} {x y β e₀ e₁ e₂ : ℝ} (hβ : 0 ≤ β)
    (h₀ : |momentCoef ν 0 x-coeffMean ν 0 x| ≤ e₀) (h₁ : |momentCoef ν 1 x-coeffMean ν 1 x| ≤ e₁)
    (h₂ : |momentCoef ν 2 x-coeffMean ν 2 x| ≤ e₂) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x y β)| ≤
      e₁*|y^2-1|+e₂*|y|+β*(e₀*|Adjacent.poly x y|) := by
  have he : leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x y β) =
      (momentCoef ν 1 x-coeffMean ν 1 x)*(y^2-1)+(momentCoef ν 2 x-coeffMean ν 2 x)*y+
        -(β*(Adjacent.poly x y*(momentCoef ν 0 x-coeffMean ν 0 x))) := by
    unfold leading coeffMean mix num
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hβ,mul_comm e₀]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) hβ

/-- One weight part divided by the normalizer. -/
theorem part {N ν ρ x c ε θ L L₀ d : ℝ} (hn : 0 < N) (hν : 0 ≤ ν) (hN : |1/N-ν| ≤ ρ) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hx : |x-c| ≤ ε*c) (hθ : ρ+ε*(ν+ρ) ≤ θ) (hL : |L-L₀| ≤ d) :
    |x/N*L-c*(ν*L₀)| ≤ c*(θ*|L₀|+(ν+θ)*d) ∧ |x/N| ≤ c*(ν+θ) := by
  have h₁ : 1/N ≤ ν+ρ := by linarith only [(abs_le.mp hN).2]
  have h₂ : 0 < 1/N := by positivity
  have h₃ : |x/N-c*ν| ≤ c*θ := by
    have he : x/N-c*ν = (x-c)*(1/N)+c*(1/N-ν) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos h₂,abs_of_nonneg hc]
    have h₄ := mul_le_mul hx h₁ h₂.le (mul_nonneg hε hc)
    have h₅ := mul_le_mul_of_nonneg_left hN hc
    have h₆ := mul_le_mul_of_nonneg_left hθ hc
    linarith only [h₄,h₅,h₆]
  have h₄ : |x/N| ≤ c*(ν+θ) := by
    have h := abs_sub_abs_le_abs_sub (x/N) (c*ν)
    rw [abs_of_nonneg (mul_nonneg hc hν)] at h
    linarith only [h,h₃]
  refine ⟨?_,h₄⟩
  have he : x/N*L-c*(ν*L₀) = (x/N-c*ν)*L₀+x/N*(L-L₀) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg L₀)
  have h₆ := mul_le_mul h₄ hL (abs_nonneg _) ((abs_nonneg _).trans h₄)
  linarith only [h₅,h₆]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/-! ### E17LightForce -/
section
/-! E.17, light route: the integer bound of the average force over one box, and its soundness
against `ForceFrame.physical` (through `stencil_force`). The masses of the frame are
`s*exp(θ/2)` and `s*exp(-θ/2)` with `θ` on the grid, so no logarithm or root is evaluated. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G : Book} {T : ℝ → ℝ} {a p q : ℝ} {t : Tabs} {r x y : ℝ}

/-! ### Scalar terms -/
def sep (g a : ℤ) : ℤ := max 17616076800 (g+max 8808038400 (a-1048576000)-1048576000)
def jump (l g : ℤ) : ℤ :=
  max (if 32505856000 ≤ l then 9646899200 else 8808038400) (g-if 13526630400 ≤ l then 1279262720 else 2097152000)
def contactUp (t : Tabs) (H bj d : ℤ) : ℤ :=
  cup ((H+2097152000)*bj*25*t.kap (ix (d-545259520))) (2*2097152000*2^80)
def extUp (t : Tabs) (E D : ℤ) : ℤ := cup (E*t.ext (ix D)) (2^80)
def farUp (t : Tabs) (q D : ℤ) : ℤ := cup (q*t.far (ix D)) (2^80)
def outUp (t : Tabs) (H bj g : ℤ) : ℤ := cup (bj*(H+2097152000)*1451*t.cap (ix g)) (80*2097152000*2^80)

theorem sep_ok (g a : ℤ) : rd (sep g a) = separation (rd g) (rd a) := by
  unfold sep separation
  rw [rd_max,rd_sub,rd_add,rd_max,rd_sub]
  norm_num [rd]
theorem jump_ok (l g : ℤ) : rd (jump l g) = baseJump (rd l) (rd g) := by
  have h₁ : (15.5 ≤ rd l) ↔ 32505856000 ≤ l := by
    rw [←rd_le_iff];norm_num [rd]
  have h₂ : (6.45 ≤ rd l) ↔ 13526630400 ≤ l := by
    rw [←rd_le_iff];norm_num [rd]
  unfold jump baseJump
  rw [rd_max,rd_sub]
  simp only [h₁,h₂]
  congr 1
  · split_ifs <;> norm_num [rd]
  congr 1
  split_ifs <;> norm_num [rd]

theorem bell_nn (x : ℝ) : 0 ≤ bell x := price_bell x

theorem contact_ok (h : t.OK) {H bj d : ℤ} {B J : ℝ} (hH : 0 ≤ rd H) (hB : 0 ≤ B+J)
    (hbj : B+J ≤ rd bj) (hd : 3.2 ≤ rd d) : contactLoss (rd H) B J (rd d) ≤ rd (contactUp t H bj d) := by
  have h₁ := h.kap (ix (d-545259520)) (rd d-0.26) (by linarith only [hd]) (by
    have := ix_le (d-545259520)
    rw [rd_sub] at this
    norm_num [rd] at this ⊢
    linarith only [this])
  have hx : 0 < rd d-0.26 := by linarith only [hd]
  have h₀ : 0 ≤ ((rd d-0.26)+2/(rd d-0.26))*bell (rd d-0.26) := mul_nonneg (by positivity) (bell_nn _)
  have h₂ : (rd H+1)*(B+J)/0.08 ≤ (rd H+1)*rd bj/0.08 := by gcongr
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [contactLoss,mul_assoc (_/0.08)]
  refine (mul_le_mul h₂ h₁ h₀ ((by positivity : 0 ≤ (rd H+1)*(B+J)/0.08).trans h₂)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem ext_ok (h : t.OK) {E D : ℤ} {P : ℝ} (hE : 1/Q₀ P ≤ rd E) (hD : 8.4 ≤ rd D) :
    exteriorLoss P (rd D) ≤ rd (extUp t E D) := by
  have h₁ := h.ext (ix D) (rd D) hD (ix_le D)
  have hq : 0 < Q₀ P := Geo.tpos _ _
  have h₀ : 0 ≤ 25*((rd D-0.131)^2+3)*bell (rd D-0.131) := mul_nonneg (by positivity) (bell_nn _)
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [exteriorLoss,div_eq_mul_one_div]
  refine (mul_le_mul h₁ hE (by positivity) (h₀.trans h₁)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem far_ok (h : t.OK) {q D : ℤ} {R : ℝ} (hq : Real.sqrt R ≤ rd q) (hD : 8.4 ≤ rd D) :
    omittedMass R (rd D) ≤ rd (farUp t q D) := by
  have h₁ := h.far (ix D) (rd D) hD (ix_le D)
  have hp : 0 ≤ 8.84*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1) := by
    have : 0 ≤ rd D := by linarith only [hD]
    unfold farPolynomial
    positivity
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [omittedMass,show 8.84*Real.sqrt R*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1) =
    Real.sqrt R*(8.84*Real.exp (-(rd D)^2/8)*farPolynomial (rd D+1)) by ring]
  refine (mul_le_mul hq h₁ hp ((Real.sqrt_nonneg _).trans hq)).trans (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

theorem out_ok (h : t.OK) {H bj g : ℤ} {b j : ℝ} (hH : 0 ≤ rd H) (hb : 0 ≤ b+j)
    (hbj : b+j ≤ rd bj) (hg : 4.2 ≤ rd g) :
    outsideBox j (rd g) (rd H)+outsideBox b (rd g) (rd H) ≤ rd (outUp t H bj g) := by
  have h₁ := h.cap (ix g) (rd g) hg (ix_le g)
  have h₀ : 0 ≤ capKernel (rd g-Adjacent.margin (rd g)) := by
    unfold capKernel
    exact mul_nonneg (bell_nn _) (by positivity)
  have h₂ : (b+j)*(rd H+1)*1.451/0.08 ≤ rd bj*(rd H+1)*1.451/0.08 := by gcongr
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [outsideBox,outsideBox,←add_mul,show j*(rd H+1)*1.451/0.08+b*(rd H+1)*1.451/0.08 =
    (b+j)*(rd H+1)*1.451/0.08 by ring]
  refine (mul_le_mul h₂ h₁ h₀ ((by positivity : 0 ≤ (b+j)*(rd H+1)*1.451/0.08).trans h₂)).trans
    (le_of_eq ?_)
  unfold rd tiny
  push_cast
  ring

/-! ### The mesh sum -/
def IC.floor (c : IC) (v w : IS) : ℤ :=
  c.low+min (dn v.lo c.lowL) (dn v.hi c.lowL)+min (dn w.lo c.lowR) (dn w.hi c.lowR)-cup (4*c.cost) 10000
def IC.roof (c : IC) (v w : IS) : ℤ :=
  c.high+max (up v.lo c.highL) (up v.hi c.highL)+max (up w.lo c.highR) (up w.hi c.highR)+cup (4*c.cost) 10000

theorem low_part {v : IS} {z : ℤ} {V : ℝ} (h : v.re.has V) :
    rd (min (dn v.lo z) (dn v.hi z)) ≤ V*rd z := by
  rw [rd_min]
  have h₁ := rd_dn v.lo z
  have h₂ := rd_dn v.hi z
  rcases le_total 0 (rd z) with hz|hz
  · exact (min_le_left _ _).trans (h₁.trans (mul_le_mul_of_nonneg_right h.1 hz))
  exact (min_le_right _ _).trans (h₂.trans (mul_le_mul_of_nonpos_right h.2 hz))
theorem high_part {v : IS} {z : ℤ} {V : ℝ} (h : v.re.has V) :
    V*rd z ≤ rd (max (up v.lo z) (up v.hi z)) := by
  rw [rd_max]
  have h₁ := rd_up v.lo z
  have h₂ := rd_up v.hi z
  rcases le_total 0 (rd z) with hz|hz
  · exact (mul_le_mul_of_nonneg_right h.2 hz).trans (h₂.trans (le_max_right _ _))
  exact (mul_le_mul_of_nonpos_right h.1 hz).trans (h₁.trans (le_max_left _ _))

theorem IC.floor_ok (c : IC) {v w : IS} {vl vh wl wh : ℝ} (h₁ : v.re.has vl) (h₂ : v.re.has vh)
    (h₃ : w.re.has wl) (h₄ : w.re.has wh) : rd (c.floor v w) ≤ c.re.floor vl vh wl wh := by
  have hc := rd_cup (n:=4*c.cost) (d:=10000) (by norm_num)
  have hv := le_min (low_part (z:=c.lowL) h₁) (low_part (z:=c.lowL) h₂)
  have hw := le_min (low_part (z:=c.lowR) h₃) (low_part (z:=c.lowR) h₄)
  have he : ((4*c.cost:ℤ):ℝ)/((10000:ℤ)*2097152000) = 0.0004*rd c.cost := by
    unfold rd;push_cast;ring
  rw [he] at hc
  unfold IC.floor Column.floor
  rw [rd_sub,rd_add,rd_add]
  exact sub_le_sub (add_le_add (add_le_add le_rfl hv) hw) hc
theorem IC.roof_ok (c : IC) {v w : IS} {vl vh wl wh : ℝ} (h₁ : v.re.has vl) (h₂ : v.re.has vh)
    (h₃ : w.re.has wl) (h₄ : w.re.has wh) : c.re.roof vl vh wl wh ≤ rd (c.roof v w) := by
  have hc := rd_cup (n:=4*c.cost) (d:=10000) (by norm_num)
  have hv := max_le (high_part (z:=c.highL) h₁) (high_part (z:=c.highL) h₂)
  have hw := max_le (high_part (z:=c.highR) h₃) (high_part (z:=c.highR) h₄)
  have he : ((4*c.cost:ℤ):ℝ)/((10000:ℤ)*2097152000) = 0.0004*rd c.cost := by
    unfold rd;push_cast;ring
  rw [he] at hc
  unfold IC.roof Column.roof
  rw [rd_add,rd_add,rd_add]
  exact add_le_add (add_le_add (add_le_add le_rfl hv) hw) hc

def mix (w : ℕ) (f g : ℤ) : ℤ := (512-(w:ℤ))*f+w*g
def meshLo (s : ℤ) (w : ℕ) (f g : ℤ) : ℤ := (s*mix w f g)/(2048*2097152000)
def meshHi (s : ℤ) (w : ℕ) (f g : ℤ) : ℤ := cup (s*mix w f g) (2048*2097152000)

/-- The masses of a frame on the grid of log ratios. -/
def big (s : ℤ) (n w : ℕ) : ℝ := rd s*Real.exp (th n w/2)
def small (s : ℤ) (n w : ℕ) : ℝ := rd s*Real.exp (-(th n w/2))

theorem mass_root {s : ℤ} {n w : ℕ} (hs : 0 < s) : Real.sqrt (big s n w*small s n w) = rd s := by
  rw [big,small,show rd s*Real.exp (th n w/2)*(rd s*Real.exp (-(th n w/2))) =
    (Real.exp (th n w/2)*Real.exp (-(th n w/2)))*(rd s*rd s) by ring,←Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_mul]
  exact Real.sqrt_mul_self (rd_pos hs).le
theorem mass_log {s : ℤ} {n w : ℕ} (hs : 0 < s) : Real.log (big s n w/small s n w) = th n w := by
  rw [big,small,mul_div_mul_left _ _ (rd_pos hs).ne',←Real.exp_sub,Real.log_exp]
  ring
theorem th_mem {n w : ℕ} (hw : w ≤ 512) : th n w ∈ Icc (tn n) (tn n+0.1) := by
  have h : (w:ℝ) ≤ 512 := by exact_mod_cast hw
  unfold th
  constructor
  · linarith only [show (0:ℝ) ≤ (w:ℝ)/5120 by positivity]
  linarith only [h]
theorem tn_succ (n : ℕ) : tn (n+1) = tn n+0.1 := by unfold tn;push_cast;ring

theorem blend_int {s f g : ℤ} {w n : ℕ} : rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) (rd f) (rd g) =
    ((s*mix w f g:ℤ):ℝ)/((2048*2097152000:ℤ)*2097152000) := by
  unfold Local.Low.Incoming.blend th mix rd
  push_cast
  ring

theorem mesh_lo {s f g : ℤ} {w n : ℕ} {F H : ℝ} (hs : 0 < s) (hw : w ≤ 512)
    (hf : rd f ≤ F) (hg : rd g ≤ H) :
    rd (meshLo s w f g) ≤ rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) F H := by
  refine (rd_floor (by norm_num)).trans ?_
  rw [←blend_int (n:=n)]
  have h := th_mem (n:=n) hw
  have h₀ : (0:ℝ) ≤ rd s/4 := by have := rd_pos hs;positivity
  refine mul_le_mul_of_nonneg_left ?_ h₀
  unfold Local.Low.Incoming.blend
  exact add_le_add (mul_le_mul_of_nonneg_left hf (by linarith only [h.2]))
    (mul_le_mul_of_nonneg_left hg (by linarith only [h.1]))
theorem mesh_hi {s f g : ℤ} {w n : ℕ} {F H : ℝ} (hs : 0 < s) (hw : w ≤ 512)
    (hf : F ≤ rd f) (hg : H ≤ rd g) :
    rd s/4*Local.Low.Incoming.blend (10*(th n w-tn n)) F H ≤ rd (meshHi s w f g) := by
  refine le_trans ?_ (rd_cup (by norm_num))
  rw [←blend_int (n:=n)]
  have h := th_mem (n:=n) hw
  have h₀ : (0:ℝ) ≤ rd s/4 := by have := rd_pos hs;positivity
  refine mul_le_mul_of_nonneg_left ?_ h₀
  unfold Local.Low.Incoming.blend
  exact add_le_add (mul_le_mul_of_nonneg_left hf (by linarith only [h.2]))
    (mul_le_mul_of_nonneg_left hg (by linarith only [h.1]))

/-! ### One source interval -/
structure Ctx where
  c : IS
  l : IS
  r : IS
  K : ℤ
  gl : ℤ
  gr : ℤ
  piece : IS
  tau : IS
  L₀ : ℤ
  U₀ : ℤ
  R₀ : ℤ
  S₀ : ℤ
  Bm : ℤ
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  E : ℤ
  va : IS
  vb : IS

/-- The numbers of a source interval that do not depend on the box. -/
structure Ctx.Num (k : Ctx) : Prop where
  far : ∀ L, rd k.L₀ ≤ L →
    Real.sqrt (priorRatio (rd k.c.hi-L-rd k.K) (rd k.c.hi-L)*(1+rd k.Bm)) ≤ rd k.q₁
  top : Real.sqrt (1/Q₀ (rd k.c.hi)) ≤ rd k.q₂
  next : ∀ R, rd k.R₀ ≤ R → Real.sqrt (rd k.Bm*ratioQ (rd k.c.lo) (rd k.c.lo+R)) ≤ rd k.q₃
  E : 1/Q₀ (rd k.c.hi) ≤ rd k.E
  left : ∀ L U, rd k.L₀ ≤ L → U ≤ rd k.U₀ → 0 < L → L ≤ U →
    k.va.re.has (minPacket (rd k.c.lo) (rd k.c.hi) L) ∧ k.va.re.has (maxPacket (rd k.c.lo) (rd k.c.hi) U)
  right : ∀ R S, rd k.R₀ ≤ R → S ≤ rd k.S₀ → 0 < R → R ≤ S →
    k.vb.re.has (minPacket (-rd k.c.hi) (-rd k.c.lo) R) ∧ k.vb.re.has (maxPacket (-rd k.c.hi) (-rd k.c.lo) S)

/-- Three consecutive jumps of a canonical optimum whose cuts all lie in the table `G`. -/
structure Spot (G : Book) (T : ℝ → ℝ) (a p q : ℝ) : Prop where
  ht : T ∈ classical.canonical
  hw : p ∈ Icc (0:ℝ) 34.5
  ha : a ∈ jumps T
  hp : p ∈ jumps T
  hq : q ∈ jumps T
  hn : MatrixProof.Next T a p
  hm : MatrixProof.Next T p q
  hG : Actual (hit G)

/-- What the table says about the neighbours of the cut `p`, for one source interval. -/
structure Known (s : Spot G T a p q) (k : Ctx) : Prop where
  pos : k.c.re.has p
  prev : k.l.re.has (stats T (leftN s.ht a) a p).dr
  next : k.r.re.has (stats T p q (rightN s.ht q)).dl
  width : a-leftN s.ht a ≤ rd k.K
  lgap : rd k.gl ≤ μ T a p-μ T (leftN s.ht a) a
  rgap : rd k.gr ≤ rightGap s.ht p q
  tau : k.tau.re.has (τ p)
  src : ∃ y, k.piece.re.has y ∧
    averageForce classical T p-(stats T a p q).dr+τ p = forwardQ (stats T a p q)*y

/-- Node, weight, scale, and the two table entries of one mesh bound. -/
structure Hint where
  n : ℕ
  w : ℕ
  s : ℤ
  e : ℕ
  d : ℕ

def Hint.fits (h : Hint) (t : Tabs) (g : IS) : Bool :=
  decide (0 < h.s ∧ h.n < 180 ∧ h.w ≤ 512 ∧ h.e < t.count ∧ h.d < t.count ∧
    (t.ent h.e).node = h.n ∧ (t.ent h.d).node = h.n+1) && (g.sub (t.ent h.e).gap && g.sub (t.ent h.d).gap)

def IB.sane (Z : IB) (k : Ctx) : Bool :=
  decide (8808038400 ≤ Z.gap.lo ∧ Z.gap.lo ≤ Z.gap.hi ∧ 0 < Z.left.lo ∧ Z.left.lo ≤ Z.left.hi ∧
    0 < Z.right.lo ∧ Z.right.lo ≤ Z.right.hi ∧ k.L₀ ≤ Z.left.lo ∧ Z.left.hi ≤ k.U₀ ∧
    k.R₀ ≤ Z.right.lo ∧ Z.right.hi ≤ k.S₀)

/-- The lower masses are below the true ones. -/
def lowTest (t : Tabs) (k : Ctx) (Z : IB) (h : Hint) : Bool :=
  let b := upx h.s (t.pu h.n h.w)
  let j := upx h.s (t.mu h.n h.w)
  decide ((b+2097152000)*t.qhi (kdn k.c.lo) ≤ t.qlo (kup (k.c.lo-Z.left.lo))*2097152000 ∧ j ≤ 2097152000 ∧
    t.qhi (kdn (k.c.lo+Z.right.lo))*2097152000 ≤ (2097152000-j)*t.qlo (kup k.c.lo))

/-- The upper masses are above the true ones. -/
def highTest (t : Tabs) (k : Ctx) (Z : IB) (h : Hint) : Bool :=
  let b := dnx h.s (t.pl h.n h.w)
  let j := dnx h.s (t.ml h.n h.w)
  let B := upx h.s (t.pu h.n h.w)
  let J := upx h.s (t.mu h.n h.w)
  decide (0 ≤ b ∧ t.qhi (kdn (k.c.hi-Z.left.hi))*2097152000 ≤ (b+2097152000)*t.qlo (kup k.c.hi) ∧
    (2097152000-j)*t.qhi (kdn k.c.hi) ≤ t.qlo (kup (k.c.hi+Z.right.hi))*2097152000 ∧
    B ≤ 14680064000000000 ∧ J ≤ 2097152000 ∧ B ≤ k.Bm)

def forceLo (t : Tabs) (k : Ctx) (Z : IB) (h h' : Hint) : ℤ :=
  meshLo h.s h.w ((t.ent h.e).col.floor k.va k.vb) ((t.ent h.d).col.floor k.va k.vb) -
  (contactUp t Z.gap.hi (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (jump k.c.lo Z.gap.lo) +
    extUp t k.E (min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) +
    outUp t Z.gap.hi (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) Z.gap.lo+1)

def forceHi (t : Tabs) (k : Ctx) (Z : IB) (h' : Hint) : ℤ :=
  meshHi h'.s h'.w ((t.ent h'.e).col.roof k.va k.vb) ((t.ent h'.d).col.roof k.va k.vb) +
  (contactUp t Z.gap.hi (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (Z.gap.lo-2097152000) +
    (farUp t k.q₁ (sep Z.gap.lo k.gl)+farUp t k.q₂ (sep Z.gap.lo k.gl+8808038400) +
      farUp t k.q₃ (sep Z.gap.lo k.gr))+1)

def frame (k : Ctx) (Z : IB) (h h' : Hint) : ForceFrame :=
  ⟨rd k.c.lo,rd k.c.hi,rd Z.gap.lo,rd Z.gap.hi,rd Z.left.lo,rd Z.left.hi,rd Z.right.lo,rd Z.right.hi,
    rd k.K,rd k.gl,rd k.gr,big h.s h.n h.w,big h'.s h'.n h'.w,small h.s h.n h.w,small h'.s h'.n h'.w⟩

/-- The sum over the scale `κ` of the survival table cancels in every mass test. -/
theorem prior_floor {κ Ql Qa : ℝ} {b qa ql : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : κ*Ql ≤ ql) (h₂ : (qa:ℝ) ≤ κ*Qa) (hb : 0 ≤ rd b)
    (h : (b+2097152000)*ql ≤ qa*2097152000) : rd b ≤ (Qa-Ql)/Ql := by
  have h' : ((b:ℝ)+2097152000)*ql ≤ qa*2097152000 := by exact_mod_cast h
  have h₃ : (rd b+1)*ql ≤ qa := by
    unfold rd
    rw [show ((b:ℝ)/2097152000+1)*ql=((b:ℝ)+2097152000)*ql/2097152000 by ring,div_le_iff₀ (by norm_num)]
    exact h'
  rw [le_div_iff₀ hl]
  have h₄ : (rd b+1)*(κ*Ql) ≤ κ*Qa := (mul_le_mul_of_nonneg_left h₁ (by linarith only [hb])).trans (h₃.trans h₂)
  have h₅ : κ*((rd b+1)*Ql) ≤ κ*Qa := by linarith only [h₄]
  linarith only [le_of_mul_le_mul_left h₅ hκ]
theorem prior_ceiling {κ Ql Qa : ℝ} {b qa ql : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : (ql:ℝ) ≤ κ*Ql) (h₂ : κ*Qa ≤ qa) (hb : 0 ≤ rd b)
    (h : qa*2097152000 ≤ (b+2097152000)*ql) : (Qa-Ql)/Ql ≤ rd b := by
  have h' : (qa:ℝ)*2097152000 ≤ ((b:ℝ)+2097152000)*ql := by exact_mod_cast h
  have h₃ : (qa:ℝ) ≤ (rd b+1)*ql := by
    unfold rd
    rw [show ((b:ℝ)/2097152000+1)*ql=((b:ℝ)+2097152000)*ql/2097152000 by ring,le_div_iff₀ (by norm_num)]
    exact h'
  rw [div_le_iff₀ hl]
  have h₄ : κ*Qa ≤ (rd b+1)*(κ*Ql) := (h₂.trans h₃).trans (mul_le_mul_of_nonneg_left h₁ (by linarith only [hb]))
  have h₅ : κ*Qa ≤ κ*((rd b+1)*Ql) := by linarith only [h₄]
  linarith only [le_of_mul_le_mul_left h₅ hκ]
theorem next_floor {κ Ql Qr : ℝ} {j ql qr : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : (ql:ℝ) ≤ κ*Ql) (h₂ : κ*Qr ≤ qr) (hj : rd j ≤ 1)
    (h : qr*2097152000 ≤ (2097152000-j)*ql) : rd j ≤ 1-Qr/Ql := by
  have h' : (qr:ℝ)*2097152000 ≤ (2097152000-(j:ℝ))*ql := by exact_mod_cast h
  have h₃ : (qr:ℝ) ≤ (1-rd j)*ql := by
    unfold rd
    rw [show (1-(j:ℝ)/2097152000)*ql=(2097152000-(j:ℝ))*ql/2097152000 by ring,le_div_iff₀ (by norm_num)]
    exact h'
  have h₄ : κ*Qr ≤ (1-rd j)*(κ*Ql) := (h₂.trans h₃).trans (mul_le_mul_of_nonneg_left h₁ (by linarith only [hj]))
  have h₅ : κ*Qr ≤ κ*((1-rd j)*Ql) := by linarith only [h₄]
  linarith only [(div_le_iff₀ hl).mpr (le_of_mul_le_mul_left h₅ hκ)]
theorem next_ceiling {κ Ql Qr : ℝ} {j ql qr : ℤ} (hκ : 0 < κ) (hl : 0 < Ql)
    (h₁ : κ*Ql ≤ ql) (h₂ : (qr:ℝ) ≤ κ*Qr) (hj : rd j ≤ 1)
    (h : (2097152000-j)*ql ≤ qr*2097152000) : 1-Qr/Ql ≤ rd j := by
  have h' : (2097152000-(j:ℝ))*ql ≤ (qr:ℝ)*2097152000 := by exact_mod_cast h
  have h₃ : (1-rd j)*ql ≤ (qr:ℝ) := by
    unfold rd
    rw [show (1-(j:ℝ)/2097152000)*ql=(2097152000-(j:ℝ))*ql/2097152000 by ring,div_le_iff₀ (by norm_num)]
    exact h'
  have h₄ : (1-rd j)*(κ*Ql) ≤ κ*Qr := (mul_le_mul_of_nonneg_left h₁ (by linarith only [hj])).trans (h₃.trans h₂)
  have h₅ : κ*((1-rd j)*Ql) ≤ κ*Qr := by linarith only [h₄]
  linarith only [(le_div_iff₀ hl).mpr (le_of_mul_le_mul_left h₅ hκ)]

theorem rd_one : rd 2097152000 = 1 := by norm_num [rd]

theorem Hint.valid {h : Hint} {g : IS} (ok : t.OK) (hh : h.fits t g = true) {f : ForceFrame}
    (h₁ : f.g = rd g.lo) (h₂ : f.H = rd g.hi) :
    (Stencil.mk (tn h.n) (t.ent h.e).col.re (t.ent h.d).col.re).valid f
      (big h.s h.n h.w) (small h.s h.n h.w) := by
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hs,_,hw,he,hd,hn,hm⟩,hg,hg'⟩ := hh
  have hp := rd_pos hs
  refine ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),?_,?_⟩
  · rw [mass_log hs];exact th_mem hw
  intro ρ ξ _ _ hρ hξ y hy
  rw [h₁,h₂] at hy
  have h₃ := ok.ent _ he ρ ξ hρ hξ y (IS.sub_ok hg hy)
  have h₄ := ok.ent _ hd ρ ξ hρ hξ y (IS.sub_ok hg' hy)
  rw [hn] at h₃
  rw [hm,tn_succ] at h₄
  exact ⟨h₃,h₄⟩

/-- The integer mass tests make the frame valid, and the cut lies in it. -/
theorem frame_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) :
    (frame k Z h h').valid ∧ (frame k Z h h').hit (leftN s.ht a) a p q (μ T p q-μ T a p)
      (μ T a p-μ T (leftN s.ht a) a) (rightGap s.ht p q) := by
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  simp only [IB.sane,decide_eq_true_eq] at h₀
  simp only [lowTest,decide_eq_true_eq] at h₃
  simp only [highTest,decide_eq_true_eq] at h₄
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  obtain ⟨b₁,j₁,j₂⟩ := h₃
  obtain ⟨B₀,B₁,J₁,B₂,J₂,B₃⟩ := h₄
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  -- masses
  have eb : big h.s h.n h.w ≤ rd (upx h.s (t.pu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have ej : small h.s h.n h.w ≤ rd (upx h.s (t.mu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have eB : big h'.s h'.n h'.w ≤ rd (upx h'.s (t.pu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have eJ : small h'.s h'.n h'.w ≤ rd (upx h'.s (t.mu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have fB : rd (dnx h'.s (t.pl h'.n h'.w)) ≤ big h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.pl _ _ hn' hw') sp'.le)
  have fJ : rd (dnx h'.s (t.ml h'.n h'.w)) ≤ small h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.ml _ _ hn' hw') sp'.le)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pB : 0 < big h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have pJ : 0 < small h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have J₃ : small h'.s h'.n h'.w ≤ 1 := eJ.trans ((rd_mono J₂).trans rd_one.le)
  have g₂ : (4.2:ℝ) ≤ rd Z.gap.lo := le_trans (by norm_num [rd]) (rd_mono g₀)
  have g₃ : (0:ℝ) ≤ rd Z.gap.hi := by linarith only [g₂,rd_mono g₁]
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  -- the frame is valid
  have valid : (frame k Z h h').valid := by
    refine ⟨g₂,(rd_pos l₀).le,(rd_pos r₀).le,pb,pj,?_,J₃,?_,?_,?_,?_⟩
    · exact eB.trans ((rd_mono B₂).trans (by norm_num [rd]))
    · refine eb.trans ?_
      have h₅ := (hq (k.c.lo-Z.left.lo)).1
      rw [rd_sub] at h₅
      exact prior_floor hκ (Q _) (hq k.c.lo).2 h₅ (pb.le.trans eb) b₁
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
      have h₅ := (hq (k.c.hi-Z.left.hi)).2
      rw [rd_sub] at h₅
      exact (prior_ceiling hκ (Q _) (hq k.c.hi).1 h₅ (rd_nonneg B₀) B₁).trans fB
    · refine ej.trans ?_
      have h₅ := (hq (k.c.lo+Z.right.lo)).2
      rw [rd_add] at h₅
      exact next_floor hκ (Q _) (hq k.c.lo).1 h₅ ((rd_mono j₁).trans rd_one.le) j₂
    · refine le_trans ?_ fJ
      have h₅ := (hq (k.c.hi+Z.right.hi)).1
      rw [rd_add] at h₅
      exact next_ceiling hκ (Q _) (hq k.c.hi).2 h₅ (fJ.trans J₃) J₁
  -- the cut is in the frame
  have hit : (frame k Z h h').hit (leftN s.ht a) a p q (μ T p q-μ T a p)
      (μ T a p-μ T (leftN s.ht a) a) (rightGap s.ht p q) :=
    ⟨kn.pos,hz.1,hz.2.2.2.2.1,hz.2.2.2.2.2,kn.width,kn.lgap,kn.rgap⟩
  exact ⟨valid,hit⟩

/-- The integer force bound of a box is a bound for the actual average force. -/
theorem force_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (num : k.Num) (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) :
    (IS.mk (forceLo t k Z h h') (forceHi t k Z h')).re.has (averageForce classical T p) := by
  have ho := orientations_of_passages all_passages103
  have h₀' := h₀
  have h₁' := h₁
  have h₂' := h₂
  have h₃' := h₃
  have h₄' := h₄
  have hv := Hint.valid (f:=frame k Z h h') ok h₁ rfl rfl
  have hv' := Hint.valid (f:=frame k Z h h') ok h₂ rfl rfl
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  simp only [IB.sane,decide_eq_true_eq] at h₀
  simp only [lowTest,decide_eq_true_eq] at h₃
  simp only [highTest,decide_eq_true_eq] at h₄
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  obtain ⟨b₁,j₁,j₂⟩ := h₃
  obtain ⟨B₀,B₁,J₁,B₂,J₂,B₃⟩ := h₄
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  -- masses
  have eb : big h.s h.n h.w ≤ rd (upx h.s (t.pu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have ej : small h.s h.n h.w ≤ rd (upx h.s (t.mu h.n h.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn hw) sp.le).trans (rd_upx _ _)
  have eB : big h'.s h'.n h'.w ≤ rd (upx h'.s (t.pu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.pu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have eJ : small h'.s h'.n h'.w ≤ rd (upx h'.s (t.mu h'.n h'.w)) :=
    (mul_le_mul_of_nonneg_left (ok.mu _ _ hn' hw') sp'.le).trans (rd_upx _ _)
  have fB : rd (dnx h'.s (t.pl h'.n h'.w)) ≤ big h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.pl _ _ hn' hw') sp'.le)
  have fJ : rd (dnx h'.s (t.ml h'.n h'.w)) ≤ small h'.s h'.n h'.w :=
    (rd_dnx _ _).trans (mul_le_mul_of_nonneg_left (ok.ml _ _ hn' hw') sp'.le)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small h.s h.n h.w := mul_pos sp (Real.exp_pos _)
  have pB : 0 < big h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have pJ : 0 < small h'.s h'.n h'.w := mul_pos sp' (Real.exp_pos _)
  have J₃ : small h'.s h'.n h'.w ≤ 1 := eJ.trans ((rd_mono J₂).trans rd_one.le)
  have g₂ : (4.2:ℝ) ≤ rd Z.gap.lo := le_trans (by norm_num [rd]) (rd_mono g₀)
  have g₃ : (0:ℝ) ≤ rd Z.gap.hi := by linarith only [g₂,rd_mono g₁]
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  obtain ⟨valid,hit⟩ := frame_ok ok s kn hz h₀' h₁' h₂' h₃' h₄'
  have main := stencil_force s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm valid
    (rd_pos l₀) (rd_pos r₀) hit hv hv'
  -- the variances
  have va := num.left (rd Z.left.lo) (rd Z.left.hi) (rd_mono L₀) (rd_mono U₀) (rd_pos l₀) (rd_mono l₁)
  have vb := num.right (rd Z.right.lo) (rd Z.right.hi) (rd_mono R₀) (rd_mono S₀) (rd_pos r₀) (rd_mono r₁)
  -- the mesh sums
  have m₁ : rd (meshLo h.s h.w ((t.ent h.e).col.floor k.va k.vb) ((t.ent h.d).col.floor k.va k.vb)) ≤
      (Stencil.mk (tn h.n) (t.ent h.e).col.re (t.ent h.d).col.re).floor (frame k Z h h')
        (big h.s h.n h.w) (small h.s h.n h.w) := by
    unfold Stencil.floor lowMesh
    rw [mass_root hs,mass_log hs]
    exact mesh_lo hs hw (IC.floor_ok _ va.1 va.2 vb.1 vb.2) (IC.floor_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ : (Stencil.mk (tn h'.n) (t.ent h'.e).col.re (t.ent h'.d).col.re).roof (frame k Z h h')
        (big h'.s h'.n h'.w) (small h'.s h'.n h'.w) ≤
      rd (meshHi h'.s h'.w ((t.ent h'.e).col.roof k.va k.vb) ((t.ent h'.d).col.roof k.va k.vb)) := by
    unfold Stencil.roof highMesh
    rw [mass_root hs',mass_log hs']
    exact mesh_hi hs' hw' (IC.roof_ok _ va.1 va.2 vb.1 vb.2) (IC.roof_ok _ va.1 va.2 vb.1 vb.2)
  -- the remote terms
  have hBJ : big h'.s h'.n h'.w+small h'.s h'.n h'.w ≤
      rd (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) := by rw [rd_add];exact add_le_add eB eJ
  have hbj : big h.s h.n h.w+small h.s h.n h.w ≤
      rd (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) := by rw [rd_add];exact add_le_add eb ej
  have sl (a : ℤ) : 8.4 ≤ rd (sep Z.gap.lo a) := by rw [sep_ok];exact le_max_left _ _
  have eps : (10:ℝ)^(-11:ℤ) ≤ rd 1 := by norm_num [rd]
  have hB₃ : big h'.s h'.n h'.w ≤ rd k.Bm := eB.trans (rd_mono B₃)
  have d₁ : (frame k Z h h').deducted ≤ rd (contactUp t Z.gap.hi
      (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (jump k.c.lo Z.gap.lo) +
      extUp t k.E (min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) +
      outUp t Z.gap.hi (upx h.s (t.pu h.n h.w)+upx h.s (t.mu h.n h.w)) Z.gap.lo+1) := by
    have c₁ := contact_ok (d:=jump k.c.lo Z.gap.lo) ok g₃ (add_pos pB pJ).le hBJ (by
      rw [jump_ok];exact le_max_of_le_left (by split <;> norm_num))
    have c₂ := ext_ok (D:=min (sep Z.gap.lo k.gl) (sep Z.gap.lo k.gr)) ok num.E (by
      rw [rd_min];exact le_min (sl _) (sl _))
    have c₃ := out_ok ok g₃ (add_pos pb pj).le hbj g₂
    rw [jump_ok] at c₁
    rw [rd_min,sep_ok,sep_ok] at c₂
    rw [rd_add,rd_add,rd_add]
    unfold ForceFrame.deducted
    dsimp only [frame]
    linarith only [c₁,c₂,c₃,eps]
  have d₂ : (frame k Z h h').added ≤ rd (contactUp t Z.gap.hi
      (upx h'.s (t.pu h'.n h'.w)+upx h'.s (t.mu h'.n h'.w)) (Z.gap.lo-2097152000) +
      (farUp t k.q₁ (sep Z.gap.lo k.gl)+farUp t k.q₂ (sep Z.gap.lo k.gl+8808038400) +
        farUp t k.q₃ (sep Z.gap.lo k.gr))+1) := by
    have c₁ := contact_ok (d:=Z.gap.lo-2097152000) ok g₃ (add_pos pB pJ).le hBJ (by
      rw [rd_sub,rd_one];linarith only [g₂])
    have n₁ : 0 ≤ priorRatio (rd k.c.hi-rd Z.left.lo-rd k.K) (rd k.c.hi-rd Z.left.lo) := by
      have wide : leftN s.ht a < a := (leftN_spec s.ht a).2.1
      have hK : 0 ≤ rd k.K := by linarith only [wide,kn.width]
      exact div_nonneg (sub_nonneg.mpr (tail_anti (by linarith only [hK]))) (Q _).le
    have c₂ := far_ok (q:=k.q₁) (D:=sep Z.gap.lo k.gl) (R:=priorRatio (rd k.c.hi-rd Z.left.lo-rd k.K)
      (rd k.c.hi-rd Z.left.lo)*(1+big h'.s h'.n h'.w)) ok ((Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB₃) n₁)).trans (num.far _ (rd_mono L₀))) (sl _)
    have c₃ := far_ok (q:=k.q₂) (D:=sep Z.gap.lo k.gl+8808038400) ok num.top (by
      rw [rd_add];linarith only [sl k.gl,show (0:ℝ) ≤ rd 8808038400 by norm_num [rd]])
    have c₄ := far_ok (q:=k.q₃) (D:=sep Z.gap.lo k.gr) (R:=big h'.s h'.n h'.w*
      ratioQ (rd k.c.lo) (rd k.c.lo+rd Z.right.lo)) ok ((Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hB₃ (div_pos (Q _) (Q _)).le)).trans (num.next _ (rd_mono R₀))) (sl _)
    rw [rd_add,show rd 8808038400=4.2 by norm_num [rd],sep_ok] at c₃
    rw [sep_ok] at c₂ c₄
    rw [rd_sub,rd_one] at c₁
    have c₅ := add_le_add (add_le_add c₁ (add_le_add (add_le_add c₂ c₃) c₄)) eps
    rw [rd_add,rd_add (contactUp _ _ _ _),rd_add (_+_) (farUp _ k.q₃ _),rd_add (farUp _ k.q₁ _)]
    exact c₅
  constructor
  · change rd (forceLo t k Z h h') ≤ _
    unfold forceLo
    rw [rd_sub]
    refine le_trans ?_ main.1
    exact sub_le_sub m₁ d₁
  change _ ≤ rd (forceHi t k Z h')
  unfold forceHi
  rw [rd_add]
  exact main.2.trans (add_le_add m₂ d₂)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end
end

/- Source module: E17ColPack -/
@[expose] public section

/-! E.17, force columns: sums of many slots in one natural number, and the rounding of the weights. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Slots of `b` bits. -/
def pkf (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i*2^(b*i)
def dig (b A i : ℕ) : ℕ := (A >>> (b*i)) &&& (2^b-1)

theorem pkf_succ (b n : ℕ) (f : ℕ → ℕ) : pkf b (n+1) f = f 0+pkf b n (fun i => f (i+1))*2^b := by
  unfold pkf
  rw [Finset.sum_range_succ',Finset.sum_mul,add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,←pow_add,mul_add,mul_one]

theorem dig_pkf (b n : ℕ) : ∀ (f : ℕ → ℕ) (_ : ∀ i < n, f i < 2^b), ∀ i < n,
    dig b (pkf b n f) i = f i := by
  induction n with
  | zero => intro f _ i hi;omega
  | succ n ih =>
    intro f hf i hi
    have hp : 0 < 2^b := by positivity
    unfold dig
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pkf_succ]
    cases i with
    | zero => rw [mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf 0 hi)]
    | succ i =>
      rw [show b*(i+1) = b+b*i by ring,pow_add,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      have h := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)) i (by omega)
      unfold dig at h
      rwa [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h

/-- A weighted sum of packed numbers is the packed number of the weighted sums. -/
theorem pkf_sum {ι : Type*} (J : Finset ι) (b n : ℕ) (f g : ι → ℕ → ℕ) (u v : ι → ℕ) :
    ∑ j ∈ J, (pkf b n (f j)*u j+pkf b n (g j)*v j) = pkf b n (fun i => ∑ j ∈ J, (f j i*u j+g j i*v j)) := by
  unfold pkf
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Rounding of the weights -/
def wSum (a b : ℕ) : ℕ := a*b/(a+b)
def w₁N (a b : ℕ) : ℕ := wSum a b*a/(a+b)
def w₀N (a b : ℕ) : ℕ := wSum a b*b/(a+b)

theorem w_total (a b : ℕ) : w₁N a b+w₀N a b ≤ b := by
  unfold w₁N w₀N
  rcases Nat.eq_zero_or_pos (a+b) with h|h
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [wSum]
  have h₁ : wSum a b ≤ b := by
    unfold wSum
    exact Nat.div_le_of_le_mul (by nlinarith only [Nat.zero_le b])
  refine le_trans (Nat.add_div_le_add_div _ _ _) ?_
  refine Nat.div_le_of_le_mul ?_
  rw [←mul_add,mul_comm]
  exact Nat.mul_le_mul_left _ h₁

theorem floor_two {x a d : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    (x:ℝ)/d*a/d-2 ≤ ((x/d*a/d:ℕ):ℝ) ∧ ((x/d*a/d:ℕ):ℝ) ≤ (x:ℝ)/d*a/d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha' : (a:ℝ) ≤ d := by exact_mod_cast ha
  have h₁ : ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d := Nat.cast_div_le
  have h₂ : (x:ℝ)/d ≤ ((x/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hd']
    have := (Nat.lt_div_mul_add (a:=x) hd).le
    have h : (x:ℝ) ≤ ((x/d*d+d:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  have h₃ : ((x/d*a/d:ℕ):ℝ) ≤ ((x/d*a:ℕ):ℝ)/d := Nat.cast_div_le
  have h₄ : ((x/d*a:ℕ):ℝ)/d ≤ ((x/d*a/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hd']
    have := (Nat.lt_div_mul_add (a:=x/d*a) hd).le
    have h : ((x/d*a:ℕ):ℝ) ≤ ((x/d*a/d*d+d:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  rw [Nat.cast_mul] at h₃ h₄
  have hq : (a:ℝ)/d ≤ 1 := (div_le_one hd').mpr ha'
  have hq0 : 0 ≤ (a:ℝ)/d := by positivity
  have h₅ := mul_le_mul_of_nonneg_right h₁ hq0
  have h₆ := mul_le_mul_of_nonneg_right h₂ hq0
  rw [mul_div_assoc] at h₃ h₄
  rw [mul_div_assoc]
  constructor
  · linarith only [h₄,h₆,hq]
  linarith only [h₃,h₅]

theorem w_floor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |(w₁N a b:ℝ)-W1 a b| ≤ 2 ∧ |(w₀N a b:ℝ)-W0 a b| ≤ 2 := by
  have h₁ := floor_two (x:=a*b) (a:=a) (d:=a+b) (by omega) (by omega)
  have h₀ := floor_two (x:=a*b) (a:=b) (d:=a+b) (by omega) (by omega)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have e₁ : ((a*b:ℕ):ℝ)/((a+b:ℕ):ℝ)*a/((a+b:ℕ):ℝ) = W1 a b := by
    unfold W1;push_cast;field_simp;try ring
  have e₀ : ((a*b:ℕ):ℝ)/((a+b:ℕ):ℝ)*b/((a+b:ℕ):ℝ) = W0 a b := by
    unfold W0;push_cast;field_simp;try ring
  rw [e₁] at h₁
  rw [e₀] at h₀
  unfold w₁N w₀N wSum
  exact ⟨abs_le.mpr ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩,
    abs_le.mpr ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩⟩

theorem frac_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a/(a+b) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [hb])⟩

theorem W1_left {a a' b : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) :
    |W1 a b-W1 a' b| ≤ |a-a'| ∧ |W0 a b-W0 a' b| ≤ |a-a'| := by
  obtain ⟨x₀,x₁⟩ := frac_le ha hb
  obtain ⟨y₀,y₁⟩ := frac_le ha' hb
  obtain ⟨u₀,u₁⟩ := frac_le hb ha
  obtain ⟨v₀,v₁⟩ := frac_le hb ha'
  have h₁ : W1 a b-W1 a' b = (a-a')*((b/(b+a))*(b/(b+a'))*(a/(a+b)+a'/(a'+b))) := by
    unfold W1;field_simp;try ring
  have h₀ : W0 a b-W0 a' b = (a-a')*((b/(b+a))*(b/(b+a'))*(1-(a/(a+b)+a'/(a'+b)))) := by
    unfold W0;field_simp;try ring
  have ex : a/(a+b) = 1-b/(b+a) := by
    rw [add_comm b a,eq_sub_iff_add_eq,←add_div,div_self (by positivity)]
  have ey : a'/(a'+b) = 1-b/(b+a') := by
    rw [add_comm b a',eq_sub_iff_add_eq,←add_div,div_self (by positivity)]
  set x := b/(b+a)
  set y := b/(b+a')
  have hxy : 0 ≤ x*y := mul_nonneg u₀ v₀
  have hxy' : x*y ≤ 1 := mul_le_one₀ u₁ v₀ v₁
  constructor
  · rw [h₁,abs_mul,ex,ey]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
    · have := mul_nonneg hxy (show 0 ≤ 1-x+(1-y) by linarith only [u₁,v₁])
      linarith only [this]
    have k₁ : x*(1-x) ≤ 1/4 := by linarith only [sq_nonneg (x-1/2)]
    have k₂ : y*(1-y) ≤ 1/4 := by linarith only [sq_nonneg (y-1/2)]
    have k₃ := mul_le_mul k₁ v₁ v₀ (by norm_num)
    have k₄ := mul_le_mul k₂ u₁ u₀ (by norm_num)
    linarith only [k₃,k₄]
  rw [h₀,abs_mul,ex,ey]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
  · have := mul_le_mul_of_nonneg_left (show 1-(1-x+(1-y)) ≥ -1 by linarith only [u₀,v₀]) hxy
    linarith only [this,hxy']
  have := mul_le_mul_of_nonneg_left (show 1-(1-x+(1-y)) ≤ 1 by linarith only [u₁,v₁]) hxy
  linarith only [this,hxy']

theorem W_swap (a b : ℝ) : W1 a b = W0 b a := by
  unfold W1 W0
  rw [add_comm a b]
  ring

theorem W_move {a a' b b' u v : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b')
    (h : |a-a'| ≤ u) (k : |b-b'| ≤ v) :
    |W1 a b-W1 a' b'| ≤ u+v ∧ |W0 a b-W0 a' b'| ≤ u+v := by
  have h₁ := W1_left ha ha' hb
  have h₂ := W1_left hb hb' ha'
  rw [←W_swap,←W_swap,W_swap b a',W_swap b' a'] at h₂
  constructor
  · rw [show W1 a b-W1 a' b' = (W1 a b-W1 a' b)+(W1 a' b-W1 a' b') by ring]
    exact (abs_add_le _ _).trans (add_le_add (h₁.1.trans h) (h₂.2.trans k))
  rw [show W0 a b-W0 a' b' = (W0 a b-W0 a' b)+(W0 a' b-W0 a' b') by ring]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2.trans h) (h₂.1.trans k))

theorem W_scale {c a b : ℝ} (hc : 0 < c) : W1 (c*a) (c*b) = c*W1 a b ∧ W0 (c*a) (c*b) = c*W0 a b := by
  unfold W1 W0
  rw [←mul_add]
  by_cases h : a+b = 0
  · rw [h];simp
  constructor <;> (field_simp;try ring)

/-- Atoms at scale `2^128`: `p`, `q` for the two Gaussians and `e` for the ratio. -/
def Near (p : ℕ) (x : ℝ) : Prop := 0 < p ∧ |(p:ℝ)-340282366920938463463374607431768211456*x| ≤ 128

/-- Weight of the first Gaussian. -/
def aN (e p : ℕ) : ℕ := (e*p) >>> 128+1

theorem aN_ok {e p : ℕ} {t x : ℝ} (hp : Near p x) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*t| ≤ 268435456) :
    |(aN e p:ℝ)-340282366920938463463374607431768211456*(t*x)| ≤ 1500000000 := by
  have h₁ : (((e*p) >>> 128:ℕ):ℝ) ≤ (e*p:ℝ)/340282366920938463463374607431768211456 := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    norm_num
  have h₂ : (e*p:ℝ)/340282366920938463463374607431768211456 ≤ (((e*p) >>> 128:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num),Nat.shiftRight_eq_div_pow]
    have := (Nat.lt_div_mul_add (a:=e*p) (b:=2^128) (by positivity)).le
    have h : ((e*p:ℕ):ℝ) ≤ ((e*p/2^128*2^128+2^128:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  have hs : (e*p:ℝ)/340282366920938463463374607431768211456-
      340282366920938463463374607431768211456*(t*x) =
      ((e:ℝ)-340282366920938463463374607431768211456*t)*x+
      t*((p:ℝ)-340282366920938463463374607431768211456*x)+
      ((e:ℝ)-340282366920938463463374607431768211456*t)*
        ((p:ℝ)-340282366920938463463374607431768211456*x)/340282366920938463463374607431768211456 := by
    field_simp
    try ring
  have a₁ := mul_le_mul he (show |x| ≤ 1 by rw [abs_of_nonneg hx.1];exact hx.2) (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul (show |t| ≤ 9000000 by rw [abs_of_pos ht];exact ht') hp.2 (abs_nonneg _) (by norm_num)
  have a₃ := mul_le_mul he hp.2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at a₁ a₂ a₃
  obtain ⟨b₁,c₁⟩ := abs_le.mp a₁
  obtain ⟨b₂,c₂⟩ := abs_le.mp a₂
  obtain ⟨b₃,c₃⟩ := abs_le.mp a₃
  unfold aN
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂,hs,b₁,b₂,b₃],by linarith only [h₁,hs,c₁,c₂,c₃]⟩

theorem weight_ok {e p q : ℕ} {t x y : ℝ} (hp : Near p x) (hq : Near q y) (hx : x ∈ Icc (0:ℝ) 1)
    (hx' : 0 < x) (hy : 0 < y) (ht : 0 < t) (ht' : t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*t| ≤ 268435456) :
    |(w₁N (aN e p) q:ℝ)-340282366920938463463374607431768211456*W1 (t*x) y| ≤ 1600000000 ∧
    |(w₀N (aN e p) q:ℝ)-340282366920938463463374607431768211456*W0 (t*x) y| ≤ 1600000000 := by
  have h₁ := aN_ok hp hx ht ht' he
  have hpos : 0 < aN e p := Nat.succ_pos _
  have hpos' : (0:ℝ) < aN e p := by exact_mod_cast hpos
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.1
  obtain ⟨f₁,f₀⟩ := w_floor hpos hq.1
  obtain ⟨g₁,g₀⟩ := W_move (a':=340282366920938463463374607431768211456*(t*x))
    (b':=340282366920938463463374607431768211456*y) hpos' (by positivity) hqp (by positivity) h₁ hq.2
  obtain ⟨s₁,s₀⟩ := W_scale (c:=340282366920938463463374607431768211456) (a:=t*x) (b:=y) (by norm_num)
  rw [s₁] at g₁
  rw [s₀] at g₀
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add f₁ g₁).trans (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add f₀ g₀).trans (by norm_num))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/- Source module: E17ColSite -/
@[expose] public section

/-! E.17, force columns: the data of one ordinate (`Site`) and their meaning (`Site.Fits`). -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Bound of the sixth order remainder of the order `k` series at `x`. -/
def Rem (k : ℕ) (x e : ℝ) : Prop := ∀ v, |v| ≤ 0.5 → |Adjacent.translated (k+6) x v| ≤ 11520*e

theorem Rem.ok {ν : Measure ℝ} [IsProbabilityMeasure ν] {V x e : ℝ} {k : ℕ} (h : Rem k x e)
    (hn : Narrow ν V) : |momentCoef ν k x-coeffMean ν k x| ≤ e := by
  refine (coefficient_interval hn k h).2.trans (le_of_eq ?_)
  norm_num
  ring

/-- Bound of a coefficient itself. -/
def size (k : ℕ) (x e : ℝ) := wt (fun i => |hermite (k+2+i) x|)+e
theorem size_ok {ν : Measure ℝ} [IsProbabilityMeasure ν] {V x e : ℝ} {k : ℕ} (h : Rem k x e)
    (hn : Narrow ν V) : |momentCoef ν k x| ≤ size k x e := by
  have hm := moments hn
  have h₁ := h.ok hn
  have h₂ := mix_abs hm.third hm.fourth hm.fifth (fun i => hermite (k+2+i) x)
  rw [←coeffMean_mix] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (momentCoef ν k x) (coeffMean ν k x)
  unfold size
  linarith only [h₁,h₂,h₃]

def crest (x : ℝ) := 1+0.044*(exp (|x|/2)-1-|x|/2)

theorem correction_size {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) {z s a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |momentCoef ρ 1 z| ≤ a₁) (ha₂ : |momentCoef ρ 2 z| ≤ a₂)
    (hb₁ : |momentCoef ξ 1 s| ≤ b₁) (hb₂ : |momentCoef ξ 2 s| ≤ b₂) :
    |correction ρ ξ z s| ≤ 0.0055*(a₁*b₂+a₂*b₁) := by
  have hc := (charge_rate (V:=rawMoment ρ 2) (W:=rawMoment ξ 2)
    ⟨raw_pos ρ,h.variance⟩ ⟨raw_pos ξ,k.variance⟩).1
  unfold correction crossTerm
  rw [abs_mul,abs_of_nonneg hc.1]
  refine mul_le_mul hc.2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha₁ hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha₁))
    (mul_le_mul ha₂ hb₁ (abs_nonneg _) ((abs_nonneg _).trans ha₂))

/-- Size and variation of one numerator form over the block. -/
structure Side (x₀ y₀ κ β V d : ℝ) (B : ℝ → ℝ → Prop) (e : ℕ → ℝ) : Prop where
  size : wt (fun i => |num x₀ y₀ β i|) ≤ V
  move : ∀ x y, B x y → wt (fun i => |num x y β i-num x₀ y₀ β i|)+
    (e 1*|y^2-1|+e 2*|y|+β*(e 0*|Adjacent.poly x y|))+κ ≤ d
  rem : ∀ x y, B x y → ∀ k < 3, Rem k x (e k)

theorem Side.lead {x₀ y₀ κ β V d x y c : ℝ} {B : ℝ → ℝ → Prop} {e : ℕ → ℝ}
    (h : Side x₀ y₀ κ β V d B e) (hβ : 0 ≤ β) (hB : B x y) (hc : |c| ≤ κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : ℝ} (hn : Narrow ν A) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β)| ≤ d ∧
    |mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β)| ≤ V := by
  have hm := moments hn
  have h₀ := lead_split (y:=y) hβ ((h.rem x y hB 0 (by norm_num)).ok hn)
    ((h.rem x y hB 1 (by norm_num)).ok hn) ((h.rem x y hB 2 (by norm_num)).ok hn)
  have h₁ := mix_abs hm.third hm.fourth hm.fifth (fun i => num x y β i-num x₀ y₀ β i)
  rw [mix_sub] at h₁
  have h₂ := h.move x y hB
  refine ⟨?_,(mix_abs hm.third hm.fourth hm.fifth _).trans h.size⟩
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₀
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₁
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith only [a₁,b₁,c₁,h₂],by linarith only [a₂,b₂,c₂,h₂]⟩

/-- `x = X/N` with the numerator of a side. -/
theorem Side.part {x₀ y₀ κ β V d x y c : ℝ} {B : ℝ → ℝ → Prop} {e : ℕ → ℝ}
    (h : Side x₀ y₀ κ β V d B e) (hβ : 0 ≤ β) (hB : B x y) (hc : |c| ≤ κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : ℝ} (hn : Narrow ν A)
    {N m ρ X w ε θ D K : ℝ} (hN : 0 < N) (hm : 0 ≤ m) (hr : |1/N-m| ≤ ρ) (hw : 0 ≤ w) (hε : 0 ≤ ε)
    (hX : |X-w| ≤ ε*w) (hθ : ρ+ε*(m+ρ) ≤ θ) (hD : θ*V+(m+θ)*d ≤ D) (hK : (m+θ)*(V+d) ≤ K) :
    |X/N*(leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c)-
      w*mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (fun i => m*num x₀ y₀ β i)|
      ≤ w*D ∧
    |X/N*(leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c)| ≤ w*K := by
  obtain ⟨h₁,h₂⟩ := h.lead hβ hB hc hn
  have hρ := (abs_nonneg _).trans hr
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  obtain ⟨h₃,h₄⟩ := Col.part hN hm hr hw hε hX hθ h₁
  rw [mix_smul]
  constructor
  · refine h₃.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hD) hw)
    linarith only [mul_le_mul_of_nonneg_left h₂ hθ0]
  rw [abs_mul]
  set l := leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c with hl
  set q := mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β) with hq
  have h₅ : |l| ≤ V+d := by
    have := abs_sub_abs_le_abs_sub l q
    linarith only [this,h₁,h₂]
  have h₆ := mul_le_mul h₄ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₄)
  refine h₆.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hK hw

/-- Values of one ordinate: index 1 for the part of the weight with the mass, 0 for the rest. -/
structure Site where
  P : ℝ
  l₁ : ℕ → ℝ
  l₀ : ℕ → ℝ
  r₁ : ℕ → ℝ
  r₀ : ℕ → ℝ
  s₁ : ℝ
  s₀ : ℝ
  p₁ : ℝ
  p₀ : ℝ
  q₁ : ℝ
  q₀ : ℝ
  k₁ : ℝ
  k₀ : ℝ

/-- The four enclosures of one ordinate for the weights `a = exp t*E z`, `b = E y₀`. -/
structure Site.Holds (S : Site) (ρ ξ : Measure ℝ) (z y t a b : ℝ) : Prop where
  main : |centerScale z y t*Adjacent.poly z y-front t*((W1 a b+W0 a b)*S.P)| ≤
    front t*(W1 a b*S.s₁+W0 a b*S.s₀)
  left : |centerScale z y t*leftFactor ρ ξ z y t-
      front t*mix (scaledMoment ρ 3) (scaledMoment ρ 4) (scaledMoment ρ 5)
        (fun i => W1 a b*S.l₁ i+W0 a b*S.l₀ i)| ≤ front t*(W1 a b*S.p₁+W0 a b*S.p₀)
  right : |centerScale z y t*rightFactor ρ ξ z y t-
      front t*mix (scaledMoment ξ 3) (scaledMoment ξ 4) (scaledMoment ξ 5)
        (fun i => W1 a b*S.r₁ i+W0 a b*S.r₀ i)| ≤ front t*(W1 a b*S.q₁+W0 a b*S.q₀)
  cost : |chordPrice ρ ξ (z+y) t z| ≤ front t*(W1 a b*S.k₁+W0 a b*S.k₀)

def Site.Fits (S : Site) (r z y₀ : ℝ) : Prop :=
  ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ],
    Narrow ρ 0.0102 → Narrow ξ 0.0102 → ∀ y t, |y-y₀| ≤ r →
    S.Holds ρ ξ z y t (exp t*E z) (E y₀)

theorem poly_comm (x y : ℝ) : Adjacent.poly x y = Adjacent.poly y x := by
  unfold Adjacent.poly
  ring

/-- All numerical facts about one ordinate. -/
structure Facts (S : Site) (r z y₀ : ℝ) (e f : ℕ → ℝ) (L e₁ e₀ dP m ρ θ₁ θ₀ κ : ℝ)
    (V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀ : ℝ) : Prop where
  drift : r*(|y₀|+r/2) ≤ L
  small : 2*L ≤ 1
  grow₁ : L+L^2 ≤ e₁
  grow₀ : 2*L+(2*L)^2 ≤ e₀
  slope : ∀ y, |y-y₀| ≤ r → |Adjacent.poly z y-Adjacent.poly z y₀| ≤ dP
  mid : 0 ≤ m
  norm : ∀ y N, |y-y₀| ≤ r → N ∈ Icc (0.9945:ℝ) (max (crest z) (crest y)) → |1/N-m| ≤ ρ
  mix₁ : ρ+e₁*(m+ρ) ≤ θ₁
  mix₀ : ρ+e₀*(m+ρ) ≤ θ₀
  cross : ∀ y, |y-y₀| ≤ r → 0.0055*(size 1 z (e 1)*size 2 y (f 2)+size 2 z (e 2)*size 1 y (f 1)) ≤ κ
  left₁ : Side z y₀ κ 1 V₁ d₁ (fun x y => x = z ∧ |y-y₀| ≤ r) e
  left₀ : Side z y₀ κ 0 V₀ d₀ (fun x y => x = z ∧ |y-y₀| ≤ r) e
  right₁ : Side y₀ z κ 0 U₁ c₁ (fun x y => y = z ∧ |x-y₀| ≤ r) f
  right₀ : Side y₀ z κ 1 U₀ c₀ (fun x y => y = z ∧ |x-y₀| ≤ r) f
  value : S.P = Adjacent.poly z y₀
  row₁ : S.l₁ = fun i => m*num z y₀ 1 i
  row₀ : S.l₀ = fun i => m*num z y₀ 0 i
  col₁ : S.r₁ = fun i => m*num y₀ z 0 i
  col₀ : S.r₀ = fun i => m*num y₀ z 1 i
  main₁ : e₁*|Adjacent.poly z y₀|+(1+e₁)*dP ≤ S.s₁
  main₀ : e₀*|Adjacent.poly z y₀|+(1+e₀)*dP ≤ S.s₀
  fst₁ : θ₁*V₁+(m+θ₁)*d₁ ≤ S.p₁
  fst₀ : θ₀*V₀+(m+θ₀)*d₀ ≤ S.p₀
  snd₁ : θ₁*U₁+(m+θ₁)*c₁ ≤ S.q₁
  snd₀ : θ₀*U₀+(m+θ₀)*c₀ ≤ S.q₀
  cost₁ : (1+e₁)*(|Adjacent.poly z y₀|+dP)+0.0102*((m+θ₁)*(V₁+d₁)+(m+θ₁)*(U₁+c₁)) ≤ S.k₁
  cost₀ : (1+e₀)*(|Adjacent.poly z y₀|+dP)+0.0102*((m+θ₀)*(V₀+d₀)+(m+θ₀)*(U₀+c₀)) ≤ S.k₀

theorem move_value {x w ε P Q d : ℝ} (hw : 0 ≤ w) (hx : |x-w| ≤ ε*w) (hd : |P-Q| ≤ d) :
    |x*P-w*Q| ≤ w*(ε*|Q|+(1+ε)*d) ∧ |x*P| ≤ w*((1+ε)*(|Q|+d)) := by
  have hq : |x| ≤ w*(1+ε) := by
    have := abs_sub_abs_le_abs_sub x w
    rw [abs_of_nonneg hw] at this
    linarith only [this,hx]
  have hp : |P| ≤ |Q|+d := by
    have := abs_sub_abs_le_abs_sub P Q
    linarith only [this,hd]
  constructor
  · rw [show x*P-w*Q = (x-w)*Q+x*(P-Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right hx (abs_nonneg Q)
    have h₂ := mul_le_mul hq hd (abs_nonneg _) ((abs_nonneg _).trans hq)
    linarith only [h₁,h₂]
  rw [abs_mul]
  exact (mul_le_mul hq hp (abs_nonneg _) ((abs_nonneg _).trans hq)).trans_eq (by ring)

theorem two_parts {F a b c d x y u v : ℝ} (hF : 0 < F) (h₁ : |a-c| ≤ u) (h₂ : |b-d| ≤ v)
    (hx : x = F*(a+b)) (hy : y = F*(c+d)) : |x-y| ≤ F*(u+v) := by
  rw [hx,hy,show F*(a+b)-F*(c+d) = F*((a-c)+(b-d)) by ring,abs_mul,abs_of_pos hF]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hF.le

theorem Facts.fits {S : Site} {r z y₀ : ℝ} {e f : ℕ → ℝ} {L e₁ e₀ dP m ρ θ₁ θ₀ κ : ℝ}
    {V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀ : ℝ}
    (h : Facts S r z y₀ e f L e₁ e₀ dP m ρ θ₁ θ₀ κ V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀) :
    S.Fits r z y₀ := by
  intro μ ξ _ _ hμ hξ y t hy
  have hμ' : Narrow μ 0.011 := ⟨hμ.strip,hμ.zero,hμ.variance.trans (by norm_num)⟩
  have hξ' : Narrow ξ 0.011 := ⟨hξ.strip,hξ.zero,hξ.variance.trans (by norm_num)⟩
  have hr := (abs_nonneg _).trans hy
  have hL0 : 0 ≤ L := le_trans (by positivity) h.drift
  have he₁ : 0 ≤ e₁ := le_trans (by positivity) h.grow₁
  have he₀ : 0 ≤ e₀ := le_trans (by positivity) h.grow₀
  set a := exp t*E z with hadef
  have ha : 0 < a := mul_pos (Real.exp_pos _) (E_pos _)
  obtain ⟨hw₁,hw₀⟩ := weights ha hy h.drift h.small h.grow₁ h.grow₀
  have hp₁ := (W1_pos ha (E_pos y₀)).le
  have hp₀ := (W0_pos ha (E_pos y₀)).le
  have hF := front_pos t
  obtain ⟨hs₁,hs₀⟩ := scale_split z y t
  have hs := scale_total z y t
  rw [←hadef] at hs₁ hs₀ hs
  set x₁ := W1 a (E y) with hx₁
  set x₀ := W0 a (E y) with hx₀
  set b₁ := W1 a (E y₀) with hb₁
  set b₀ := W0 a (E y₀) with hb₀
  have hn := normalizer_range hμ' hξ' z y t
  set N := normalizer μ ξ z y t with hNdef
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) hn.1
  have hnr := h.norm y N hy hn
  have hc : |correction μ ξ z y| ≤ κ :=
    (correction_size hμ' hξ' (size_ok (h.left₁.rem z y ⟨rfl,hy⟩ 1 (by norm_num)) hμ)
      (size_ok (h.left₁.rem z y ⟨rfl,hy⟩ 2 (by norm_num)) hμ)
      (size_ok (h.right₁.rem y z ⟨rfl,hy⟩ 1 (by norm_num)) hξ)
      (size_ok (h.right₁.rem y z ⟨rfl,hy⟩ 2 (by norm_num)) hξ)).trans (h.cross y hy)
  set c := correction μ ξ z y with hcdef
  obtain ⟨m₁,n₁⟩ := move_value hp₁ hw₁ (h.slope y hy)
  obtain ⟨m₀,n₀⟩ := move_value hp₀ hw₀ (h.slope y hy)
  obtain ⟨l₁,i₁⟩ := h.left₁.part zero_le_one ⟨rfl,hy⟩ hc hμ hN h.mid hnr hp₁ he₁ hw₁ h.mix₁ h.fst₁ le_rfl
  obtain ⟨l₀,i₀⟩ := h.left₀.part le_rfl ⟨rfl,hy⟩ hc hμ hN h.mid hnr hp₀ he₀ hw₀ h.mix₀ h.fst₀ le_rfl
  obtain ⟨r₁,j₁⟩ := h.right₁.part le_rfl ⟨rfl,hy⟩ hc hξ hN h.mid hnr hp₁ he₁ hw₁ h.mix₁ h.snd₁ le_rfl
  obtain ⟨r₀,j₀⟩ := h.right₀.part zero_le_one ⟨rfl,hy⟩ hc hξ hN h.mid hnr hp₀ he₀ hw₀ h.mix₀ h.snd₀ le_rfl
  have hleft : centerScale z y t*leftFactor μ ξ z y t = front t*
      (x₁/N*(leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 1+c)+
       x₀/N*(leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 0+c)) := by
    have hh : centerScale z y t*leftFactor μ ξ z y t =
        ((centerScale z y t*centerMass z y t)*
          (leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 1+c)+
        (centerScale z y t*(1-centerMass z y t))*
          (leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 0+c))/N := by
      unfold leftFactor principal leading
      rw [←hcdef,←hNdef]
      ring
    rw [hh,hs₁,hs₀]
    ring
  have hright : centerScale z y t*rightFactor μ ξ z y t = front t*
      (x₁/N*(leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 0+c)+
       x₀/N*(leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 1+c)) := by
    have hh : centerScale z y t*rightFactor μ ξ z y t =
        ((centerScale z y t*centerMass z y t)*
          (leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 0+c)+
        (centerScale z y t*(1-centerMass z y t))*
          (leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 1+c))/N := by
      unfold rightFactor principal leading
      rw [←hcdef,←hNdef]
      ring
    rw [hh,hs₁,hs₀]
    ring
  have hmain : centerScale z y t*Adjacent.poly z y = front t*(x₁*Adjacent.poly z y+x₀*Adjacent.poly z y) := by
    rw [hs];ring
  refine ⟨?_,?_,?_,?_⟩
  · refine (two_parts hF m₁ m₀ hmain (by rw [h.value];ring)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h.main₁ hp₁) (mul_le_mul_of_nonneg_left h.main₀ hp₀)) hF.le)
  · refine two_parts hF l₁ l₀ hleft ?_
    rw [h.row₁,h.row₀,mix_add,mix_smul _ _ _ b₁,mix_smul _ _ _ b₀]
  · refine two_parts hF r₁ r₀ hright ?_
    rw [h.col₁,h.col₀,mix_add,mix_smul _ _ _ b₁,mix_smul _ _ _ b₀]
  rw [price_decomposition hμ' hξ',show z+y-z = y by ring,mul_add,mul_add]
  have t₀ : |centerScale z y t*Adjacent.poly z y| ≤
      front t*(b₁*((1+e₁)*(|Adjacent.poly z y₀|+dP))+b₀*((1+e₀)*(|Adjacent.poly z y₀|+dP))) := by
    rw [hmain,abs_mul,abs_of_pos hF]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add n₁ n₀)) hF.le
  have t₁ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add i₁ i₀)) hF.le
  have t₂ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add j₁ j₀)) hF.le
  rw [←abs_of_pos hF,←abs_mul,abs_of_pos hF,←hleft] at t₁
  rw [←abs_of_pos hF,←abs_mul,abs_of_pos hF,←hright] at t₂
  have hv₁ : rawMoment μ 2 ∈ Icc (0:ℝ) 0.0102 := ⟨raw_pos μ,hμ.variance⟩
  have hv₂ : rawMoment ξ 2 ∈ Icc (0:ℝ) 0.0102 := ⟨raw_pos ξ,hξ.variance⟩
  have t₃ : |centerScale z y t*(rawMoment μ 2*leftFactor μ ξ z y t)| ≤
      0.0102*|centerScale z y t*leftFactor μ ξ z y t| := by
    rw [mul_left_comm,abs_mul,abs_of_nonneg hv₁.1]
    exact mul_le_mul_of_nonneg_right hv₁.2 (abs_nonneg _)
  have t₄ : |centerScale z y t*(rawMoment ξ 2*rightFactor μ ξ z y t)| ≤
      0.0102*|centerScale z y t*rightFactor μ ξ z y t| := by
    rw [mul_left_comm,abs_mul,abs_of_nonneg hv₂.1]
    exact mul_le_mul_of_nonneg_right hv₂.2 (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have u₁ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h.cost₁ hp₁)
    (mul_le_mul_of_nonneg_left h.cost₀ hp₀)) hF.le
  linarith only [t₀,t₁,t₂,t₃,t₄,u₁]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/- Source module: E17ColInt -/
@[expose] public section

/-! E.17, force columns: the integers of one ordinate `z = Z/50`, `y₀ = S/1000`, `r = R/1000`,
`G = 20*Z+S`. Signed values are exact; error terms are naturals in units of `2^-24`. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- `c^n*hermite n (x/c)` with `q = c^2`. -/
def herm (x q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | n+2 => x*herm x q (n+1)-((n:ℤ)+1)*q*herm x q n

theorem herm_eq (x c : ℤ) (hc : (c:ℝ) ≠ 0) (n : ℕ) :
    (herm x (c^2) n:ℝ) = (c:ℝ)^n*hermite n (x/c) ∧
    (herm x (c^2) (n+1):ℝ) = (c:ℝ)^(n+1)*hermite (n+1) (x/c) := by
  induction n with
  | zero =>
    constructor
    · simp [herm,hermite]
    simp only [herm,hermite,zero_add,pow_one]
    field_simp
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show herm x (c^2) (n+1+1) = x*herm x (c^2) (n+1)-((n:ℤ)+1)*c^2*herm x (c^2) n from rfl,
      show hermite (n+1+1) ((x:ℝ)/c) = (x/c)*hermite (n+1) (x/c)-((n:ℝ)+1)*hermite n (x/c) from rfl]
    push_cast
    rw [ih.1,ih.2]
    field_simp
    try ring

def hz (Z : ℤ) (n : ℕ) : ℤ := herm Z 2500 n
def hs (S : ℤ) (n : ℕ) : ℤ := herm S 1000000 n
theorem hz_eq (Z : ℤ) (n : ℕ) : hermite n ((Z:ℝ)/50) = (hz Z n:ℝ)/50^n := by
  have h := (herm_eq Z 50 (by norm_num) n).1
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast h.symm
theorem hs_eq (S : ℤ) (n : ℕ) : hermite n ((S:ℝ)/1000) = (hs S n:ℝ)/1000^n := by
  have h := (herm_eq S 1000 (by norm_num) n).1
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast h.symm

theorem abs_cast (x : ℤ) : ((x.natAbs:ℕ):ℝ) = |(x:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]
theorem hz_abs (Z : ℤ) (n : ℕ) : |hermite n ((Z:ℝ)/50)| = ((hz Z n).natAbs:ℝ)/50^n := by
  rw [hz_eq,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 50^n)]
theorem hs_abs (S : ℤ) (n : ℕ) : |hermite n ((S:ℝ)/1000)| = ((hs S n).natAbs:ℝ)/1000^n := by
  rw [hs_eq,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 1000^n)]

def rdN (R : ℕ) (S : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => R*(n+1)*((hs S n).natAbs+rdN R S n)
theorem rdN_eq (R : ℕ) (S : ℤ) (n : ℕ) :
    rad ((R:ℝ)/1000) ((S:ℝ)/1000) n = (rdN R S n:ℝ)/1000^n := by
  induction n with
  | zero => simp [rad,rdN]
  | succ n ih =>
    rw [rad_succ,ih,hs_abs,rdN,pow_succ]
    push_cast
    ring

/-- Quotient in units `2^-24`, rounded up. -/
def up24 (n d : ℕ) : ℕ := n*16777216/d+1
theorem up24_ok (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ (up24 n d:ℝ)/16777216 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hd' (by norm_num),mul_comm (up24 n d:ℝ)]
  unfold up24
  have h := (Nat.lt_mul_div_succ (n*16777216) hd).le
  exact_mod_cast h
theorem up24_le {x : ℝ} {n d : ℕ} (hd : 0 < d) (h : x ≤ (n:ℝ)/d) :
    x ≤ (up24 n d:ℝ)/16777216 := h.trans (up24_ok n hd)

section
variable (R : ℕ) (G Z S : ℤ)
def Pz : ℤ := G*(Z*S-50000)
def dPz : ℕ := R*(Z*(S+G)-50000).natAbs+Z.natAbs*R^2
def Xz : ℤ := S^2-1000000
def dXz : ℕ := R*(2*S.natAbs+R)
def Yz : ℤ := Z^2-2500
/-- Numerators: `β` is 0 or 1. -/
def Lz (β : ℤ) (i : ℕ) : ℤ := hz Z (i+3)*Xz S+20*S*hz Z (i+4)-β*(Pz G Z S*hz Z (i+2))
def Rz (β : ℤ) (i : ℕ) : ℤ := 20*Yz Z*hs S (i+3)+Z*hs S (i+4)-β*(Pz G Z S*hs S (i+2))
def dLz (β i : ℕ) : ℕ := (hz Z (i+3)).natAbs*dXz R S+20*R*(hz Z (i+4)).natAbs+
  β*(dPz R G Z S*(hz Z (i+2)).natAbs)
def dRz (β i : ℕ) : ℕ := 20*(Yz Z).natAbs*rdN R S (i+3)+Z.natAbs*rdN R S (i+4)+
  β*(dPz R G Z S*((hs S (i+2)).natAbs+rdN R S (i+2))+(Pz G Z S).natAbs*rdN R S (i+2))
end

def wL (f : ℕ → ℕ) : ℕ := 60000000*f 0+200000*f 1+500*f 2+f 3
def wR (f : ℕ → ℕ) : ℕ := 480000000000*f 0+80000000*f 1+10000*f 2+f 3
theorem wL_eq (f : ℕ → ℕ) (c : ℝ) : wt (fun i => (f i:ℝ)/50^i/c) = (wL f:ℝ)/(960*125000*c) := by
  unfold wt wL
  push_cast
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  field_simp
  try ring
theorem wR_eq (f : ℕ → ℕ) (c : ℝ) : wt (fun i => (f i:ℝ)/1000^i/c) = (wR f:ℝ)/(960*1000000000*c) := by
  unfold wt wR
  push_cast
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  field_simp
  try ring

section
variable {R : ℕ} {G Z S : ℤ} (hG : G = 20*Z+S)
include hG

theorem Pz_eq : Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000) = (Pz G Z S:ℝ)/50000000 := by
  have h : (G:ℝ) = 20*Z+S := by exact_mod_cast hG
  unfold Adjacent.poly Pz
  push_cast
  rw [h]
  ring
theorem Pz_abs : |Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)| = ((Pz G Z S).natAbs:ℝ)/50000000 := by
  rw [Pz_eq hG,abs_div,abs_cast];norm_num

theorem dPz_ok {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)| ≤ (dPz R G Z S:ℝ)/50000000 := by
  have h : (G:ℝ) = 20*Z+S := by exact_mod_cast hG
  have he : Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000) =
      (y-(S:ℝ)/1000)*(((Z*(S+G)-50000:ℤ):ℝ)/50000)+(Z:ℝ)/50*(y-(S:ℝ)/1000)^2 := by
    unfold Adjacent.poly
    push_cast
    rw [h]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_div,abs_div,←abs_cast,←abs_cast Z]
  have h₁ := mul_le_mul_of_nonneg_right hy
    (show 0 ≤ ((Z*(S+G)-50000:ℤ).natAbs:ℝ)/50000 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    (show 0 ≤ (Z.natAbs:ℝ)/50 by positivity)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 50000),abs_of_pos (by norm_num : (0:ℝ) < 50)]
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  unfold dPz
  push_cast
  ring

theorem Lz_eq {β : ℤ} (i : ℕ) : num ((Z:ℝ)/50) ((S:ℝ)/1000) β i =
    (Lz G Z S β i:ℝ)/50^i/125000000000 := by
  unfold num Lz Xz
  rw [Pz_eq hG,hz_eq,hz_eq,hz_eq,pow_add,pow_add,pow_add]
  push_cast
  field_simp
  try ring

theorem Rz_eq {β : ℤ} (i : ℕ) : num ((S:ℝ)/1000) ((Z:ℝ)/50) β i =
    (Rz G Z S β i:ℝ)/1000^i/50000000000000 := by
  unfold num Rz Yz
  rw [poly_comm,Pz_eq hG,hs_eq,hs_eq,hs_eq,pow_add,pow_add,pow_add]
  push_cast
  field_simp
  try ring
end

theorem square_move {R : ℕ} {S : ℤ} {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |y^2-((S:ℝ)/1000)^2| ≤ (dXz R S:ℝ)/1000000 := by
  have he : y^2-((S:ℝ)/1000)^2 = (y-(S:ℝ)/1000)*(2*((S:ℝ)/1000)+(y-(S:ℝ)/1000)) := by ring
  rw [he,abs_mul]
  have h₁ : |2*((S:ℝ)/1000)+(y-(S:ℝ)/1000)| ≤ 2*(S.natAbs:ℝ)/1000+(R:ℝ)/1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [hy]
  refine (mul_le_mul hy h₁ (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold dXz
  push_cast
  ring

theorem abs_three {a b c x y z : ℝ} (h₁ : |a| ≤ x) (h₂ : |b| ≤ y) (h₃ : |c| ≤ z) :
    |a+b-c| ≤ x+y+z := by
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

section
variable {R : ℕ} {G Z S : ℤ} (hG : G = 20*Z+S) {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000)
include hG hy

theorem dLz_ok (β i : ℕ) :
    |num ((Z:ℝ)/50) y β i-num ((Z:ℝ)/50) ((S:ℝ)/1000) β i| ≤ (dLz R G Z S β i:ℝ)/50^i/125000000000 := by
  have he : num ((Z:ℝ)/50) y β i-num ((Z:ℝ)/50) ((S:ℝ)/1000) β i =
      hermite (i+3) ((Z:ℝ)/50)*(y^2-((S:ℝ)/1000)^2)+hermite (i+4) ((Z:ℝ)/50)*(y-(S:ℝ)/1000)-
      (β:ℝ)*((Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*
        hermite (i+2) ((Z:ℝ)/50)) := by
    unfold num
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (square_move hy) (abs_nonneg (hermite (i+3) ((Z:ℝ)/50)))
  have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg (hermite (i+4) ((Z:ℝ)/50)))
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dPz_ok hG hy)
    (abs_nonneg (hermite (i+2) ((Z:ℝ)/50)))) (Nat.cast_nonneg (α:=ℝ) β)
  rw [←abs_mul] at h₁ h₂
  rw [←abs_mul,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β)] at h₃
  refine (abs_three h₁ h₂ h₃).trans (le_of_eq ?_)
  rw [hz_abs,hz_abs,hz_abs,pow_add,pow_add,pow_add]
  unfold dLz
  push_cast
  field_simp
  try ring

theorem dRz_ok (β i : ℕ) :
    |num y ((Z:ℝ)/50) β i-num ((S:ℝ)/1000) ((Z:ℝ)/50) β i| ≤
      (dRz R G Z S β i:ℝ)/1000^i/50000000000000 := by
  have hr : (0:ℝ) ≤ (R:ℝ)/1000 := by positivity
  have hb := fun n => hermite_ball hr n y hy
  have he : num y ((Z:ℝ)/50) β i-num ((S:ℝ)/1000) ((Z:ℝ)/50) β i =
      (hermite (i+3) y-hermite (i+3) ((S:ℝ)/1000))*(((Z:ℝ)/50)^2-1)+
      (hermite (i+4) y-hermite (i+4) ((S:ℝ)/1000))*((Z:ℝ)/50)-
      (β:ℝ)*((Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*hermite (i+2) y+
        Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)*(hermite (i+2) y-hermite (i+2) ((S:ℝ)/1000))) := by
    unfold num
    rw [poly_comm y,poly_comm ((S:ℝ)/1000)]
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (hb (i+3)) (abs_nonneg (((Z:ℝ)/50)^2-1))
  have h₂ := mul_le_mul_of_nonneg_right (hb (i+4)) (abs_nonneg ((Z:ℝ)/50))
  have h₄ : |hermite (i+2) y| ≤ |hermite (i+2) ((S:ℝ)/1000)|+rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2) := by
    have := abs_sub_abs_le_abs_sub (hermite (i+2) y) (hermite (i+2) ((S:ℝ)/1000))
    linarith only [this,hb (i+2)]
  have h₅ : |(Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*hermite (i+2) y+
        Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)*(hermite (i+2) y-hermite (i+2) ((S:ℝ)/1000))| ≤
      (dPz R G Z S:ℝ)/50000000*(|hermite (i+2) ((S:ℝ)/1000)|+rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2))+
      ((Pz G Z S).natAbs:ℝ)/50000000*rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul];exact mul_le_mul (dPz_ok hG hy) h₄ (abs_nonneg _) (by positivity)
    rw [abs_mul,Pz_abs hG]
    exact mul_le_mul_of_nonneg_left (hb (i+2)) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) β)
  rw [←abs_mul] at h₁ h₂
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β)] at h₃
  refine (abs_three h₁ h₂ h₃).trans (le_of_eq ?_)
  have hY : |((Z:ℝ)/50)^2-1| = ((Yz Z).natAbs:ℝ)/2500 := by
    rw [abs_cast,show ((Z:ℝ)/50)^2-1 = (Yz Z:ℝ)/2500 by unfold Yz;push_cast;ring,abs_div]
    norm_num
  have hZ : |(Z:ℝ)/50| = (Z.natAbs:ℝ)/50 := by rw [abs_div,abs_cast];norm_num
  rw [hY,hZ,hs_abs,rdN_eq,rdN_eq,rdN_eq,pow_add,pow_add,pow_add]
  unfold dRz
  push_cast
  field_simp
  try ring
end
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/- Source module: E17ColSum -/
@[expose] public section

/-! E.17, force columns: the sum over the ordinates of a block and the ordinates left out. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem hermite_crude {x : ℝ} (hx : |x| ≤ 14.5) : ∀ n, n ≤ 7 →
    |hermite n x| ≤ 17.5^n ∧ |hermite (n+1) x| ≤ 17.5^(n+1) := by
  intro n
  induction n with
  | zero => intro _;constructor <;> simp only [hermite] <;> norm_num;linarith only [hx]
  | succ n ih =>
    intro hn
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨h₂,?_⟩
    have hn' : (n:ℝ)+1 ≤ 7 := by exact_mod_cast hn
    have hp : (0:ℝ) ≤ 17.5^n := by positivity
    rw [show hermite (n+1+1) x = x*hermite (n+1) x-((n:ℝ)+1)*hermite n x from rfl]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
    have h₃ := mul_le_mul hx h₂ (abs_nonneg _) (by norm_num)
    have h₄ := mul_le_mul hn' h₁ (abs_nonneg _) (by norm_num)
    rw [pow_succ] at h₃
    rw [pow_succ,pow_succ]
    linarith only [h₃,h₄,hp]

theorem hermite_crude' {x : ℝ} (hx : |x| ≤ 14.5) {n : ℕ} (hn : n ≤ 8) : |hermite n x| ≤ 17.5^n := by
  rcases Nat.lt_or_ge n 8 with h|h
  · exact (hermite_crude hx n (by omega)).1
  obtain rfl : n = 8 := by omega
  exact (hermite_crude hx 7 le_rfl).2

theorem exp_seven : exp 7 ≤ 1100 := by
  have h := Real.exp_one_lt_d9.le
  have h' := pow_le_pow_left₀ (Real.exp_pos 1).le h 7
  rw [←Real.exp_nat_mul] at h'
  norm_num at h' ⊢
  linarith only [h']

theorem rem_crude {x : ℝ} (hx : |x| ≤ 14) {k : ℕ} (hk : k ≤ 2) : Rem k x (17.5^(k+6)*1100/11520) := by
  intro v hv
  have h₁ : |x-v| ≤ 14.5 := (abs_sub _ _).trans (by linarith only [hx,hv])
  have h₂ := hermite_crude' h₁ (n:=k+6) (by omega)
  have h₃ : exp (v*x-v^2/2) ≤ 1100 := by
    refine (Real.exp_le_exp.mpr ?_).trans exp_seven
    have h₄ := mul_le_mul hv hx (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at h₄
    have h₅ := le_abs_self (v*x)
    have h₆ := sq_nonneg v
    linarith only [h₄,h₅,h₆]
  unfold Adjacent.translated
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul h₂ h₃ (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))

theorem size_crude {x : ℝ} (hx : |x| ≤ 14) {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ}
    (hn : Narrow ν V) : |momentCoef ν 0 x| ≤ 2.8e6 ∧ |momentCoef ν 1 x| ≤ 4.82e7 ∧
      |momentCoef ν 2 x| ≤ 8.42e8 := by
  have h : ∀ n, n ≤ 7 → |hermite n x| ≤ 17.5^n := fun n hn =>
    hermite_crude' (hx.trans (by norm_num)) (by omega)
  have h₀ := size_ok (rem_crude hx (k:=0) (by norm_num)) hn
  have h₁ := size_ok (rem_crude hx (k:=1) (by norm_num)) hn
  have h₂ := size_ok (rem_crude hx (k:=2) (by norm_num)) hn
  have a₂ := h 2 (by norm_num)
  have a₃ := h 3 (by norm_num)
  have a₄ := h 4 (by norm_num)
  have a₅ := h 5 (by norm_num)
  have a₆ := h 6 (by norm_num)
  have a₇ := h 7 (by norm_num)
  simp only [size,wt,Nat.zero_add,Nat.reduceAdd] at h₀ h₁ h₂
  norm_num at a₂ a₃ a₄ a₅ a₆ a₇ h₀ h₁ h₂ ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [h₀,a₂,a₃,a₄,a₅]
  · linarith only [h₁,a₃,a₄,a₅,a₆]
  linarith only [h₂,a₄,a₅,a₆,a₇]

theorem poly_crude {x y : ℝ} (hx : |x| ≤ 14) (hy : |y| ≤ 14) : |Adjacent.poly x y| ≤ 5516 := by
  unfold Adjacent.poly
  rw [abs_mul]
  have h₁ : |x+y| ≤ 28 := (abs_add_le _ _).trans (by linarith only [hx,hy])
  have h₂ : |x*y-1| ≤ 197 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_one]
    have := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    linarith only [this]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem lead_crude {x y α : ℝ} (hx : |x| ≤ 14) (hy : |y| ≤ 14) (hα : α ∈ Icc (0:ℝ) 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (hn : Narrow ν V) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) α| ≤ 4e10 := by
  obtain ⟨h₀,h₁,h₂⟩ := size_crude hx hn
  have hp := poly_crude hx hy
  have hq : |y^2-1| ≤ 197 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_one]
    have := mul_le_mul hy hy (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hα' : |α| ≤ 1 := by rw [abs_of_nonneg hα.1];exact hα.2
  unfold leading
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have a₁ := mul_le_mul h₁ hq (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul h₂ hy (abs_nonneg _) (by norm_num)
  have a₃ := mul_le_mul (mul_le_mul hp hα' (abs_nonneg _) (by norm_num)) h₀ (abs_nonneg _) (by norm_num)
  norm_num at a₁ a₂ a₃ ⊢
  linarith only [a₁,a₂,a₃]

theorem factor_crude {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) {z s : ℝ} (t : ℝ) (hz : |z| ≤ 14) (hs : |s| ≤ 14) :
    |leftFactor ρ ξ z s t| ≤ 4.6e14 ∧ |rightFactor ρ ξ z s t| ≤ 4.6e14 := by
  obtain ⟨_,a₁,a₂⟩ := size_crude hz h
  obtain ⟨_,b₁,b₂⟩ := size_crude hs k
  have hc := correction_size h k a₁ a₂ b₁ b₂
  have hn := (normalizer_range h k z s t).1
  have hα := (center_mass z s t).1
  have hl := lead_crude hz hs hα h
  have hr := lead_crude hs hz (α:=1-centerMass z s t) ⟨by linarith only [hα.2],by linarith only [hα.1]⟩ k
  have hN : (0:ℝ) < normalizer ρ ξ z s t := lt_of_lt_of_le (by norm_num) hn
  unfold leftFactor rightFactor principal
  constructor
  · rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
    refine (abs_add_le _ _).trans ?_
    norm_num at hc hl hn ⊢
    linarith only [hc,hl,hn]
  rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (abs_add_le _ _).trans ?_
  norm_num at hc hr hn ⊢
  linarith only [hc,hr,hn]

theorem scale_crude (z s t : ℝ) :
    centerScale z s t ≤ front t*(exp t*E z) ∧ centerScale z s t ≤ front t*E s := by
  have ha : 0 < exp t*E z := mul_pos (Real.exp_pos _) (E_pos _)
  have hb := E_pos s
  have hF := (front_pos t).le
  rw [scale_total]
  have he : W1 (exp t*E z) (E s)+W0 (exp t*E z) (E s) = (exp t*E z)*E s/(exp t*E z+E s) := by
    unfold W1 W0
    field_simp
  rw [he]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ hF
  · rw [div_le_iff₀ (by positivity)]
    have := mul_pos ha ha
    linarith only [this]
  rw [div_le_iff₀ (by positivity)]
  have := mul_pos hb hb
  linarith only [this]

theorem E_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ |y|) : E y ≤ E x := by
  unfold E
  rw [Real.exp_le_exp,←sq_abs y]
  have := mul_le_mul h h hx (abs_nonneg _)
  linarith only [this]

theorem exp_power (n : ℕ) : exp (-(n:ℝ)) ≤ 0.3678794412^n := by
  have h := Real.exp_neg_one_lt_d9.le
  have h' := pow_le_pow_left₀ (Real.exp_pos (-1)).le h n
  rw [←Real.exp_nat_mul] at h'
  rwa [show -(n:ℝ) = (n:ℝ)*(-1) by ring]

theorem tail_far : E 11.5 ≤ 2.3e-29 ∧ E 10.98 ≤ 9e-27 := by
  have h₁ := exp_power 66
  have h₂ := exp_power 60
  constructor
  · refine (Real.exp_le_exp.mpr ?_).trans (h₁.trans (by norm_num))
    norm_num
  refine (Real.exp_le_exp.mpr ?_).trans (h₂.trans (by norm_num))
  norm_num

/-- Total of the ordinates left out, in units of `front t`. -/
def tailMass (t : ℝ) := 1.6e-11*exp t+7e-9

theorem far_term {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.0102) (k : Narrow ξ 0.0102) {z y : ℝ} (t : ℝ) (hz : |z| ≤ 14) (hy : |y| ≤ 14)
    (hf : 11.5 ≤ |z| ∨ 10.98 ≤ |y|) :
    |centerScale z y t*Adjacent.poly z y| ≤ front t*(tailMass t/1401) ∧
    |centerScale z y t*leftFactor ρ ξ z y t| ≤ front t*(tailMass t/1401) ∧
    |centerScale z y t*rightFactor ρ ξ z y t| ≤ front t*(tailMass t/1401) ∧
    |chordPrice ρ ξ (z+y) t z| ≤ front t*(tailMass t/1401) := by
  have h' : Narrow ρ 0.011 := ⟨h.strip,h.zero,h.variance.trans (by norm_num)⟩
  have k' : Narrow ξ 0.011 := ⟨k.strip,k.zero,k.variance.trans (by norm_num)⟩
  have hw := (center_mass z y t).2
  have hF := front_pos t
  have ht := Real.exp_pos t
  have hs : centerScale z y t ≤ front t*(2.3e-29*exp t+9e-27) := by
    obtain ⟨h₁,h₂⟩ := scale_crude z y t
    obtain ⟨h₃,h₄⟩ := tail_far
    rcases hf with hf|hf
    · refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
      have := mul_le_mul_of_nonneg_left ((E_mono (by norm_num) hf).trans h₃) ht.le
      linarith only [this]
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
    have := (E_mono (by norm_num) hf).trans h₄
    linarith only [this,ht]
  have key : ∀ X, |X| ≤ 4.6e14 → |centerScale z y t*X| ≤ front t*(tailMass t/1401)*0.95 := by
    intro X hX
    rw [abs_mul,abs_of_pos hw]
    refine (mul_le_mul hs hX (abs_nonneg _) (by positivity)).trans ?_
    unfold tailMass
    have h₁ := mul_pos hF ht
    linarith only [h₁,hF]
  have hpos : 0 ≤ front t*(tailMass t/1401) := by unfold tailMass;positivity
  obtain ⟨hl,hr⟩ := factor_crude h' k' t hz hy
  have hp := poly_crude hz hy
  refine ⟨(key _ (hp.trans (by norm_num))).trans (by linarith only [hpos]),(key _ hl).trans
    (by linarith only [hpos]),(key _ hr).trans (by linarith only [hpos]),?_⟩
  rw [price_decomposition h' k',show z+y-z = y by ring]
  refine (key _ ?_).trans (by linarith only [hpos])
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (raw_pos ρ),abs_of_nonneg (raw_pos ξ)]
  have h₁ := mul_le_mul h.variance hl (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul k.variance hr (abs_nonneg _) (by norm_num)
  change rawMoment ρ 2*_ ≤ _ at h₁
  change rawMoment ξ 2*_ ≤ _ at h₂
  norm_num at h₁ h₂ hp ⊢
  linarith only [h₁,h₂,hp]

theorem split_sum {I J : Finset ℤ} (hJ : J ⊆ I) (hc : I.card ≤ 1401) {F T : ℝ} (hF : 0 < F)
    (hT : 0 ≤ T) {f c e : ℤ → ℝ} (h₁ : ∀ n ∈ J, |f n-F*c n| ≤ F*e n)
    (h₂ : ∀ n ∈ I, n ∉ J → |f n| ≤ F*(T/1401)) :
    |∑ n ∈ I, f n-F*∑ n ∈ J, c n| ≤ F*(∑ n ∈ J, e n+T) := by
  have h₃ : |∑ n ∈ J, f n-F*∑ n ∈ J, c n| ≤ F*∑ n ∈ J, e n := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)
  have h₄ : |∑ n ∈ I \ J, f n| ≤ F*T := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn => h₂ n
      (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn).2).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have h₅ : ((I \ J).card:ℝ) ≤ 1401 := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hc
    have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ F*(T/1401) by positivity)
    linarith only [h₆]
  rw [←Finset.sum_sdiff hJ]
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₃
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₄
  exact abs_le.mpr ⟨by linarith only [a₁,b₁],by linarith only [a₂,b₂]⟩

theorem index_card (g : ℝ) : (indexList g).card ≤ 1401 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem mix_sum (u v w : ℝ) (J : Finset ℤ) (f : ℤ → ℕ → ℝ) :
    mix u v w (fun i => ∑ n ∈ J, f n i) = ∑ n ∈ J, mix u v w (f n) := by
  unfold mix
  simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]

/-- A block `|g-g₀| ≤ r` with the ordinates `J` and their data. -/
structure Block (r g₀ : ℝ) (J : Finset ℤ) (S : ℤ → Site) : Prop where
  fits : ∀ n ∈ J, (S n).Fits r (n/50) (g₀-n/50)
  inside : ∀ n ∈ J, n ∈ Finset.Icc (-700:ℤ) 700 ∧ |g₀-n/50|+r ≤ 14
  outside : ∀ n, n ∉ J → 11.5 ≤ |(n:ℝ)/50| ∨ 10.98+r ≤ |g₀-n/50|

/-- Weights of an ordinate. -/
def one (g₀ t : ℝ) (n : ℤ) := W1 (exp t*E (n/50)) (E (g₀-n/50))
def nul (g₀ t : ℝ) (n : ℤ) := W0 (exp t*E (n/50)) (E (g₀-n/50))

theorem Block.sums {r g₀ : ℝ} {J : Finset ℤ} {S : ℤ → Site} (h : Block r g₀ J S)
    {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (hρ : Narrow ρ 0.0102) (hξ : Narrow ξ 0.0102) {g : ℝ} (hg : |g-g₀| ≤ r) (t : ℝ) :
    |staticSum g t-front t*∑ n ∈ J, (one g₀ t n+nul g₀ t n)*(S n).P| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).s₁+nul g₀ t n*(S n).s₀)+tailMass t) ∧
    |leftSum ρ ξ g t-front t*mix (scaledMoment ρ 3) (scaledMoment ρ 4) (scaledMoment ρ 5)
      (fun i => ∑ n ∈ J, (one g₀ t n*(S n).l₁ i+nul g₀ t n*(S n).l₀ i))| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).p₁+nul g₀ t n*(S n).p₀)+tailMass t) ∧
    |rightSum ρ ξ g t-front t*mix (scaledMoment ξ 3) (scaledMoment ξ 4) (scaledMoment ξ 5)
      (fun i => ∑ n ∈ J, (one g₀ t n*(S n).r₁ i+nul g₀ t n*(S n).r₀ i))| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).q₁+nul g₀ t n*(S n).q₀)+tailMass t) ∧
    chordAbs ρ ξ g t ≤ front t*(∑ n ∈ J, (one g₀ t n*(S n).k₁+nul g₀ t n*(S n).k₀)+tailMass t) := by
  have hF := front_pos t
  have hT : 0 ≤ tailMass t := by unfold tailMass;have := Real.exp_pos t;positivity
  have hd : ∀ n : ℤ, |(g-n/50)-(g₀-n/50)| ≤ r := fun n => by
    rw [show (g-n/50)-(g₀-n/50) = g-g₀ by ring];exact hg
  have hJ : J ⊆ indexList g := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := h.inside n hn
    refine Finset.mem_filter.mpr ⟨h₁,?_⟩
    have h₃ := abs_sub_abs_le_abs_sub (g-n/50) (g₀-n/50)
    linarith only [h₂,h₃,hd n]
  have hin : ∀ n ∈ J, (S n).Holds ρ ξ (n/50) (g-n/50) t (exp t*E (n/50)) (E (g₀-n/50)) :=
    fun n hn => h.fits n hn ρ ξ hρ hξ (g-n/50) t (hd n)
  have hout : ∀ n ∈ indexList g, n ∉ J → _ := fun n hn hn' =>
    far_term hρ hξ (z:=n/50) (y:=g-n/50) t (by
      have h₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have h₂ : (-700:ℝ) ≤ n := by exact_mod_cast h₁.1
      have h₃ : (n:ℝ) ≤ 700 := by exact_mod_cast h₁.2
      exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃]⟩)
      (Finset.mem_filter.mp hn).2 (by
        refine (h.outside n hn').imp id fun h₁ => ?_
        have h₃ := abs_sub_abs_le_abs_sub (g₀-n/50) (g-n/50)
        have h₄ := hd n
        rw [abs_sub_comm] at h₄
        linarith only [h₁,h₃,h₄])
  refine ⟨?_,?_,?_,?_⟩
  · exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).main)
      (fun n hn hn' => (hout n hn hn').1)
  · rw [mix_sum]
    exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).left)
      (fun n hn hn' => (hout n hn hn').2.1)
  · rw [mix_sum]
    exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).right)
      (fun n hn hn' => (hout n hn hn').2.2.1)
  have h₁ := split_sum (c:=fun _ => 0) (f:=fun n => |chordPrice ρ ξ g t (n/50)|)
    (e:=fun n => one g₀ t n*(S n).k₁+nul g₀ t n*(S n).k₀) hJ (index_card g) hF hT
    (fun n hn => by
      have := (hin n hn).cost
      rw [show (n:ℝ)/50+(g-n/50) = g by ring] at this
      rw [mul_zero,sub_zero,abs_abs]
      exact this)
    (fun n hn hn' => by
      have := (hout n hn hn').2.2.2
      rw [show (n:ℝ)/50+(g-n/50) = g by ring] at this
      rw [abs_abs]
      exact this)
  rw [Finset.sum_const_zero,mul_zero,sub_zero] at h₁
  exact (le_abs_self _).trans h₁
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
end
end

/- Source module: Main152Aperture_T -/
@[expose] public section

-- the aperture of the signed atlas

/-! Recover the previous width and adjacent gaps from a signed atlas. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {G : Book} {C A : Span} {B : Band} {x u v : Cut} {f : ForceFrame}
    {T : ℝ → ℝ} {a p q m z K g : ℝ}

def LookBehind (G : Book) (A : Span) (K g : ℝ) := ∀ i : ℕ, i<2760 →
  (A.hits (sourceCell i) → (G i).left.hi ≤ K ∧ g ≤ (G i).gap.lo) ∧
  (A.turn.hits (sourceCell i) → (G i).right.hi ≤ K ∧ g ≤ (G i).gap.lo)

theorem LookBehind.read (h : LookBehind G A K g) (ha : A.has u.c) (hu : EitherRay (hit G) u) :
    u.L ≤ K ∧ g ≤ u.g := by
  rcases le_total 0 u.c with hp|hp
  · obtain ⟨i,hi,h₁,h₂⟩ := hu.1 hp
    obtain ⟨h₃,h₄⟩ := (h i hi).1 (ha.meet h₁)
    exact ⟨h₂.2.2.2.2.1.2.trans h₃,h₄.trans h₂.1.1⟩
  obtain ⟨i,hi,h₁,h₂⟩ := hu.2 hp
  obtain ⟨h₃,h₄⟩ := (h i hi).2 (ha.turn.meet h₁)
  exact ⟨h₂.2.2.2.2.2.2.trans h₃,h₄.trans h₂.1.1⟩

def LookAhead (G : Book) (C A : Span) (g : ℝ) :=
  (21 < C.hi → g ≤ 0) ∧
  ∀ i : ℕ, i < 2760 → A.hits (sourceCell i) → g ≤ (G i).gap.lo

theorem LookAhead.read (h : LookAhead G C A g) (hc : C.has x.c) (ha : A.has v.c)
    (hv : x.c ≤ 21 → hit G v) : g ≤ if x.c ≤ 21 then v.g else 0 := by
  split
  · next hp =>
      obtain ⟨i,hi,h₁,h₂⟩ := hv hp
      exact (h.2 i hi (ha.meet h₁)).trans h₂.1.1
  exact h.1 (lt_of_not_ge (fun he => by exact ‹¬ x.c ≤ 21› (hc.2.trans he)))

structure Corner (G : Book) (C : Span) (B : Band) (f : ForceFrame) : Prop where
  source : C.within ⟨f.l,f.h⟩
  gap : B.gap.within ⟨f.g,f.H⟩
  left : B.left.within ⟨f.L,f.U⟩
  right : B.right.within ⟨f.R,f.S⟩
  previous : LookBehind G (C.minus B.left) f.K f.leftGap
  next : LookAhead G C (C.plus B.right) f.rightGap

theorem Corner.hit (h : Corner G C B f) (ht : T ∈ classical.canonical)
    (hc : C.has p) (hb : B.holds (stats T a p q))
    (hl : EitherRay (Sweep.hit G) (stats T (leftN ht a) a p))
    (hr : p ≤ 21 → Sweep.hit G (stats T p q (rightN ht q))) :
    f.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a) (rightGap ht p q) := by
  have h₁ : B.left.has (p-a) := hb.2.2.2.2.1
  have h₂ : B.right.has (q-p) := hb.2.2.2.2.2
  have ha : (C.minus B.left).has a := by
    have h₃ := hc.minus h₁
    rwa [show p-(p-a)=a by ring] at h₃
  have hq : (C.plus B.right).has q := by
    have h₃ := hc.plus h₂
    rwa [show p+(q-p)=q by ring] at h₃
  obtain ⟨hw,hg⟩ := h.previous.read ha hl
  exact ⟨hc.enlarge h.source,hb.1.enlarge h.gap,h₁.enlarge h.left,h₂.enlarge h.right,
    hw,hg,h.next.read (x:=stats T a p q) (v:=stats T p q (rightN ht q)) hc hq hr⟩

def sumsFit (f : ForceFrame) (A : Span) (T : ℝ → ℝ) (a p q : ℝ) :=
  A.lo+f.deducted ≤ mesh T a p q f.b f.j ∧ mesh T a p q f.B f.J ≤ A.hi-f.added

theorem Corner.pressure (h : Corner G C B f) (hs : f.valid)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) (hg : Actual (Sweep.hit G))
    (hz : C.has p) (hb : B.holds (stats T a p q)) (hd : sumsFit f A T a p q) :
    A.has (averageForce classical T p) := by
  obtain ⟨_,hl,_,_,_,hr,_⟩ := hg.neighbors ht ho hc he hw ha hp hq hn hm
  have hh := h.hit ht hz hb hl (fun h₀ => (hr h₀).1)
  have e := ForceFrame.physical ht ho hc he hw ha hp hq hn hm hs hh
  exact ⟨by linarith only [e.1,hd.1],by linarith only [e.2,hd.2]⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! The two half-risk intervals and the two endpoint corrections determine
an interval for the imbalance, including the unrecovered half-risks. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {G : Book} {A B C D : Span} {T : ℝ → ℝ} {a p q c e g z V : ℝ}

def credit (A : Span) (V : ℝ) : Span :=
  ⟨0.04*0.021*A.lo^2,0.04*(0.042*A.hi^2+(0.042-0.021)*V)⟩

theorem credit_bound (hc : z ∈ creditRange classical a p c)
    (hh : A.has |c-meanX classical a p|) (hp : 0 ≤ A.lo)
    (hv : Outer.Debit.Source.variance classical a p ≤ V) : (credit A V).has z := by
  have h₁ := pow_le_pow_left₀ hp hh.1 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hh.2 2
  rw [sq_abs] at h₁ h₂
  unfold creditRange at hc
  refine ⟨?_,?_⟩ <;> dsimp only [credit] <;> linarith only [hc.1,hc.2,h₁,h₂,hv]

def IntervalScale (A B C : Span) :=
  0 < A.lo ∧
  0.08*A.lo*B.lo ≤ C.lo ∧ 0.08*A.hi*B.lo ≤ C.lo ∧
  C.hi ≤ 0.08*A.lo*B.hi ∧ C.hi ≤ 0.08*A.hi*B.hi

theorem IntervalScale.divide (h : IntervalScale A B C) (hg : A.has g)
    (hc : C.has (0.08*g*e)) : B.has e := by
  have hp := mul_pos (by norm_num : (0:ℝ)<0.08) (h.1.trans_le hg.1)
  have h₁ := mul_le_mul_of_nonneg_left hg.1 (by norm_num : (0:ℝ) ≤ 0.08)
  have h₂ := mul_le_mul_of_nonneg_left hg.2 (by norm_num : (0:ℝ) ≤ 0.08)
  have h₃ : 0.08*g*B.lo ≤ C.lo := by
    rcases le_total 0 B.lo with h'|h'
    · exact (mul_le_mul_of_nonneg_right h₂ h').trans h.2.2.1
    exact (mul_le_mul_of_nonpos_right h₁ h').trans h.2.1
  have h₄ : C.hi ≤ 0.08*g*B.hi := by
    rcases le_total 0 B.hi with h'|h'
    · exact h.2.2.2.1.trans (mul_le_mul_of_nonneg_right h₁ h')
    exact h.2.2.2.2.trans (mul_le_mul_of_nonpos_right h₂ h')
  exact ⟨le_of_mul_le_mul_left (h₃.trans hc.1) hp,
    le_of_mul_le_mul_left (hc.2.trans h₄) hp⟩

structure Debit where
  distance : Span
  variance : ℝ
  reflected : Span
  direct : Span

def Debit.cost (w : Debit) := credit w.distance w.variance
def Debit.risk (w : Debit) := w.reflected.plus w.direct
def Debit.test (w : Debit) (T : ℝ → ℝ) (a p c : ℝ) :=
  0 ≤ w.distance.lo ∧ w.distance.has |c-meanX classical a p| ∧
  Outer.Debit.Source.variance classical a p ≤ w.variance ∧
  w.reflected.has (halfPaid (Adjacent.turn (signal T a p) 0)) ∧
  w.direct.has (halfPaid (signal T a p))

variable {w u : Debit}
theorem Debit.test.risk (h : w.test T a p c) : w.risk.has (paidMean T a p) :=
  h.2.2.2.1.plus h.2.2.2.2

theorem Debit.test.cost (h : w.test T a p c) (hz : z ∈ creditRange classical a p c) :
    w.cost.has z := credit_bound hz h.2.1 h.1 h.2.2.1

/-- Combine the two positive halves first, add the omitted remainder
once, then intersect with the independently proved whole-risk cap. -/
def Debit.whole (w : Debit) : Span := ⟨w.risk.lo,min 0.30 (w.risk.hi+0.000118)⟩

theorem Debit.test.whole (h : w.test T a p c) (hv : Window T a p)
    (ht : T ∈ classical.canonical) (ha : 4.2 < T a-leftSignal T a)
    (h₀ : a ≤ 34.5) (hp : 0 ≤ p) (hc : cheap T a p) :
    w.whole.has (R (classical.fit T) (μ T a p)) := by
  have h₁ := hv.mean_residual ht ha h₀ hp hc
  have h₂ := hv.mean_risk ht hc
  rw [shift_mean_risk ht] at h₂
  exact ⟨h.risk.1.trans (sub_nonneg.mp h₁.1),le_min h₂ (by linarith only [h₁.2,h.risk.2])⟩

def score (w u : Debit) :=
  ((u.whole.minus w.whole).plus w.cost).minus u.cost

theorem tie_bounds (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hl : w.test T a p p) (hr : u.test T p q p)
    (hg : A.has (stats T a p q).g) (hi : IntervalScale A B (score w u)) :
    B.has (stats T a p q).e := by
  obtain ⟨l,r⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have h₀ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have h₁ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have h₂ := hl.whole l ht hₐ (hn.1.le.trans hw.2) hw.1 h₀
  have h₃ := hr.whole r ht l.jump hw.2 (hw.1.trans hm.1.le) h₁
  obtain ⟨c',hc',d',hd',_,_,h⟩ := both_ties ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  apply hi.divide hg
  change (score w u).has (0.08*(μ T p q-μ T a p)*(p-(μ T p q+μ T a p)/2))
  rw [add_comm (μ T p q) (μ T a p)]
  unfold μ
  rw [h]
  exact ((h₃.minus h₂).plus (hl.cost hc')).minus (hr.cost hd')

def filtered (d : Mark) :=
  d.gap ∈ Icc (firstCandidate d.row) (lastCandidate d.row) ∧ d.gap ≤ pressureLast d.row

theorem marked_actual (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun x => ∃ d : Mark, d.tracks x ∧ filtered d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,m,j,hi,hj⟩ := pressure_bins ho hc he T ht a p q hw ha hp hq hn hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hi
  refine ⟨⟨i,m,j⟩,⟨⟨h₁,h₂,h₅⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,h₈,hj⟩ <;>
    dsimp [splitCell,gapCell] <;> linarith only [h₃,h₄,h₆,h₇]


end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! Pressure input from two Hermite columns at the lower and upper mass
corners. The outgoing force is derived for the actual policy at each step. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def Stencils (G : Book) (C : Span) (B : Band) (A : Span) :=
  ∃ (f : ForceFrame) (u v : Stencil), Corner G C B f ∧ f.valid ∧ 0 < f.L ∧ 0 < f.R ∧
    u.valid f f.b f.j ∧ v.valid f f.B f.J ∧ (Span.mk (f.pressureLo u) (f.pressureHi v)).within A

variable {G : Book} {C A : Span} {B : Band} {s : Run}
    {T : ℝ → ℝ} {a p q : ℝ} {d : Mark} {k : ℕ}

theorem Stencils.paid (h : Stencils G C B A)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) (hg : Actual (hit G))
    (hz : C.has p) (hb : B.holds (stats T a p q)) :
    A.has (averageForce classical T p) := by
  obtain ⟨f,u,v,hf,hs,hL,hR,hu,hv,hA⟩ := h
  obtain ⟨_,hl,_,_,_,hr,_⟩ := hg.neighbors ht ho hc he hw ha hp hq hn hm
  have hh := hf.hit ht hz hb hl (fun h₀ => (hr h₀).1)
  exact Span.has.enlarge (a:=⟨f.pressureLo u,f.pressureHi v⟩)
    (stencil_force ht ho hc he hw ha hp hq hn hm hs hL hR hh hu hv) hA

def Trial.entrance (t : Trial) (B : Band) (d : Mark) :=
  {t.trim B with gap:=B.gap.clip (gapCell d.gap)}

structure ColumnTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) : Prop where
  first : (t.entrance (G d.row) d).live →
    Stencils G (d.zone k) (t.entrance (G d.row) d) t.first.pressure
  last : 12 ≤ k → ∀ i : ℕ, i<t.count → (t.subpiece (G d.row) d i).live →
    Stencils G (d.zone k) (t.subpiece (G d.row) d i) (t.last i).pressure

def Run.columns (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
      ColumnTests (s.book k) (s.trial k d) k d

def Run.fees (s : Run) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q →
    ∀ k : ℕ, k<20 → Actual (hit (s.book k)) →
    ∀ d : Mark, d.tracks (stats T a p q) → s.admitted d →
    ((s.trial k d).entrance (s.book k d.row) d).holds (stats T a p q) →
    ((s.trial k d).entrance (s.book k d.row) d).off.within (s.trial k d).tie ∨
    ∃ w u : Debit, w.test T a p p ∧ u.test T p q p ∧
      IntervalScale ((s.book k d.row).gap.clip (gapCell d.gap)) (s.trial k d).tie (score w u)



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: E17FeeCards_T -/
@[expose] public section

-- Bodies of two modules on the terms and the sheet of the rank fee, with the imports replaced
-- by their counterparts in this project.

/-! Source distance, source variance and mass-ratio endpoints for the
four directional half-risks. The reflected side uses the actual mass,
without assuming an odd encoder. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Outer (interval_mass_pos) -- the only change to the copied text
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {C L A B D : Span} {W : Band} {a p q b y : ℝ} {w : Debit}

def endMean (p l : ℝ) := p-meanX classical (p-l) p

def debitData (C L : Span) (w : Debit) :=
  0 < L.lo ∧ 0 ≤ w.distance.lo ∧
  w.distance.lo ≤ endMean C.lo L.lo ∧ endMean C.hi L.hi ≤ w.distance.hi ∧
  maxVar C.lo C.hi L.hi ≤ w.variance

theorem left_debit (h : debitData C L w) (hp : C.has p) (hl : L.has (p-a)) :
    0 ≤ w.distance.lo ∧ w.distance.has |p-meanX classical a p| ∧
    Outer.Debit.Source.variance classical a p ≤ w.variance := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have h₅ : a < p := by linarith only [hl.1,h₀]
  have h₆ := (h₀.trans_le hl.1).trans_le hl.2
  have h₇ := mean_moves (p:=classical) rfl (sub_lt_self C.lo h₀) h₅ hp.1
    (by linarith only [hl.1])
  have h₈ := mean_moves (p:=classical) rfl h₅ (sub_lt_self C.hi h₆) hp.2
    (by linarith only [hl.2])
  rw [abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl h₅).2)]
  exact ⟨h₁,⟨h₂.trans h₇,h₈.trans h₃⟩,(source_variance_box hp hl h₀).2.trans h₄⟩

theorem right_debit (h : debitData C.turn L w) (hp : C.has p) (hl : L.has (q-p)) :
    0 ≤ w.distance.lo ∧ w.distance.has |p-meanX classical p q| ∧
    Outer.Debit.Source.variance classical p q ≤ w.variance := by
  have h₀ : p < q := by linarith only [hl.1,h.1]
  have h₁ : L.has (-p- -q) := by rwa [neg_sub_neg]
  have h₂ := left_debit h hp.turn h₁
  rw [reverse_id (p:=classical) rfl h₀,neg_sub_neg,abs_sub_comm,mirror_variance (p:=classical) rfl h₀] at h₂
  exact h₂

/-- A cross-multiplied enclosure of a ratio of nonnegative masses. -/
def QuotientTest (A B D : Span) :=
  0 ≤ D.lo ∧ D.lo*B.hi ≤ A.lo ∧ A.hi ≤ D.hi*B.lo

theorem QuotientTest.paid (h : QuotientTest A B D) (ha : A.has y) (hb : B.has b)
    (hp : 0 < b) (hd : D.live) : D.has (y/b) :=
  ⟨(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hb.2 h.1).trans (h.2.1.trans ha.1)),
    (div_le_iff₀ hp).mpr (ha.2.trans (h.2.2.trans (mul_le_mul_of_nonneg_left hb.1 (h.1.trans hd))))⟩

def behind (C L : Span) : Span :=
  ⟨priorRatio (C.lo-L.lo) C.lo,priorRatio (C.hi-L.hi) C.hi⟩

def ahead (C L : Span) : Span := (Span.mk 1 1).minus (nextFrac C L)

def oddsTest (C : Span) (W : Band) (D : Span) (turn : Bool) :=
  0 ≤ W.left.lo ∧ 0 ≤ W.right.lo ∧ D.live ∧
  if turn then QuotientTest (behind C W.left) (ahead C W.right) D
  else QuotientTest (ahead C W.right) (behind C W.left) D

theorem weight_tail (h : a < p) : weight a p = Q₀ a-Q₀ p := by
  have hs := measureReal_union (μ:=classical.source)
    (show Disjoint (Ioc a p) (Ioi p) from Ioc_disjoint_Ioi_same) measurableSet_Ioi
  rw [Ioc_union_Ioi_eq_Ioi h.le] at hs
  exact eq_sub_of_add_eq hs.symm

theorem mass_spans (hp : C.has p) (hl : L.has (p-a)) (hr : B.has (q-p))
    (hl₀ : 0 ≤ L.lo) (hr₀ : 0 ≤ B.lo) (ha : a < p) (hq : p < q) :
    (behind C L).has (weight a p/Q₀ p) ∧ (ahead C B).has (weight p q/Q₀ p) := by
  rw [weight_tail ha,weight_tail hq,sub_div (Q₀ p),div_self (Geo.tpos classical p).ne']
  exact ⟨prior_box hp hl hl₀,Span.has.minus (a:=⟨1,1⟩) ⟨le_rfl,le_rfl⟩ (next_box hp hr hr₀)⟩

theorem mass_forward (h : oddsTest C W D false) (hp : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q) :
    0 ≤ D.lo ∧ D.has (weight p q/weight a p) := by
  obtain ⟨hl₀,hr₀,hd,ht⟩ := h
  change QuotientTest (ahead C W.right) (behind C W.left) D at ht
  obtain ⟨h₁,h₂⟩ := mass_spans hp hl hr hl₀ hr₀ ha hq
  have h₃ := ht.paid h₂ h₁ (div_pos (interval_mass_pos classical ha) (Geo.tpos _ _)) hd
  rw [div_div_div_cancel_right₀ (Geo.tpos classical p).ne'] at h₃
  exact ⟨ht.1,h₃⟩

theorem mass_reverse (h : oddsTest C W D true) (hp : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q) :
    0 ≤ D.lo ∧ D.has (weight a p/weight p q) := by
  obtain ⟨hl₀,hr₀,hd,ht⟩ := h
  change QuotientTest (behind C W.left) (ahead C W.right) D at ht
  obtain ⟨h₁,h₂⟩ := mass_spans hp hl hr hl₀ hr₀ ha hq
  have h₃ := ht.paid h₁ h₂ (div_pos (interval_mass_pos classical hq) (Geo.tpos _ _)) hd
  rw [div_div_div_cancel_right₀ (Geo.tpos classical p).ne'] at h₃
  exact ⟨ht.1,h₃⟩

def absentTest (C L : Span) (b : ℝ) :=
  0 ≤ L.lo ∧ 0 ≤ b ∧ (nextFrac C L).hi ≤ b*(1-(nextFrac C L).hi)

theorem mass_absent (h : absentTest C L b) (hp : C.has p) (hl : L.has (q-p)) (hq : p < q) :
    Q₀ q / weight p q ≤ b := by
  have h₁ : Q₀ q/Q₀ p ≤ (nextFrac C L).hi := (next_box hp hl h.1).2
  have h₂ := h₁.trans (h.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) h.2.1))
  rw [show 1-Q₀ q/Q₀ p=weight p q/Q₀ p by
    rw [weight_tail hq,sub_div,div_self (Geo.tpos classical p).ne']] at h₂
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right (Geo.tpos classical p)] at h₂
  exact (div_le_iff₀ (interval_mass_pos classical hq)).mpr h₂

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! A fee certificate uses only earlier books and finitely many checks
of source endpoints and observation strips. All directional risks below
are reconstructed from the policy and its neighboring cuts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 21000000
set_option Elab.async false
set_option autoImplicit false
variable {C L A B D : Span} {W V : Band} {G : Book} {a p q b y m : ℝ}
    {w u : Debit} {T : ℝ → ℝ} {x : Cut} {s : Run}

def ReadBack (G : Book) (C : Span) (V : Band) :=
  ReadBand G C V ∧ ReadBand G C.turn V.reverse

theorem ReadBack.sound (h : ReadBack G C V) (hc : C.has x.c)
    (hu : EitherRay (hit G) x) : V.holds x := by
  rcases le_total 0 x.c with hi|hi
  · exact h.1.sound hc (hu.1 hi)
  have ht := (h.2.sound (x:=mirror x) hc.turn (hu.2 hi)).reverse
  simpa only [Band.reverse,Span.turn,neg_neg] using ht

def feeBeam (C : Span) (W : Band) (direct : Bool) (A : Span) :=
  ∃ D : Span, oddsTest C W D (!direct) ∧ 4.2 ≤ W.gap.lo ∧ (faceCharge W.gap D).within A

theorem beam_toward {Φ : Measure ℝ} (h : feeBeam C W true A) (hc : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q)
    (hg : W.gap.has y) (hf : facingPacket Φ y (weight p q/weight a p)) :
    A.has (halfPaid Φ) := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅⟩ := mass_forward h₁ hc hl hr ha hq
  exact (face_paid hf hg h₂ h₅ h₄).enlarge h₃

theorem beam_return {Φ : Measure ℝ} (h : feeBeam C W false A) (hc : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q)
    (hg : W.gap.has y) (hf : facingPacket Φ y (weight a p/weight p q)) :
    A.has (halfPaid Φ) := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅⟩ := mass_reverse h₁ hc hl hr ha hq
  exact (face_paid hf hg h₂ h₅ h₄).enlarge h₃

def beyondBeam (G : Book) (C : Span) (W : Band) (A : Span) :=
  (∃ b : ℝ, absentTest C W.right b ∧ (outerCharge b).within A) ∨
  (C.hi ≤ 21 ∧ ∃ V : Band, ReadBand G (C.plus W.right) V ∧ feeBeam (C.plus W.right) V true A)

structure Card (G : Book) (C : Span) (W : Band) (w u : Debit) : Prop where
  middle₁ : feeBeam C W true w.direct
  middle₂ : feeBeam C W false u.reflected
  west : ∃ V : Band, ReadBack G (C.minus W.left) V ∧ feeBeam (C.minus W.left) V false w.reflected
  east : beyondBeam G C W u.direct
  left : debitData C W.left w
  right : debitData C.turn W.right u

theorem Card.paid (h : Card G C W w u)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : Actual (hit G)) (hz : C.has p) (hb : W.holds (stats T a p q)) :
    w.test T a p p ∧ u.test T p q p := by
  obtain ⟨_,hu,_,_,_,hv,_⟩ := hs.neighbors ht ho hc he hw ha hp hq hn hm
  obtain ⟨w₀,u₀⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hl : W.left.has (p-a) := hb.2.2.2.2.1
  have hr : W.right.has (q-p) := hb.2.2.2.2.2
  have hga : W.gap.has (μ T p q - μ T a p) := hb.1
  obtain ⟨h₁,h₂,h₃⟩ := twin_packets ht ho hc he hw ha hp hq hn hm
  obtain ⟨hl₁,hl₂,hl₃⟩ := left_debit h.left hz hl
  obtain ⟨hr₁,hr₂,hr₃⟩ := right_debit h.right hz hr
  refine ⟨⟨hl₁,hl₂,hl₃,?_,beam_toward h.middle₁ hz hl hr hn.1 hm.1 hga h₁⟩,
    hr₁,hr₂,hr₃,beam_return h.middle₂ hz hl hr hn.1 hm.1 hga h₂,?_⟩
  · obtain ⟨hm₁,hm₂⟩ := leftN_spec ht a
    obtain ⟨V,hv₁,hv₂⟩ := h.west
    have h₄ : (C.minus W.left).has a := by
      have h₅ := hz.minus hl
      rwa [show p-(p-a)=a by ring] at h₅
    have hv₃ := hv₁.sound h₄ hu
    have h₅ : a ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [hw.1,w₀.width],hn.1.le.trans hw.2⟩
    have h₆ := previous_packet ht ho hc he h₅ hm₁ ha hp hm₂ hn
    exact beam_return hv₂ h₄ hv₃.2.2.2.2.1 hv₃.2.2.2.2.2 hm₂.1 hn.1 hv₃.1 h₆
  rcases h.east with ⟨b,hb₁,hb₂⟩|⟨hc₁,V,hv₁,hv₂⟩
  · exact (outer_paid h₃ (mass_absent hb₁ hz hr hm.1)).enlarge hb₂
  obtain ⟨hn₁,hn₂⟩ := rightN_spec ht q
  have h₄ : (C.plus W.right).has q := by
    have h₅ := hz.plus hr
    rwa [show p+(q-p)=q by ring] at h₅
  have h₅ := hz.2.trans hc₁
  have hv₃ := hv₁.sound h₄ (hv h₅).1
  have h₆ : q ∈ Icc (0:ℝ) 34.5 := ⟨hw.1.trans hm.1.le,by linarith only [h₅,u₀.width]⟩
  have h₇ := (twin_packets ht ho hc he h₆ hp hq hn₁ hm hn₂).1
  exact beam_toward hv₂ h₄ hv₃.2.2.2.2.1 hv₃.2.2.2.2.2 hm.1 hn₂.1 hv₃.1 h₇

def Run.cards (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    let G := s.book k
    let t := s.trial k d
    let W := t.entrance (G d.row) d
    W.live → W.off.within t.tie ∨ ∃ w u, Card G (d.zone k) W w u ∧ IntervalScale W.gap t.tie (score w u)

theorem Run.fees_of_cards (h : s.cards) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) : s.fees := by
  intro T ht a p q hw ha hp hq hn hm k hk hs d hx hd hh
  rcases h k hk d hx.1 hd hh.live with he₁|⟨w,u,hw₁,hu₁⟩
  · exact Or.inl he₁
  apply Or.inr
  exact ⟨w,u,(hw₁.paid ht ho hc he hw ha hp hq hn hm hs (hx.zone k) hh).1,
    (hw₁.paid ht ho hc he hw ha hp hq hn hm hs (hx.zone k) hh).2,hu₁⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: E17LightTie -/
@[expose] public section

/-! E.17, light route: the integer bound of the offset from the tie equation, and its soundness
through `tie_bounds`. The risk of a half line is read from tables whose meaning is `Faced`: a
statement about consecutive jumps of a canonical optimum with a bound for the two variances.
The mass ratio is enclosed with its true extremes `B/j` and `b/J`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G : Book} {T : ℝ → ℝ} {a p q : ℝ} {t : Tabs} {r x y v : ℝ} {Φ : Measure ℝ}

/-! ### Risk tables -/
/-- `Φ` is one of the two facing laws of three consecutive jumps, `y` the gap, `r` the mass
ratio seen from `Φ`, and both cells have variance at most `v`. -/
def Faced (v : ℝ) (Φ : Measure ℝ) (y r : ℝ) : Prop :=
  ∃ T ∈ classical.canonical, ∃ a p q : ℝ, a ∈ jumps T ∧ p ∈ jumps T ∧ q ∈ jumps T ∧
    MatrixProof.Next T a p ∧ MatrixProof.Next T p q ∧ p ∈ Icc (-34.5:ℝ) 34.5 ∧
    y = μ T p q-μ T a p ∧ rawMoment (centered T a p) 2 ≤ v ∧ rawMoment (centered T p q) 2 ≤ v ∧
    ((0 ≤ p ∧ Φ = signal T a p ∧ r = weight p q/weight a p) ∨
      (Φ = Adjacent.turn (signal T p q) 0 ∧ r = weight a p/weight p q))

/-- The packet that the project already bounds: `face_paid` gives table entries. -/
theorem Faced.packet (h : Faced v Φ y r) : facingPacket Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,_,_,h⟩ := h
  have ho := orientations_of_passages all_passages103
  rcases h with ⟨h₀,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (twin_packets ht ho canonical_main later132 ⟨h₀,hw.2⟩ ha hp hq hn hm).1
  exact previous_packet ht ho canonical_main later132 hw ha hp hq hn hm

/-- Every pair of spans that passes `faceCharge` is a risk fact. -/
theorem Faced.paid (h : Faced v Φ y r) {A B : Span} (hg : A.has y) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (faceCharge A B).has (halfPaid Φ) :=
  face_paid h.packet hg hl hr hp

def xr (k : ℤ) (w : ℕ) : ℝ := (k:ℝ)/10+(w:ℝ)/5120
def chordUp (w : ℕ) (f g : ℤ) : ℤ := cup (mix w f g) 512
def chordDn (w : ℕ) (f g : ℤ) : ℤ := (mix w f g)/512

structure RTabs where
  v : ℕ → ℤ
  hi : ℕ → ℤ → ℤ → ℤ
  lo : ℕ → ℤ → ℤ → ℤ

/-- Meaning of the risk tables: class `c` (a variance bound), gap `i/100`, log ratio `k/10`. -/
structure RTabs.OK (t : RTabs) : Prop where
  hi : ∀ (c : ℕ) (i k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (y r : ℝ), Faced (rd (t.v c)) Φ y r →
    (i:ℝ)/100 ≤ y → r ≤ Real.exp (xr k w) →
      halfPaid Φ ≤ rd (chordUp w (t.hi c i k) (t.hi c i (k+1)))
  lo : ∀ (c : ℕ) (i k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (y r : ℝ), Faced (rd (t.v c)) Φ y r →
    y ≤ (i:ℝ)/100 → Real.exp (xr k w) ≤ r →
      rd (chordDn w (t.lo c i k) (t.lo c i (k+1))) ≤ halfPaid Φ

def gdn (z : ℤ) : ℤ := z/20971520
def gup (z : ℤ) : ℤ := cup z 20971520
theorem gdn_le (z : ℤ) : (gdn z:ℝ)/100 ≤ rd z := by
  have h := floor_le (n:=z) (d:=20971520) (by norm_num)
  unfold gdn rd
  push_cast at h
  linarith only [h]
theorem le_gup (z : ℤ) : rd z ≤ (gup z:ℝ)/100 := by
  have h := le_cup (n:=z) (d:=20971520) (by norm_num)
  unfold gup rd
  push_cast at h
  linarith only [h]

/-- A grid point for the ratio `b/j`: `exp (th n w)`. -/
structure Rat where
  n : ℕ
  w : ℕ

theorem th_xr (n w : ℕ) : th n w = xr ((n:ℤ)-20) w := by unfold th tn xr;push_cast;ring
theorem th_turn {n w : ℕ} (hw : w ≤ 512) : -th n w = xr (19-(n:ℤ)) (512-w) := by
  unfold th tn xr
  rw [Nat.cast_sub hw]
  push_cast
  ring

/-- `u` is above every ratio of the frame, `d` below. -/
def ratioTest (t : Tabs) (h h' : Hint) (d u : Rat) : Bool :=
  decide (d.n < 180 ∧ d.w ≤ 512 ∧ u.n < 180 ∧ u.w ≤ 512 ∧
    upx h'.s (upx (t.pu h'.n h'.w) (t.pu h.n h.w)) ≤ dnx h.s (dnx (t.pl u.n u.w) (t.pl u.n u.w)) ∧
    upx h'.s (upx (t.pu d.n d.w) (t.pu d.n d.w)) ≤ dnx h.s (dnx (t.pl h.n h.w) (t.pl h'.n h'.w)))

theorem half_sq (x : ℝ) : Real.exp (x/2)*Real.exp (x/2) = Real.exp x := by
  rw [←Real.exp_add];ring_nf

theorem dn_ok {a b : ℤ} {A B : ℝ} (h₁ : rd a ≤ A) (h₂ : rd b ≤ B) (ha : 0 ≤ rd a) (hB : 0 ≤ B) :
    rd (dn a b) ≤ A*B := (rd_dn a b).trans ((mul_le_mul_of_nonneg_left h₂ ha).trans
      (mul_le_mul_of_nonneg_right h₁ hB))
theorem up_ok {a b : ℤ} {A B : ℝ} (h₁ : A ≤ rd a) (h₂ : B ≤ rd b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*B ≤ rd (up a b) := (mul_le_mul h₁ h₂ hB (hA.trans h₁)).trans (rd_up a b)

theorem dnx_ok {a b : ℤ} {A B : ℝ} (h₁ : rx a ≤ A) (h₂ : rx b ≤ B) (ha : 0 ≤ rx a) (hB : 0 ≤ B) :
    rx (dnx a b) ≤ A*B := (rx_dnx a b).trans ((mul_le_mul_of_nonneg_left h₂ ha).trans
      (mul_le_mul_of_nonneg_right h₁ hB))
theorem upx_ok {a b : ℤ} {A B : ℝ} (h₁ : A ≤ rx a) (h₂ : B ≤ rx b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*B ≤ rx (upx a b) := (mul_le_mul h₁ h₂ hB (hA.trans h₁)).trans (rx_upx a b)

/-- The true mass ratio lies between the two grid points. The extremes are `b/J` and `B/j`. -/
theorem ratio_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} {d u : Rat} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) (h₅ : ratioTest t h h' d u = true) :
    Real.exp (th d.n d.w) ≤ weight a p/weight p q ∧ weight a p/weight p q ≤ Real.exp (th u.n u.w) := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨valid,hit⟩ := frame_ok ok s kn hz h₀ h₁ h₂ h₃ h₄
  have hb := (coefficient_range (pair s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw s.ha s.hp s.hq s.hn s.hm).1 s.hw.2).2
  have h₆ := actual_trace s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw s.ha s.hp s.hq s.hn s.hm
  obtain ⟨B,J⟩ := ForceFrame.costs valid hit hb h₆
  change priorRatio a p ∈ Icc (big h.s h.n h.w) (big h'.s h'.n h'.w) at B
  change 1-ratioQ p q ∈ Icc (small h.s h.n h.w) (small h'.s h'.n h'.w) at J
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  simp only [ratioTest,decide_eq_true_eq] at h₅
  obtain ⟨dn₁,dw,un,uw,e₁,e₂⟩ := h₅
  have hQ : 0 < Q₀ p := Geo.tpos _ _
  have he : weight a p/weight p q = priorRatio a p/(1-ratioQ p q) := by
    have e₃ : 1-ratioQ p q = (Q₀ p-Q₀ q)/Q₀ p := by
      have e₅ : ratioQ p q = Q₀ q/Q₀ p := rfl
      rw [e₅]
      field_simp
    have e₄ : priorRatio a p = (Q₀ a-Q₀ p)/Q₀ p := rfl
    rw [weight_tail s.hn.1,weight_tail s.hm.1,e₃,e₄,div_div_div_cancel_right₀ hQ.ne']
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  have ex (x : ℝ) := Real.exp_pos x
  have pj : 0 < small h.s h.n h.w := mul_pos sp (ex _)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (ex _)
  have pJ : 0 < 1-ratioQ p q := pj.trans_le J.1
  have t₁ : rd h'.s*(Real.exp (th h'.n h'.w/2)*Real.exp (th h.n h.w/2)) ≤ rd h.s*Real.exp (th u.n u.w) := by
    refine (mul_le_mul_of_nonneg_left (upx_ok (ok.pu _ _ hn' hw') (ok.pu _ _ hn hw) (ex _).le (ex _).le) sp'.le).trans ?_
    refine (rd_upx _ _).trans ((rd_mono e₁).trans ((rd_dnx _ _).trans (mul_le_mul_of_nonneg_left ?_ sp.le)))
    rw [←half_sq]
    exact dnx_ok (ok.pl _ _ un uw) (ok.pl _ _ un uw) (ok.pp _ _) (ex _).le
  have t₂ : rd h'.s*Real.exp (th d.n d.w) ≤ rd h.s*(Real.exp (th h.n h.w/2)*Real.exp (th h'.n h'.w/2)) := by
    rw [←half_sq]
    refine (mul_le_mul_of_nonneg_left (upx_ok (ok.pu _ _ dn₁ dw) (ok.pu _ _ dn₁ dw) (ex _).le (ex _).le) sp'.le).trans ?_
    refine (rd_upx _ _).trans ((rd_mono e₂).trans ((rd_dnx _ _).trans (mul_le_mul_of_nonneg_left ?_ sp.le)))
    exact dnx_ok (ok.pl _ _ hn hw) (ok.pl _ _ hn' hw') (ok.pp _ _) (ex _).le
  rw [he]
  constructor
  · rw [le_div_iff₀ pJ]
    refine (mul_le_mul_of_nonneg_left J.2 (ex _).le).trans (le_trans ?_ B.1)
    have h₇ : Real.exp (th h'.n h'.w/2)*Real.exp (-(th h'.n h'.w/2)) = 1 := by
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc Real.exp (th d.n d.w)*small h'.s h'.n h'.w
        = (rd h'.s*Real.exp (th d.n d.w))*Real.exp (-(th h'.n h'.w/2)) := by unfold small;ring
      _ ≤ (rd h.s*(Real.exp (th h.n h.w/2)*Real.exp (th h'.n h'.w/2)))*Real.exp (-(th h'.n h'.w/2)) :=
        mul_le_mul_of_nonneg_right t₂ (ex _).le
      _ = big h.s h.n h.w*(Real.exp (th h'.n h'.w/2)*Real.exp (-(th h'.n h'.w/2))) := by unfold big;ring
      _ = big h.s h.n h.w := by rw [h₇,mul_one]
  rw [div_le_iff₀ pJ]
  refine B.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left J.1 (ex _).le))
  have h₇ : Real.exp (th h.n h.w/2)*Real.exp (-(th h.n h.w/2)) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc big h'.s h'.n h'.w
      = big h'.s h'.n h'.w*(Real.exp (th h.n h.w/2)*Real.exp (-(th h.n h.w/2))) := by rw [h₇,mul_one]
    _ = (rd h'.s*(Real.exp (th h'.n h'.w/2)*Real.exp (th h.n h.w/2)))*Real.exp (-(th h.n h.w/2)) := by unfold big;ring
    _ ≤ (rd h.s*Real.exp (th u.n u.w))*Real.exp (-(th h.n h.w/2)) := mul_le_mul_of_nonneg_right t₁ (ex _).le
    _ = Real.exp (th u.n u.w)*small h.s h.n h.w := by unfold small;ring

/-! ### The two faces of the box -/
/-- A missing lower entry of the table is a very negative number; zero is always a lower bound. -/
theorem floor_nn {z : ℤ} (h : rd z ≤ halfPaid Φ) : rd (max 0 z) ≤ halfPaid Φ := by
  rw [rd_max]
  exact max_le (le_trans (by norm_num [rd]) (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ halfPaid Φ)) h

/-- Risk of `signal T a p` on the positive half line (ratio `j/b`). -/
def face₁ (r : RTabs) (c : ℕ) (g : IS) (d u : Rat) : IS :=
  ⟨max 0 (chordDn (512-u.w) (r.lo c (gup g.hi) (19-u.n)) (r.lo c (gup g.hi) (19-u.n+1))),
    chordUp (512-d.w) (r.hi c (gdn g.lo) (19-d.n)) (r.hi c (gdn g.lo) (19-d.n+1))⟩
/-- Risk of the reflected `signal T p q` on the positive half line (ratio `b/j`). -/
def face₂ (r : RTabs) (c : ℕ) (g : IS) (d u : Rat) : IS :=
  ⟨max 0 (chordDn d.w (r.lo c (gup g.hi) (d.n-20)) (r.lo c (gup g.hi) (d.n-20+1))),
    chordUp u.w (r.hi c (gdn g.lo) (u.n-20)) (r.hi c (gdn g.lo) (u.n-20+1))⟩

theorem faces_ok {r : RTabs} (rk : r.OK) (s : Spot G T a p q) {g : IS} {c : ℕ} {d u : Rat}
    (dw : d.w ≤ 512) (uw : u.w ≤ 512) (hg : g.re.has (μ T p q-μ T a p))
    (hd : Real.exp (th d.n d.w) ≤ weight a p/weight p q)
    (hu : weight a p/weight p q ≤ Real.exp (th u.n u.w))
    (v₁ : rawMoment (centered T a p) 2 ≤ rd (r.v c)) (v₂ : rawMoment (centered T p q) 2 ≤ rd (r.v c)) :
    (face₁ r c g d u).re.has (halfPaid (signal T a p)) ∧
    (face₂ r c g d u).re.has (halfPaid (Adjacent.turn (signal T p q) 0)) := by
  have hw : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (r.v c)) (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) :=
    ⟨T,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw,rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (r.v c)) (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p)
      (weight a p/weight p q) :=
    ⟨T,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw,rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have g₁ := (gdn_le g.lo).trans hg.1
  have g₂ := hg.2.trans (le_gup g.hi)
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have hr : 0 < weight a p/weight p q := div_pos wa wb
  have k₁ : weight p q/weight a p ≤ Real.exp (xr (19-(d.n:ℤ)) (512-d.w)) := by
    rw [wi,←th_turn dw,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd
  have k₂ : Real.exp (xr (19-(u.n:ℤ)) (512-u.w)) ≤ weight p q/weight a p := by
    rw [wi,←th_turn uw,Real.exp_neg]
    exact inv_anti₀ hr hu
  rw [th_xr] at hd hu
  exact ⟨⟨floor_nn (rk.lo c _ _ _ (Nat.sub_le _ _) _ _ _ f₁ g₂ k₂),rk.hi c _ _ _ (Nat.sub_le _ _) _ _ _ f₁ g₁ k₁⟩,
    floor_nn (rk.lo c _ _ _ dw _ _ _ f₂ g₂ hd),rk.hi c _ _ _ uw _ _ _ f₂ g₁ hu⟩

/-! ### The tie -/
/-- Per source interval: the risks of the two outer half lines, the variance class, and tables for
the distance of the cut from the mean of a cell and for the source variance of a cell. -/
structure TC where
  west : IS
  east : IS
  c : ℕ
  loL : ℤ → ℤ
  hiL : ℤ → ℤ
  vaL : ℤ → ℤ
  loR : ℤ → ℤ
  hiR : ℤ → ℤ
  vaR : ℤ → ℤ

structure TC.Num (m : TC) (k : Ctx) : Prop where
  left_lo : ∀ (z : ℤ) (a p : ℝ), k.c.re.has p → a < p → rd z ≤ p-a →
    0 ≤ rd (m.loL z) ∧ rd (m.loL z) ≤ |p-meanX classical a p|
  left_hi : ∀ (z : ℤ) (a p : ℝ), z ≤ k.U₀ → k.c.re.has p → a < p → p-a ≤ rd z →
    |p-meanX classical a p| ≤ rd (m.hiL z) ∧ Outer.Debit.Source.variance classical a p ≤ rd (m.vaL z)
  right_lo : ∀ (z : ℤ) (p q : ℝ), k.c.re.has p → p < q → rd z ≤ q-p →
    0 ≤ rd (m.loR z) ∧ rd (m.loR z) ≤ |p-meanX classical p q|
  right_hi : ∀ (z : ℤ) (p q : ℝ), z ≤ k.S₀ → k.c.re.has p → p < q → q-p ≤ rd z →
    |p-meanX classical p q| ≤ rd (m.hiR z) ∧ Outer.Debit.Source.variance classical p q ≤ rd (m.vaR z)

structure Sided (T : ℝ → ℝ) (a p q : ℝ) (m : TC) : Prop where
  west : m.west.re.has (halfPaid (Adjacent.turn (signal T a p) 0))
  east : m.east.re.has (halfPaid (signal T p q))

def credLo (x : ℤ) : ℤ := (84*dn x x)/100000
def credHi (x v : ℤ) : ℤ := cup (168*up x x+84*v) 100000

theorem credit_ok {x y v : ℤ} {V : ℝ} (hV : V = rd v) :
    rd (credLo x) ≤ (credit ⟨rd x,rd y⟩ V).lo ∧ (credit ⟨rd x,rd y⟩ V).hi ≤ rd (credHi y v) := by
  subst hV
  constructor
  · refine (rd_floor (by norm_num)).trans ?_
    have h := rd_dn x x
    change _ ≤ 0.04*0.021*(rd x)^2
    have e : ((84*dn x x:ℤ):ℝ)/((100000:ℤ)*2097152000) = 0.00084*rd (dn x x) := by unfold rd;push_cast;ring
    rw [e]
    linarith only [h]
  refine le_trans ?_ (rd_cup (by norm_num))
  have h := rd_up y y
  change 0.04*(0.042*(rd y)^2+(0.042-0.021)*rd v) ≤ _
  have e : ((168*up y y+84*v:ℤ):ℝ)/((100000:ℤ)*2097152000) = 0.00168*rd (up y y)+0.00084*rd v := by
    unfold rd;push_cast;ring
  rw [e]
  linarith only [h]

def tieLo (r : RTabs) (m : TC) (Z : IB) (d u : Rat) : ℤ :=
  (face₂ r m.c Z.gap d u).lo+m.east.lo-min 629145600 (m.west.hi+(face₁ r m.c Z.gap d u).hi+247464)
    +credLo (m.loL Z.left.lo)-credHi (m.hiR Z.right.hi) (m.vaR Z.right.hi)
def tieHi (r : RTabs) (m : TC) (Z : IB) (d u : Rat) : ℤ :=
  min 629145600 ((face₂ r m.c Z.gap d u).hi+m.east.hi+247464)-(m.west.lo+(face₁ r m.c Z.gap d u).lo)
    +credHi (m.hiL Z.left.hi) (m.vaL Z.left.hi)-credLo (m.loR Z.right.lo)

/-- Division of the tie value by `0.08*g`. -/
def divLo (g : IS) (s : ℤ) : ℤ := s*26214400000/(if 0 ≤ s then g.hi else g.lo)
def divHi (g : IS) (s : ℤ) : ℤ := cup (s*26214400000) (if 0 ≤ s then g.lo else g.hi)

theorem div_eq {s g : ℤ} (hg : 0 < g) :
    ((s*26214400000:ℤ):ℝ)/(g*2097152000) = rd s/(0.08*rd g) := by
  have h : (0:ℝ) < g := by exact_mod_cast hg
  unfold rd
  push_cast
  field_simp
  ring

theorem scale_ok {g : IS} {l h : ℤ} {C : Span} (g₀ : 0 < g.lo) (g₁ : g.lo ≤ g.hi)
    (hl : rd l ≤ C.lo) (hh : C.hi ≤ rd h) : IntervalScale g.re (IS.mk (divLo g l) (divHi g h)).re C := by
  have p₀ := rd_pos g₀
  have p₁ := rd_pos (g₀.trans_le g₁)
  have pm := rd_mono g₁
  have q₀ : 0 < 0.08*rd g.lo := by positivity
  have q₁ : 0 < 0.08*rd g.hi := by positivity
  have qm : 0.08*rd g.lo ≤ 0.08*rd g.hi := by linarith only [pm]
  have L : 0.08*rd g.lo*rd (divLo g l) ≤ rd l ∧ 0.08*rd g.hi*rd (divLo g l) ≤ rd l := by
    unfold divLo
    split_ifs with hs
    · have h₁ := rd_floor (n:=l*26214400000) (g₀.trans_le g₁)
      rw [div_eq (g₀.trans_le g₁),le_div_iff₀ q₁] at h₁
      have h₂ := rd_nonneg hs
      refine ⟨?_,by linarith only [h₁]⟩
      rcases le_total 0 (rd (l*26214400000/g.hi)) with h₃|h₃
      · nlinarith only [h₁,h₃,qm]
      nlinarith only [h₂,h₃,q₀]
    have h₁ := rd_floor (n:=l*26214400000) g₀
    rw [div_eq g₀,le_div_iff₀ q₀] at h₁
    have h₂ : rd l ≤ 0 := by
      have := rd_mono (not_le.mp hs).le
      simpa only [rd,Int.cast_zero,zero_div] using this
    refine ⟨by linarith only [h₁],?_⟩
    have h₃ : rd (l*26214400000/g.lo) ≤ 0 := by
      by_contra h₄
      nlinarith only [h₁,h₂,not_le.mp h₄,q₀]
    nlinarith only [h₁,h₃,qm]
  have H : rd h ≤ 0.08*rd g.lo*rd (divHi g h) ∧ rd h ≤ 0.08*rd g.hi*rd (divHi g h) := by
    unfold divHi
    split_ifs with hs
    · have h₁ := rd_cup (n:=h*26214400000) g₀
      rw [div_eq g₀,div_le_iff₀ q₀] at h₁
      have h₂ := rd_nonneg hs
      refine ⟨by linarith only [h₁],?_⟩
      have h₃ : 0 ≤ rd (cup (h*26214400000) g.lo) := by
        by_contra h₄
        nlinarith only [h₁,h₂,not_le.mp h₄,q₀]
      nlinarith only [h₁,h₃,qm]
    have h₁ := rd_cup (n:=h*26214400000) (g₀.trans_le g₁)
    rw [div_eq (g₀.trans_le g₁),div_le_iff₀ q₁] at h₁
    have h₂ : rd h ≤ 0 := by
      have := rd_mono (not_le.mp hs).le
      simpa only [rd,Int.cast_zero,zero_div] using this
    refine ⟨?_,by linarith only [h₁]⟩
    rcases le_total 0 (rd (cup (h*26214400000) g.hi)) with h₃|h₃
    · nlinarith only [h₂,h₃,q₀]
    nlinarith only [h₁,h₃,qm]
  exact ⟨p₀,L.1.trans hl,L.2.trans hl,hh.trans H.1,hh.trans H.2⟩

def classTest (r : RTabs) (m : TC) (k : Ctx) : Bool :=
  decide (k.va.hi ≤ r.v m.c ∧ k.vb.hi ≤ r.v m.c)

/-- The integer tie bound of a box is a bound for the actual offset. -/
theorem tie_ok {r : RTabs} (ok : t.OK) (rk : r.OK) (s : Spot G T a p q) {k : Ctx} {m : TC}
    (num : k.Num) (kn : Known s k) (mn : m.Num k) (md : Sided T a p q m) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} {d u : Rat} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) (h₅ : ratioTest t h h' d u = true)
    (h₆ : classTest r m k = true) :
    (IS.mk (divLo Z.gap (tieLo r m Z d u)) (divHi Z.gap (tieHi r m Z d u))).re.has (stats T a p q).e := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨hd,hu⟩ := ratio_ok ok s kn hz h₀ h₁ h₂ h₃ h₄ h₅
  simp only [ratioTest,decide_eq_true_eq] at h₅
  obtain ⟨_,dw,_,uw,_,_⟩ := h₅
  simp only [IB.sane,decide_eq_true_eq] at h₀
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  simp only [classTest,decide_eq_true_eq] at h₆
  have hL : Z.left.re.has (p-a) := hz.2.2.2.2.1
  have hR : Z.right.re.has (q-p) := hz.2.2.2.2.2
  have hG : Z.gap.re.has (μ T p q-μ T a p) := hz.1
  -- variances
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have s₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have s₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  have va := num.left (rd Z.left.lo) (rd Z.left.hi) (rd_mono L₀) (rd_mono U₀) (rd_pos l₀) (rd_mono l₁)
  have vb := num.right (rd Z.right.lo) (rd Z.right.hi) (rd_mono R₀) (rd_mono S₀) (rd_pos r₀) (rd_mono r₁)
  have v₁ : rawMoment (centered T a p) 2 ≤ rd (r.v m.c) :=
    (packet_variances s.ht w s₁ (source_variance_box kn.pos hL (rd_pos l₀))).2.trans
      (va.2.2.trans (rd_mono h₆.1))
  have v₂ : rawMoment (centered T p q) 2 ≤ rd (r.v m.c) := by
    have h₇ := (turned_variances s.ht x s₂ kn.pos hR (rd_pos r₀)).2.trans (vb.2.2.trans (rd_mono h₆.2))
    have he : rawMoment (Adjacent.turn (centered T p q) 0) 2 = rawMoment (centered T p q) 2 := by
      rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
        (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
      simp only [zero_sub,neg_sq,rawMoment]
    rwa [he] at h₇
  obtain ⟨f₁,f₂⟩ := faces_ok rk s dw uw hG hd hu v₁ v₂
  -- the two debits
  let W : Debit := ⟨⟨rd (m.loL Z.left.lo),rd (m.hiL Z.left.hi)⟩,rd (m.vaL Z.left.hi),m.west.re,
    (face₁ r m.c Z.gap d u).re⟩
  let U : Debit := ⟨⟨rd (m.loR Z.right.lo),rd (m.hiR Z.right.hi)⟩,rd (m.vaR Z.right.hi),
    (face₂ r m.c Z.gap d u).re,m.east.re⟩
  have a₁ := mn.left_lo Z.left.lo a p kn.pos s.hn.1 hL.1
  have a₂ := mn.left_hi Z.left.hi a p U₀ kn.pos s.hn.1 hL.2
  have a₃ := mn.right_lo Z.right.lo p q kn.pos s.hm.1 hR.1
  have a₄ := mn.right_hi Z.right.hi p q S₀ kn.pos s.hm.1 hR.2
  have tw : W.test T a p p := ⟨a₁.1,⟨a₁.2,a₂.1⟩,a₂.2,md.west,f₁⟩
  have tu : U.test T p q p := ⟨a₃.1,⟨a₃.2,a₄.1⟩,a₄.2,f₂,md.east⟩
  refine tie_bounds s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm tw tu hG ?_
  have c₁ := credit_ok (x:=m.loL Z.left.lo) (y:=m.hiL Z.left.hi) (v:=m.vaL Z.left.hi) rfl
  have c₂ := credit_ok (x:=m.loR Z.right.lo) (y:=m.hiR Z.right.hi) (v:=m.vaR Z.right.hi) rfl
  have cap : (0.30:ℝ) = rd 629145600 := by norm_num [rd]
  have rem : (0.000118:ℝ) ≤ rd 247464 := by norm_num [rd]
  apply scale_ok (lt_of_lt_of_le (by norm_num) g₀) g₁
  · change _ ≤ rd (face₂ r m.c Z.gap d u).lo+rd m.east.lo-
      min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+0.000118)+(credit _ _).lo-(credit _ _).hi
    unfold tieLo
    rw [rd_sub,rd_add,rd_sub,rd_add,rd_min,rd_add,rd_add,←cap]
    have h₇ : min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+0.000118) ≤
        min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+rd 247464) :=
      min_le_min le_rfl (add_le_add le_rfl rem)
    exact sub_le_sub (add_le_add (sub_le_sub le_rfl h₇) c₁.1) c₂.2
  change min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+0.000118)-
    (rd m.west.lo+rd (face₁ r m.c Z.gap d u).lo)+(credit _ _).hi-(credit _ _).lo ≤ _
  unfold tieHi
  rw [rd_sub,rd_add,rd_sub,rd_add,rd_min,rd_add,rd_add,←cap]
  have h₇ : min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+0.000118) ≤
      min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+rd 247464) :=
    min_le_min le_rfl (add_le_add le_rfl rem)
  exact sub_le_sub (add_le_add (sub_le_sub h₇ le_rfl) c₁.2) c₂.1

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end

/- Source module: E17SharpEdge -/
@[expose] public section

/-! E.17, sharp half-line risk: explicit upper and lower edges for the posterior mean of two narrow
packets at a true gap in a cell and at a one-sided mass ratio. The first-order term `p*y` (share
times gap) is exact; the corrections are proportional to the bound `v` of the two variances. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option autoImplicit false
variable {U V : Measure ℝ} {A : Span}
  {v y z r t s l h f e p m n o x F G D E H a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}

def lone (x : ℝ) := x/(1+x)

theorem lone_range (hx : 0 ≤ x) : 0 ≤ lone x ∧ lone x < 1 := by
  unfold lone
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only)⟩

theorem lone_mono (hx : 0 ≤ x) (hy : x ≤ y) : lone x ≤ lone y := by
  have hp := hx.trans hy
  unfold lone
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hy]

/-- Exact deviation of the pair mean from `p*y`. -/
theorem pair_identity (ho : 0 ≤ o) (h : H*(F+o*G)=D+o*(y*G+E)) :
    (H-lone o*y)*((1-lone o)*F+lone o*G) =
      (1-lone o)*(D-lone o*y*(F-1))+lone o*(E+(1-lone o)*y*(G-1)) := by
  obtain ⟨q,hq⟩ : ∃ q, q = (1+o)⁻¹ := ⟨_,rfl⟩
  have hp : lone o = o*q := by rw [hq];rfl
  have hq' : q*(1+o)=1 := by rw [hq];exact inv_mul_cancel₀ (by positivity)
  have h1 : 1-lone o = q := by rw [hp];linarith only [hq']
  rw [h1,hp]
  linear_combination q*h-o*q*y*G*hq'

theorem prod_below (hs : s ≤ x) (ht : x ≤ t) (c : ℝ) : min (s*c) (t*c) ≤ x*c := by
  rcases le_total 0 c with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hs h)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right ht h)

theorem prod_above (hs : s ≤ x) (ht : x ≤ t) (c : ℝ) : x*c ≤ max (s*c) (t*c) := by
  rcases le_total 0 c with h|h
  · exact (mul_le_mul_of_nonneg_right ht h).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right hs h).trans (le_max_left _ _)

/-- Real-number form of the upper edge. -/
theorem high_real (hv : 0 ≤ v) (hv' : v < 2) (ho : 0 ≤ o) (h' : H*(F+o*G)=D+o*(y*G+E))
    (hF : 1-v/2 ≤ F) (hG : 1-v/2 ≤ G) (hm : 0 ≤ m) (hm' : m ≤ v) (hn : 0 ≤ n) (hn' : n ≤ v)
    (hD : D ≤ a₁*m) (hF' : 1+b₀*m ≤ F) (hE : E ≤ c₁*n) (hG' : G ≤ 1+d₁*n)
    (hf : 0 ≤ f) (hp : f ≤ lone o) (he : lone o ≤ e) (hl : 0 ≤ l) (hy : l ≤ y) (hh : y ≤ h) :
    H ≤ h*e+v/(1-v/2)*(max (a₁-min (l*f*b₀) (h*e*b₀)) 0*(1-f)+max (c₁+h*(1-f)*max d₁ 0) 0*e) := by
  obtain ⟨p₀,p₁⟩ := lone_range ho
  have hw : 0 < 1-v/2 := by linarith only [hv']
  have hi := pair_identity ho h'
  set p := lone o with hpp
  have hq : 0 ≤ 1-p := by linarith only [p₁]
  have y₀ := hl.trans hy
  have h₀ := y₀.trans hh
  set X := max (a₁-min (l*f*b₀) (h*e*b₀)) 0 with hX
  set Y := max (c₁+h*(1-f)*max d₁ 0) 0 with hY
  have X₀ : 0 ≤ X := le_max_right _ _
  have Y₀ : 0 ≤ Y := le_max_right _ _
  have s₁ : l*f ≤ p*y := by rw [mul_comm p];exact mul_le_mul hy hp hf y₀
  have s₂ : p*y ≤ h*e := by rw [mul_comm p];exact mul_le_mul hh he p₀ h₀
  have n₁ : D-p*y*(F-1) ≤ v*X := by
    have k₁ : p*y*(b₀*m) ≤ p*y*(F-1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hF']) (mul_nonneg p₀ y₀)
    have k₂ : a₁-p*y*b₀ ≤ X := le_trans (by linarith only [prod_below s₁ s₂ b₀]) (le_max_left _ _)
    have k₃ := mul_le_mul_of_nonneg_right k₂ hm
    have k₄ := mul_le_mul_of_nonneg_right hm' X₀
    linarith only [hD,k₁,k₃,k₄]
  have n₂ : E+(1-p)*y*(G-1) ≤ v*Y := by
    have k₁ : (1-p)*y*(G-1) ≤ (1-p)*y*(d₁*n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG']) (mul_nonneg hq y₀)
    have k₂ : (1-p)*y*d₁ ≤ h*(1-f)*max d₁ 0 := by
      refine (mul_le_mul_of_nonneg_left (le_max_left d₁ 0) (mul_nonneg hq y₀)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      rw [mul_comm (1-p)]
      exact mul_le_mul hh (by linarith only [hp]) hq h₀
    have k₃ : c₁+(1-p)*y*d₁ ≤ Y := le_trans (by linarith only [k₂]) (le_max_left _ _)
    have k₄ := mul_le_mul_of_nonneg_right k₃ hn
    have k₅ := mul_le_mul_of_nonneg_right hn' Y₀
    linarith only [hE,k₁,k₄,k₅]
  have n₃ : (H-p*y)*((1-p)*F+p*G) ≤ v*(X*(1-f)+Y*e) := by
    rw [hi]
    have k₁ := mul_le_mul_of_nonneg_left n₁ hq
    have k₂ := mul_le_mul_of_nonneg_left n₂ p₀
    have k₃ := mul_le_mul_of_nonneg_left (show 1-p ≤ 1-f by linarith only [hp]) (mul_nonneg hv X₀)
    have k₄ := mul_le_mul_of_nonneg_left he (mul_nonneg hv Y₀)
    linarith only [k₁,k₂,k₃,k₄]
  have hW : 1-v/2 ≤ (1-p)*F+p*G := by
    linarith only [mul_le_mul_of_nonneg_left hF hq,mul_le_mul_of_nonneg_left hG p₀]
  have hS : 0 ≤ v*(X*(1-f)+Y*e) := mul_nonneg hv (add_nonneg
    (mul_nonneg X₀ (by linarith only [hp,p₁])) (mul_nonneg Y₀ (p₀.trans he)))
  have n₄ : H-p*y ≤ v*(X*(1-f)+Y*e)/(1-v/2) := by
    rw [le_div_iff₀ hw]
    rcases le_total (H-p*y) 0 with k|k
    · exact (mul_nonpos_of_nonpos_of_nonneg k hw.le).trans hS
    exact (mul_le_mul_of_nonneg_left hW k).trans n₃
  have n₅ : v/(1-v/2)*(X*(1-f)+Y*e) = v*(X*(1-f)+Y*e)/(1-v/2) := by ring
  rw [n₅]
  linarith only [n₄,s₂]

/-- Real-number form of the lower edge. -/
theorem low_real (hv : 0 ≤ v) (hv' : v < 2) (ho : 0 ≤ o) (h' : H*(F+o*G)=D+o*(y*G+E))
    (hF : 1-v/2 ≤ F) (hG : 1-v/2 ≤ G) (hm : 0 ≤ m) (hm' : m ≤ v) (hn : 0 ≤ n) (hn' : n ≤ v)
    (hD : a₀*m ≤ D) (hF' : F ≤ 1+b₁*m) (hE : c₀*n ≤ E) (hG' : 1+d₀*n ≤ G)
    (hf : 0 ≤ f) (hp : f ≤ lone o) (he : lone o ≤ e) (he' : e ≤ 1)
    (hl : 0 ≤ l) (hy : l ≤ y) (hh : y ≤ h) :
    l*f+v/(1-v/2)*(min (a₀-max (l*f*b₁) (h*e*b₁)) 0*(1-f)+
      min (c₀+min (l*(1-e)*d₀) (h*(1-f)*d₀)) 0*e) ≤ H := by
  obtain ⟨p₀,p₁⟩ := lone_range ho
  have hw : 0 < 1-v/2 := by linarith only [hv']
  have hi := pair_identity ho h'
  set p := lone o with hpp
  have hq : 0 ≤ 1-p := by linarith only [p₁]
  have y₀ := hl.trans hy
  have h₀ := y₀.trans hh
  set X := min (a₀-max (l*f*b₁) (h*e*b₁)) 0 with hX
  set Y := min (c₀+min (l*(1-e)*d₀) (h*(1-f)*d₀)) 0 with hY
  have X₀ : X ≤ 0 := min_le_right _ _
  have Y₀ : Y ≤ 0 := min_le_right _ _
  have s₁ : l*f ≤ p*y := by rw [mul_comm p];exact mul_le_mul hy hp hf y₀
  have s₂ : p*y ≤ h*e := by rw [mul_comm p];exact mul_le_mul hh he p₀ h₀
  have s₃ : l*(1-e) ≤ (1-p)*y := by
    rw [mul_comm (1-p)];exact mul_le_mul hy (by linarith only [he]) (by linarith only [he']) y₀
  have s₄ : (1-p)*y ≤ h*(1-f) := by
    rw [mul_comm (1-p)];exact mul_le_mul hh (by linarith only [hp]) hq h₀
  have n₁ : v*X ≤ D-p*y*(F-1) := by
    have k₁ : p*y*(F-1) ≤ p*y*(b₁*m) :=
      mul_le_mul_of_nonneg_left (by linarith only [hF']) (mul_nonneg p₀ y₀)
    have k₂ : X ≤ a₀-p*y*b₁ := (min_le_left _ _).trans (by linarith only [prod_above s₁ s₂ b₁])
    have k₃ := mul_le_mul_of_nonneg_right k₂ hm
    have k₄ := mul_le_mul_of_nonpos_right hm' X₀
    linarith only [hD,k₁,k₃,k₄]
  have n₂ : v*Y ≤ E+(1-p)*y*(G-1) := by
    have k₁ : (1-p)*y*(d₀*n) ≤ (1-p)*y*(G-1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG']) (mul_nonneg hq y₀)
    have k₃ : Y ≤ c₀+(1-p)*y*d₀ := (min_le_left _ _).trans (by linarith only [prod_below s₃ s₄ d₀])
    have k₄ := mul_le_mul_of_nonneg_right k₃ hn
    have k₅ := mul_le_mul_of_nonpos_right hn' Y₀
    linarith only [hE,k₁,k₄,k₅]
  have n₃ : v*(X*(1-f)+Y*e) ≤ (H-p*y)*((1-p)*F+p*G) := by
    rw [hi]
    have k₁ := mul_le_mul_of_nonneg_left n₁ hq
    have k₂ := mul_le_mul_of_nonneg_left n₂ p₀
    have k₃ := mul_le_mul_of_nonpos_left (show 1-p ≤ 1-f by linarith only [hp])
      (mul_nonpos_of_nonneg_of_nonpos hv X₀)
    have k₄ := mul_le_mul_of_nonpos_left he (mul_nonpos_of_nonneg_of_nonpos hv Y₀)
    linarith only [k₁,k₂,k₃,k₄]
  have hW : 1-v/2 ≤ (1-p)*F+p*G := by
    linarith only [mul_le_mul_of_nonneg_left hF hq,mul_le_mul_of_nonneg_left hG p₀]
  have hS : v*(X*(1-f)+Y*e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg X₀ (by linarith only [hp,p₁]))
    (mul_nonpos_of_nonpos_of_nonneg Y₀ (p₀.trans he)))
  have n₄ : v*(X*(1-f)+Y*e)/(1-v/2) ≤ H-p*y := by
    rw [div_le_iff₀ hw]
    rcases le_total 0 (H-p*y) with k|k
    · exact hS.trans (mul_nonneg k hw.le)
    exact n₃.trans (mul_le_mul_of_nonpos_left hW k)
  have n₅ : v/(1-v/2)*(X*(1-f)+Y*e) = v*(X*(1-f)+Y*e)/(1-v/2) := by ring
  rw [n₅]
  linarith only [n₄,s₁]

/-- Upper edge at the observation `z`: gap in `A`, mass ratio at most `t`, variances at most `v`. -/
def sharpHigh (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  let f := lone (oddsBox A ⟨t,t⟩ z).lo
  let e := lone (oddsBox A ⟨t,t⟩ z).hi
  A.hi*e+v/(1-v/2)*(max (hiA z-min (A.lo*f*loB z) (A.hi*e*loB z)) 0*(1-f)+
    max (hiA (z-A.lo)+A.hi*(1-f)*max (hiB (max (A.hi-z) (z-A.lo))) 0) 0*e)

/-- Lower edge at the observation `z`: gap in `A`, mass ratio at least `t`, variances at most `v`. -/
def sharpLow (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  let f := lone (oddsBox A ⟨t,t⟩ z).lo
  let e := lone (oddsBox A ⟨t,t⟩ z).hi
  let d := loB (max 0 (max (A.lo-z) (z-A.hi)))
  A.lo*f+v/(1-v/2)*(min (loA z-max (A.lo*f*hiB z) (A.hi*e*hiB z)) 0*(1-f)+
    min (loA (z-A.hi)+min (A.lo*(1-e)*d) (A.hi*(1-f)*d)) 0*e)

theorem double_equation (U V : Measure ℝ) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hr : 0 ≤ r) (y z : ℝ) :
    doubleH U V r y z*(ratioF U z+odds r y z*ratioF V (z-y)) =
      ratioD U z+odds r y z*(y*ratioF V (z-y)+ratioD V (z-y)) := by
  rw [doubleH_exact U V hr,D_post U,D_post V]
  ring

theorem double_order [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : r ≤ s) (z : ℝ) :
    doubleH U V r y z ≤ doubleH U V s y z := by
  apply doubleH_mono hr hs
  have h₁ := (hu.strip.mean z).2
  have h₂ := (hv.strip.mean (z-y)).1
  linarith only [h₁,h₂,hy]

theorem double_high [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hv' : v < 2) (hA : A.has y) (hl : 1 ≤ A.lo)
    (hr : 0 ≤ r) (ht : r ≤ t) (hz : 0 ≤ z) : doubleH U V r y z ≤ sharpHigh v A t z := by
  have t₀ := hr.trans ht
  refine (double_order hu hv (hl.trans hA.1) hr ht z).trans ?_
  obtain ⟨m,m₀,m₁,⟨_,hD⟩,hF,_⟩ := likelihood_box hu z
  obtain ⟨n,n₀,n₁,⟨_,hE⟩,_,hG⟩ := likelihood_box hv (z-y)
  rw [abs_of_nonneg hz] at hF
  have ho := odds_range (B:=⟨t,t⟩) hA ⟨le_rfl,le_rfl⟩ t₀ z
  have h₀ : 0 ≤ (oddsBox A ⟨t,t⟩ z).lo := mul_nonneg t₀ (Real.exp_pos _).le
  have h₁ : |z-y| ≤ max (A.hi-z) (z-A.lo) := abs_le.mpr
    ⟨by linarith only [hA.2,le_max_left (A.hi-z) (z-A.lo)],
      (sub_le_sub_left hA.1 _).trans (le_max_right _ _)⟩
  exact high_real hu.pos hv' (odds_nn t₀ _ _) (double_equation U V t₀ y z) (hu.lower z) (hv.lower _)
    m₀ m₁ n₀ n₁ hD hF
    (hE.trans (mul_le_mul_of_nonneg_right (hiA_mono (sub_le_sub_left hA.1 z)) n₀))
    (hG.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hiB_mono (abs_nonneg _) h₁) n₀) 1))
    (lone_range h₀).1 (lone_mono h₀ ho.1) (lone_mono (h₀.trans ho.1) ho.2)
    (zero_le_one.trans hl) hA.1 hA.2

theorem double_low [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hv' : v < 2) (hA : A.has y) (hl : 1 ≤ A.lo)
    (hs : 0 ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) : sharpLow v A s z ≤ doubleH U V r y z := by
  refine le_trans ?_ (double_order hu hv (hl.trans hA.1) hs hr z)
  obtain ⟨m,m₀,m₁,⟨hD,_⟩,_,hF⟩ := likelihood_box hu z
  obtain ⟨n,n₀,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hv (z-y)
  rw [abs_of_nonneg hz] at hF
  have ho := odds_range (B:=⟨s,s⟩) hA ⟨le_rfl,le_rfl⟩ hs z
  have h₀ : 0 ≤ (oddsBox A ⟨s,s⟩ z).lo := mul_nonneg hs (Real.exp_pos _).le
  have h₂ := h₀.trans (ho.1.trans ho.2)
  have h₁ : max 0 (max (A.lo-z) (z-A.hi)) ≤ |z-y| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith only [hA.1] : A.lo-z ≤ -(z-y)) (neg_le_abs _)
    exact (sub_le_sub_left hA.2 _).trans (le_abs_self _)
  exact low_real hu.pos hv' (odds_nn hs _ _) (double_equation U V hs y z) (hu.lower z) (hv.lower _)
    m₀ m₁ n₀ n₁ hD hF
    ((mul_le_mul_of_nonneg_right (loA_mono (sub_le_sub_left hA.2 z)) n₀).trans hE)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (loB_mono (le_max_left _ _) h₁) n₀) 1).trans hG)
    (lone_range h₀).1 (lone_mono h₀ ho.1) (lone_mono (h₀.trans ho.1) ho.2) (lone_range h₂).2.le
    (zero_le_one.trans hl) hA.1 hA.2

theorem sharpHigh_nonneg (hv : 0 ≤ v) (hv' : v < 2) (hl : 0 ≤ A.lo) (hA : A.lo ≤ A.hi) (ht : 0 ≤ t)
    (z : ℝ) : 0 ≤ sharpHigh v A t z := by
  have h₀ : 0 ≤ (oddsBox A ⟨t,t⟩ z).lo := mul_nonneg ht (Real.exp_pos _).le
  have h₁ : 0 ≤ (oddsBox A ⟨t,t⟩ z).hi := mul_nonneg ht (Real.exp_pos _).le
  have h₂ := lone_range h₀
  have h₃ := (lone_range h₁).1
  have h₄ : 0 < 1-v/2 := by linarith only [hv']
  have h₅ : 0 ≤ 1-lone (oddsBox A ⟨t,t⟩ z).lo := by linarith only [h₂.2]
  unfold sharpHigh
  have h₆ := hl.trans hA
  positivity

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: E17SharpPaid -/
@[expose] public section

/-! E.17, sharp half-line risk, steps 2 and 3: the facing packets of three consecutive jumps with a
bound `v` for the two variances, and the enclosure of the half-line risk by finite sums on any
increasing sequence of knots from 0 to 8. The ratio is one-sided, the gap lies in a cell. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ U V ρ ξ : Measure ℝ} {A B : Span} {T S : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
  {a p q v g r t s z D C M N : ℝ}

/-! ### Packets -/
/-- The posterior mean lies between the pair mean minus and plus the two remote terms. -/
def RawFacing (H : ℝ → ℝ) (U V : Measure ℝ) (r g : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) (g+1.65),
    H z ∈ Icc (doubleH U V r g z-8*cab g*Real.exp (-4.2*(z+1.65))/0.9949)
      (doubleH U V r g z+8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949)

def sharpPacket (v : ℝ) (Φ : Measure ℝ) (g r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧ 0 ≤ r ∧
  ∃ U V : Measure ℝ, ∃ _ : IsProbabilityMeasure U, ∃ _ : IsProbabilityMeasure V,
    Narrow U v ∧ Narrow V v ∧ RawFacing (post Φ) U V r g

theorem raw_one [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Four Φ U V ρ ξ g C D M N) (hu : Narrow U 0.0102) (hv : Narrow V 0.0102)
    (hr : ∀ t ≤ 1.65, exterior ρ M D t ≤ 8*Real.exp (4.2*(t-1.65)))
    (hl : ∀ t ≥ -1.65, exterior ξ N C t ≤ 8*Real.exp (-4.2*(t+1.65))) :
    RawFacing (post Φ) U V (D/C) g := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := h.raw hu hv z
  have hc := cab_pos h.gap
  have hp := (doubleP_in U V (div_nonneg h.second.le h.first.le) g z).2.le
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl z (by linarith only [hz.1])) hc)
    (by norm_num : (0:ℝ) ≤ 0.9949)
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hr (z-g) (by linarith only [hz.2])) hc) (by norm_num : (0:ℝ) ≤ 0.9949)
  have h₅ : 0 ≤ cab g*exterior ρ M D (z-g)/0.9949 := div_nonneg
    (mul_nonneg hc (exterior_positive _ h.right h.second _)) (by norm_num)
  have h₆ := mul_le_mul_of_nonneg_right hp h₅
  have e₁ : cab g*(8*Real.exp (-4.2*(z+1.65)))/0.9949 = 8*cab g*Real.exp (-4.2*(z+1.65))/0.9949 := by ring
  have e₂ : cab g*(8*Real.exp (4.2*(z-g-1.65)))/0.9949 = 8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 := by ring
  rw [e₁] at h₃
  rw [e₂] at h₄
  exact ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄,h₆]⟩

theorem raw_facing [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Four Φ U V ρ ξ g C D M N) (hu : Narrow U 0.0102) (hv : Narrow V 0.0102)
    (hr : ∀ t ≤ 1.65, exterior ρ M D t ≤ 8*Real.exp (4.2*(t-1.65)))
    (hl : ∀ t ≥ -1.65, exterior ξ N C t ≤ 8*Real.exp (-4.2*(t+1.65))) :
    RawFacing (post Φ) U V (D/C) g ∧
    RawFacing (post (Adjacent.turn Φ g)) (Adjacent.turn V 0) (Adjacent.turn U 0) (C/D) g := by
  refine ⟨raw_one h hu hv hr hl,raw_one (reversed_four h) (narrow_turn_tight hv)
    (narrow_turn_tight hu) ?_ ?_⟩
  · intro t ht
    rw [exterior_reverse]
    have hm := hl (-t) (by linarith only [ht])
    rwa [show 4.2*(t-1.65) = (-4.2:ℝ)*(-t+1.65) by ring]
  intro t ht
  rw [exterior_reverse]
  have hm := hr (-t) (by linarith only [ht])
  rwa [show (-4.2:ℝ)*(t+1.65) = 4.2*(-t-1.65) by ring]

theorem turn_moment (ν : Measure ℝ) : rawMoment (Adjacent.turn ν 0) 2 = rawMoment ν 2 := by
  rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
    (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
  simp only [zero_sub,neg_sq,rawMoment]

theorem narrow_level (h : Narrow U 0.0102) (hv : rawMoment U 2 ≤ v) : Narrow U v :=
  ⟨h.strip,h.zero,hv⟩

theorem twin_sharp (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    sharpPacket v (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) ∧
    sharpPacket v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have hl := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have hr := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (signal T p q) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (future T p q) :=
    part_probability ht (part_right classical q) _
  letI := w.probability ht
  letI := x.probability ht
  obtain ⟨_,h₁,_,h₂⟩ := w.law_bounds ht hₐ (hn.1.le.trans hw.2) hw.1 hl
  obtain ⟨h₃,_,_,h₄⟩ := x.law_bounds ht w.jump hw.2 (hw.1.trans hm.1.le) hr
  obtain ⟨h₅,h₆⟩ := raw_facing (four_cells ht w x hₐ) (w.narrow ht) (x.narrow ht) h₃ h₁
  rw [signal_reverse ht] at h₆
  have m₁ : 0 < weight a p := interval_mass_pos classical w.order
  have m₂ : 0 < weight p q := interval_mass_pos classical x.order
  refine ⟨⟨inferInstance,h₂,(div_pos m₂ m₁).le,_,_,w.probability ht,x.probability ht,
      narrow_level (w.narrow ht) v₁,narrow_level (x.narrow ht) v₂,h₅⟩,
    inferInstance,?_,(div_pos m₁ m₂).le,Adjacent.turn (centered T p q) 0,Adjacent.turn (centered T a p) 0,
      inferInstance,inferInstance,narrow_level (narrow_turn_tight (x.narrow ht)) ?_,
      narrow_level (narrow_turn_tight (w.narrow ht)) ?_,h₆⟩
  · intro z
    rw [posterior_reverse,abs_neg,←abs_neg z]
    exact h₄ _
  · rwa [turn_moment]
  rwa [turn_moment]

theorem raw_variance (ht : T ∈ classical.canonical) (a b : ℝ) :
    rawMoment (centered T a b) 2 =
      (∫ x in Ioc a b, (T x-μ T a b)^2 ∂classical.source)/weight a b := by
  rw [rawMoment,centered,OneSided.LaterVerified.Restored.part,
    integral_map (ht.1.sig.fun_sub measurable_const).aemeasurable
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,weight,
    Measure.real,div_eq_mul_inv,mul_comm]

theorem moment_mirror (ht : T ∈ classical.canonical) (hs : S ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] S) (h : a < p) :
    rawMoment (centered S (-p) (-a)) 2 = rawMoment (centered T a p) 2 := by
  rw [raw_variance ht,raw_variance hs,weight_mirror h,mirror_mean he h]
  congr 1
  rw [←reverse_int (p:=classical) rfl h (fun x => (T x-μ T a p)^2)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [←hx,flipLaw]
  ring

theorem previous_sharp (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    sharpPacket v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  rcases le_total 0 p with h|h
  · exact (twin_sharp ht ho hc he ⟨h,hw.2⟩ ha hp hq hn hm v₁ v₂).2
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  have h₁ := (twin_sharp hu ho hc he ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)
    (v:=v) (by rwa [moment_mirror ht hu hf hm.1]) (by rwa [moment_mirror ht hu hf hn.1])).1
  rw [signal_mirror ht hu hf hm.1,mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,
    weight_mirror hn.1,weight_mirror hm.1] at h₁
  exact h₁

/-- The general level .0102 holds for all consecutive jumps up to 34.5 on both sides. -/
theorem centered_small (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    rawMoment (centered T a p) 2 ≤ 0.0102 ∧ rawMoment (centered T p q) 2 ≤ 0.0102 := by
  rcases le_total 0 p with h|h
  · obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) ⟨h,hw.2⟩ ha hp hq hn hm
    exact ⟨(w.narrow ht).variance,(x.narrow ht).variance⟩
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  obtain ⟨w,x⟩ := pair hu (ho _ hu).1 (hc _ hu) (he _ hu) ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)
  have h₁ : rawMoment (centered (sideLaw false T) (-q) (-p)) 2 ≤ 0.0102 := (w.narrow hu).variance
  have h₂ : rawMoment (centered (sideLaw false T) (-p) (-a)) 2 ≤ 0.0102 := (x.narrow hu).variance
  rw [moment_mirror ht hu hf hm.1] at h₁
  rw [moment_mirror ht hu hf hn.1] at h₂
  exact ⟨h₂,h₁⟩

/-! ### Edges at every observation -/
theorem cab_order {x y : ℝ} (h : x ≤ y) : cab x ≤ cab y :=
  add_le_add_right (div_le_div_of_nonneg_right (add_le_add_left h _) (by norm_num)) 1

def upEdge (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  if z ≤ A.lo+1.65 then
    sharpHigh v A t z+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 else 2*z+11
def lowEdge (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  if z ≤ A.lo+1.65 then
    max (sharpLow v A t z-8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949) 0 else 0

theorem up_covered (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hr : r ≤ t) (hz : 0 ≤ z) : max (post Φ z) 0 ≤ upEdge v A t z := by
  obtain ⟨_,h₀,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have g₀ : 0 ≤ g := zero_le_one.trans (hl.trans hg.1)
  have hc : cab g ≤ cab A.hi := cab_order hg.2
  have hc' := cab_pos g₀
  unfold upEdge
  split_ifs with h₁
  · have h₂ := (h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩).2
    have h₃ := double_high hu hw hv hg hl r₀ hr hz
    have h₄ : 8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 ≤ 8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
        (Real.exp_le_exp.mpr (by linarith only [hg.1])) (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (hc'.trans hc))) (by norm_num)
    refine max_le (by linarith only [h₂,h₃,h₄]) (add_nonneg ?_ ?_)
    · exact sharpHigh_nonneg hu.pos hv (zero_le_one.trans hl) (hg.1.trans hg.2) (r₀.trans hr) z
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hc'.trans hc)) (Real.exp_pos _).le) (by norm_num)
  have hu' := h₀ z
  rw [abs_of_nonneg hz] at hu'
  exact max_le ((le_abs_self _).trans hu') (by linarith only [hz])

theorem low_covered (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hs : 0 ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) :
    0 ≤ lowEdge v A s z ∧ lowEdge v A s z ≤ max (post Φ z) 0 := by
  obtain ⟨_,h₀,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have hc : cab g ≤ cab A.hi := cab_order hg.2
  unfold lowEdge
  split_ifs with h₁
  · refine ⟨le_max_right _ _,max_le_max ?_ le_rfl⟩
    have h₂ := (h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩).1
    have h₃ := double_low hu hw hv hg hl hs hr hz
    have h₄ : 8*cab g*Real.exp (-4.2*(z+1.65))/0.9949 ≤ 8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.exp_pos _).le) (by norm_num)
    linarith only [h₂,h₃,h₄]
  exact ⟨le_rfl,le_max_right _ _⟩

/-! ### Quadrature on arbitrary knots -/
structure Knots (x : ℕ → ℝ) (n : ℕ) : Prop where
  first : x 0 = 0
  step : ∀ i < n, x i ≤ x (i+1)
  last : x n = 8

theorem Knots.nonneg (h : Knots x n) : ∀ i ≤ n, 0 ≤ x i := by
  intro i
  induction i with
  | zero => intro _;exact h.first.ge
  | succ i ih => intro hi;exact (ih (by omega)).trans (h.step i (by omega))

def cellMass (x : ℕ → ℝ) (i : ℕ) := noise.real (Ioc (x i) (x (i+1)))
def gridUpper (x : ℕ → ℝ) (n : ℕ) (E : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, cellMass x i*(E (x (i+1)))^2+1e-11
def gridLower (x : ℕ → ℝ) (n : ℕ) (E : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, cellMass x i*(E (x i))^2

theorem grid_rows [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n) :
    ∀ k ≤ n, (∫ z in Ioc 0 (x k), posPost Φ z ∂noise) ∈
      Icc (∑ i ∈ Finset.range k, cellMass x i*(max (post Φ (x i)) 0)^2)
        (∑ i ∈ Finset.range k, cellMass x i*(max (post Φ (x (i+1))) 0)^2) := by
  intro k
  induction k with
  | zero => intro _;simp [hx.first]
  | succ k ih =>
      intro hk
      have hs := ih (by omega)
      have h₃ := rectangles Φ (x k) (x (k+1))
      have hf := paid_integrable h
      rw [←Ioc_union_Ioc_eq_Ioc (hx.nonneg k (by omega)) (hx.step k (by omega)),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf.integrableOn hf.integrableOn]
      simp only [Finset.sum_range_succ]
      exact ⟨add_le_add hs.1 h₃.1,add_le_add hs.2 h₃.2⟩

theorem half_split [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    (∫ z in Ioc 0 8, posPost Φ z ∂noise) ≤ halfPaid Φ ∧
    halfPaid Φ ≤ (∫ z in Ioc 0 8, posPost Φ z ∂noise)+1e-11 := by
  have h₁ := paid_integrable h
  have h₂ : 0 ≤ ∫ z in Ioi (8:ℝ), posPost Φ z ∂noise := integral_nonneg fun _ => sq_nonneg _
  have e : halfPaid Φ = (∫ z in Ioc 0 8, posPost Φ z ∂noise)+∫ z in Ioi (8:ℝ), posPost Φ z ∂noise := by
    change (∫ z in Ioi 0, posPost Φ z ∂noise) = _
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 8),setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi h₁.integrableOn h₁.integrableOn]
  rw [e]
  exact ⟨le_add_of_nonneg_right h₂,add_le_add le_rfl (paid_tail h)⟩

theorem grid_upper [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → max (post Φ z) 0 ≤ E z) : halfPaid Φ ≤ gridUpper x n E := by
  have h₁ := (grid_rows h hx n le_rfl).2
  rw [hx.last] at h₁
  refine (half_split h).2.trans (add_le_add (h₁.trans (Finset.sum_le_sum ?_)) le_rfl)
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (hE _ (hx.nonneg _ (Finset.mem_range.mp hi))) 2) measureReal_nonneg

theorem grid_lower [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → 0 ≤ E z ∧ E z ≤ max (post Φ z) 0) : gridLower x n E ≤ halfPaid Φ := by
  have h₁ := (grid_rows h hx n le_rfl).1
  rw [hx.last] at h₁
  refine le_trans (le_trans (Finset.sum_le_sum ?_) h₁) (half_split h).1
  intro i hi
  have h₂ := hE _ (hx.nonneg _ (Finset.mem_range.mp hi).le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.1 h₂.2 2) measureReal_nonneg

/-! ### Step 3 -/
def sharpHi (x : ℕ → ℝ) (n : ℕ) (v : ℝ) (A : Span) (t : ℝ) := gridUpper x n (upEdge v A t)
def sharpLo (x : ℕ → ℝ) (n : ℕ) (v : ℝ) (A : Span) (s : ℝ) := gridLower x n (lowEdge v A s)

theorem sharp_upper (h : sharpPacket v Φ g r) (hv : v < 2) (hx : Knots x n) (hg : A.has g)
    (hl : 1 ≤ A.lo) (hr : r ≤ t) : halfPaid Φ ≤ sharpHi x n v A t := by
  letI := h.1
  exact grid_upper h.2.1 hx fun z hz => up_covered h hv hg hl hr hz

theorem sharp_lower (h : sharpPacket v Φ g r) (hv : v < 2) (hx : Knots x n) (hg : A.has g)
    (hl : 1 ≤ A.lo) (hs : 0 ≤ s) (hr : s ≤ r) : sharpLo x n v A s ≤ halfPaid Φ := by
  letI := h.1
  exact grid_lower h.2.1 hx fun z hz => low_covered h hv hg hl hs hr hz

def even250 (i : ℕ) : ℝ := (i:ℝ)/250
theorem even_knots : Knots even250 2000 :=
  ⟨by norm_num [even250],fun i _ => by unfold even250;push_cast;linarith only,by norm_num [even250]⟩

/-- The sharp counterpart of `faceCharge`, with the 250 knots per unit of the program. -/
def sharpCharge (v : ℝ) (A B : Span) : Span :=
  ⟨sharpLo even250 2000 v A B.lo,sharpHi even250 2000 v A B.hi⟩

theorem sharp_paid (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (sharpCharge v A B).has (halfPaid Φ) :=
  ⟨sharp_lower h hv even_knots hg hl hp hr.1,sharp_upper h hv even_knots hg hl hr.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: E17SharpFaced -/
@[expose] public section

/-! E.17, light route: the sharp half-line risk in the form in which the risk tables read it.
`Faced v Φ y r` (three consecutive jumps of a canonical optimum, both cell variances at most `v`)
gives the sharp packet at the same level `v`, the trivial bounds `0` and `0.3`, and the range of the gap. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {T : ℝ → ℝ} {a p q y r s t v w l h m : ℝ} {Φ : Measure ℝ} {A : Span} {x : ℕ → ℝ} {n : ℕ}

theorem Faced.mono (h : Faced v Φ y r) (hv : v ≤ w) : Faced w Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁,v₂,h⟩ := h
  exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁.trans hv,v₂.trans hv,h⟩

/-- The sharp packet of a facing law, with the same variance level. -/
theorem Faced.sharp (h : Faced v Φ y r) : sharpPacket v Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,h⟩ := h
  have ho := orientations_of_passages all_passages103
  rcases h with ⟨h₀,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (twin_sharp ht ho canonical_main later132 ⟨h₀,hw.2⟩ ha hp hq hn hm v₁ v₂).1
  exact previous_sharp ht ho canonical_main later132 hw ha hp hq hn hm v₁ v₂

/-- The general level .0102 is no restriction. -/
theorem Faced.level (h : Faced v Φ y r) : Faced 0.0102 Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,_,_,h⟩ := h
  obtain ⟨v₁,v₂⟩ := centered_small ht (orientations_of_passages all_passages103) canonical_main later132
    hw ha hp hq hn hm
  exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁,v₂,h⟩

/-- A facing law can always be read at a cut `p ≥ 0`. -/
theorem Faced.right (h : Faced v Φ y r) :
    ∃ T ∈ classical.canonical, ∃ a p q : ℝ, a ∈ jumps T ∧ p ∈ jumps T ∧ q ∈ jumps T ∧
      MatrixProof.Next T a p ∧ MatrixProof.Next T p q ∧ p ∈ Icc (0:ℝ) 34.5 ∧
      y = μ T p q-μ T a p ∧
      ((Φ = signal T a p ∧ r = weight p q/weight a p) ∨
        (Φ = Adjacent.turn (signal T p q) 0 ∧ r = weight a p/weight p q)) := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,_,_,h⟩ := h
  rcases le_total 0 p with h₀|h₀
  · exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,⟨h₀,hw.2⟩,hy,h.imp (fun h => h.2) id⟩
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₂,h₃⟩
  · exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,⟨h₁,hw.2⟩,hy,.inl ⟨h₂,h₃⟩⟩
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  refine ⟨_,hu,-q,-p,-a,hj q hq,hj p hp,hj a ha,mirror_next ht hu hf hm,mirror_next ht hu hf hn,
    ⟨neg_nonneg.mpr h₀,by linarith only [hw.1]⟩,?_,.inl ⟨?_,?_⟩⟩
  · rw [mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,hy]
  · rw [signal_mirror ht hu hf hm.1,h₂]
  rw [weight_mirror hn.1,weight_mirror hm.1,h₃]

theorem Faced.range (h : Faced v Φ y r) : y ∈ Icc (4.2:ℝ) 12.1 := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,_⟩ := h.right
  exact (initial_stats (orientations_of_passages all_passages103) canonical_main later132
    T ht a p q hw ha hp hq hn hm).1

theorem Faced.pos (h : Faced v Φ y r) : 0 < r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h.right
  · exact div_pos (interval_mass_pos classical hm.1) (interval_mass_pos classical hn.1)
  exact div_pos (interval_mass_pos classical hn.1) (interval_mass_pos classical hm.1)

theorem half_nonneg (Φ : Measure ℝ) : 0 ≤ halfPaid Φ := integral_nonneg fun _ => sq_nonneg _

/-- No half-line risk exceeds .3: the default entry of an upper table. -/
theorem Faced.cap (h : Faced v Φ y r) : halfPaid Φ ≤ 0.3 := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,_,h⟩ := h.right
  have ho := orientations_of_passages all_passages103
  have hc := canonical_main
  have he := later132
  obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have h₀ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have h₁ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · have h₂ := (w.mean_residual ht hₐ (hn.1.le.trans hw.2) hw.1 h₀).1
    have h₃ := w.mean_risk ht h₀
    rw [shift_mean_risk ht] at h₃
    have h₄ := half_nonneg (Adjacent.turn (signal T a p) 0)
    unfold paidMean at h₂
    norm_num at h₃ ⊢
    linarith only [h₂,h₃,h₄]
  have h₂ := (x.mean_residual ht w.jump hw.2 (hw.1.trans hm.1.le) h₁).1
  have h₃ := x.mean_risk ht h₁
  rw [shift_mean_risk ht] at h₃
  have h₄ := half_nonneg (signal T p q)
  unfold paidMean at h₂
  norm_num at h₃ ⊢
  linarith only [h₂,h₃,h₄]

theorem Faced.upper (h : Faced v Φ y r) (hv : v < 2) (hx : Knots x n) (hg : A.has y)
    (hl : 1 ≤ A.lo) (hr : r ≤ t) : halfPaid Φ ≤ sharpHi x n v A t := sharp_upper h.sharp hv hx hg hl hr
theorem Faced.lower (h : Faced v Φ y r) (hv : v < 2) (hx : Knots x n) (hg : A.has y)
    (hl : 1 ≤ A.lo) (hs : 0 ≤ s) (hr : s ≤ r) : sharpLo x n v A s ≤ halfPaid Φ :=
  sharp_lower h.sharp hv hx hg hl hs hr

/-- One node of an upper table: gap cells that cover `[l,12.1]`, each with a bound `m`. -/
theorem cells_hi (hv : v < 2) (hc : ∀ y ∈ Icc l 12.1, ∃ (A : Span) (x : ℕ → ℝ) (n : ℕ),
      Knots x n ∧ A.has y ∧ 1 ≤ A.lo ∧ sharpHi x n v A t ≤ m) :
    ∀ (Φ : Measure ℝ) (y r : ℝ), Faced v Φ y r → l ≤ y → r ≤ t → halfPaid Φ ≤ m := by
  intro Φ y r h hl hr
  obtain ⟨A,x,n,hx,hA,ha,hm⟩ := hc y ⟨hl,h.range.2⟩
  exact (h.upper hv hx hA ha hr).trans hm
/-- One node of a lower table: gap cells that cover `[4.2,h]`, each with a bound `m`. -/
theorem cells_lo (hv : v < 2) (hs : 0 ≤ s) (hc : ∀ y ∈ Icc 4.2 h, ∃ (A : Span) (x : ℕ → ℝ) (n : ℕ),
      Knots x n ∧ A.has y ∧ 1 ≤ A.lo ∧ m ≤ sharpLo x n v A s) :
    ∀ (Φ : Measure ℝ) (y r : ℝ), Faced v Φ y r → y ≤ h → s ≤ r → m ≤ halfPaid Φ := by
  intro Φ y r hf hl hr
  obtain ⟨A,x,n,hx,hA,ha,hm⟩ := hc y ⟨hf.range.1,hl⟩
  exact hm.trans (hf.lower hv hx hA ha hs hr)

/-- The two middle laws of three consecutive jumps, from any bound of the two source variances. -/
theorem faced_middle (ht : T ∈ classical.canonical) (hw : p ∈ Icc (-34.5:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    (0 ≤ p → Faced v (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p)) ∧
    Faced v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) :=
  ⟨fun h₀ => ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,.inl ⟨h₀,rfl,rfl⟩⟩,
    T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end

/- Source module: E17RiskCol_T -/
@[expose] public section

/-! E.17, risk tables, step 10: from the cell tests of a column to the statement of `RTabs.OK`.
A row (class, side, `k`) is one packed number with 40-bit entries; entry 0 = no value. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

inductive RT where
  | nil : RT
  | leaf (s m N : ℕ) : RT
  | node (p : ℕ) (a b : RT) : RT

/-- `up` table: no value below `s`, constant above `m`. -/
def leafHi (s m N i : ℕ) : ℕ := cond (Nat.ble s i)
  (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub (cond (Nat.ble i m) i m) s))) 1099511627775) 0
/-- `lo` table: constant below `s`, no value above `m`. -/
def leafLo (s m N i : ℕ) : ℕ := cond (Nat.ble i m)
  (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub i s))) 1099511627775) 0

def RT.at (g : ℕ → ℕ → ℕ → ℕ → ℕ) (t : RT) : ℕ → ℕ → ℕ :=
  RT.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun s m N _ i => g s m N i)
    (fun p _ _ f h k i => cond (Nat.ble p k) (h k i) (f k i)) t

/-- A value of an upper table: `2^48` when there is none. -/
def dHi (x : ℕ) : ℕ := cond (Nat.ble 1 x) x 281474976710656

/-! ### Rows are antitone -/
def rowTest (s m N : ℕ) : Bool := also (Nat.ble s m) (also
  (Nat.ble 1 (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub m s))) 1099511627775))
  (allB (Nat.sub m s) fun t => Nat.ble (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.succ t))) 1099511627775)
    (Nat.land (Nat.shiftRight N (Nat.mul 40 t)) 1099511627775)))
def RT.good (t : RT) : Bool := RT.rec (motive := fun _ => Bool) true (fun s m N => rowTest s m N) (fun _ _ _ a b => also a b) t

def ent (N t : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 40 t)) 1099511627775
theorem ent_le (N t : ℕ) : ent N t ≤ 1099511627775 := Nat.and_le_right

theorem rowTest_anti {s m N : ℕ} (h : rowTest s m N = true) :
    s ≤ m ∧ 1 ≤ ent N (m-s) ∧ ∀ a b : ℕ, a ≤ b → b ≤ m-s → ent N b ≤ ent N a := by
  obtain ⟨h₁,h⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h
  refine ⟨le_of_ble h₁,le_of_ble h₂,?_⟩
  intro a b hab
  induction b,hab using Nat.le_induction with
  | base => intro _;exact le_rfl
  | succ b _ ih => intro hb;exact (le_of_ble (allB_ok h₃ b hb)).trans (ih (by omega))

theorem leafHi_anti {s m N : ℕ} (h : rowTest s m N = true) {a b : ℕ} (hab : a ≤ b) :
    dHi (leafHi s m N b) ≤ dHi (leafHi s m N a) := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv (i : ℕ) (hi : s ≤ i) : leafHi s m N i = ent N (min i m-s) := by
    rw [leafHi,cond_tru (Nat.ble_eq_true_of_le hi)]
    rcases hb : Nat.ble i m with _|_
    · rw [min_eq_right (not_ble hb)];rfl
    rw [min_eq_left (le_of_ble hb)];rfl
  have hp (i : ℕ) (hi : s ≤ i) : dHi (leafHi s m N i) = ent N (min i m-s) := by
    rw [hv i hi,dHi,cond_tru (Nat.ble_eq_true_of_le (h₂.trans (h₃ _ _ (by omega) le_rfl)))]
  rcases ha : Nat.ble s a with _|_
  · have : dHi (leafHi s m N a) = 281474976710656 := by rw [leafHi,cond_false ha];rfl
    rw [this]
    rcases hb : Nat.ble s b with _|_
    · rw [leafHi,cond_false hb];exact le_rfl
    rw [hp b (le_of_ble hb)]
    exact (ent_le _ _).trans (by norm_num)
  have ha := le_of_ble ha
  rw [hp a ha,hp b (ha.trans hab)]
  exact h₃ _ _ (by omega) (by omega)

theorem leafLo_anti {s m N : ℕ} (h : rowTest s m N = true) {a b : ℕ} (hab : a ≤ b) :
    leafLo s m N b ≤ leafLo s m N a := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  rcases hb : Nat.ble b m with _|_
  · rw [leafLo,cond_false hb];exact Nat.zero_le _
  have hb' := le_of_ble hb
  rw [leafLo,cond_tru hb,leafLo,cond_tru (Nat.ble_eq_true_of_le (hab.trans hb'))]
  exact h₃ (a-s) (b-s) (by omega) (by omega)

theorem atHi_anti : ∀ {t : RT}, t.good = true → ∀ (k : ℕ) {a b : ℕ}, a ≤ b →
    dHi (t.at leafHi k b) ≤ dHi (t.at leafHi k a)
  | .nil,_,_,_,_,_ => le_rfl
  | .leaf _ _ _,h,_,_,_,hab => leafHi_anti h hab
  | .node p l r,h,k,a,b,hab => by
    obtain ⟨h₁,h₂⟩ := also_true (show also l.good r.good = true from h)
    change dHi (cond (Nat.ble p k) (r.at leafHi k b) (l.at leafHi k b)) ≤ dHi (cond (Nat.ble p k) (r.at leafHi k a) (l.at leafHi k a))
    cases Nat.ble p k
    · exact atHi_anti h₁ k hab
    exact atHi_anti h₂ k hab
theorem atLo_anti : ∀ {t : RT}, t.good = true → ∀ (k : ℕ) {a b : ℕ}, a ≤ b →
    t.at leafLo k b ≤ t.at leafLo k a
  | .nil,_,_,_,_,_ => le_rfl
  | .leaf _ _ _,h,_,_,_,hab => leafLo_anti h hab
  | .node p l r,h,k,a,b,hab => by
    obtain ⟨h₁,h₂⟩ := also_true (show also l.good r.good = true from h)
    change (cond (Nat.ble p k) (r.at leafLo k b) (l.at leafLo k b)) ≤ (cond (Nat.ble p k) (r.at leafLo k a) (l.at leafLo k a))
    cases Nat.ble p k
    · exact atLo_anti h₁ k hab
    exact atLo_anti h₂ k hab

/-- All rows of a tree for `lo ≤ k < hi`: `P k s m` for each present row. -/
inductive Cols (P : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → RT → Prop
  | nil {a b : ℕ} : Cols P a b .nil
  | leaf {k s m N : ℕ} : P k s m → Cols P k (k+1) (.leaf s m N)
  | node {a p b : ℕ} {l r : RT} : Cols P a p l → Cols P p b r → Cols P a b (.node p l r)

theorem Cols.hi {P : ℕ → ℕ → ℕ → Prop} : ∀ {a b : ℕ} {t : RT}, Cols P a b t → ∀ k, a ≤ k → k < b →
    (∀ i, t.at leafHi k i = 0) ∨ ∃ s m, P k s m ∧ ∀ i < s, t.at leafHi k i = 0
  | _,_,_,.nil,_,_,_ => .inl fun _ => rfl
  | _,_,_,.leaf (k:=k') (s:=s) (m:=m) (N:=N) hp,k,h₁,h₂ => by
    obtain rfl : k = k' := by omega
    refine .inr ⟨s,m,hp,fun i hi => ?_⟩
    change leafHi s m N i = 0
    rw [leafHi,cond_false]
    rcases h : Nat.ble s i with _|_
    · rfl
    exact absurd (le_of_ble h) (not_le.mpr hi)
  | _,_,_,.node (p:=p) (l:=l) (r:=r) hl hr,k,h₁,h₂ => by
    have e (i : ℕ) : (RT.node p l r).at leafHi k i = cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i) := rfl
    rcases h : Nat.ble p k with _|_
    · simp only [e,h,Bool.cond_false]
      refine hl.hi k h₁ ?_
      by_contra h₃
      rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at h
      exact absurd h (by decide)
    simp only [e,h,Bool.cond_true]
    exact hr.hi k (le_of_ble h) h₂
theorem Cols.lo {P : ℕ → ℕ → ℕ → Prop} : ∀ {a b : ℕ} {t : RT}, Cols P a b t → ∀ k, a ≤ k → k < b →
    (∀ i, t.at leafLo k i = 0) ∨ ∃ s m, P k s m ∧ ∀ i, m < i → t.at leafLo k i = 0
  | _,_,_,.nil,_,_,_ => .inl fun _ => rfl
  | _,_,_,.leaf (k:=k') (s:=s) (m:=m) (N:=N) hp,k,h₁,h₂ => by
    obtain rfl : k = k' := by omega
    refine .inr ⟨s,m,hp,fun i hi => ?_⟩
    change leafLo s m N i = 0
    rw [leafLo,cond_false]
    rcases h : Nat.ble i m with _|_
    · rfl
    exact absurd (le_of_ble h) (not_le.mpr hi)
  | _,_,_,.node (p:=p) (l:=l) (r:=r) hl hr,k,h₁,h₂ => by
    have e (i : ℕ) : (RT.node p l r).at leafLo k i = cond (Nat.ble p k) (r.at leafLo k i) (l.at leafLo k i) := rfl
    rcases h : Nat.ble p k with _|_
    · simp only [e,h,Bool.cond_false]
      refine hl.lo k h₁ ?_
      by_contra h₃
      rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at h
      exact absurd h (by decide)
    simp only [e,h,Bool.cond_true]
    exact hr.lo k (le_of_ble h) h₂

/-! ### Classes and columns -/
def vz (c : ℕ) : ℕ := cond (Nat.ble 2 c) 8178893 (cond (Nat.ble 1 c) 13631488 21390951)
def kz (c : ℕ) : ℕ := cond (Nat.ble 2 c) 4296473577 (cond (Nat.ble 1 c) 7170128499 11272508714)
def vR (c : ℕ) : ℝ := (vz c:ℝ)/2097152000

theorem class_ok (c : ℕ) : 0 ≤ vR c ∧ vR c < 2 ∧ vR c/(1-vR c/2)*2^40 ≤ kz c := by
  unfold vR vz kz
  cases Nat.ble 2 c
  · cases Nat.ble 1 c
    all_goals
      simp only [Bool.cond_false,Bool.cond_true]
      norm_num
  simp only [Bool.cond_true]
  norm_num

/-- Upper risk of class `c` at the row `K = k+160`, for all gaps from `a/100`: the value of the tree `t` is a bound. -/
def ColHi (t : RT) (c K a : ℕ) : Prop := ∀ (Φ : Measure ℝ) (y r u : ℝ), sharpPacket (vR c) Φ y r →
  (a:ℝ)/100 ≤ y → y ≤ 12.1 → 0 ≤ u → u ≤ 1 → r ≤ Real.exp (((K:ℝ)-(160:ℕ))/10+u/10) → ∀ i : ℕ, (i:ℝ)/100 ≤ y →
    halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000)

/-- Values at the last gap index of a cell. -/
def atTestHi (t : RT) (K b T₀ T₁ : ℕ) : Bool :=
  also (Nat.ble T₀ (dHi (t.at leafHi K (Nat.pred b)))) (Nat.ble T₁ (dHi (t.at leafHi (Nat.succ K) (Nat.pred b))))

theorem mixR {u a b a' b' : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (ha : a ≤ a') (hb : b ≤ b') :
    (1-u)*(a/2097152000)+u*(b/2097152000) ≤ (1-u)*(a'/2097152000)+u*(b'/2097152000) :=
  add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by norm_num)) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num)) h₀)

theorem below {y : ℝ} {i b : ℕ} (hi : (i:ℝ)/100 ≤ y) (hy : y < (b:ℝ)/100) : i ≤ Nat.pred b := by
  have : (i:ℝ) < b := by linarith only [hi,hy]
  exact Nat.le_pred_of_lt (by exact_mod_cast this)



/-- A value of a lower table: `-2^52` when there is none. -/
def dLo (x : ℕ) : ℤ := cond (Nat.ble 1 x) (Int.ofNat x) (-4503599627370496)
theorem dLo_le {x T : ℕ} (h : x ≤ T) : (dLo x:ℝ) ≤ T := by
  unfold dLo
  cases Nat.ble 1 x
  · simp only [Bool.cond_false]
    push_cast
    exact (by norm_num : (-4503599627370496:ℝ) ≤ 0).trans (Nat.cast_nonneg T)
  simp only [Bool.cond_true,Int.ofNat_eq_coe,Int.cast_natCast]
  exact_mod_cast h

/-- Lower risk of class `c` at the row `K = k+160`, for all gaps up to `b/100`. -/
def ColLo (t : RT) (c K b : ℕ) : Prop := ∀ (Φ : Measure ℝ) (y r u : ℝ), sharpPacket (vR c) Φ y r →
  4.2 ≤ y → y ≤ (b:ℝ)/100 → 0 ≤ u → u ≤ 1 → Real.exp (((K:ℝ)-(160:ℕ))/10+u/10) ≤ r → ∀ i : ℕ, y ≤ (i:ℝ)/100 →
    (1-u)*((dLo (t.at leafLo K i):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) i):ℝ)/2097152000) ≤ halfPaid Φ

def atTestLo (t : RT) (K a T₀ T₁ : ℕ) : Bool :=
  also (Nat.ble (t.at leafLo K a) T₀) (Nat.ble (t.at leafLo (Nat.succ K) a) T₁)



/-! ### Assembly -/
/-- The table of one class and side as a function of the integers `i`, `k`. -/
def valHi (t : RT) (i k : ℤ) : ℤ :=
  cond (Nat.ble 320 (Int.toNat (k+160))) 281474976710656 (Int.ofNat (dHi (t.at leafHi (Int.toNat (k+160)) (Int.toNat i))))
def valLo (t : RT) (i k : ℤ) : ℤ :=
  cond (Nat.ble 320 (Int.toNat (k+160))) (-4503599627370496) (dLo (t.at leafLo (Int.toNat (k+160)) (Int.toNat i)))

/-- The rows of one tree: `P K s m` for all present rows, none at `K = 0`. -/
structure HiOK (t : RT) (c : ℕ) : Prop where
  good : t.good = true
  cols : Cols (fun K s _ => ColHi t c K s) 0 320 t
  zero : ∀ i, t.at leafHi 0 i = 0
structure LoOK (t : RT) (c : ℕ) : Prop where
  good : t.good = true
  cols : Cols (fun K _ m => ColLo t c K m) 0 320 t
  zero : ∀ i, t.at leafLo 0 i = 0

theorem valHi_nonneg (t : RT) (i k : ℤ) : 0 ≤ valHi t i k := by
  unfold valHi
  cases Nat.ble 320 (Int.toNat (k+160))
  · exact Int.ofNat_nonneg _
  norm_num

theorem leafHi_le (s m N i : ℕ) : leafHi s m N i ≤ 281474976710656 := by
  unfold leafHi
  cases Nat.ble s i
  · exact Nat.zero_le _
  exact Nat.and_le_right.trans (by norm_num)
theorem atHi_le : ∀ (t : RT) (k i : ℕ), t.at leafHi k i ≤ 281474976710656
  | .nil,_,_ => Nat.zero_le _
  | .leaf s m N,_,i => leafHi_le s m N i
  | .node p l r,k,i => by
    change (cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i)) ≤ _
    cases Nat.ble p k
    · exact atHi_le l k i
    exact atHi_le r k i
theorem dHi_le {x : ℕ} (h : x ≤ 281474976710656) : dHi x ≤ 281474976710656 := by
  unfold dHi
  cases Nat.ble 1 x
  · exact le_rfl
  exact h

/-- One upper node or chord: either the value is the trivial one, or it is a bound. -/
theorem hi_cell {t : RT} {c : ℕ} (o : HiOK t c) {Φ : Measure ℝ} {y r u : ℝ} (hp : sharpPacket (vR c) Φ y r)
    (hy : y ≤ 12.1) {i k : ℤ} (hi : (i:ℝ)/100 ≤ y) (y0 : 0 ≤ y) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hr : r ≤ Real.exp ((k:ℝ)/10+u/10)) :
    valHi t i k = 281474976710656 ∨ halfPaid Φ ≤ (1-u)*((valHi t i k:ℝ)/2097152000)+u*((valHi t i (k+1):ℝ)/2097152000) := by
  have hi' : ((Int.toNat i:ℕ):ℝ)/100 ≤ y := by
    rcases le_total 0 i with h|h
    · have : ((Int.toNat i:ℕ):ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg h
      rw [this];exact hi
    rw [Int.toNat_of_nonpos h];simpa using y0
  rcases hb : Nat.ble 320 (Int.toNat (k+160)) with _|_
  swap
  · left;rw [valHi,hb];rfl
  have hk : Int.toNat (k+160) < 320 := by
    by_contra h₃
    rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at hb
    exact absurd hb (by decide)
  have e₁ : valHi t i k = Int.ofNat (dHi (t.at leafHi (Int.toNat (k+160)) (Int.toNat i))) := by rw [valHi,hb];rfl
  rcases le_or_gt k (-160) with h₀|h₀
  · left
    rw [e₁,Int.toNat_of_nonpos (by omega),o.zero];rfl
  have hK : ((Int.toNat (k+160):ℕ):ℤ) = k+160 := Int.toNat_of_nonneg (by omega)
  have hK' : Int.toNat (k+1+160) = Int.toNat (k+160)+1 := by omega
  rcases o.cols.hi _ (Nat.zero_le _) hk with h|⟨s,m,hc,hs⟩
  · left;rw [e₁,h];rfl
  rcases lt_or_ge (Int.toNat i) s with h|h
  · left;rw [e₁,hs _ h];rfl
  right
  have hKr : ((Int.toNat (k+160):ℕ):ℝ) = k+160 := by exact_mod_cast hK
  have hs' : (s:ℝ)/100 ≤ y := le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)) hi'
  have key := hc Φ y r u hp hs' hy u0 u1 (by rw [hKr];push_cast;rwa [add_sub_cancel_right]) _ hi'
  refine key.trans (mixR u0 u1 ?_ ?_)
  · rw [e₁];exact le_of_eq (by simp)
  rw [valHi,hK']
  rcases Nat.ble 320 (Int.toNat (k+160)+1) with _|_
  · exact le_of_eq (by simp)
  have := dHi_le (atHi_le t (Int.toNat (k+160)+1) (Int.toNat i))
  rw [Bool.cond_true]
  exact_mod_cast this

theorem lo_cell {t : RT} {c : ℕ} (o : LoOK t c) {Φ : Measure ℝ} {y r u : ℝ} (hp : sharpPacket (vR c) Φ y r)
    (hy : 4.2 ≤ y) {i k : ℤ} (hi : y ≤ (i:ℝ)/100) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hr : Real.exp ((k:ℝ)/10+u/10) ≤ r) :
    valLo t i k = -4503599627370496 ∨ (1-u)*((valLo t i k:ℝ)/2097152000)+u*((valLo t i (k+1):ℝ)/2097152000) ≤ halfPaid Φ := by
  have i₀ : 0 ≤ i := by
    have : (0:ℝ) ≤ i := by linarith only [hi,hy]
    exact_mod_cast this
  have hi' : y ≤ ((Int.toNat i:ℕ):ℝ)/100 := by
    have : ((Int.toNat i:ℕ):ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg i₀
    rw [this];exact hi
  rcases hb : Nat.ble 320 (Int.toNat (k+160)) with _|_
  swap
  · left;rw [valLo,hb];rfl
  have hk : Int.toNat (k+160) < 320 := by
    by_contra h₃
    rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at hb
    exact absurd hb (by decide)
  have e₁ : valLo t i k = dLo (t.at leafLo (Int.toNat (k+160)) (Int.toNat i)) := by rw [valLo,hb];rfl
  rcases le_or_gt k (-160) with h₀|h₀
  · left
    rw [e₁,Int.toNat_of_nonpos (by omega),o.zero];rfl
  have hK : ((Int.toNat (k+160):ℕ):ℤ) = k+160 := Int.toNat_of_nonneg (by omega)
  have hK' : Int.toNat (k+1+160) = Int.toNat (k+160)+1 := by omega
  rcases o.cols.lo _ (Nat.zero_le _) hk with h|⟨s,m,hc,hs⟩
  · left;rw [e₁,h];rfl
  rcases lt_or_ge m (Int.toNat i) with h|h
  · left;rw [e₁,hs _ h];rfl
  right
  have hKr : ((Int.toNat (k+160):ℕ):ℝ) = k+160 := by exact_mod_cast hK
  have hs' : y ≤ (m:ℝ)/100 := hi'.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have key := hc Φ y r u hp hy hs' u0 u1 (by rw [hKr];push_cast;rwa [add_sub_cancel_right]) _ hi'
  refine (mixR u0 u1 ?_ ?_).trans key
  · rw [e₁]
  rw [valLo,hK']
  rcases Nat.ble 320 (Int.toNat (k+160)+1) with _|_
  · exact le_rfl
  rw [Bool.cond_true]
  unfold dLo
  cases Nat.ble 1 (t.at leafLo (Int.toNat (k+160)+1) (Int.toNat i))
  · exact le_rfl
  rw [Bool.cond_true]
  push_cast
  exact (by norm_num : (-4503599627370496:ℝ) ≤ 0).trans (Nat.cast_nonneg _)

theorem valLo_le (t : RT) (i k : ℤ) : valLo t i k ≤ 1099511627775 := by
  have h (x : ℕ) (hx : x ≤ 1099511627775) : dLo x ≤ 1099511627775 := by
    unfold dLo
    cases Nat.ble 1 x
    · norm_num
    rw [Bool.cond_true]
    exact Int.ofNat_le.mpr hx
  have hl : ∀ (t : RT) (k i : ℕ), t.at leafLo k i ≤ 1099511627775 := by
    intro t
    induction t with
    | nil => intro k i;exact Nat.zero_le _
    | leaf s m N =>
      intro k i
      change leafLo s m N i ≤ _
      unfold leafLo
      cases Nat.ble i m
      · exact Nat.zero_le _
      exact Nat.and_le_right
    | node p l r hl hr =>
      intro k i
      change (cond (Nat.ble p k) (r.at leafLo k i) (l.at leafLo k i)) ≤ _
      cases Nat.ble p k
      · exact hl k i
      exact hr k i
  unfold valLo
  cases Nat.ble 320 (Int.toNat (k+160))
  · exact h _ (hl _ _ _)
  norm_num

theorem chord_real_up {w : ℕ} (f g : ℤ) :
    (1-(w:ℝ)/512)*((f:ℝ)/2097152000)+(w:ℝ)/512*((g:ℝ)/2097152000) ≤ rd (chordUp w f g) := by
  have := rd_cup (n:=mix w f g) (d:=512) (by norm_num)
  refine le_trans (le_of_eq ?_) this
  unfold mix
  push_cast
  ring
theorem chord_real_dn {w : ℕ} (f g : ℤ) :
    rd (chordDn w f g) ≤ (1-(w:ℝ)/512)*((f:ℝ)/2097152000)+(w:ℝ)/512*((g:ℝ)/2097152000) := by
  have := rd_floor (n:=mix w f g) (d:=512) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold mix
  push_cast
  ring

/-- Six proved trees give the risk tables. -/
theorem rtabs_ok (H L : ℕ → RT) (h : ∀ c, HiOK (H c) c) (l : ∀ c, LoOK (L c) c) :
    RTabs.OK ⟨fun c => (vz c:ℤ),fun c => valHi (H c),fun c => valLo (L c)⟩ := by
  have hv (c : ℕ) : rd ((vz c:ℕ):ℤ) = vR c := by unfold rd vR;push_cast;rfl
  constructor
  · intro c i k w hw Φ y r hF hi hr
    have hp := hF.sharp
    change sharpPacket (rd ((vz c:ℕ):ℤ)) Φ y r at hp
    rw [hv] at hp
    have hy := hF.range
    have hw' : (w:ℝ) ≤ 512 := by exact_mod_cast hw
    have w₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
    have hr' : r ≤ Real.exp ((k:ℝ)/10+(w:ℝ)/512/10) := by
      refine hr.trans (le_of_eq ?_)
      unfold xr
      congr 1
      ring
    refine le_trans ?_ (chord_real_up (valHi (H c) i k) (valHi (H c) i (k+1)))
    have cap := hF.cap
    rcases hi_cell (h c) hp hy.2 hi (by linarith only [hy.1]) (by positivity) (by linarith only [hw']) hr' with h₁|h₁
    swap
    · exact h₁
    have g₀ : (0:ℝ) ≤ valHi (H c) i (k+1) := by exact_mod_cast valHi_nonneg _ _ _
    rw [h₁]
    rcases Nat.lt_or_ge w 512 with h₂|h₂
    · have h₃ : (w:ℝ) ≤ 511 := by exact_mod_cast Nat.le_of_lt_succ h₂
      refine cap.trans ?_
      have h₄ : (0:ℝ) ≤ w/512*((valHi (H c) i (k+1):ℝ)/2097152000) := by positivity
      push_cast
      linarith only [h₃,h₄]
    obtain rfl : w = 512 := le_antisymm hw h₂
    have h₅ : r ≤ Real.exp (((k+1:ℤ):ℝ)/10+0/10) := by
      refine hr'.trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    push_cast
    norm_num only [sub_self,zero_mul,zero_add,one_mul,div_self]
    rcases hi_cell (h c) hp hy.2 hi (by linarith only [hy.1]) le_rfl zero_le_one h₅ with h₆|h₆
    · rw [h₆]
      refine cap.trans ?_
      norm_num
    refine h₆.trans (le_of_eq ?_)
    ring
  intro c i k w hw Φ y r hF hi hr
  have hp := hF.sharp
  change sharpPacket (rd ((vz c:ℕ):ℤ)) Φ y r at hp
  rw [hv] at hp
  have hy := hF.range
  have hw' : (w:ℝ) ≤ 512 := by exact_mod_cast hw
  have w₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hr' : Real.exp ((k:ℝ)/10+(w:ℝ)/512/10) ≤ r := by
    refine le_trans (le_of_eq ?_) hr
    unfold xr
    congr 1
    ring
  refine (chord_real_dn (valLo (L c) i k) (valLo (L c) i (k+1))).trans ?_
  have z₀ := half_nonneg Φ
  rcases lo_cell (l c) hp hy.1 hi (by positivity) (by linarith only [hw']) hr' with h₁|h₁
  swap
  · exact h₁
  have g₀ : (valLo (L c) i (k+1):ℝ) ≤ 1099511627775 := by exact_mod_cast valLo_le _ _ _
  rw [h₁]
  rcases Nat.lt_or_ge w 512 with h₂|h₂
  · have h₃ : (w:ℝ) ≤ 511 := by exact_mod_cast Nat.le_of_lt_succ h₂
    refine le_trans ?_ z₀
    have h₄ : (w:ℝ)/512*((valLo (L c) i (k+1):ℝ)/2097152000) ≤ w/512*(1099511627775/2097152000) := by gcongr
    push_cast
    linarith only [h₃,h₄]
  obtain rfl : w = 512 := le_antisymm hw h₂
  have h₅ : Real.exp (((k+1:ℤ):ℝ)/10+0/10) ≤ r := by
    refine le_trans (le_of_eq ?_) hr'
    congr 1
    push_cast
    ring
  push_cast
  norm_num only [sub_self,zero_mul,zero_add,one_mul,div_self]
  rcases lo_cell (l c) hp hy.1 hi le_rfl zero_le_one h₅ with h₆|h₆
  · rw [h₆]
    refine le_trans ?_ z₀
    norm_num
  refine le_trans (le_of_eq ?_) h₆
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
end
