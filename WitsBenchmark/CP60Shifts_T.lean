/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP58ArcAll_T
public import WitsBenchmark.CP59Receivers




/- Source module: CP59WideExtension_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near Adjacent Adjacent.OneSided MatrixProof
open Geo.OuterTrial.FineGate
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 28000
set_option Elab.async false
variable {T : ℝ → ℝ} {p q r x y b c s : ℝ}

/-- The left cut controls which step is needed. The right cut may exceed
    41, since the next center is at most 6.1 after the left cut. -/
theorem after_position {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hv : 41 < c) (ht : T ∈ classical.canonical)
    (hp : p ∈ jumps T) (hx : b < p) (hw : p ≤ 34.5) :
    ∃ x s y, x ≤ 41 ∧ IncomingData T (R (classical.fit T)) p x ∧
      Step T (R (classical.fit T)) x s y := by
  induction H with
  | start => linarith only [hx,hw,hv]
  | @add n x s y z hs H ih =>
    rcases le_or_gt p y with h|h
    · have hp' := (hs.unique p ⟨hx.le,h⟩).mp (positioned_tie ht hp)
      subst p
      have hy : y ≤ 41 := by linarith only [hw,hs.incoming.length.2,(limits y).2.1]
      cases H with
      | start => exact (not_lt_of_ge hy hv).elim
      | add hs' _ => exact ⟨_,_,_,hy,hs.incoming,hs'⟩
    exact ih hv h

theorem following_cut (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) p x)
    (hs : Step T (R (classical.fit T)) x s y)
    (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) : q=x+s := by
  have hr : x+s ∈ jumps T := by
    change leftSignal T (x+s) < T (x+s)
    linarith only [hs.incoming.jump]
  have hl : p < x+s := by linarith only [(limits x).1,hi.length.1,hs.advance.1]
  have hu : q ≤ x+s := le_of_not_gt fun he => hn.2 _ ⟨hl,he⟩ hr
  rcases le_or_gt q x with h|h
  · obtain ⟨_,hprof⟩ := hi.profile
    obtain ⟨u,v,huv,hu,hv⟩ := positioned_tie ht hq
    have hside := (hprof.2.2.2.2.2.2.1 q ⟨hn.1,h⟩).2
    have e₁ := (physical_branch ht (hside _ hu) hu).1
    have e₂ := (physical_branch ht (hside _ hv) hv).1
    exact (huv.ne (e₁.symm.trans e₂)).elim
  have hxy : x+s ≤ y := by linarith only [(limits y).1,hs.incoming.length.1]
  exact (hs.unique q ⟨h.le,hu.trans hxy⟩).mp (positioned_tie ht hq)

theorem outward_arc (ht : T ∈ classical.canonical) (h : Passage classical T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (20:ℝ) 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    Outer.Branch (pieceAt T q) p q ∧
    (∀ x ∈ Icc p q, R (classical.fit T) (pieceAt T q x) < 0.283) ∧
    (∃ y ∈ Ioo p q, pieceAt T q y = y ∧ q-y ≤ 5.75) ∧
    4.6 < T q-leftSignal T q ∧ R (classical.fit T) (T q) < 0.22 ∧
    ∃ z, IncomingData T (R (classical.fit T)) q z := by
  obtain ⟨_,_,b,_,_,_,_,_,_,_,_,hb,_,⟨_,_,_,H,hv⟩,_⟩ := h
  obtain ⟨x,s,y,hx,hi,hs⟩ := after_position H hv ht hp (by linarith only [hb.2,hw.1]) hw.2
  have hh := following_cut ht hi hs hq hn
  subst q
  have hl : 6.45 ≤ p := by linarith only [hw.1]
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hlow := (he hl hx hi hs).1
  obtain ⟨he',hc⟩ := OneSided.later_complete ht hk rfl hi hs.reached hl hlow
  obtain ⟨hu,hc',ho⟩ := entered_arc ht hk hi hs.reached
  refine ⟨OneSided.actual_arc ht hu ho hlow,?_,⟨x,hc.domain,hc',?_⟩,
    OneSided.later_jump ht hk rfl hi hs.reached hl hlow hs.advance.1.le
      hs.incoming.jump hs.nextRisk.le,hs.nextRisk,_,hs.incoming⟩
  · intro a ha
    have hm := hc.risk a ha
    rw [he' ha] at hm
    exact hm
  linarith only [hs.advance.2]
end Wits.Gaussian.V14.Inward.Reach.Joint
end

-- V14OuterE22ZEnd
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h f : ℝ → ℝ} {a z b r g g₀ G U V B α β D l u x v : ℝ}

theorem End.release (e : End l u V U a g G B α β)
    (ht : Policy p T h) (hp : p.σ = 5)
    (ha : Opt (p.k^2) (R h) z a) (hr : Opt (p.k^2) (R h) r v)
    (hrisk : R h a ≤ 0.283) (hz : 0 < r) (hz' : r ≤ z) (hb : z ≤ b)
    (hl : l ≤ -10) (hx : |z-a| ≤ b-a) (hg : g₀ ≤ U-v)
    (hg' : 0 < g) (hd : 0 < g₀) (h₁ : 2 ≤ g*(g-α)) (h₂ : 2 ≤ g₀*(g₀-α)) (D : ℝ) :
    Side T h l u V U a g g₀ G B α β r z b D := by
  have hs := ht.sig 0
  rw [hp,abs_zero] at hs
  refine ⟨e,hrisk,hg',hd,h₁,h₂,hz',hb,hx,hz,
    ordered p.Kpos (hz.trans_le hz') (ht.opt _) ha,?_,?_,?_⟩
  · intro y hy
    exact hg.trans (sub_le_sub_left (ordered p.Kpos hy (ht.opt _) hr) _)
  · intro y hy
    exact ordered p.Kpos hy.2 (ht.opt _) ha
  intro y hy
  exact ⟨(show l ≤ T 0 by linarith only [hl,(abs_le.mp hs).1]).trans
    (mono_choice p.Kpos ht.opt hy.1),(ordered p.Kpos hy.2 (ht.opt _) ha).trans e.entry.2⟩

theorem trace_mean (hf : Branch f r v) (hp : p.σ = 5)
    (hr : 0 < r) (hv : r < v) (hx : x ∈ Icc r v) (hμ : intervalMean p f r v-r ∈ Icc (3.47:ℝ) 4.15) :
    r+3.47-0.042*(25/r) ≤ f x ∧ f x ≤ r+4.15+0.042*(x-r) := by
  have hu : intervalMean p f r v ≤ f r+0.042*(25/r) := by
    apply mean_upper hp hr hv (hf.integrable p)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    linarith only [(hf.difference le_rfl hy.2 hy.1.le).2]
  have hl : f r ≤ intervalMean p f r v := by
    apply mean_lower hv (hf.integrable p)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact sub_nonneg.mp (hf.difference le_rfl hy.2 hy.1.le).1
  have hh := hf.difference le_rfl hx.2 hx.1
  exact ⟨by linarith only [hu,hh.1,hμ.1],by linarith only [hl,hh.2,hμ.2]⟩

theorem trace12 (hf : Branch f r v) (hp : p.σ = 5) (hr : 23.65 ≤ r) (hv : r < v)
    (hz : z ∈ Icc r v) (hz' : z-r ≤ 9.1) (hμ : intervalMean p f r v-r ∈ Icc (3.47:ℝ) 4.15) :
    f z-r ∈ Icc (3:ℝ) 4.57 := by
  obtain ⟨hl,hu⟩ := trace_mean hf hp (by linarith only [hr]) hv hz hμ
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hr
  exact ⟨by linarith only [hl,hx],by linarith only [hu,hz']⟩

theorem trace13 (hf : Branch f r v) (hp : p.σ = 5) (hr : r ∈ Icc (31.59:ℝ) 32.36)
    (hv : 39.65 ≤ v) (hμ : intervalMean p f r v-r ∈ Icc (3.47:ℝ) 4.15) :
    f 39.65 ∈ Ioo (34.90:ℝ) 36.93 ∧ f 39.65-f r < 0.42 := by
  have hr' : r < 39.65 := by linarith only [hr.2]
  obtain ⟨hl,hu⟩ := trace_mean hf hp (by linarith only [hr.1]) (hr'.trans_le hv)
    (show (39.65:ℝ) ∈ Icc r v from ⟨hr'.le,hv⟩) hμ
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hr.1
  exact ⟨⟨by linarith only [hl,hx,hr.1],by linarith only [hu,hr.2]⟩,
    by linarith only [(hf.difference le_rfl hv hr'.le).2,hr.1]⟩

theorem near13 {r₀ A : ℝ} (hf : Branch f r v) (hp : p.σ = 5) (hr : r ∈ Icc (20:ℝ) 25)
    (hv : r < v) (hd : v-r ≤ 8.35) (hx : x ∈ Icc r v) (hr' : |r-r₀| ≤ 0.071)
    (hA : A-r₀ ∈ Icc (3.73:ℝ) 3.78) (hμ : intervalMean p f r v-r ∈ Icc (3.47:ℝ) 3.77) :
    f x ∈ Icc (r+3.47-0.042*(25/r)) (r+3.77+0.042*8.35) ∧ |f x-A| < 0.569 ∧
    f v-f r < 0.42 := by
  have hl := (trace_mean hf hp (by linarith only [hr.1]) hv hx
    ⟨hμ.1,by linarith only [hμ.2]⟩).1
  have h₀ : f r ≤ intervalMean p f r v := by
    apply mean_lower hv (hf.integrable p)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact sub_nonneg.mp (hf.difference le_rfl hy.2 hy.1.le).1
  have hu : f x ≤ r+3.77+0.042*8.35 := by
    linarith only [h₀,hμ.2,(hf.difference le_rfl hx.2 hx.1).2,hx.2,hd]
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hr.1
  refine ⟨⟨hl,hu⟩,abs_lt.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [hl,hA.2,(abs_le.mp hr').1,he]
  · linarith only [hu,hA.1,(abs_le.mp hr').2]
  linarith only [(hf.difference le_rfl le_rfl hv.le).2,hd]

theorem prepare12 (ht : Policy p T h) (hp : p.σ = 5)
    (ha : Opt (p.k^2) (R h) z a) (hr : Opt (p.k^2) (R h) r v)
    (hrisk : R h a ≤ 0.283) (hz : 23.65 ≤ r) (hz' : r ≤ z) (hb : z ≤ b)
    (hl : 10 ≤ l) (hw : V ∈ Icc l 45)
    (hx : |z-a| ≤ b-a) (hg : 6.78 ≤ a-v)
    (hu : U ∈ Icc (35.97:ℝ) 44.74) (hd : U-a ∈ Icc (6.8:ℝ) 11)
    (hβ : β ≤ 2.02) :
    Side T h (-l) a (-V) U a 6.8 12.5 11 91 2.02 β r z b 44 := by
  have e : End (-l) a (-V) U a 6.8 11 91 2.02 β := by
    refine ⟨neg_le_neg hw.1,?_,⟨?_,le_rfl⟩,?_,?_,hd.1,hd.2,?_⟩ <;>
      linarith only [hw.1,hw.2,hu.1,hu.2,hd.1,hd.2,hl,hβ]
  exact e.release ht hp ha hr hrisk (by linarith only [hz]) hz' hb (neg_le_neg hl)
    hx (by linarith only [hd.1,hg]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 44

theorem prepare13 (ht : Policy p T h) (hp : p.σ = 5)
    (ha : Opt (p.k^2) (R h) 39.65 a) (hr : Opt (p.k^2) (R h) r v)
    (hrisk : R h a ≤ 0.283) (hz : r ∈ Icc (31.59:ℝ) 32.36)
    (hl : 10 ≤ l) (hw : V ∈ Icc l 45) (hg : 7.40 ≤ a-v) (he : Wide a b r U) :
    Side T h (-l) a (-V) U a 7.7 14 10.24 92 2.30 2.30 r 39.65 b 49.4 := by
  have hh := wide_coeff he.edge he.trace he.final
  have e : End (-l) a (-V) U a 7.7 10.24 92 2.30 2.30 := by
    refine ⟨neg_le_neg hw.1,?_,⟨?_,le_rfl⟩,?_,?_,hh.2.1.1,hh.2.1.2,?_⟩ <;>
      linarith only [hw.1,hw.2,he.final.1,he.final.2,he.trace.1,he.trace.2,hl]
  exact e.release ht hp ha hr hrisk (by linarith only [hz.1]) (by linarith only [hz.2])
    (by linarith only [he.edge.1]) (neg_le_neg hl) hh.1 (by linarith only [hh.2.1.1,hg])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 49.4
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22FifthStart
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late.Fifth
open Wide13
variable {θ t z : ℝ}

def nominal (alt : Bool) (θ : ℝ) :=
  if alt then location 10 (argument θ) else -location 3 (argument θ)
def stop (alt : Bool) (θ : ℝ) :=
  if alt then location 11 (argument θ) else -location 2 (argument θ)
end Debit.Late.Fifth
end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZWideLimits
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Late
variable {p : Parameters} {θ w : ℝ} {c : Cut → ℝ}

theorem secondary (hθ : |θ-phase| ≤ 0.021) (hs : Fill.Align.Changed c θ) (alt : Bool) :
    fourth alt c ∈ Icc (20:ℝ) 25 ∧ previous alt c ∈ Icc (31.59:ℝ) 32.36 ∧
      |fourth alt c-Fifth.nominal alt θ| ≤ 0.071 := by
  have hh := (wide_dispersion hθ alt)
  change Fifth.nominal alt θ ∈ Ioo (24.14:ℝ) 24.25 ∧ Fifth.stop alt θ ∈ Ioo (31.94:ℝ) 32 ∧ _ at hh
  have hr : |fourth alt c-Fifth.nominal alt θ| ≤ 0.071 := by
    cases alt
    · change |-c 3- -refcut θ 3| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (hs.central hθ 0).le.trans (by norm_num [Fill.Align.fee])
    exact (hs.central hθ 7).le.trans (by norm_num [Fill.Align.fee])
  have hf : |previous alt c-Fifth.stop alt θ| ≤ 0.304 := by
    cases alt
    · change |-c 2- -refcut θ 2| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (hs.side hθ).1.le.trans (by norm_num)
    exact (hs.side hθ).2.le.trans (by norm_num)
  exact ⟨⟨by linarith only [hh.1.1,(abs_le.mp hr).1],by linarith only [hh.1.2,(abs_le.mp hr).2]⟩,
    ⟨by linarith only [hh.2.1.1,(abs_le.mp hf).1],by linarith only [hh.2.1.2,(abs_le.mp hf).2]⟩,hr⟩
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZWindow
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Late
variable {p : Parameters} {T h f : ℝ → ℝ} {θ q u x : ℝ} {c : Cut → ℝ}

def constant (alt : Bool) (θ : ℝ) :=
  if alt then Wide13.value 10 (Wide13.argument θ) else -Wide13.value 2 (Wide13.argument θ)

end Debit.Fill.WideLift
end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZLimit
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Late Remote
variable {p : Parameters} {T h : ℝ → ℝ} {θ I j l u a b U a' b' U' r r' : ℝ} {c : Cut → ℝ}

theorem ray (ht : Remote.Policy p T h) (alt : Bool) :
    Remote.Policy p (orient alt T) (orient alt h) := by
  cases alt
  · exact Remote.reflect_policy ht
  exact ht

theorem identical (hs : Wide a b r U) (ht : Wide a' b' r' U') (T : ℝ → ℝ)
    (alt : Bool) (hr : 0 ≤ fourth alt c) (ha : previous alt c ≤ 39.65) :
    EqOn (orient alt (both T 39.65 a b U 39.65 a' b' U')) (orient alt T)
      (Ioo (fourth alt c) (previous alt c)) := by
  intro x hx
  have hx' := hr.trans_lt hx.1
  have hx'' := hx.2.trans_le ha
  cases alt
  · change -both T _ _ _ _ _ _ _ _ (-x) = -T (-x)
    rw [both,if_neg (by linarith only [hx'] : ¬ 0 ≤ -x),neg_neg,neg_neg,half,
      if_pos (by linarith only [hx'',ht.edge.1] : x ≤ b'),keptValue,if_pos hx''.le]
    rfl
  change both T _ _ _ _ _ _ _ _ x = T x
  rw [both,if_pos hx'.le,half,if_pos (by linarith only [hx'',hs.edge.1] : x ≤ b),
    keptValue,if_pos hx''.le]

end Debit.Fill.WideLift
end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZBranch
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {θ a r q u b U : ℝ} {c : Cut → ℝ}

structure Successive (p : Parameters) (T h : ℝ → ℝ) (r a q u : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  inward : Branch f r a
  outward : Branch g a q
  keep : EqOn T f (Ioo r a)
  full : EqOn T g (Ioo a q)
  previousMean : r ∈ Icc (20:ℝ) 25 → intervalMean p f r a-r ∈ Icc (3.47:ℝ) 3.77
  coarse : a ∈ Icc (31.59:ℝ) 32.36 →
    39.65 < q ∧ a-r ≤ 8.35 ∧ 7.97 ≤ intervalMean p g a q-intervalMean p f r a ∧
    intervalMean p g a q-a ∈ Icc (3.819:ℝ) 4.045
  fine : a ∈ Icc (31.90:ℝ) 32.04 →
    intervalMean p g a q-intervalMean p f r a ∈ Icc (7.99:ℝ) 8.153 ∧ intervalMean p g a q-a ≤ 4.029
  next : a ∈ Icc (31.87:ℝ) 32.08 → 39.93 < q
  center : ∃ b ∈ Ioo a q, g b = b ∧ q-b ≤ 5.75
  optimal : Opt (p.k^2) (R h) q u
  jump : 4.2 ≤ u-g q
  previousRisk : ∀ y ∈ Icc a q, R h (g y) ≤ 0.283
  risk : R h u < 0.22
  incoming : q ∈ Icc (39.76:ℝ) 40.99 → 3.25 < u-q →
    ∀ x ∈ Ioc q (q+3.25), T x ≤ u+0.074*(x-q)

namespace Successive
variable (s : Successive p T h r a q u)
include s

theorem amplitude (hp : p.σ = 5) (ha : a ∈ Icc (31.59:ℝ) 32.36) :
    s.g 39.65 ∈ Ioo (34.90:ℝ) 36.93 ∧ s.g 39.65-s.g a < 0.42 := by
  obtain ⟨hq,_,_,h₀⟩ := s.coarse ha
  exact trace13 s.outward hp ha hq.le ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩

theorem separate (hp : p.σ = 5) (hr : r ∈ Icc (20:ℝ) 25)
    (ha : a ∈ Icc (31.59:ℝ) 32.36) : 7.40 < s.g 39.65-s.f a := by
  obtain ⟨hq,hl,hg,ho⟩ := s.coarse ha
  have hh : Incident p a (s.f a) (s.g a) 7.84 :=
    branch_incident (by linarith only [hr.2,ha.1]) (by linarith only [ha.2,hq]) hl
      s.inward s.outward (by linarith only [hg]) (by linarith only [ho.2])
  have hu := (s.outward.difference (x:=a) le_rfl hq.le (by linarith only [ha.2])).1
  linarith only [(hh.gap13 hp (by linarith only [ha.1])).1,hu]

theorem ready {l v : ℝ} (hp : p.σ = 5) (ht : Remote.Policy p T h)
    (hr : r ∈ Icc (20:ℝ) 25) (ha : a ∈ Icc (31.59:ℝ) 32.36)
    (hb : b ∈ Icc (40.34:ℝ) 40.40) (hu : U ∈ Icc (44.68:ℝ) 44.77)
    (hl : l ∈ Ioo (34.90:ℝ) 36.93) (hv : v ∈ Icc (44.68:ℝ) 44.77) :
    Wide (s.g 39.65) b a U ∧
      Side T h (-l) (s.g 39.65) (-v) U (s.g 39.65) 7.7 14 10.24 92 2.30 2.30 a 39.65 b 49.4 := by
  have hg := (s.amplitude hp ha).1
  have hd : Wide (s.g 39.65) b a U := ⟨ha.1,hb,⟨hg.1.le,hg.2.le⟩,hu⟩
  have hx : (39.65:ℝ) ∈ Icc a q := ⟨by linarith only [ha.2],(s.coarse ha).1.le⟩
  have he := (Gap.traces ht (by linarith only [ha.2,(s.coarse ha).1]) s.outward s.full).2 _ hx
  have hf := (Gap.traces ht (by linarith only [hr.2,ha.1]) s.inward s.keep).2 _
    ⟨by linarith only [hr.2,ha.1],le_rfl⟩
  exact ⟨hd,prepare13 ht hp he hf (s.previousRisk _ hx) ha (by linarith only [hl.1])
    ⟨by linarith only [hl.2,hv.1],by linarith only [hv.2]⟩ (s.separate hp hr ha).le hd⟩
end Successive
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZSelected
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h S : ℝ → ℝ} {θ a r q u b U x : ℝ} {c : Cut → ℝ}

def topValue (θ : ℝ) (alt : Bool) :=
  if alt then Wide13.value 12 (Wide13.argument θ) else -Wide13.value 0 (Wide13.argument θ)

def applied (θ : ℝ) (T : ℝ → ℝ) (c : Cut → ℝ) (v : Bool → ℝ) :=
  both T 39.65 (v true) (position true c) (topValue θ true)
    39.65 (v false) (position false c) (topValue θ false)

theorem on_side (θ : ℝ) (T : ℝ → ℝ) (c : Cut → ℝ) (v : Bool → ℝ)
    (alt : Bool) (hx : 0 < x) :
    orient alt (applied θ T c v) x =
      half (orient alt T) 39.65 (v alt) (position alt c) (topValue θ alt) x := by
  cases alt
  · change -both _ _ _ _ _ _ _ _ _ (-x) = _
    rw [both,if_neg (by linarith only [hx] : ¬ 0 ≤ -x),neg_neg,neg_neg]
    rfl
  change both _ _ _ _ _ _ _ _ _ x = _
  rw [both,if_pos hx.le]
  rfl

theorem wide_positions (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (alt : Bool) :
    position alt c ∈ Icc (40.34:ℝ) 40.40 ∧
    constant alt θ - Late.Fifth.nominal alt θ ∈ Icc (3.73:ℝ) 3.78 ∧
    topValue θ alt ∈ Icc (44.68:ℝ) 44.77 := by
  have hh := (wide_dispersion hθ alt).2.2
  refine ⟨?_,⟨hh.2.1.1.le,hh.2.1.2.le⟩,⟨hh.2.2.1.le,hh.2.2.2.le⟩⟩
  unfold position
  rw [hc.high,hc.low]
  exact ⟨hh.1.1.le,hh.1.2.le⟩

theorem Successive.selected {A r₀ : ℝ} (s : Successive p T h r a q u)
    (hp : p.σ = 5) (hr : r ∈ Icc (20:ℝ) 25) (ha : a ∈ Icc (31.59:ℝ) 32.36)
    (hb : b ∈ Icc (40.34:ℝ) 40.40) (hr' : |r-r₀| ≤ 0.071)
    (hA : A-r₀ ∈ Icc (3.73:ℝ) 3.78)
    (he : ∀ y > 0, S y = half T 39.65 (s.g 39.65) b U y) :
    ∃ t : Ray p S r a b A, t.Last13 U 49.4 := by
  obtain ⟨hq,hl,hg,ho⟩ := s.coarse ha
  have h₀ : r < a := by linarith only [hr.2,ha.1]
  have h₁ : a < q := by linarith only [ha.2,hq]
  have h₂ : retainedLower a ≤ intervalMean p s.g a q-intervalMean p s.f r a := by
    unfold retainedLower
    split_ifs <;> linarith only [hg]
  have keep : EqOn S s.f (Ioo r a) := by
    intro y hy
    rw [he _ (by linarith only [hr.1,hy.1]),half,if_pos (by linarith only [hy.2,ha.2,hb.1] : y ≤ b),
      keptValue,if_pos (by linarith only [hy.2,ha.2] : y ≤ 39.65),s.keep hy]
  have fill' : ∀ y ∈ Ioo a b, S y = s.g (min y 39.65) := by
    intro y hy
    rw [he _ (by linarith only [ha.1,hy.1]),half,if_pos hy.2.le,keptValue]
    split
    · rename_i h
      rw [min_eq_left h,s.full ⟨hy.1,h.trans_lt hq⟩]
    rename_i h
    rw [min_eq_right (le_of_not_ge h)]
  have near : ∀ y ∈ Ioo r a, |S y-A| ≤ 0.57 := by
    intro y hy
    rw [keep hy]
    exact (near13 s.inward hp hr h₀ hl ⟨hy.1.le,hy.2.le⟩ hr' hA (s.previousMean hr)).2.1.le.trans (by norm_num)
  let t : Ray p S r a b A :=
    ⟨s.f,s.g,q,39.65,h₀,h₁,hl,⟨by linarith only [ha.2],hq.le⟩,
      by linarith only [hb.1],s.inward,s.outward,h₂,by linarith only [ho.2],near,
      (s.amplitude hp ha).2.le,keep,fill'⟩
  refine ⟨t,Or.inl ?_⟩
  intro y hy
  rw [he _ (by linarith only [hb.1,hy.1]),half,if_neg (not_le.mpr hy.1)]
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZMoveLocal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen
variable {θ : ℝ} {c d : Cut → ℝ}

def shared (c d : Cut → ℝ) : Prop :=
  ∀ i, i ≠ 1 → i ≠ 12 → d i = c i

end Debit.Fill.WideLift
end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZInner
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Fill.Align
variable {p : Parameters} {T S : ℝ → ℝ} {θ : ℝ} {c d : Cut → ℝ} {i : Cell}

def oldCenter (θ : ℝ) (i : Cell) :=
  Arc.value ⟨i.val-1,by omega⟩ (Arc.argument θ)

def Inner (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) : Prop :=
  ∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 →
    (∀ᵐ y ∂laws p c i, |T y-oldCenter θ i| ≤ 0.426) ∧
    ∃ E, Diameter E 0.42 ∧ ∀ᵐ y ∂laws p c i, T y ∈ E

theorem closer (hθ : |θ-phase| ≤ 0.021) (i : Fin 8) :
    |Arc.value (oldCell i) (Arc.argument θ) -
      Wide13.value (newCell i) (Wide13.argument θ)| < 0.00002 := by
  have h : ∀ i, fits (Arc.constant (oldCell i)) (Wide13.constant (newCell i)) := by decide +kernel
  exact match_curve hθ (h i)

theorem wide_inner (hθ : |θ-phase| ≤ 0.021) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    |oldCenter θ i-Wide13.value i (Wide13.argument θ)| < 0.00002 := by
  let j : Fin 8 := ⟨i.val-3,by omega⟩
  have h : newCell j = i := Fin.ext (by simp only [newCell,j];omega)
  have ha : oldCell j = ⟨i.val-1,by omega⟩ := Fin.ext (by simp only [oldCell,j];omega)
  have hh := closer hθ j
  rw [h,ha] at hh
  exact hh

theorem Inner.wide (b : Inner p T θ c) (hθ : |θ-phase| ≤ 0.021) (hi : 3 ≤ i.val)
    (hj : i.val ≤ 9) (hs : S =ᵐ[laws p c i] T) :
    Core (laws p c i) S (Wide13.value i (Wide13.argument θ)) := by
  obtain ⟨hh,E,hd,he⟩ := b i hi hj
  refine ⟨?_,E,hd,?_⟩
  · filter_upwards [hh,hs] with x hx hx'
    rw [hx']
    exact (abs_sub_le _ _ _).trans ((add_le_add hx (wide_inner hθ hi hj).le).trans (by norm_num))
  filter_upwards [hs,he] with x hx hx' using hx.symm ▸ hx'

theorem shared.sides (hd : shared c d) (alt : Bool) :
    fourth alt d = fourth alt c ∧ previous alt d = previous alt c := by
  cases alt
  · exact ⟨congrArg Neg.neg (hd 3 (by decide) (by decide)),congrArg Neg.neg (hd 2 (by decide) (by decide))⟩
  exact ⟨hd 10 (by decide) (by decide),hd 11 (by decide) (by decide)⟩
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZReady
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {θ : ℝ} {c d : Cut → ℝ} {u : Bool → ℝ}

def Data (p : Parameters) (T h : ℝ → ℝ) (c d : Cut → ℝ) (u : Bool → ℝ) :=
  ∀ alt, Successive p (orient alt T) (orient alt h) (fourth alt c) (previous alt c)
    (position alt d) (u alt)

def traceAt (s : Data p T h c d u) (alt : Bool) := (s alt).g 39.65

theorem preserved (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (v : Bool → ℝ) {i : Cell} (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    applied θ T c v =ᵐ[laws p c i] T := by
  have hy : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have hd : Cuts c := (Wide13.family hy).cuts c (hc.moved hθ)
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hd j]
  have h₀ := second_coordinates hd
  have h₁ := hm (show (2:Cut) ≤ i.castSucc from show 2 ≤ i.val by omega)
  have h₂ := hm (show i.succ ≤ (11:Cut) from show i.val+1 ≤ 11 by omega)
  have hl := (wide_positions hθ hc false).1.1
  have hr := (wide_positions hθ hc true).1.1
  filter_upwards [cell_ae p (c i.castSucc) (c i.succ)] with y hy
  have hr' : y ≤ 39.65 := by linarith only [h₂,h₀.2.2,hy.2]
  have hl' : -y ≤ 39.65 := by linarith only [h₁,h₀.1.2,hy.1]
  unfold applied both
  split
  · rw [half,if_pos (by linarith only [hr',hr] : y ≤ position true c),keptValue,if_pos hr']
  rw [half,if_pos (by linarith only [hl',hl] : -y ≤ position false c),keptValue,if_pos hl']
  change - -T (- -y) = _
  rw [neg_neg,neg_neg]

theorem eligible (s : Data p T h c d u) (hp : p.σ = 5) (ht : Remote.Policy p T h)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ) (hb : Inner p T θ c) :
    Eligible p c (centers Wide13.cells (Wide13.argument θ)) (applied θ T c (traceAt s)) := by
  have he (alt : Bool) : ∃ t : Ray p (orient alt (applied θ T c (traceAt s)))
      (fourth alt c) (previous alt c) (position alt c) (constant alt θ),
      t.Last13 (topValue θ alt) 49.4 := by
    obtain ⟨hr,ha,hr'⟩ := secondary hθ hc alt
    obtain ⟨hl,hu,_⟩ := wide_positions hθ hc alt
    exact (s alt).selected hp hr ha hl hr' hu (fun _ hx => on_side _ _ _ _ alt hx)
  obtain ⟨l,hl⟩ := he false
  obtain ⟨r,hr⟩ := he true
  refine ⟨both_measurable ht.adm.sig ..,fun i hi hj =>
    hb.wide hθ hi hj (preserved hθ hc _ hi hj),l,r,?_,?_⟩
  · rw [hc.first,neg_neg]
    exact hl
  rw [hc.last]
  exact hr

theorem prepared (s : Data p T h c d u) (hp : p.σ = 5) (ht : Remote.Policy p T h)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ) (alt : Bool) :
    Wide (traceAt s alt) (position alt c) (previous alt c) (topValue θ alt) ∧
    Side (orient alt T) (orient alt h) (-traceAt s (!alt)) (traceAt s alt)
      (-topValue θ (!alt)) (topValue θ alt) (traceAt s alt) 7.7 14 10.24 92 2.30 2.30
      (previous alt c) 39.65 (position alt c) 49.4 := by
  obtain ⟨hr,ha,_⟩ := secondary hθ hc alt
  obtain ⟨hl,_,hu⟩ := wide_positions hθ hc alt
  have hm := ((s (!alt)).amplitude hp (secondary hθ hc (!alt)).2.1).1
  exact (s alt).ready hp (ray ht alt) hr ha hl hu hm (wide_positions hθ hc (!alt)).2.2
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZReach
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {θ I j : ℝ} {c d : Cut → ℝ} {u : Bool → ℝ}

def chargeWide (p : Parameters) (θ : ℝ) :=
  fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (signal θ (refcut θ))

def variationWide (θ : ℝ) (s : Data p T h c d u) :=
  variation p 49.4 (signal θ c) (applied θ T c (traceAt s))
    (chargeWide p θ) (part p θ c false) (part p θ c true) 1.5 3e-12 3e-12

end Debit.Fill.WideLift
end Wits.Gaussian.V14.Outer

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 40000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ b a p q : ℝ} {c : Fin 14 → ℝ}

def TerminalFloor := ∀ V ∈ classical.canonical, ∀ p q : ℝ, p ∈ Icc (31.59:ℝ) 32.36 →
    p ∈ jumps V → q ∈ jumps V → Next V p q → 5.8 < q-p →
       39.65 < q ∧ (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < q)





end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

/- Source module: CP60Shifts_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
open Debit Debit.Fill Debit.Fill.WideLift Parameters Remote Rows
variable {p : Parameters} {T h f g : ℝ → ℝ} {θ I j : ℝ} {c d : Fin 14 → ℝ}
  {x : Fin 13 → ℝ} {v : Bool → ℝ}
variable {a z b r U l u w b' V a' z' r' : ℝ}

structure Start (p : Parameters) (T h : ℝ → ℝ) (θ I : ℝ) (x : Fin 13 → ℝ)
    (n : Twelve.Panel) (j : ℝ) : Prop where
  begin : 0 ≤ θ
  finish : θ ≤ 3.356
  price : I+1.1e-16+pen θ ≤ j
  shifted : Twelve.Moved x (Arc.argument θ)
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V) ∧
    variation p 44 (Twelve.piecewise n x (Arc.argument θ)) (both T z a b U z' a' b' V)
      j (Align.portion p θ x false) (Align.portion p θ x true) 1.35 1e-11 1e-12
  next : ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w)) ∧
    variation p 44 (Twelve.piecewise n x (Arc.argument θ))
      (asym T z a b U w b' (f w) (g w)) j (Align.portion p θ x false)
        (Align.portion p θ x true) 1.35 1e-11 1e-12

theorem Start.energy {n : Twelve.Panel} (s : Start p T h θ I x n j)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h) (hi : p.optimum ≤ I) :
    |θ-phase| < 0.021 ∧ ∃ q, Switches.energy (Align.portion p θ x false)
      (Align.portion p θ x true) q < 2.125e-11 := by
  have hθ : |θ-phase| < 0.12 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := s.first
    exact stage12 h₁ h₂ h₃ h₄ ht hk hp hi s.price s.begin s.finish x n s.shifted h₅ h₆
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := s.next
  have hx := stage12_next h₁ h₂ ht h₃ h₄ h₅ hp hi s.price hθ.le s.finish x n s.shifted h₆ h₇
  exact ⟨hx.1,_,hx.2⟩

end Ranking
end Wits.Gaussian.V14.Outer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open V13 Debit Debit.Fill Debit.Fill.WideLift Parameters Remote Rows
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {θ : ℝ} {c d : Fin 14 → ℝ}
  {x : Fin 13 → ℝ} {u : Bool → ℝ} {n : Twelve.Panel}

/-- Both endpoint extensions use the same trial, displacement, and price.
    No Hessian, variation or directional hypothesis is retained here. -/
structure StartGeometry (p : Parameters) (T h : ℝ → ℝ) (θ : ℝ) (x : Fin 13 → ℝ) : Prop where
  begin : 0 ≤ θ
  finish : θ ≤ 3.356
  shifted : Twelve.Moved x (Arc.argument θ)
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V)
  next : |θ-phase| < 0.12 → ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w))

def arcCredit (p : Parameters) (θ : ℝ) (x : Fin 13 → ℝ) (n : Twelve.Panel) :=
  TrialCost.credit p 44 (Twelve.piecewise n x (Arc.argument θ)) (p.optimum+1.1e-16+pen θ)
    (Align.portion p θ x false) (Align.portion p θ x true) 1.35 1e-11 1e-12

theorem StartGeometry.start (g : StartGeometry p T h θ x) (hi : arcCredit p θ x n)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h) :
    Start p T h θ p.optimum x n (p.optimum+1.1e-16+pen θ) := by
  have hv (S : ℝ → ℝ) (he : Twelve.Eligible p x (Arc.argument θ) S) :
      variation p 44 (Twelve.piecewise n x (Arc.argument θ)) S
        (p.optimum+1.1e-16+pen θ) (Align.portion p θ x false)
        (Align.portion p θ x true) 1.35 1e-11 1e-12 := by
    obtain ⟨_,hdata⟩ := Twelve.eligible_data g.begin g.finish g.shifted he n
    exact TrialCost.lift_test (by norm_num) hdata hi
  obtain ⟨a,z,b,r,U,l,v,b',V,a',z',r',h₁,h₂,h₃,h₄,h₅⟩ := g.first
  have h₆ := hv _ h₅
  have hθ := stage12 h₁ h₂ h₃ h₄ ht hk hp le_rfl le_rfl g.begin g.finish x n g.shifted h₅ h₆
  refine ⟨g.begin,g.finish,le_rfl,g.shifted,⟨a,z,b,r,U,l,v,b',V,a',z',r',h₁,h₂,h₃,h₄,h₅,h₆⟩,?_⟩
  obtain ⟨a,z,b,r,U,l,v,w,b',f,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := g.next hθ
  exact ⟨a,z,b,r,U,l,v,w,b',f,k,h₁,h₂,h₃,h₄,h₅,h₆,hv _ h₆⟩

theorem StartGeometry.changed (g : StartGeometry p T h θ x) (hi : arcCredit p θ x n)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hc : Align.Capture c θ) (hh : ∀ i, c (Align.wideCut i) = x (Fill.slot i)) :
    |θ-phase| ≤ 0.021 ∧ Align.Changed c θ := by
  obtain ⟨hθ,_,he⟩ := (g.start hi hp hk ht).energy hp hk ht le_rfl
  exact ⟨hθ.le,hc.changed hp hh hθ.le g.finish he⟩

end Wits.Gaussian.V14.Outer.Ranking
end
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
def Short (v : Fin 8 → ℝ) := ∀ i, |v i| ≤ (Rows.Twelve.velocity i:ℝ)/1000

def shortCuts (θ : ℝ) (i : Fin 8) := Arc.location (Rows.Twelve.free i) (Arc.argument θ)
namespace Trial
def short (θ : ℝ) := fun i => Arc.location i (Arc.argument θ)
def delta12 (θ : ℝ) (x : Fin 13 → ℝ) (j : Fin 8) := x (Rows.Twelve.free j)-shortCuts θ j

set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
open Central Parameters
theorem short_ends (θ : ℝ) : short θ 0 = -44 ∧ short θ 12 = 44 := by
  change evaluate (Arc.argument θ) ordinate 0 ((-35200000000000000000000:ℤ)::List.replicate 20 0) = -44 ∧
    evaluate (Arc.argument θ) ordinate 0 ((35200000000000000000000:ℤ)::List.replicate 20 0) = 44
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

end Trial
end Wits.Gaussian.V14.Outer.Debit.Moving
end
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open Parameters Remote Debit Debit.Fill Rows
structure EarlySides (p : Parameters) (T h : ℝ → ℝ) (θ : ℝ) (x : Fin 13 → ℝ) : Prop where
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V)
  next : |θ-phase| < 0.12 → ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w))

end Wits.Gaussian.V14.Outer.Ranking
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
variable {T : ℝ → ℝ} {θ : ℝ}
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
def initialCuts (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 13) :=
  if 2 ≤ i.val ∧ i.val ≤ 10 then c i.succ else Moving.Trial.short θ i

theorem initialShared (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 8) :
    c (Fill.Align.wideCut i) = initialCuts θ c (Fill.slot i) := by
  have hh : ∀ j, 2 ≤ (Fill.slot j).val ∧ (Fill.slot j).val ≤ 10 := by decide +kernel
  rw [initialCuts,if_pos (hh i)]
  rfl

theorem initialMoved (ht : T ∈ classical.canonical)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ)))) :
    Outer.Rows.Twelve.Moved (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ) := by
  have he := Moving.Trial.short_ends θ
  refine ⟨he.1,he.2,?_⟩
  intro i
  have h : ∀ j : Fin 13, 0 ≤ Outer.Rows.Twelve.radius j ∧
      (2 ≤ j.val ∧ j.val ≤ 10 → j=6 ∨ ∃ k, j = Outer.Rows.Twelve.free k ∧
          (Outer.Rows.Twelve.velocity k:ℤ) ≤ Outer.Rows.Twelve.radius j) := by decide +kernel
  by_cases ha : 2 ≤ i.val ∧ i.val ≤ 10
  · rcases (h i).2 ha with hi|⟨k,hi,hk⟩
    · subst i
      have hh : initialCuts θ (grid ht θ) 6 = grid ht θ 7 := rfl
      rw [hh,grid_anchor,(Fill.Align.pinned θ).1,sub_self,abs_zero]
      exact div_nonneg (by exact_mod_cast (h 6).1) (by norm_num)
    subst i
    exact (hv k).trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num))
  rw [initialCuts,if_neg ha,Moving.Trial.short,sub_self,abs_zero]
  exact div_nonneg (by exact_mod_cast (h i).1) (by norm_num)

def FirstSides := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → θ ≤ 3.348 →
  let x := initialCuts θ (grid ht θ)
  Moving.Short (Moving.Trial.delta12 θ x) ∧ EarlySides classical T (classical.fit T) θ x

end Wits.Gaussian.V14.InnerPaper.Near
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {x : Fin 13 → ℝ}
  {n : Outer.Rows.Twelve.Panel}

/-- The two ends both realize upper comparison policies with the true posterior.
    No tests on the actual competitor appear in the nominal credit. -/
theorem comparison_of_sides (ht : T ∈ classical.canonical)
    (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : credit12 θ x n) (he : EarlySides classical T (classical.fit T) θ x)
    (hs : ∀ i, c (Fill.Align.wideCut i) = x (Fill.slot i)) :
    Comparison12 θ c := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  refine ⟨x,n,hx,hs,hi,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅⟩ := he.first
    exact ⟨_,h₅,Fill.first_extension h₁ h₂ h₃ h₄ (canonical_policy ht) hk rfl⟩
  intro hθ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hθ
  exact ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩

theorem comparison_initial (ht : T ∈ classical.canonical)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))))
    (he : EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)))
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Comparison12 θ (grid ht θ) :=
  comparison_of_sides ht (initialMoved ht hv) hi he (initialShared θ (grid ht θ))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Trace Gain MatrixProof Outer.Ranking
def rankFifth (V : ℝ → ℝ) (a p q : ℝ) :=
  atCut p a q (Outer.intervalMean classical V a p) (Outer.intervalMean classical V p q)



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end
section
-- WarmBars.lean
section
/-! Affine bounds for the eight physical switches around a nearest cut.
All inequalities use integer comparisons against the original rank table.
The distance to the preceding mean is half the gap plus the imbalance. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

structure Band where
  lo : ℕ
  hi : ℕ
  rl : ℕ
  rh : ℕ
  da : ℕ
  db : ℕ
  dc : ℕ
  dd : ℕ
  ga : ℕ
  gb : ℕ
  gc : ℕ
  gd : ℕ

def post : Band := ⟨0,3348,6490,6770,3184200,15400,3328600,6900,6000000,0,7000000,0⟩
def near : Band := ⟨0,6740,5000,10000,3184200,15400,4000000,0,6000000,0,7000000,0⟩
def l1 : Band := ⟨3100,6740,6560,6880,3180870,16300,3295150,17200,6410100,22400,6528980,18400⟩
def l2 : Band := ⟨9660,13630,6770,7240,3119820,24200,3205520,27800,6246680,43200,6314930,44500⟩
def l3 : Band := ⟨16430,20870,7120,7770,3042330,29400,3110360,34300,6005890,59600,6063520,61400⟩
def l4 : Band := ⟨23550,28640,5000,11000,2968160,32500,3244480,31900,5784860,69200,5905820,69700⟩
def r1 : Band := ⟨6490,10120,6650,7040,3147010,21500,3261050,22300,6329140,34800,6438210,32100⟩
def r2 : Band := ⟨13140,17160,6940,7490,3082120,27000,3151950,31800,6130850,52100,6184610,54200⟩
def r3 : Band := ⟨20080,24650,7320,8080,3012940,30800,3137780,34000,5886480,65300,5965630,66500⟩
def r4 : Band := ⟨27400,32730,5000,11000,3013560,30900,3023390,39700,5792370,68900,5773650,74400⟩
def bands := [post,near,l1,l2,l3,l4,r1,r2,r3,r4]

def check (u : Band) (r : Outer.Ranking.Entry) :=
  if u.lo*80 ≤ 1000*(r.index+1) ∧ 1000*r.index ≤ u.hi*80 then
    decide (Outer.Ranking.Den*(u.rl*1000) ≤ r.rl ∧ r.rh ≤ Outer.Ranking.Den*(u.rh*1000) ∧
      Outer.Ranking.Den*(80*(u.da+1000000)+u.db*(r.index+1)) ≤
        Outer.Ranking.Den*(80*1000*(2100+r.first))+80*r.el ∧
      Outer.Ranking.Den*(80*1000*(2101+r.last))+80*r.eh ≤
        Outer.Ranking.Den*(80*(u.dc+1000000)+u.dd*r.index) ∧
      80*u.ga+u.gb*(r.index+1) ≤ 80*2000*(2100+r.first) ∧
      80*2000*(2101+r.last) ≤ 80*u.gc+u.gd*r.index)
  else true

def initial (r : Outer.Ranking.Entry) :=
  if r.index ≤ 267 then
    decide (Outer.Ranking.Den*3199900 ≤ r.dl ∧
      80*r.dh + Outer.Ranking.Den*(7400*(r.index+1)) ≤ Outer.Ranking.Den*(80*3311000) ∧
      r.lh ≤ Outer.Ranking.Den*6740000)
  else true

def checkAll (r : Outer.Ranking.Entry) := initial r && bands.all (fun u => check u r)


structure Measurement (u : Band) (s : Outer.Ranking.State) : Prop where
  forward : u.rl ≤ 1000*s.R ∧ 1000*s.R ≤ u.rh
  distance : u.da + u.db*s.c ≤ 1000000*(s.g/2+s.e) ∧
    1000000*(s.g/2+s.e) ≤ u.dc + u.dd*s.c
  separation : u.ga + u.gb*s.c ≤ 1000000*s.g ∧ 1000000*s.g ≤ u.gc + u.gd*s.c

theorem den_pos : (0:ℝ) < Outer.Ranking.Den := by unfold Outer.Ranking.Den; positivity



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmMotionRows.lean
section
/-! Each switch has two adjacent packet means. The packet shared by
consecutive rows is counted once, via the separation at the intermediate
switch. The test on each nominal coordinate uses the phase ellipse. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

variable {u v m n : ℝ}




def line (i j : ℤ) : List ℤ :=
  [80000000000000000*i+1317849849407312664*j,1317849849407312664*j]

theorem line_eq (i j : ℤ) (θ : ℝ) :
    Outer.curve (line i j) (Outer.Arc.argument θ) = (i + 10*(j:ℝ)*θ)/10000 := by
  simp only [line,Outer.curve,Outer.evaluate,Outer.cheb,Outer.ordinate,Outer.scale,
    Outer.Arc.argument,Nat.reduceAdd]
  push_cast
  ring

theorem compare (k : Fin 13) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (Outer.Arc.cuts k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (line i j) (Outer.Arc.cuts k)) = true)
    {x r : ℝ} (hb : |10000*x-((i:ℝ)+10*j*θ)| ≤ 10000*r-e) :
    |x-Moving.Trial.short θ k| ≤ r := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  change |x-Outer.curve (Outer.Arc.cuts k) (Outer.Arc.argument θ)| ≤ r
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFour.lean
section
/-! Propagate the adjacent means through four rows in each direction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmPhysical.lean
section
/-! Apply the row calculation to the true adjacent switches of every
oriented representative. Reflection of the mean is measure-theoretic. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}




def SidesOnly := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end

section
-- WarmMeanProbe.lean
section
/-! Affine enclosures for the means on the complete intervals. On a
positive source interval the Gaussian mean shifts towards its left end.
This permits wider negative deviations on the outer cells. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}


structure TraceBand (p q m A : ℝ) : Prop where
  width : q-p ≤ 8.35
  lower : A - 0.34 ≤ m
  refined : 9 ≤ p ∨ A - 0.21 ≤ m
  upper : m ≤ A + 0.20

theorem nominal_mean (k : Fin 12) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e)
      (Outer.minus (Outer.Arc.constant k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e)
      (Outer.minus (line i j) (Outer.Arc.constant k)) = true) :
    |10000*Outer.Arc.value k (Outer.Arc.argument θ)-((i:ℝ)+10*j*θ)| ≤ e := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  rw [Outer.Arc.value,abs_le]
  constructor <;> linarith only [h₁,h₂]

variable {f : ℝ → ℝ} {A : ℝ}

theorem TraceBand.values (h : TraceBand p q (Outer.intervalMean classical f p q) A)
    (hp : p < q) (hf : Outer.Branch f p q) {x : ℝ} (hx : x ∈ Icc p q) :
    |f x-A| ≤ 0.57 := by
  have hl := mean_ge_start hp hf
  have hu := mean_le_end hp hf
  have h₁ := hf.difference le_rfl hx.2 hx.1
  have h₂ := hf.difference hx.1 le_rfl hx.2
  rw [abs_le]
  refine ⟨?_,by linarith only [hl,h.upper,h₁.2,h.width,hx.2]⟩
  rcases h.refined with hs|hs
  · have hm : Outer.intervalMean classical f p q ≤ f p + 0.042*(25/p) := by
      apply Outer.mean_upper rfl (by linarith only [hs]) hp (hf.integrable classical)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      linarith only [(hf.difference le_rfl hy.2 hy.1.le).2]
    have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hs
    linarith only [hm,hb,h₁.1,h.lower]
  linarith only [hs,hu,h₂.2,h.width,hx.1]

theorem TraceBand.diameter {m : ℝ} (h : TraceBand p q m A)
    (hf : Outer.Branch f p q) {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
    f x - f y ≤ 0.42 := by
  have h₁ := (hf.difference hx.1 le_rfl hx.2).1
  have h₂ := (hf.difference le_rfl hy.2 hy.1).1
  have h₃ := (hf.difference le_rfl le_rfl (hx.1.trans hx.2)).2
  linarith only [h₁,h₂,h₃,h.width]

theorem TraceBand.core (h : TraceBand p q (Outer.intervalMean classical f p q) A)
    (hp : p < q) (hf : Outer.Branch f p q) (ht : EqOn T f (Ioo p q)) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical p q) T A := by
  refine ⟨?_,f '' Ioo p q,?_,?_⟩
  · filter_upwards [Outer.Rows.cell_ae classical p q] with x hx
    rw [ht hx]
    exact h.values hp hf (Ioo_subset_Icc_self hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  filter_upwards [Outer.Rows.cell_ae classical p q] with x hx
  exact ⟨x,hx,(ht hx).symm⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmBoth.lean
section
/-! Interval estimates with shared packet means on each side of the pin. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmActual.lean
section
/-! Row means and the last switch ranges on the actual common grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

variable {c : Fin 14 → ℝ}

def RangeAt (p q m A : ℝ) (back : Bool) :=
  if back then TraceBand (-q) (-p) (-m) (-A) else TraceBand p q m A

def Means (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 12, 2 ≤ i.val → i.val ≤ 9 →
    let a := c i.castSucc.succ
    let b := c i.succ.succ
    RangeAt a b (Outer.intervalMean classical T a b) (Outer.Arc.value i (Outer.Arc.argument θ))
      (decide (i.val < 6))

structure Outside (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  incoming : -c 3 ∈ Icc (23.65:ℝ) 28.40
  outgoing : c 11 ∈ Icc (27.55:ℝ) 32.47
  near : |θ-phase| ≤ 0.12 → 31.37 ≤ c 11



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
end
