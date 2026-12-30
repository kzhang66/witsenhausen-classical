/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP51Narrow_T
public import WitsBenchmark.V14OuterRankBase

public import WitsBenchmark.CP60Shifts_T
public import WitsBenchmark.CP58ArcAll_T

public import WitsBenchmark.CP49Real_T

/- Source module: CP55Projection_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}

def central_span (r : Outer.Ranking.Entry) :=
  if r.index = 263 then decide (r.lh ≤ Outer.Ranking.Den*6695000 ∧
    Outer.Ranking.Den*6568000 ≤ r.rl ∧ r.rh ≤ Outer.Ranking.Den*6766000)
  else true






end Wits.Gaussian.V14.InnerPaper.Near
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP60Travel_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ p s q a b : ℝ}

/-- Local data on canonical policies only. -/
def Continuation := ∀ V ∈ classical.canonical, Passage classical V ∧
  MainAndOuter (R (classical.fit V)) V ∧ LaterOnly classical V

theorem completed (ht : T ∈ classical.canonical) (g : Continuation)
    (hb : b ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b) :
    Outer.Branch (pieceAt T b) a b := by
  obtain ⟨hf,hi,he⟩ := g T ht
  exact piece_branch ht hn (Stability.positive ht hf hi he hb hj hk hn)

structure Live (T : ℝ → ℝ) (s q : ℝ) : Prop where
  branch : Outer.Branch (pieceAt T q) s q
  risk : ∀ {x}, x ∈ Icc s q → R (classical.fit T) (pieceAt T q x) < 0.283

/-- The successor need not lie below 41. Its incoming center provides the
    6.21 bound, whereas the preceding step gives the true trace cost. -/
theorem outgoing (ht : T ∈ classical.canonical) (g : Continuation)
    (hs : s ∈ Icc (23.5:ℝ) 32.56) (hp : p ∈ jumps T) (hj : s ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p s) (hn' : MatrixProof.Next T s q) :
    Live T s q ∧ T s-s ∈ Ico (1.9:ℝ) 5.85 ∧ R (classical.fit T) (T s) < 0.22 ∧
    q - Outer.intervalMean classical T s q ≤ 6.21 := by
  obtain ⟨hf,_,he⟩ := g T ht
  obtain ⟨hb,hr,_⟩ := outward_arc ht hf he
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩ hj hq hn'
  obtain ⟨_,_,b,_,r,_,_,hr',_,_,hen,hw,hi,⟨_,_,_,H,hv⟩,_⟩ := hf
  have hx : b < s := by linarith only [hw.2,hs.1]
  have hu : 6.45 ≤ r := by linarith only [hr'.start.1,hen.1.1]
  obtain ⟨u,d,y,_,_,_,hprev,hy⟩ := positioned_step ht H hi hu hv hx
    (by linarith only [hs.2]) hp hj hn
  refine ⟨⟨hb,fun hx => hr _ hx⟩,?_,?_,?_⟩
  · rw [hy];exact hprev.displacement
  · rw [hy];exact hprev.nextRisk
  obtain ⟨a,v,z,_,hi',hs'⟩ := after_position H hv ht hj hx (by linarith only [hs.2])
  have hq' := following_cut ht hi' hs' hq hn'
  have hm := mean_ge_start hn'.1 hb
  rw [piece_mean,piece_inner hn'.1] at hm
  linarith only [hq',hm,hi'.offset.2,hs'.advance.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end
section
-- WarmComplete.lean
section
/-! Passing from oriented moments to the pointwise comparison on
complete cells. The quantitative tests below 19.70 are kept explicit.
Higher cells already follow from the continuation theorem. -/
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


def Uniform (T : ℝ → ℝ) (a b A : ℝ) :=
  (∀ x ∈ Ioo a b, |T x-A| ≤ 0.57) ∧ Outer.Rows.Diameter (T '' Ioo a b) 0.42

variable {A : ℝ}

theorem control (ht : T ∈ classical.canonical) (g : Continuation)
    (hb : b ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b)
    (hm : TraceBand a b (Outer.intervalMean classical T a b) A) :
    Uniform T a b A := by
  have hf := completed ht g hb hj hk hn
  have hm' : TraceBand a b (Outer.intervalMean classical (pieceAt T b) a b) A := by
    rw [piece_mean];exact hm
  constructor
  · intro x hx
    rw [←piece_inner (T:=T) hx.2]
    exact hm'.values hn.1 hf (Ioo_subset_Icc_self hx)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [←piece_inner (T:=T) hx.2,←piece_inner (T:=T) hy.2]
  exact hm.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)

theorem reversed (ht : T ∈ classical.canonical) (g : Continuation)
    (ha : -a ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b)
    (hm : TraceBand (-b) (-a) (-Outer.intervalMean classical T a b) (-A)) :
    Uniform T a b A := by
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj' (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have hn' := next_reflected ht hn
  rw [←mean_flip ht] at hm
  obtain ⟨hx,hdiam⟩ := control hv g ha (hj' _ hk) (hj' _ hj) hn' hm
  have step {x : ℝ} (hz : x ∈ Ioo a b) : -x ∈ Ioo (-b) (-a) :=
    ⟨neg_lt_neg hz.2,neg_lt_neg hz.1⟩
  have eq {x : ℝ} (hz : x ∈ Ioo a b) : sideLaw false T (-x) = -T x := by
    have hs := side_eq ht false (hn'.2 _ (step hz))
    change -T (- -x) = _ at hs
    rw [neg_neg] at hs
    exact hs.symm
  constructor
  · intro x hz
    have hf := hx _ (step hz)
    rwa [eq hz,neg_sub_neg,abs_sub_comm] at hf
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hh := hdiam _ ⟨-y,step hy,eq hy⟩ _ ⟨-x,step hx,eq hx⟩
  rwa [neg_sub_neg] at hh

theorem Uniform.transfers {S : ℝ → ℝ} (hu : Uniform T a b A)
    (hs : EqOn S T (Ioo a b)) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) S A := by
  refine ⟨?_,T '' Ioo a b,hu.2,?_⟩
  · filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
    rw [hs hx]
    exact hu.1 x hx
  filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
  exact ⟨x,hx,(hs hx).symm⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
-- WarmOutray.lean
section
/-! Construction data for the two penultimate rays. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}

variable {s t A : ℝ}

structure Outray (T : ℝ → ℝ) (p s q : ℝ) : Prop where
  place : s ∈ Icc (23.5:ℝ) 32.47
  left : MatrixProof.Next T p s
  right : MatrixProof.Next T s q
  length : s-p ≤ 8.35
  span : q-s < 10.06
  prior : Outer.Branch (pieceAt T s) p s
  next : Live T s q
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt T q) s q -
    Outer.intervalMean classical (pieceAt T s) p s
  offset : Outer.intervalMean classical (pieceAt T q) s q-s ∈ Icc (3.47:ℝ) 4.15

theorem Outray.incident (h : Outray T p s q) :
    6.78 < T s-leftSignal T s ∧ T s ≤ s+4.15 := by
  have hg : Outer.Branch (pieceAt T q) s q := h.next.branch
  have hh := (Outer.branch_incident h.left.1 h.right.1 h.length h.prior hg
    (Outer.retained12 h.gap) h.offset.2).gap12 rfl h.place.1
  rwa [piece_right,piece_inner h.right.1] at hh

theorem Outray.trace (h : Outray T p s q) (hz : z ∈ Icc s q) (hw : z-s ≤ 9.1) :
    s+3 ≤ pieceAt T q z ∧ pieceAt T q z ≤ s+4.57 ∧
    pieceAt T q z-pieceAt T q s ≤ 0.42 ∧ R (classical.fit T) (pieceAt T q z) ≤ 0.283 := by
  have hg : Outer.Branch (pieceAt T q) s q := h.next.branch
  have hm := mean_le_end h.right.1 hg
  have hl := hg.difference hz.1 le_rfl hz.2
  have hu := hg.difference le_rfl hz.2 hz.1
  have hb := mean_ge_start h.right.1 hg
  exact ⟨by linarith only [hm,h.offset.1,hl.2,h.span,hz.1],
    by linarith only [hb,h.offset.2,hw,hu.2],
    by linarith only [hw,hu.2],(h.next.risk hz).le⟩

theorem Outray.select {S : ℝ → ℝ} (h : Outray T p s q)
    (hu : Uniform T p s A) (hz : z ∈ Icc s q) (hb : z ≤ b) (hw : b-s ≤ 9.1)
    (ho : EqOn S T (Ioo p s))
    (hf : ∀ x ∈ Ioo s b, S x = pieceAt T q (min x z)) :
    ∃ u : Outer.Rows.Ray classical S p s b A, u.g u.z=pieceAt T q z := by
  refine ⟨⟨pieceAt T s,pieceAt T q,q,z,h.left.1,h.right.1,h.length,hz,hb,
    h.prior,h.next.branch,h.gap,h.offset.2,?_,(h.trace hz (by linarith only [hb,hw])).2.2.1,
    ?_,hf⟩,rfl⟩
  · intro x hx
    rw [ho hx]
    exact hu.1 x hx
  intro x hx
  exact (ho hx).trans (piece_inner hx.2).symm

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
end

/- Source module: CP63Physical_T -/
@[expose] public section

/-! The two preceding branches for an actual pair of outer jumps. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {r a c k m n : ℝ}

def queryWidth : Query :=
  ⟨31590,32360,⟨7970001,8180000,10001,1989999,3819001,4044999,8040000,1,19999999⟩⟩






end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

/- Source module: CP60Shore_T -/
@[expose] public section

-- V14OuterE22ZArc c537a6e5a819318af4c01d6099db88e9452b7ba73cd6f8b21b4cde1951fef46a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
variable {p : Parameters} {C : List ℤ} {z m : ℤ} {θ t : ℝ}
def c₂ (C : List ℤ) := C.tail.tail.headD 0
def gradient (C : List ℤ) (z : ℤ) := c1 C+4*z*c₂ C
def affine (m z : ℤ) (C : List ℤ) : Bool :=
  C.tail.tail.tail.length+3 ≤ phaseA.depth+1 &&
  0 ≤ c₂ C &&
  m*(phaseA.scale:ℤ)*scale + 10000*(summed phaseA Int.natAbs 3 C.tail.tail.tail:ℤ) <
    (10000*(c0 C-3*c₂ C) + min (-10000*gradient C z) (10325*gradient C z))*(phaseA.scale:ℤ)

theorem arc_interval (hθ : 0 ≤ θ) (he : θ ≤ 3.348) :
    Arc.argument θ ∈ Icc (-1:ℝ) 1.0325 := by
  unfold Arc.argument
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
  linarith

theorem arc_axis (hx : t ∈ Icc (-1:ℝ) 1.0325) :
    |t| ≤ phaseA.value ∧ |t| ≤ (10325:ℕ)/(10000:ℝ) := by
  constructor <;> rw [abs_le] <;> norm_num [phaseA,Axis.value] <;>
    constructor <;> linarith only [hx.1,hx.2]

theorem second_form (C : List ℤ) (t : ℝ) :
    curve C t = ordinate (c0 C)+t*ordinate (c1 C) + (2*t^2-1)*ordinate (c₂ C) +
      evaluate t ordinate 3 C.tail.tail.tail := by
  rw [curve_split]
  unfold c₂
  generalize C.tail.tail = L
  cases L <;> simp [evaluate,cheb,ordinate]
  ring

theorem lower_affine (hx : t ∈ Icc (-1:ℝ) 1.0325) (hz : z=1 ∨ z= -1)
    (hc : affine m z C = true) : (m:ℝ)/10000 < curve C t := by
  simp only [affine,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hn,hc⟩,hi⟩ := hc
  have hp : 0 < (phaseA.scale:ℝ) := by unfold Axis.scale phaseA;positivity
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hb := (abs_le.mp (evaluate_bound (by decide)
    (by norm_num [phaseA,Axis.value]) (arc_axis hx).1 (fun c _ => ordinate_le c) hn)).1
  have hh : (↑(min (-10000*gradient C z) (10325*gradient C z)):ℝ) ≤ 10000*t*gradient C z := by
    rcases le_total 0 (gradient C z:ℝ) with h|h
    · refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_left _ _)) ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx.1 h]
    refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_right _ _)) ?_
    push_cast
    linarith only [mul_le_mul_of_nonpos_right hx.2 h]
  have hv := (Int.cast_lt (R:=ℝ)).mpr hi
  push_cast at hv hh
  have ht : 2*(t-z)^2 * c₂ C * phaseA.scale ≥ 0 :=
    mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast hc)) hp.le
  have hm : (m:ℝ)*phaseA.scale*scale <
      10000*((c0 C:ℝ)+t*c1 C+(2*t^2-1)*c₂ C)*phaseA.scale -
      10000*(summed phaseA Int.natAbs 3 C.tail.tail.tail:ℝ) := by
    have hu := mul_le_mul_of_nonneg_right hh hp.le
    unfold gradient at hu hv
    rcases hz with rfl|rfl <;> push_cast at hu hv ht <;> linarith only [hv,hu,ht]
  rw [second_form]
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl hb)
  rw [ordinate,ordinate,ordinate,Nat.cast_mul]
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ)<10000*phaseA.scale*scale by positivity)).mp
  convert hm using 1 <;> field_simp [hs.ne',hp.ne'] <;> ring

theorem arc_terminals (hx : t ∈ Icc (-1:ℝ) 1.0325) :
    31.89 < -Arc.location 1 t ∧ 36.08 < Arc.location 11 t ∧
    -Arc.location 2 t ∈ Ioo (24.08:ℝ) 32.04 ∧
    Arc.location 10 t ∈ Ioo (27.98:ℝ) 32.04 ∧
    -Arc.value 0 t ∈ Ioo (35.97:ℝ) 44.74 ∧ Arc.value 11 t ∈ Ioo (35.97:ℝ) 44.74 := by
  have f {m : ℤ} {C : List ℤ} (hc : affine m 1 (minus [] C) = true) :
      (m:ℝ)/10000 < -curve C t := by
    have hh := lower_affine hx (.inl rfl) hc
    rw [curve_minus,show curve [] t = 0 from rfl,zero_sub] at hh
    exact hh
  have g {m : ℤ} {C : List ℤ} (hc : affine m (-1) C = true) :=
    lower_affine hx (.inr rfl) hc
  have upper {m : ℤ} {C : List ℤ} (hc : Outer.lower phaseA 10325 m C = true) :=
    lower_curve (by decide) (by norm_num [phaseA,Axis.value]) (arc_axis hx).1 (arc_axis hx).2 hc
  have lo := f (m:=318900) (C:=Arc.cuts 1) (by decide +kernel)
  have hi := g (m:=360800) (C:=Arc.cuts 11) (by decide +kernel)
  have r₁ := f (m:=240800) (C:=Arc.cuts 2) (by decide +kernel)
  have r₂ := upper (m:=-320400) (C:=Arc.cuts 2) (by decide +kernel)
  have r₃ := g (m:=279800) (C:=Arc.cuts 10) (by decide +kernel)
  have r₄ := upper (m:=-320400) (C:=minus [] (Arc.cuts 10)) (by decide +kernel)
  have u₁ := f (m:=359700) (C:=Arc.constant 0) (by decide +kernel)
  have u₂ := upper (m:=-447400) (C:=Arc.constant 0) (by decide +kernel)
  have u₃ := g (m:=359700) (C:=Arc.constant 11) (by decide +kernel)
  have u₄ := upper (m:=-447400) (C:=minus [] (Arc.constant 11)) (by decide +kernel)
  rw [curve_minus,show curve [] t = 0 from rfl] at r₄ u₄
  push_cast at lo hi r₁ r₂ r₃ r₄ u₁ u₂ u₃ u₄
  unfold Arc.location Arc.value
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [lo,hi,r₁,r₂,r₃,r₄,u₁,u₂,u₃,u₄]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZLoc12 f4b8a051a1300eb0f59410bcd10aa6c1e691f11d61894798147fc580444b6d68
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
variable {p : Parameters} {C : List ℤ} {a b r r₀ z θ t U v : ℝ}

theorem conservative_capture (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.348) :
    40.18 < Arc.location 11 (Arc.argument θ) ∧ 31.80 < Arc.location 10 (Arc.argument θ) ∧
    -Arc.location 1 (Arc.argument θ) < 32.13 := by
  have hl : 0.927 ≤ Arc.argument θ := by
    unfold Arc.argument
    unfold phase at hθ
    rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    linarith only [(abs_le.mp hθ).1]
  have hu : Arc.argument θ ≤ 1.0374 := by
    unfold Arc.argument
    rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
    linarith only [he]
  have h₁ := lower_rising hl hu (C:=Arc.cuts 11) (m:=401800) (by decide +kernel)
  have h₂ := lower_rising hl hu (C:=Arc.cuts 10) (m:=318000) (by decide +kernel)
  have h₃ := lower_rising hl hu (C:=Arc.cuts 1) (m:=-321300) (by decide +kernel)
  push_cast at h₁ h₂ h₃
  unfold Arc.location
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

structure Spacing (r₀ b U : ℝ) : Prop where
  lower : 7.73 < b-r₀
  upper : b-r₀ < 8.67
  offset : U-b ∈ Ioo (3.9:ℝ) 4.6
  long : 11.80 < U-r₀

theorem spacing (ht : |t| ≤ phaseA.value) :
    Spacing (-Arc.location 2 t) (-Arc.location 1 t) (-Arc.value 0 t) ∧
    Spacing (Arc.location 10 t) (Arc.location 11 t) (Arc.value 11 t) := by
  have l₁ := lower12 (C:=Arc.cuts 2) (D:=Arc.cuts 1) (m:=77300) ht (by decide +kernel)
  have l₂ := lower12 (C:=Arc.cuts 1) (D:=Arc.cuts 2) (m:=-86700) ht (by decide +kernel)
  have l₃ := lower12 (C:=Arc.cuts 1) (D:=Arc.constant 0) (m:=39000) ht (by decide +kernel)
  have l₄ := lower12 (C:=Arc.constant 0) (D:=Arc.cuts 1) (m:=-46000) ht (by decide +kernel)
  have l₅ := lower12 (C:=Arc.cuts 2) (D:=Arc.constant 0) (m:=118000) ht (by decide +kernel)
  have r₁ := lower12 (C:=Arc.cuts 11) (D:=Arc.cuts 10) (m:=77300) ht (by decide +kernel)
  have r₂ := lower12 (C:=Arc.cuts 10) (D:=Arc.cuts 11) (m:=-86700) ht (by decide +kernel)
  have r₃ := lower12 (C:=Arc.constant 11) (D:=Arc.cuts 11) (m:=39000) ht (by decide +kernel)
  have r₄ := lower12 (C:=Arc.cuts 11) (D:=Arc.constant 11) (m:=-46000) ht (by decide +kernel)
  have r₅ := lower12 (C:=Arc.constant 11) (D:=Arc.cuts 10) (m:=118000) ht (by decide +kernel)
  push_cast at l₁ l₂ l₃ l₄ l₅ r₁ r₂ r₃ r₄ r₅
  unfold Arc.location Arc.value
  constructor
  · refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith only [l₁,l₂,l₃,l₄,l₅]
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith only [r₁,r₂,r₃,r₄,r₅]

theorem cleared (hs : Spacing r₀ b U) (hr : |r-r₀| ≤ 0.43)
    (hv : r ≤ 32.47) (ha : a-r ∈ Icc (3:ℝ) 4.57) :
    let z := min (b-0.67) 34.5
    b-r ∈ Ioo (7.3:ℝ) 9.1 ∧ U-a ∈ Ioo (6.8:ℝ) 11 ∧
    r < z ∧ z ≤ b ∧ |z-a| ≤ b-a ∧ z ≤ min (b-0.46) 34.5 := by
  intro z
  have hh : b-r ∈ Ioo (7.3:ℝ) 9.1 :=
    ⟨by linarith only [hs.lower,(abs_le.mp hr).2],
      by linarith only [hs.upper,(abs_le.mp hr).1]⟩
  have hz : z ≤ b := (min_le_left _ _).trans (by linarith)
  refine ⟨hh,⟨?_,?_⟩,lt_min ?_ ?_,hz,abs_le.mpr ⟨?_,?_⟩,min_le_min ?_ le_rfl⟩
  · linarith only [hs.long,ha.2,(abs_le.mp hr).2]
  · linarith only [hh.2,ha.1,hs.offset.2]
  · linarith only [hh.1]
  · linarith only [hv]
  · have hm : 2*a-b ≤ z := le_min (by linarith only [ha.2,hh.1])
      (by linarith only [hv,ha.2,hh.1])
    linarith only [hm]
  · linarith only [hz]
  linarith

theorem secondary_placement (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.348)
    (hw : |v- -Arc.location 1 (Arc.argument θ)| ≤ 0.43)
    (hr : |r-Arc.location 10 (Arc.argument θ)| ≤ 0.43) :
    v ∈ Icc (31.46:ℝ) 32.56 ∧ 31.37 ≤ r ∧ 40.18 ≤ Arc.location 11 (Arc.argument θ) ∧
    min (Arc.location 11 (Arc.argument θ)-0.67) 34.5 = 34.5 := by
  have h₀ : 0 ≤ θ := by unfold phase at hθ;linarith only [(abs_le.mp hθ).1]
  obtain ⟨hh,hh',hu⟩ := conservative_capture hθ he
  have hl := (arc_terminals (arc_interval h₀ he)).1
  exact ⟨⟨by linarith only [hl,(abs_le.mp hw).1],by linarith only [hu,(abs_le.mp hw).2]⟩,
    by linarith only [hh',(abs_le.mp hr).1],hh.le,min_eq_right (by linarith only [hh])⟩

theorem dominance (hp : p.σ = 5) (hz : 0 ≤ z) (r : ℝ) :
    Q p (r+z)/Q p r ≤ Real.exp (-r*z/25) := by
  rw [div_le_iff₀ (Q_pos _ _)]
  apply (Gap.Cross.translation hp hz _).trans
  apply mul_le_mul_of_nonneg_right _ (Q_pos _ _).le
  apply Real.exp_le_exp.mpr
  unfold Gap.Cross.exponent
  linarith only [sq_nonneg z]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

section
end
section
-- WarmFifthData.lean
section
/-! Bounds used for the left fifth switch. The last two query ranges
apply after the first cost comparison, with the third cut pinned down
by its own Gaussian displacement cost. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}

variable {s t v m n θ : ℝ}

def tail33 : Query := ⟨33000,34500,⟨8060000,8500000,995000,1250000,1,19999999,9000000,1,19999999⟩⟩
def tail32 : Query := ⟨31100,32800,⟨7940000,8215000,999000,1220000,1,19999999,9000000,1,19999999⟩⟩
def third17 : Query := ⟨16490,17130,⟨1,14999999,1,19999999,3380000,3504000,9000000,1,19999999⟩⟩
def fourth24 : Query := ⟨23650,24650,⟨7430000,7605000,1,19999999,1,19999999,9000000,1,19999999⟩⟩

def extra : List Query := [tail33,tail32,third17,fourth24]

theorem affine_cut (k : Fin 13) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (Outer.Arc.cuts k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (line i j) (Outer.Arc.cuts k)) = true) :
    |10000*Moving.Trial.short θ k-((i:ℝ)+10*j*θ)| ≤ e := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  change |10000*Outer.curve (Outer.Arc.cuts k) (Outer.Arc.argument θ)-_| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFifthCases.lean
section
/-! The first terminal cutoff and the sharper second-stage switch. -/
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
-- WarmFifthActual.lean
section
/-! Quantitative consequence on the actual left ray. -/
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

end

section
-- WarmHalfRay.lean
section
/-! Preparation of one filled half-line. The function defining the
receiver trial need not agree with the canonical law on a tie. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}


structure CompleteRay (T : ℝ → ℝ) (p s b A U : ℝ) : Prop where
  data : ∃ q : Ray classical T p s b A, q.Last12 U 44

structure Filled (T h : ℝ → ℝ) (p s b A U z a : ℝ) : Prop where
  start : s < z
  cutoff : z ≤ b
  level : a ∈ Icc (10:ℝ) U
  prepare : ∀ l V β, 10 ≤ l → V ∈ Icc l 45 → β ≤ 2.02 →
    Side T h (-l) a (-V) U a 6.8 12.5 11 91 2.02 β s z b 44
  bounds : ∀ {z₀ b₀ s₀}, z₀ ≤ z → b₀ ≤ b → s₀ ≤ s → Bounds a z b s U z₀ b₀ s₀
  ray : ∀ S, EqOn S (half T z a b U) (Ioi 0) → CompleteRay S p s b A U

theorem policy_side (ht : T ∈ classical.canonical) (k : Bool) :
    Remote.Policy classical (orient k T) (orient k (classical.fit T)) := by
  cases k
  · exact Remote.reflect_policy (Remote.canonical_policy ht)
  exact Remote.canonical_policy ht

theorem Outray.filled (ht : T ∈ classical.canonical) {k : Bool}
    (h : Outray (sideLaw k T) p s q)
    (hu : Uniform (sideLaw k T) p s A)
    (hs : 23.65 ≤ s) (hspacing : Spacing r b U) (hr : |s-r| ≤ 0.43)
    (hb : U ∈ Ioo (35.97:ℝ) 44.74)
    (he : min (b-0.67) 34.5 < q) :
    ∃ a, Filled (orient k T) (orient k (classical.fit T)) p s b A U (min (b-0.67) 34.5) a := by
  let V := sideLaw k T
  let z := min (b-0.67) 34.5
  let a := pieceAt V q z
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hspan : b-s ≤ 9.1 := by linarith only [hspacing.upper,(abs_le.mp hr).1]
  have hstart : s < z :=
    lt_min (by linarith only [hspacing.lower,(abs_le.mp hr).2]) (by linarith only [h.place.2])
  have hcut : z ≤ b := (min_le_left _ _).trans (by linarith)
  have ha : a = V z := piece_inner he
  have hd := h.trace (show z ∈ Icc s q from ⟨hstart.le,he.le⟩) (by linarith only [hspan,hcut])
  have hl : s+3 ≤ a := hd.1
  have hh : a ≤ s+4.57 := hd.2.1
  have hm : a-s ∈ Icc (3:ℝ) 4.57 := ⟨by linarith only [hl],by linarith only [hh]⟩
  obtain ⟨_,hoff,_,_,hlen,_⟩ := cleared hspacing hr h.place.2 hm
  have hrisk : R (orient k (classical.fit T)) a ≤ 0.283 := by
    rw [←side_fit ht k]
    exact hd.2.2.2
  have hoa : Opt (classical.k^2) (R (orient k (classical.fit T))) z a := by
    rw [ha,←side_fit ht k]
    exact (Remote.canonical_policy hv).opt _
  have hor : Opt (classical.k^2) (R (orient k (classical.fit T))) s (leftSignal V s) := by
    rw [←side_fit ht k]
    exact V13.Expansion.left_opt hv s
  have hgap : 6.78 ≤ a-leftSignal V s := by
    have hw : 0 ≤ pieceAt V q z-pieceAt V q s :=
      (h.next.branch.difference le_rfl he.le hstart.le).1
    rw [piece_inner h.right.1] at hw
    have hg : 6.78 < V s-leftSignal V s := h.incident.1
    change 0 ≤ a-V s at hw
    linarith only [hw,hg]
  have hU : U ∈ Icc (35.97:ℝ) 44.74 := Ioo_subset_Icc_self hb
  refine ⟨a,hstart,hcut,⟨by linarith only [hl,hs],by linarith only [hoff.1]⟩,
    fun _ _ _ h₁ h₂ h₃ => prepare12 (policy_side ht k) rfl hoa hor hrisk hs hstart.le hcut
      h₁ h₂ hlen hgap hU (Ioo_subset_Icc_self hoff) h₃,?_,?_⟩
  · exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃,hl,hspan,hU,Ioo_subset_Icc_self hspacing.offset⟩
  intro S hS
  have hp : 0 < p := by linarith only [hs,h.length]
  have ho : EqOn S V (Ioo p s) := by
    intro x hx
    rw [hS (hp.trans hx.1 : 0 < x),half,if_pos (hx.2.le.trans (hstart.le.trans hcut)),
      keptValue,if_pos (hx.2.le.trans hstart.le)]
    exact side_eq ht k (h.left.2 _ hx)
  have hf (x : ℝ) (hx : x ∈ Ioo s b) : S x = pieceAt V q (min x z) := by
    have hx' : 0 < x := hp.trans (h.left.1.trans hx.1)
    rw [hS hx',half,if_pos hx.2.le,keptValue]
    by_cases hxz : x ≤ z
    · have hxq : x < q := hxz.trans_lt he
      rw [if_pos hxz,min_eq_left hxz,piece_inner hxq]
      exact side_eq ht k (h.right.2 _ ⟨hx.1,hxq⟩)
    rw [if_neg hxz,min_eq_right (le_of_not_ge hxz)]
  obtain ⟨v,_⟩ := h.select hu ⟨hstart.le,he.le⟩ hcut hspan ho hf
  refine ⟨v,Or.inl ?_⟩
  intro x hx
  have hx' : 0 < x := hp.trans (h.left.1.trans (hstart.trans (hcut.trans_lt hx.1)))
  rw [hS hx',half,if_neg (not_le.mpr hx.1)]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmShores.lean
section
/-! Both actual rays meet the hypotheses for filling the two terminal
cells. No assumptions are made about symmetry of the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {c : Fin 14 → ℝ}

def coast (θ : ℝ) (i : Fin 12) := Outer.Arc.value i (Outer.Arc.argument θ)
def east (θ : ℝ) := Moving.Trial.short θ 11
def west (θ : ℝ) := -Moving.Trial.short θ 1
def stopWest (θ : ℝ) := min (west θ-0.67) 34.5

def EastReady (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ a : ℝ) :=
  Filled T (classical.fit T) (c 10) (c 11) (east θ) (coast θ 9) (coast θ 11) 34.5 a
def WestReady (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ a : ℝ) :=
  Filled (flipLaw T) (flipLaw (classical.fit T)) (-c 4) (-c 3) (west θ)
    (-coast θ 2) (-coast θ 0) (stopWest θ) a

theorem uniform_by_branch (hn : MatrixProof.Next T a b)
    (hf : Outer.Branch (pieceAt T b) a b)
    (hm : TraceBand a b (Outer.intervalMean classical T a b) A) :
    Uniform T a b A := by
  have hm' : TraceBand a b (Outer.intervalMean classical (pieceAt T b) a b) A := by
    rw [piece_mean];exact hm
  constructor
  · intro x hx
    rw [←piece_inner (T:=T) hx.2]
    exact hm'.values hn.1 hf (Ioo_subset_Icc_self hx)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [←piece_inner (T:=T) hx.2,←piece_inner (T:=T) hy.2]
  exact hm.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end

section
-- WarmStripTest.lean
section
/-! The two adjacent actual policies supply both one-sided traces of
the reflected switch and the 4.2 units of regularity needed beyond it. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {w : ℝ}

theorem restricted {f : ℝ → ℝ} (h : Outer.Branch f p q) (hp : p ≤ a) (hq : b ≤ q) :
    Outer.Branch f a b :=
  ⟨h.continuous.mono (Icc_subset_Icc hp hq),fun i hi => h.derivs i (Ioo_subset_Ioo hp hq hi)⟩

structure StripData (T : ℝ → ℝ) (s w q b : ℝ) : Prop where
  strip : Strip classical (flipLaw T) (flipLaw (classical.fit T))
    (pieceAt (sideLaw false T) w) (pieceAt (sideLaw false T) q) w b
  span : w-s ≤ 8.35
  jump : 7.35 ≤ pieceAt (sideLaw false T) q w-pieceAt (sideLaw false T) w w
  last : pieceAt (sideLaw false T) q w ∈ Icc (10:ℝ) 45

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmPastRay.lean
section
/-! The canonical right-continuous representative after reflection
uses the opposite side of a tie. At the single cutoff itself the
original reflected trial uses precisely the left trace. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {w : ℝ}

theorem ray_past (ht : T ∈ classical.canonical)
    (h : Outray (sideLaw false T) p s w) (hu : Uniform (sideLaw false T) p s A)
    (hd : StripData T s w q b) (hs : s ≤ 28.40)
    {S : ℝ → ℝ}
    (hS : EqOn S (past (flipLaw T) w b (pieceAt (sideLaw false T) w w)
      (pieceAt (sideLaw false T) q w)) (Ioi 0)) :
    CompleteRay S p s b A U := by
  let V := sideLaw false T
  obtain ⟨hv,he⟩ := side_valid ht false
  have hp : 0 < p := by linarith only [h.place.1,h.length]
  have hw : s < w := h.right.1
  have hb : s < b := by linarith only [hd.strip.edge,hs]
  have hwb : b-s ≤ 9.1 := by
    linarith only [(abs_le.mp hd.strip.shift).1,hd.span]
  have hf : EqOn S V (Ioo p s) := by
    intro x hx
    rw [hS (hp.trans hx.1 : 0 < x),past,if_pos (hx.2.le.trans hb.le),
      keptValue,if_pos (hx.2.le.trans hw.le)]
    exact side_eq ht false (h.left.2 _ hx)
  have hn (x : ℝ) (hx : x ∈ Ioo s b) : S x = pieceAt V w (min x (min w b)) := by
    have hx' : 0 < x := hp.trans (h.left.1.trans hx.1)
    rw [hS hx',past,if_pos hx.2.le,keptValue,←min_assoc,min_eq_left ((min_le_left x w).trans hx.2.le)]
    rcases lt_trichotomy x w with h'|h'|h'
    · rw [if_pos h'.le,min_eq_left h'.le,piece_inner h']
      exact side_eq ht false (h.right.2 _ ⟨hx.1,h'⟩)
    · subst x
      rw [if_pos le_rfl,min_self,piece_right]
      exact (reflected_left ht hv he w).symm
    rw [if_neg (not_le.mpr h'),min_eq_right h'.le]
  obtain ⟨v,hv'⟩ := h.select hu ⟨le_min hw.le hb.le,min_le_left w b⟩ (min_le_right w b) hwb hf hn
  have hn' (x : ℝ) (hx : x ∈ Ioo b 44) : S x = pieceAt V q w := by
    have hx' := hp.trans (h.left.1.trans (hb.trans hx.1))
    rw [hS hx',past,if_neg (not_le.mpr hx.1)]
  refine ⟨v,Or.inr ⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hn' x hx,hn' y hy,sub_self]
    norm_num
  intro x hx
  rw [hn' x hx,hv']
  have hg : Outer.Branch (pieceAt V w) s w := h.next.branch
  have hh := (hg.difference (le_min hw.le hb.le) le_rfl (min_le_left w b)).1
  have hgap : 7.35 ≤ pieceAt V q w-pieceAt V w w := hd.jump
  linarith only [hh,hgap]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
-- WarmEligibility.lean
section
/-! Transfer the six central cells and the two rays to an eligible
twelve-cell signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {S : ℝ → ℝ} {u : ℝ}

def firstTrial (T : ℝ → ℝ) (θ u l : ℝ) :=
  both T 34.5 u (east θ) (coast θ 11) (stopWest θ) l (west θ) (-coast θ 0)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFirstFill.lean
section
/-! The concrete first trial supplies both the radius bounds and the
competitor cost. The latter will be used to localize the third cut
before setting up the second trial. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {c : Fin 14 → ℝ} {u : ℝ}

structure FirstFill (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ u l : ℝ) : Prop where
  right : Side T (classical.fit T) (-l) u (-(-coast θ 0)) (coast θ 11)
    u 6.8 12.5 11 91 2.02 2.02 (c 11) 34.5 (east θ) 44
  left : Side (flipLaw T) (flipLaw (classical.fit T)) (-u) l (-(coast θ 11)) (-coast θ 0)
    l 6.8 12.5 11 91 2.02 2.02 (-c 3) (stopWest θ) (west θ) 44
  boundsR : Bounds u 34.5 (east θ) (c 11) (coast θ 11) 34.5 36.08 27.55
  boundsL : Bounds l (stopWest θ) (west θ) (-c 3) (-coast θ 0) 31.22 31.89 23.65
  eligible : Outer.Rows.Twelve.Eligible classical (initialCuts θ c) (Outer.Arc.argument θ)
    (firstTrial T θ u l)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmSecondFill.lean
section
/-! The near-phase strip trial on the actual reflected grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}

variable {c : Fin 14 → ℝ}


def extraTrial (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (u : ℝ) :=
  let w := -c 2
  let V := sideLaw false T
  asym T 34.5 u (east θ) (coast θ 11) w (west θ) (pieceAt V w w) (pieceAt V (-c 1) w)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFromDebit.lean
section
/-! Eliminate the second trial from a single first-stage debit. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end
end

/- Source module: E17TabReads_T -/
@[expose] public section

/-! E.17, replacement table: the facts that the later proof reads from the retained table.

`Reads x` contains no table. It is the conjunction of everything that the users of
`actualRetained` use, so it is the weakest premise for which they can be proved. Every list of
entries that passes the Boolean tests `Passes` implies `Reads`; in particular the published table. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open InnerPaper.Near InnerPaper.Near.TrialGrid
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {x : State}

/-- The answers to the fourteen queries of `rules`. -/
def Asked (x : State) : Prop := ∀ q ∈ rules, q.support x → Fit x 1 q.box

theorem Placed.asked (h : Placed x) : Asked x := fun q hq hs => h.answer q hq hs

theorem Asked.s0 (hx : Asked x) (hc : x.c ∈ Icc (0:ℝ) 5) :
    6.4 < x.g ∧ x.g < 6.63 ∧ (-0.04) < x.e ∧ x.e < 0.08 ∧ x.L < 8.35 := by
  have hq : qs0 ∈ rules := by simp [rules]
  have h := hx qs0 hq (by unfold Query.support qs0; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs0] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s1 (hx : Asked x) (hc : x.c ∈ Icc (5:ℝ) 10) :
    6.5 < x.g ∧ x.g < 6.77 ∧ (-0.01) < x.e ∧ x.e < 0.12 ∧ x.L < 8.35 := by
  have hq : qs1 ∈ rules := by simp [rules]
  have h := hx qs1 hq (by unfold Query.support qs1; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs1] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s2 (hx : Asked x) (hc : x.c ∈ Icc (10:ℝ) 15) :
    6.66 < x.g ∧ x.g < 7.01 ∧ 0.01 < x.e ∧ x.e < 0.14 ∧ x.L < 8.35 := by
  have hq : qs2 ∈ rules := by simp [rules]
  have h := hx qs2 hq (by unfold Query.support qs2; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs2] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s3 (hx : Asked x) (hc : x.c ∈ Icc (15:ℝ) 20) :
    6.89 < x.g ∧ x.g < 7.31 ∧ 0.01 < x.e ∧ x.e < 0.16 ∧ x.L < 8.35 := by
  have hq : qs3 ∈ rules := by simp [rules]
  have h := hx qs3 hq (by unfold Query.support qs3; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs3] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s4 (hx : Asked x) (hc : x.c ∈ Icc (20:ℝ) 25) :
    7.19 < x.g ∧ x.g < 7.67 ∧ 0.01 < x.e ∧ x.e < 0.23 ∧ 3.47 < x.dr ∧ x.dr < 3.77 ∧ x.L < 8.35 := by
  have hq : qs4 ∈ rules := by simp [rules]
  have h := hx qs4 hq (by unfold Query.support qs4; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs4] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.s5 (hx : Asked x) (hc : x.c ∈ Icc (25:ℝ) 30) :
    7.5 < x.g ∧ x.g < 8.02 ∧ 0 < x.e ∧ x.e < 0.23 ∧ x.L < 8.35 := by
  have hq : qs5 ∈ rules := by simp [rules]
  have h := hx qs5 hq (by unfold Query.support qs5; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs5] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s6 (hx : Asked x) (hc : x.c ∈ Icc (30:ℝ) 34.5) :
    7.85 < x.g ∧ x.g < 8.37 ∧ (-0.02) < x.e ∧ x.e < 0.24 ∧ 3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.8 < x.R := by
  have hq : qs6 ∈ rules := by simp [rules]
  have h := hx qs6 hq (by unfold Query.support qs6; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs6] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈]⟩

theorem Asked.long (hx : Asked x) (hc : x.c ∈ Icc (23.5:ℝ) 34.5) :
    3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.6 < x.R := by
  have hq : qlong ∈ rules := by simp [rules]
  have h := hx qlong hq (by unfold Query.support qlong; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qlong] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈]⟩

theorem Asked.short (hx : Asked x) (hc : x.c ∈ Icc (23.5:ℝ) 32.47) :
    x.L < 8.35 ∧ 5.6 < x.R ∧ x.R < 10.06 := by
  have hq : qshort ∈ rules := by simp [rules]
  have h := hx qshort hq (by unfold Query.support qshort; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qshort] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Asked.broad (hx : Asked x) (hc : x.c ∈ Icc (31.46:ℝ) 32.56) :
    7.85 < x.g ∧ x.L < 8.35 := by
  have hq : qbroad ∈ rules := by simp [rules]
  have h := hx qbroad hq (by unfold Query.support qbroad; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qbroad] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₇]⟩

theorem Asked.narrow (hx : Asked x) (hc : x.c ∈ Icc (24.06:ℝ) 24.28) :
    3.585 < x.dr ∧ x.dr < 3.735 ∧ x.L < 8.35 ∧ 7.6 < x.R ∧ x.R < 8.02 := by
  have hq : qnarrow ∈ rules := by simp [rules]
  have h := hx qnarrow hq (by unfold Query.support qnarrow; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qnarrow] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Asked.pair (hx : Asked x) (hc : x.c ∈ Icc (27.55:ℝ) 32.36) :
    7.69 < x.g ∧ x.g ≤ 8.18 ∧ 3.677 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qpair ∈ rules := by simp [rules]
  have h := hx qpair hq (by unfold Query.support qpair; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpair] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.core (hx : Asked x) (hc : x.c ∈ Icc (31.59:ℝ) 32.36) :
    7.97 < x.g ∧ x.g ≤ 8.18 ∧ 3.819 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qcore ∈ rules := by simp [rules]
  have h := hx qcore hq (by unfold Query.support qcore; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qcore] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.pin (hx : Asked x) (hc : x.c ∈ Icc (31.9:ℝ) 32.04) :
    7.99 < x.g ∧ x.g < 8.153 ∧ 3.819 < x.dr ∧ x.dr < 4.029 ∧ x.L < 8.35 := by
  have hq : qpin ∈ rules := by simp [rules]
  have h := hx qpin hq (by unfold Query.support qpin; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpin] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

/-- What the later proof reads from the retained table at one cut. -/
structure Reads (x : State) : Prop where
  bounds : Asked x
  improved : Improved x
  span : x.c ∈ Icc (3.294:ℝ) 3.295 → x.L ≤ 6.695 ∧ 6.568 ≤ x.R ∧ x.R ≤ 6.766
  nearest : x.c < 5.4 → 2*x.c ≤ x.L → x.c ≤ 3.348
  band : ∀ u : Travel.Band, u ∈ Travel.bands → (u.lo ≤ 1000*x.c ∧ 1000*x.c ≤ u.hi) →
    Travel.Measurement u x
  center : x.c ≤ 3.348 → 3.1999 ≤ x.dr ∧ x.dr ≤ 3.311 - 0.0074*x.c ∧ x.L ≤ 6.74
  extra : ∀ u : Query, u ∈ Travel.extra → u.support x → Fit x 1 u.box
  width : x.c ∈ Icc (31.59:ℝ) 32.36 → x.L ≤ 8.04 ∧ x.g ∈ Icc (7.97:ℝ) 8.18

theorem Reads.width_at {a r c m n : ℝ} (h : Reads (atCut a r c m n)) (ha : a ∈ Icc (31.59:ℝ) 32.36) :
    a-r ≤ 8.04 ∧ n-m ∈ Icc (7.97:ℝ) 8.18 := h.width ha

/-! ### One row: the reading lemmas of the consumers, for an entry that passes its test -/

theorem Entry.covers.span {r : Entry} (hh : r.covers x) (he : central_span r = true) (hc : x.c ∈ Icc (3.294:ℝ) 3.295) :
    x.L ≤ 6.695 ∧ 6.568 ≤ x.R ∧ x.R ≤ 6.766 := by
  have hb : (r.index:ℝ) < 264 := by linarith only [hh.1,hc.2]
  have ha : (262:ℝ) < r.index := by linarith only [hh.2.1,hc.1]
  have h₁ : r.index < 264 := by exact_mod_cast hb
  have h₀ : 262 < r.index := by exact_mod_cast ha
  rw [central_span,if_pos (show r.index = 263 by omega),decide_eq_true_eq] at he
  obtain ⟨_,_,_,_,_,_,hl,hs,hu⟩ := hh.2.2
  have hl' := hl.trans (Outer.Ranking.upper he.1)
  have hs' := (Outer.Ranking.lower he.2.1).trans hs
  have hu' := hu.trans (Outer.Ranking.upper he.2.2)
  norm_num [Outer.Ranking.read] at hl' hs' hu'
  exact ⟨by linarith only [hl'],by linarith only [hs'],by linarith only [hu']⟩

theorem Entry.covers.nearest {r : Entry} (hh : r.covers x) (hc : nearestTest r = true)
    (hl : 2*x.c ≤ x.L) : x.c ≤ 3.348 := by
  have h₀ := hh.1
  have h₁ := hh.2.1
  have h₂ : 1000000*x.L ≤ Outer.Ranking.read Outer.Ranking.Den r.lh := hh.2.2.2.2.2.2.2.2.1
  simp only [nearestTest,decide_eq_true_eq] at hc
  rcases hc with hc|hc|hc
  · have hv : (r.index:ℝ) ≤ 266 := by exact_mod_cast hc
    linarith only [hv,h₁]
  · have hv := h₂.trans (Outer.Ranking.upper hc)
    norm_num [Outer.Ranking.read] at hv
    linarith only [hv,hl]
  have hv : Outer.Ranking.read Outer.Ranking.Den r.lh < (r.index:ℝ)*25000 := by
    rw [Outer.Ranking.read,div_lt_iff₀ (by unfold Outer.Ranking.Den;positivity),mul_comm _ (Outer.Ranking.Den:ℝ)]
    exact_mod_cast hc
  linarith only [hv,h₂,h₀,hl]

theorem Entry.covers.measure {r : Entry} {s : State} (hh : r.covers s) (ha : Travel.checkAll r = true)
    (u : Travel.Band) (hu : u ∈ Travel.bands) (hc : u.lo ≤ 1000*s.c ∧ 1000*s.c ≤ u.hi) : Travel.Measurement u s := by
  rw [Travel.checkAll,Bool.and_eq_true] at ha
  have hn := ha.2
  have he := List.all_eq_true.mp hn u hu
  have h₀ := hh.1
  have h₁ := hh.2.1
  have hp : (u.lo:ℝ)*80 ≤ 1000*((r.index:ℝ)+1) ∧ 1000*(r.index:ℝ) ≤ (u.hi:ℝ)*80 := by
    constructor <;> linarith only [hc.1,hc.2,h₀,h₁]
  change Travel.check u r = true at he
  rw [Travel.check,if_pos (show u.lo*80 ≤ 1000*(r.index+1) ∧
    1000*r.index ≤ u.hi*80 by exact_mod_cast hp),decide_eq_true_eq] at he
  obtain ⟨hl,hh',hd,hd',hg,hg'⟩ := he
  obtain ⟨hlg,hug,_⟩ := covered_gap hh
  obtain ⟨_,_,_,_,h₄,h₅,_,_,_,h₉,h₁₀⟩ := hh
  have hrl := (Outer.Ranking.lower hl).trans h₉
  have hrh := h₁₀.trans (Outer.Ranking.upper hh')
  norm_num [Outer.Ranking.read] at hrl hrh
  have h₆ : (r.el:ℝ) ≤ (1000000*(s.e+1))*Outer.Ranking.Den :=
    (div_le_iff₀ Travel.den_pos).mp h₄
  have h₇ : 1000000*(s.e+1)*Outer.Ranking.Den ≤ (r.eh:ℝ) :=
    (le_div_iff₀ Travel.den_pos).mp h₅
  have hc₁ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) u.db)
  have hc₂ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) u.dd)
  have ho := (Nat.cast_le (α:=ℝ)).mpr hd
  have ho' := (Nat.cast_le (α:=ℝ)).mpr hd'
  have hp := (Nat.cast_le (α:=ℝ)).mpr hg
  have hp' := (Nat.cast_le (α:=ℝ)).mpr hg'
  push_cast at ho ho' hp hp'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hrl]
  · linarith only [hrh]
  · apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
    linarith only [ho,h₆,mul_le_mul_of_nonneg_right hc₁ Travel.den_pos.le,
      mul_le_mul_of_nonneg_right hlg Travel.den_pos.le]
  · apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
    linarith only [ho',h₇,mul_le_mul_of_nonneg_right hc₂ Travel.den_pos.le,
      mul_le_mul_of_nonneg_right hug Travel.den_pos.le]
  · linarith only [hp,hlg,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) u.gb)]
  linarith only [hp',hug,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) u.gd)]

theorem Entry.covers.center {r : Entry} {s : State} (hh : r.covers s) (ha : Travel.checkAll r = true) (hp : s.c ≤ 3.348) :
    3.1999 ≤ s.dr ∧ s.dr ≤ 3.311 - 0.0074*s.c ∧ s.L ≤ 6.74 := by
  rw [Travel.checkAll,Bool.and_eq_true] at ha
  have hn := ha.1
  have h₀ := hh.1
  have h₁ := hh.2.1
  have hi : r.index ≤ 267 := by
    have hv : (r.index:ℝ) < 268 := by linarith only [hp,h₀]
    have : r.index < 268 := by exact_mod_cast hv
    omega
  rw [Travel.initial,if_pos hi,decide_eq_true_eq] at hn
  obtain ⟨_,_,_,_,_,_,hl,hu,hv,_⟩ := hh
  have hl₁ := (Outer.Ranking.lower hn.1).trans hl
  have hl₂ := hv.trans (Outer.Ranking.upper hn.2.2)
  norm_num [Outer.Ranking.read] at hl₁ hl₂
  refine ⟨by linarith only [hl₁],?_,by linarith only [hl₂]⟩
  have hd : 1000000*s.dr*Outer.Ranking.Den ≤ (r.dh:ℝ) := (le_div_iff₀ Travel.den_pos).mp hu
  have he := (Nat.cast_le (α:=ℝ)).mpr hn.2.1
  push_cast at he
  apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
  linarith only [hd,he,mul_le_mul_of_nonneg_right h₁ Travel.den_pos.le]

theorem Entry.covers.width {r : Entry} (hh : r.covers x) (h : queryWidth.test r = true)
    (ha : x.c ∈ Icc (31.59:ℝ) 32.36) : x.L ≤ 8.04 ∧ x.g ∈ Icc (7.97:ℝ) 8.18 := by
  have hv := Query.obtain_fit h hh (by
    norm_num [Query.support,queryWidth]
    constructor <;> linarith only [ha.1,ha.2])
  norm_num [Fit,Outer.Ranking.read,queryWidth] at hv
  obtain ⟨h₁,h₂,_,_,_,_,h₇,_⟩ := hv
  exact ⟨by linarith only [h₇],by constructor <;> linarith only [h₁,h₂]⟩

theorem row_reads {r : Entry} (hh : r.covers x) (t₁ : tested r = true) (t₂ : progress r = true)
    (t₃ : central_span r = true) (t₄ : nearestTest r = true) (t₅ : Travel.checkAll r = true)
    (t₆ : Travel.extra.all (fun q => q.test r) = true) (t₇ : queryWidth.test r = true) : Reads x :=
  ⟨Placed.asked ⟨r,hh,t₁⟩,improved hh t₂,hh.span t₃,fun _ => hh.nearest t₄,hh.measure t₅,hh.center t₅,
    fun u hu hw => Query.obtain_fit (List.all_eq_true.mp t₆ u hu) hh hw,hh.width t₇⟩

/-! ### Tables -/

/-- `x` lies in a row of the table `t`. The published predicate is `Retained = Among table`. -/
def Among (t : List Entry) (x : State) : Prop := ∃ r ∈ t, r.covers x

/-- All tests of the consumers on one row. -/
def rowTest (r : Entry) : Bool :=
  tested r && (progress r && (central_span r && (nearestTest r && (Travel.checkAll r &&
    (Travel.extra.all (fun q => q.test r) && queryWidth.test r)))))

/-- The Boolean tests of a table that the later proof needs. -/
structure Passes (t : List Entry) : Prop where
  rows : ∀ r ∈ t, rowTest r = true

theorem Passes.of_all {t : List Entry} (h : t.all rowTest = true) : Passes t :=
  ⟨List.all_eq_true.mp h⟩
theorem Passes.append {s t : List Entry} (h : Passes s) (h' : Passes t) : Passes (s ++ t) :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.rows r) (h'.rows r)⟩

/-- Every table that passes the tests gives the facts used later. -/
theorem Passes.reads {t : List Entry} (h : Passes t) (hx : Among t x) : Reads x := by
  obtain ⟨r,hr,hh⟩ := hx
  have ht := h.rows r hr
  simp only [rowTest,Bool.and_eq_true] at ht
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇⟩ := ht
  exact row_reads hh t₁ t₂ t₃ t₄ t₅ t₆ t₇


end Wits.Gaussian.V14.Outer.Ranking
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking Set
set_option autoImplicit false

/-- `actualRetained` for an arbitrary property of the cut states. -/
def actually (P : State → Prop) := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    P (atCut p a q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q))

/-- The premise of the later proof, without a table. -/
def actualReads := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    Reads (atCut p a q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q))

theorem actually.mono {P Q : State → Prop} (h : actually P) (e : ∀ x, P x → Q x) : actually Q :=
  fun T ht a p q hw ha hp hq hn hm => e _ (h T ht a p q hw ha hp hq hn hm)

theorem reads_iff : actualReads ↔ actually Reads := Iff.rfl

theorem reads_of_passes {t : List Entry} (h : Passes t) (hr : actually (Among t)) : actualReads :=
  hr.mono fun _ hx => h.reads hx


end Wits.Gaussian.V14.InnerPaper.Near
end
end

/- Source module: CP51Rows_T -/
@[expose] public section

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ a s r : ℝ}

/-- The nominal fifth cell is controlled by the original polynomials. -/
theorem outgoing_window (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) :
    outgoing k θ ∈ Icc (27.86:ℝ) 28.08 := by
  have h := small_argument (θ:=θ) (hθ.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  cases k
  · have hl := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 2) (m:=278600) h (by decide +kernel)
    have hu := Outer.lower13 (C:=Outer.Local13.constant 2) (D:=[]) (m:=-280800) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change -Outer.curve (Outer.Local13.constant 2) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  have hl := Outer.lower13 (C:=Outer.Local13.constant 10) (D:=[]) (m:=278600) h (by decide +kernel)
  have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 10) (m:=-280800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
  change Outer.curve (Outer.Local13.constant 10) (Outer.Local13.argument θ) ∈ _
  constructor <;> linarith only [hl,hu]








end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ o a b c d : ℝ}


structure Windows (a b c d : ℝ) : Prop where
  first : a ∈ Icc (3.29:ℝ) 3.46
  second : b ∈ Icc (9.79:ℝ) 10.13
  third : c ∈ Icc (16.70:ℝ) 17.04
  fourth : d ∈ Icc (24:ℝ) 24.34

theorem physical_mean (ht : T ∈ classical.canonical) (hn : Next T a b)
    (hs : stableOn T a b) :
    T a ≤ Outer.intervalMean classical T a b ∧
    Outer.intervalMean classical T a b ≤ leftSignal T b ∧
    leftSignal T b - T a ≤ 0.042*(b-a) ∧
    (0 < a → Outer.intervalMean classical T a b ≤ T a + 0.042*(25/a)) := by
  have hb := piece_branch ht hn hs
  rw [←piece_mean T a b,←piece_inner (T:=T) hn.1,←piece_right T b]
  refine ⟨?_,?_,(hb.difference le_rfl le_rfl hn.1.le).2,?_⟩
  · apply Outer.mean_lower hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hb.difference le_rfl hx.2 hx.1.le).1
  · have hw : ∀ᵐ x ∂classical.source.restrict (Ioc a b),
        pieceAt T b x ≤ pieceAt T b b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact sub_nonneg.mp (hb.difference hx.1.le le_rfl hx.2).1
    have hh := integral_mono_ae (hb.integrable classical) (integrable_const (pieceAt T b b)) hw
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (div_le_iff₀ (Outer.interval_mass_pos classical hn.1)).mpr hh
  intro ha
  apply Outer.mean_upper rfl ha hn.1 (hb.integrable _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact sub_le_iff_le_add'.mp (hb.difference le_rfl hx.2 hx.1.le).2



end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}



theorem inner_centers (hθ : |θ-pinned| ≤ 0.00026) :
    fixedCenter θ 3 ∈ Icc (-20.40:ℝ) (-20.38) ∧
    fixedCenter θ 4 ∈ Icc (-13.33:ℝ) (-13.30) ∧
    fixedCenter θ 5 ∈ Icc (-6.59:ℝ) (-6.55) ∧
    fixedCenter θ 6 ∈ Icc (-0.03:ℝ) 0.03 ∧
    fixedCenter θ 7 ∈ Icc (6.55:ℝ) 6.59 ∧
    fixedCenter θ 8 ∈ Icc (13.30:ℝ) 13.33 ∧
    fixedCenter θ 9 ∈ Icc (20.38:ℝ) 20.40 := by
  have h := small_argument (θ:=θ) (hθ.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 3) (D:=[]) (m:=-204000) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 3) (m:=203800) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 3) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 4) (D:=[]) (m:=-133300) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 4) (m:=133000) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 4) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 5) (D:=[]) (m:=-65900) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 5) (m:=65500) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 5) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 6) (D:=[]) (m:=-300) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 6) (m:=-300) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 6) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 7) (D:=[]) (m:=65500) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 7) (m:=-65900) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 7) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 8) (D:=[]) (m:=133000) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 8) (m:=-133300) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 8) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 9) (D:=[]) (m:=203800) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 9) (m:=-204000) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 9) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false




end Wits.Gaussian.V14.InnerPaper.Near

end
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
end Wits.Gaussian.V14.InnerPaper.Near
end
end

/- Source module: E17TabRows -/
@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP51Rows, CP55Projection, CP58WideCosts that depend on `Retained`. -/
/-! ### from CP51Rows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ a s r : ℝ}
structure FifthRow (V : ℝ → ℝ) (a s r : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  row : Reads (atCut s a r (Outer.intervalMean classical V a s)
    (Outer.intervalMean classical V s r))

theorem fifth_row_means (d : FifthRow T a s r) :
    27.566 < Outer.intervalMean classical T a s ∧
    Outer.intervalMean classical T a s < 28.079 ∧ s-a < 8.35 ∧
    7.99 < Outer.intervalMean classical T s r - Outer.intervalMean classical T a s ∧
    Outer.intervalMean classical T s r - s < 4.029 := by
  obtain ⟨hg,hg',hd,hd',hL⟩ := d.row.bounds.pin (show s ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [d.previous.1],d.previous.2⟩)
  simp only [atCut] at hg hg' hd hd' hL
  exact ⟨by linarith only [hd,hg',d.previous.1],by linarith only [hd',hg,d.previous.2],hL,hg,hd'⟩

theorem fifth_row_traces (ht : T ∈ classical.canonical) (d : FifthRow T a s r)
    (hn : Next T a s) (hc : stableOn T a s) :
    27.51 ≤ T a ∧ leftSignal T s ≤ 28.43 := by
  obtain ⟨hl,hu,hL,_⟩ := fifth_row_means d
  have ha : 23 ≤ a := by linarith only [hL,d.previous.1]
  have hb := piece_branch ht hn hc
  have hp : 0 < a := by linarith only [ha]
  have hlo : Outer.intervalMean classical (pieceAt T s) a s ≤
      pieceAt T s a + 0.042*(25/a) := by
    apply Outer.mean_upper rfl hp hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_le_iff_le_add'.mp (hb.difference le_rfl hx.2 hx.1.le).2
  have hhi : pieceAt T s a ≤ Outer.intervalMean classical (pieceAt T s) a s := by
    apply Outer.mean_lower hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hb.difference le_rfl hx.2 hx.1.le).1
  have hS := (hb.difference le_rfl le_rfl hn.1.le).2
  rw [piece_right,piece_inner hn.1] at hS
  rw [piece_mean,piece_inner hn.1] at hlo hhi
  have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha
  exact ⟨by linarith only [hl,hlo,hq],by linarith only [hu,hhi,hL,hS]⟩

theorem numbers_of_fifth_row (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hn : Next T a s)
    (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) (d : FifthRow T a s r) :
    SideNumbers T a s r (outgoing k θ) := by
  obtain ⟨_,_,b,_,ℓ,_,_,he,_,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  have hl : 6.45 ≤ ℓ := by linarith only [he.start.1,hen.1.1]
  have hbs : b < s := by linarith only [hb.2,d.previous.1]
  have h₀ : s ≤ 41 := by linarith only [d.previous.2]
  have hw := stable_late_branch ht H hi hl hv hc a s hbs h₀ ha hs hn
  obtain ⟨_,_,_,hg,ho⟩ := fifth_row_means d
  obtain ⟨hl',hu'⟩ := fifth_row_traces ht d hn hw
  obtain ⟨h₁,h₂⟩ := outgoing_window hθ k
  refine ⟨d.previous,d.last,?_,by linarith only [ho],by linarith only [hl',h₂],
    by linarith only [hu',h₁]⟩
  rw [Outer.retainedLower,if_neg (by linarith only [d.previous.1]),
    if_neg (by linarith only [d.previous.1])]
  linarith only [hg]

structure Ranked (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k c) (previous k c) (Outer.Debit.position k c)

theorem numerics_of_ranked (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) (d : Ranked T θ (grid ht θ)) :
    Numerics T θ (grid ht θ) := by
  refine ⟨d.close,d.seven,d.tips,?_⟩
  intro k
  have hv := (side_valid ht k).1
  obtain ⟨ha,hs,_⟩ := side_positions ht ho k
  exact numbers_of_fifth_row hv (h _ hv).1 (he _ hv) ha hs (grid_out ht θ k).1 d.close k
    (d.outward k)

theorem checks_of_ranked (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hg : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      Common.required classical θ c ≤ Common.available classical θ c)
    (hr : ∀ V, ∀ ht : V ∈ classical.canonical, ∀ θ, oriented V θ →
      Ranked V θ (grid ht θ)) : ChecksAt Stable :=
  (checks_from_region h hc he hg).mpr
    (fun _ ht _ ho => numerics_of_ranked h he ht ho (hr _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ o a b c d : ℝ}
structure ThreeRows (T : ℝ → ℝ) (o a b c d : ℝ) : Prop where
  one : Reads (atCut a o b (Outer.intervalMean classical T o a)
    (Outer.intervalMean classical T a b))
  two : Reads (atCut b a c (Outer.intervalMean classical T a b)
    (Outer.intervalMean classical T b c))
  three : Reads (atCut c b d (Outer.intervalMean classical T b c)
    (Outer.intervalMean classical T c d))

theorem three_means (w : Windows a b c d) (r : ThreeRows T o a b c d) :
    Outer.intervalMean classical T a b ∈ Icc (6.41:ℝ) 6.815 ∧
    Outer.intervalMean classical T b c ∈ Icc (12.92:ℝ) 13.533 ∧
    Outer.intervalMean classical T c d ∈ Icc (19.985:ℝ) 20.627 := by
  have h₁ := r.one.bounds.s0 (show a ∈ Icc (0:ℝ) 5 from
    ⟨by linarith only [w.first.1],by linarith only [w.first.2]⟩)
  have h₃ := r.three.bounds.s3 (show c ∈ Icc (15:ℝ) 20 from
    ⟨by linarith only [w.third.1],by linarith only [w.third.2]⟩)
  have h₄ := r.three.improved
  have h₅ := h₄.2.2 (show c ∈ Icc (10:ℝ) 24 from
    ⟨by linarith only [w.third.1],by linarith only [w.third.2]⟩)
  have h₆ := h₄.1.2
  simp only [atCut] at h₁ h₃ h₅ h₆
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁.1,h₁.2.2.2.1,w.first.1]
  · linarith only [h₁.2.1,h₁.2.2.1,w.first.2]
  · rcases le_total b 10 with h|h
    · have h₂ := r.two.bounds.s1 (show b ∈ Icc (5:ℝ) 10 from ⟨by linarith only [w.second.1],h⟩)
      simp only [atCut] at h₂
      linarith only [h₂.1,h₂.2.2.2.1,w.second.1]
    have h₂ := r.two.bounds.s2 (show b ∈ Icc (10:ℝ) 15 from ⟨h,by linarith only [w.second.2]⟩)
    simp only [atCut] at h₂
    linarith only [h₂.1,h₂.2.2.2.1,h]
  · linarith only [h₆,h₃.2.2.1,w.third.1,w.third.2]
  · linarith only [h₃.1,h₃.2.2.2.1,w.third.1]
  · linarith only [h₅.1,h₃.2.2.1,w.third.2,w.fourth.2]

theorem three_tips (ht : T ∈ classical.canonical) (w : Windows a b c d)
    (r : ThreeRows T o a b c d)
    (h₁ : Next T a b) (h₂ : Next T b c) (h₃ : Next T c d)
    (s₁ : stableOn T a b) (s₂ : stableOn T b c) (s₃ : stableOn T c d) :
    (6.02 ≤ T a ∧ leftSignal T b ≤ 7.12) ∧
    (12.76 ≤ T b ∧ leftSignal T c ≤ 13.87) ∧
    (19.83 ≤ T c ∧ leftSignal T d ≤ 20.95) := by
  obtain ⟨m₁,m₂,m₃⟩ := three_means w r
  obtain ⟨l₁,_,v₁,u₁⟩ := physical_mean ht h₁ s₁
  obtain ⟨l₂,_,v₂,u₂⟩ := physical_mean ht h₂ s₂
  obtain ⟨l₃,_,v₃,u₃⟩ := physical_mean ht h₃ s₃
  have d₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.first.1
  have d₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.second.1
  have d₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.third.1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [u₁ (by linarith only [w.first.1]),m₁.1,d₁]
  · linarith only [v₁,l₁,m₁.2,w.first.1,w.second.2]
  · linarith only [u₂ (by linarith only [w.second.1]),m₂.1,d₂]
  · linarith only [v₂,l₂,m₂.2,w.second.1,w.third.2]
  · linarith only [u₃ (by linarith only [w.third.1]),m₃.1,d₃]
  · linarith only [v₃,l₃,m₃.2,w.third.1,w.fourth.2]

theorem center_tips (ht : T ∈ classical.canonical)
    (ha : a ∈ Icc (3.29:ℝ) 3.30) (ho : -3.46 ≤ o)
    (r : ThreeRows T o a b c d) (hn : Next T o a) (hs : stableOn T o a) :
    -0.54 ≤ T o ∧ leftSignal T a ≤ 0.54 := by
  have h := r.one.bounds.s0 (show a ∈ Icc (0:ℝ) 5 from
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
  simp only [atCut] at h
  obtain ⟨hl,hu,hv,_⟩ := physical_mean ht hn hs
  constructor
  · linarith only [h.2.1,h.2.2.2.1,ha.1,ha.2,ho,hu,hv]
  linarith only [h.1,h.2.2.1,ha.2,ho,hl,hv]

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
structure ActualRows (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |v i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k v) (previous k v) (Outer.Debit.position k v)

theorem inner_windows (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : ActualRows T θ (grid ht θ)) :
    Windows (grid ht θ 7) (grid ht θ 8) (grid ht θ 9) (grid ht θ 10) ∧
    Windows (-grid ht θ 6) (-grid ht θ 5) (-grid ht θ 4) (-grid ht θ 3) ∧
    grid ht θ 7 ≤ 3.30 := by
  have h := small_argument (θ:=θ) (d.close.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  have hθ : θ ∈ Icc (3.29:ℝ) 3.30 := by
    have hh := abs_le.mp d.close
    unfold pinned at hh
    constructor <;> linarith only [hh.1,hh.2]
  have hv := (neighbor_phase ht ho).1
  have l3 := Outer.lower13 (C:=Outer.Local13.cuts 3) (D:=[]) (m:=-241800) h (by decide +kernel)
  have u3 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 3) (m:=241600) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l3 u3
  have a3 := d.seven 3 (by decide) (by decide) (by decide)
  rw [show displacement 3=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a3
  change |grid ht θ 3-Outer.curve (Outer.Local13.cuts 3) (Outer.Local13.argument θ)| ≤ 0.16 at a3
  rw [abs_le] at a3
  have l4 := Outer.lower13 (C:=Outer.Local13.cuts 4) (D:=[]) (m:=-168800) h (by decide +kernel)
  have u4 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 4) (m:=168600) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l4 u4
  have a4 := d.seven 4 (by decide) (by decide) (by decide)
  rw [show displacement 4=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a4
  change |grid ht θ 4-Outer.curve (Outer.Local13.cuts 4) (Outer.Local13.argument θ)| ≤ 0.16 at a4
  rw [abs_le] at a4
  have l5 := Outer.lower13 (C:=Outer.Local13.cuts 5) (D:=[]) (m:=-99700) h (by decide +kernel)
  have u5 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 5) (m:=99500) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l5 u5
  have a5 := d.seven 5 (by decide) (by decide) (by decide)
  rw [show displacement 5=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a5
  change |grid ht θ 5-Outer.curve (Outer.Local13.cuts 5) (Outer.Local13.argument θ)| ≤ 0.16 at a5
  rw [abs_le] at a5
  have l6 := Outer.lower13 (C:=Outer.Local13.cuts 6) (D:=[]) (m:=-33000) h (by decide +kernel)
  have u6 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 6) (m:=32900) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l6 u6
  have a6 := d.seven 6 (by decide) (by decide) (by decide)
  rw [show displacement 6=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a6
  change |grid ht θ 6-Outer.curve (Outer.Local13.cuts 6) (Outer.Local13.argument θ)| ≤ 0.16 at a6
  rw [abs_le] at a6
  have l8 := Outer.lower13 (C:=Outer.Local13.cuts 8) (D:=[]) (m:=99500) h (by decide +kernel)
  have u8 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 8) (m:=-99700) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l8 u8
  have a8 := d.seven 8 (by decide) (by decide) (by decide)
  rw [show displacement 8=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a8
  change |grid ht θ 8-Outer.curve (Outer.Local13.cuts 8) (Outer.Local13.argument θ)| ≤ 0.16 at a8
  rw [abs_le] at a8
  have l9 := Outer.lower13 (C:=Outer.Local13.cuts 9) (D:=[]) (m:=168600) h (by decide +kernel)
  have u9 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 9) (m:=-168800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l9 u9
  have a9 := d.seven 9 (by decide) (by decide) (by decide)
  rw [show displacement 9=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a9
  change |grid ht θ 9-Outer.curve (Outer.Local13.cuts 9) (Outer.Local13.argument θ)| ≤ 0.16 at a9
  rw [abs_le] at a9
  have l10 := Outer.lower13 (C:=Outer.Local13.cuts 10) (D:=[]) (m:=241600) h (by decide +kernel)
  have u10 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 10) (m:=-241800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l10 u10
  have a10 := d.seven 10 (by decide) (by decide) (by decide)
  rw [show displacement 10=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a10
  change |grid ht θ 10-Outer.curve (Outer.Local13.cuts 10) (Outer.Local13.argument θ)| ≤ 0.16 at a10
  rw [abs_le] at a10
  rw [grid_anchor]
  refine ⟨⟨⟨hθ.1,by linarith only [hθ.2]⟩,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,hθ.2⟩
  · constructor <;> linarith only [l8,u8,a8.1,a8.2,hθ.1,hv]
  · constructor <;> linarith only [l9,u9,a9.1,a9.2,hθ.1,hv]
  · constructor <;> linarith only [l10,u10,a10.1,a10.2,hθ.1,hv]
  · constructor <;> linarith only [l6,u6,a6.1,a6.2,hθ.1,hv]
  · constructor <;> linarith only [l5,u5,a5.1,a5.2,hθ.1,hv]
  · constructor <;> linarith only [l4,u4,a4.1,a4.2,hθ.1,hv]
  · constructor <;> linarith only [l3,u3,a3.1,a3.2,hθ.1,hv]

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem ranked_of_rows (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : ActualRows T θ (grid ht θ)) : Ranked T θ (grid ht θ) := by
  obtain ⟨wr,wl,hs⟩ := inner_windows ht ho d
  have hv := stable_at_grid h hc he ht ho
  have n := consecutive ht θ
  obtain ⟨t₇,t₈,t₉⟩ := three_tips ht wr d.right
    (n 7 (by decide) (by decide)) (n 8 (by decide) (by decide)) (n 9 (by decide) (by decide))
    (hv 7 (by decide) (by decide)) (hv 8 (by decide) (by decide)) (hv 9 (by decide) (by decide))
  have t₆ := center_tips ht ⟨wr.first.1,hs⟩ (by linarith only [wl.first.2]) d.right
    (n 6 (by decide) (by decide)) (hv 6 (by decide) (by decide))
  obtain ⟨hu,hu'⟩ := side_valid ht false
  have jump (j : Fin 14) (h₁ : 0 < j.val) (h₂ : j.val < 13) :
      -grid ht θ j ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hu hu',neg_neg]
    exact grid_jump ht ho j h₁ h₂
  have n₅ := next_reflected ht (n 5 (by decide) (by decide))
  have n₄ := next_reflected ht (n 4 (by decide) (by decide))
  have n₃ := next_reflected ht (n 3 (by decide) (by decide))
  have st := fun {p q : ℝ} (hq : q ∈ Icc (0:ℝ) 41)
      (h₁ : p ∈ jumps (sideLaw false T)) (h₂ : q ∈ jumps (sideLaw false T))
      (h₃ : Next (sideLaw false T) p q) =>
    Stability.positive hu (h _ hu).1 (hc _ hu) (he _ hu) hq h₁ h₂ h₃
  have j₃ := jump 3 (by decide) (by decide)
  have j₄ := jump 4 (by decide) (by decide)
  have j₅ := jump 5 (by decide) (by decide)
  have j₆ := jump 6 (by decide) (by decide)
  obtain ⟨t₅,t₄,t₃⟩ := three_tips hu wl d.left n₅ n₄ n₃
    (st ⟨by linarith only [wl.second.1],by linarith only [wl.second.2]⟩ j₆ j₅ n₅)
    (st ⟨by linarith only [wl.third.1],by linarith only [wl.third.2]⟩ j₅ j₄ n₄)
    (st ⟨by linarith only [wl.fourth.1],by linarith only [wl.fourth.2]⟩ j₄ j₃ n₃)
  simp only [reflected_left ht hu hu',reflected_value ht hu hu',neg_neg] at t₃ t₄ t₅
  obtain ⟨a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := inner_centers d.close
  refine ⟨d.close,d.seven,?_,d.outward⟩
  intro i hi hi'
  have hh : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change fixedCenter θ 3 - 0.57 ≤ T (grid ht θ 3) ∧
      leftSignal T (grid ht θ 4) ≤ fixedCenter θ 3 + 0.57
    constructor <;> linarith only [a₃.1,a₃.2,t₃.1,t₃.2]
  · change fixedCenter θ 4 - 0.57 ≤ T (grid ht θ 4) ∧
      leftSignal T (grid ht θ 5) ≤ fixedCenter θ 4 + 0.57
    constructor <;> linarith only [a₄.1,a₄.2,t₄.1,t₄.2]
  · change fixedCenter θ 5 - 0.57 ≤ T (grid ht θ 5) ∧
      leftSignal T (grid ht θ 6) ≤ fixedCenter θ 5 + 0.57
    constructor <;> linarith only [a₅.1,a₅.2,t₅.1,t₅.2]
  · change fixedCenter θ 6 - 0.57 ≤ T (grid ht θ 6) ∧
      leftSignal T (grid ht θ 7) ≤ fixedCenter θ 6 + 0.57
    constructor <;> linarith only [a₆.1,a₆.2,t₆.1,t₆.2]
  · change fixedCenter θ 7 - 0.57 ≤ T (grid ht θ 7) ∧
      leftSignal T (grid ht θ 8) ≤ fixedCenter θ 7 + 0.57
    constructor <;> linarith only [a₇.1,a₇.2,t₇.1,t₇.2]
  · change fixedCenter θ 8 - 0.57 ≤ T (grid ht θ 8) ∧
      leftSignal T (grid ht θ 9) ≤ fixedCenter θ 8 + 0.57
    constructor <;> linarith only [a₈.1,a₈.2,t₈.1,t₈.2]
  · change fixedCenter θ 9 - 0.57 ≤ T (grid ht θ 9) ∧
      leftSignal T (grid ht θ 10) ≤ fixedCenter θ 9 + 0.57
    constructor <;> linarith only [a₉.1,a₉.2,t₉.1,t₉.2]

theorem checks_of_rows (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hg : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      Common.required classical θ c ≤ Common.available classical θ c)
    (hr : ∀ V, ∀ ht : V ∈ classical.canonical, ∀ θ, oriented V θ →
      ActualRows V θ (grid ht θ)) : ChecksAt Stable :=
  checks_of_ranked h hc he hg
    (fun _ ht _ ho => ranked_of_rows h hc he ht ho (hr _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
theorem numerics_of_actual_rows (hturn : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hd : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → ActualRows T θ (grid ht θ)) :
    ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Numerics T θ (grid ht θ) :=
  fun _ ht _ ho => numerics_of_ranked hturn he ht ho
    (ranked_of_rows hturn hcore he ht ho (hd _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
/-! ### from CP55Projection -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem middle_displacements (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hc : |θ-pinned| ≤ 0.00026)
    (hr : ThreeRows T (grid ht θ 6) (grid ht θ 7) (grid ht θ 8) (grid ht θ 9) (grid ht θ 10)) :
    |grid ht θ 6-refcut θ 6| ≤ 0.16 ∧ |grid ht θ 8-refcut θ 8| ≤ 0.16 := by
  have hp : grid ht θ 7 ∈ Icc (3.294:ℝ) 3.295 := by
    rw [grid_anchor]
    have hθ := abs_le.mp hc
    unfold pinned at hθ
    constructor <;> linarith only [hθ.1,hθ.2]
  obtain ⟨hb,hl,hu⟩ := hr.one.span hp
  simp only [atCut] at hb hl hu
  have hv := (neighbor_phase ht ho).1
  rw [grid_anchor] at hb hl hu hp
  have h := small_argument (θ:=θ) (hc.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  have l6 := Outer.lower13 (C:=Outer.Local13.cuts 6) (D:=[]) (m:=-33000) h (by decide +kernel)
  have u6 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 6) (m:=32900) h (by decide +kernel)
  have l8 := Outer.lower13 (C:=Outer.Local13.cuts 8) (D:=[]) (m:=99500) h (by decide +kernel)
  have u8 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 8) (m:=-99700) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l6 u6 l8 u8
  change |grid ht θ 6-Outer.curve (Outer.Local13.cuts 6) (Outer.Local13.argument θ)| ≤ _ ∧
    |grid ht θ 8-Outer.curve (Outer.Local13.cuts 8) (Outer.Local13.argument θ)| ≤ _
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hp.1,hb,hv,l6,u6]
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,hl,hu,l8,u8]

structure FiveDisplacements (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  five : ∀ i : Fin 14, (3 ≤ i.val ∧ i.val ≤ 5) ∨ (9 ≤ i.val ∧ i.val ≤ 10) →
    |v i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k v) (previous k v) (Outer.Debit.position k v)

theorem actual_from_five (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : FiveDisplacements T θ (grid ht θ)) : ActualRows T θ (grid ht θ) := by
  refine ⟨h.close,?_,h.right,h.left,h.outward⟩
  intro i hi hj hk
  have hh := middle_displacements ht ho h.close h.right
  by_cases h₆ : i = 6
  · subst i
    rw [show displacement 6=160 by decide +kernel,
      show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]]
    exact hh.1
  by_cases h₈ : i = 8
  · subst i
    rw [show displacement 8=160 by decide +kernel,
      show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]]
    exact hh.2
  have hk' : i.val ≠ 7 := fun e => hk (Fin.ext e)
  have h₆' : i.val ≠ 6 := fun e => h₆ (Fin.ext e)
  have h₈' : i.val ≠ 8 := fun e => h₈ (Fin.ext e)
  exact h.five i (by omega)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
open MeasureTheory ProbabilityTheory Set Filter Topology
/-! ### from CP58WideCosts -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v c : Fin 14 → ℝ}
structure WideRows (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop extends WideSetup θ v where
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outerRows : ∀ k,
    let b := Outer.Debit.position k v
    b ∈ Ioc (39.93:ℝ) 40.81 ∧
    Reads (atCut (previous k v) (fourth k v) b
      (Outer.intervalMean classical (sideLaw k T) (fourth k v) (previous k v))
      (Outer.intervalMean classical (sideLaw k T) (previous k v) b))

theorem five_of_wide (d : WideRows T θ v) : FiveDisplacements T θ v := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hs,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hs hh
  refine ⟨hθ,?_,d.right,d.left,?_⟩
  · have h (i : Fin 11) (hl : 2 ≤ i.val) (hr : i.val ≤ 8) :=
      Fill.WideLift.inner_price rfl hθ he hd i hl hr
    intro i hi
    have hk : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10 := by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact (h 2 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 3 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 4 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 7 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    exact (h 8 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
  intro k
  obtain ⟨hb,hr⟩ := d.outerRows k
  exact ⟨Fill.WideLift.previous_price rfl hθ he hd k,hb,hr⟩

theorem actual_of_wide (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : WideRows T θ (grid ht θ)) : ActualRows T θ (grid ht θ) :=
  actual_from_five ht ho (five_of_wide d)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v c : Fin 14 → ℝ}
theorem physical_wide_rows (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : WideSetup θ (grid ht θ))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    WideRows T θ (grid ht θ) := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hu,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hu hh
  have hp := Fill.WideLift.previous_price rfl hθ he hd
  have hp₁ : -grid ht θ 2 ∈ Icc (31.90:ℝ) 32.04 := hp false
  have hp₂ : grid ht θ 11 ∈ Icc (31.90:ℝ) 32.04 := hp true
  have h₆ := (neighbor_phase ht ho).1
  have h₇ : 0 ≤ grid ht θ 7 := by rw [grid_anchor];exact ho.2.1
  have h₆' : 0 ≤ -grid ht θ 6 := by linarith only [h₆,ho.2.1]
  have n := consecutive ht θ
  have jump := grid_jump ht ho
  have n₁ := n 1 (by decide) (by decide)
  have n₂ := n 2 (by decide) (by decide)
  have n₃ := n 3 (by decide) (by decide)
  have n₄ := n 4 (by decide) (by decide)
  have n₅ := n 5 (by decide) (by decide)
  have n₆ := n 6 (by decide) (by decide)
  have n₇ := n 7 (by decide) (by decide)
  have n₈ := n 8 (by decide) (by decide)
  have n₉ := n 9 (by decide) (by decide)
  have n₁₀ := n 10 (by decide) (by decide)
  have n₁₁ := n 11 (by decide) (by decide)
  have le₂ : 0 ≤ -grid ht θ 2 := by linarith only [hp₁.1]
  have le₅ : 0 ≤ -grid ht θ 5 := h₆'.trans (neg_le_neg n₅.1.le)
  have le₄ : 0 ≤ -grid ht θ 4 := le₅.trans (neg_le_neg n₄.1.le)
  have le₈ : 0 ≤ grid ht θ 8 := h₇.trans n₇.1.le
  have le₉ : 0 ≤ grid ht θ 9 := le₈.trans n₈.1.le
  have hi₂ : -grid ht θ 2 ≤ 34.5 := by linarith only [hp₁.2]
  have hi₄ : -grid ht θ 4 ≤ 34.5 :=
    (neg_le_neg (n₂.1.trans n₃.1).le).trans hi₂
  have hi₅ : -grid ht θ 5 ≤ 34.5 := (neg_le_neg n₄.1.le).trans hi₄
  have hi₆ : -grid ht θ 6 ≤ 34.5 := (neg_le_neg n₅.1.le).trans hi₅
  have hi₁₁ : grid ht θ 11 ≤ 34.5 := by linarith only [hp₂.2]
  have hi₉ : grid ht θ 9 ≤ 34.5 := (n₉.1.trans n₁₀.1).le.trans hi₁₁
  have hi₈ : grid ht θ 8 ≤ 34.5 := n₈.1.le.trans hi₉
  have hi₇ : grid ht θ 7 ≤ 34.5 := n₇.1.le.trans hi₈
  obtain ⟨hv,hv'⟩ := side_valid ht false
  have rev (i : Fin 14) (hl : 0 < i.val) (hh : i.val < 13) :
      -grid ht θ i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hv',neg_neg]
    exact jump i hl hh
  refine ⟨d,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact hr _ ht _ _ _ ⟨h₇,hi₇⟩
      (jump 6 (by decide) (by decide)) (jump 7 (by decide) (by decide)) (jump 8 (by decide) (by decide))
      n₆ n₇
  · exact hr _ ht _ _ _ ⟨le₈,hi₈⟩
      (jump 7 (by decide) (by decide)) (jump 8 (by decide) (by decide)) (jump 9 (by decide) (by decide))
      n₇ n₈
  · exact hr _ ht _ _ _ ⟨le₉,hi₉⟩
      (jump 8 (by decide) (by decide)) (jump 9 (by decide) (by decide)) (jump 10 (by decide) (by decide))
      n₈ n₉
  · exact hr _ hv _ _ _ ⟨h₆',hi₆⟩
      (rev 7 (by decide) (by decide)) (rev 6 (by decide) (by decide)) (rev 5 (by decide) (by decide))
      (next_reflected ht n₆) (next_reflected ht n₅)
  · exact hr _ hv _ _ _ ⟨le₅,hi₅⟩
      (rev 6 (by decide) (by decide)) (rev 5 (by decide) (by decide)) (rev 4 (by decide) (by decide))
      (next_reflected ht n₅) (next_reflected ht n₄)
  · exact hr _ hv _ _ _ ⟨le₄,hi₄⟩
      (rev 5 (by decide) (by decide)) (rev 4 (by decide) (by decide)) (rev 3 (by decide) (by decide))
      (next_reflected ht n₄) (next_reflected ht n₃)
  intro k
  refine ⟨hs k,?_⟩
  cases k
  · exact hr _ hv _ _ _ ⟨le₂,hi₂⟩
      (rev 3 (by decide) (by decide)) (rev 2 (by decide) (by decide)) (rev 1 (by decide) (by decide))
      (next_reflected ht n₂) (next_reflected ht n₁)
  exact hr _ ht _ _ _ ⟨(show 0 ≤ grid ht θ 11 by linarith only [hp₂.1]),hi₁₁⟩
      (jump 10 (by decide) (by decide)) (jump 11 (by decide) (by decide)) (jump 12 (by decide) (by decide))
      n₁₀ n₁₁

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
end
