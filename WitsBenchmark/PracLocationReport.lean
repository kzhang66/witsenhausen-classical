/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracLocationReflect


public import WitsBenchmark.PracUncutGap

/- Source module: PracLocationLabels -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Route
variable {P : Program} {D : Vertex → ℤ} {best c d e : ℤ} {u v : Vertex}

def visit (P : Program) (v : Vertex) (c : ℤ) :=
  ∃ d e, P.Path v d ∧ Tail P v e ∧ c=d+e-P.price v

def travel (P : Program) (u v : Vertex) (c : ℤ) :=
  P.allowed u v ∧ ∃ d e, P.Path u d ∧ Tail P v e ∧ c=d+P.between u v+e

def vertexLabel (P : Program) (D : Vertex → ℤ) (v : Vertex) :=
  D v+D (mirror v)-P.price v
def edgeLabel (P : Program) (D : Vertex → ℤ) (u v : Vertex) :=
  D u+P.between u v+D (mirror v)

theorem visit_complete (h : visit P v c) : P.Complete c := by
  obtain ⟨_,_,h1,h2,rfl⟩ := h
  exact join_vertex h1 h2

theorem travel_complete (h : travel P u v c) : P.Complete c := by
  obtain ⟨he,_,_,h1,h2,rfl⟩ := h
  exact join_gap h1 h2 he

theorem lower_vertex (hr : Reversible P) (hd : P.Lower D best) (h : visit P v c) :
    vertexLabel P D v ≤ c := by
  obtain ⟨_,_,h1,h2,rfl⟩ := h
  exact sub_le_sub (add_le_add (hd.any_prefix h1) (hd.any_prefix (to_prefix hr h2))) le_rfl

theorem lower_edge (hr : Reversible P) (hd : P.Lower D best) (h : travel P u v c) :
    edgeLabel P D u v ≤ c := by
  obtain ⟨_,_,_,h1,h2,rfl⟩ := h
  exact add_le_add (add_le_add (hd.any_prefix h1) le_rfl) (hd.any_prefix (to_prefix hr h2))

theorem suffix_attained (hr : Reversible P) (hd : P.Exact D best) (v : Vertex) :
    Tail P v (D (mirror v)) := by
  have hh := to_suffix hr (hd.attains (mirror v))
  rwa [mirror_twice] at hh

theorem minimum_vertex (hr : Reversible P) (hd : P.Exact D best) (v : Vertex) :
    IsLeast {c | visit P v c} (vertexLabel P D v) :=
  ⟨⟨_,_,hd.attains v,suffix_attained hr hd v,rfl⟩,fun _ => lower_vertex hr hd.toLower⟩

theorem minimum_edge (hr : Reversible P) (hd : P.Exact D best) (he : P.allowed u v) :
    IsLeast {c | travel P u v c} (edgeLabel P D u v) :=
  ⟨⟨he,_,_,hd.attains u,suffix_attained hr hd v,rfl⟩,fun _ => lower_edge hr hd.toLower⟩

end Wits.Gaussian.Local.Location
end
end

/- Source module: PracLocationReport -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Route Marked
def green (v : Vertex) : Prop := ∃ l r, v.kind = .fine l r
def bandD (v : Vertex) (b : ℕ) : Prop := ∃ j, v.kind = .coarse j ∧ b ≤ 16+j.val
def records (v : Vertex) (a y t : ℝ) : Prop := coord v=index a t ∧
  (green v ↔ y<0.16) ∧ (∀ b : ℕ, 16 ≤ b → (b:ℝ)/100 ≤ y → bandD v b)

def PairTest (P : Program) (D : Vertex → ℤ) (W : Band) :=
  ∀ u v, P.allowed u v → coord u ≤ W.span → -W.span ≤ coord v →
    (green u ∧ green v → W.floor (coord v-coord u) ≤ (edgeLabel P D u v:ℝ)) ∧
    (¬(green u ∧ green v) → (W.other:ℝ) ≤ (edgeLabel P D u v:ℝ))

structure Tests (P : Program) (D : Vertex → ℤ) : Prop where
  lower : P.Lower D 16579261002
  ref : Reversible P
  through285 : ∀ v, |coord v| ≤ 285 → bandD v 16 → 16696364328 ≤ vertexLabel P D v
  through295 : ∀ v, |coord v| ≤ 295 → bandD v 17 → 16695139711 ≤ vertexLabel P D v
  through323 : ∀ v, |coord v| ≤ 323 → bandD v 22 → 16695573463 ≤ vertexLabel P D v
  inner : PairTest P D central
  wide : PairTest P D extended
  short145 : ∀ u v, P.allowed u v → green u → 130 ≤ coord u → coord u ≤ 163 →
      coord v-coord u ≤ 145 → 16722773451 ≤ edgeLabel P D u v
  short140 : ∀ u v, P.allowed u v → green u → 163 ≤ coord u → coord u ≤ 200 →
      coord v-coord u ≤ 140 → 16715569584 ≤ edgeLabel P D u v
  openRight : ∀ v, coord v ≤ 130 → 16698930006 ≤ D v+P.finish v
  empty : 16698930006 ≤ P.empty

structure Traced (S : Finset ℝ) (f : ℝ → ℝ) (P : Program) (t : ℝ) (c : ℤ) : Prop where
  node : ∀ a ∈ S, ∃ v, records v a (f a) t ∧ visit P v c
  edge : ∀ a z, Consecutive S a z →
    ∃ u v, records u a (f a) t ∧ records v z (f z) t ∧ travel P u v c
  left : c=P.empty ∨ ∃ a ∈ S, ∃ v d, records v a (f a) t ∧ Tail P v d ∧ c=P.start v+d
  right : c=P.empty ∨ ∃ a ∈ S, ∃ v d, records v a (f a) t ∧ P.Path v d ∧ c=d+P.finish v

variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ} {c : ℤ}

theorem open_mark (ht : Tests P D) (hx : Traced S f P t c)
    (ho : (∀ a ∈ S, -130 ≤ index a t) ∨ (∀ a ∈ S, index a t ≤ 130)) :
    16698930006 ≤ c := by
  rcases ho with h|h
  · rcases hx.left with he|⟨a,ha,v,d,hv,hd,he⟩
    · exact ht.empty.trans_eq he.symm
    have hv' : coord (mirror v) ≤ 130 := by rw [mirror_at,hv.1];have := h a ha;omega
    have h1 := ht.openRight _ hv'
    have h2 := ht.lower.any_prefix (to_prefix ht.ref hd)
    have h3 := ht.ref.ends (mirror v)
    rw [mirror_twice] at h3
    omega
  rcases hx.right with he|⟨a,ha,v,d,hv,hd,he⟩
  · exact ht.empty.trans_eq he.symm
  have h1 := ht.openRight v (hv.1.trans_le (h a ha))
  have h2 := ht.lower.any_prefix hd
  omega

end Wits.Gaussian.Local.Location
end
end
