/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Certificates
public import Wits.Variation
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterMassLaw
public import Wits.Variation



/- Source module: V14OuterGapRaw -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
def unit : ℕ := 10^15
def val (x : ℕ) := (x:ℝ)/(unit:ℝ)
def tick (j : ℕ) := (j:ℝ)/100
def raw (x : ℕ) := unit * (20000*2^18 - x) / (20000*2^18)
def step (a : ℕ) := a*a / unit
def recur (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => step (recur a n)
def ar (x : ℕ) := recur (raw x) 18
def part (b G j : ℕ) : ℕ := b * G * ar (G * (G-2*j))
def trace (g G b j : ℕ) : ℕ :=
  let q := part b G j
  g*q*unit / (100*(g*unit+q))
def atom (g G b j : ℕ) : ℕ :=
  let a := trace g G b j
  if 100*unit ≤ j*a then
    3989 * ar ((j+1)^2) * a * a / (1000000 * unit^2) else 0
def total (g G b : ℕ) := ∑ i ∈ Finset.range 245, atom g G b (180+i)

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
theorem val_nonneg (a : ℕ) : 0 ≤ val a := by unfold val;positivity
theorem tick_nonneg (a : ℕ) : 0 ≤ tick a := by unfold tick;positivity

theorem lower_div (x y : ℕ) : ((x/y:ℕ):ℝ)*y ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x y

theorem step_le (a : ℕ) : val (step a) ≤ (val a)^2 := by
  have hu := unit_pos
  have hh := lower_div (a*a) unit
  rw [Nat.cast_mul] at hh
  unfold val step
  rw [div_pow,pow_two (unit:ℝ),←div_div,div_le_div_iff_of_pos_right hu,le_div_iff₀ hu,pow_two]
  exact hh

theorem recur_bound (a n : ℕ) : val (recur a n) ≤ (val a)^(2^n) := by
  induction n with
  | zero => simp [recur]
  | succ n ih =>
    rw [recur,pow_succ,pow_mul]
    exact (step_le _).trans (pow_le_pow_left₀ (val_nonneg _) ih 2)

theorem raw_bound (x : ℕ) : val (raw x) ≤ Real.exp (-((x:ℝ)/20000)/2^18) := by
  by_cases h : x ≤ 20000*2^18
  · refine le_trans ?_ (Real.add_one_le_exp _)
    have hh := lower_div (unit * (20000*2^18-x)) (20000*2^18)
    have hu := unit_pos
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at hh
    unfold val raw
    rw [div_le_iff₀ hu]
    push_cast at hh
    linarith only [hh]
  · simp only [raw,Nat.sub_eq_zero_of_le (lt_of_not_ge h).le,mul_zero,Nat.zero_div,val,
      Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

theorem ar_bound (x : ℕ) : val (ar x) ≤ Real.exp (-((x:ℝ)/20000)) := by
  apply (recur_bound (raw x) 18).trans
  apply (pow_le_pow_left₀ (val_nonneg _) (raw_bound x) (2^18:ℕ)).trans
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1;ring)

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterRankBase -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
/- Cut statistics and the exact arithmetic of projection from a retained grid row. -/
structure State where
  c : ℝ
  g : ℝ
  e : ℝ
  dl : ℝ
  dr : ℝ
  L : ℝ
  R : ℝ

def atCut (c prev next m₁ m₂ : ℝ) : State :=
  ⟨c,m₂-m₁,c-(m₂+m₁)/2,c-m₁,m₂-c,c-prev,next-c⟩

structure Box where
  gl : ℕ
  gh : ℕ
  el : ℕ
  eh : ℕ
  dl : ℕ
  dh : ℕ
  lh : ℕ
  rl : ℕ
  rh : ℕ

def Den : ℕ := 2^100
def read (d i : ℕ) := (i:ℝ)/(d:ℝ)

def Fit (x : State) (d : ℕ) (a : Box) : Prop :=
  read d a.gl ≤ 1000000*x.g ∧ 1000000*x.g ≤ read d a.gh ∧
  read d a.el ≤ 1000000*(x.e+1) ∧ 1000000*(x.e+1) ≤ read d a.eh ∧
  read d a.dl ≤ 1000000*x.dr ∧ 1000000*x.dr ≤ read d a.dh ∧
  1000000*x.L ≤ read d a.lh ∧ read d a.rl ≤ 1000000*x.R ∧ 1000000*x.R ≤ read d a.rh

def contains (b a : Box) : Bool :=
  decide (Den*b.gl ≤ a.gl) && decide (a.gh ≤ Den*b.gh) &&
  decide (Den*b.el ≤ a.el) && decide (a.eh ≤ Den*b.eh) &&
  decide (Den*b.dl ≤ a.dl) && decide (a.dh ≤ Den*b.dh) &&
  decide (a.lh ≤ Den*b.lh) && decide (Den*b.rl ≤ a.rl) && decide (a.rh ≤ Den*b.rh)

variable {i j : ℕ} {a b : Box} {x : State}

theorem lower (h : Den*i ≤ j) : read 1 i ≤ read Den j := by
  have ht : (Den:ℝ)*(i:ℝ) ≤ j := by exact_mod_cast h
  unfold read
  rw [Nat.cast_one,div_one,le_div_iff₀ (by unfold Den;positivity),mul_comm]
  exact ht

theorem upper (h : j ≤ Den*i) : read Den j ≤ read 1 i := by
  have ht : (j:ℝ) ≤ Den*(i:ℝ) := by exact_mod_cast h
  unfold read
  rw [Nat.cast_one,div_one,div_le_iff₀ (by unfold Den;positivity),mul_comm]
  exact ht

theorem Fit.enlarge (hx : Fit x Den a) (h : contains b a = true) : Fit x 1 b := by
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := h
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉⟩ := hx
  exact ⟨(lower h₁).trans t₁,t₂.trans (upper h₂),(lower h₃).trans t₃,t₄.trans (upper h₄),
    (lower h₅).trans t₅,t₆.trans (upper h₆),t₇.trans (upper h₇),(lower h₈).trans t₈,t₉.trans (upper h₉)⟩

structure Entry where
  index : ℕ
  first : ℕ
  last : ℕ
  el : ℕ
  eh : ℕ
  dl : ℕ
  dh : ℕ
  lh : ℕ
  rl : ℕ
  rh : ℕ

def Entry.box (a : Entry) : Box :=
  ⟨Den*((2100+a.first)*2000),Den*((2101+a.last)*2000),a.el,a.eh,a.dl,a.dh,a.lh,a.rl,a.rh⟩

def Entry.covers (r : Entry) (x : State) : Prop :=
  (r.index:ℝ) ≤ 80*x.c ∧ 80*x.c ≤ r.index+1 ∧ Fit x Den r.box

structure Query where
  lo : ℕ
  hi : ℕ
  box : Box

def Query.hit (q : Query) (r : Entry) : Bool :=
  decide (q.lo*2 ≤ (r.index+1)*25) && decide (r.index*25 ≤ q.hi*2)

def Query.test (q : Query) (r : Entry) : Bool :=
  !(q.hit r) || contains q.box r.box

def Query.support (q : Query) (x : State) : Prop :=
  (q.lo:ℝ) ≤ 1000*x.c ∧ 1000*x.c ≤ q.hi

theorem Query.obtain_fit {q : Query} {r : Entry}
    (h : q.test r = true) (hr : r.covers x) (hq : q.support x) : Fit x 1 q.box := by
  have h₁ : (q.lo:ℝ)*2 ≤ (r.index+1:ℝ)*25 := by linarith only [hr.2.1,hq.1]
  have h₂ : (r.index:ℝ)*25 ≤ (q.hi:ℝ)*2 := by linarith only [hr.1,hq.2]
  have he : q.hit r = true := by
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rw [test,he] at h
  exact hr.2.2.enlarge h
end Ranking

end Wits.Gaussian.V14.Outer
end
end
