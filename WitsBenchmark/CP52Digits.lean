/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import WitsBenchmark.V14Names
public import WitsBenchmark.CP85TallyTrialBins_M

public import WitsBenchmark.V14PhasePackFrame

/- Source module: V14PhasePackSeries -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def R7 : ℕ := 2^slot
def pos7 (r : Bool) (n j : ℕ) := if r then j else n - 1 - j

def word7 (r : Bool) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range n, A (i+j) * R7 ^ pos7 r n j

theorem append_formula (r : Bool) (n m a b : ℕ) :
    appendWord r n m a b =
      if r then a + b * R7^n else a * R7^m + b := by
  cases r <;> simp only [appendWord,R7,if_true,if_false,Bool.false_eq_true,← pow_mul]
  · exact congrArg (· + b) (Nat.shiftLeft_eq a (slot*m))
  · exact congrArg (a + ·) (Nat.shiftLeft_eq b (slot*n))

theorem word_append (r : Bool) (n m : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    word7 r (n+m) A i = appendWord r n m (word7 r n A i) (word7 r m A (i+n)) := by
  rw [append_formula]
  cases r
  · simp only [if_false,Bool.false_eq_true,word7,pos7,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [mul_assoc,← pow_add,show n+m-1-j=n-1-j+m by omega]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Nat.add_assoc,show n+m-1-(n+j)=m-1-j by omega]
  · simp only [if_true,word7,pos7,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.add_assoc,mul_assoc,← pow_add,show n+j=j+n by omega]

theorem word_single (r : Bool) (A : ℕ → ℕ) (i : ℕ) :
    word7 r 1 A i = A i := by
  cases r <;> simp [word7,pos7]

variable {r : Bool} {c : ℕ} {A B : ℕ → ℕ}

def Steps (c : ℕ) (A B : ℕ → ℕ) :=
  ∀ i, nextNat (A i) (B i) = A (i+1) ∧ nextNat (B i) c = B (i+1)

def EngineSpec (r : Bool) (c : ℕ) (A B : ℕ → ℕ) (n : ℕ) (F : Engine) :=
  ∀ i, F r c (A i) (B i) = (A (i+n), B (i+n), word7 r n A i)

theorem leaf_spec (hh : Steps c A B) (r : Bool) (n : ℕ) :
    EngineSpec r c A B n (leaf n) := by
  induction n with
  | zero =>
    intro i
    simp [leaf,word7]
  | succ n ih =>
    intro i
    rw [leaf,(hh i).1,(hh i).2,ih]
    have hw := word_append r 1 n A i
    rw [word_single,show 1+n=n+1 by omega] at hw
    rw [hw,show i+(n+1)=i+1+n by omega]

theorem join_spec {n m : ℕ} {F G : Engine}
    (h : EngineSpec r c A B n F) (k : EngineSpec r c A B m G) :
    EngineSpec r c A B (n+m) (composeBlock n m F G) := by
  intro i
  simp only [composeBlock,h i,k (i+n),word_append,Nat.add_assoc]

theorem block_spec (hh : Steps c A B) (r : Bool) (n : ℕ) :
    EngineSpec r c A B (blockWidth n) (blockTree n) := by
  induction n with
  | zero => exact leaf_spec hh r 27
  | succ n ih =>
    rw [blockTree,show blockWidth (n+1) = blockWidth n + blockWidth n by
      rw [blockWidth,blockWidth,pow_succ];ring]
    exact join_spec ih ih

theorem run3105_spec (hh : Steps c A B) (r : Bool) :
    EngineSpec r c A B 3105 run3105 :=
  join_spec (block_spec hh r 6) (join_spec (block_spec hh r 5)
    (join_spec (block_spec hh r 4) (join_spec (block_spec hh r 1) (block_spec hh r 0))))

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhasePackColumn -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def read7 (a j : ℕ) : ℕ := (a >>> (slot*j)) % R7

theorem R7_pos : 0 < R7 := pow_pos (by decide) _

variable {α : Type} (s : Finset α) (w e : α → ℕ) (k : ℕ)

def polynomial7 := ∑ i ∈ s, w i * R7 ^ e i

def lower7 := ∑ i ∈ s, if e i < k then w i * R7 ^ e i else 0
def line7 := ∑ i ∈ s, if e i = k then w i else 0
def upper7 := ∑ i ∈ s, if k < e i then w i * R7 ^ (e i - (k+1)) else 0

theorem polynomial_split :
    polynomial7 s w e =
      lower7 s w e k + R7^k * (line7 s w e k + R7 * upper7 s w e k) := by
  simp only [polynomial7,lower7,line7,upper7,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (e i) k with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h,mul_comm]
  · simp only [if_neg (not_lt.mpr h.le),if_neg h.ne',if_pos h,zero_add]
    conv => lhs;rw [show e i = k+1+(e i-(k+1)) by omega,pow_add,pow_succ]
    ring

theorem low_bound (ht : ∑ i ∈ s, w i < R7) : lower7 s w e k < R7^k := by
  cases k with
  | zero => simp [lower7]
  | succ k =>
    calc
      lower7 s w e (k+1) ≤ (∑ i ∈ s, w i) * R7^k := by
        rw [lower7,Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · rename_i hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right R7_pos (Nat.le_of_lt_succ hi))
        · exact Nat.zero_le _
      _ < R7 * R7^k := Nat.mul_lt_mul_of_pos_right ht (pow_pos R7_pos _)
      _ = R7^(k+1) := (pow_succ' _ _).symm

theorem line_bound (ht : ∑ i ∈ s, w i < R7) : line7 s w e k < R7 := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) ht
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem polynomial_read (ht : ∑ i ∈ s, w i < R7) :
    read7 (polynomial7 s w e) k = line7 s w e k := by
  have hp : 0 < R7^k := pow_pos R7_pos _
  rw [read7,Nat.shiftRight_eq_div_pow,pow_mul,show 2^slot=R7 from rfl,
    polynomial_split s w e k,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (low_bound s w e k ht),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (line_bound s w e k ht)]

variable {β : Type} (t : Finset β) (v f : β → ℕ)

theorem poly_mul7 :
    polynomial7 s w e * polynomial7 t v f =
      polynomial7 (s ×ˢ t) (fun p => w p.1 * v p.2) (fun p => e p.1 + f p.2) := by
  rw [polynomial7,polynomial7,polynomial7,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhasePackDot -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Directions := Bool × Fin 3105
def place (p : Directions) : ℕ := if p.1 then 3105+p.2.val else 3104-p.2.val
def label7 (m : ℤ) (p : Directions) : ℤ := m+place p-3104
def window7 : Finset ℤ := Finset.Icc (-8100:ℤ) 8100
def reverse7 (k : ℤ) := (8100-k).toNat
def focus7 (m : ℤ) := (11204-m).toNat
def packet7 (a : Directions → ℕ) := polynomial7 Finset.univ a place
def reversed7 (b : ℤ → ℕ) := polynomial7 window7 b reverse7

def dot7 (a : Directions → ℕ) (b : ℤ → ℕ) (m : ℤ) :=
  ∑ p : Directions, if label7 m p ∈ window7 then a p * b (label7 m p) else 0

theorem place_eq (m : ℤ) (hm : m ≤ 11204) (p : Directions) (k : ℤ) (hk : k ∈ window7) :
    place p + reverse7 k = focus7 m ↔ label7 m p = k := by
  have he : k ≤ 8100 := (Finset.mem_Icc.mp hk).2
  rw [reverse7,focus7,label7]
  omega

theorem join_word7 (n : ℕ) (a : Bool → ℕ → ℕ) :
    (∑ p : Bool × Fin n, a p.1 p.2.val *
      R7^(if p.1 then n+p.2.val else n-1-p.2.val)) =
      word7 false n (a false) 0 + word7 true n (a true) 0 * R7^n := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [word7,pos7,if_true,if_false,Bool.false_eq_true,Nat.zero_add,Finset.sum_mul]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun i => a false i*R7^(n-1-i)) n
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← pow_add,add_comm n]

theorem packet_sum (a : Bool → ℕ → ℕ) :
    packet7 (fun p => a p.1 p.2.val) =
      word7 false 3105 (a false) 0 + word7 true 3105 (a true) 0 * R7^3105 :=
  join_word7 3105 a

theorem dot_generic {α : Type} (s : Finset α) (t : Finset ℤ)
    (a : α → ℕ) (b : ℤ → ℕ) (f : α → ℕ) (g : ℤ → ℕ) (v : α → ℤ) (m : ℕ)
    (hm : ∀ p k, k ∈ t → (f p + g k = m ↔ v p = k))
    (ht : (∑ p ∈ s, a p) * (∑ k ∈ t, b k) < R7) :
    read7 (polynomial7 s a f * polynomial7 t b g) m =
      ∑ p ∈ s, if v p ∈ t then a p * b (v p) else 0 := by
  have hu : (∑ q ∈ s ×ˢ t, a q.1 * b q.2) < R7 := by
    rw [Finset.sum_product]
    rw [Finset.sum_mul] at ht
    simpa only [Finset.mul_sum] using ht
  rw [poly_mul7,polynomial_read _ _ _ _ hu,line7,Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc
    _ = ∑ k ∈ t, if v p = k then a p * b k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hm p k hk]
    _ = _ := Finset.sum_ite_eq _ _ _

theorem dot_extracted (a : Directions → ℕ) (b : ℤ → ℕ) {m : ℤ} (hm : m ≤ 11204)
    (ht : (∑ p, a p) * (∑ k ∈ window7, b k) < R7) :
    read7 (packet7 a * reversed7 b) (focus7 m) = dot7 a b m :=
  dot_generic Finset.univ window7 a b place reverse7 (label7 m) (focus7 m) (place_eq m hm) ht

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhasePackParts -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200

def full7 : ℕ := 2^430
def quota : ℕ := 2^460
def quota1 : ℕ := 2^900
def hlimit : ℕ := 128*full7

def mix7 (x y z : ℕ) := x + quota * (y + quota1 * z)
def parts7 (v : ℕ) : ℕ × ℕ × ℕ := (v % quota, (v >>> 460) % quota1, v >>> 1360)

theorem parts7_eq {x y z : ℕ} (hx : x < quota) (hy : y < quota1) :
    parts7 (mix7 x y z) = (x,y,z) := by
  have h₀ : 0 < quota := by decide +kernel
  have h₁ : 0 < quota1 := by decide +kernel
  rw [parts7,mix7,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^460=quota from rfl,show (2:ℕ)^1360=quota*quota1 by decide +kernel,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ h₀,Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_div_left _ _ h₁,Nat.div_eq_of_lt hy,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

variable {α : Type}

theorem summed_cap {s : Finset α} {f : α → ℕ} {K : ℕ} (h : ∀ i ∈ s, f i ≤ K) :
    ∑ i ∈ s, f i ≤ s.card*K := by
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum h : ∑ i ∈ s, f i ≤ ∑ _ ∈ s, K)

def encode7 (z h : ℕ) := mix7 z (z*h) (z*h^2)

theorem encode7_bound {z h : ℕ} (hz : z ≤ 16200) (hh : h ≤ hlimit) :
    encode7 z h ≤ encode7 16200 hlimit := by
  unfold encode7 mix7
  exact Nat.add_le_add hz (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hz hh)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hz (Nat.pow_le_pow_left hh _)))))

theorem window7_size : window7.card = 16201 := by
  rw [window7,Int.card_Icc]
  decide +kernel

theorem directions_size : (Finset.univ : Finset Directions).card = 6210 := by
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

theorem extraction_bound {a : Directions → ℕ} {b : ℤ → ℕ}
    (ha : ∀ p, a p ≤ full7) (hb : ∀ k ∈ window7, b k ≤ encode7 16200 hlimit) :
    (∑ p, a p) * (∑ k ∈ window7, b k) < R7 := by
  have hs : (∑ p, a p) ≤ 6210 * full7 := by
    rw [← directions_size]
    exact summed_cap fun p _ => ha p
  have hu := summed_cap hb
  rw [window7_size] at hu
  exact lt_of_le_of_lt (Nat.mul_le_mul hs hu) (by decide +kernel)

def momentSum (s : Finset α) (a z h : α → ℕ) (j : ℕ) :=
  ∑ i ∈ s, a i * z i * h i ^ j

theorem mixed_sum (s : Finset α) (a z h : α → ℕ) :
    (∑ i ∈ s, a i * encode7 (z i) (h i)) =
      mix7 (momentSum s a z h 0) (momentSum s a z h 1) (momentSum s a z h 2) := by
  simp only [mix7,encode7,momentSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mixed_parts {s : Finset α} (hc : s.card ≤ 6210)
    {a z h : α → ℕ} (ha : ∀ i, a i ≤ full7) (hz : ∀ i, z i ≤ 16200)
    (hh : ∀ i, h i ≤ hlimit) :
    parts7 (∑ i ∈ s, a i * encode7 (z i) (h i)) =
      (momentSum s a z h 0,momentSum s a z h 1,momentSum s a z h 2) := by
  have he (j : ℕ) : momentSum s a z h j ≤ 6210*(full7*16200*hlimit^j) :=
    (summed_cap (s:=s) fun i _ => Nat.mul_le_mul (Nat.mul_le_mul (ha i) (hz i))
      (Nat.pow_le_pow_left (hh i) j)).trans (Nat.mul_le_mul_right _ hc)
  rw [mixed_sum]
  exact parts7_eq (lt_of_le_of_lt (he 0) (by decide +kernel))
    (lt_of_le_of_lt (he 1) (by decide +kernel))

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhasePackLedger_M -/
@[expose] public section

/-! ### V14PhasePackLedger -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def credit7 (c : ℕ) (p : RayRow) := slide7 (rawPulse c p * tag7 p) (anchor7 p)

def passes7 (c H K : ℕ) (p : RayRow) :=
  inDomain7 p = true ∧ charge7 p (rawPulse c p) H K = p.target

def ledger7 (c H K : ℕ) (rows : List RayRow) (d : ℕ) : Prop :=
  (rows.map (credit7 c)).sum = d ∧ ∀ p ∈ rows, passes7 c H K p

theorem slide7_eq (x n : ℕ) : slide7 x n = x * R7^n :=
  (Nat.shiftLeft_eq x (slot*n)).trans (by rw [pow_mul];rfl)

theorem slide7_add (x y n : ℕ) : slide7 (x+y) n = slide7 x n + slide7 y n := by
  simp only [slide7_eq,add_mul]

theorem slide7_slide (x n m : ℕ) : slide7 (slide7 x n) m = slide7 x (n+m) := by
  simp only [slide7_eq,mul_assoc,pow_add]

variable {c H K s d : ℕ} {rows : List RayRow}

theorem acc7_ledger (ha : acc7 c H K s rows = (d,true)) :
    ledger7 c H K rows (slide7 d s) := by
  induction rows generalizing d with
  | nil =>
    rw [acc7,Prod.mk.injEq] at ha
    simp [ledger7,← ha.1,slide7_eq]
  | cons p ps ih =>
    obtain ⟨hd,hh⟩ := Prod.mk.inj ha
    change slide7 (rawPulse c p * tag7 p) (anchor7 p - s) + (acc7 c H K s ps).1 = d at hd
    change (inDomain7 p && Nat.ble s (anchor7 p) &&
      charge7 p (rawPulse c p) H K == p.target && (acc7 c H K s ps).2) = true at hh
    simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at hh
    have hl := ih (d:=(acc7 c H K s ps).1) (Prod.ext rfl hh.2)
    constructor
    · rw [List.map_cons,List.sum_cons,hl.1,← hd,slide7_add,slide7_slide,Nat.sub_add_cancel hh.1.1.2]
      rfl
    · exact List.forall_mem_cons.mpr ⟨⟨hh.1.1.1,hh.1.2⟩,hl.2⟩

theorem ledger7_append {more : List RayRow} {e : ℕ}
    (ha : ledger7 c H K rows d) (hb : ledger7 c H K more e) :
    ledger7 c H K (rows ++ more) (d+e) := by
  constructor
  · rw [List.map_append,List.sum_append,ha.1,hb.1]
  · intro p hp
    exact (List.mem_append.mp hp).elim (ha.2 p) (hb.2 p)

end Wits.Gaussian.V14.Phase
end

/-! ### V14PhasePackMoments -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def modifier7 (r : Bool) (k : ℤ) :=
  if k ∈ window7 then if r then (k+8100).toNat else 1 else 0

def wordH7 (r : Bool) (h : ℤ → ℕ) :=
  reversed7 fun k => encode7 (modifier7 r k) (h k)

theorem modifier7_bound (r : Bool) (k : ℤ) : modifier7 r k ≤ 16200 := by
  simp only [modifier7,window7,Finset.mem_Icc]
  split_ifs <;> omega

theorem cell7_eq (a j : ℕ) : cell7 a j = read7 a j := by
  rw [cell7,take7,show slide7 1 1 = R7 by decide +kernel]
  rfl

theorem linear_square {α : Type} (s : Finset α) (a z h : α → ℕ) (v : ℕ) (u : ℤ)
    (he : parts7 v = (momentSum s a z h 0,momentSum s a z h 1,momentSum s a z h 2)) :
    linear7 u v = ∑ p ∈ s, (a p:ℤ) * z p * (u + 64*unit430 - h p) ∧
    square7 u v = ∑ p ∈ s, (a p:ℤ) * z p * (u + 64*unit430 - h p)^2 := by
  have h₀ : lowMap7 v = momentSum s a z h 0 := congrArg Prod.fst he
  have h₁ : middleMap7 v = momentSum s a z h 1 := congrArg (fun w => w.2.1) he
  have h₂ : highMap7 v = momentSum s a z h 2 := congrArg (fun w => w.2.2) he
  rw [linear7,square7,h₀,h₁,h₂]
  simp only [momentSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem wordH7_result {a : Directions → ℕ} {h : ℤ → ℕ}
    (ha : ∀ p, a p ≤ full7) (hh : ∀ k, h k ≤ hlimit)
    {m : ℤ} (hm : m ≤ 11204) (r : Bool) (u : ℤ) :
    let v := cell7 (packet7 a * wordH7 r h) (focus7 m)
    linear7 u v = ∑ p, (a p:ℤ) * modifier7 r (label7 m p) *
      (u + 64*unit430 - h (label7 m p)) ∧
    square7 u v = ∑ p, (a p:ℤ) * modifier7 r (label7 m p) *
      (u + 64*unit430 - h (label7 m p))^2 := by
  let b k := encode7 (modifier7 r k) (h k)
  have hb : ∀ k ∈ window7, b k ≤ encode7 16200 hlimit :=
    fun k _ => encode7_bound (modifier7_bound r k) (hh k)
  apply linear_square Finset.univ a (fun p => modifier7 r (label7 m p))
    (fun p => h (label7 m p))
  rw [cell7_eq,wordH7,dot_extracted a b hm (extraction_bound ha hb)]
  have he : dot7 a b m =
      ∑ p, a p * encode7 (modifier7 r (label7 m p)) (h (label7 m p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hl : label7 m p ∈ window7
    · rw [if_pos hl]
    · simp [hl,modifier7,encode7,mix7]
  rw [he]
  exact mixed_parts directions_size.le ha (fun p => modifier7_bound r _) (fun p => hh _)

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhasePackDensity -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def unit896 : ℕ := 2^896

theorem domain7 {p : RayRow} (hp : inDomain7 p = true) :
    -7000 ≤ leftIndex p ∧ leftIndex p ≤ 7000 ∧
    -64*(unit430:ℤ) ≤ p.u ∧ p.u ≤ 64*(unit430:ℤ) ∧ p.m ≤ unit430 := of_decide_eq_true hp

theorem tag7_eq (p : RayRow) :
    tag7 p = p.m + p.m*(p.u+64*unit430).toNat*unit896 := by
  unfold tag7
  rw [Nat.shiftLeft_eq,← mul_assoc]
  rfl

theorem tag7_bound {p : RayRow} (hp : inDomain7 p = true) :
    tag7 p ≤ full7 + full7*hlimit*unit896 := by
  obtain ⟨_,_,_,hu,hm⟩ := domain7 hp
  have h : (p.u+64*unit430).toNat ≤ hlimit := by
    change (p.u+64*unit430).toNat ≤ 128*unit430
    omega
  rw [tag7_eq]
  exact Nat.add_le_add hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm h))

theorem list7_map {α : Type} (rows : List RayRow) [AddCommMonoid α] (f : RayRow → α) :
    (rows.map f).sum = ∑ i, f (rows.get i) := by
  have he := List.sum_ofFn (f:=f ∘ rows.get)
  rw [← List.map_ofFn,List.ofFn_get] at he
  exact he

theorem count7 {α : Type} (s : Finset α) (hs : s.card ≤ 648)
    (w : α → Directions → ℕ) (hw : ∀ i ∈ s, ∀ j, w i j ≤ full7)
    (z : α → ℕ) (hz : ∀ i ∈ s, z i ≤ full7 + full7*hlimit*unit896) :
    (∑ p ∈ s ×ˢ (Finset.univ : Finset Directions), w p.1 p.2 * z p.1) < R7 := by
  have hb : ∀ p ∈ s ×ˢ (Finset.univ : Finset Directions),
      w p.1 p.2 * z p.1 ≤ full7 * (full7 + full7*hlimit*unit896) := by
    intro p hp
    have hi := (Finset.mem_product.mp hp).1
    exact Nat.mul_le_mul (hw _ hi _) (hz _ hi)
  have hk := summed_cap hb
  rw [Finset.card_product,directions_size] at hk
  exact lt_of_le_of_lt (hk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)))
    (by decide +kernel)

theorem weighted7 {α : Type} (s : Finset α) (w : α → Directions → ℕ) (z e : α → ℕ) :
    (∑ i ∈ s, slide7 (packet7 (w i) * z i) (e i)) =
      polynomial7 (s ×ˢ Finset.univ) (fun p => w p.1 p.2 * z p.1)
        (fun p => e p.1 + place p.2) := by
  rw [polynomial7,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slide7_eq,packet7,polynomial7,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

def hits7 (a : Directions → ℕ) (b k : ℕ) :=
  ∑ j, if b + place j = k then a j else 0

theorem density_read {c d : ℕ} (rows : List RayRow) (a : RayRow → Directions → ℕ)
    (hs : rows.length ≤ 648) (hb : ∀ p ∈ rows, ∀ j, a p j ≤ full7)
    (hz : ∀ p ∈ rows, inDomain7 p = true) (hr : ∀ p ∈ rows, rawPulse c p = packet7 (a p))
    (hd : (rows.map (credit7 c)).sum = d) (k : ℕ) :
    read7 d k = (rows.map fun p => hits7 (a p) (anchor7 p) k * tag7 p).sum := by
  let g := rows.get
  let s : Finset (Fin rows.length) := Finset.univ
  have hc : s.card ≤ 648 := by simpa [s] using hs
  have hi : ∀ i, g i ∈ rows := fun i => List.get_mem _ _
  have hh := count7 s hc (fun i => a (g i)) (fun i _ => hb _ (hi i))
    (fun i => tag7 (g i)) (fun i _ => tag7_bound (hz _ (hi i)))
  have he : d = ∑ i ∈ s, slide7 (packet7 (a (g i)) * tag7 (g i)) (anchor7 (g i)) := by
    rw [← hd,list7_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun x => slide7 (x * tag7 (g i)) (anchor7 (g i))) (hr _ (hi i))
  rw [he,weighted7 s (fun i => a (g i)) (fun i => tag7 (g i)) (fun i => anchor7 (g i)),
    polynomial_read _ _ _ _ hh,line7,Finset.sum_product,list7_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hits7,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,g]

end Wits.Gaussian.V14.Phase
end

/- Source module: CP52Digits -/
@[expose] public section

-- V14PhasePackSlices
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def sliceDen7 (a : RayRow → ℕ) (rows : List RayRow) :=
  (rows.map (fun p => a p * p.m)).sum

def mom7 (a : RayRow → ℕ) (rows : List RayRow) :=
  (rows.map (fun p => a p * p.m * (p.u+64*unit430).toNat)).sum

theorem slice7_eq (a : RayRow → ℕ) (rows : List RayRow) :
    (rows.map fun p => a p * tag7 p).sum =
      sliceDen7 a rows + unit896 * mom7 a rows := by
  induction rows with
  | nil => simp [sliceDen7,mom7]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih,tag7_eq]
    simp only [sliceDen7,mom7,List.map_cons,List.sum_cons]
    ring

theorem den7_bound {a : RayRow → ℕ} {rows : List RayRow} (hs : rows.length ≤ 648)
    (ha : ∀ p ∈ rows, a p ≤ full7) (hp : ∀ p ∈ rows, p.m ≤ full7) :
    sliceDen7 a rows < unit896 := by
  rw [sliceDen7,list7_map]
  have hb := summed_cap (s:=(Finset.univ : Finset (Fin rows.length)))
    (fun i _ => Nat.mul_le_mul (ha _ (List.get_mem rows i)) (hp _ (List.get_mem rows i)))
  rw [Finset.card_univ,Fintype.card_fin] at hb
  exact lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_right _ hs)) (by decide +kernel)

def denRead7 (d : ℕ) := d % (1 <<< 896)
def momRead7 (d : ℕ) := d >>> 896

theorem read7_pair {a : RayRow → ℕ} {rows : List RayRow} {d : ℕ}
    (hd : d = (rows.map fun p => a p * tag7 p).sum)
    (hs : rows.length ≤ 648) (ha : ∀ p ∈ rows, a p ≤ full7)
    (hp : ∀ p ∈ rows, p.m ≤ full7) :
    denRead7 d = sliceDen7 a rows ∧ momRead7 d = mom7 a rows := by
  have hb := den7_bound hs ha hp
  rw [hd,slice7_eq,denRead7,momRead7,show 1 <<< 896 = unit896 by decide +kernel,
    Nat.shiftRight_eq_div_pow,show 2^896=unit896 from rfl,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (by decide +kernel : 0 < unit896),
    Nat.div_eq_of_lt hb,zero_add]
  exact ⟨rfl,rfl⟩

def measured7 (m : RayRow → ℤ) (p : RayRow) := m p * p.m
def weightedS7 (m : RayRow → ℤ) (p : RayRow) := measured7 m p * p.u

theorem cast7_pair {a : RayRow → ℕ} {rows : List RayRow} {d : ℕ} {m : RayRow → ℤ}
    (hd : d = (rows.map fun p => a p * tag7 p).sum)
    (hs : rows.length ≤ 648) (ha : ∀ p ∈ rows, a p ≤ full7)
    (hp : ∀ p ∈ rows, inDomain7 p = true)
    (he : ∀ p ∈ rows, (a p:ℤ) = m p) :
    (denRead7 d:ℤ) = (rows.map (measured7 m)).sum ∧
    (momRead7 d:ℤ) = (rows.map (weightedS7 m)).sum +
      64*unit430*(rows.map (measured7 m)).sum := by
  obtain ⟨h₁,h₂⟩ := read7_pair hd hs ha (fun p h => (domain7 (hp p h)).2.2.2.2)
  rw [h₁,h₂,sliceDen7,mom7,list7_map,list7_map,list7_map,list7_map,Nat.cast_sum,Nat.cast_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul,he _ (List.get_mem _ _),measured7]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hl := (domain7 (hp _ (List.get_mem rows i))).2.2.1
    rw [Nat.cast_mul,Nat.cast_mul,he _ (List.get_mem _ _),Int.toNat_of_nonneg (by omega),
      weightedS7,measured7]
    ring

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackDigits
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 2400
set_option maxHeartbeats 200000
set_option exponentiation.threshold 3200


def decode7 (d : ℕ) :=
  let v := cell7 d 0
  let h := receiverNode v
  (h,decide (0 < denRead7 v ∧ h ≤ hlimit))

def check7 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0,_,_,_ => (0,0,false)
  | b+1,k,n,d =>
    if n == 1 then
      let g := decode7 d
      (receiverSymbol 1 g.1,receiverSymbol k g.1,g.2)
    else
      let l := n >>> 1
      let a := check7 b k l (take7 d l)
      let z := check7 b (k+l) (n-l) (drop7 d l)
      (z.1 + slide7 a.1 (n-l),z.2.1 + slide7 a.2.1 (n-l),a.2.2 && z.2.2)

def scanD7 (d : ℕ) := take7 (drop7 d 2004) 16201
def receiverCheck7 (d : ℕ) := check7 16 0 16201 (scanD7 d)

theorem read7_eq (x i : ℕ) : read7 x i = x / R7^i % R7 := by
  rw [read7,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem drop7_eq (x n : ℕ) : drop7 x n = x / R7^n := by
  change x >>> (slot*n) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem take7_eq (x n : ℕ) : take7 x n = x % R7^n := by
  change x % slide7 1 n = _
  rw [slide7_eq,one_mul]

theorem read7_drop (x n i : ℕ) : read7 (drop7 x n) i = read7 x (n+i) := by
  rw [read7_eq,drop7_eq,Nat.div_div_eq_div_mul,read7_eq,pow_add]

theorem read7_take (x n i : ℕ) (hi : i < n) : read7 (take7 x n) i = read7 x i := by
  rw [read7_eq,take7_eq,read7_eq]
  have he : R7^n = R7^i*R7^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  rw [he,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (show n-i ≠ 0 by omega))

end Wits.Gaussian.V14.Phase

end
end
