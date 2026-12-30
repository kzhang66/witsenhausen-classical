/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import WitsBenchmark.V14Names
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Real.Basic

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


/- Source module: W19Digits -/
@[expose] public section

/-! Integers that hold a list of signed digits in base 2^K. The sum of absolute values and the
truncation of all digits are obtained from a few operations on the whole integer. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Natural digits in base `2^K`. -/
def encN (K L : ℕ) (u : ℕ → ℕ) : ℕ := ∑ s ∈ range L, u s * (2^K)^s
/-- Signed digits in base `2^K`. -/
def enc (K L : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ range L, f s * (2^K:ℤ)^s

theorem encN_succ (K L : ℕ) (u : ℕ → ℕ) :
    encN K (L+1) u = u 0 + 2^K * encN K L (fun s => u (s+1)) := by
  unfold encN
  rw [sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [pow_succ]
  ring

theorem encN_congr {K L : ℕ} {u v : ℕ → ℕ} (h : ∀ s < L, u s = v s) : encN K L u = encN K L v :=
  sum_congr rfl fun s hs => by rw [h s (mem_range.mp hs)]

theorem and_step {K a b : ℕ} (A C : ℕ) (ha : a < 2^K) (hb : b < 2^K) :
    (a + 2^K*A) &&& (b + 2^K*C) = (a &&& b) + 2^K*(A &&& C) := by
  have hp : 0 < 2^K := by positivity
  have hm : ((a + 2^K*A) &&& (b + 2^K*C)) % 2^K = a &&& b := by
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have hd : ((a + 2^K*A) &&& (b + 2^K*C)) / 2^K = A &&& C := by
    rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]
  have h := Nat.mod_add_div ((a + 2^K*A) &&& (b + 2^K*C)) (2^K)
  rw [hm,hd] at h
  exact h.symm

theorem encN_and {K : ℕ} (L : ℕ) (u v : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K) (hv : ∀ s < L, v s < 2^K) :
    encN K L u &&& encN K L v = encN K L (fun s => u s &&& v s) := by
  induction L generalizing u v with
  | zero => simp [encN]
  | succ L ih =>
    rw [encN_succ,encN_succ,encN_succ,and_step _ _ (hu 0 (Nat.succ_pos _)) (hv 0 (Nat.succ_pos _)),
      ih _ _ (fun s hs => hu (s+1) (Nat.succ_lt_succ hs)) (fun s hs => hv (s+1) (Nat.succ_lt_succ hs))]

def ones (K L : ℕ) : ℕ := encN K L (fun _ => 1)

theorem ones_mul (K L c : ℕ) : ones K L * c = encN K L (fun _ => c) := by
  unfold ones encN
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- Shift all digits right by `q` at once. -/
theorem shift_mask {K q : ℕ} (hq : q ≤ K) (L : ℕ) (u : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K) :
    (encN K L u >>> q) &&& (ones K L * (2^(K-q)-1)) = encN K L (fun s => u s / 2^q) := by
  rw [ones_mul]
  induction L generalizing u with
  | zero => simp [encN]
  | succ L ih =>
    have hp : 0 < 2^q := by positivity
    have hs : (2:ℕ)^K = 2^q * 2^(K-q) := by rw [←pow_add,Nat.add_sub_cancel' hq]
    have hr : 0 < 2^(K-q) := by positivity
    have h0 := hu 0 (Nat.succ_pos _)
    rw [encN_succ,encN_succ,encN_succ,Nat.shiftRight_eq_div_pow]
    set A := encN K L (fun s => u (s+1)) with hA
    have hd : u 0 / 2^q < 2^(K-q) := by
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm,←hs]
      exact h0
    have he : (u 0 + 2^K*A) / 2^q = (u 0/2^q + 2^(K-q)*(A % 2^q)) + 2^K*(A/2^q) := by
      rw [hs,mul_assoc,Nat.add_mul_div_left _ _ hp,←Nat.mod_add_div (A) (2^q)]
      rw [Nat.mod_add_div]
      nth_rewrite 1 [←Nat.mod_add_div A (2^q)]
      ring
    have hl : u 0/2^q + 2^(K-q)*(A % 2^q) < 2^K := by
      have h₁ : A % 2^q + 1 ≤ 2^q := Nat.mod_lt _ hp
      have h₂ := Nat.mul_le_mul_left (2^(K-q)) h₁
      rw [hs]
      nlinarith only [h₂,hd]
    have hc : 2^(K-q)-1 < 2^K := lt_of_lt_of_le (Nat.sub_lt hr one_pos)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    rw [he,and_step _ _ hl hc,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
    congr 2
    have hh := ih (fun s => u (s+1)) (fun s hs => hu (s+1) (Nat.succ_lt_succ hs))
    rwa [Nat.shiftRight_eq_div_pow] at hh

theorem digit_sum {K : ℕ} (L : ℕ) (p : ℕ → ℕ) :
    encN K L p % (2^K-1) = (∑ s ∈ range L, p s) % (2^K-1) := by
  have hp : 1 ≤ 2^K := Nat.one_le_two_pow
  induction L generalizing p with
  | zero => simp [encN]
  | succ L ih =>
    rw [encN_succ,sum_range_succ',add_comm (∑ s ∈ range L, p (s+1))]
    have he : p 0 + 2^K * encN K L (fun s => p (s+1)) =
        (p 0 + encN K L (fun s => p (s+1))) + (2^K-1) * encN K L (fun s => p (s+1)) := by
      nth_rewrite 1 [←Nat.sub_add_cancel hp]
      ring
    rw [he,Nat.add_mul_mod_self_left,Nat.add_mod,ih,←Nat.add_mod]

/-- The constants of a packed format with digits below `2^k` in absolute value. -/
structure Fmt where
  k : ℕ
  one : ℕ
  off : ℕ
  low : ℕ
  top : ℕ

/-- The stored constants agree with the format. -/
structure Fmt.Fits (f : Fmt) (L : ℕ) : Prop where
  one : f.one = ones (f.k+1) L
  off : f.off = f.one * 2^f.k
  low : f.low = 2^f.k-1
  top : f.top = 2^(f.k+1)-1

def Fmt.raise (f : Fmt) (N : ℤ) : ℕ := (N + f.off).toNat
def Fmt.pos (f : Fmt) (U : ℕ) : ℕ := U &&& (((U >>> f.k) &&& f.one) * f.low)
/-- Sum of the absolute values of all digits. -/
def Fmt.size (f : Fmt) (N : ℤ) : ℕ :=
  let p := f.pos (f.raise N)
  p % f.top + ((p:ℤ)-N).toNat % f.top
/-- Round every digit down after division by `2^q`. -/
def Fmt.cut (f : Fmt) (q : ℕ) (N : ℤ) : ℤ :=
  (((f.raise N >>> q) &&& (f.one * (2^(f.k+1-q)-1)) : ℕ):ℤ) - (f.one * 2^(f.k-q) : ℕ)

variable {f : Fmt} {L : ℕ} {δ : ℕ → ℤ} {N : ℤ}

theorem enc_cast (K L : ℕ) (u : ℕ → ℕ) : ((encN K L u:ℕ):ℤ) = enc K L (fun s => (u s:ℤ)) := by
  unfold encN enc
  push_cast
  rfl

theorem enc_sub (K L : ℕ) (g h : ℕ → ℤ) : enc K L g - enc K L h = enc K L (fun s => g s-h s) := by
  unfold enc
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem enc_add (K L : ℕ) (g h : ℕ → ℤ) : enc K L g + enc K L h = enc K L (fun s => g s+h s) := by
  unfold enc
  rw [←sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem enc_congr {K L : ℕ} {g h : ℕ → ℤ} (e : ∀ s < L, g s = h s) : enc K L g = enc K L h :=
  sum_congr rfl fun s hs => by rw [e s (mem_range.mp hs)]

theorem Fmt.Fits.offset (h : f.Fits L) : (f.off:ℤ) = enc (f.k+1) L (fun _ => 2^f.k) := by
  rw [h.off,h.one,ones_mul,enc_cast]
  exact enc_congr fun _ _ => by push_cast; rfl

theorem Fmt.Fits.raised (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k) :
    f.raise N = encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat) := by
  have hh : N + f.off = ((encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat) : ℕ):ℤ) := by
    rw [hN,h.offset,enc_add,enc_cast]
    refine enc_congr fun s hs => ?_
    have := (abs_lt.mp (hd s hs)).1
    rw [Int.toNat_of_nonneg (by linarith)]
  rw [Fmt.raise,hh,Int.toNat_natCast]

theorem raised_lt {k : ℕ} {d : ℤ} (hd : |d| < 2^k) : (d + 2^k).toNat < 2^(k+1) := by
  have h := abs_lt.mp hd
  have hz : ((d + 2^k).toNat:ℤ) < ((2^(k+1):ℕ):ℤ) := by
    rw [Int.toNat_of_nonneg (by linarith)]
    push_cast
    rw [pow_succ]
    linarith
  exact_mod_cast hz

theorem positive_digit {k : ℕ} {d : ℤ} (hd : |d| < 2^k) :
    (((d + 2^k).toNat &&& ((d + 2^k).toNat / 2^k * (2^k-1)) : ℕ):ℤ) = max d 0 := by
  have h := abs_lt.mp hd
  have hp : 0 < 2^k := by positivity
  rcases le_or_gt 0 d with h0 | h0
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < 2^k := by exact_mod_cast h.2
    have he : ((m:ℤ) + 2^k).toNat = m + 2^k*1 := by
      have : ((m:ℤ) + 2^k) = ((m + 2^k*1:ℕ):ℤ) := by push_cast; ring
      rw [this,Int.toNat_natCast]
    rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hm,zero_add,one_mul,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,max_eq_left h0]
  have hl : (d + 2^k).toNat < 2^k := by
    have hz : ((d + 2^k).toNat:ℤ) < ((2^k:ℕ):ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      linarith
    exact_mod_cast hz
  rw [Nat.div_eq_of_lt hl,zero_mul,Nat.and_zero,max_eq_right h0.le]
  rfl

theorem Fmt.Fits.positive (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k) :
    f.pos (f.raise N) = encN (f.k+1) L (fun s => (max (δ s) 0).toNat) := by
  have hu : ∀ s < L, (δ s + 2^f.k).toNat < 2^(f.k+1) := fun s hs => raised_lt (hd s hs)
  have hk : 2^(f.k+1-f.k)-1 = 1 := by rw [Nat.add_sub_cancel_left]; rfl
  have hm := shift_mask (Nat.le_succ f.k) L (fun s => (δ s + 2^f.k).toNat) hu
  rw [hk,mul_one] at hm
  have hv : ∀ s < L, (δ s + 2^f.k).toNat / 2^f.k * (2^f.k-1) < 2^(f.k+1) := by
    intro s hs
    have h₁ : (δ s + 2^f.k).toNat / 2^f.k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_succ']
      exact hu s hs
    have h₂ : 2^f.k-1 < 2^f.k := Nat.sub_lt (by positivity) one_pos
    calc
      _ ≤ 1*(2^f.k-1) := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp h₁)
      _ < 2^(f.k+1) := by rw [one_mul,pow_succ]; omega
  have hw : encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat / 2^f.k) * (2^f.k-1) =
      encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat / 2^f.k * (2^f.k-1)) := by
    unfold encN
    rw [sum_mul]
    exact sum_congr rfl fun s _ => by ring
  rw [Fmt.pos,h.raised hN hd,h.one,h.low,hm,hw,encN_and L _ _ hu hv]
  refine encN_congr fun s hs => ?_
  have hh := positive_digit (hd s hs)
  exact Int.natCast_inj.mp (by rw [hh,Int.toNat_of_nonneg (le_max_right _ _)])

theorem Fmt.Fits.size_eq (h : f.Fits L) (hN : N = enc (f.k+1) L δ) {w : ℕ}
    (hw : ∑ s ∈ range L, |δ s| ≤ (w:ℤ)) (hs : w < 2^f.k) :
    (f.size N:ℤ) = ∑ s ∈ range L, |δ s| := by
  have hd : ∀ s < L, |δ s| < 2^f.k := by
    intro s hs'
    have h₁ : |δ s| ≤ ∑ s ∈ range L, |δ s| :=
      single_le_sum (f:=fun s => |δ s|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs')
    have h₂ : (w:ℤ) < 2^f.k := by exact_mod_cast hs
    linarith
  have hq := h.positive hN hd
  have hn : ((f.pos (f.raise N):ℕ):ℤ) - N =
      ((encN (f.k+1) L (fun s => (max (-δ s) 0).toNat):ℕ):ℤ) := by
    rw [hq,hN,enc_cast,enc_cast,enc_sub]
    refine enc_congr fun s _ => ?_
    rw [Int.toNat_of_nonneg (le_max_right _ _),Int.toNat_of_nonneg (le_max_right _ _)]
    rcases le_total 0 (δ s) with h0 | h0
    · rw [max_eq_left h0,max_eq_right (by linarith),sub_self]
    rw [max_eq_right h0,max_eq_left (by linarith),zero_sub]
  have ht : f.top = 2^(f.k+1)-1 := h.top
  have hb : 2^f.k ≤ 2^(f.k+1)-1 := by
    have : 1 ≤ 2^f.k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hz : ∀ g : ℕ → ℤ, (∀ s, g s ≤ |δ s|) → (∀ s, 0 ≤ g s) →
      ∑ s ∈ range L, (g s).toNat < 2^(f.k+1)-1 := by
    intro g hg h0
    refine lt_of_lt_of_le ?_ hb
    refine lt_of_le_of_lt ?_ hs
    have : ((∑ s ∈ range L, (g s).toNat : ℕ):ℤ) ≤ (w:ℤ) := by
      push_cast
      refine le_trans (sum_le_sum fun s _ => ?_) hw
      rw [Int.toNat_of_nonneg (h0 s)]
      exact hg s
    exact_mod_cast this
  have h₁ := hz (fun s => max (δ s) 0) (fun s => max_le (le_abs_self _) (abs_nonneg _))
    (fun s => le_max_right _ _)
  have h₂ := hz (fun s => max (-δ s) 0) (fun s => max_le (neg_le_abs _) (abs_nonneg _))
    (fun s => le_max_right _ _)
  rw [Fmt.size]
  rw [hn,Int.toNat_natCast,hq,ht,digit_sum,digit_sum,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]
  push_cast
  rw [←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases le_total 0 (δ s) with h0 | h0
  · rw [abs_of_nonneg h0,max_eq_left h0,max_eq_right (by linarith : -δ s ≤ 0),
      Int.toNat_of_nonneg h0]
    simp
  rw [abs_of_nonpos h0,max_eq_right h0,max_eq_left (by linarith : 0 ≤ -δ s),
    Int.toNat_of_nonneg (by linarith : 0 ≤ -δ s)]
  simp

theorem Fmt.Fits.cut_eq (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k)
    {q : ℕ} (hq : q ≤ f.k) : f.cut q N = enc (f.k+1) L (fun s => δ s / 2^q) := by
  have hu : ∀ s < L, (δ s + 2^f.k).toNat < 2^(f.k+1) := fun s hs => raised_lt (hd s hs)
  have hm := shift_mask (hq.trans (Nat.le_succ f.k)) L (fun s => (δ s + 2^f.k).toNat) hu
  rw [Fmt.cut,h.raised hN hd,h.one,hm,ones_mul,enc_cast,enc_cast,enc_sub]
  refine enc_congr fun s hs => ?_
  have h₀ := (abs_lt.mp (hd s hs)).1
  have he : (2:ℤ)^f.k = 2^(f.k-q) * 2^q := by rw [←pow_add,Nat.sub_add_cancel hq]
  push_cast
  rw [Int.toNat_of_nonneg (by linarith : 0 ≤ δ s + 2^f.k)]
  rw [he,Int.add_mul_ediv_right _ _ (by positivity),add_sub_cancel_right]

end W19
end

/- Source module: W19Pack -/
@[expose] public section

/-! Second-order polynomials on a cube with a remainder, stored in three integers.
`Mem` says that a real number is given by the polynomial at one fixed cube point. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Values of the slots: `μ` for linear slots, `ν` for quadratic ones. -/
structure Marks (L : ℕ) where
  μ : ℕ → ℝ
  ν : ℕ → ℝ
  on : ℕ → Prop
  μ_le : ∀ s, |μ s| ≤ 1
  ν_le : ∀ s, |ν s| ≤ 1
  room : ∀ s t, on s → on t → s + t < L
  mul : ∀ s t, on s → on t → ν (s+t) = μ s * μ t

def pair (L : ℕ) (y : ℕ → ℝ) (f : ℕ → ℤ) : ℝ := ∑ s ∈ range L, (f s:ℝ) * y s
def norm1 (L : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ range L, |f s|

section sums
variable {L : ℕ} {y : ℕ → ℝ} {f g : ℕ → ℤ}

theorem norm1_nonneg (L : ℕ) (f : ℕ → ℤ) : 0 ≤ norm1 L f := sum_nonneg fun _ _ => abs_nonneg _

theorem pair_le (h : ∀ s, |y s| ≤ 1) : |pair L y f| ≤ (norm1 L f:ℝ) := by
  unfold pair norm1
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h s)

theorem pair_add : pair L y (fun s => f s+g s) = pair L y f + pair L y g := by
  unfold pair
  rw [←sum_add_distrib]
  exact sum_congr rfl fun s _ => by push_cast; ring

theorem pair_smul (k : ℤ) : pair L y (fun s => k*f s) = k * pair L y f := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by push_cast; ring

theorem norm1_add : norm1 L (fun s => f s+g s) ≤ norm1 L f + norm1 L g := by
  unfold norm1
  rw [←sum_add_distrib]
  exact sum_le_sum fun s _ => abs_add_le _ _

theorem norm1_smul (k : ℤ) : norm1 L (fun s => k*f s) = |k| * norm1 L f := by
  unfold norm1
  rw [mul_sum]
  exact sum_congr rfl fun s _ => abs_mul _ _

theorem enc_smul (K L : ℕ) (k : ℤ) (f : ℕ → ℤ) : enc K L (fun s => k*f s) = k * enc K L f := by
  unfold enc
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- Digits of a product. -/
def conv (L : ℕ) (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then f i * g j else 0

theorem conv_sum {R : Type*} [CommRing R] (w : ℕ → R)
    (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i+j < L) :
    ∑ k ∈ range L, ((conv L f g k:ℤ):R) * w k =
      ∑ i ∈ range L, ∑ j ∈ range L, ((f i:ℤ):R) * ((g j:ℤ):R) * w (i+j) := by
  have h₁ : ∀ k, ((conv L f g k:ℤ):R) * w k =
      ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j) else 0 := by
    intro k
    unfold conv
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hk
    · rw [hk]
    · rw [zero_mul]
  rw [sum_congr rfl fun k _ => h₁ k,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  by_cases hi : f i = 0
  · rw [hi,Int.cast_zero,zero_mul,zero_mul]
  by_cases hj : g j = 0
  · rw [hj,Int.cast_zero,mul_zero,zero_mul]
  exact absurd (mem_range.mpr (h i j hi hj)) hk

theorem conv_norm : norm1 L (conv L f g) ≤ norm1 L f * norm1 L g := by
  have h₁ : ∀ k, |conv L f g k| ≤
      ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then |f i| *|g j| else 0 := by
    intro k
    unfold conv
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    split_ifs
    · rw [abs_mul]
    · rw [abs_zero]
  unfold norm1
  refine (sum_le_sum fun k _ => h₁ k).trans ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity
end sums

/-- Constants of a packed format: `k` digit bits, `L` slots, `s` fraction bits. -/
structure Shape where
  F : Fmt
  L : ℕ
  s : ℕ
  lim : ℕ
  pad : ℕ
  unit : ℕ

structure Shape.Fits (S : Shape) : Prop where
  fmt : S.F.Fits S.L
  lim : S.lim = 2^S.F.k
  pad : S.pad = 2*S.L+2
  unit : S.unit = 2^S.s
  room : S.s ≤ S.F.k
  wide : 112 ≤ S.F.k

/-- A polynomial `a + b + c` with norms `w` of `b`, `z` of `c`, and remainder `r`. -/
structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  w : ℕ
  z : ℕ
  r : ℕ

namespace Q
def mag (P : Q) : ℕ := P.a.natAbs + (P.w + P.z) + P.r
def dev (P : Q) : ℕ := P.w + P.z + P.r
def const (a : ℤ) (r : ℕ) : Q := ⟨a,0,0,0,0,r⟩
def add (P R : Q) : Q := ⟨P.a+R.a,P.b+R.b,P.c+R.c,P.w+R.w,P.z+R.z,P.r+R.r⟩
def neg (P : Q) : Q := ⟨-P.a,-P.b,-P.c,P.w,P.z,P.r⟩
def sub (P R : Q) : Q := ⟨P.a-R.a,P.b-R.b,P.c-R.c,P.w+R.w,P.z+R.z,P.r+R.r⟩
def times (k : ℤ) (P : Q) : Q :=
  ⟨k*P.a,k*P.b,k*P.c,k.natAbs*P.w,k.natAbs*P.z,k.natAbs*P.r⟩
def raw (P R : Q) : Q :=
  let A := P.a.natAbs
  let B := R.a.natAbs
  ⟨P.a*R.a, P.a*R.b+R.a*P.b, P.a*R.c+R.a*P.c+P.b*R.b,
    A*R.w+B*P.w, A*R.z+B*P.z+P.w*R.w,
    P.r*R.mag + (A+(P.w+P.z))*R.r + P.w*R.z + P.z*(R.w+R.z)⟩
def straight (P : Q) : Q := ⟨P.a,P.b,0,P.w,0,0⟩
def pad (P : Q) (e : ℕ) : Q := ⟨P.a,P.b,P.c,P.w,P.z,P.r+e⟩
end Q

/-- Divide by `2^q`, round all digits, and recount the norms. -/
def Shape.down (S : Shape) (q : ℕ) (P : Q) : Q :=
  bif Nat.blt P.w S.lim && Nat.blt P.z S.lim then
    let b := S.F.cut q P.b
    let c := S.F.cut q P.c
    ⟨Int.shiftRight P.a q,b,c,S.F.size b,S.F.size c,P.r >>> q + S.pad⟩
  else ⟨0,0,0,0,0,P.mag >>> q + 1⟩
/-- Recount the norms. -/
def Shape.tidy (S : Shape) (P : Q) : Q :=
  bif Nat.blt P.w S.lim && Nat.blt P.z S.lim then
    ⟨P.a,P.b,P.c,S.F.size P.b,S.F.size P.c,P.r⟩
  else P
def Shape.mul (S : Shape) (P R : Q) : Q := S.down S.s (P.raw R)

/-- Membership at scale `2^e`. -/
structure Mem (S : Shape) (M : Marks S.L) (e : ℕ) (x : ℝ) (P : Q) : Prop where
  ex : ∃ f g : ℕ → ℤ, (∀ t, f t ≠ 0 → M.on t) ∧
    P.b = enc (S.F.k+1) S.L f ∧ P.c = enc (S.F.k+1) S.L g ∧
    norm1 S.L f ≤ P.w ∧ norm1 S.L g ≤ P.z ∧
    |x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)| ≤ P.r

section ops
variable {S : Shape} {M : Marks S.L} {e e' : ℕ} {x y : ℝ} {P R : Q}

theorem enc_zero (K L : ℕ) : enc K L (fun _ => 0) = 0 := by simp [enc]

theorem Mem.const (S : Shape) (M : Marks S.L) (e : ℕ) {x : ℝ} {a : ℤ} {r : ℕ}
    (h : |x*2^e-a| ≤ r) : Mem S M e x (Q.const a r) := by
  refine ⟨fun _ => 0,fun _ => 0,fun t ht => absurd rfl ht,(enc_zero _ _).symm,(enc_zero _ _).symm,
    by simp [norm1,Q.const],by simp [norm1,Q.const],?_⟩
  simpa [pair,Q.const] using h

/-- A bound alone is a membership. -/
theorem Mem.bound (S : Shape) (M : Marks S.L) (e : ℕ) {x : ℝ} {r : ℕ} (h : |x*2^e| ≤ r) :
    Mem S M e x ⟨0,0,0,0,0,r⟩ := Mem.const S M e (by simpa using h)

theorem natAbs_real (k : ℤ) : ((k.natAbs:ℕ):ℝ) = |(k:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]
theorem natAbs_int (k : ℤ) : ((k.natAbs:ℕ):ℤ) = |k| := Int.natCast_natAbs k

theorem Mem.mag (h : Mem S M e x P) : |x*2^e| ≤ P.mag := by
  obtain ⟨f,g,-,-,-,hf,hg,hx⟩ := h.ex
  have h₁ := pair_le (L:=S.L) (f:=f) M.μ_le
  have h₂ := pair_le (L:=S.L) (f:=g) M.ν_le
  have h₃ : (norm1 S.L f:ℝ) ≤ P.w := by exact_mod_cast hf
  have h₄ : (norm1 S.L g:ℝ) ≤ P.z := by exact_mod_cast hg
  have h₅ : ((P.mag:ℕ):ℝ) = |(P.a:ℝ)| + (P.w+P.z) + P.r := by
    unfold Q.mag
    push_cast [natAbs_real]
    rfl
  rw [h₅]
  have h₆ : x*2^e = P.a + pair S.L M.μ f + pair S.L M.ν g +
    (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
  rw [h₆]
  refine (abs_add_le _ _).trans ?_
  have h₇ := (abs_add_le ((P.a:ℝ) + pair S.L M.μ f) (pair S.L M.ν g))
  have h₈ := (abs_add_le (P.a:ℝ) (pair S.L M.μ f))
  linarith

/-- Distance to the constant term. -/
theorem Mem.dev (h : Mem S M e x P) : |x*2^e - P.a| ≤ P.dev := by
  obtain ⟨f,g,-,-,-,hf,hg,hx⟩ := h.ex
  have h₁ := pair_le (L:=S.L) (f:=f) M.μ_le
  have h₂ := pair_le (L:=S.L) (f:=g) M.ν_le
  have h₃ : (norm1 S.L f:ℝ) ≤ P.w := by exact_mod_cast hf
  have h₄ : (norm1 S.L g:ℝ) ≤ P.z := by exact_mod_cast hg
  have h₆ : x*2^e - P.a = pair S.L M.μ f + pair S.L M.ν g +
    (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
  rw [h₆]
  refine (abs_add_le _ _).trans ?_
  have h₇ := abs_add_le (pair S.L M.μ f) (pair S.L M.ν g)
  unfold Q.dev
  push_cast
  linarith

theorem Mem.weaken (h : Mem S M e x P) {n : ℕ} (hy : |y*2^e-x*2^e| ≤ n) :
    Mem S M e y (P.pad n) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  unfold Q.pad
  push_cast
  have := abs_sub_le (y*2^e) (x*2^e) (P.a + pair S.L M.μ f + pair S.L M.ν g)
  linarith

theorem Mem.add (h : Mem S M e x P) (h' : Mem S M e y R) : Mem S M e (x+y) (P.add R) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨f',g',k₀,k₁,k₂,k₃,k₄,k₅⟩ := h'.ex
  refine ⟨fun s => f s+f' s,fun s => g s+g' s,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases hf : f t = 0
    · exact k₀ t (by simpa [hf] using ht)
    · exact h₀ t hf
  · rw [←enc_add,←h₁,←k₁]; rfl
  · rw [←enc_add,←h₂,←k₂]; rfl
  · refine norm1_add.trans ?_
    unfold Q.add; push_cast; exact add_le_add h₃ k₃
  · refine norm1_add.trans ?_
    unfold Q.add; push_cast; exact add_le_add h₄ k₄
  · rw [pair_add,pair_add]
    unfold Q.add
    push_cast
    have he : (x+y)*2^e - ((P.a:ℝ)+R.a + (pair S.L M.μ f+pair S.L M.μ f') +
        (pair S.L M.ν g+pair S.L M.ν g')) =
        (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) +
        (y*2^e - (R.a + pair S.L M.μ f' + pair S.L M.ν g')) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h₅ k₅)

theorem Mem.times (h : Mem S M e x P) (k : ℤ) : Mem S M e (k*x) (P.times k) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨fun s => k*f s,fun s => k*g s,?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => h₀ t (right_ne_zero_of_mul ht)
  · rw [enc_smul,←h₁]; rfl
  · rw [enc_smul,←h₂]; rfl
  · rw [norm1_smul]
    unfold Q.times; push_cast [natAbs_int]; exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  · rw [norm1_smul]
    unfold Q.times; push_cast [natAbs_int]; exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  · rw [pair_smul,pair_smul]
    unfold Q.times
    push_cast [natAbs_real]
    have he : (k:ℝ)*x*2^e - ((k:ℝ)*P.a + k*pair S.L M.μ f + k*pair S.L M.ν g) =
        k*(x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)

theorem Mem.neg (h : Mem S M e x P) : Mem S M e (-x) P.neg := by
  have hh := h.times (-1)
  have h₁ : P.times (-1) = P.neg := by simp [Q.times,Q.neg]
  have h₂ : ((-1:ℤ):ℝ)*x = -x := by push_cast; ring
  rwa [h₁,h₂] at hh

theorem Mem.sub (h : Mem S M e x P) (h' : Mem S M e y R) : Mem S M e (x-y) (P.sub R) := by
  have hh := h.add h'.neg
  have h₁ : P.add R.neg = P.sub R := by simp [Q.add,Q.neg,Q.sub,sub_eq_add_neg]
  rwa [h₁,←sub_eq_add_neg] at hh

/-- The polynomial without its quadratic part is an exact value of its own. -/
theorem Mem.straight (h : Mem S M e x P) : ∃ y, Mem S M e y P.straight := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨(P.a + pair S.L M.μ f)/2^e,f,fun _ => 0,h₀,h₁,(enc_zero _ _).symm,h₃,
    by simp [norm1,Q.straight],?_⟩
  have he : ((2:ℝ)^e) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ he]
  simp [Q.straight,pair]

theorem Mem.mulRaw (h : Mem S M e x P) (h' : Mem S M e' y R) :
    Mem S M (e+e') (x*y) (P.raw R) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨f',g',k₀,k₁,k₂,k₃,k₄,k₅⟩ := h'.ex
  have hroom : ∀ i j, f i ≠ 0 → f' j ≠ 0 → i+j < S.L := fun i j hi hj =>
    M.room i j (h₀ i hi) (k₀ j hj)
  have hc : enc (S.F.k+1) S.L (conv S.L f f') = P.b*R.b := by
    have hh := conv_sum (R:=ℤ) (fun k => (2^(S.F.k+1):ℤ)^k) hroom
    simp only [Int.cast_id] at hh
    rw [enc,hh,h₁,k₁,enc,enc,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hv : pair S.L M.ν (conv S.L f f') = pair S.L M.μ f * pair S.L M.μ f' := by
    have hh := conv_sum (R:=ℝ) M.ν hroom
    rw [pair,hh,pair,pair,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : f' j = 0
    · simp [hj]
    rw [M.mul i j (h₀ i hi) (k₀ j hj)]
    ring
  refine ⟨fun s => P.a*f' s+R.a*f s,fun s => P.a*g' s+R.a*g s+conv S.L f f' s,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases hf : f t = 0
    · refine k₀ t fun hf' => ht ?_
      simp [hf,hf']
    · exact h₀ t hf
  · rw [←enc_add,enc_smul,enc_smul,←h₁,←k₁]; rfl
  · rw [←enc_add,hc,←enc_add,enc_smul,enc_smul,←h₂,←k₂]; rfl
  · refine norm1_add.trans ?_
    rw [norm1_smul,norm1_smul]
    unfold Q.raw; push_cast [natAbs_int]
    exact add_le_add (mul_le_mul_of_nonneg_left k₃ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))
  · refine norm1_add.trans ?_
    refine (add_le_add norm1_add conv_norm).trans ?_
    rw [norm1_smul,norm1_smul]
    unfold Q.raw; push_cast [natAbs_int]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left k₄ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)))
      (mul_le_mul h₃ k₃ (norm1_nonneg _ _) (Int.natCast_nonneg _))
  · rw [pair_add,pair_add,pair_add,pair_smul,pair_smul,pair_smul,pair_smul,hv]
    set u := pair S.L M.μ f with hu
    set v := pair S.L M.ν g with hv'
    set u' := pair S.L M.μ f' with hu'
    set v' := pair S.L M.ν g' with hv''
    have a₁ : |u| ≤ P.w := (pair_le M.μ_le).trans (by exact_mod_cast h₃)
    have a₂ : |v| ≤ P.z := (pair_le M.ν_le).trans (by exact_mod_cast h₄)
    have a₃ : |u'| ≤ R.w := (pair_le M.μ_le).trans (by exact_mod_cast k₃)
    have a₄ : |v'| ≤ R.z := (pair_le M.ν_le).trans (by exact_mod_cast k₄)
    have hy : |y*2^e'| ≤ R.mag := h'.mag
    have hx : |(P.a:ℝ)+u+v| ≤ |(P.a:ℝ)| + (P.w+P.z) := by
      have b₁ := abs_add_le ((P.a:ℝ)+u) v
      have b₂ := abs_add_le (P.a:ℝ) u
      linarith
    have he : x*y*2^(e+e') - (((P.a*R.a:ℤ):ℝ) + ((P.a:ℝ)*u'+R.a*u) +
        ((P.a:ℝ)*v'+R.a*v+u*u')) =
        (x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')) + u*v' + v*(u'+v') := by
      push_cast
      rw [pow_add]
      ring
    change |x*y*2^(e+e') - (((P.a*R.a:ℤ):ℝ) + ((P.a:ℝ)*u'+R.a*u) +
        ((P.a:ℝ)*v'+R.a*v+u*u'))| ≤ _
    rw [he]
    have c₁ : |(x*2^e-(P.a+u+v))*(y*2^e')| ≤ P.r*R.mag := by
      rw [abs_mul]
      exact mul_le_mul h₅ hy (abs_nonneg _) (Nat.cast_nonneg _)
    have c₂ : |((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v'))| ≤ (|(P.a:ℝ)| + (P.w+P.z))*R.r := by
      rw [abs_mul]
      exact mul_le_mul hx k₅ (abs_nonneg _) (by positivity)
    have c₃ : |u*v'| ≤ P.w*R.z := by
      rw [abs_mul]
      exact mul_le_mul a₁ a₄ (abs_nonneg _) (Nat.cast_nonneg _)
    have c₄ : |v*(u'+v')| ≤ P.z*(R.w+R.z) := by
      rw [abs_mul]
      exact mul_le_mul a₂ ((abs_add_le _ _).trans (add_le_add a₃ a₄)) (abs_nonneg _)
        (Nat.cast_nonneg _)
    have hr : (((P.raw R).r:ℕ):ℝ) = P.r*R.mag + (|(P.a:ℝ)| + (P.w+P.z))*R.r + P.w*R.z +
        P.z*(R.w+R.z) := by
      unfold Q.raw
      push_cast [natAbs_real]
      ring
    rw [hr]
    have d₁ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')) + u*v')
      (v*(u'+v'))
    have d₂ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v'))) (u*v')
    have d₃ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e')) (((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')))
    linarith

theorem shift_nat (r q : ℕ) : (r:ℝ)/2^q ≤ ((r >>> q:ℕ):ℝ) + 1 := by
  rw [Nat.shiftRight_eq_div_pow,div_le_iff₀ (by positivity)]
  have h := Nat.lt_div_mul_add (a:=r) (b:=2^q) (by positivity)
  have hh : (r:ℝ) < ((r/2^q:ℕ):ℝ)*2^q+2^q := by exact_mod_cast h
  linarith

theorem floor_err (d : ℤ) (q : ℕ) : |(d:ℝ)/2^q - ((d/2^q:ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℤ) < 2^q := by positivity
  have h₁ := Int.mul_ediv_add_emod d (2^q)
  have h₂ := Int.emod_nonneg d hp.ne'
  have h₃ := Int.emod_lt_of_pos d hp
  have hq : (0:ℝ) < 2^q := by positivity
  have he : (d:ℝ)/2^q - ((d/2^q:ℤ):ℝ) = ((d%2^q:ℤ):ℝ)/2^q := by
    rw [div_sub' hq.ne',div_left_inj' hq.ne']
    have : (d:ℝ) = 2^q*((d/2^q:ℤ):ℝ)+((d%2^q:ℤ):ℝ) := by exact_mod_cast h₁.symm
    linarith
  rw [he,abs_of_nonneg (div_nonneg (by exact_mod_cast h₂) hq.le),div_le_one hq]
  exact_mod_cast h₃.le

theorem pair_floor {L : ℕ} {y : ℕ → ℝ} (h : ∀ s, |y s| ≤ 1) (f : ℕ → ℤ) (q : ℕ) :
    |pair L y f/2^q - pair L y (fun s => f s/2^q)| ≤ L := by
  unfold pair
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun s _ => ?_).trans (by simp)
  have he : (f s:ℝ)*y s/2^q - ((f s/2^q:ℤ):ℝ)*y s = ((f s:ℝ)/2^q-((f s/2^q:ℤ):ℝ))*y s := by ring
  rw [he,abs_mul]
  exact mul_le_one₀ (floor_err _ _) (abs_nonneg _) (h s)

theorem size_rep (hS : S.Fits) {f : ℕ → ℤ} {N : ℤ} {w : ℕ} (hN : N = enc (S.F.k+1) S.L f)
    (hf : norm1 S.L f ≤ w) (hw : w < S.lim) : norm1 S.L f ≤ S.F.size N := by
  rw [hS.lim] at hw
  exact (hS.fmt.size_eq hN hf hw).ge

theorem Mem.tidy (hS : S.Fits) (h : Mem S M e x P) : Mem S M e x (S.tidy P) := by
  unfold Shape.tidy
  cases ht : (Nat.blt P.w S.lim && Nat.blt P.z S.lim)
  · exact h
  rw [Bool.and_eq_true] at ht
  have hw : P.w < S.lim := Nat.blt_eq.mp ht.1
  have hz : P.z < S.lim := Nat.blt_eq.mp ht.2
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  exact ⟨f,g,h₀,h₁,h₂,size_rep hS h₁ h₃ hw,size_rep hS h₂ h₄ hz,h₅⟩

theorem cut_rep (hS : S.Fits) {f : ℕ → ℤ} {N : ℤ} {w q : ℕ} (hN : N = enc (S.F.k+1) S.L f)
    (hf : norm1 S.L f ≤ w) (hw : w < S.lim) (hq : q ≤ S.F.k) :
    S.F.cut q N = enc (S.F.k+1) S.L (fun s => f s/2^q) ∧
    norm1 S.L (fun s => f s/2^q) ≤ S.F.size (S.F.cut q N) := by
  rw [hS.lim] at hw
  have hd : ∀ s < S.L, |f s| < 2^S.F.k := by
    intro s hs
    have h₁ : |f s| ≤ norm1 S.L f :=
      single_le_sum (f:=fun s => |f s|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs)
    have h₂ : (w:ℤ) < 2^S.F.k := by exact_mod_cast hw
    linarith
  have hc := hS.fmt.cut_eq hN hd hq
  refine ⟨hc,(hS.fmt.size_eq hc (w:=w) ?_ hw).ge⟩
  exact (sum_le_sum fun s _ => Int.abs_ediv_le_abs _ _).trans hf

theorem Mem.down (hS : S.Fits) {q : ℕ} (hq : q ≤ S.F.k) (h : Mem S M (e+q) x P) :
    Mem S M e x (S.down q P) := by
  have hp : (0:ℝ) < 2^q := by positivity
  have hx : x*2^e = x*2^(e+q)/2^q := by rw [pow_add]; field_simp
  unfold Shape.down
  cases ht : (Nat.blt P.w S.lim && Nat.blt P.z S.lim)
  · refine Mem.bound S M e ?_
    rw [hx,abs_div,abs_of_pos hp]
    exact ((div_le_div_iff_of_pos_right hp).mpr h.mag).trans
      ((shift_nat _ _).trans (by push_cast; exact le_rfl))
  rw [Bool.and_eq_true] at ht
  have hw : P.w < S.lim := Nat.blt_eq.mp ht.1
  have hz : P.z < S.lim := Nat.blt_eq.mp ht.2
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨c₁,c₂⟩ := cut_rep hS h₁ h₃ hw hq
  obtain ⟨d₁,d₂⟩ := cut_rep hS h₂ h₄ hz hq
  refine ⟨fun s => f s/2^q,fun s => g s/2^q,?_,c₁,d₁,c₂,d₂,?_⟩
  · intro t ht
    refine h₀ t fun hf => ht ?_
    simp [hf]
  change |x*2^e - (((Int.shiftRight P.a q:ℤ):ℝ) + pair S.L M.μ (fun s => f s/2^q) +
    pair S.L M.ν (fun s => g s/2^q))| ≤ ((P.r >>> q + S.pad:ℕ):ℝ)
  have hs : Int.shiftRight P.a q = P.a/2^q := by
    have := Int.shiftRight_eq_div_pow P.a q
    push_cast at this
    exact this
  rw [hs,hx,hS.pad]
  have e₁ := floor_err P.a q
  have e₂ := pair_floor (L:=S.L) M.μ_le f q
  have e₃ := pair_floor (L:=S.L) M.ν_le g q
  have e₄ : |x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q| ≤ P.r/2^q := by
    rw [←sub_div,abs_div,abs_of_pos hp]
    exact (div_le_div_iff_of_pos_right hp).mpr h₅
  have e₅ := shift_nat P.r q
  have he : x*2^(e+q)/2^q - (((P.a/2^q:ℤ):ℝ) + pair S.L M.μ (fun s => f s/2^q) +
      pair S.L M.ν (fun s => g s/2^q)) =
      (x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q) +
      ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) +
      (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q)) +
      (pair S.L M.ν g/2^q - pair S.L M.ν (fun s => g s/2^q)) := by ring
  rw [he]
  push_cast
  have a₁ := abs_add_three (x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q)
    ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q))
  have a₂ := abs_add_le ((x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q) +
    ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) + (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q)))
    (pair S.L M.ν g/2^q - pair S.L M.ν (fun s => g s/2^q))
  push_cast at e₁ a₁ a₂ ⊢
  linarith

theorem Mem.mul (hS : S.Fits) (h : Mem S M S.s x P) (h' : Mem S M S.s y R) :
    Mem S M S.s (x*y) (S.mul P R) := (h.mulRaw h').down hS hS.room

/-- Multiplication by `k/2^q`. -/
def Shape.scale (S : Shape) (k : ℤ) (q : ℕ) (P : Q) : Q := S.down q (P.times k)

theorem Mem.scale (hS : S.Fits) {q : ℕ} (hq : q ≤ S.F.k) (h : Mem S M e x P) (k : ℤ) :
    Mem S M e (x*(k/2^q)) (S.scale k q P) := by
  refine Mem.down hS hq ?_
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : x*((k:ℝ)/2^q)*2^(e+q) = k*x*2^e := by rw [pow_add]; field_simp
  rwa [he]

end ops
end W19
end

/- Source module: W19Real -/
@[expose] public section

/-! Real identities for one observation row. In a cell the signal is `U i + β i k`; all sums over
the nodes of a cell reduce to three moments of `ω i k * exp (R i * β i k)`. -/
namespace W19
open Finset
set_option autoImplicit false
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Data of one row: `R i = y - U i`, weights `ω` with the cell tilt removed, row factors `G`. -/
structure RowData (ι κ : Type*) where
  ω : ι → κ → ℝ
  β : ι → κ → ℝ
  R : ι → ℝ
  G : ι → ℝ

namespace RowData
variable (D : RowData ι κ)
def P (s : ℕ) (i : ι) : ℝ := ∑ k, D.ω i k * Real.exp (D.R i * D.β i k) * D.β i k^s
/-- Density of a node without the common factor. -/
def ρ (i : ι) (k : κ) : ℝ := D.G i * (D.ω i k * Real.exp (D.R i * D.β i k))
def den : ℝ := ∑ i, D.G i * D.P 0 i
def shift (w : ι) : ℝ := ∑ i, D.G i * ((D.R i - D.R w) * D.P 0 i - D.P 1 i)
def mean (w : ι) : ℝ := D.shift w / D.den
def col (h : ℝ) (i : ι) : ℝ :=
  D.G i * (D.P 0 i + (h-D.R i) * (D.R i*D.P 0 i - D.P 1 i) + (D.R i*D.P 1 i - D.P 2 i))

theorem sum_rho (i : ι) : ∑ k, D.ρ i k = D.G i * D.P 0 i := by
  unfold ρ P
  rw [←mul_sum]
  simp

theorem den_eq : ∑ i, ∑ k, D.ρ i k = D.den := sum_congr rfl fun i _ => D.sum_rho i

/-- The conditional mean of the noise, relative to any cell `w`. -/
theorem mean_eq (w : ι) (h : D.den ≠ 0) :
    (∑ i, ∑ k, D.ρ i k * (D.R i - D.β i k)) / D.den = D.R w + D.mean w := by
  have hs : ∑ i, ∑ k, D.ρ i k * (D.R i - D.β i k) = D.R w * D.den + D.shift w := by
    unfold shift den
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₀ : ∑ k, D.ρ i k * (D.R i - D.β i k) = D.G i * (D.R i * D.P 0 i - D.P 1 i) := by
      unfold ρ P
      rw [mul_sum,←sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h₀]
    ring
  rw [hs,add_div,mul_div_cancel_right₀ _ h]
  rfl

theorem col_eq (h : ℝ) (i : ι) :
    ∑ k, ((h-(D.R i-D.β i k))*(D.R i-D.β i k)+1) * D.ρ i k = D.col h i := by
  unfold col ρ P
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring
end RowData

/-! ### Taylor expansion of the moments -/

theorem taylor_abs (n : ℕ) (x : ℝ) :
    |∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤ Real.exp |x| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ m ∈ range n, |x^m/(m.factorial:ℝ)| = |x|^m/(m.factorial:ℝ) := fun m _ => by
    rw [abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < m.factorial)]
  rw [sum_congr rfl h]
  exact Real.sum_le_exp_of_nonneg (abs_nonneg x) n

/-- Remainder of the product of two exponential series. -/
theorem split_exp {a b A B : ℝ} (N : ℕ) (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    |Real.exp (a+b) - (1+b+b^2/2) * ∑ l ∈ range N, a^l/(l.factorial:ℝ)| ≤
      (A^N/(N.factorial:ℝ) + B^3/6) * (Real.exp A * Real.exp B) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  set s := ∑ l ∈ range N, a^l/(l.factorial:ℝ) with hs
  have h3 : (∑ m ∈ range 3, b^m/(m.factorial:ℝ)) = 1+b+b^2/2 := by
    norm_num [sum_range_succ,Nat.factorial]
  have h₁ : |Real.exp a - s| ≤ A^N/(N.factorial:ℝ) * Real.exp A :=
    (hT N a).trans (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha N)
      (by positivity)) (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by positivity))
  have h₂ : |Real.exp b - (1+b+b^2/2)| ≤ B^3/6 * Real.exp B := by
    have h := hT 3 b
    rw [h3] at h
    refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (by positivity))
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 3) (by norm_num)
  have h₄ : |1+b+b^2/2| ≤ Real.exp B := by
    rw [←h3]
    exact (taylor_abs 3 b).trans (Real.exp_le_exp.mpr hb)
  have h₅ : |Real.exp a| ≤ Real.exp A := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ha)
  have he : Real.exp (a+b) - (1+b+b^2/2)*s =
      Real.exp a * (Real.exp b - (1+b+b^2/2)) + (1+b+b^2/2) * (Real.exp a - s) := by
    rw [Real.exp_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have e₁ := mul_le_mul h₅ h₂ (abs_nonneg _) (Real.exp_pos _).le
  have e₂ := mul_le_mul h₄ h₁ (abs_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ _ := add_le_add e₁ e₂
    _ = _ := by ring

/-- One moment from the stored power sums `μ m = ∑ ω β^m`. -/
theorem moment_split {κ : Type*} [Fintype κ] (ω β : κ → ℝ) (hω : ∀ k, 0 ≤ ω k) {b : ℝ} (hβ : ∀ k, |β k| ≤ b)
    (r e : ℝ) (s N : ℕ)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    let μ : ℕ → ℝ := fun m => ∑ k, ω k * β k^m
    let S : ℕ → ℝ := fun m => ∑ l ∈ range N, r^l/(l.factorial:ℝ) * μ (l+m)
    |∑ k, ω k * Real.exp ((r+e)*β k) * β k^s - (S s + e*(S (s+1) + e/2*S (s+2)))| ≤
      b^s * μ 0 * (((|r| *b)^N/(N.factorial:ℝ) + (|e| *b)^3/6) *
        (Real.exp (|r| *b) * Real.exp (|e| *b))) := by
  intro μ S
  have hS : S s + e*(S (s+1) + e/2*S (s+2)) =
      ∑ k, ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s := by
    have h₀ : ∀ m, S m = ∑ k, ω k * (∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^m := by
      intro m
      simp only [S,μ,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [mul_pow,pow_add]
      ring
    rw [h₀,h₀,h₀,mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add,pow_add]
    ring
  rw [hS,←sum_sub_distrib]
  set E := ((|r| *b)^N/(N.factorial:ℝ) + (|e| *b)^3/6) * (Real.exp (|r| *b) * Real.exp (|e| *b))
  have hb : ∀ k : κ, 0 ≤ b := fun k => (abs_nonneg _).trans (hβ k)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k ∈ (univ : Finset κ), |ω k * Real.exp ((r+e)*β k) * β k^s -
      ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s| ≤
      ω k * (b^s*E) := by
    intro k _
    have h₁ := split_exp (a:=r*β k) (b:=e*β k) (A:=|r| *b) (B:=|e| *b) N
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hβ k) (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hβ k) (abs_nonneg _)) hT
    have h₂ : |β k^s| ≤ b^s := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ k) s
    have he : ω k * Real.exp ((r+e)*β k) * β k^s -
        ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s =
        ω k * (β k^s * (Real.exp (r*β k+e*β k) -
          (1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ))) := by
      rw [add_mul]
      ring
    rw [he,abs_mul,abs_of_nonneg (hω k),abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₂ h₁ (abs_nonneg _) (pow_nonneg (hb k) s)) (hω k)
  refine (sum_le_sum hk).trans (le_of_eq ?_)
  rw [←sum_mul]
  simp only [μ,pow_zero,mul_one]
  ring

/-! ### Observation side -/

/-- The site factor as a power series in the site offset. -/
def Λ (R e : ℝ) (m : ℕ) : ℝ :=
  (1+e*R)*(R^m/(m.factorial:ℝ)) +
    (if 1 ≤ m then (R-e)*(R^(m-1)/((m-1).factorial:ℝ)) else 0) -
    (if 2 ≤ m then R^(m-2)/((m-2).factorial:ℝ) else 0)

theorem tilt_site (R e β : ℝ) : (e+β)*(R-β)+1 = (1+e*R)+(R-e)*β-β^2 := by ring

theorem site_partial (R e β : ℝ) (n : ℕ) :
    ∑ m ∈ range (n+2), Λ R e m * β^m =
      (1+e*R) * ∑ m ∈ range (n+2), (R*β)^m/(m.factorial:ℝ) +
      (R-e)*β * ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ) -
      β^2 * ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ) := by
  have h₁ : ∑ m ∈ range (n+2), (if 1 ≤ m then (R-e)*(R^(m-1)/((m-1).factorial:ℝ)) else 0)*β^m =
      (R-e)*β * ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ) := by
    rw [sum_range_succ',mul_sum]
    have h₃ : ∀ m : ℕ, 1 ≤ m+1 := fun m => by omega
    simp only [h₃,Nat.add_sub_cancel,if_true]
    norm_num
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow,pow_succ]
    ring
  have h₂ : ∑ m ∈ range (n+2), (if 2 ≤ m then R^(m-2)/((m-2).factorial:ℝ) else 0)*β^m =
      β^2 * ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ) := by
    rw [sum_range_succ',sum_range_succ',mul_sum]
    have h₃ : ∀ m : ℕ, 2 ≤ m+1+1 := fun m => by omega
    have h₄ : ∀ m : ℕ, m+1+1-2 = m := fun m => by omega
    simp only [h₃,h₄,if_true]
    norm_num
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow,pow_succ,pow_succ]
    ring
  rw [←h₁,←h₂,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold Λ
  rw [mul_pow]
  ring

/-- Error of the truncated site series. -/
theorem site_error {R e β b : ℝ} (n : ℕ) (hβ : |β| ≤ b)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    |((e+β)*(R-β)+1) * Real.exp (R*β) - ∑ m ∈ range (n+2), Λ R e m * β^m| ≤
      (|1+e*R| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * Real.exp (|R| *b) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hβ
  have hx : |R*β| ≤ |R| *b := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
  have ht : ∀ k : ℕ, |Real.exp (R*β) - ∑ m ∈ range k, (R*β)^m/(m.factorial:ℝ)| ≤
      (|R| *b)^k/(k.factorial:ℝ) * Real.exp (|R| *b) := fun k =>
    (hT k (R*β)).trans (mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx k) (by positivity)) (Real.exp_le_exp.mpr hx)
      (Real.exp_pos _).le (by positivity))
  rw [site_partial,tilt_site]
  set E := Real.exp (R*β)
  set s₂ := ∑ m ∈ range (n+2), (R*β)^m/(m.factorial:ℝ)
  set s₁ := ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ)
  set s₀ := ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ)
  have he : ((1+e*R)+(R-e)*β-β^2)*E - ((1+e*R)*s₂+(R-e)*β*s₁-β^2*s₀) =
      (1+e*R)*(E-s₂) + (R-e)*β*(E-s₁) + -(β^2*(E-s₀)) := by ring
  rw [he]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow]
  have h₁ := mul_le_mul_of_nonneg_left (ht (n+2)) (abs_nonneg (1+e*R))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hβ (abs_nonneg (R-e))) (ht (n+1))
    (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg β) hβ 2) (ht n) (abs_nonneg _) (by positivity)
  calc
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring
end
end W19
end
