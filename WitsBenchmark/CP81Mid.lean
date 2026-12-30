module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81PureTable
public import WitsBenchmark.CP52Unroll
public import WitsBenchmark.CP81Light_M
public import WitsBenchmark.BWInl
public meta import WitsBenchmark.BWInl
@[expose] public section

/-! The charge of a ray reads one cell of two long products. Here the ribbon is built by a balanced evaluator, only these cells are
computed (blocks of 18 cells against a table of blocks), and the density is added up in the same pass. -/
namespace Wits.Gaussian.V14.Phase.Light.Mid
open Wits.Gaussian.V14.Phase Polynomial
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 7000
set_option autoImplicit false

noncomputable def force {α : Type} (n : ℕ) (k : ℕ → α) : α := BW.force n k
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := rfl

/-! ### Small cells -/
/-- Every cell is below `v`. -/
def Small (v x : ℕ) : Prop := ∀ i, x / R7^i % R7 < v

noncomputable def rep (m : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) m (fun k r => force r fun r => Nat.add r (Nat.shiftLeft r (Nat.mul 2752 (Nat.pow 2 k))))

theorem R7_pos : 0 < R7 := by unfold R7;positivity
theorem R7_val (n : ℕ) : 2^(2752*n) = R7^n := by unfold R7 slot;rw [pow_mul]
theorem rep_succ (m k : ℕ) : rep m (k+1) = rep m k + rep m k * R7^(2^k) := by
  change force (rep m k) (fun r => Nat.add r (Nat.shiftLeft r (Nat.mul 2752 (Nat.pow 2 k)))) = _
  rw [force_eq]
  change rep m k + rep m k <<< (2752*2^k) = _
  rw [Nat.shiftLeft_eq,R7_val]
theorem rep_lt {m : ℕ} (hm : m < R7) : ∀ k, rep m k < R7^(2^k)
  | 0 => by change m < R7^(2^0);simpa using hm
  | k+1 => by
    have h := rep_lt hm k
    rw [rep_succ,pow_succ,pow_mul,pow_two]
    nlinarith [h]
theorem div_low {a b n i : ℕ} (hi : i < n) : (a+b*R7^n) / R7^i % R7 = a / R7^i % R7 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show b*R7^(i+d+1) = R7^i*(R7*(b*R7^d)) by ring,Nat.add_mul_div_left _ _ (pow_pos R7_pos i),Nat.add_mul_mod_self_left]
theorem div_high {a b n i : ℕ} (ha : a < R7^n) : (a+b*R7^n) / R7^(n+i) = b / R7^i := by
  rw [pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (pow_pos R7_pos n),Nat.div_eq_of_lt ha,zero_add]
theorem rep_cell {m : ℕ} (hm : m < R7) : ∀ k i, i < 2^k → rep m k / R7^i % R7 = m
  | 0,i,hi => by
    have : i = 0 := by simpa using hi
    subst this
    change m / R7^0 % R7 = m
    rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt hm]
  | k+1,i,hi => by
    rw [rep_succ]
    rcases Nat.lt_or_ge i (2^k) with h|h
    · rw [div_low h,rep_cell hm k i h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [div_high (rep_lt hm k),rep_cell hm k j (by rw [pow_succ] at hi;omega)]

theorem cell_and (x y i : ℕ) : (x &&& y) / R7^i % R7 = (x / R7^i % R7) &&& (y / R7^i % R7) := by
  rw [←R7_val,Nat.and_div_two_pow]
  unfold R7
  rw [Nat.and_mod_two_pow]
theorem top_zero {d s a : ℕ} (ha : a ≤ s) (hd : d < 2^s) (h : d &&& (2^s-2^a) = 0) : d < 2^a := by
  have e : 2^s-2^a = 2^a*(2^(s-a)-1) := by
    rw [Nat.mul_sub,mul_one,←pow_add,Nat.add_sub_cancel' ha]
  have h' : (d &&& (2^s-2^a)) / 2^a = 0 := by rw [h,Nat.zero_div]
  rw [Nat.and_div_two_pow,e,Nat.mul_div_cancel_left _ (by positivity),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt] at h'
  · exact (Nat.div_eq_zero_iff.mp h').resolve_left (by positivity)
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.sub_add_cancel ha]
  exact hd

/-- Cells below `2^a`, and at most `2^k` cells. -/
noncomputable def smallB (a k x : ℕ) : Bool :=
  cond (Nat.blt x (Nat.shiftLeft 1 (Nat.mul 2752 (Nat.pow 2 k)))) (Nat.beq (Nat.land x (rep (Nat.sub (Nat.pow 2 2752) (Nat.pow 2 a)) k)) 0) false
theorem small_ok {a k x : ℕ} (ha : a ≤ 2752) (h : smallB a k x = true) : Small (2^a) x ∧ x < R7^(2^k) := by
  unfold smallB at h
  have h₁ : Nat.blt x (Nat.shiftLeft 1 (Nat.mul 2752 (Nat.pow 2 k))) = true := by
    revert h;cases Nat.blt x (Nat.shiftLeft 1 (Nat.mul 2752 (Nat.pow 2 k))) <;> simp
  rw [h₁] at h
  have h₁ : x < R7^(2^k) := by
    have := Nat.blt_eq.mp h₁
    change x < 1 <<< (2752*2^k) at this
    rwa [Nat.shiftLeft_eq,one_mul,R7_val] at this
  have h₂ : x &&& rep (2^2752-2^a) k = 0 := Nat.eq_of_beq_eq_true h
  refine ⟨fun i => ?_,h₁⟩
  rcases Nat.lt_or_ge i (2^k) with hi|hi
  · refine top_zero ha (Nat.mod_lt _ R7_pos) ?_
    have := cell_and x (rep (2^2752-2^a) k) i
    rw [h₂,Nat.zero_div,Nat.zero_mod,rep_cell (show 2^2752-2^a < R7 from Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)) k i hi] at this
    exact this.symm
  rw [Nat.div_eq_of_lt (h₁.trans_le (Nat.pow_le_pow_right R7_pos hi)),Nat.zero_mod]
  positivity

theorem Small.high {v x : ℕ} (h : Small v x) (n : ℕ) : Small v (x / R7^n) := by
  intro i
  rw [Nat.div_div_eq_div_mul,←pow_add]
  exact h _
theorem Small.low {v x : ℕ} (hv : 0 < v) (h : Small v x) (n : ℕ) : Small v (x % R7^n) := by
  intro i
  rcases Nat.lt_or_ge i n with hi|hi
  · have := div_low (a:=x%R7^n) (b:=x/R7^n) hi
    rw [mul_comm,Nat.mod_add_div] at this
    rw [←this]
    exact h i
  rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (pow_pos R7_pos n)).trans_le (Nat.pow_le_pow_right R7_pos hi)),Nat.zero_mod]
  exact hv
theorem Small.bound {v x : ℕ} (h : Small v x) (n : ℕ) : x % R7^(n+1) < v*R7^n := by
  rw [pow_succ,Nat.mod_mul]
  have h₁ := Nat.mod_lt x (pow_pos R7_pos n)
  have h₂ := Nat.mul_le_mul_left (R7^n) (Nat.succ_le_of_lt (h n))
  rw [Nat.succ_eq_add_one] at h₂
  linarith only [h₁,h₂]

/-! ### The ribbon -/
theorem land_mask (x n : ℕ) : Nat.land x (R7^n-1) = x%R7^n := by
  rw [←R7_val]
  exact Nat.and_two_pow_sub_one_eq_mod _ _
theorem mask_eq (n : ℕ) : Nat.sub (Nat.shiftLeft 1 (2752*n)) 1 = R7^n-1 := by
  change 1 <<< (2752*n)-1 = _
  rw [Nat.one_shiftLeft,R7_val]
theorem shr_eq (x n : ℕ) : Nat.shiftRight x (2752*n) = x/R7^n := by
  change x >>> (2752*n) = _
  rw [Nat.shiftRight_eq_div_pow,R7_val]
theorem shl_eq (x n : ℕ) : Nat.shiftLeft x (2752*n) = x*R7^n := by
  change x <<< (2752*n) = _
  rw [Nat.shiftLeft_eq,R7_val]
noncomputable def u0I (r : Bool) (c a0 b0 : ℕ) : ℕ × ℕ × ℕ := Bool.rec (inl% (
  let a1 := Nat.shiftRight (Nat.mul a0 b0) 430
  let b1 := Nat.shiftRight (Nat.mul b0 c) 430
  let a2 := Nat.shiftRight (Nat.mul a1 b1) 430
  let b2 := Nat.shiftRight (Nat.mul b1 c) 430
  let a3 := Nat.shiftRight (Nat.mul a2 b2) 430
  let b3 := Nat.shiftRight (Nat.mul b2 c) 430
  let a4 := Nat.shiftRight (Nat.mul a3 b3) 430
  let b4 := Nat.shiftRight (Nat.mul b3 c) 430
  let a5 := Nat.shiftRight (Nat.mul a4 b4) 430
  let b5 := Nat.shiftRight (Nat.mul b4 c) 430
  let a6 := Nat.shiftRight (Nat.mul a5 b5) 430
  let b6 := Nat.shiftRight (Nat.mul b5 c) 430
  let a7 := Nat.shiftRight (Nat.mul a6 b6) 430
  let b7 := Nat.shiftRight (Nat.mul b6 c) 430
  let a8 := Nat.shiftRight (Nat.mul a7 b7) 430
  let b8 := Nat.shiftRight (Nat.mul b7 c) 430
  let a9 := Nat.shiftRight (Nat.mul a8 b8) 430
  let b9 := Nat.shiftRight (Nat.mul b8 c) 430
  let a10 := Nat.shiftRight (Nat.mul a9 b9) 430
  let b10 := Nat.shiftRight (Nat.mul b9 c) 430
  let a11 := Nat.shiftRight (Nat.mul a10 b10) 430
  let b11 := Nat.shiftRight (Nat.mul b10 c) 430
  let a12 := Nat.shiftRight (Nat.mul a11 b11) 430
  let b12 := Nat.shiftRight (Nat.mul b11 c) 430
  let a13 := Nat.shiftRight (Nat.mul a12 b12) 430
  let b13 := Nat.shiftRight (Nat.mul b12 c) 430
  let a14 := Nat.shiftRight (Nat.mul a13 b13) 430
  let b14 := Nat.shiftRight (Nat.mul b13 c) 430
  let a15 := Nat.shiftRight (Nat.mul a14 b14) 430
  let b15 := Nat.shiftRight (Nat.mul b14 c) 430
  let a16 := Nat.shiftRight (Nat.mul a15 b15) 430
  let b16 := Nat.shiftRight (Nat.mul b15 c) 430
  let a17 := Nat.shiftRight (Nat.mul a16 b16) 430
  let b17 := Nat.shiftRight (Nat.mul b16 c) 430
  let a18 := Nat.shiftRight (Nat.mul a17 b17) 430
  let b18 := Nat.shiftRight (Nat.mul b17 c) 430
  let a19 := Nat.shiftRight (Nat.mul a18 b18) 430
  let b19 := Nat.shiftRight (Nat.mul b18 c) 430
  let a20 := Nat.shiftRight (Nat.mul a19 b19) 430
  let b20 := Nat.shiftRight (Nat.mul b19 c) 430
  let a21 := Nat.shiftRight (Nat.mul a20 b20) 430
  let b21 := Nat.shiftRight (Nat.mul b20 c) 430
  let a22 := Nat.shiftRight (Nat.mul a21 b21) 430
  let b22 := Nat.shiftRight (Nat.mul b21 c) 430
  let a23 := Nat.shiftRight (Nat.mul a22 b22) 430
  let b23 := Nat.shiftRight (Nat.mul b22 c) 430
  let a24 := Nat.shiftRight (Nat.mul a23 b23) 430
  let b24 := Nat.shiftRight (Nat.mul b23 c) 430
  let a25 := Nat.shiftRight (Nat.mul a24 b24) 430
  let b25 := Nat.shiftRight (Nat.mul b24 c) 430
  let a26 := Nat.shiftRight (Nat.mul a25 b25) 430
  let b26 := Nat.shiftRight (Nat.mul b25 c) 430
  let a27 := Nat.shiftRight (Nat.mul a26 b26) 430
  let b27 := Nat.shiftRight (Nat.mul b26 c) 430
  (a27,b27,(Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a0 5504) (Nat.add (Nat.shiftLeft a1 2752) a2)) 8256) (Nat.add (Nat.shiftLeft a3 5504) (Nat.add (Nat.shiftLeft a4 2752) a5))) 19264) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a6 5504) (Nat.add (Nat.shiftLeft a7 2752) a8)) 11008) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a9 2752) a10) 5504) (Nat.add (Nat.shiftLeft a11 2752) a12)))) 38528) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a13 5504) (Nat.add (Nat.shiftLeft a14 2752) a15)) 11008) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a16 2752) a17) 5504) (Nat.add (Nat.shiftLeft a18 2752) a19))) 19264) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a20 5504) (Nat.add (Nat.shiftLeft a21 2752) a22)) 11008) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a23 2752) a24) 5504) (Nat.add (Nat.shiftLeft a25 2752) a26)))))))) (inl% (
  let a1 := Nat.shiftRight (Nat.mul a0 b0) 430
  let b1 := Nat.shiftRight (Nat.mul b0 c) 430
  let a2 := Nat.shiftRight (Nat.mul a1 b1) 430
  let b2 := Nat.shiftRight (Nat.mul b1 c) 430
  let a3 := Nat.shiftRight (Nat.mul a2 b2) 430
  let b3 := Nat.shiftRight (Nat.mul b2 c) 430
  let a4 := Nat.shiftRight (Nat.mul a3 b3) 430
  let b4 := Nat.shiftRight (Nat.mul b3 c) 430
  let a5 := Nat.shiftRight (Nat.mul a4 b4) 430
  let b5 := Nat.shiftRight (Nat.mul b4 c) 430
  let a6 := Nat.shiftRight (Nat.mul a5 b5) 430
  let b6 := Nat.shiftRight (Nat.mul b5 c) 430
  let a7 := Nat.shiftRight (Nat.mul a6 b6) 430
  let b7 := Nat.shiftRight (Nat.mul b6 c) 430
  let a8 := Nat.shiftRight (Nat.mul a7 b7) 430
  let b8 := Nat.shiftRight (Nat.mul b7 c) 430
  let a9 := Nat.shiftRight (Nat.mul a8 b8) 430
  let b9 := Nat.shiftRight (Nat.mul b8 c) 430
  let a10 := Nat.shiftRight (Nat.mul a9 b9) 430
  let b10 := Nat.shiftRight (Nat.mul b9 c) 430
  let a11 := Nat.shiftRight (Nat.mul a10 b10) 430
  let b11 := Nat.shiftRight (Nat.mul b10 c) 430
  let a12 := Nat.shiftRight (Nat.mul a11 b11) 430
  let b12 := Nat.shiftRight (Nat.mul b11 c) 430
  let a13 := Nat.shiftRight (Nat.mul a12 b12) 430
  let b13 := Nat.shiftRight (Nat.mul b12 c) 430
  let a14 := Nat.shiftRight (Nat.mul a13 b13) 430
  let b14 := Nat.shiftRight (Nat.mul b13 c) 430
  let a15 := Nat.shiftRight (Nat.mul a14 b14) 430
  let b15 := Nat.shiftRight (Nat.mul b14 c) 430
  let a16 := Nat.shiftRight (Nat.mul a15 b15) 430
  let b16 := Nat.shiftRight (Nat.mul b15 c) 430
  let a17 := Nat.shiftRight (Nat.mul a16 b16) 430
  let b17 := Nat.shiftRight (Nat.mul b16 c) 430
  let a18 := Nat.shiftRight (Nat.mul a17 b17) 430
  let b18 := Nat.shiftRight (Nat.mul b17 c) 430
  let a19 := Nat.shiftRight (Nat.mul a18 b18) 430
  let b19 := Nat.shiftRight (Nat.mul b18 c) 430
  let a20 := Nat.shiftRight (Nat.mul a19 b19) 430
  let b20 := Nat.shiftRight (Nat.mul b19 c) 430
  let a21 := Nat.shiftRight (Nat.mul a20 b20) 430
  let b21 := Nat.shiftRight (Nat.mul b20 c) 430
  let a22 := Nat.shiftRight (Nat.mul a21 b21) 430
  let b22 := Nat.shiftRight (Nat.mul b21 c) 430
  let a23 := Nat.shiftRight (Nat.mul a22 b22) 430
  let b23 := Nat.shiftRight (Nat.mul b22 c) 430
  let a24 := Nat.shiftRight (Nat.mul a23 b23) 430
  let b24 := Nat.shiftRight (Nat.mul b23 c) 430
  let a25 := Nat.shiftRight (Nat.mul a24 b24) 430
  let b25 := Nat.shiftRight (Nat.mul b24 c) 430
  let a26 := Nat.shiftRight (Nat.mul a25 b25) 430
  let b26 := Nat.shiftRight (Nat.mul b25 c) 430
  let a27 := Nat.shiftRight (Nat.mul a26 b26) 430
  let b27 := Nat.shiftRight (Nat.mul b26 c) 430
  (a27,b27,(Nat.add (Nat.add (Nat.add (Nat.add a0 (Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a2 2752)) 2752)) (Nat.shiftLeft (Nat.add a3 (Nat.shiftLeft (Nat.add a4 (Nat.shiftLeft a5 2752)) 2752)) 8256)) (Nat.shiftLeft (Nat.add (Nat.add a6 (Nat.shiftLeft (Nat.add a7 (Nat.shiftLeft a8 2752)) 2752)) (Nat.shiftLeft (Nat.add (Nat.add a9 (Nat.shiftLeft a10 2752)) (Nat.shiftLeft (Nat.add a11 (Nat.shiftLeft a12 2752)) 5504)) 8256)) 16512)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add a13 (Nat.shiftLeft (Nat.add a14 (Nat.shiftLeft a15 2752)) 2752)) (Nat.shiftLeft (Nat.add (Nat.add a16 (Nat.shiftLeft a17 2752)) (Nat.shiftLeft (Nat.add a18 (Nat.shiftLeft a19 2752)) 5504)) 8256)) (Nat.shiftLeft (Nat.add (Nat.add a20 (Nat.shiftLeft (Nat.add a21 (Nat.shiftLeft a22 2752)) 2752)) (Nat.shiftLeft (Nat.add (Nat.add a23 (Nat.shiftLeft a24 2752)) (Nat.shiftLeft (Nat.add a25 (Nat.shiftLeft a26 2752)) 5504)) 8256)) 19264)) 35776))))) r
noncomputable def cat (r : Bool) (w : ℕ) (F G : Bool → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (w' : ℕ) (c a b : ℕ) : ℕ × ℕ × ℕ :=
  (fun s => (fun t => (t.1,t.2.1,Bool.rec (Nat.add (Nat.shiftLeft s.2.2 w') t.2.2) (Nat.add s.2.2 (Nat.shiftLeft t.2.2 w)) r)) (G r c s.1 s.2.1)) (F r c a b)
noncomputable def u1 (r) (c a b : ℕ) := cat r 74304 u0I u0I 74304 c a b
noncomputable def u2 (r) (c a b : ℕ) := cat r 148608 u1 u1 148608 c a b
noncomputable def u3 (r) (c a b : ℕ) := cat r 297216 u2 u2 297216 c a b
noncomputable def u4 (r) (c a b : ℕ) := cat r 594432 u3 u3 594432 c a b
noncomputable def u5 (r) (c a b : ℕ) := cat r 1188864 u4 u4 1188864 c a b
noncomputable def u6 (r) (c a b : ℕ) := cat r 2377728 u5 u5 2377728 c a b
noncomputable def v1 (r) (c a b : ℕ) := cat r 148608 u1 u0I 74304 c a b
noncomputable def v2 (r) (c a b : ℕ) := cat r 1188864 u4 v1 222912 c a b
noncomputable def v3 (r) (c a b : ℕ) := cat r 2377728 u5 v2 1411776 c a b
noncomputable def v4 (r) (c a b : ℕ) := cat r 4755456 u6 v3 3789504 c a b
noncomputable def rib (c a b d e : ℕ) : ℕ := Nat.add (v4 false c a b).2.2 (Nat.shiftLeft (v4 true c d e).2.2 8544960)

theorem app_false (m a b : ℕ) : appendWord false 1 m a b = a*R7^m+b := congrArg (fun t => t+b) (shl_eq a m)
theorem app_true (m a b : ℕ) : appendWord true 1 m a b = a+b*R7^1 := congrArg (fun t => a+t) (shl_eq b 1)
theorem shl_mul (x k : ℕ) : Nat.shiftLeft x (Nat.mul 2752 k) = x*R7^k := shl_eq x k
theorem word_false (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℕ) : (appendWord false 1 26 a0 (appendWord false 1 25 a1 (appendWord false 1 24 a2 (appendWord false 1 23 a3 (appendWord false 1 22 a4 (appendWord false 1 21 a5 (appendWord false 1 20 a6 (appendWord false 1 19 a7 (appendWord false 1 18 a8 (appendWord false 1 17 a9 (appendWord false 1 16 a10 (appendWord false 1 15 a11 (appendWord false 1 14 a12 (appendWord false 1 13 a13 (appendWord false 1 12 a14 (appendWord false 1 11 a15 (appendWord false 1 10 a16 (appendWord false 1 9 a17 (appendWord false 1 8 a18 (appendWord false 1 7 a19 (appendWord false 1 6 a20 (appendWord false 1 5 a21 (appendWord false 1 4 a22 (appendWord false 1 3 a23 (appendWord false 1 2 a24 (appendWord false 1 1 a25 (appendWord false 1 0 a26 0))))))))))))))))))))))))))) = (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a0 (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a1 (Nat.mul 2752 1)) a2)) (Nat.mul 2752 3)) (Nat.add (Nat.shiftLeft a3 (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a4 (Nat.mul 2752 1)) a5))) (Nat.mul 2752 7)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a6 (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a7 (Nat.mul 2752 1)) a8)) (Nat.mul 2752 4)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a9 (Nat.mul 2752 1)) a10) (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a11 (Nat.mul 2752 1)) a12)))) (Nat.mul 2752 14)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a13 (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a14 (Nat.mul 2752 1)) a15)) (Nat.mul 2752 4)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a16 (Nat.mul 2752 1)) a17) (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a18 (Nat.mul 2752 1)) a19))) (Nat.mul 2752 7)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a20 (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a21 (Nat.mul 2752 1)) a22)) (Nat.mul 2752 4)) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a23 (Nat.mul 2752 1)) a24) (Nat.mul 2752 2)) (Nat.add (Nat.shiftLeft a25 (Nat.mul 2752 1)) a26))))) := by
  simp only [app_false,shl_mul]
  simp only [Nat.add_eq]
  simp only [add_mul,mul_assoc,←pow_add,add_assoc,Nat.reduceAdd,add_zero,zero_mul,pow_zero,mul_one]
theorem word_true (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℕ) : (appendWord true 1 26 a0 (appendWord true 1 25 a1 (appendWord true 1 24 a2 (appendWord true 1 23 a3 (appendWord true 1 22 a4 (appendWord true 1 21 a5 (appendWord true 1 20 a6 (appendWord true 1 19 a7 (appendWord true 1 18 a8 (appendWord true 1 17 a9 (appendWord true 1 16 a10 (appendWord true 1 15 a11 (appendWord true 1 14 a12 (appendWord true 1 13 a13 (appendWord true 1 12 a14 (appendWord true 1 11 a15 (appendWord true 1 10 a16 (appendWord true 1 9 a17 (appendWord true 1 8 a18 (appendWord true 1 7 a19 (appendWord true 1 6 a20 (appendWord true 1 5 a21 (appendWord true 1 4 a22 (appendWord true 1 3 a23 (appendWord true 1 2 a24 (appendWord true 1 1 a25 (appendWord true 1 0 a26 0))))))))))))))))))))))))))) = (Nat.add (Nat.add (Nat.add (Nat.add a0 (Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a2 (Nat.mul 2752 1))) (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add a3 (Nat.shiftLeft (Nat.add a4 (Nat.shiftLeft a5 (Nat.mul 2752 1))) (Nat.mul 2752 1))) (Nat.mul 2752 3))) (Nat.shiftLeft (Nat.add (Nat.add a6 (Nat.shiftLeft (Nat.add a7 (Nat.shiftLeft a8 (Nat.mul 2752 1))) (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add (Nat.add a9 (Nat.shiftLeft a10 (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add a11 (Nat.shiftLeft a12 (Nat.mul 2752 1))) (Nat.mul 2752 2))) (Nat.mul 2752 3))) (Nat.mul 2752 6))) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add a13 (Nat.shiftLeft (Nat.add a14 (Nat.shiftLeft a15 (Nat.mul 2752 1))) (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add (Nat.add a16 (Nat.shiftLeft a17 (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add a18 (Nat.shiftLeft a19 (Nat.mul 2752 1))) (Nat.mul 2752 2))) (Nat.mul 2752 3))) (Nat.shiftLeft (Nat.add (Nat.add a20 (Nat.shiftLeft (Nat.add a21 (Nat.shiftLeft a22 (Nat.mul 2752 1))) (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add (Nat.add a23 (Nat.shiftLeft a24 (Nat.mul 2752 1))) (Nat.shiftLeft (Nat.add a25 (Nat.shiftLeft a26 (Nat.mul 2752 1))) (Nat.mul 2752 2))) (Nat.mul 2752 3))) (Nat.mul 2752 7))) (Nat.mul 2752 13))) := by
  simp only [app_true,shl_mul]
  simp only [Nat.add_eq]
  simp only [add_mul,mul_assoc,←pow_add,add_assoc,Nat.reduceAdd,add_zero,zero_mul,pow_zero,mul_one]
theorem u0I_eq : u0I = unroll0 := by
  funext r c a0 b0
  let a1 := Nat.shiftRight (Nat.mul a0 b0) 430
  let b1 := Nat.shiftRight (Nat.mul b0 c) 430
  let a2 := Nat.shiftRight (Nat.mul a1 b1) 430
  let b2 := Nat.shiftRight (Nat.mul b1 c) 430
  let a3 := Nat.shiftRight (Nat.mul a2 b2) 430
  let b3 := Nat.shiftRight (Nat.mul b2 c) 430
  let a4 := Nat.shiftRight (Nat.mul a3 b3) 430
  let b4 := Nat.shiftRight (Nat.mul b3 c) 430
  let a5 := Nat.shiftRight (Nat.mul a4 b4) 430
  let b5 := Nat.shiftRight (Nat.mul b4 c) 430
  let a6 := Nat.shiftRight (Nat.mul a5 b5) 430
  let b6 := Nat.shiftRight (Nat.mul b5 c) 430
  let a7 := Nat.shiftRight (Nat.mul a6 b6) 430
  let b7 := Nat.shiftRight (Nat.mul b6 c) 430
  let a8 := Nat.shiftRight (Nat.mul a7 b7) 430
  let b8 := Nat.shiftRight (Nat.mul b7 c) 430
  let a9 := Nat.shiftRight (Nat.mul a8 b8) 430
  let b9 := Nat.shiftRight (Nat.mul b8 c) 430
  let a10 := Nat.shiftRight (Nat.mul a9 b9) 430
  let b10 := Nat.shiftRight (Nat.mul b9 c) 430
  let a11 := Nat.shiftRight (Nat.mul a10 b10) 430
  let b11 := Nat.shiftRight (Nat.mul b10 c) 430
  let a12 := Nat.shiftRight (Nat.mul a11 b11) 430
  let b12 := Nat.shiftRight (Nat.mul b11 c) 430
  let a13 := Nat.shiftRight (Nat.mul a12 b12) 430
  let b13 := Nat.shiftRight (Nat.mul b12 c) 430
  let a14 := Nat.shiftRight (Nat.mul a13 b13) 430
  let b14 := Nat.shiftRight (Nat.mul b13 c) 430
  let a15 := Nat.shiftRight (Nat.mul a14 b14) 430
  let b15 := Nat.shiftRight (Nat.mul b14 c) 430
  let a16 := Nat.shiftRight (Nat.mul a15 b15) 430
  let b16 := Nat.shiftRight (Nat.mul b15 c) 430
  let a17 := Nat.shiftRight (Nat.mul a16 b16) 430
  let b17 := Nat.shiftRight (Nat.mul b16 c) 430
  let a18 := Nat.shiftRight (Nat.mul a17 b17) 430
  let b18 := Nat.shiftRight (Nat.mul b17 c) 430
  let a19 := Nat.shiftRight (Nat.mul a18 b18) 430
  let b19 := Nat.shiftRight (Nat.mul b18 c) 430
  let a20 := Nat.shiftRight (Nat.mul a19 b19) 430
  let b20 := Nat.shiftRight (Nat.mul b19 c) 430
  let a21 := Nat.shiftRight (Nat.mul a20 b20) 430
  let b21 := Nat.shiftRight (Nat.mul b20 c) 430
  let a22 := Nat.shiftRight (Nat.mul a21 b21) 430
  let b22 := Nat.shiftRight (Nat.mul b21 c) 430
  let a23 := Nat.shiftRight (Nat.mul a22 b22) 430
  let b23 := Nat.shiftRight (Nat.mul b22 c) 430
  let a24 := Nat.shiftRight (Nat.mul a23 b23) 430
  let b24 := Nat.shiftRight (Nat.mul b23 c) 430
  let a25 := Nat.shiftRight (Nat.mul a24 b24) 430
  let b25 := Nat.shiftRight (Nat.mul b24 c) 430
  let a26 := Nat.shiftRight (Nat.mul a25 b25) 430
  let b26 := Nat.shiftRight (Nat.mul b25 c) 430
  let a27 := Nat.shiftRight (Nat.mul a26 b26) 430
  let b27 := Nat.shiftRight (Nat.mul b26 c) 430
  cases r
  · exact congrArg (fun w => (a27,b27,w)) (word_false a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26).symm
  · exact congrArg (fun w => (a27,b27,w)) (word_true a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26).symm
theorem u1_eq : u1 = unroll1 := by
  unfold u1;rw [u0I_eq]
  funext r c a b;cases r <;> rfl
theorem u2_eq : u2 = unroll2 := by
  unfold u2;rw [u1_eq]
  funext r c a b;cases r <;> rfl
theorem u3_eq : u3 = unroll3 := by
  unfold u3;rw [u2_eq]
  funext r c a b;cases r <;> rfl
theorem u4_eq : u4 = unroll4 := by
  unfold u4;rw [u3_eq]
  funext r c a b;cases r <;> rfl
theorem u5_eq : u5 = unroll5 := by
  unfold u5;rw [u4_eq]
  funext r c a b;cases r <;> rfl
theorem u6_eq : u6 = unroll6 := by
  unfold u6;rw [u5_eq]
  funext r c a b;cases r <;> rfl
theorem rib_eq (c a b d e : ℕ) : rib c a b d e = unrollRibbon c a b d e := by
  have h1 : v1 = composeBlock 54 27 unroll1 unroll0 := by
    unfold v1;rw [u1_eq,u0I_eq];funext r c a b;cases r <;> rfl
  have h2 : v2 = composeBlock 432 81 unroll4 (composeBlock 54 27 unroll1 unroll0) := by
    unfold v2;rw [u4_eq,h1];funext r c a b;cases r <;> rfl
  have h3 : v3 = composeBlock 864 513 unroll5 (composeBlock 432 81 unroll4 (composeBlock 54 27 unroll1 unroll0)) := by
    unfold v3;rw [u5_eq,h2];funext r c a b;cases r <;> rfl
  have h4 : v4 = unroll3105 := by
    unfold v4 unroll3105;rw [u6_eq,h3];funext r c a b;cases r <;> rfl
  unfold rib unrollRibbon
  rw [h4]

/-! ### Digits -/
def dg (x i : ℕ) : ℕ := x / R7^i % R7
theorem dg_mod {x n i : ℕ} (h : i < n) : dg (x % R7^n) i = dg x i := by
  have := div_low (a:=x%R7^n) (b:=x/R7^n) h
  rw [mul_comm,Nat.mod_add_div] at this
  exact this.symm
theorem dg_big {x n i : ℕ} (hx : x < R7^n) (h : n ≤ i) : dg x i = 0 := by
  unfold dg
  rw [Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right R7_pos h)),Nat.zero_mod]
theorem dg_div (x n i : ℕ) : dg (x / R7^n) i = dg x (n+i) := by
  unfold dg;rw [Nat.div_div_eq_div_mul,←pow_add]
theorem dg_zero (i : ℕ) : dg 0 i = 0 := by unfold dg;rw [Nat.zero_div,Nat.zero_mod]
theorem lt_R7_pow (x : ℕ) : x < R7^x := Nat.lt_pow_self (by unfold R7;exact Nat.one_lt_two_pow (by unfold slot;norm_num))

noncomputable def pol (x : ℕ) : ℕ[X] := ∑ i ∈ Finset.range x, monomial i (dg x i)
theorem pol_coeff (x i : ℕ) : (pol x).coeff i = dg x i := by
  unfold pol
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    exact (dg_big (lt_R7_pow x) (Nat.le_of_not_lt (fun k => h (Finset.mem_range.mpr k)))).symm
theorem digits_sum (x : ℕ) : ∀ n, ∑ i ∈ Finset.range n, dg x i * R7^i = x % R7^n
  | 0 => by rw [Finset.sum_range_zero,pow_zero,Nat.mod_one]
  | n+1 => by rw [Finset.sum_range_succ,digits_sum x n,pow_succ,Nat.mod_mul];unfold dg;ring
theorem pol_eval (x : ℕ) : (pol x).eval R7 = x := by
  unfold pol
  rw [eval_finsetSum]
  simp only [eval_monomial]
  rw [digits_sum,Nat.mod_eq_of_lt (lt_R7_pow x)]
theorem eval_dg : ∀ (j : ℕ) (p : ℕ[X]), (∀ i, p.coeff i < R7) → dg (p.eval R7) j = p.coeff j
  | 0,p,h => by
    have e : p.eval R7 = p.coeff 0+R7*(p.divX).eval R7 := by
      conv_lhs => rw [←divX_mul_X_add p]
      rw [eval_add,eval_mul,eval_X,eval_C];ring
    unfold dg
    rw [e,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
  | j+1,p,h => by
    have e : p.eval R7 = p.coeff 0+R7*(p.divX).eval R7 := by
      conv_lhs => rw [←divX_mul_X_add p]
      rw [eval_add,eval_mul,eval_X,eval_C];ring
    have ih := eval_dg j p.divX (fun i => by rw [coeff_divX];exact h _)
    rw [coeff_divX] at ih
    rw [←ih,e]
    unfold dg
    rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ R7_pos,Nat.div_eq_of_lt (h 0),zero_add]

/-- The digit `n-1` of a product, as a sum of products of digits. -/
def cnv (r x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, dg r i * dg x (n-1-i)
theorem coeff_cnv (r x j : ℕ) : (pol r*pol x).coeff j = cnv r x (j+1) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (pol r).coeff a*(pol x).coeff b)]
  unfold cnv
  simp only [pol_coeff,Nat.add_sub_cancel]
theorem cnv_split (r x n m : ℕ) : cnv r x (n+m) = cnv (r%R7^n) (x/R7^m) n+cnv (r/R7^n) (x%R7^m) m := by
  unfold cnv
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [dg_mod hi,dg_div];congr 2;omega
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [dg_mod (show m-1-i < m by omega),dg_div];congr 2;omega
theorem cnv_mod (r x n : ℕ) : cnv r (x%R7^n) n = cnv r x n := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [dg_mod (show n-1-i < n by omega)]
theorem cnv_zero (x n : ℕ) : cnv 0 x n = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dg_zero,zero_mul]
theorem cnv_le {a b r x n : ℕ} (hr : Small a r) (hx : Small b x) (lr : r < R7^n) (j : ℕ) : cnv r x j ≤ n*(a*b) := by
  unfold cnv
  rw [←Finset.sum_filter_add_sum_filter_not _ (fun i => i < n)]
  have h₀ : ∑ i ∈ (Finset.range j).filter (fun i => ¬ i < n), dg r i * dg x (j-1-i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [dg_big lr (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2),zero_mul]
  rw [h₀,add_zero]
  refine (Finset.sum_le_card_nsmul _ _ (a*b) fun i _ => Nat.mul_le_mul (hr i).le (hx _).le).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc _ ≤ (Finset.range n).card := Finset.card_le_card fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    _ = n := Finset.card_range n
theorem dg_mul {r x j : ℕ} (h : ∀ i, cnv r x i < R7) : dg (r*x) j = cnv r x (j+1) := by
  have := eval_dg j (pol r*pol x) (fun i => by rw [coeff_cnv];exact h _)
  rwa [eval_mul,pol_eval,pol_eval,coeff_cnv] at this

/-! ### Two digits at once -/
/-- `s` holds the digits `n-1` of `r*h` and `r*k` in its cells 17 and 35. -/
def Got (n r h k s B : ℕ) : Prop :=
  ∃ p : ℕ[X], p.eval R7 = s ∧ (∀ i, p.coeff i ≤ B) ∧ p.coeff 17 = cnv r h n ∧ p.coeff 35 = cnv r k n
theorem Got.zero (h k n B : ℕ) : Got n 0 h k 0 B :=
  ⟨0,by simp,fun i => by simp,by rw [cnv_zero];simp,by rw [cnv_zero];simp⟩
theorem Got.nil (r h k : ℕ) : Got 0 r h k 0 0 := ⟨0,by simp,fun i => by simp,by simp [cnv],by simp [cnv]⟩
theorem Got.join {n m r h k s t A B : ℕ} (a : Got n (r%R7^n) (h/R7^m) (k/R7^m) s A) (b : Got m (r/R7^n) (h%R7^m) (k%R7^m) t B) :
    Got (n+m) r h k (s+t) (A+B) := by
  obtain ⟨p,p₁,p₂,p₃,p₄⟩ := a
  obtain ⟨q,q₁,q₂,q₃,q₄⟩ := b
  refine ⟨p+q,by rw [eval_add,p₁,q₁],fun i => by rw [coeff_add];exact Nat.add_le_add (p₂ i) (q₂ i),?_,?_⟩
  · rw [coeff_add,p₃,q₃,cnv_split]
  · rw [coeff_add,p₄,q₄,cnv_split]
theorem Got.congr {n r h k h' k' s B : ℕ} (a : Got n r (h%R7^n) (k%R7^n) s B) (e : h%R7^n = h'%R7^n) (f : k%R7^n = k'%R7^n) :
    Got n r h' k' s B := by
  obtain ⟨p,p₁,p₂,p₃,p₄⟩ := a
  exact ⟨p,p₁,p₂,by rw [p₃,e,cnv_mod],by rw [p₄,f,cnv_mod]⟩
theorem Got.leaf {a b r h k : ℕ} (hr : Small a r) (hh : Small b h) (hk : Small b k) (lr : r < R7^18) (lh : h < R7^18) :
    Got 18 r h k (r*(h+k*R7^18)) (18*(2*(a*b))) := by
  refine ⟨pol r*pol h+X^18*(pol r*pol k),?_,fun i => ?_,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,pol_eval,pol_eval,pol_eval];ring
  · rw [coeff_add,coeff_X_pow_mul',coeff_cnv]
    have t := cnv_le hr hh lr (i+1)
    split
    · rw [coeff_cnv];have u := cnv_le hr hk lr (i-18+1);linarith only [t,u]
    · linarith only [t,Nat.zero_le (18*(a*b))]
  · rw [coeff_add,coeff_X_pow_mul',coeff_cnv,ite_eq_right (by norm_num),add_zero]
  · rw [coeff_add,coeff_X_pow_mul',ite_eq_left (by norm_num),coeff_cnv,coeff_cnv]
    have : cnv r h (35+1) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.lt_or_ge i 18 with g|g
      · rw [dg_big lh (show 18 ≤ 35+1-1-i by omega),mul_zero]
      · rw [dg_big lr g,zero_mul]
    rw [this,zero_add]

/-! ### The table -/
inductive BT | leaf (x : ℕ) | node (w m : ℕ) (a b c d : BT)
noncomputable def bt {α : Type} : ℕ → ℕ → ℕ → (BT → α) → α :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (BT → α) → α) (fun h k f => BW.force (Nat.add h (Nat.shiftLeft k 49536)) fun x => f (.leaf x))
  (fun n ih h k f => BW.force h fun h => BW.force k fun k => BW.force (Nat.mul 49536 (Nat.pow 4 n)) fun w => BW.force (Nat.sub (Nat.shiftLeft 1 w) 1) fun m =>
    ih (Nat.land h m) (Nat.land k m) fun a =>
    ih (Nat.land (Nat.shiftRight h w) m) (Nat.land (Nat.shiftRight k w) m) fun b =>
    ih (Nat.land (Nat.shiftRight h (Nat.mul w 2)) m) (Nat.land (Nat.shiftRight k (Nat.mul w 2)) m) fun c =>
    ih (Nat.shiftRight h (Nat.mul w 3)) (Nat.shiftRight k (Nat.mul w 3)) fun d => f (.node w m a b c d))
def Tr : ℕ → ℕ → ℕ → BT
  | 0,h,k => .leaf (h+k*R7^18)
  | n+1,h,k => .node (2752*(18*4^n)) (R7^(18*4^n)-1)
      (Tr n (h%R7^(18*4^n)) (k%R7^(18*4^n))) (Tr n (h/R7^(18*4^n)%R7^(18*4^n)) (k/R7^(18*4^n)%R7^(18*4^n)))
      (Tr n (h/R7^(18*4^n*2)%R7^(18*4^n)) (k/R7^(18*4^n*2)%R7^(18*4^n))) (Tr n (h/R7^(18*4^n*3)) (k/R7^(18*4^n*3)))
theorem shl_18 (k : ℕ) : Nat.shiftLeft k 49536 = k*R7^18 := by rw [show (49536:ℕ) = 2752*18 by norm_num];exact shl_eq _ _
theorem bt_eq {α : Type} : ∀ (n h k : ℕ) (f : BT → α), bt n h k f = f (Tr n h k)
  | 0,h,k,f => by
    have e : bt 0 h k f = BW.force (h+Nat.shiftLeft k 49536) fun x => f (.leaf x) := rfl
    rw [e,shl_18,BW.force_eq];rfl
  | n+1,h,k,f => by
    have w : Nat.mul 49536 (Nat.pow 4 n) = 2752*(18*4^n) := by change 49536*4^n = _;ring
    have e : bt (n+1) h k f = (fun w m => bt n (Nat.land h m) (Nat.land k m) fun a =>
      bt n (Nat.land (Nat.shiftRight h w) m) (Nat.land (Nat.shiftRight k w) m) fun b =>
      bt n (Nat.land (Nat.shiftRight h (w*2)) m) (Nat.land (Nat.shiftRight k (w*2)) m) fun c =>
      bt n (Nat.shiftRight h (w*3)) (Nat.shiftRight k (w*3)) fun d => f (.node w m a b c d))
      (Nat.mul 49536 (Nat.pow 4 n)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 49536 (Nat.pow 4 n))) 1) := rfl
    rw [e,w,mask_eq]
    simp only [mul_assoc 2752]
    simp only [bt_eq n,land_mask,shr_eq]
    rfl

noncomputable def P (t : BT) : ℕ → ℕ := BT.rec (motive := fun _ => ℕ → ℕ) (fun x r => Nat.mul r x) (fun w m _ _ _ _ pa pb pc pd r =>
  BW.force r fun r => Nat.add (Nat.add (pd (Nat.land r m)) (pc (Nat.land (Nat.shiftRight r w) m)))
    (Nat.add (pb (Nat.land (Nat.shiftRight r (Nat.mul w 2)) m)) (pa (Nat.shiftRight r (Nat.mul w 3))))) t

theorem mod_mod_pow (x n m : ℕ) : x%R7^(n+m)%R7^n = x%R7^n := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_add_right _ _))
theorem mod_div_pow (x n m : ℕ) : x%R7^(n+m)/R7^n = x/R7^n%R7^m := by rw [pow_add,Nat.mod_mul_right_div_self]
theorem div_div_pow (x n m : ℕ) : x/R7^n/R7^m = x/R7^(n+m) := by rw [Nat.div_div_eq_div_mul,pow_add]

theorem P_ok {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∀ (n r h k : ℕ), Small a r → Small b h → Small b k → r < R7^(18*4^n) → h < R7^(18*4^n) →
    Got (18*4^n) r h k (P (Tr n h k) r) (18*4^n*(2*(a*b)))
  | 0,r,h,k,hr,hh,hk,lr,lh => by
    rw [pow_zero,mul_one] at *
    exact Got.leaf hr hh hk lr lh
  | n+1,r,h,k,hr,hh,hk,lr,lh => by
    rw [show 18*4^(n+1) = (18*4^n+18*4^n)+(18*4^n+18*4^n) by ring] at *
    have e : P (Tr (n+1) h k) r = (P (Tr n (h/R7^(18*4^n*3)) (k/R7^(18*4^n*3))) (Nat.land r (R7^(18*4^n)-1)) +
        P (Tr n (h/R7^(18*4^n*2)%R7^(18*4^n)) (k/R7^(18*4^n*2)%R7^(18*4^n))) (Nat.land (Nat.shiftRight r (2752*(18*4^n))) (R7^(18*4^n)-1))) +
        (P (Tr n (h/R7^(18*4^n)%R7^(18*4^n)) (k/R7^(18*4^n)%R7^(18*4^n))) (Nat.land (Nat.shiftRight r (2752*(18*4^n)*2)) (R7^(18*4^n)-1)) +
        P (Tr n (h%R7^(18*4^n)) (k%R7^(18*4^n))) (Nat.shiftRight r (2752*(18*4^n)*3))) := rfl
    rw [e,mul_assoc 2752,mul_assoc 2752,land_mask,land_mask,land_mask,shr_eq,shr_eq,shr_eq]
    clear e
    have ih := P_ok ha hb n
    set M := 18*4^n with hM
    have Q : 0 < R7^M := pow_pos R7_pos M
    have m3 : ∀ {x}, x < R7^(M+M+(M+M)) → x/R7^(M*3) < R7^M := by
      intro x hx
      refine Nat.div_lt_of_lt_mul ?_
      rwa [←pow_add,show M*3+M = M+M+(M+M) by ring]
    rw [show (M+M+(M+M))*(2*(a*b)) = (M*(2*(a*b))+M*(2*(a*b)))+(M*(2*(a*b))+M*(2*(a*b))) by ring]
    refine Got.join (Got.join ?_ ?_) (Got.join ?_ ?_)
    · rw [mod_mod_pow,div_div_pow,div_div_pow,show M+M+M = M*3 by ring]
      exact ih _ _ _ (hr.low ha _) (hh.high _) (hk.high _) (Nat.mod_lt _ Q) (m3 lh)
    · rw [mod_div_pow,show M+M = M*2 by ring]
      exact ih _ _ _ ((hr.high _).low ha _) ((hh.high _).low hb _) ((hk.high _).low hb _) (Nat.mod_lt _ Q) (Nat.mod_lt _ Q)
    · rw [mod_div_pow,mod_div_pow,show M+M = M*2 by ring]
      exact ih _ _ _ ((hr.high _).low ha _) ((hh.high _).low hb _) ((hk.high _).low hb _) (Nat.mod_lt _ Q) (Nat.mod_lt _ Q)
    · rw [mod_mod_pow,mod_mod_pow,div_div_pow,show M+M+M = M*3 by ring]
      exact ih _ _ _ (hr.high _) (hh.low hb _) (hk.low hb _) (m3 lr) (Nat.mod_lt _ Q)

/-- Trees of 1152 cells, the last one first: the blocks `z ≤ i < z+n` of the table; the blocks below `z` stay the unevaluated term `L₀`. -/
noncomputable def tsG {α : Type} (b : ℕ → ℕ → (BT → α) → α) (H K z : ℕ) (L₀ : List BT) : ℕ → (List BT → α) → α :=
  Nat.rec (motive := fun _ => (List BT → α) → α) (fun f => f L₀) (fun n ih f => ih fun L =>
    BW.force (Nat.sub (Nat.shiftLeft 1 3170304) 1) fun m => BW.force (Nat.mul 3170304 (Nat.add z n)) fun w =>
    b (Nat.land (Nat.shiftRight H w) m) (Nat.land (Nat.shiftRight K w) m) fun t => f (List.cons t L))
theorem tsG_succ {α : Type} (b : ℕ → ℕ → (BT → α) → α) (H K z : ℕ) (L₀ : List BT) (n : ℕ) (f : List BT → α) : tsG b H K z L₀ (n+1) f = tsG b H K z L₀ n fun L =>
    b (Nat.land (Nat.shiftRight H (Nat.mul 3170304 (Nat.add z n))) (Nat.sub (Nat.shiftLeft 1 3170304) 1))
      (Nat.land (Nat.shiftRight K (Nat.mul 3170304 (Nat.add z n))) (Nat.sub (Nat.shiftLeft 1 3170304) 1)) fun t => f (List.cons t L) := rfl
def TL (H K : ℕ) : ℕ → List BT
  | 0 => []
  | n+1 => Tr 3 (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152) :: TL H K n
noncomputable def ts {α : Type} (H K z : ℕ) : ℕ → (List BT → α) → α := tsG (bt 3) H K z (TL H K z)
theorem ts_eq {α : Type} (H K z : ℕ) : ∀ (n : ℕ) (f : List BT → α), ts H K z n f = f (TL H K (z+n))
  | 0,_ => rfl
  | n+1,f => by
    have w : Nat.mul 3170304 (Nat.add z n) = 2752*(1152*(z+n)) := by change 3170304*(z+n) = _;ring
    unfold ts
    rw [tsG_succ,w,show (3170304:ℕ) = 2752*1152 by norm_num]
    have ih := ts_eq (α:=α) H K z n
    unfold ts at ih
    rw [ih,bt_eq,mask_eq,land_mask,land_mask,shr_eq,shr_eq]
    rfl
noncomputable def dr (n : ℕ) : List BT → List BT := Nat.rec (motive := fun _ => List BT → List BT) (fun L => L) (fun _ ih L => ih (List.rec [] (fun _ l _ => l) L)) n
theorem dr_eq (H K n : ℕ) : ∀ m, dr m (TL H K (m+n)) = TL H K n
  | 0 => by rw [zero_add];rfl
  | m+1 => by
    rw [show m+1+n = (m+n)+1 by ring]
    exact dr_eq H K n m
noncomputable def sqG (w m : ℕ) (L : List BT) : ℕ → ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a) (fun t _ ih r a =>
  BW.pick (Nat.beq r 0) a (BW.force (Nat.add a (P t (Nat.land r m))) fun a => BW.force (Nat.shiftRight r w) fun r => ih r a)) L
theorem sqG_cons (w m : ℕ) (t : BT) (L : List BT) (r a : ℕ) : sqG w m (t::L) r a =
    BW.pick (Nat.beq r 0) a (sqG w m L (Nat.shiftRight r w) (Nat.add a (P t (Nat.land r m)))) := rfl
noncomputable def sq (m : ℕ) (L : List BT) : ℕ → ℕ → ℕ := sqG 3170304 m L
theorem sq_cons (m : ℕ) (t : BT) (L : List BT) (r a : ℕ) : sq m (t::L) r a =
    BW.pick (Nat.beq r 0) a (sq m L (Nat.shiftRight r 3170304) (Nat.add a (P t (Nat.land r m)))) := sqG_cons _ m t L r a
theorem sq_ok {a b H K : ℕ} (ha : 0 < a) (hb : 0 < b) (hH : Small b H) (hK : Small b K) : ∀ (n r v : ℕ), Small a r →
    ∃ s, sq (R7^1152-1) (TL H K n) r v = v+s ∧ Got (1152*n) r H K s (1152*n*(2*(a*b)))
  | 0,r,v,_ => ⟨0,rfl,by rw [mul_zero,zero_mul];exact Got.nil r H K⟩
  | n+1,r,v,hr => by
    cases hz : Nat.beq r 0
    · have e : sq (R7^1152-1) (TL H K (n+1)) r v = sq (R7^1152-1) (TL H K n) (Nat.shiftRight r (2752*1152))
          (v+P (Tr 3 (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152)) (Nat.land r (R7^1152-1))) := by
        rw [show TL H K (n+1) = Tr 3 (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152) :: TL H K n from rfl,sq_cons,hz,show (3170304:ℕ) = 2752*1152 by norm_num]
        rfl
      rw [e,land_mask,shr_eq]
      obtain ⟨s,s₁,s₂⟩ := sq_ok ha hb hH hK n (r/R7^1152)
        (v+P (Tr 3 (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152)) (r%R7^1152)) (hr.high _)
      have Q : 0 < R7^1152 := pow_pos R7_pos _
      have g := P_ok ha hb 3 (r%R7^1152) (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152) (hr.low ha _) ((hH.high _).low hb _) ((hK.high _).low hb _)
        (by rw [show 18*4^3 = 1152 by norm_num];exact Nat.mod_lt _ Q) (by rw [show 18*4^3 = 1152 by norm_num];exact Nat.mod_lt _ Q)
      rw [show 18*4^3 = 1152 by norm_num] at g
      refine ⟨_,by rw [s₁,add_assoc],?_⟩
      rw [show 1152*(n+1) = 1152+1152*n by ring,add_mul]
      refine Got.join ?_ ?_
      · refine Got.congr (h:=H/R7^(1152*n)) (k:=K/R7^(1152*n)) g rfl rfl
      · refine Got.congr (h:=H) (k:=K) ?_ (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm
        obtain ⟨p,p₁,p₂,p₃,p₄⟩ := s₂
        exact ⟨p,p₁,p₂,by rw [p₃,cnv_mod],by rw [p₄,cnv_mod]⟩
    · have hz := Nat.eq_of_beq_eq_true hz
      subst hz
      refine ⟨0,?_,Got.zero ..⟩
      rw [show TL H K (n+1) = Tr 3 (H/R7^(1152*n)%R7^1152) (K/R7^(1152*n)%R7^1152) :: TL H K n from rfl,sq_cons];rfl

/-- The two cells `j` of `r*H` and `r*K`. -/
noncomputable def cellsG {α : Type} (Bf : ℕ → ℕ) (Rf : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (Sf : ℕ → ℕ → ℕ → ℕ) (yf tf : ℕ → ℕ) (r j : ℕ) (f : ℕ → ℕ → α) : α :=
  BW.force (Bf j) fun B => BW.force (Rf r B j) fun R => BW.force m fun m => BW.force (Sf m B R) fun s => BW.force (yf s) fun y => BW.force (tf s) fun t => f y t
theorem cellsG_eq {α : Type} (Bf : ℕ → ℕ) (Rf : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (Sf : ℕ → ℕ → ℕ → ℕ) (yf tf : ℕ → ℕ) (r j : ℕ) (f : ℕ → ℕ → α) :
    cellsG Bf Rf m Sf yf tf r j f = f (yf (Sf m (Bf j) (Rf r (Bf j) j))) (tf (Sf m (Bf j) (Rf r (Bf j) j))) := rfl
noncomputable def cells {α : Type} (T : ℕ) (L : List BT) (r j : ℕ) (f : ℕ → ℕ → α) : α :=
  cellsG (fun j => Nat.succ (Nat.div j 1152)) (fun r B j => Nat.shiftLeft r (Nat.mul 2752 (Nat.sub (Nat.mul 1152 B) (Nat.succ j)))) (Nat.sub (Nat.shiftLeft 1 3170304) 1)
    (fun m B R => sq m (dr (Nat.sub T B) L) R 0) (fun s => Nat.land (Nat.shiftRight s 46784) (Nat.sub (Nat.shiftLeft 1 2752) 1))
    (fun s => Nat.land (Nat.shiftRight s 96320) (Nat.sub (Nat.shiftLeft 1 2752) 1)) r j f
theorem mask_one : Nat.sub (Nat.shiftLeft 1 2752) 1 = R7^1-1 := by have := mask_eq 1;rwa [mul_one] at this
theorem mask_tree : Nat.sub (Nat.shiftLeft 1 3170304) 1 = R7^1152-1 := by rw [show (3170304:ℕ) = 2752*1152 by norm_num];exact mask_eq _
theorem shr_17 (s : ℕ) : Nat.shiftRight s 46784 = s/R7^17 := by rw [show (46784:ℕ) = 2752*17 by norm_num];exact shr_eq _ _
theorem shr_35 (s : ℕ) : Nat.shiftRight s 96320 = s/R7^35 := by rw [show (96320:ℕ) = 2752*35 by norm_num];exact shr_eq _ _
theorem cells_unf {α : Type} (T : ℕ) (L : List BT) (r j : ℕ) (f : ℕ → ℕ → α) : cells T L r j f =
      (fun s => f (dg s 17) (dg s 35)) (sq (R7^1152-1) (dr (T-(j/1152+1)) L) (r*R7^(1152*(j/1152+1)-(j+1))) 0) := by
  unfold cells
  rw [cellsG_eq,mask_tree]
  simp only [mask_one,land_mask,shr_17,shr_35]
  simp only [pow_one]
  rw [show Nat.shiftLeft r (Nat.mul 2752 (Nat.sub (Nat.mul 1152 (Nat.succ (Nat.div j 1152))) (Nat.succ j))) = r*R7^(1152*(j/1152+1)-(j+1)) from shl_eq r _]
  rfl
theorem small_mul {a r : ℕ} (ha : 0 < a) (hr : Small a r) (n : ℕ) : Small a (r*R7^n) := by
  intro i
  rcases Nat.lt_or_ge i n with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show r*R7^(i+d+1) = R7^i*(R7*(r*R7^d)) by ring,Nat.mul_div_cancel_left _ (pow_pos R7_pos i),Nat.mul_mod_right]
    exact ha
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos R7_pos n)]
    exact hr d
theorem bound_a {B : ℕ} (hB : B ≤ 16) : 1152*B*(2*(2^448*2^2256)) < R7 := by
  refine (Nat.mul_le_mul_right _ (show 1152*B ≤ 2^15 from (Nat.mul_le_mul_left 1152 hB).trans (by norm_num))).trans_lt ?_
  unfold R7 slot
  rw [←pow_add,←pow_succ',←pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
theorem bound_b : 8192*(2^448*2^2256) < R7 := by
  unfold R7 slot
  rw [show 8192 = 2^13 by norm_num,←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
theorem place {j T : ℕ} (hj : j < 1152*T) : ∃ B d, B = j/1152+1 ∧ B ≤ T ∧ 1152*B = d+(j+1) :=
  ⟨j/1152+1,1152*(j/1152+1)-(j+1),rfl,by omega,by omega⟩
theorem cells_eq {α : Type} {r H K j T : ℕ} (hT : T ≤ 16) (hr : Small (2^448) r) (lr : r < R7^8192) (hH : Small (2^2256) H) (hK : Small (2^2256) K)
    (hj : j < 1152*T) (f : ℕ → ℕ → α) : cells T (TL H K T) r j f = f (dg (r*H) j) (dg (r*K) j) := by
  obtain ⟨B,d,hB,hB',hd⟩ := place hj
  obtain ⟨s,s₁,p,p₁,p₂,p₃,p₄⟩ := sq_ok (a:=2^448) (b:=2^2256) (by positivity) (by positivity) hH hK B (r*R7^d) 0 (small_mul (by positivity) hr d)
  have e := cells_unf T (TL H K T) r j f
  have t : dr (T-B) (TL H K T) = TL H K B := by
    have := dr_eq H K B (T-B)
    rwa [Nat.sub_add_cancel hB'] at this
  rw [e,←hB,t,hd,Nat.add_sub_cancel,s₁,zero_add]
  dsimp only
  have C : ∀ i, p.coeff i < R7 := by
    intro i
    exact (p₂ i).trans_lt (bound_a (hB'.trans hT))
  have shift : ∀ x, cnv (r*R7^d) x (1152*B) = cnv r x (j+1) := by
    intro x
    rw [hd,cnv_split,Nat.mul_mod_left,cnv_zero,zero_add,Nat.mul_div_cancel _ (pow_pos R7_pos d),cnv_mod]
  have fin : ∀ {x}, Small (2^2256) x → dg (r*x) j = cnv r x (j+1) := by
    intro x hx
    exact dg_mul fun i => (cnv_le hr hx lr i).trans_lt bound_b
  have g₁ := eval_dg 17 p C
  have g₂ := eval_dg 35 p C
  rw [p₁,p₃,shift,←fin hH] at g₁
  rw [p₁,p₄,shift,←fin hK] at g₂
  change f (dg s 17) (dg s 35) = _
  rw [g₁,g₂]

/-! ### The rays of a block -/
def chargeC (p : RayRow) (y t : ℕ) : ℤ :=
  if p.q then
    let g := 2*135*(unit430:Int)^2*linear7 p.u y +
              (unit430:Int)*square7 p.u t - (8100*(unit430:Int)+p.u*135)*square7 p.u y
    (p.u-p.x)/25+g/(2*135^2*(unit430:Int)^3)
  else
    (p.u-p.x)^2/(25*(unit430:Int))+square7 p.u y/(135*(unit430:Int)^2)

theorem masked_dg (r x j : ℕ) : maskedCell7 r x j = dg (r*x) j := by
  rw [show maskedCell7 r x j = cell7 (Nat.mul r x) j from Window.maskedCell7_eq r x j,cell7_eq]
  change (r*x) >>> (2752*j) % R7 = _
  rw [Nat.shiftRight_eq_div_pow,R7_val]
  rfl
theorem chargeC_eq (p : RayRow) (r H K : ℕ) :
    chargeC p (dg (r*H) (18204-anchor7 p)) (dg (r*K) (18204-anchor7 p)) = maskedCharge7 p r H K := by
  unfold chargeC maskedCharge7
  dsimp only
  rw [masked_dg,masked_dg]

noncomputable def raysG (A Q T : Pair → ℕ) (S : ℕ → ℕ → Bool) (C : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (E : Pair → ℕ → ℕ → ℕ → Bool) (J : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (f : ℕ → Bool) (l : List Pair) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) f (fun x _ ih v =>
    BW.force (A x) fun r => BW.force (Q x) fun q => BW.force (J q) fun j =>
      cond (S r j) (C r j fun y t => cond (E x q y t) (BW.force (Nat.add v (D (Nat.mul r (T x)) q)) ih) false) false) l
theorem raysG_cons (A Q T : Pair → ℕ) (S : ℕ → ℕ → Bool) (C : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (E : Pair → ℕ → ℕ → ℕ → Bool) (J : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (f : ℕ → Bool) (x : Pair) (l : List Pair) (v : ℕ) : raysG A Q T S C E J D f (x::l) v =
      cond (S (A x) (J (Q x))) (C (A x) (J (Q x)) fun y t => cond (E x (Q x) y t) (raysG A Q T S C E J D f l (Nat.add v (D (Nat.mul (A x) (T x)) (Q x)))) false) false := rfl
/-- The cell lies in the table and the ribbon has small cells. -/
noncomputable def okR (T r j : ℕ) : Bool := cond (Nat.blt j (Nat.mul 1152 T)) (smallB 448 13 r) false
/-- The rays `xs`; the density is added to `v` with origin `o`. -/
noncomputable def rays (c o s T : ℕ) (L : List BT) (f : ℕ → Bool) (l : List Pair) : ℕ → Bool :=
  raysG (fun x => rib c x.1.a x.1.b x.1.d x.1.e) (fun x => anchor7 x.1) (fun x => tag7 x.1) (fun r j => okR T r j) (fun r j k => cells T L r j k)
    (fun x q y t => inDomain7 x.1 && Nat.ble s q && chargeC x.1 y t == x.1.target && inDomain7 (second x) && chargeC (second x) y t == x.2)
    (fun q => Nat.sub 18204 q) (fun w q => Nat.shiftLeft w (Nat.mul 2752 (Nat.sub q o))) f l

theorem cond_and {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all

theorem rays_fst (c H K s : ℕ) (xs : List Pair) : ∀ v : ℕ,
    (xs.map Prod.fst).foldl (fun v p => v + slide7 (rawPulse c p * tag7 p) (anchor7 p - s)) v = v + (paired c H K s xs).1 := by
  induction xs with
  | nil => intro v;rfl
  | cons x xs ih =>
    intro v
    rw [List.map_cons,List.foldl_cons,ih]
    change _ = v+(slide7 (Nat.mul (unrollRibbon c x.1.a x.1.b x.1.d x.1.e) (tag7 x.1)) (Nat.sub (anchor7 x.1) s) + (paired c H K s xs).1)
    rw [show unrollRibbon c x.1.a x.1.b x.1.d x.1.e = rawPulse c x.1 from Window.unrollRibbon_eq ..]
    exact add_assoc _ _ _


theorem rays_cons (c o s T : ℕ) (L : List BT) (f : ℕ → Bool) (x : Pair) (xs : List Pair) (v : ℕ) : rays c o s T L f (x::xs) v =
    cond (okR T (rib c x.1.a x.1.b x.1.d x.1.e) (Nat.sub 18204 (anchor7 x.1))) (cells T L (rib c x.1.a x.1.b x.1.d x.1.e) (Nat.sub 18204 (anchor7 x.1)) fun y t =>
      cond (inDomain7 x.1 && Nat.ble s (anchor7 x.1) && chargeC x.1 y t == x.1.target && inDomain7 (second x) && chargeC (second x) y t == x.2)
        (rays c o s T L f xs (Nat.add v (Nat.shiftLeft (Nat.mul (rib c x.1.a x.1.b x.1.d x.1.e) (tag7 x.1)) (Nat.mul 2752 (Nat.sub (anchor7 x.1) o))))) false) false := by
  unfold rays
  exact raysG_cons _ _ _ _ _ _ _ _ f x xs v
theorem okR_ok {T r j : ℕ} (h : okR T r j = true) : j < 1152*T ∧ Small (2^448) r ∧ r < R7^8192 := by
  obtain ⟨a,b⟩ := cond_and h
  obtain ⟨b,c⟩ := small_ok (by norm_num) b
  exact ⟨Nat.blt_eq.mp a,b,by rwa [show 2^13 = 8192 by norm_num] at c⟩
theorem rays_ok {c o s H K T : ℕ} (hT : T ≤ 16) (hH : Small (2^2256) H) (hK : Small (2^2256) K) (ho : o ≤ s) {f : ℕ → Bool} :
    ∀ (xs : List Pair) (v : ℕ), rays c o s T (TL H K T) f xs v = true →
      (paired c H K s xs).2 = true ∧ ∃ m, f (v+m) = true ∧ m*R7^o = (paired c H K s xs).1*R7^s
  | [],v,h => ⟨rfl,0,h,by change 0*_ = 0*_;rw [zero_mul,zero_mul]⟩
  | x::xs,v,h => by
    rw [rays_cons] at h
    rw [rib_eq] at h
    set r := unrollRibbon c x.1.a x.1.b x.1.d x.1.e with hr
    obtain ⟨g₁,h⟩ := cond_and h
    obtain ⟨g₀,g₁,g₂⟩ := okR_ok g₁
    rw [cells_eq hT g₁ g₂ hH hK g₀,show Nat.sub 18204 (anchor7 x.1) = 18204-anchor7 x.1 from rfl] at h
    obtain ⟨h₁,h₂⟩ := cond_and h
    have c₂ := chargeC_eq (second x) r H K
    change chargeC (second x) (dg (r*H) (18204-anchor7 x.1)) (dg (r*K) (18204-anchor7 x.1)) = _ at c₂
    rw [chargeC_eq,c₂] at h₁
    obtain ⟨i₁,m,i₂,i₃⟩ := rays_ok hT hH hK ho xs _ h₂
    have ha : s ≤ anchor7 x.1 := by
      simp only [Bool.and_eq_true] at h₁
      exact Nat.le_of_ble_eq_true h₁.1.1.1.2
    refine ⟨?_,_,by rw [Nat.add_eq,add_assoc] at i₂;exact i₂,?_⟩
    · change (inDomain7 x.1 && Nat.ble s (anchor7 x.1) && maskedCharge7 x.1 r H K == x.1.target &&
        inDomain7 (second x) && maskedCharge7 (second x) r H K == x.2 && (paired c H K s xs).2) = true
      rw [h₁,i₁];rfl
    · change _ = (slide7 (r*tag7 x.1) (anchor7 x.1-s)+(paired c H K s xs).1)*R7^s
      rw [add_mul,add_mul,←i₃,shl_mul,Nat.mul_eq,Nat.sub_eq,slide7_eq,mul_assoc,mul_assoc (r*tag7 x.1),←pow_add,←pow_add,Nat.sub_add_cancel ha,
        Nat.sub_add_cancel (ho.trans ha)]

/-- One row without a partner. -/
noncomputable def lone (c o T : ℕ) (L : List BT) (f : ℕ → Bool) (l : List Pair) : ℕ → Bool :=
  raysG (fun x => rib c x.1.a x.1.b x.1.d x.1.e) (fun x => anchor7 x.1) (fun x => tag7 x.1) (fun r j => okR T r j) (fun r j k => cells T L r j k)
    (fun x q y t => inDomain7 x.1 && Nat.ble o q && chargeC x.1 y t == x.1.target)
    (fun q => Nat.sub 18204 q) (fun w q => Nat.shiftLeft w (Nat.mul 2752 (Nat.sub q o))) f l
theorem charge7_dg (p : RayRow) (r H K : ℕ) : charge7 p r H K = maskedCharge7 p r H K := (Window.maskedCharge7_eq p r H K).symm
theorem lone_ok {c o H K e T : ℕ} (hT : T ≤ 16) (hH : Small (2^2256) H) (hK : Small (2^2256) K) {p : RayRow} {t : ℤ}
    (h : lone c o T (TL H K T) (fun v => Nat.beq v e) [(p,t)] 0 = true) : acc7 c H K o [p] = (e,true) := by
  unfold lone at h
  rw [raysG_cons] at h
  dsimp only at h
  rw [rib_eq] at h
  set r := unrollRibbon c p.a p.b p.d p.e with hr
  have rp : rawPulse c p = r := (Window.unrollRibbon_eq ..).symm
  obtain ⟨g₁,h⟩ := cond_and h
  obtain ⟨g₀,g₁,g₂⟩ := okR_ok g₁
  rw [cells_eq hT g₁ g₂ hH hK g₀,show Nat.sub 18204 (anchor7 p) = 18204-anchor7 p from rfl] at h
  obtain ⟨h₁,h₂⟩ := cond_and h
  rw [chargeC_eq,←charge7_dg] at h₁
  have h₂ : Nat.add 0 (Nat.shiftLeft (Nat.mul r (tag7 p)) (Nat.mul 2752 (Nat.sub (anchor7 p) o))) = e := Nat.eq_of_beq_eq_true h₂
  rw [Nat.add_eq,zero_add] at h₂
  refine Prod.ext ?_ ?_
  · change slide7 (Nat.mul (rawPulse c p) (tag7 p)) (Nat.sub (anchor7 p) o)+0 = e
    rw [rp,add_zero]
    exact h₂
  · change (inDomain7 p && Nat.ble o (anchor7 p) && charge7 p (rawPulse c p) H K == p.target && true) = true
    rw [rp,h₁];rfl

/-- Several groups of rays. -/
noncomputable def groups (c o T : ℕ) (L : List BT) (e : ℕ) : List (ℕ × List Pair) → ℕ → Bool
  | [],v => Nat.beq v e
  | g::gs,v => cond (Nat.ble o g.1) (rays c o g.1 T L (groups c o T L e gs) g.2 v) false
def mass (c s : ℕ) (xs : List Pair) : ℕ := (xs.map Prod.fst).foldl (fun v p => v + slide7 (rawPulse c p * tag7 p) (anchor7 p - s)) 0
theorem groups_ok {c o H K e T : ℕ} (hT : T ≤ 16) (hH : Small (2^2256) H) (hK : Small (2^2256) K) : ∀ (l : List (ℕ × List Pair)) (v : ℕ),
    groups c o T (TL H K T) e l v = true → (∀ g ∈ l, paired c H K g.1 g.2 = (mass c g.1 g.2,true)) ∧
      v*R7^o+(l.map fun g => slide7 (mass c g.1 g.2) g.1).sum = e*R7^o
  | [],v,h => ⟨fun _ h => absurd h List.not_mem_nil,by
      have h : v = e := Nat.eq_of_beq_eq_true h
      rw [h,List.map_nil,List.sum_nil,add_zero]⟩
  | g::gs,v,h => by
    obtain ⟨h₁,h₂⟩ := cond_and (show cond (Nat.ble o g.1) (rays c o g.1 T (TL H K T) (groups c o T (TL H K T) e gs) g.2 v) false = true from h)
    obtain ⟨i₁,m,i₂,i₃⟩ := rays_ok hT hH hK (Nat.le_of_ble_eq_true h₁) g.2 v h₂
    obtain ⟨j₁,j₂⟩ := groups_ok hT hH hK gs _ i₂
    have k : (paired c H K g.1 g.2).1 = mass c g.1 g.2 := by
      have := rays_fst c H K g.1 g.2 0
      rw [zero_add] at this
      exact this.symm
    refine ⟨fun x hx => ?_,?_⟩
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact Prod.ext k i₁
      · exact j₁ x hx
    · rw [List.map_cons,List.sum_cons,slide7_eq,←k,←i₃,←add_assoc,←add_mul]
      exact j₂

end Wits.Gaussian.V14.Phase.Light.Mid
namespace Wits.Gaussian.V14.Phase.Light.Packed
theorem small_H : Mid.Small (2^2256) H := by
  rw [←HM_eq];exact (Mid.small_ok (a:=2256) (k:=14) (by norm_num) (by decide +kernel)).1
theorem small_K : Mid.Small (2^2256) K := (Mid.small_ok (a:=2256) (k:=14) (by norm_num) (by decide +kernel)).1
/-- The groups `l` of rays, with total density `e` at origin `o`; the table has the blocks `z ≤ i < z+n`. -/
noncomputable def many (z n o e : ℕ) (l : List (ℕ × List Pair)) : Bool :=
  cond (Nat.ble (Nat.add z n) 16) (BW.force HM fun H => BW.force K fun K => Mid.ts H K z n fun L => BW.force e fun e => BW.force (Nat.add z n) fun T =>
    Mid.groups cooling o T L e l 0) false
theorem many_ok {z n o e : ℕ} {l : List (ℕ × List Pair)} (h : many z n o e l = true) :
    (∀ g ∈ l, paired cooling H K g.1 g.2 = (Mid.mass cooling g.1 g.2,true)) ∧ (l.map fun g => slide7 (Mid.mass cooling g.1 g.2) g.1).sum = slide7 e o := by
  unfold many at h
  obtain ⟨t,h⟩ := Mid.cond_and h
  have t : z+n ≤ 16 := Nat.le_of_ble_eq_true t
  rw [BW.force_eq,BW.force_eq,HM_eq,Mid.ts_eq,BW.force_eq,BW.force_eq] at h
  obtain ⟨a,b⟩ := Mid.groups_ok t small_H small_K l 0 h
  rw [Nat.zero_mul,zero_add] at b
  exact ⟨a,by rw [b,slide7_eq]⟩
/-- Several blocks, each with its own origin and density. -/
noncomputable def blocks (T : ℕ) (L : List Mid.BT) (l : List (ℕ × ℕ × List Pair)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun g _ ih => cond (Mid.rays cooling g.1 g.1 T L (fun v => Nat.beq v g.2.1) g.2.2 0) ih false) l
theorem blocks_ok {T : ℕ} (hT : T ≤ 16) {l : List (ℕ × ℕ × List Pair)} (h : blocks T (Mid.TL H K T) l = true) : ∀ g ∈ l, paired cooling H K g.1 g.2.2 = (g.2.1,true) := by
  induction l with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons g gs ih =>
    obtain ⟨h₁,h₂⟩ := Mid.cond_and h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · obtain ⟨a,m,b,c⟩ := Mid.rays_ok hT small_H small_K le_rfl _ _ h₁
      have b := Nat.eq_of_beq_eq_true b
      rw [zero_add] at b
      rw [b] at c
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pow_pos Mid.R7_pos _) c).symm a
    · exact ih h₂ x hx
noncomputable def series (z n : ℕ) (l : List (ℕ × ℕ × List Pair)) : Bool :=
  BW.force HM fun H => BW.force K fun K => Mid.ts H K z n fun L => cond (Nat.ble (Nat.add z n) 16) (blocks (Nat.add z n) L l) false
theorem series_ok {z n : ℕ} {l : List (ℕ × ℕ × List Pair)} (h : series z n l = true) : ∀ g ∈ l, paired cooling H K g.1 g.2.2 = (g.2.1,true) := by
  unfold series at h
  rw [BW.force_eq,BW.force_eq,HM_eq,Mid.ts_eq] at h
  obtain ⟨t,h⟩ := Mid.cond_and h
  exact blocks_ok (Nat.le_of_ble_eq_true t) h
/-- The same with one single row `p` in addition. -/
noncomputable def seriesOne (z n : ℕ) (p : RayRow) (o e : ℕ) (l : List (ℕ × ℕ × List Pair)) : Bool :=
  BW.force HM fun H => BW.force K fun K => Mid.ts H K z n fun L => cond (Nat.ble (Nat.add z n) 16)
    (cond (blocks (Nat.add z n) L l) (Mid.lone cooling o (Nat.add z n) L (fun v => Nat.beq v e) [(p,0)] 0) false) false
theorem seriesOne_ok {z n : ℕ} {p : RayRow} {o e : ℕ} {l : List (ℕ × ℕ × List Pair)} (h : seriesOne z n p o e l = true) :
    acc7 cooling H K o [p] = (e,true) ∧ ∀ g ∈ l, paired cooling H K g.1 g.2.2 = (g.2.1,true) := by
  unfold seriesOne at h
  rw [BW.force_eq,BW.force_eq,HM_eq,Mid.ts_eq] at h
  obtain ⟨t,h⟩ := Mid.cond_and h
  have t : z+n ≤ 16 := Nat.le_of_ble_eq_true t
  obtain ⟨h₁,h₂⟩ := Mid.cond_and h
  exact ⟨Mid.lone_ok t small_H small_K h₂,blocks_ok t h₁⟩
theorem sum8 {a b c d e f g h t : ℕ} (k : [a,b,c,d,e,f,g,h].sum = t) : (((a+b)+(c+d))+((e+f)+(g+h))) = t := by
  rw [←k];simp only [List.sum_cons,List.sum_nil];ring
end Wits.Gaussian.V14.Phase.Light.Packed
end
