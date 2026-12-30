/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP98Pure005
public import WitsBenchmark.V14CP98Proof002_T

public import WitsBenchmark.V14CP98Slab


/- Source module: V14CP98LaneBase -/
@[expose] public section

/- V14FitPathLane -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {i n x y m : ℕ}

theorem equal : modulus = base^1203 := by decide +kernel

theorem constant (c : ℕ) : pack (fun _ => c) 1203 = c*ones := by
  have ha (k : ℕ) : pack (fun _ => 1) k * (base-1) + 1 = base^k := by
    induction k with
    | zero => simp [pack,run]
    | succ k ih =>
      rw [expand,Finset.sum_range_succ,one_mul,←expand,pow_succ]
      change _ * 18446744073709551615 + 1 = base^k*18446744073709551616
      change _ * 18446744073709551615 + 1 = base^k at ih
      grind
  have hb : ones = pack (fun _ => 1) 1203 := by
    rw [ones,equal,
      ←ha,Nat.add_sub_cancel,show 2^64-1 = base-1 from rfl,
      Nat.mul_div_cancel _ (by decide : 0 < base-1)]
  rw [hb,expand,expand,Finset.mul_sum]
  simp only [one_mul]

theorem bounded (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) : pack f 1203 < modulus := by
  rw [expand,equal]
  exact size f (fun i hi => hf i (Finset.mem_range.mp hi))

theorem unpack (x n : ℕ) : pack (read x) n = x % base^n := by
  induction n with
  | zero => simp [pack,run,Nat.mod_one]
  | succ n ih =>
    rw [pack,run,←pack,ih,pow_succ,Nat.mod_mul,digits,Nat.shiftLeft_eq,
      mul_comm (_ % base),base,pow_mul]

theorem reconstruct (hx : x < modulus) : pack (read x) 1203 = x := by
  rw [unpack,Nat.mod_eq_of_lt]
  exact hx.trans_eq equal

theorem bit (x i : ℕ) : x.testBit (64*i+63) = (read x i).testBit 63 := by
  rw [Pool.read,base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem get (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) (hi : i < 1203) :
    read (pack f 1203) i = f i := by
  rw [expand,extract _ (fun i hi => hf i (Finset.mem_range.mp hi)) hi]

theorem mask_bit (hi : i < 1203) : mask.testBit (64*i+63) = true := by
  rw [bit,mask,←constant,get _ (fun _ _ => by decide) hi]
  exact Nat.testBit_two_pow_self

theorem safe (hx : Small x) (hi : i < 1203) : read x i < top := by
  have he := congrArg (fun n : ℕ => n.testBit (64*i+63)) hx.2
  try dsimp only at he
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,Nat.zero_testBit,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at he
  have ht : read x i < base := Nat.mod_lt _ (by decide : 0 < base)
  change read x i / 9223372036854775808 % 2 ≠ 1 at he
  change read x i < 18446744073709551616 at ht
  change read x i < 9223372036854775808
  omega

theorem plus (f g : ℕ → ℕ) (n : ℕ) :
    pack (fun i => f i + g i) n = pack f n + pack g n := by
  simp only [expand,add_mul,Finset.sum_add_distrib]

theorem invert (hx : Small x) :
    mask-x = pack (fun i => top-read x i) 1203 := by
  have he : pack (fun i => top-read x i) 1203 + pack (read x) 1203 = mask := by
    rw [←plus,mask,←constant,expand,expand]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (safe hx (Finset.mem_range.mp hj)).le))
  rw [reconstruct hx.1] at he
  rw [←he,Nat.add_sub_cancel]

theorem compare (hy : Small y) {f : ℕ → ℕ} (hf : ∀ i < 1203, f i < top)
    (h : test (pack f 1203) y = true) (hi : i < 1203) : read y i ≤ f i := by
  rw [test,beq_iff_eq] at h
  have he := congrArg (fun n : ℕ => n.testBit (64*i+63)) h
  try dsimp only at he
  have hb (k : ℕ) (hk : k < 1203) : top-read y k+f k < base :=
    lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (hf k hk)) (by decide)
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,invert hy,←plus,get _ hb hi] at he
  have h1 := safe hy hi
  have h2 : top ≤ top-read y i+f i := by
    by_contra! hc
    rw [Nat.testBit_lt_two_pow hc] at he
    contradiction
  omega

theorem le (hx : Small x) (hy : Small y) (h : test x y = true) (hi : i < 1203) :
    read y i ≤ read x i :=
  compare hy (fun _ k => safe hx k) (by rw [reconstruct hx.1];exact h) hi

theorem small (h : limit x m = true) : Small x := by
  rw [limit,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1⟩

theorem bound (hm : m < 2^63) (h : limit x m = true) (hi : i < 1203) : read x i ≤ m := by
  have hx := small h
  rw [limit,decide_eq_true_eq] at h
  exact compare (f:=fun _ => m) hx (fun _ _ => hm) (by rw [constant];exact h.2.2) hi

end Wits.Gaussian.V14.FitPath.Lane
end


/- V14FitPathLaneCalc -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 1700000
set_option Elab.async false
variable {i n x y m : ℕ}

theorem reduced (x : ℕ) (hi : i < 1203) : read (x % base^1203) i = read x i := by
  rw [chunk,chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow base (show i+1 ≤ 1203 from hi))]

theorem add (h : ∀ i < 1203, read x i + read y i < base) (hi : i < 1203) :
    read (x+y) i = read x i + read y i := by
  rw [← reduced _ hi,Nat.add_mod,←unpack x,←unpack y,←plus,reduced _ hi]
  exact get _ h hi

theorem scale (f : ℕ → ℕ) (m n : ℕ) : pack (fun i => m * f i) n = m * pack f n := by
  simp only [expand,Finset.mul_sum,mul_assoc]

theorem mul (h : ∀ i < 1203, m*read x i < base) (hi : i < 1203) :
    read (m*x) i = m*read x i := by
  rw [← reduced _ hi,← Nat.mul_mod_mod,←unpack x,←scale,reduced _ hi]
  exact get _ h hi

theorem sub (h : ∀ i < 1203, read y i ≤ read x i) (hy : y < modulus) (hi : i < 1203) :
    read (x-y) i = read x i - read y i := by
  let f := fun i => read x i - read y i
  have he : pack f 1203 + pack (read y) 1203 = pack (read x) 1203 := by
    rw [←plus,expand,expand]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (h j (Finset.mem_range.mp hj))))
  rw [reconstruct hy,unpack] at he
  have hm := Nat.mod_add_div x (base^1203)
  have hx : x-y = pack f 1203 + base^1203*(x/base^1203) := by omega
  rw [hx,←reduced _ hi,Nat.add_mul_mod_self_left,reduced _ hi]
  exact get f (fun k _ => lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))) hi

theorem shift (x k i : ℕ) : read (x >>> (64*k)) i = read x (k+i) := by
  rw [Pool.read,Pool.read,mul_add,Nat.shiftRight_add]

theorem lift (x k i : ℕ) : read (x <<< (64*k)) (k+i) = read x i := by
  rw [digits,digits,Nat.shiftLeft_eq,base,pow_mul,pow_add,mul_comm x,
    Nat.mul_div_mul_left _ _ (pow_pos (by decide) _)]

theorem blank {k : ℕ} (x : ℕ) (hi : i < k) : read (x <<< (64*k)) i = 0 := by
  rw [chunk,Nat.shiftLeft_eq,base,pow_mul,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _),Nat.zero_div]

theorem same (hm : m < base) (hi : i < 1203) : read (m*ones) i = m := by
  rw [←constant,get _ (fun _ _ => hm) hi]

end Wits.Gaussian.V14.FitPath.Lane
end


/- V14ChainGallopWideWeave -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem narrow_and (x y i : ℕ) :
    Pool.read (x &&& y) i = (Pool.read x i &&& Pool.read y i) := by
  simp only [Pool.read,Pool.base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem narrow_or (x y i : ℕ) :
    Pool.read (x ||| y) i = (Pool.read x i ||| Pool.read y i) := by
  simp only [Pool.read,Pool.base,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem low_mask (h i : ℕ) :
    Pool.read ((1 <<< (64*h))-1) i = if i < h then Pool.base-1 else 0 := by
  rw [Pool.read,Pool.base,Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  split
  · rw [Nat.testBit_two_pow_sub_one,Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [Nat.zero_testBit,Bool.eq_false_iff]
  intro hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  omega

theorem weave_read {h b : ℕ} (hb : b < h) (n a : ℕ) :
    Pool.read (weave h n) (2*h*a+b) = (if a < 2^n then Pool.base-1 else 0) ∧
    Pool.read (weave h n) (2*h*a+h+b) = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [weave,low_mask,pow_zero,if_neg (show ¬ 2*h*a+h+b < h by omega),and_true]
    by_cases ha : a = 0
    · subst a
      simp only [mul_zero,zero_add,if_pos hb,if_pos (show 0 < 1 by decide)]
    have ht : 2*h ≤ 2*h*a := Nat.le_mul_of_pos_right _ (by omega)
    rw [if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    rw [weave,narrow_or,narrow_or]
    by_cases ha : a < 2^n
    · have ht : 2*h*(a+1) ≤ 2*h*2^n := Nat.mul_le_mul_left _ ha
      rw [Nat.mul_succ] at ht
      rw [Lane.blank _ (show 2*h*a+b < 2*h*2^n by omega),
          Lane.blank _ (show 2*h*a+h+b < 2*h*2^n by omega),
          Nat.or_zero,Nat.or_zero,(ih a).1,(ih a).2,
          if_pos ha,pow_succ,if_pos (by omega)]
      exact ⟨rfl,rfl⟩
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
    rw [(ih _).1,(ih _).2,if_neg (by omega),Nat.zero_or,Nat.zero_or,
      show 2*h*(2^n+c)+b = 2*h*2^n+(2*h*c+b) by ring,
      show 2*h*(2^n+c)+h+b = 2*h*2^n+(2*h*c+h+b) by ring,
      Lane.lift,Lane.lift,(ih c).1,(ih c).2,pow_succ]
    constructor
    · split_ifs <;> first | rfl | omega
    rfl

end Wits.Gaussian.V14.FitPath.Affine.Wide
end


/- V14ChainGallopPSwap -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}

variable {h a b x t d : ℕ}

theorem xor_read (x y i : ℕ) :
    read (x ^^^ y) i = (read x i ^^^ read y i) := by
  simp only [Pool.read,base,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem trade_low (x : ℕ) (hb : b < h) (ha : a < 2^t) :
    read (trade x h t) (2*h*a+b) = read x (2*h*a+h+b) := by
  unfold trade
  try dsimp only
  rw [xor_read,Wide.narrow_and,(Wide.weave_read hb t a).1,if_pos ha,base,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show read _ _ < 2^64 from
      Nat.mod_lt _ (by decide : 0 < base)),xor_read,
    Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Lane.shift]
  congr 1
  omega

theorem trade_high (x : ℕ) (hb : b < h) :
    read (trade x h t) (2*h*a+h+b) = read x (2*h*a+b) := by
  unfold trade
  try dsimp only
  rw [xor_read,Wide.narrow_and,(Wide.weave_read hb t a).2,
    Nat.and_zero,Nat.zero_xor,show 2*h*a+h+b=h+(2*h*a+b) by omega,Lane.lift]

theorem step (hd : b < d) (hn : n ≤ 11) (ha : a < 2^(11-n)) (hi : i < 2^n) :
    read (turn x d n) (d*(2^n*a+i)+b) =
      read x (d*(2^n*a+(2^n-1-i))+b) := by
  induction n generalizing i a with
  | zero =>
    rw [pow_zero] at hi
    rw [turn,pow_zero,show i=0 by omega]
    rfl
  | succ n ih =>
    have h1 : a < 2^(10-n) := by rwa [show 10-n=11-(n+1) by omega]
    have h2 : 2*a+1 < 2^(11-n) := by
      rw [show 11-n=(10-n)+1 by omega,pow_succ]
      omega
    rw [turn,pow_succ']
    rw [pow_succ'] at hi
    by_cases h : i < 2^n
    · have hm : d*i+b < d*2^n := (Nat.add_lt_add_left hd _).trans_le (by
        rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ h)
      rw [show d*(2*2^n*a+i)+b=2*(d*2^n)*a+(d*i+b) by ring,trade_low _ hm h1,
        show 2*(d*2^n)*a+d*2^n+(d*i+b)=d*(2^n*(2*a+1)+i)+b by ring,
        ih (by omega) h2 h,show 2^n*(2*a+1)+(2^n-1-i)=2*2^n*a+(2*2^n-1-i) by
          rw [show 2^n*(2*a+1) = 2*2^n*a+2^n by ring]
          omega]
    have h' : i-2^n < 2^n := by omega
    have hm : d*(i-2^n)+b < d*2^n := (Nat.add_lt_add_left hd _).trans_le (by
      rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ h')
    rw [show d*(2*2^n*a+i)+b=2*(d*2^n)*a+d*2^n+(d*(i-2^n)+b) by
          rw [show 2*2^n*a+i=2*2^n*a+2^n+(i-2^n) by omega];ring,
        trade_high _ hm,
        show 2*(d*2^n)*a+(d*(i-2^n)+b)=d*(2^n*(2*a)+(i-2^n))+b by ring,
        ih (by omega) (by omega : 2*a < 2^(11-n)) h',
        show 2^n*(2*a)+(2^n-1-(i-2^n)) = 2*2^n*a+(2*2^n-1-i) by
          rw [show 2^n*(2*a)=2*2^n*a by ring];omega]

theorem mirror_low (x : ℕ) (hd : b < d) (hi : i ≤ 1200) :
    read (mirrorWord x d) (d*i+b) = read x (d*(1200-i)+b) := by
  have hp := step (x:=x) (i:=847+i) (a:=0) hd (by decide : 11 ≤ 11)
    (by decide) (by norm_num;omega)
  rw [mirrorWord,Lane.shift,show 847*d+(d*i+b)=d*(2^11*0+(847+i))+b by ring,hp]
  congr 2
  norm_num
  omega

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end


section
namespace Wits.Gaussian.V14.FitPath.Affine.Polar
variable {i : ℕ}
def source (i : ℕ) := if i=1201 then 700 else if i=1202 then 763 else i

theorem source_le (hi : i < 1203) : source i ≤ 1200 := by
  unfold source;split_ifs <;> omega

theorem source_base (hi : i ≤ 1200) : source i = i := by
  unfold source;split_ifs <;> omega

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98SlabLanes -/
@[expose] public section

/-! Reading the lanes of the rows of `V14CP98Slab`. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine Pool
set_option maxRecDepth 8800
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 270000
set_option linter.deprecated false
set_option Elab.async false
variable {x y a b i j n : ℕ}

theorem base_val : base = 18446744073709551616 := by decide
/-- all lanes at most `m` -/
def Ok (x m : ℕ) : Prop := x < Lane.modulus ∧ ∀ i < 1203, read x i ≤ m
theorem Ok.weaken (h : Ok x a) (hab : a ≤ b) : Ok x b := ⟨h.1,fun i hi => (h.2 i hi).trans hab⟩
theorem read_lt (x i : ℕ) : read x i < 18446744073709551616 := (Nat.mod_lt _ (by decide)).trans_eq base_val

theorem sum_lanes (hx : x < Lane.modulus) (hy : y < Lane.modulus)
    (h : ∀ i < 1203, read x i + read y i < 18446744073709551616) :
    x+y < Lane.modulus ∧ ∀ i < 1203, read (x+y) i = read x i + read y i := by
  have h' : ∀ i < 1203, read x i + read y i < base := by rw [base_val]; exact h
  refine ⟨?_,fun i hi => Lane.add h' hi⟩
  rw [← Lane.reconstruct hx,← Lane.reconstruct hy,← Lane.plus]
  exact Lane.bounded _ h'

theorem Ok.add (hx : Ok x a) (hy : Ok y b) (h : a+b < 18446744073709551616) : Ok (x+y) (a+b) := by
  obtain ⟨h1,h2⟩ := sum_lanes hx.1 hy.1 (fun i hi => (Nat.add_le_add (hx.2 i hi) (hy.2 i hi)).trans_lt h)
  exact ⟨h1,fun i hi => (h2 i hi).trans_le (Nat.add_le_add (hx.2 i hi) (hy.2 i hi))⟩
theorem Ok.add_read (hx : Ok x a) (hy : Ok y b) (h : a+b < 18446744073709551616) (hi : i < 1203) :
    read (x+y) i = read x i + read y i :=
  (sum_lanes hx.1 hy.1 (fun i hi => (Nat.add_le_add (hx.2 i hi) (hy.2 i hi)).trans_lt h)).2 i hi

theorem Ok.mul_read {c : ℕ} (hx : Ok x a) (h : c*a < 18446744073709551616) (hi : i < 1203) :
    read (c*x) i = c*read x i :=
  Lane.mul (fun j hj => ((Nat.mul_le_mul_left c (hx.2 j hj)).trans_lt h).trans_eq base_val.symm) hi
theorem Ok.mul {c : ℕ} (hx : Ok x a) (h : c*a < 18446744073709551616) : Ok (c*x) (c*a) := by
  refine ⟨?_,fun i hi => (hx.mul_read h hi).trans_le (Nat.mul_le_mul_left c (hx.2 i hi))⟩
  rw [← Lane.reconstruct hx.1,← Lane.scale]
  exact Lane.bounded _ (fun j hj => ((Nat.mul_le_mul_left c (hx.2 j hj)).trans_lt h).trans_eq base_val.symm)

theorem ok_same {c : ℕ} (hc : c < 18446744073709551616) : Ok (c*Lane.ones) c := by
  rw [← base_val] at hc
  refine ⟨?_,fun i hi => (Lane.same hc hi).le⟩
  rw [← Lane.constant]; exact Lane.bounded _ (fun _ _ => hc)
theorem same_read {c : ℕ} (hc : c < 18446744073709551616) (hi : i < 1203) : read (c*Lane.ones) i = c :=
  Lane.same (hc.trans_eq base_val.symm) hi

theorem Ok.sub_read (hx : Ok x a) (hy : y < Lane.modulus) (h : ∀ i < 1203, read y i ≤ read x i) (hi : i < 1203) :
    read (x-y) i = read x i - read y i := Lane.sub h hy hi
theorem Ok.sub (hx : Ok x a) (hy : y < Lane.modulus) (h : ∀ i < 1203, read y i ≤ read x i) : Ok (x-y) a :=
  ⟨(Nat.sub_le _ _).trans_lt hx.1,fun i hi => (Lane.sub h hy hi).trans_le ((Nat.sub_le _ _).trans (hx.2 i hi))⟩

theorem and_read (x y i : ℕ) : read (x &&& y) i = (read x i &&& read y i) := by
  rw [Pool.read,Pool.read,Pool.read,base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem ok_top : Ok top 9223372036854775808 := by
  have h := ok_same (show 9223372036854775808 < 18446744073709551616 by decide)
  exact h
theorem top_read (hi : i < 1203) : read top i = 9223372036854775808 :=
  same_read (show 9223372036854775808 < 18446744073709551616 by decide) hi

theorem high_bit {v : ℕ} (h : v < 18446744073709551616) :
    v &&& 9223372036854775808 = if 9223372036854775808 ≤ v then 9223372036854775808 else 0 := by
  have e : (9223372036854775808:ℕ) = 2^63 := by norm_num
  have hb : v.testBit 63 = decide (9223372036854775808 ≤ v) := by
    rw [Nat.testBit_eq_decide_div_mod_eq,← e]
    exact decide_eq_decide.mpr (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,e,Nat.testBit_two_pow]
  by_cases hj : 63 = j
  · subst hj
    rw [hb,e]
    by_cases g : 2^63 ≤ v
    · rw [if_pos g,Nat.testBit_two_pow]; simp only [g,decide_true,Bool.and_self]
    · rw [if_neg g,Nat.zero_testBit]; simp only [g,decide_false,Bool.false_and]
  · split
    · rw [Nat.testBit_two_pow]; simp [hj]
    · rw [Nat.zero_testBit]; simp [hj]

theorem mn_all (hx : Ok x a) (hy : Ok y b) (ha : a < 9223372036854775808) (hb : b < 9223372036854775808)
    : Ok (mn x y) a ∧ ∀ i < 1203, read (mn x y) i = min (read x i) (read y i) := by
  let d := x+top-y
  let t := d &&& top
  let u := pack (fun i => if read y i ≤ read x i then 1 else 0) 1203
  have ub : ∀ i < 1203, (if read y i ≤ read x i then 1 else 0) < base := by
    intro i _; split <;> decide
  have ur : ∀ i < 1203, read u i = if read y i ≤ read x i then 1 else 0 := fun i hi => Lane.get _ ub hi
  have um : u < Lane.modulus := Lane.bounded _ ub
  have hs := hx.add ok_top (by omega)
  have hd : ∀ i < 1203, read d i = read x i + 9223372036854775808 - read y i := by
    intro i hi
    have e (j : ℕ) (hj : j < 1203) : read (x+top) j = read x j + 9223372036854775808 := by
      rw [hx.add_read ok_top (by omega) hj,top_read hj]
    rw [show d = x+top-y from rfl,hs.sub_read hy.1 (fun j hj => ?_) hi,e i hi]
    rw [e j hj]; have := hy.2 j hj; omega
  have ht : ∀ i < 1203, read t i = if read y i ≤ read x i then 9223372036854775808 else 0 := by
    intro i hi
    have h1 := hx.2 i hi; have h2 := hy.2 i hi
    rw [show t = d &&& top from rfl,and_read,top_read hi,high_bit (read_lt _ _),hd i hi]
    refine if_congr ?_ rfl rfl; omega
  have tt : t ≤ top := Nat.and_le_right
  have tm : t < Lane.modulus := tt.trans_lt ok_top.1
  have e : t = 2^63*u := by
    rw [← Lane.reconstruct tm,← Lane.reconstruct um,← Lane.scale,Pool.expand,Pool.expand]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [ht j hj,ur j hj]
    split <;> rfl
  have hsh : t >>> 63 = u := by
    rw [e,Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_cancel_left _ (by decide)
  have hm : ∀ i < 1203, read (t-u) i = if read y i ≤ read x i then 9223372036854775807 else 0 := by
    intro i hi
    rw [Lane.sub (fun j hj => ?_) um hi,ht i hi,ur i hi]
    · split <;> rfl
    rw [ht j hj,ur j hj]; split <;> decide
  have hl : ∀ i < 1203, read (d &&& (t-u)) i = read x i - read y i := by
    intro i hi
    have h1 := hx.2 i hi; have h2 := hy.2 i hi
    rw [and_read,hm i hi,hd i hi]
    split
    · rw [show (9223372036854775807:ℕ) = 2^63-1 by norm_num,Nat.and_two_pow_sub_one_eq_mod,show (2:ℕ)^63 = 9223372036854775808 by norm_num]
      omega
    · rw [Nat.and_zero]; omega
  have lm : d &&& (t-u) < Lane.modulus := Nat.and_le_right.trans_lt ((Nat.sub_le _ _).trans_lt tm)
  have eq : mn x y = x - (d &&& (t-u)) := by
    rw [← hsh]; rfl
  have key : ∀ i < 1203, read (mn x y) i = min (read x i) (read y i) := by
    intro i hi
    rw [eq,Lane.sub (fun j hj => ?_) lm hi,hl i hi]
    · omega
    rw [hl j hj]; exact Nat.sub_le _ _
  exact ⟨⟨by rw [eq]; exact (Nat.sub_le _ _).trans_lt hx.1,fun i hi => by rw [key i hi]; exact (min_le_left _ _).trans (hx.2 i hi)⟩,key⟩

theorem mn_ok (hx : Ok x a) (hy : Ok y a) (ha : a < 9223372036854775808) : Ok (mn x y) a := (mn_all hx hy ha ha).1
theorem mn_read (hx : Ok x a) (hy : Ok y b) (ha : a < 9223372036854775808) (hb : b < 9223372036854775808)
    (hi : i < 1203) : read (mn x y) i = min (read x i) (read y i) := (mn_all hx hy ha hb).2 i hi

theorem lo_succ (f : ℕ → ℕ) (n : ℕ) : lo f (n+1) = mn (lo f n) (f (n+1)) := rfl
theorem lo_ok {f : ℕ → ℕ} (ha : a < 9223372036854775808) (h : ∀ j ≤ n, Ok (f j) a) : Ok (lo f n) a := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [lo_succ]; exact mn_ok (ih fun j hj => h j (by omega)) (h _ le_rfl) ha
theorem lo_le {f : ℕ → ℕ} (ha : a < 9223372036854775808) (h : ∀ j ≤ n, Ok (f j) a) (hj : j ≤ n) (hi : i < 1203) :
    read (lo f n) i ≤ read (f j) i := by
  induction n with
  | zero => rw [Nat.le_zero.mp hj]; exact le_rfl
  | succ n ih =>
    have h' : ∀ j ≤ n, Ok (f j) a := fun j hj => h j (by omega)
    rw [lo_succ,mn_read (lo_ok ha h') (h _ le_rfl) ha ha hi]
    rcases Nat.lt_or_ge n j with g|g
    · rw [show j = n+1 by omega]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih h' g)

theorem mn4_ok {f : ℕ → ℕ} (ha : a < 9223372036854775808) (h : ∀ t < 4, Ok (f t) a) : Ok (mn4 f) a :=
  mn_ok (mn_ok (h 0 (by decide)) (h 1 (by decide)) ha) (mn_ok (h 2 (by decide)) (h 3 (by decide)) ha) ha
theorem mn4_le {f : ℕ → ℕ} (ha : a < 9223372036854775808) (h : ∀ t < 4, Ok (f t) a) {t : ℕ} (ht : t < 4) (hi : i < 1203) :
    read (mn4 f) i ≤ read (f t) i := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold mn4
  rw [mn_read (mn_ok h0 h1 ha) (mn_ok h2 h3 ha) ha ha hi,mn_read h0 h1 ha ha hi,mn_read h2 h3 ha ha hi]
  interval_cases t <;> omega

theorem mx_read (hx : Ok x a) (hy : Ok y a) (ha : a < 9223372036854775808) (hi : i < 1203) :
    read (mx x y) i = max (read x i) (read y i) ∧ Ok (mx x y) a := by
  have hm := mn_ok hx hy ha
  have hr := fun j (hj : j < 1203) => mn_read hx hy ha ha hj
  have hle : ∀ j < 1203, read (mn x y) j ≤ read y j := fun j hj => (hr j hj).trans_le (min_le_right _ _)
  have h1 := hy.sub hm.1 hle
  have h2 : ∀ j < 1203, read (mx x y) j = max (read x j) (read y j) := by
    intro j hj
    show read (x+(y-mn x y)) j = _
    rw [hx.add_read h1 (by omega) hj,hy.sub_read hm.1 hle hj,hr j hj]; omega
  refine ⟨h2 i hi,(hx.add h1 (by omega)).1,fun j hj => ?_⟩
  rw [h2 j hj]; exact max_le (hx.2 j hj) (hy.2 j hj)

/-! ### single lanes, cuts and shifts -/
theorem cell_eq (x j : ℕ) : cell x j = read x j := by
  show (x >>> (64*j)) &&& (2^64-1) = (x >>> (64*j)) % 2^64
  exact Nat.and_two_pow_sub_one_eq_mod _ 64
theorem modulus_pow : Lane.modulus = 2^(64*1203) := by
  show 1 <<< (64*1203) = _
  rw [Nat.shiftLeft_eq,one_mul]
theorem read_small {v : ℕ} (hv : v < 18446744073709551616) (i : ℕ) : read v i = if i = 0 then v else 0 := by
  unfold Pool.read
  rw [Nat.shiftRight_eq_div_pow]
  split
  · rename_i h; subst h; rw [Nat.mul_zero,pow_zero,Nat.div_one]; exact Nat.mod_eq_of_lt (hv.trans_eq base_val.symm)
  · rename_i h
    rw [Nat.div_eq_of_lt,Nat.zero_mod]
    exact hv.trans_le ((show 18446744073709551616 = 2^64 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem spot_read {v : ℕ} (hv : v < 18446744073709551616) (j i : ℕ) : read (spot v j) i = if i = j then v else 0 := by
  show read (v <<< (64*j)) i = _
  rcases Nat.lt_or_ge i j with h|h
  · rw [Lane.blank v h,if_neg (by omega)]
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Lane.lift,read_small hv]; simp
theorem spot_ok {v : ℕ} (hv : v ≤ a) (ha : a < 18446744073709551616) (hj : j < 1203) : Ok (spot v j) a := by
  refine ⟨?_,fun i _ => ?_⟩
  · show v <<< (64*j) < _
    rw [Nat.shiftLeft_eq,modulus_pow]
    calc v*2^(64*j) < 2^64*2^(64*j) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      _ = 2^(64+64*j) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [spot_read (hv.trans_lt ha)]; split <;> omega
theorem cut_read (x m : ℕ) (i : ℕ) : read (x &&& (2^(64*m)-1)) i = if i < m then read x i else 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold Pool.read
  split
  · rename_i h
    have e : 64*m = 64*i + (64*(m-i)) := by omega
    rw [e,pow_add,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show base ∣ 2^(64*(m-i)) from pow_dvd_pow 2 (by omega))]
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt,Nat.zero_mod]
    exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
theorem ones_cut (m : ℕ) : Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 m)) 1 = 2^(64*m)-1 := by
  show 1 <<< (64*m) - 1 = _
  rw [Nat.shiftLeft_eq,one_mul]
theorem body_eq : body = 2^(64*1201)-1 := ones_cut 1201
theorem full_eq (x : ℕ) : Nat.land x full = x % Lane.modulus := by
  show x &&& full = _
  rw [show full = 2^(64*1203)-1 from ones_cut 1203,Nat.and_two_pow_sub_one_eq_mod,modulus_pow]
theorem body_read (x : ℕ) (i : ℕ) : read (Nat.land x body) i = if i ≤ 1200 then read x i else 0 := by
  show read (x &&& body) i = _
  rw [body_eq,cut_read]
  exact if_congr (by omega) rfl rfl
theorem body_lt (x : ℕ) : Nat.land x body < Lane.modulus := by
  rw [show Nat.land x body = x &&& (2^(64*1201)-1) by rw [← body_eq]; rfl,Nat.and_two_pow_sub_one_eq_mod,modulus_pow]
  exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
theorem body_ok (h : ∀ i ≤ 1200, read x i ≤ a) : Ok (Nat.land x body) a :=
  ⟨body_lt x,fun i _ => by rw [body_read]; split <;> [exact h i ‹_›; exact Nat.zero_le _]⟩
theorem body_ok_of (h : ∀ i ≤ 1200, read (Nat.land x body) i ≤ a) : Ok (Nat.land x body) a :=
  ⟨body_lt x,fun i _ => by
    rcases Nat.lt_or_ge 1200 i with g|g
    · rw [body_read,if_neg (by omega)]; exact Nat.zero_le _
    · exact h i g⟩
theorem beyond (hx : x < Lane.modulus) (hi : 1203 ≤ i) : read x i = 0 := by
  unfold Pool.read
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt,Nat.zero_mod]
  exact hx.trans_le (modulus_pow.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem Ok.right (hx : Ok x a) (k : ℕ) : Ok (x >>> (64*k)) a :=
  ⟨(Nat.shiftRight_le _ _).trans_lt hx.1,fun i _ => by
    rw [Lane.shift]
    rcases Nat.lt_or_ge (k+i) 1203 with h|h
    · exact hx.2 _ h
    · rw [beyond hx.1 h]; exact Nat.zero_le _⟩

theorem dup_all (hx : ∀ i < 1203, read x i ≤ a) (ha : a < 9223372036854775808) :
    Ok (dup x) a ∧ ∀ i < 1203, read (dup x) i = read x (Polar.source i) := by
  have hb := body_ok (x:=x) (fun i hi => hx i (by omega))
  have h1 := hx 700 (by decide); have h2 := hx 763 (by decide)
  have g1 := spot_ok h1 (by omega) (show 1201 < 1203 by decide)
  have g2 := spot_ok h2 (by omega) (show 1202 < 1203 by decide)
  obtain ⟨m1,r1⟩ := sum_lanes g1.1 g2.1 (fun i hi => by
    rw [spot_read (by omega),spot_read (by omega)]; split <;> split <;> omega)
  have e : dup x = Nat.land x body + (spot (read x 700) 1201 + spot (read x 763) 1202) := by
    unfold dup; rw [cell_eq,cell_eq]; rfl
  obtain ⟨m2,r2⟩ := sum_lanes hb.1 m1 (fun i hi => by
    have := hx i hi
    rw [r1 i hi,body_read,spot_read (by omega),spot_read (by omega)]; split_ifs <;> omega)
  have key : ∀ i < 1203, read (dup x) i = read x (Polar.source i) := by
    intro i hi
    rw [e,r2 i hi,r1 i hi,body_read,spot_read (by omega),spot_read (by omega),Polar.source]
    split_ifs <;> first | omega | simp_all
  exact ⟨⟨by rw [e]; exact m2,fun i hi => by rw [key i hi]; exact hx _ (by have := Polar.source_le hi; omega)⟩,key⟩

theorem sw_all {p q : ℕ} (hx : Ok x a) (ha : a < 9223372036854775808) (hp : p < 1203) (hq : q < 1203) :
    Ok (sw x p q) a ∧ ∀ i < 1203, read (sw x p q) i = if i = p then read x q else read x i := by
  have h1 := hx.2 p hp; have h2 := hx.2 q hq
  have g1 := spot_ok h2 (by omega) hp
  have g2 := spot_ok h1 (by omega) hp
  have hs := hx.add g1 (by omega)
  have rs := fun i (hi : i < 1203) => hx.add_read g1 (by omega) hi
  have e : sw x p q = x + spot (read x q) p - spot (read x p) p := by unfold sw; rw [cell_eq,cell_eq]; rfl
  have hle : ∀ i < 1203, read (spot (read x p) p) i ≤ read (x + spot (read x q) p) i := by
    intro i hi
    rw [rs i hi,spot_read (by omega)]; split
    · subst i; omega
    · omega
  have key : ∀ i < 1203, read (sw x p q) i = if i = p then read x q else read x i := by
    intro i hi
    rw [e,hs.sub_read g2.1 hle hi,rs i hi,spot_read (by omega),spot_read (by omega)]
    split
    · subst i; omega
    · omega
  refine ⟨⟨by rw [e]; exact (hs.sub g2.1 hle).1,fun i hi => ?_⟩,key⟩
  rw [key i hi]; split
  · exact h2
  · exact hx.2 i hi

theorem adj_all (r : ℕ) (hx : Ok x a) (ha : a < 9223372036854775808) :
    Ok (adj x (cls r)) a ∧ ∀ i ≤ 1200, read (adj x (cls r)) i = read x (zone i r) := by
  obtain ⟨o1,r1⟩ := sw_all hx ha (show 763 < 1203 by decide) (show 1202 < 1203 by decide)
  obtain ⟨o2,r2⟩ := sw_all o1 ha (show 700 < 1203 by decide) (show 1201 < 1203 by decide)
  have e : adj x (cls r) = if 42 ≤ r then sw (sw x 763 1202) 700 1201 else if 40 ≤ r then sw x 763 1202 else x := by
    unfold adj cls
    simp only [BW.pick_ble]
    split_ifs <;> first | omega | rfl
  rw [e]
  split_ifs with g1 g2
  · refine ⟨o2,fun i hi => ?_⟩
    rw [r2 i (by omega),r1 i (by omega),r1 1201 (by decide),zone]; split_ifs <;> omega
  · refine ⟨o1,fun i hi => ?_⟩
    rw [r1 i (by omega),zone]; split_ifs <;> omega
  · refine ⟨hx,fun i hi => ?_⟩
    rw [zone]; split_ifs <;> omega

theorem flip_read (x : ℕ) (hi : i ≤ 1200) : read (flip x) i = read x (1200-i) := by
  unfold flip
  rw [body_read,if_pos hi]
  have h := Polar.mirror_low x (d:=1) (b:=0) (by decide) hi
  simpa only [Nat.one_mul,Nat.add_zero] using h
theorem flip_ok (h : ∀ i ≤ 1200, read x i ≤ a) : Ok (flip x) a := by
  refine ⟨body_lt _,fun i _ => ?_⟩
  rcases Nat.lt_or_ge 1200 i with g|g
  · unfold flip; rw [body_read,if_neg (by omega)]; exact Nat.zero_le _
  · rw [flip_read x g]; exact h _ (by omega)

theorem used_all (s : ℕ) (hs : s ≤ 1200) : Ok (used s) 1 ∧ ∀ i, i+s ≤ 1200 → read (used s) i = 1 := by
  have hone := ok_same (show 1 < 18446744073709551616 by decide)
  have h1 : ∀ i < 1203, read Lane.ones i = 1 := fun i hi => by
    have := same_read (show 1 < 18446744073709551616 by decide) hi; rwa [one_mul] at this
  rw [one_mul] at hone
  have e : used s = Lane.ones &&& (2^(64*(1201-s))-1) := by
    show Lane.ones &&& (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 (1201-s))) 1) = _
    rw [ones_cut]
  rw [e]
  refine ⟨⟨Nat.and_le_left.trans_lt hone.1,fun i hi => ?_⟩,fun i hi => ?_⟩
  · rw [cut_read,h1 i hi]; split <;> omega
  · rw [cut_read,h1 i (by omega),if_pos (by omega)]

theorem seg_all {l r v : ℕ} (hv : v ≤ 20000000000) (hr : r < 1203) (hl : l ≤ r) :
    Ok (seg l r v) 20000000000 ∧ ∀ i < 1203, read (seg l r v) i = if l ≤ i ∧ i ≤ r then v else 0 := by
  have e : seg l r v = ((v*Lane.ones) &&& (2^(64*(r+1-l))-1)) <<< (64*l) := by
    unfold seg
    rw [ones_cut]; rfl
  have key : ∀ i < 1203, read (seg l r v) i = if l ≤ i ∧ i ≤ r then v else 0 := by
    intro i hi
    rw [e]
    by_cases h : i < l
    · rw [Lane.blank _ h,if_neg (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Lane.lift,cut_read,same_read (by omega) (by omega)]
    exact if_congr (by omega) rfl rfl
  refine ⟨⟨?_,fun i hi => by rw [key i hi]; split <;> omega⟩,key⟩
  have hv' : (v*Lane.ones) &&& (2^(64*(r+1-l))-1) < 2^(64*(r+1-l)) :=
    (Nat.and_le_right).trans_lt (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  rw [e,Nat.shiftLeft_eq,modulus_pow]
  calc _ < 2^(64*(r+1-l))*2^(64*l) := Nat.mul_lt_mul_of_pos_right hv' (Nat.pow_pos (by decide))
    _ = 2^(64*(r+1-l)+64*l) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem test_sound {x y b s A B : ℕ} (hx : Ok x A) (hy : Ok y B) (hb : Ok b 9223372036854775808)
    (h : A+B < 9223372036854775808) (ht : test x y b s = true) (hi : i < 1203) :
    9223372036854775808 ≤ read x i + read y (s+i) + read b i := by
  have hy' := hy.right s
  have h1 := hx.add hy' (by omega)
  have h2 := h1.add_read hb (by omega) hi
  have h3 := hx.add_read hy' (by omega) hi
  have g : (x + (y >>> (64*s)) + b) &&& top = top := Nat.eq_of_beq_eq_true ht
  have g' := congrArg (fun z => read z i) g
  simp only [and_read,top_read hi] at g'
  rw [high_bit (read_lt _ _)] at g'
  rw [h2,h3,Lane.shift] at g'
  by_contra hc
  rw [if_neg hc] at g'
  exact absurd g' (by decide)

theorem comb {k C : ℕ} (hx : Ok x a) (hy : Ok y b) (hk : k ≤ C) (hC : C ≤ 16777216) (ha : a ≤ 200000000000) (hb : b ≤ 200000000000) :
    Ok (k*x+C*y) (C*(a+b)) ∧ ∀ i < 1203, read (k*x+C*y) i = k*read x i + C*read y i := by
  have h1 : k*a ≤ C*a := Nat.mul_le_mul_right _ hk
  have h2 : C*a ≤ 16777216*200000000000 := Nat.mul_le_mul hC ha
  have h3 : C*b ≤ 16777216*200000000000 := Nat.mul_le_mul hC hb
  have g1 := (hx.mul (c:=k) (by omega)).weaken h1
  have g2 := hy.mul (c:=C) (by omega)
  refine ⟨by rw [Nat.mul_add]; exact g1.add g2 (by omega),fun i hi => ?_⟩
  rw [g1.add_read g2 (by omega) hi,hx.mul_read (by omega) hi,hy.mul_read (by omega) hi]

theorem pay_ok {k C : ℕ} (hx : Ok x a) (hk : k ≤ C) (hC : C ≤ 16777216) (ha : a ≤ 200000000000) :
    Ok (k*x) (C*a) ∧ ∀ i < 1203, read (k*x) i = k*read x i := by
  have h1 : k*a ≤ C*a := Nat.mul_le_mul_right _ hk
  have h2 : C*a ≤ 16777216*200000000000 := Nat.mul_le_mul hC ha
  exact ⟨(hx.mul (c:=k) (by omega)).weaken h1,fun i hi => hx.mul_read (by omega) hi⟩

theorem mix_all {f : ℕ → ℕ} {k w k' w' C D : ℕ} (h : Ok (f k) (C*b)) (h' : Ok (f k') (C*b)) (hD : C*(w+w') = D)
    (hd : D ≤ 16777216) (hb : b ≤ 300000000000) :
    Ok (mix f k w k' w') (D*b) ∧ ∀ i < 1203, read (mix f k w k' w') i = w*read (f k) i + w'*read (f k') i := by
  have e : w*(C*b)+w'*(C*b) = D*b := by rw [← hD]; ring
  have h2 : D*b ≤ 16777216*300000000000 := Nat.mul_le_mul hd hb
  have g1 := h.mul (c:=w) (by omega)
  have g2 := h'.mul (c:=w') (by omega)
  refine ⟨by rw [← e]; exact g1.add g2 (by omega),fun i hi => ?_⟩
  show read (w*f k + w'*f k') i = _
  rw [g1.add_read g2 (by omega) hi,h.mul_read (by omega) hi,h'.mul_read (by omega) hi]
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98EndsFast -/
@[expose] public section

/-! The tests `column` of the ends for all lanes at once. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Ends
namespace Whole
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine Pool Slab
set_option maxRecDepth 8800
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 270000
set_option linter.deprecated false
set_option Elab.async false
noncomputable section
variable {x y a b i j k n l r z : ℕ}

def first (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 n)) 1
def leq (x y : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add y top) x) top) top
/-- the volume before the shape; the first lane is repeated -/
def before (l : Nat) : Nat := dup (Nat.add (Nat.land (Nat.shiftLeft volume (Nat.mul 64 (Nat.add 39 l))) body)
  (Nat.mul (bus volume 0) (Nat.land Lane.ones (first (Nat.add 39 l)))))
/-- the volume after the shape; the last lane is repeated -/
def after (r : Nat) : Nat := Nat.add (Nat.shiftRight volume (Nat.mul 64 (Nat.add 38 r)))
  (Nat.mul (bus volume 1200) (Nat.sub (Nat.land Lane.ones (first 1201)) (Nat.land Lane.ones (first (Nat.sub 1163 r)))))
def later : Nat := Nat.land (Nat.shiftLeft capPage (Nat.mul 64 200)) body
def gain : Nat := Nat.mul 2000 (Nat.sub Lane.ones (Nat.land Lane.ones (first 20)))
def turnE (l : Nat) : Nat := dup (flip (cost l))
def turnX (l : Nat) : Nat := dup (flip (tip l))
def leftFast (l : Nat) : Bool :=
  BW.both (BW.both (leq (Nat.add aLm (Nat.mul 29 (before l))) (Nat.mul 2000 (leftPage l))) (leq aLx (leftPage l)))
  (BW.both (leq (Nat.add aRm (Nat.mul 2000 (leftPage l)))
      (Nat.add (Nat.add (Nat.mul 2000 (turnE l)) (Nat.mul 671 (before l))) (Nat.mul 137438953472000 Lane.ones)))
    (leq (Nat.add aRx (Nat.mul 100 (leftPage l)))
      (Nat.add (Nat.add (Nat.mul 100 (Nat.add (turnE l) (turnX l))) (Nat.mul 35 (before l))) (Nat.mul 6871947673600 Lane.ones))))
def rightFast (r : Nat) : Bool :=
  BW.both (BW.both (leq (Nat.land (Nat.add (Nat.mul 671 (after r)) (Nat.mul 137438953474000 Lane.ones)) body)
      (Nat.add (Nat.add (adj aLm (cls r)) (Nat.mul 2000 (rightPage r))) (Nat.mul 20 capPage)))
    (leq (Nat.land (Nat.add (Nat.mul 35 (after r)) (Nat.mul 6871947673600 Lane.ones)) body)
      (Nat.add (Nat.add (Nat.mul 100 (adj aLx (cls r))) (Nat.mul 100 (rightPage r))) (Nat.add (Nat.mul 100 (tip r)) capPage))))
  (BW.both (BW.both (leq (Nat.land (Nat.add (Nat.add (Nat.mul 2000 (rightPage r)) (Nat.mul 20 later)) gain) body)
      (Nat.add (Nat.add (adj aRm (cls r)) (Nat.mul 2000 (cost r))) (Nat.mul 29 (after r))))
    (leq (Nat.land (Nat.add (Nat.mul 100 (rightPage r)) later) body) (Nat.add (adj aRx (cls r)) (Nat.mul 100 (cost r)))))
  (leq (Nat.land face body) (Nat.add (adj aLx (cls r)) (rightPage r))))
def sized (x m : Nat) : Bool := Lane.limit x m
def sizes : Bool := BW.both (BW.both (BW.both (sized volume 200000000000) (sized aLm 200000000000000)) (BW.both (sized aLx 200000000000) (sized aRm 200000000000000)))
  (BW.both (BW.both (sized aRx 20000000000000) (sized face 200000000000)) (sized capPage 20000000000000))
def every : Bool := BW.both sizes (BW.all (fun k => BW.both (BW.both (sized (cost k) 4500000000) (sized (tip k) 200000000000)) (BW.both (leftFast k) (rightFast k))) 0 51)
theorem every_ok : every = true := by decide +kernel

theorem leq_sound (hx : Ok x a) (hy : Ok y b) (ha : a ≤ 9223372036854775808) (hb : b < 9223372036854775808)
    (h : leq x y = true) (hi : i < 1203) : read x i ≤ read y i := by
  have h1 := hy.add ok_top (by omega)
  have h2 := fun i (hi : i < 1203) => hy.add_read ok_top (by omega) hi
  have h3 : ∀ i < 1203, read x i ≤ read (y+top) i := fun i hi => by
    rw [h2 i hi,top_read hi]; have := hx.2 i hi; omega
  have g : (y + top - x) &&& top = top := Nat.eq_of_beq_eq_true h
  have g' := congrArg (fun z => read z i) g
  simp only [and_read,top_read hi] at g'
  rw [high_bit (read_lt _ _),h1.sub_read hx.1 h3 hi,h2 i hi,top_read hi] at g'
  by_contra hc
  rw [if_neg (by omega)] at g'
  exact absurd g' (by decide)
theorem sized_ok {m : ℕ} (hm : m < 9223372036854775808) (h : sized x m = true) : Ok x m :=
  ⟨(Lane.small h).1,fun _ hi => Lane.bound (hm.trans_eq (by norm_num)) h hi⟩

theorem all_sizes : (Ok volume 200000000000 ∧ Ok aLm 200000000000000 ∧ Ok aLx 200000000000 ∧ Ok aRm 200000000000000) ∧
    Ok aRx 20000000000000 ∧ Ok face 200000000000 ∧ Ok capPage 20000000000000 := by
  have h := (BW.both_iff.mp every_ok).1
  unfold sizes at h
  simp only [BW.both_iff] at h
  obtain ⟨⟨⟨h1,h2⟩,h3,h4⟩,⟨h5,h6⟩,h7⟩ := h
  exact ⟨⟨sized_ok (by decide) h1,sized_ok (by decide) h2,sized_ok (by decide) h3,sized_ok (by decide) h4⟩,
    sized_ok (by decide) h5,sized_ok (by decide) h6,sized_ok (by decide) h7⟩
theorem at_column (hk : k < 51) : Ok (cost k) 4500000000 ∧ Ok (tip k) 200000000000 ∧ leftFast k = true ∧ rightFast k = true := by
  have h := (BW.all_iff _ _ _).mp (BW.both_iff.mp every_ok).2 k hk
  rw [Nat.zero_add] at h
  simp only [BW.both_iff] at h
  exact ⟨sized_ok (by decide) h.1.1,sized_ok (by decide) h.1.2,h.2.1,h.2.2⟩
theorem page_left (hk : k < 51) : Ok (leftPage k) 68719476735 :=
  sized_ok (by decide) (selected left_cols hk)
theorem page_right (hk : k < 51) : Ok (rightPage k) 68719476735 :=
  sized_ok (by decide) (selected right_cols hk)

theorem bus_eq (v i : ℕ) : bus v i = read v i := by
  show (v >>> (64*i)) % 18446744073709551616 = (v >>> (64*i)) % base
  rw [base_val]
theorem blankly {m : ℕ} (hx : x < 2^(64*m)) (hi : m ≤ i) : read x i = 0 := by
  unfold Pool.read
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt,Nat.zero_mod]
  exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
theorem ones_first (n : ℕ) : Ok (Nat.land Lane.ones (first n)) 1 ∧
    ∀ i < 1203, read (Nat.land Lane.ones (first n)) i = if i < n then 1 else 0 := by
  have hone := ok_same (show 1 < 18446744073709551616 by decide)
  rw [one_mul] at hone
  have h1 : ∀ i < 1203, read Lane.ones i = 1 := fun i hi => by
    have := same_read (show 1 < 18446744073709551616 by decide) hi; rwa [one_mul] at this
  have e : Nat.land Lane.ones (first n) = Lane.ones &&& (2^(64*n)-1) := by
    unfold first; rw [ones_cut]; rfl
  have r : ∀ i < 1203, read (Nat.land Lane.ones (first n)) i = if i < n then 1 else 0 := fun i hi => by
    rw [e,cut_read]; split <;> [exact h1 i hi; rfl]
  exact ⟨⟨by rw [e]; exact Nat.and_le_left.trans_lt hone.1,fun i hi => by rw [r i hi]; split <;> decide⟩,r⟩
theorem ones_all : Ok Lane.ones 1 ∧ ∀ i < 1203, read Lane.ones i = 1 := by
  have hone := ok_same (show 1 < 18446744073709551616 by decide)
  rw [one_mul] at hone
  exact ⟨hone,fun i hi => by have := same_read (show 1 < 18446744073709551616 by decide) hi; rwa [one_mul] at this⟩

theorem lifted (hx : Ok x a) (n : ℕ) : Ok (Nat.land (Nat.shiftLeft x (Nat.mul 64 n)) body) a ∧
    ∀ i ≤ 1200, read (Nat.land (Nat.shiftLeft x (Nat.mul 64 n)) body) i = if i < n then 0 else read x (i-n) := by
  have h : ∀ i ≤ 1200, read (Nat.shiftLeft x (Nat.mul 64 n)) i = if i < n then 0 else read x (i-n) := by
    intro i hi
    show read (x <<< (64*n)) i = _
    split
    · exact Lane.blank x ‹_›
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      rw [Lane.lift]; congr 1; omega
  exact ⟨body_ok fun i hi => by rw [h i hi]; split <;> [exact Nat.zero_le _; exact hx.2 _ (by omega)],
    fun i hi => by rw [body_read,if_pos hi,h i hi]⟩

theorem before_all (l : ℕ) : Ok (before l) 400000000000 ∧ ∀ z < 1203, read (before l) z = preVol (leftRow z) l := by
  obtain ⟨hv,_⟩ := all_sizes.1
  obtain ⟨o1,r1⟩ := lifted hv (39+l)
  obtain ⟨o2,r2⟩ := ones_first (39+l)
  have hb : bus volume 0 ≤ 200000000000 := by rw [bus_eq]; exact hv.2 0 (by decide)
  have o3 := (o2.mul (c:=bus volume 0) (by omega)).weaken (show bus volume 0*1 ≤ 200000000000 by omega)
  have o4 := o1.add o3 (by decide)
  obtain ⟨o5,r5⟩ := dup_all (fun i hi => o4.2 i hi) (by decide)
  refine ⟨o5,fun z hz => ?_⟩
  have hs := Polar.source_le hz
  refine (r5 z hz).trans ?_
  rw [o1.add_read o3 (by decide) (by omega),r1 _ hs,o2.mul_read (by omega) (by omega),r2 _ (by omega)]
  show _ = bus volume (Polar.source z-(39+l))
  rw [bus_eq volume (Polar.source z-(39+l))]
  split
  · rw [bus_eq,show Polar.source z-(39+l) = 0 by omega]; omega
  · omega
theorem volume_lt : volume < 2^(64*1201) := by decide +kernel
theorem after_all (hr : r < 51) : Ok (after r) 400000000000 ∧ ∀ i ≤ 1200, read (after r) i = postVol i r := by
  obtain ⟨hv,_⟩ := all_sizes.1
  have o1 := hv.right (38+r)
  obtain ⟨p1,q1⟩ := ones_first 1201
  obtain ⟨p2,q2⟩ := ones_first (1163-r)
  have hle : ∀ i < 1203, read (Nat.land Lane.ones (first (1163-r))) i ≤ read (Nat.land Lane.ones (first 1201)) i := fun i hi => by
    rw [q1 i hi,q2 i hi]; split <;> split <;> omega
  have o2 := p1.sub p2.1 hle
  have r2 := fun i (hi : i < 1203) => p1.sub_read p2.1 hle hi
  have hb : bus volume 1200 ≤ 200000000000 := by rw [bus_eq]; exact hv.2 1200 (by decide)
  have o3 := (o2.mul (c:=bus volume 1200) (by omega)).weaken (show bus volume 1200*1 ≤ 200000000000 by omega)
  refine ⟨o1.add o3 (by decide),fun i hi => ?_⟩
  refine (o1.add_read o3 (by decide) (by omega)).trans ?_
  rw [Lane.shift,o2.mul_read (by omega) (by omega),r2 i (by omega),q1 i (by omega),q2 i (by omega),if_pos (by omega)]
  show _ = bus volume (min 1200 (i+(38+r)))
  rw [bus_eq volume (min 1200 (i+(38+r)))]
  split
  · rw [show min 1200 (i+(38+r)) = 38+r+i by omega]; omega
  · rw [blankly volume_lt (by omega),bus_eq,show min 1200 (i+(38+r)) = 1200 by omega]; omega
theorem cap_eq (i : ℕ) : capLeft i = read capPage i := bus_eq capPage i
theorem later_all : Ok later 20000000000000 ∧ ∀ i ≤ 1200, read later i = capRight i := by
  obtain ⟨o,r⟩ := lifted all_sizes.2.2.2 200
  refine ⟨o,fun i hi => (r i hi).trans ?_⟩
  unfold capRight; rw [cap_eq]
theorem gain_all : Ok gain 2000 ∧ ∀ i < 1203, read gain i = if i < 20 then 0 else 2000 := by
  obtain ⟨p1,q1⟩ := ones_all
  obtain ⟨p2,q2⟩ := ones_first 20
  have hle : ∀ i < 1203, read (Nat.land Lane.ones (first 20)) i ≤ read Lane.ones i := fun i hi => by
    rw [q1 i hi,q2 i hi]; split <;> omega
  have o2 := p1.sub p2.1 hle
  refine ⟨o2.mul (c:=2000) (by decide),fun i hi => (o2.mul_read (c:=2000) (by decide) hi).trans ?_⟩
  rw [p1.sub_read p2.1 hle hi,q1 i hi,q2 i hi]; split <;> rfl
theorem turn_all (hx : Ok x a) (ha : a < 9223372036854775808) : Ok (dup (flip x)) a ∧ ∀ z < 1203, read (dup (flip x)) z = read x (1200-leftRow z) := by
  have hf := flip_ok (x:=x) (fun i hi => hx.2 i (by omega))
  obtain ⟨o,r⟩ := dup_all (fun i hi => hf.2 i hi) ha
  exact ⟨o,fun z hz => by rw [r z hz,flip_read _ (Polar.source_le hz)]; rfl⟩

theorem scan_of {f : ℕ → Bool} (h : ∀ m < n, f m = true) : scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,h n (by omega),ih fun m hm => h m (by omega)]; rfl

theorem left_sound (hl : l < 51) (hz : z < 1203) : leftTest l z = true := by
  obtain ⟨⟨hv,s1,s2,s3⟩,s4,s5,s6⟩ := all_sizes
  obtain ⟨hc,ht,h,_⟩ := at_column hl
  have hp := page_left hl
  obtain ⟨ob,rb⟩ := before_all l
  obtain ⟨oe,re⟩ := turn_all hc (by decide)
  obtain ⟨ox,rx⟩ := turn_all ht (by decide)
  have k1 := ones_all
  unfold leftFast at h
  simp only [BW.both_iff] at h
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  have g1 := leq_sound (s1.add (ob.mul (c:=29) (by decide)) (by decide)) (hp.mul (c:=2000) (by decide)) (by decide) (by decide) h1 hz
  have g2 := leq_sound s2 hp (by decide) (by decide) h2 hz
  have e3 := (oe.mul (c:=2000) (by decide)).add (ob.mul (c:=671) (by decide)) (by decide)
  have g3 := leq_sound (s3.add (hp.mul (c:=2000) (by decide)) (by decide)) (e3.add (k1.1.mul (c:=137438953472000) (by decide)) (by decide)) (by decide) (by decide) h3 hz
  have e4 := ((oe.add ox (by decide)).mul (c:=100) (by decide)).add (ob.mul (c:=35) (by decide)) (by decide)
  have g4 := leq_sound (s4.add (hp.mul (c:=100) (by decide)) (by decide)) (e4.add (k1.1.mul (c:=6871947673600) (by decide)) (by decide)) (by decide) (by decide) h4 hz
  rw [s1.add_read (ob.mul (by decide)) (by decide) hz,ob.mul_read (by decide) hz,hp.mul_read (by decide) hz,rb z hz] at g1
  rw [s3.add_read (hp.mul (by decide)) (by decide) hz,hp.mul_read (by decide) hz,
    e3.add_read (k1.1.mul (by decide)) (by decide) hz,(oe.mul (by decide)).add_read (ob.mul (by decide)) (by decide) hz,
    oe.mul_read (by decide) hz,ob.mul_read (by decide) hz,k1.1.mul_read (by decide) hz,k1.2 z hz,rb z hz,re z hz] at g3
  rw [s4.add_read (hp.mul (by decide)) (by decide) hz,hp.mul_read (by decide) hz,
    e4.add_read (k1.1.mul (by decide)) (by decide) hz,((oe.add ox (by decide)).mul (by decide)).add_read (ob.mul (by decide)) (by decide) hz,
    (oe.add ox (by decide)).mul_read (by decide) hz,oe.add_read ox (by decide) hz,
    ob.mul_read (by decide) hz,k1.1.mul_read (by decide) hz,k1.2 z hz,rb z hz,re z hz,rx z hz] at g4
  have et : leftRaw z l = read (leftPage l) z := bus_eq (leftPage l) z
  unfold leftTest
  simp only [et,bus_eq]
  rw [decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem right_sound (hr : r < 51) (hi : i < 1201) : rightTest r i = true := by
  obtain ⟨⟨hv,s1,s2,s3⟩,s4,s5,s6⟩ := all_sizes
  obtain ⟨hc,ht,_,h⟩ := at_column hr
  have hp := page_right hr
  obtain ⟨ob,rb⟩ := after_all hr
  obtain ⟨p1,q1⟩ := adj_all r s1 (by decide)
  obtain ⟨p2,q2⟩ := adj_all r s2 (by decide)
  obtain ⟨p3,q3⟩ := adj_all r s3 (by decide)
  obtain ⟨p4,q4⟩ := adj_all r s4 (by decide)
  obtain ⟨ol,rl⟩ := later_all
  obtain ⟨og,rg⟩ := gain_all
  have k1 := ones_all
  have hz : i < 1203 := by omega
  have hb : i ≤ 1200 := by omega
  unfold rightFast at h
  simp only [BW.both_iff] at h
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5⟩ := h
  have cut : ∀ {x a : ℕ}, Ok x a → Ok (Nat.land x body) a ∧ read (Nat.land x body) i = read x i := fun hx =>
    ⟨body_ok fun i hi => hx.2 i (by omega),by rw [body_read,if_pos hb]⟩
  have l1 := (ob.mul (c:=671) (by decide)).add (k1.1.mul (c:=137438953474000) (by decide)) (by decide)
  have e1 := (p1.add (hp.mul (c:=2000) (by decide)) (by decide))
  have g1 := leq_sound (cut l1).1 (e1.add (s6.mul (c:=20) (by decide)) (by decide)) (by decide) (by decide) h1 hz
  have l2 := (ob.mul (c:=35) (by decide)).add (k1.1.mul (c:=6871947673600) (by decide)) (by decide)
  have e2 := ((p2.mul (c:=100) (by decide)).add (hp.mul (c:=100) (by decide)) (by decide))
  have f2 := ((ht.mul (c:=100) (by decide)).add s6 (by decide))
  have g2 := leq_sound (cut l2).1 (e2.add f2 (by decide)) (by decide) (by decide) h2 hz
  have l3 := ((hp.mul (c:=2000) (by decide)).add (ol.mul (c:=20) (by decide)) (by decide))
  have e3 := (p3.add (hc.mul (c:=2000) (by decide)) (by decide))
  have g3 := leq_sound (cut (l3.add og (by decide))).1 (e3.add (ob.mul (c:=29) (by decide)) (by decide)) (by decide) (by decide) h3 hz
  have l4 := ((hp.mul (c:=100) (by decide)).add ol (by decide))
  have g4 := leq_sound (cut l4).1 (p4.add (hc.mul (c:=100) (by decide)) (by decide)) (by decide) (by decide) h4 hz
  have g5 := leq_sound (cut s5).1 (p2.add hp (by decide)) (by decide) (by decide) h5 hz
  have a6 := hc.2 i hz
  replace g1 := (cut l1).2.symm.trans_le g1
  replace g2 := (cut l2).2.symm.trans_le g2
  replace g3 := (cut (l3.add og (by decide))).2.symm.trans_le g3
  replace g4 := (cut l4).2.symm.trans_le g4
  replace g5 := (cut s5).2.symm.trans_le g5
  rw [(ob.mul (by decide)).add_read (k1.1.mul (by decide)) (by decide) hz,ob.mul_read (by decide) hz,k1.1.mul_read (by decide) hz,k1.2 i hz,rb i hb,
    e1.add_read (s6.mul (by decide)) (by decide) hz,p1.add_read (hp.mul (by decide)) (by decide) hz,hp.mul_read (by decide) hz,s6.mul_read (by decide) hz,
    q1 i hb] at g1
  rw [(ob.mul (by decide)).add_read (k1.1.mul (by decide)) (by decide) hz,ob.mul_read (by decide) hz,k1.1.mul_read (by decide) hz,k1.2 i hz,rb i hb,
    e2.add_read f2 (by decide) hz,(p2.mul (by decide)).add_read (hp.mul (by decide)) (by decide) hz,p2.mul_read (by decide) hz,hp.mul_read (by decide) hz,
    (ht.mul (by decide)).add_read s6 (by decide) hz,ht.mul_read (by decide) hz,q2 i hb] at g2
  rw [l3.add_read og (by decide) hz,(hp.mul (by decide)).add_read (ol.mul (by decide)) (by decide) hz,hp.mul_read (by decide) hz,ol.mul_read (by decide) hz,
    rl i hb,rg i hz,e3.add_read (ob.mul (by decide)) (by decide) hz,p3.add_read (hc.mul (by decide)) (by decide) hz,hc.mul_read (by decide) hz,
    ob.mul_read (by decide) hz,rb i hb,q3 i hb] at g3
  rw [(hp.mul (by decide)).add_read ol (by decide) hz,hp.mul_read (by decide) hz,rl i hb,p4.add_read (hc.mul (by decide)) (by decide) hz,
    hc.mul_read (by decide) hz,q4 i hb] at g4
  rw [p2.add_read hp (by decide) hz,q2 i hb] at g5
  have et : rightRaw i r = read (rightPage r) i := bus_eq (rightPage r) i
  unfold rightTest
  simp only [et,bus_eq,cap_eq]
  rw [decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem columns : ∀ k < 51, column k = true := by
  intro k hk
  rw [column,scan_of fun z hz => left_sound hk hz,scan_of fun i hi => right_sound hk hi]; rfl
end
end Whole
end Wits.Gaussian.V14.FitPath.Affine.Ends
end
