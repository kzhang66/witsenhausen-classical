/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWBpT

public import WitsBenchmark.RWBpW


/- Source module: RWBp -/
@[expose] public section

/-! The receiver sums of all lattice points at once: each digit of a node vector times a column of the table. The result
is the list of segments of `check`, so a successful fast test gives `check`. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.F
open Finset
/-! ### Digits -/
def dig (X i : ℕ) : ℕ := X/Xb^i%Xb
theorem dig_lt (X i : ℕ) : dig X i < Xb := Nat.mod_lt _ Xb_pos
theorem dig_vs {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < Xb) (i : ℕ) : dig (vs n f) i = if i < n then f i else 0 := by
  unfold dig
  induction n generalizing f i with
  | zero => simp [vs]
  | succ n ih =>
    rw [vs_succ]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega)),if_pos (by omega)]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ Xb_pos,Nat.div_eq_of_lt (h 0 (by omega)),zero_add,
        ih (f:=fun r => f (r+1)) (fun r hr => h (r+1) (by omega))]
      simp only [Nat.add_lt_add_iff_right]
theorem num_eq (n X : ℕ) (h : X < Xb^n) : X = vs n (dig X) := by
  induction n generalizing X with
  | zero => rw [pow_zero] at h; rw [vs,range_zero,sum_empty]; omega
  | succ n ih =>
    rw [vs_succ]
    have h1 : X/Xb < Xb^n := Nat.div_lt_of_lt_mul (by rwa [←pow_succ'])
    have h2 := ih (X/Xb) h1
    have h3 : (fun r => dig X (r+1)) = dig (X/Xb) := by
      funext r; unfold dig; rw [pow_succ',Nat.div_div_eq_div_mul]
    rw [h3,←h2]
    unfold dig
    rw [pow_zero,Nat.div_one,Nat.mod_add_div]
theorem dig_div (X c i : ℕ) : dig (X/Xb^c) i = dig X (c+i) := by unfold dig; rw [Nat.div_div_eq_div_mul,←pow_add]
theorem dig_mod {X a i : ℕ} (h : i < a) : dig (X%Xb^a) i = dig X i := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_lt h
  unfold dig
  rw [show i+b+1 = i+(b+1) by omega,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Dvd.intro _ (pow_succ' Xb b).symm)]
theorem dig_mul (X b i : ℕ) : dig (X*Xb^b) i = if i < b then 0 else dig X (i-b) := by
  unfold dig
  split
  · next h =>
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show X*Xb^(i+c+1) = Xb*(X*Xb^c)*Xb^i by ring,Nat.mul_div_cancel _ (pow_pos Xb_pos _),Nat.mul_mod_right]
  · next h =>
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [show Xb^(b+c) = Xb^b*Xb^c by ring,Nat.mul_comm X,Nat.mul_div_mul_left _ _ (pow_pos Xb_pos _),Nat.add_sub_cancel_left]
theorem vs_sup {n m : ℕ} (h : n ≤ m) {f : ℕ → ℕ} (hf : ∀ i, n ≤ i → f i = 0) : vs n f = vs m f := by
  rw [vs_ext h]
  refine vs_congr fun r _ => ?_
  split
  · rfl
  · next h => exact (hf r (not_lt.mp h)).symm
theorem and_m (X n : ℕ) : Nat.land X (Nat.sub (Nat.shiftLeft 1 (Nat.mul (nat_lit 512) n)) 1) = X%Xb^n := by
  rw [shl,one_mul,Xb_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ _
theorem and_m1 (X : ℕ) : Nat.land X m1 = X%Xb := by rw [m1_eq]; exact Nat.and_two_pow_sub_one_eq_mod _ _
/-! ### The tables -/
theorem nx_eq (r n : ℕ) (f : ℕ → ℕ) (j : ℕ) (acc : List ℕ) : nx r ((List.range n).map f) j acc =
    ((List.range n).map fun i => f i*(j+i)/(135*(r+1))).reverse++acc := by
  induction n generalizing f j acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    have h : nx r (f 0::(List.range n).map (f ∘ Nat.succ)) j acc = seqN (Nat.div (Nat.mul (f 0) j) (Nat.mul (nat_lit 135) (Nat.succ r)))
      fun b => seqN (Nat.succ j) fun j => nx r ((List.range n).map (f ∘ Nat.succ)) j (List.cons b acc) := rfl
    rw [h,seqN_eq,seqN_eq,ih,List.map_cons,List.reverse_cons,List.append_assoc,List.map_map]
    simp only [Function.comp_def,Nat.succ_eq_add_one,List.singleton_append,add_zero,add_assoc,add_comm 1]
    rfl
theorem pk_eq (n : ℕ) (f : ℕ → ℕ) (acc : ℕ) : pk ((List.range n).map f) acc = acc*Xb^n+∑ i ∈ range n, f i*Xb^(n-1-i) := by
  induction n generalizing f acc with
  | zero => simp [pk]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    have h : pk (f 0::(List.range n).map (f ∘ Nat.succ)) acc = seqN (Nat.add (f 0) (Nat.shiftLeft acc (nat_lit 512)))
      fun acc => pk ((List.range n).map (f ∘ Nat.succ)) acc := rfl
    rw [h,seqN_eq,ih,shX,addE,sum_range_succ']
    have e : ∑ i ∈ range n, (f ∘ Nat.succ) i*Xb^(n-1-i) = ∑ i ∈ range n, f (i+1)*Xb^(n+1-1-(i+1)) :=
      sum_congr rfl fun i _ => by rw [show n+1-1-(i+1) = n-1-i by omega]; rfl
    rw [e,show n+1-1-0 = n by omega]
    ring
theorem pk_up (n : ℕ) (f : ℕ → ℕ) : pk ((List.range n).map f) 0 = vs n fun q => f (n-1-q) := by
  rw [pk_eq,zero_mul,zero_add,vs_flip]
theorem pk_down (n : ℕ) (f : ℕ → ℕ) : pk ((List.range n).map f).reverse 0 = vs n f := by
  rw [rev_range,pk_up]
  exact vs_congr fun r hr => by rw [show n-1-(n-1-r) = r by omega]
theorem chkC_eq (n : ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ r q, F (r+1) q = F r q*q/(135*(r+1))) (ts rs : List ℕ) (r : ℕ)
    (h : chkC ts rs r ((List.range n).map (F r)) ((List.range n).map (F r)).reverse = true) (i : ℕ) (hi : i < ts.length) :
    ts.getD i 0 = vs n (F (r+i)) ∧ rs.getD i 0 = vs n fun q => F (r+i) (n-1-q) := by
  induction ts generalizing rs r i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons t ts ih =>
    have e : chkC (t::ts) rs r ((List.range n).map (F r)) ((List.range n).map (F r)).reverse =
      gd (Nat.beq (pk ((List.range n).map (F r)).reverse (nat_lit 0)) t) (gd (Nat.beq (pk ((List.range n).map (F r)) (nat_lit 0)) (hd rs))
      (seqL (nx r ((List.range n).map (F r)) (nat_lit 0) List.nil) fun Q => seqL (revL Q List.nil) fun P => chkC ts (tl rs) (Nat.succ r) P Q)) := rfl
    rw [e,gd_iff,gd_iff,seqL_eq,seqL_eq,revL_eq,nx_eq,List.append_nil,List.append_nil,List.reverse_reverse] at h
    obtain ⟨h1,h2,h3⟩ := h
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.eq_of_beq_eq_true h2
    have e2 : ((List.range n).map fun i => F r i*(nat_lit 0+i)/(135*(r+1))) = (List.range n).map (F (r+1)) :=
      List.map_congr_left fun q _ => by rw [hF]; change F r q*(0+q)/_ = _; rw [zero_add]
    rw [e2] at h3
    cases i with
    | zero => rw [List.getD_cons_zero,add_zero,←h1,←hd_eq,←h2]; exact ⟨pk_down n _,pk_up n _⟩
    | succ i =>
      have := ih (tl rs) (r+1) h3 i (by simpa using hi)
      rw [getD_tl,show r+1+i = r+(i+1) by omega] at this
      rwa [List.getD_cons_succ]
theorem low_eq (l acc : List ℕ) : low l acc = (l.map fun a => a%Xb).reverse++acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    have h : low (a::l) acc = seqN (Nat.land a m1) fun b => low l (List.cons b acc) := rfl
    rw [h,seqN_eq,ih,and_m1]
    simp
/-- the columns, for any table -/
theorem tables_gen {n : ℕ} {T tt rr ts : List ℕ} {a b : ℕ} (F : ℕ → ℕ → ℕ) (hF : ∀ r q, F (r+1) q = F r q*q/(135*(r+1))) (e : (T.map fun a => a%Xb) = (List.range n).map (F 0))
    (h : gd (beqL (tabS T (nat_lit 1600)) ts) (gd (gd (Nat.beq (sumL ts) a) (Nat.beq (zC ts (nat_lit 0)) b))
      (seqL (low T List.nil) fun Q => seqL (revL Q List.nil) fun P => chkC tt rr (nat_lit 0) P Q)) = true) : tabS T (nat_lit 1600) = ts ∧ sumL ts = a ∧ zC ts (nat_lit 0) = b ∧
    ∀ i < tt.length, tt.getD i 0 = vs n (F i) ∧ rr.getD i 0 = vs n fun q => F i (n-1-q) := by
  rw [gd_iff,gd_iff,gd_iff,seqL_eq,seqL_eq,revL_eq,low_eq,List.append_nil,List.append_nil,List.reverse_reverse,e] at h
  obtain ⟨h1,⟨h2,h3⟩,h4⟩ := h
  refine ⟨beqL_eq _ _ h1,Nat.eq_of_beq_eq_true h2,Nat.eq_of_beq_eq_true h3,fun i hi => ?_⟩
  have := chkC_eq n F hF tt rr 0 h4 i hi
  rwa [zero_add] at this
def Fc (r q : ℕ) : ℕ := pr ((phiS q).1/2^40) q r
theorem Fc_tau {q : ℕ} (hq : q < 2350) (r : ℕ) : tau q r = Fc r q := if_pos hq
theorem digit0 {q : ℕ} (hq : q < 2350) : vs 52 (tau q)%Xb = Fc 0 q := by
  have hx : tau q 0 < Xb := (tau_lt CC_unit q 0).trans (by rw [Xb_eq]; norm_num)
  rw [vs_succ 51,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Fc_tau hq]
theorem first_col (n : ℕ) (T : List ℕ) (g : ℕ → ℕ) (hT : T = (List.range n).map g) (hg : ∀ q < n, g q%Xb = Fc 0 q) : (T.map fun a => a%Xb) = (List.range n).map (Fc 0) := by
  rw [hT,List.map_map]
  exact List.map_congr_left fun q hq => hg q (List.mem_range.mp hq)
theorem tables_of {tt rr ts : List ℕ} {a b : ℕ} (hl : tt.length = 52) (h : big tt rr ts a b = true) : tabS table (nat_lit 1600) = ts ∧ sumL ts = a ∧ zC ts (nat_lit 0) = b ∧
    ∀ i < 52, tt.getD i 0 = vs 2350 (Fc i) ∧ rr.getD i 0 = vs 2350 fun q => Fc i (2350-1-q) := by
  rw [←hl]
  unfold big at h
  rw [seqL_eq] at h
  exact tables_gen Fc (fun _ _ => rfl) (first_col 2350 table _ table_eq fun q hq => digit0 hq) h
theorem tables : tabS table (nat_lit 1600) = TSL ∧ sumL TSL = sA ∧ zC TSL (nat_lit 0) = sB ∧
    ∀ i < 52, TTL.getD i 0 = vs 2350 (fun q => tau q i) ∧ RRL.getD i 0 = vs 2350 fun q => tau (2349-q) i := by
  obtain ⟨h1,h2,h3,h4⟩ := tables_of TTL_len big_ok
  refine ⟨h1,h2,h3,fun i hi => ⟨(h4 i hi).1.trans (vs_congr fun q hq => (Fc_tau hq i).symm),(h4 i hi).2.trans (vs_congr fun q hq => ?_)⟩⟩
  rw [Fc_tau (by omega)]
/-! ### One cell -/
/-- digit `s-i` of `M` times column `i` -/
def lin (ts : List ℕ) (M : ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0)
  (fun t _ ih s => Nat.add (ih (Nat.pred s)) (Nat.mul (Nat.land (Nat.shiftRight M (Nat.mul (nat_lit 512) s)) m1) t)) ts
theorem lin_eq (ts : List ℕ) (M s : ℕ) : lin ts M s = ∑ i ∈ range ts.length, dig M (s-i)*ts.getD i 0 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have h : lin (t::ts) M s = lin ts M (s-1)+Nat.land (Nat.shiftRight M (Nat.mul (nat_lit 512) s)) m1*t := rfl
    rw [h,ih,and_m1,shr,mulE,←Xb_pow,List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,Nat.sub_sub,add_comm 1,Nat.sub_zero]
    rfl
/-- sum of a cell at distance `q` for the digits `a, ..., a+51` of `M` -/
def K (M a q : ℕ) : ℕ := ∑ r ∈ range 52, tau q r*dig M (a+(51-r))
theorem K_zero (M a q : ℕ) (h : 2350 ≤ q) : K M a q = 0 := sum_eq_zero fun r _ => by rw [tau,if_neg (by omega),zero_mul]
def Sm (M : ℕ) : Prop := ∀ r < 104, dig M r ≤ 2^239
theorem K_le {M a : ℕ} (hM : Sm M) (ha : a ≤ 52) (q : ℕ) : K M a q ≤ 2^469 := by
  refine (sum_le_card_nsmul _ _ (2^224*2^239) fun r hr => Nat.mul_le_mul (tau_lt CC_unit q r).le (hM _ (by have := mem_range.mp hr; omega))).trans ?_
  rw [card_range]
  norm_num
theorem linT {M a : ℕ} : lin TTL M (a+51) = vs 2350 (K M a) := by
  rw [lin_eq,TTL_len,sum_congr rfl fun i hi => by rw [(tables.2.2.2 i (mem_range.mp hi)).1,vs_mul],vs_sum]
  refine vs_congr fun q _ => sum_congr rfl fun r hr => ?_
  rw [show a+51-r = a+(51-r) by have := mem_range.mp hr; omega,mul_comm]
theorem linR {M a : ℕ} : lin RRL M (a+51) = vs 2350 fun q => K M a (2349-q) := by
  rw [lin_eq,RRL_len,sum_congr rfl fun i hi => by rw [(tables.2.2.2 i (mem_range.mp hi)).2,vs_mul],vs_sum]
  refine vs_congr fun q _ => sum_congr rfl fun r hr => ?_
  rw [show a+51-r = a+(51-r) by have := mem_range.mp hr; omega,mul_comm]
theorem con_K {M : ℕ} (hM : Sm M) (hl : M < Xb^104) (q : ℕ) : con table M q = K M 0 q*Xb^51+K M 52 q*Xb^103 := by
  have e : M = vs 52 (fun r => dig M (0+(51-(51-r))))+Xb^52*vs 52 (fun r => dig M (52+(51-(51-r)))) := by
    conv_lhs => rw [num_eq 104 M hl]
    rw [vs,show 104 = 52+52 from rfl,sum_range_add]
    refine congrArg₂ (·+·) (sum_congr rfl fun r hr => ?_) ?_
    · change _ = dig M (0+(51-(51-r)))*Xb^r
      rw [show 0+(51-(51-r)) = r by have := mem_range.mp hr; omega]
    · rw [vs,mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [show 52+(51-(51-r)) = 52+r by have := mem_range.mp hr; omega,pow_add]; ring
  unfold con
  conv_lhs => rw [e]
  rw [table_get]
  exact dot2_eq (A:=2^224) (B:=2^239) (g:=fun r => dig M (0+(51-r))) (g':=fun r => dig M (52+(51-r))) (by rw [Xb_eq]; norm_num)
    (fun r _ => (tau_lt CC_unit q r).le) (fun r hr => hM _ (by omega)) (fun r hr => hM _ (by omega))
/-- digits of at most 239 bits -/
def m9 : ℕ := lit% (List.range 104).foldl (fun a _ => a*2^512+(2^512-2^239)) 0
def smT (M : ℕ) : Bool := gd (Nat.beq (Nat.shiftRight M (nat_lit 53248)) (nat_lit 0)) (Nat.beq (Nat.land M m9) (nat_lit 0))
theorem smT_ok {M : ℕ} (h : smT M = true) : Sm M ∧ M < Xb^104 := by
  rw [smT,gd_iff] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  have hl : M < Xb^104 := by
    rw [shr] at h1
    rw [Xb_pow]
    exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h1
  refine ⟨fun r hr => ?_,hl⟩
  have e9 : m9 = vs 104 fun _ => 2^512-2^239 := by
    have : m9 = rep (2^512-2^239) 104 := by decide +kernel
    rw [this,rep_eq]
  have h3 := fl_vs (n:=104) (n':=104) (b:=239) (h:=512) le_rfl (by norm_num) le_rfl (m:=dig M) fun r _ => dig_lt M r
  rw [←num_eq 104 M hl,←e9,fl,h2,shr] at h3
  have h4 : ∀ r < 104, dig M r%2^512/2^239 < Xb := fun r _ => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.mod_le _ _) (dig_lt M r))
  have h5 := dig_vs h4 r
  rw [←h3,if_pos hr] at h5
  have h6 : dig M r%2^512 = dig M r := Nat.mod_eq_of_lt (dig_lt M r)
  rw [h6] at h5
  have h7 : dig M r/2^239 = 0 := by rw [←h5]; simp [dig]
  exact ((Nat.div_eq_zero_iff_lt (by positivity)).mp h7).le
/-- the left part: a block of zeros below -/
theorem left_part {M a s B : ℕ} (hB : s+2350 ≤ B) : lin TTL M (a+51)*Xb^s = vs B fun i => if i < s then 0 else K M a (i-s) := by
  rw [linT,←vs_sup hB (f:=fun i => if i < s then 0 else K M a (i-s)) fun i hi => by rw [if_neg (by omega),K_zero _ _ _ (by omega)]]
  rw [vs,vs,sum_range_add,sum_eq_zero (s:=range s) fun i hi => by rw [if_pos (mem_range.mp hi),zero_mul],zero_add,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [if_neg (by omega),Nat.add_sub_cancel_left,pow_add]; ring
/-- the right part: the table backwards, cut at the cell -/
def rgt (X lo kl kr : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.shiftLeft X (Nat.mul (nat_lit 512) (Nat.sub kr (Nat.add (nat_lit 2349) lo))))
  (Nat.mul (nat_lit 512) (Nat.sub (Nat.add (nat_lit 2349) lo) kr))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (nat_lit 512) (Nat.sub kl lo))) 1)
theorem right_part {M a lo kl kr B : ℕ} (hM : Sm M) (ha : a ≤ 52) (h1 : lo ≤ kl) (h2 : kl ≤ kr) (hB : kl-lo ≤ B) :
    rgt (lin RRL M (a+51)) lo kl kr = vs B fun i => if i < kl-lo then K M a (kr-lo-i) else 0 := by
  have hX : ∀ i < 2350, K M a (2349-i) < Xb := fun i _ => lt_of_le_of_lt (K_le hM ha _) (by rw [Xb_eq]; norm_num)
  have e : ∀ X, rgt X lo kl kr = X*Xb^(kr-(2349+lo))/Xb^(2349+lo-kr)%Xb^(kl-lo) := fun X => by
    unfold rgt; rw [and_m,shl,shr,Xb_pow (kr-(2349+lo)),Xb_pow (2349+lo-kr)]; rfl
  rw [e,num_eq (kl-lo) (lin RRL M (a+51)*Xb^(kr-(2349+lo))/Xb^(2349+lo-kr)%Xb^(kl-lo)) (Nat.mod_lt _ (pow_pos Xb_pos _)),
    ←vs_sup hB (f:=fun i => if i < kl-lo then K M a (kr-lo-i) else 0) fun i hi => if_neg (by omega)]
  refine vs_congr fun i hi => ?_
  rw [dig_mod hi,dig_div,dig_mul,linR,dig_vs hX,if_pos hi]
  split
  · next h => exact (K_zero _ _ _ (by omega)).symm
  · next h =>
    split
    · next h3 => rw [show 2349-(2349+lo-kr+i-(kr-(2349+lo))) = kr-lo-i by omega]
    · next h3 => omega
/-! ### All cells -/
/-- the sums over the cells for the digits `a, ..., a+51`, one lane for each lattice point from `lo` -/
def lanes (lo s : ℕ) (c : Cels) : ℕ → ℕ := Cels.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
  (fun kl kr ML MR _ _ ih acc => seqN (Nat.add (Nat.add acc (Nat.shiftLeft (lin TTL ML s) (Nat.mul (nat_lit 512) (Nat.sub kl lo)))) (rgt (lin RRL MR s) lo kl kr)) ih) c
def smA (c : Cels) : Bool := Cels.rec (motive := fun _ => Bool) true (fun _ _ ML MR _ _ ih => gd (smT ML) (gd (smT MR) ih)) c
/-- what one cell adds to the lane of `k` -/
def kS (a : ℕ) (c : CR) (k : ℕ) : ℕ := if c.kl ≤ k then K c.ML a (k-c.kl) else K c.MR a (c.kr-k)
theorem lanes_eq (lo a B : ℕ) (ha : a ≤ 52) (l : List CR) (h : smA (ofL l) = true) (hk : ∀ c ∈ l, lo ≤ c.kl ∧ c.kl ≤ c.kr ∧ c.kl-lo+2350 ≤ B) (acc : ℕ) :
    lanes lo (a+51) (ofL l) acc = acc+vs B fun i => (l.map fun c => kS a c (lo+i)).sum := by
  induction l generalizing acc with
  | nil => simp only [List.map_nil,List.sum_nil,vs_zero]; rfl
  | cons c l ih =>
    have e : lanes lo (a+51) (ofL (c::l)) acc = seqN (Nat.add (Nat.add acc (Nat.shiftLeft (lin TTL c.ML (a+51)) (Nat.mul (nat_lit 512) (Nat.sub c.kl lo))))
      (rgt (lin RRL c.MR (a+51)) lo c.kl c.kr)) (lanes lo (a+51) (ofL l)) := rfl
    have e2 : smA (ofL (c::l)) = gd (smT c.ML) (gd (smT c.MR) (smA (ofL l))) := rfl
    rw [e2,gd_iff,gd_iff] at h
    obtain ⟨h1,h2,h3⟩ := hk c List.mem_cons_self
    rw [e,seqN_eq,ih h.2.2 fun d hd => hk d (List.mem_cons_of_mem _ hd),shl,addE,addE]
    have e3 : (2:ℕ)^(Nat.mul (nat_lit 512) (Nat.sub c.kl lo)) = Xb^(c.kl-lo) := (Xb_pow _).symm
    rw [e3,left_part (B:=B) h3,right_part (B:=B) (smT_ok h.2.1).1 ha h1 h2 (by omega),add_assoc,add_assoc,vs_add,vs_add]
    refine congrArg (acc+·) (vs_congr fun i _ => ?_)
    rw [List.map_cons,List.sum_cons,←add_assoc]
    refine congrArg (·+_) ?_
    unfold kS
    by_cases hi : i < c.kl-lo
    · rw [if_pos hi,if_pos hi,if_neg (by omega),zero_add,show c.kr-lo-i = c.kr-(lo+i) by omega]
    · rw [if_neg hi,if_neg hi,if_pos (by omega),add_zero,show i-(c.kl-lo) = lo+i-c.kl by omega]
theorem cS_eq {l : List CR} (h : smA (ofL l) = true) (k : ℕ) :
    (l.map fun c => cS table c k).sum = (l.map fun c => kS 0 c k).sum*Xb^51+(l.map fun c => kS 52 c k).sum*Xb^103 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e2 : smA (ofL (c::l)) = gd (smT c.ML) (gd (smT c.MR) (smA (ofL l))) := rfl
    rw [e2,gd_iff,gd_iff] at h
    have h1 := smT_ok h.1
    have h2 := smT_ok h.2.1
    simp only [List.map_cons,List.sum_cons]
    rw [ih h.2.2]
    have e : cS table c k = kS 0 c k*Xb^51+kS 52 c k*Xb^103 := by
      unfold cS kS
      split
      · exact con_K h1.1 h1.2 _
      · exact con_K h2.1 h2.2 _
    rw [e]; ring
theorem kS_sum {a : ℕ} (ha : a ≤ 52) {l : List CR} (h : smA (ofL l) = true) (k : ℕ) : (l.map fun c => kS a c k).sum ≤ l.length*2^469 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e2 : smA (ofL (c::l)) = gd (smT c.ML) (gd (smT c.MR) (smA (ofL l))) := rfl
    rw [e2,gd_iff,gd_iff] at h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h1 := ih h.2.2
    have h2 : kS a c k ≤ 2^469 := by
      unfold kS
      split
      · exact K_le (smT_ok h.1).1 ha _
      · exact K_le (smT_ok h.2.1).1 ha _
    rw [Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add h1 h2
/-! ### Segments -/
def rd (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ acc => acc)
  (fun _ ih D N acc => seqN (sq2 (Nat.div (Nat.shiftLeft (Nat.land N m1) (nat_lit 96)) (Nat.land D m1))) fun q =>
    seqN (Nat.shiftRight D (nat_lit 512)) fun D => seqN (Nat.shiftRight N (nat_lit 512)) fun N => ih D N (List.cons q acc)) n
theorem rd_eq (n D N : ℕ) (acc : List ℕ) : rd n D N acc = ((List.range n).map fun p => sq2 (dig N p*2^96/dig D p)).reverse++acc := by
  induction n generalizing D N acc with
  | zero => rfl
  | succ n ih =>
    have h : rd (n+1) D N acc = seqN (sq2 (Nat.div (Nat.shiftLeft (Nat.land N m1) (nat_lit 96)) (Nat.land D m1))) fun q =>
      seqN (Nat.shiftRight D (nat_lit 512)) fun D => seqN (Nat.shiftRight N (nat_lit 512)) fun N => rd n D N (List.cons q acc) := rfl
    have e (X p : ℕ) : dig (X/2^(nat_lit 512)) p = dig X (p+1) := by
      have := dig_div X 1 p
      rwa [pow_one,add_comm 1] at this
    have e0 (X : ℕ) : X%Xb = dig X 0 := by unfold dig; rw [pow_zero,Nat.div_one]
    rw [h,seqN_eq,seqN_eq,seqN_eq,ih,and_m1,and_m1,shl,shr,shr,divE,List.range_succ_eq_map,List.map_cons,List.map_map,List.reverse_cons,List.append_assoc]
    simp only [e,e0,Function.comp_def,Nat.succ_eq_add_one,List.singleton_append]
theorem list_split (a b : ℕ) (F G H : ℕ → ℕ) (acc : List ℕ) (h1 : ∀ p, G p = F (a+p)) (h2 : ∀ p < a, H p = F p) :
    ((List.range (a+b)).map F).reverse++acc = ((List.range b).map G).reverse++(((List.range a).map H).reverse++acc) := by
  have e1 : (List.range b).map G = (List.range b).map (F ∘ (a+·)) := List.map_congr_left fun p _ => h1 p
  have e2 : (List.range a).map H = (List.range a).map F := List.map_congr_left fun p hp => h2 p (List.mem_range.mp hp)
  rw [e1,e2,List.range_add,List.map_append,List.reverse_append,List.append_assoc,List.map_map]
theorem rd_add (a b D N : ℕ) (acc : List ℕ) : rd (a+b) D N acc = rd b (D/Xb^a) (N/Xb^a) (rd a (D%Xb^a) (N%Xb^a) acc) := by
  rw [rd_eq,rd_eq,rd_eq]
  exact list_split a b _ _ _ acc (fun p => by rw [dig_div,dig_div]) (fun p hp => by rw [dig_mod hp,dig_mod hp])
/-- `rd` with the finished list handed on -/
def rdk {β : Type} (n : ℕ) : ℕ → ℕ → List ℕ → (List ℕ → β) → β := Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → (List ℕ → β) → β) (fun _ _ acc k => k acc)
  (fun _ ih D N acc k => seqN (sq2 (Nat.div (Nat.shiftLeft (Nat.land N m1) (nat_lit 96)) (Nat.land D m1))) fun q =>
    seqN (Nat.shiftRight D (nat_lit 512)) fun D => seqN (Nat.shiftRight N (nat_lit 512)) fun N => ih D N (List.cons q acc) k) n
theorem rdk_eq {β : Type} (n D N : ℕ) (acc : List ℕ) (k : List ℕ → β) : rdk n D N acc k = k (rd n D N acc) := by
  induction n generalizing D N acc with
  | zero => rfl
  | succ n ih =>
    have h : rdk (n+1) D N acc k = seqN (sq2 (Nat.div (Nat.shiftLeft (Nat.land N m1) (nat_lit 96)) (Nat.land D m1))) fun q =>
      seqN (Nat.shiftRight D (nat_lit 512)) fun D => seqN (Nat.shiftRight N (nat_lit 512)) fun N => rdk n D N (List.cons q acc) k := rfl
    have h' : rd (n+1) D N acc = seqN (sq2 (Nat.div (Nat.shiftLeft (Nat.land N m1) (nat_lit 96)) (Nat.land D m1))) fun q =>
      seqN (Nat.shiftRight D (nat_lit 512)) fun D => seqN (Nat.shiftRight N (nat_lit 512)) fun N => rd n D N (List.cons q acc) := rfl
    rw [h,h']; simp only [seqN_eq,ih]
def m40 : ℕ := lit% 2^20480-1
theorem m40_eq : Nat.beq m40 (Nat.sub (Nat.pow 2 20480) 1) = true := by decide +kernel
/-- `m` blocks of 40 lanes, then `r` lanes -/
def rdb {β : Type} (r m : ℕ) : ℕ → ℕ → List ℕ → (List ℕ → β) → β := Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → (List ℕ → β) → β) (fun D N acc k => rdk r D N acc k)
  (fun _ ih D N acc k => seqN (Nat.land D m40) fun d => seqN (Nat.land N m40) fun e => seqN (Nat.shiftRight D (nat_lit 20480)) fun D => seqN (Nat.shiftRight N (nat_lit 20480)) fun N =>
    rdk (nat_lit 40) d e acc fun acc => ih D N acc k) m
theorem and_m40 (X : ℕ) : Nat.land X m40 = X%Xb^40 := by
  rw [Nat.eq_of_beq_eq_true m40_eq,show Xb^40 = 2^20480 from Xb_pow 40]
  exact Nat.and_two_pow_sub_one_eq_mod _ _
theorem rdb_eq {β : Type} (r m D N : ℕ) (acc : List ℕ) (k : List ℕ → β) : rdb r m D N acc k = k (rd (40*m+r) D N acc) := by
  induction m generalizing D N acc with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; exact rdk_eq r D N acc k
  | succ m ih =>
    have h : rdb r (m+1) D N acc k = seqN (Nat.land D m40) fun d => seqN (Nat.land N m40) fun e => seqN (Nat.shiftRight D (nat_lit 20480)) fun D => seqN (Nat.shiftRight N (nat_lit 20480)) fun N =>
      rdk (nat_lit 40) d e acc fun acc => rdb r m D N acc k := rfl
    rw [h,seqN_eq,seqN_eq,seqN_eq,seqN_eq,rdk_eq,ih,show 40*(m+1)+r = 40+(40*m+r) by ring,rd_add 40 (40*m+r) D N,and_m40,and_m40,shr,shr,show (2:ℕ)^(nat_lit 20480) = Xb^40 from (Xb_pow 40).symm]
/-- the segment of `n` lanes from `o` -/
def cut (D N o n : ℕ) : List ℕ := seqN (Nat.sub (Nat.shiftLeft 1 (Nat.mul (nat_lit 512) n)) 1) fun m => seqN (Nat.mul (nat_lit 512) o) fun s =>
  seqN (Nat.land (Nat.shiftRight D s) m) fun D => seqN (Nat.land (Nat.shiftRight N s) m) fun N => rd n D N List.nil
def segF (D N lo0 : ℕ) (c : Cels) : ℕ → List (List ℕ) := Cels.rec (motive := fun _ => ℕ → List (List ℕ))
  (fun lo => List.cons (cut D N (Nat.sub lo lo0) (nat_lit 1600)) List.nil)
  (fun kl _ _ _ _ _ ih lo => List.cons (cut D N (Nat.sub lo lo0) (Nat.sub kl lo)) (ih kl)) c
theorem cut_eq {L : List CR} (h : smA (ofL L) = true) (hL : L.length ≤ 13) {B lo0 lo n : ℕ} (h0 : lo0 ≤ lo) (hn : lo-lo0+n ≤ B) :
    cut (vs B fun i => (L.map fun c => kS 0 c (lo0+i)).sum) (vs B fun i => (L.map fun c => kS 52 c (lo0+i)).sum) (Nat.sub lo lo0) n = Dq table L lo n := by
  have hb (a : ℕ) (ha : a ≤ 52) (k : ℕ) : (L.map fun c => kS a c k).sum < Xb :=
    lt_of_le_of_lt ((kS_sum ha h k).trans (Nat.mul_le_mul_right _ hL)) (by rw [Xb_eq]; norm_num)
  rw [cut,seqN_eq,seqN_eq,seqN_eq,seqN_eq,rd_eq,List.append_nil,Dq]
  refine congrArg List.reverse (List.map_congr_left fun p hp => ?_)
  have hp := List.mem_range.mp hp
  have e (X : ℕ) : dig (Nat.land (Nat.shiftRight X (Nat.mul (nat_lit 512) (Nat.sub lo lo0))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (nat_lit 512) n)) 1)) p = dig X (lo-lo0+p) := by
    have e1 : (2:ℕ)^(Nat.mul (nat_lit 512) (Nat.sub lo lo0)) = Xb^(lo-lo0) := (Xb_pow _).symm
    rw [and_m,shr,dig_mod hp,e1,dig_div]
  rw [e,e,dig_vs fun i _ => hb 0 (by omega) _,dig_vs fun i _ => hb 52 le_rfl _,if_pos (by omega),if_pos (by omega),show lo0+(lo-lo0+p) = lo+p by omega,
    qL,cS_eq h,quo_eq (hb 0 (by omega) _)]
theorem segF_eq {L : List CR} (h : smA (ofL L) = true) (hL : L.length ≤ 13) {B lo0 : ℕ} (rest : List CR) (l' lo : ℕ) (hg : Gd l' lo rest) (h0 : lo0 ≤ lo)
    (h1 : ∀ c ∈ rest, c.kl-lo0+1600 ≤ B) (h2 : lo-lo0+1600 ≤ B) :
    segF (vs B fun i => (L.map fun c => kS 0 c (lo0+i)).sum) (vs B fun i => (L.map fun c => kS 52 c (lo0+i)).sum) lo0 (ofL rest) lo = sgs table L lo rest := by
  induction rest generalizing l' lo with
  | nil => exact congrArg (List.cons · List.nil) (cut_eq h hL h0 h2)
  | cons c t ih =>
    obtain ⟨g1,g2,g3,g4,g5,g6⟩ := hg
    have h3 := h1 c List.mem_cons_self
    refine congrArg₂ List.cons (cut_eq h hL h0 (n:=c.kl-lo) (by omega)) (ih lo c.kl g6 (h0.trans g2) (fun d hd => h1 d (List.mem_cons_of_mem _ hd)) h3)
/-- the segments, each one evaluated once -/
def cutK {β : Type} (D N o n : ℕ) (k : List ℕ → β) : β := seqN (Nat.sub (Nat.shiftLeft 1 (Nat.mul (nat_lit 512) n)) 1) fun m => seqN (Nat.mul (nat_lit 512) o) fun s =>
  seqN (Nat.land (Nat.shiftRight D s) m) fun D => seqN (Nat.land (Nat.shiftRight N s) m) fun N => rdb (Nat.mod n (nat_lit 40)) (Nat.div n (nat_lit 40)) D N List.nil k
theorem cutK_eq {β : Type} (D N o n : ℕ) (k : List ℕ → β) : cutK D N o n k = k (cut D N o n) := by
  unfold cutK cut
  simp only [seqN_eq,rdb_eq]
  rw [show 40*Nat.div n 40+Nat.mod n 40 = n from Nat.div_add_mod n 40]
def segK {β : Type} (D N lo0 : ℕ) (c : Cels) : ℕ → (List (List ℕ) → β) → β := Cels.rec (motive := fun _ => ℕ → (List (List ℕ) → β) → β)
  (fun lo k => cutK D N (Nat.sub lo lo0) (nat_lit 1600) fun l => k (List.cons l List.nil))
  (fun kl _ _ _ _ _ ih lo k => cutK D N (Nat.sub lo lo0) (Nat.sub kl lo) fun l => ih kl fun ls => k (List.cons l ls)) c
theorem segK_eq {β : Type} (D N lo0 : ℕ) (c : Cels) (lo : ℕ) (k : List (List ℕ) → β) : segK D N lo0 c lo k = k (segF D N lo0 c lo) := by
  induction c generalizing lo k with
  | nil =>
    have h : segK D N lo0 Cels.nil lo k = cutK D N (Nat.sub lo lo0) (nat_lit 1600) fun l => k (List.cons l List.nil) := rfl
    rw [h,cutK_eq]; rfl
  | cons kl kr ML MR p t ih =>
    have h : segK D N lo0 (Cels.cons kl kr ML MR p t) lo k = cutK D N (Nat.sub lo lo0) (Nat.sub kl lo) fun l => segK D N lo0 t kl fun ls => k (List.cons l ls) := rfl
    rw [h,cutK_eq,ih]; rfl
/-- the points and the cells, each one evaluated once -/
def ptK {β : Type} (p : Pts) : (Pts → β) → β := Pts.rec (motive := fun _ => (Pts → β) → β) (fun k => k Pts.nil) (fun x u DL DR _ ih k => ih fun t => k (Pts.cons x u DL DR t)) p
theorem ptK_eq {β : Type} (p : Pts) (k : Pts → β) : ptK p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons x u DL DR t ih => exact ih fun t => k (Pts.cons x u DL DR t)
def celK (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) : List ℕ → List ℕ → (Cels → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (Cels → Bool) → Bool) (fun _ _ k => k Cels.nil)
    (fun C _ ih cs ks k => seqN (hd ks) fun kl => seqN (hd (tl ks)) fun kr => ptK (points C (hd cs) (hd (tl cs)) kl kr Zs) fun p =>
      Cel.rec (motive := fun _ => Bool) (fun kl kr a c p => ih (tl cs) (tl (tl ks)) fun t => k (Cels.cons kl kr a c p t))
      (moms kl kr (Nat.sub (hd (tl cs)) (hd cs)) p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) Cs
theorem celK_eq (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (k : Cels → Bool) : celK Zs qs Cs cs ks k = k (cells Zs qs Cs cs ks) := by
  induction Cs generalizing cs ks k with
  | nil => rfl
  | cons C t ih =>
    have h : celK Zs qs (C::t) cs ks k = seqN (hd ks) fun kl => seqN (hd (tl ks)) fun kr => ptK (points C (hd cs) (hd (tl cs)) kl kr Zs) fun p =>
      Cel.rec (motive := fun _ => Bool) (fun kl kr a c p => celK Zs qs t (tl cs) (tl (tl ks)) fun t => k (Cels.cons kl kr a c p t))
      (moms kl kr (Nat.sub (hd (tl cs)) (hd cs)) p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) := rfl
    have h' : cells Zs qs (C::t) cs ks = Cel.rec (motive := fun _ => Cels) (fun kl kr a c p => Cels.cons kl kr a c p (cells Zs qs t (tl cs) (tl (tl ks))))
      (moms (hd ks) (hd (tl ks)) (Nat.sub (hd (tl cs)) (hd cs)) (points C (hd cs) (hd (tl cs)) (hd ks) (hd (tl ks)) Zs) qs (points C (hd cs) (hd (tl cs)) (hd ks) (hd (tl ks)) Zs)
        (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) := rfl
    rw [h,h',seqN_eq,seqN_eq,ptK_eq]
    generalize moms _ _ _ _ _ _ _ _ _ _ = m
    cases m with
    | mk kl kr a c p => exact ih _ _ _
/-! ### The fast test -/
def fastK (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) : Bool :=
  celK Zs qs Cs cs ks fun c => gd (smA c) (seqN (Nat.sub (hd ks) (nat_lit 1600)) fun lo => seqN (lanes lo (nat_lit 51) c (nat_lit 0)) fun D => seqN (lanes lo (nat_lit 103) c (nat_lit 0)) fun N =>
    segK D N lo c lo fun S => allOk TSL sA sB c List.nil S gs es)
def fast (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) : Bool :=
  (fun c => gd (smA c) (seqN (Nat.sub (hd ks) (nat_lit 1600)) fun lo => seqN (lanes lo (nat_lit 51) c (nat_lit 0)) fun D => seqN (lanes lo (nat_lit 103) c (nat_lit 0)) fun N =>
    allOk TSL sA sB c List.nil (segF D N lo c lo) gs es)) (cells Zs qs Cs cs ks)
theorem fast_ok {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} (hCs : Cs.length = 13) (hS : KShape ks)
    (h : fast Zs qs Cs cs ks gs es = true) : check table Zs qs Cs cs ks gs es = true := by
  have hK := hS.1
  have e1 : cells Zs qs Cs cs ks = ofL (CL Zs qs Cs cs ks) := by rw [cells_eq,hCs];rfl
  have e2 : hd ks-1600 = lo0 ks := by rw [hd_eq];rfl
  have hG : Gd (lo0 ks) (lo0 ks) (CL Zs qs Cs cs ks) := by
    have := Gd_range ks hK (CF Zs qs Cs cs ks) (CF_k Zs qs Cs cs ks) 13 le_rfl (lo0 ks) (lo0 ks) le_rfl (fun i hi _ => by
      obtain rfl : i = 0 := by omega
      have := hK.1
      unfold lo0
      omega) (fun i hi h0 => by omega) (fun i hi h0 => by
      have := hK.1
      unfold lo0
      omega) 0 rfl
    simpa only [zero_add] using! this
  have hlen : (CL Zs qs Cs cs ks).length = 13 := by rw [CL,List.length_map,List.length_range]
  have hu : ∀ i < 13, klF ks i ≤ 15100 := by
    have h12 := hS.2.2
    have hm := hK.2.2.1
    have hj : ∀ j < 13, klF ks (12-j) ≤ 15100 := by
      intro j
      induction j with
      | zero => exact fun _ => h12
      | succ j ih =>
        intro hj
        have := hm (12-(j+1)) (by omega)
        rw [show 12-(j+1)+1 = 12-j by omega] at this
        exact this.trans (ih (by omega))
    intro i hi
    have := hj (12-i) (by omega)
    rwa [show 12-(12-i) = i by omega] at this
  have hb : ∀ c ∈ CL Zs qs Cs cs ks, lo0 ks ≤ c.kl ∧ c.kl ≤ c.kr ∧ c.kl-lo0 ks+2350 ≤ 20000 := by
    intro c hc
    have h1 := hG.all c hc
    refine ⟨h1.1,h1.2,?_⟩
    rw [CL,List.mem_map] at hc
    obtain ⟨i,hi,rfl⟩ := hc
    have := hu i (List.mem_range.mp hi)
    rw [(CF_k _ _ _ _ _ _).1]
    omega
  have e3 : segs table (ofL (CL Zs qs Cs cs ks)) .nil (lo0 ks) = sgs table (CL Zs qs Cs cs ks) (lo0 ks) (CL Zs qs Cs cs ks) :=
    segs_eq table (CL Zs qs Cs cs ks) [] (CL Zs qs Cs cs ks) (lo0 ks) (lo0 ks) (List.Perm.refl _) hG fun _ h => absurd h (List.not_mem_nil)
  have e : check table Zs qs Cs cs ks gs es = allOk (tabS table 1600) (sumL (tabS table 1600)) (zC (tabS table 1600) 0) (cells Zs qs Cs cs ks) []
      (segs table (cells Zs qs Cs cs ks) .nil (hd ks-1600)) gs es := by simp only [check,seqN_eq];rfl
  have f : fast Zs qs Cs cs ks gs es = gd (smA (cells Zs qs Cs cs ks)) (allOk TSL sA sB (cells Zs qs Cs cs ks) [] (segF (lanes (hd ks-1600) (0+51) (cells Zs qs Cs cs ks) 0)
      (lanes (hd ks-1600) (52+51) (cells Zs qs Cs cs ks) 0) (hd ks-1600) (cells Zs qs Cs cs ks) (hd ks-1600)) gs es) := by simp only [fast,seqN_eq];rfl
  rw [f,gd_iff,e1,e2] at h
  obtain ⟨hs,h⟩ := h
  rw [lanes_eq (lo0 ks) 0 20000 (by omega) _ hs hb,lanes_eq (lo0 ks) 52 20000 le_rfl _ hs hb,zero_add,zero_add,
    segF_eq hs hlen.le _ (lo0 ks) (lo0 ks) hG le_rfl (fun c hc => by have := (hb c hc).2.2; omega) (by omega)] at h
  rw [e,e1,e2,e3,tables.1,tables.2.1,tables.2.2.1]
  exact h
theorem fastK_ok {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} (hCs : Cs.length = 13) (hS : KShape ks)
    (h : fastK Zs qs Cs cs ks gs es = true) : check table Zs qs Cs cs ks gs es = true := by
  refine fast_ok hCs hS ?_
  unfold fastK at h
  rw [celK_eq] at h
  simp only [segK_eq] at h
  exact h
end Bp.F
end
end

/- Source module: RWBpS -/
@[expose] public section

/-! The sums over the table with the two weights `t` and `j t` in one number, and the sum over the rest of the table from the whole sum. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.F
def Yb : ℕ := nat_lit 17856
def Ym : ℕ := lit% 2^17856-1
theorem Ym_eq : Nat.beq Ym (Nat.sub (Nat.pow 2 17856) 1) = true := by decide +kernel
theorem and_Ym (X : ℕ) : Nat.land X Ym = X%2^17856 := by
  rw [Nat.eq_of_beq_eq_true Ym_eq]; exact Nat.and_two_pow_sub_one_eq_mod _ _
/-- `t + j t 2^17856` -/
def ttb (T : List ℕ) : ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => List.nil) (fun t _ ih j => List.cons (t+2^17856*(t*j)) (ih (j+1))) T
def ttK {β : Type} (T : List ℕ) : ℕ → (List ℕ → β) → β := List.rec (motive := fun _ => ℕ → (List ℕ → β) → β) (fun _ k => k List.nil)
  (fun t _ ih j k => seqN (Nat.add t (Nat.shiftLeft (Nat.mul t j) Yb)) fun x => ih (Nat.succ j) fun l => k (List.cons x l)) T
theorem ttK_eq {β : Type} (T : List ℕ) (j : ℕ) (k : List ℕ → β) : ttK T j k = k (ttb T j) := by
  induction T generalizing j k with
  | nil => rfl
  | cons t T ih =>
    have h : ttK (t::T) j k = seqN (Nat.add t (Nat.shiftLeft (Nat.mul t j) Yb)) fun x => ttK T (Nat.succ j) fun l => k (List.cons x l) := rfl
    have e : Nat.add t (Nat.shiftLeft (Nat.mul t j) Yb) = t+2^17856*(t*j) := by rw [shl,Nat.mul_comm (Nat.mul t j)]; rfl
    rw [h,seqN_eq,ih,e]; rfl
theorem zA_split (T : List ℕ) (H : List ℕ) (j : ℕ) (z z1 : List ℕ → ℕ) (z2 : List ℕ → ℕ → ℕ) (hz : ∀ T j, z (ttb T j) = z1 T+2^17856*z2 T j) :
    zA z (ttb T j) H = zA z1 T H+2^17856*zB z2 T H j := by
  induction T generalizing H j with
  | nil => rfl
  | cons t T ih =>
    cases H with
    | nil => exact hz (t::T) j
    | cons q H =>
      have h1 : zA z (ttb (t::T) j) (q::H) = zA z (ttb T (j+1)) H+(t+2^17856*(t*j))*q := rfl
      have h2 : zA z1 (t::T) (q::H) = zA z1 T H+t*q := rfl
      have h3 : zB z2 (t::T) (q::H) j = zB z2 T H (j+1)+t*q*j := rfl
      rw [h1,h2,h3,ih]; ring
theorem zA_lt {a b : ℕ} (z : List ℕ → ℕ) (T H : List ℕ) (hT : ∀ t ∈ T, t ≤ a) (hH : ∀ q ∈ H, q ≤ b) (hz : ∀ T' : List ℕ, (∀ t ∈ T', t ≤ a) → z T' ≤ T'.length*(a*b)) :
    zA z T H ≤ T.length*(a*b) := by
  induction T generalizing H with
  | nil => exact Nat.zero_le _
  | cons t T ih =>
    cases H with
    | nil => exact hz _ hT
    | cons q H =>
      have h2 : zA z (t::T) (q::H) = zA z T H+t*q := rfl
      have h3 := ih H (fun t ht => hT t (List.mem_cons_of_mem _ ht)) (fun t ht => hH t (List.mem_cons_of_mem _ ht))
      have h4 := Nat.mul_le_mul (hT t List.mem_cons_self) (hH q List.mem_cons_self)
      rw [h2,List.length_cons,Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add h3 h4
def sumF {β : Type} (H1 H2 TT : List ℕ) (a0 b0 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → β) : β :=
  seqN (zA (fun T => zA (fun _ => nat_lit 0) T H2) TT H1) fun X => seqN (Nat.land X Ym) fun A => seqN (Nat.shiftRight X Yb) fun B =>
  seqN (fl mA (nat_lit 96) A) fun a1 => seqN (fl mB (nat_lit 328) A) fun a2 =>
  seqN (fl mA (nat_lit 96) B) fun b1 => seqN (fl mB (nat_lit 328) B) fun b2 => k a0 a1 a2 b0 b1 b2
/-- bounds of the table entries and of the quotients -/
def Bt (T : List ℕ) : Prop := T.length ≤ 1600 ∧ ∀ t ∈ T, t ≤ 2^16384
def Bq (H : List ℕ) : Prop := ∀ q ∈ H, q ≤ 2^1400
theorem split_mod {a b : ℕ} (h : a < 2^17856) : (a+2^17856*b)%2^17856 = a ∧ (a+2^17856*b)/2^17856 = b :=
  ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h],by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,Nat.zero_add]⟩
theorem small {n : ℕ} (h : n ≤ 1600) : n*(2^16384*2^1400) < 2^17856 := by
  rw [←pow_add]
  calc n*2^(16384+1400) < 2^72*2^(16384+1400) := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h (by norm_num)) (Nat.two_pow_pos _)
    _ = 2^17856 := by rw [←pow_add]
theorem sumF_eq {β : Type} (H1 H2 T : List ℕ) (j a0 b0 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → β) (hT : Bt T) (h1 : Bq H1) (h2 : Bq H2) :
    sumF H1 H2 (ttb T j) a0 b0 k = S6.rec (motive := fun _ => β) k (sums H1 H2 T j a0 b0) := by
  have e := zA_split T H1 j (fun T => zA (fun _ => nat_lit 0) T H2) (fun T => zA (fun _ => nat_lit 0) T H2) (fun T j => zB (fun _ _ => nat_lit 0) T H2 j)
    (fun T j => zA_split T H2 j (fun _ => nat_lit 0) (fun _ => nat_lit 0) (fun _ _ => nat_lit 0) (fun _ _ => rfl))
  have hb : zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1 < 2^17856 :=
    lt_of_le_of_lt (zA_lt _ T H1 hT.2 h1 fun T' hT' => zA_lt _ T' H2 hT' h2 fun _ _ => Nat.zero_le _) (small hT.1)
  unfold sumF sums
  rw [e]
  simp only [seqN_eq]
  rw [and_Ym,shr,show (2:ℕ)^Yb = 2^17856 from rfl,(split_mod hb).1,(split_mod hb).2]
/-! ### Dropping the front of the table -/
def dropK {β : Type} (T : List ℕ) : ℕ → ℕ → (List ℕ → ℕ → β) → β := List.rec (motive := fun _ => ℕ → ℕ → (List ℕ → ℕ → β) → β) (fun _ acc k => k List.nil acc)
  (fun a t ih n acc k => Nat.rec (motive := fun _ => β) (k (List.cons a t) acc) (fun m _ => seqN (Nat.add acc a) fun acc => ih m acc k) n) T
theorem dropK_eq {β : Type} (T : List ℕ) (j n acc : ℕ) (k : List ℕ → ℕ → β) : ∃ x y, dropK (ttb T j) n acc k = k (ttb (dropL T n) (j+n)) (acc+(x+2^17856*y)) ∧
    sumL T = x+sumL (dropL T n) ∧ zC T j = y+zC (dropL T n) (j+n) := by
  induction T generalizing j n acc with
  | nil => exact ⟨0,0,rfl,rfl,rfl⟩
  | cons t T ih =>
    cases n with
    | zero => exact ⟨0,0,rfl,(Nat.zero_add _).symm,(Nat.zero_add _).symm⟩
    | succ n =>
      obtain ⟨x,y,h1,h2,h3⟩ := ih (j+1) n (acc+(t+2^17856*(t*j)))
      have e : dropK (ttb (t::T) j) (n+1) acc k = seqN (Nat.add acc (t+2^17856*(t*j))) fun acc => dropK (ttb T (j+1)) n acc k := rfl
      have e1 : dropL (t::T) (n+1) = dropL T n := rfl
      have e2 : sumL (t::T) = sumL T+t := rfl
      have e3 : zC (t::T) j = zC T (j+1)+t*j := rfl
      refine ⟨t+x,t*j+y,?_,?_,?_⟩
      · rw [e,seqN_eq,e1,show j+(n+1) = j+1+n by omega]
        refine h1.trans (congrArg _ ?_)
        ring
      · rw [e1,e2,h2]; ring
      · rw [e1,e3,h3,show j+(n+1) = j+1+n by omega]; ring
theorem drop_mem {T : List ℕ} {n t : ℕ} (h : t ∈ dropL T n) : t ∈ T := by
  induction T generalizing n with
  | nil => exact h
  | cons a T ih =>
    cases n with
    | zero => exact h
    | succ n => exact List.mem_cons_of_mem _ (ih h)
theorem drop_len (T : List ℕ) (n : ℕ) : (dropL T n).length ≤ T.length := by
  induction T generalizing n with
  | nil => exact le_rfl
  | cons a T ih =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact (ih n).trans (Nat.le_succ _)
theorem Bt.drop {T : List ℕ} (h : Bt T) (n : ℕ) : Bt (dropL T n) := ⟨(drop_len T n).trans h.1,fun t ht => h.2 t (drop_mem ht)⟩
theorem sumL_lt {T : List ℕ} (h : Bt T) : sumL T < 2^17856 := by
  have : sumL T ≤ T.length*(2^16384*1) := by
    have h2 := h.2
    clear h
    induction T with
    | nil => exact Nat.zero_le _
    | cons t T ih =>
      have e2 : sumL (t::T) = sumL T+t := rfl
      rw [e2,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      exact Nat.add_le_add (by simpa only [Nat.mul_one] using ih fun t ht => h2 t (List.mem_cons_of_mem _ ht)) (h2 t List.mem_cons_self)
  exact lt_of_le_of_lt (this.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_two_pow)))) (small h.1)
/-! ### One cell -/
def cellF (TT : List ℕ) (a0 b0 : ℕ) (Sa Sb Sc Sd : List ℕ) (kl kr : ℕ) (p : Pts) (gs es : List ℕ) : Bool :=
  sumF (revL Sc List.nil) (revL Sd List.nil) TT a0 b0 fun x0 x1 x2 y0 y1 y2 => seqN (Nat.succ (Nat.sub kr kl)) fun j => dropK TT j (nat_lit 0) fun T' P =>
  seqN (Nat.sub a0 (Nat.land P Ym)) fun c0 => seqN (Nat.sub b0 (Nat.shiftRight P Yb)) fun d0 => sumF Sb Sa T' c0 d0 fun c0 c1 c2 d0 d1 d2 =>
  gd (gRows kl kr (S6.mk x0 x1 x2 y0 y1 y2) (S6.mk c0 c1 c2 d0 d1 d2) gs p) (cRows kl kr (S6.mk x0 x1 x2 y0 y1 y2) (S6.mk c0 c1 c2 d0 d1 d2) es (dropP (nat_lit 48) p))
theorem Bq.rev {H : List ℕ} (h : Bq H) : Bq (revL H List.nil) := by
  rw [revL_eq,List.append_nil]; exact fun q hq => h q (List.mem_reverse.mp hq)
theorem cellF_eq {T : List ℕ} {Sa Sb Sc Sd : List ℕ} (hT : Bt T) (ha : Bq Sa) (hb : Bq Sb) (hc : Bq Sc) (hd : Bq Sd) (kl kr : ℕ) (p : Pts) (gs es : List ℕ) :
    cellF (ttb T 0) (sumL T) (zC T 0) Sa Sb Sc Sd kl kr p gs es = cellOk T (sumL T) (zC T 0) Sa Sb Sc Sd kl kr p gs es := by
  unfold cellF cellOk
  rw [sumF_eq _ _ T 0 _ _ _ hT hc.rev hd.rev]
  generalize sums (revL Sc []) (revL Sd []) T (nat_lit 0) (sumL T) (zC T 0) = SR
  cases SR with
  | mk x0 x1 x2 y0 y1 y2 =>
    dsimp only
    rw [seqN_eq]
    obtain ⟨x,y,h1,h2,h3⟩ := dropK_eq T 0 (Nat.succ (Nat.sub kr kl)) (nat_lit 0) fun T' P => seqN (Nat.sub (sumL T) (Nat.land P Ym)) fun c0 => seqN (Nat.sub (zC T 0) (Nat.shiftRight P Yb)) fun d0 =>
      sumF Sb Sa T' c0 d0 fun c0 c1 c2 d0 d1 d2 =>
      gd (gRows kl kr (S6.mk x0 x1 x2 y0 y1 y2) (S6.mk c0 c1 c2 d0 d1 d2) gs p) (cRows kl kr (S6.mk x0 x1 x2 y0 y1 y2) (S6.mk c0 c1 c2 d0 d1 d2) es (dropP (nat_lit 48) p))
    have hx : x < 2^17856 := by have := sumL_lt hT; omega
    rw [h1]
    simp only [seqN_eq]
    rw [show (nat_lit 0)+(x+2^17856*y) = x+2^17856*y from Nat.zero_add _,Nat.zero_add,and_Ym,shr,show (2:ℕ)^Yb = 2^17856 from rfl,(split_mod hx).1,(split_mod hx).2,sumF_eq _ _ _ _ _ _ _ (hT.drop _) hb ha]
    rw [show Nat.sub (sumL T) x = sumL (dropL T (Nat.succ (Nat.sub kr kl))) by show sumL T-x = _; omega]
    rw [Nat.zero_add] at h3
    rw [show Nat.sub (zC T 0) y = zC (dropL T (Nat.succ (Nat.sub kr kl))) (Nat.succ (Nat.sub kr kl)) by show zC T 0-y = _; omega]
/-! ### All cells -/
def allF (TT : List ℕ) (a0 b0 : ℕ) (c : Cels) : List ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool :=
  Cels.rec (motive := fun _ => List ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool) (fun _ _ _ _ => true)
    (fun kl kr _ _ p _ ih Sa S gs es => gd (cellF TT a0 b0 Sa (hdL S) (hdL (tlL S)) (hdL (tlL (tlL S))) kl kr p (hdL gs) (hdL es))
      (ih (hdL S) (tlL S) (tlL gs) (tlL es))) c
def Bs (S : List (List ℕ)) : Prop := ∀ H ∈ S, Bq H
theorem Bs.hd {S : List (List ℕ)} (h : Bs S) : Bq (hdL S) := by
  cases S with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons a S => exact h a List.mem_cons_self
theorem Bs.tl {S : List (List ℕ)} (h : Bs S) : Bs (tlL S) := by
  cases S with
  | nil => exact h
  | cons a S => exact fun H hH => h H (List.mem_cons_of_mem _ hH)
theorem allF_eq {T : List ℕ} (hT : Bt T) (c : Cels) {Sa : List ℕ} {S : List (List ℕ)} (ha : Bq Sa) (hS : Bs S) (gs es : List (List ℕ)) :
    allF (ttb T 0) (sumL T) (zC T 0) c Sa S gs es = allOk T (sumL T) (zC T 0) c Sa S gs es := by
  induction c generalizing Sa S gs es with
  | nil => rfl
  | cons kl kr ML MR p t ih =>
    have h1 : allF (ttb T 0) (sumL T) (zC T 0) (Cels.cons kl kr ML MR p t) Sa S gs es = gd (cellF (ttb T 0) (sumL T) (zC T 0) Sa (hdL S) (hdL (tlL S)) (hdL (tlL (tlL S))) kl kr p (hdL gs) (hdL es))
      (allF (ttb T 0) (sumL T) (zC T 0) t (hdL S) (tlL S) (tlL gs) (tlL es)) := rfl
    have h2 : allOk T (sumL T) (zC T 0) (Cels.cons kl kr ML MR p t) Sa S gs es = gd (cellOk T (sumL T) (zC T 0) Sa (hdL S) (hdL (tlL S)) (hdL (tlL (tlL S))) kl kr p (hdL gs) (hdL es))
      (allOk T (sumL T) (zC T 0) t (hdL S) (tlL S) (tlL gs) (tlL es)) := rfl
    rw [h1,h2,ih hS.hd hS.tl,cellF_eq hT ha hS.hd hS.tl.hd hS.tl.tl.hd]
/-! ### Bounds -/
def tst (l : List ℕ) (b : ℕ) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => gd (Nat.ble a b) ih) l
theorem tst_ok {l : List ℕ} {b : ℕ} (h : tst l b = true) : ∀ a ∈ l, a ≤ b := by
  induction l with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons x l ih =>
    have e : tst (x::l) b = gd (Nat.ble x b) (tst l b) := rfl
    rw [e,gd_iff] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_of_ble_eq_true h.1
    · exact ih h.2 a ha
theorem TSL_b : Bt TSL := ⟨Nat.le_of_ble_eq_true (by decide +kernel),tst_ok (by decide +kernel)⟩
theorem sq2_le {L : ℕ} (h : L ≤ 2^608) : sq2 L ≤ 2^1400 := by
  have e : sq2 L = L+L*L/2^96*2^232 := by unfold sq2; rw [shl,shr]; rfl
  rw [e]
  have h1 : L*L ≤ 2^1216 := (Nat.mul_le_mul h h).trans (le_of_eq (by rw [←pow_add]))
  have h2 : L*L/2^96 ≤ 2^1120 := Nat.div_le_of_le_mul (h1.trans (le_of_eq (by rw [←pow_add])))
  calc L+L*L/2^96*2^232 ≤ 2^608+2^1120*2^232 := Nat.add_le_add h (Nat.mul_le_mul_right _ h2)
    _ ≤ 2^1400 := by norm_num
theorem rd_b (n D N : ℕ) : Bq (rd n D N List.nil) := by
  rw [rd_eq,List.append_nil]
  intro q hq
  obtain ⟨p,-,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hq)
  refine sq2_le ((Nat.div_le_self _ _).trans ?_)
  have h : dig N p < Xb := dig_lt N p
  rw [Xb_eq] at h
  exact (Nat.mul_le_mul_right _ h.le).trans (le_of_eq (by rw [←pow_add]))
theorem segF_b (D N lo0 : ℕ) (c : Cels) (lo : ℕ) : Bs (segF D N lo0 c lo) := by
  have hc (o n : ℕ) : Bq (cut D N o n) := by unfold cut; simp only [seqN_eq]; exact rd_b _ _ _
  induction c generalizing lo with
  | nil => exact fun H hH => by rw [List.mem_singleton.mp hH]; exact hc _ _
  | cons kl kr ML MR p t ih =>
    intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    · exact hc _ _
    · exact ih _ H hH
/-! ### Cells with the faster weights -/
def momK (kl kr L : ℕ) (p0 : Pts) (qs : List ℕ) : Pts → ℕ → ℕ → ℕ → ℕ → Cel :=
  List.rec (motive := fun _ => Pts → ℕ → ℕ → ℕ → ℕ → Cel)
    (fun _ A B C D => seqN (pk2 A B) fun A => seqN (pk2 C D) fun C => Cel.mk kl kr A C p0)
    (fun q _ ih p A B C D => Pts.rec (motive := fun _ => Cel) (Cel.mk kl kr (nat_lit 0) (nat_lit 0) Pts.nil)
      (fun x u DL DR t _ => seqN (Bp.W.we x L q) fun w =>
        seqN (mu w (bex DL)) fun e => mom1 e u DL A B fun A B => seqN (mu w (bex DR)) fun e => mom1 e u DR C D fun C D => ih t A B C D) p) qs
theorem momK_eq (kl kr L : ℕ) (p0 : Pts) (qs : List ℕ) (p : Pts) (A B C D : ℕ) : momK kl kr L p0 qs p A B C D = moms kl kr L p0 qs p A B C D := by
  induction qs generalizing p A B C D with
  | nil => rfl
  | cons q qs ih =>
    cases p with
    | nil => rfl
    | cons x u DL DR t =>
      have h1 : momK kl kr L p0 (q::qs) (Pts.cons x u DL DR t) A B C D = seqN (Bp.W.we x L q) fun w =>
        seqN (mu w (bex DL)) fun e => mom1 e u DL A B fun A B => seqN (mu w (bex DR)) fun e => mom1 e u DR C D fun C D => momK kl kr L p0 qs t A B C D := rfl
      have h2 : moms kl kr L p0 (q::qs) (Pts.cons x u DL DR t) A B C D = seqN (wei x L q) fun w =>
        mom1 (mu w (bex DL)) u DL A B fun A B => mom1 (mu w (bex DR)) u DR C D fun C D => moms kl kr L p0 qs t A B C D := rfl
      rw [h1,h2,Bp.W.we_eq]
      simp only [seqN_eq,mom1,ih]
def celW (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) : List ℕ → List ℕ → (Cels → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (Cels → Bool) → Bool) (fun _ _ k => k Cels.nil)
    (fun C _ ih cs ks k => seqN (hd ks) fun kl => seqN (hd (tl ks)) fun kr => ptK (points C (hd cs) (hd (tl cs)) kl kr Zs) fun p =>
      Cel.rec (motive := fun _ => Bool) (fun kl kr a c p => ih (tl cs) (tl (tl ks)) fun t => k (Cels.cons kl kr a c p t))
      (seqN (Nat.sub (hd (tl cs)) (hd cs)) fun L => momK kl kr L p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) Cs
theorem celW_eq (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (k : Cels → Bool) : celW Zs qs Cs cs ks k = celK Zs qs Cs cs ks k := by
  induction Cs generalizing cs ks k with
  | nil => rfl
  | cons C t ih =>
    have h : celW Zs qs (C::t) cs ks k = seqN (hd ks) fun kl => seqN (hd (tl ks)) fun kr => ptK (points C (hd cs) (hd (tl cs)) kl kr Zs) fun p =>
      Cel.rec (motive := fun _ => Bool) (fun kl kr a c p => celW Zs qs t (tl cs) (tl (tl ks)) fun t => k (Cels.cons kl kr a c p t))
      (seqN (Nat.sub (hd (tl cs)) (hd cs)) fun L => momK kl kr L p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) := rfl
    have h' : celK Zs qs (C::t) cs ks k = seqN (hd ks) fun kl => seqN (hd (tl ks)) fun kr => ptK (points C (hd cs) (hd (tl cs)) kl kr Zs) fun p =>
      Cel.rec (motive := fun _ => Bool) (fun kl kr a c p => celK Zs qs t (tl cs) (tl (tl ks)) fun t => k (Cels.cons kl kr a c p t))
      (moms kl kr (Nat.sub (hd (tl cs)) (hd cs)) p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) := rfl
    rw [h,h']
    simp only [seqN_eq,momK_eq,ih]
/-! ### The fast test -/
def fastS (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) : Bool :=
  celW Zs qs Cs cs ks fun c => gd (smA c) (seqN (Nat.sub (hd ks) (nat_lit 1600)) fun lo => seqN (lanes lo (nat_lit 51) c (nat_lit 0)) fun D => seqN (lanes lo (nat_lit 103) c (nat_lit 0)) fun N =>
    segK D N lo c lo fun S => ttK TSL (nat_lit 0) fun TT => allF TT sA sB c List.nil S gs es)
theorem fastS_ok {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} (hCs : Cs.length = 13) (hS : KShape ks)
    (h : fastS Zs qs Cs cs ks gs es = true) : check table Zs qs Cs cs ks gs es = true := by
  refine fast_ok hCs hS ?_
  unfold fastS at h
  rw [celW_eq,celK_eq] at h
  simp only [segK_eq,ttK_eq,seqN_eq] at h
  have hA := tables.2.1
  have hB := tables.2.2.1
  rw [gd_iff] at h
  unfold fast
  simp only [seqN_eq]
  rw [gd_iff]
  refine ⟨h.1,?_⟩
  have h2 := h.2
  rw [←hA,←hB] at h2 ⊢
  exact (allF_eq TSL_b _ (fun q hq => absurd hq List.not_mem_nil) (segF_b _ _ _ _ _) gs es).symm.trans h2
end Bp.F
end
end
