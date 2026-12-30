/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWOrd
public import WitsBenchmark.V14SavingRows
@[expose] public section

/-! Prices from above: the two exponentials of a term come from the previous term by one product, rounded up. The exact exponentials
are below these bounds plus the error of the table, and the rates grow with them, so a price that fits the larger sum fits the exact one. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option maxRecDepth 2000
set_option exponentiation.threshold 200000
noncomputable section
namespace RW.OrdU
open RW.Ord Wits.Gaussian.V14.Saving.Hard.Price.Acc Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast
open BW (force both)
def E (x : ℝ) : ℝ := (Q:ℝ)*Real.exp (-x/2000000)
theorem E_pos (x : ℝ) : 0 < E x := mul_pos qpos (Real.exp_pos _)
theorem E_add (x y : ℝ) : E (x+y) = E x*E y/Q := by
  have := qpos.ne'
  unfold E
  rw [show -(x+y)/2000000 = -x/2000000+-y/2000000 by ring,Real.exp_add]
  field_simp
theorem E_neg (x : ℝ) : E (-x) = (Q:ℝ)*Q/E x := by
  have h := E_add x (-x)
  have h0 : E 0 = Q := by unfold E; norm_num
  rw [add_neg_cancel,h0] at h
  have := qpos.ne'
  have := (E_pos x).ne'
  field_simp at h ⊢
  linarith
theorem E_anti {x y : ℝ} (h : x ≤ y) : E y ≤ E x := by
  unfold E
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) qpos.le
theorem hi_up {n : ℕ} (h : n ≤ 4294967295) : ((hiF n:ℕ):ℝ) ≤ E n+20000000000 := by
  rw [hi_eq,hiE,if_pos (show n < 4294967296 by omega)]
  have := (partial_bound (show n < 4294967296 by omega)).1
  rw [Nat.cast_add,show ((error:ℕ):ℝ) = 20000000000 by unfold error; norm_num]
  unfold E; linarith
theorem hi_lo (n : ℕ) : E n ≤ ((hiF n:ℕ):ℝ) := by
  have h := (exp_bounds n).2
  rw [readQ,le_div_iff₀ qpos,←hi_eq] at h
  unfold E; linarith
theorem lo_up (n : ℕ) : ((loF n:ℕ):ℝ) ≤ E n := by
  have h := (exp_bounds n).1
  rw [readQ,div_le_iff₀ qpos,←lo_eq] at h
  unfold E; linarith
theorem lo_lo {n : ℕ} (h : n ≤ 4294967295) : E n ≤ ((loF n:ℕ):ℝ)+20000000000 := by
  rw [lo_eq,loE,if_pos (show n < 4294967296 by omega)]
  have h1 := (partial_bound (show n < 4294967296 by omega)).2
  have h2 : (((2*n+3:ℕ):ℕ):ℝ) ≤ 20000000000 := by exact_mod_cast (show 2*n+3 ≤ 20000000000 by omega)
  unfold E; linarith
def ls (n : Nat) : Nat := Nat.add (loG n) (Nat.add (Nat.mul 2 n) 3)
theorem ls_ok {n : ℕ} (h : n ≤ 4294967295) : E n ≤ ((ls n:ℕ):ℝ) := by
  have e : ls n = loF n+(2*n+3) := by unfold ls; rw [lo_G]; rfl
  rw [e,lo_eq,loE,if_pos (show n < 4294967296 by omega),Nat.cast_add]
  have h1 := (partial_bound (show n < 4294967296 by omega)).2
  unfold E; linarith
theorem div_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ((Nat.succ (a/b):ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans (le_of_eq (Nat.mul_comm _ _))
theorem Q_eq : Q = 100000000000000000000000000000000 := rfl
theorem step_up {U R : ℕ} {x y : ℝ} (hU : E x ≤ U) (hR : E y ≤ R) : E (x+y) ≤ ((Nat.succ (Nat.div (Nat.mul U R) 100000000000000000000000000000000):ℕ):ℝ) := by
  refine le_trans ?_ (div_up (U*R) 100000000000000000000000000000000 (by norm_num))
  rw [E_add,Nat.cast_mul,Q_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul hU hR (E_pos y).le ((E_pos x).le.trans hU)) (Nat.cast_nonneg _)
theorem inv_up {e : ℕ} {x : ℝ} (he : 0 < e) (h : (e:ℝ) ≤ E x) : E (-x) ≤ ((Nat.succ (Nat.div 10000000000000000000000000000000000000000000000000000000000000000 e):ℕ):ℝ) := by
  refine le_trans ?_ (div_up 10000000000000000000000000000000000000000000000000000000000000000 e he)
  rw [E_neg]
  have h1 : (0:ℝ) < e := by exact_mod_cast he
  have h2 : (Q:ℝ)*Q = ((10000000000000000000000000000000000000000000000000000000000000000:ℕ):ℝ) := by rw [Q_eq]; norm_num
  rw [h2]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h1 h
/-! ### The growing side -/
def aHg (N e b U : Nat) : Nat := force (Nat.sub (Nat.div N U) e) fun x => Bool.rec (Nat.succ (Nat.div N x)) b (Nat.beq x 0)
def aGg (N e b U : Nat) : Nat := if Nat.sub (Nat.div N U) e = 0 then b else Nat.succ (Nat.div N (Nat.sub (Nat.div N U) e))
theorem aHg_eq (N e b U : Nat) : aHg N e b U = aGg N e b U := by unfold aHg aGg; rw [fe,rec_beq]
def aH (U : Nat) : Nat := aHg 10000000000000000000000000000000000000000000000000000000000000000 20000000000 100000000000000000000000000000000000000 U
theorem lo_big1 : Nat.ble 200000000000000020000000000 (loF 24000000) = true := by decide +kernel
theorem lo_big2 : ∃ z : ℕ, 200000000000000020000000000 ≤ z ∧ (z:ℝ) ≤ E ((24000000:ℕ):ℝ) := ⟨loF 24000000,BW.ble_iff.mp lo_big1,lo_up 24000000⟩
theorem pos_core {N x e a b k : ℕ} (hx : x ≤ e) (he : 0 < k) (hk : k ≤ e) (hb : Nat.succ (Nat.div N k) ≤ b) : (if e = 0 then a else Nat.succ (Nat.div N e)) ≤ if x = 0 then b else Nat.succ (Nat.div N x) := by
  rw [if_neg (show ¬e = 0 by omega)]
  split
  · exact (Nat.succ_le_succ (Nat.div_le_div_left hk he)).trans hb
  · next h => exact Nat.succ_le_succ (Nat.div_le_div_left hx (Nat.pos_of_ne_zero h))
theorem sub_core {a b c : ℕ} (h : a ≤ b+c) : Nat.sub a c ≤ b := Nat.sub_le_iff_le_add.mpr h
theorem div_core {a b c : ℕ} (h : a/b ≤ c) : Nat.div a b ≤ c := h
theorem nat_core {N n U : ℕ} (hN : (N:ℝ) = (Q:ℝ)*Q) (hn : n ≤ 24000000) (hU : E (-(n:ℝ)) ≤ U) : N/U ≤ loF n+20000000000 ∧ 200000000000000000000000000 ≤ loF n := by
  have hU0 : (0:ℝ) < U := (E_pos _).trans_le hU
  have h1 := lo_lo (show n ≤ 4294967295 by omega)
  generalize loF n = e at h1 ⊢
  have h2 : ((N/U:ℕ):ℝ) ≤ E n := by
    refine Nat.cast_div_le.trans ?_
    have e := E_neg (-(n:ℝ))
    rw [neg_neg] at e
    rw [e,hN]
    exact div_le_div_of_nonneg_left (mul_nonneg qpos.le qpos.le) (E_pos _) hU
  refine ⟨by exact_mod_cast h2.trans h1,?_⟩
  obtain ⟨z,a1,a2⟩ := lo_big2
  have b : E ((24000000:ℕ):ℝ) ≤ E n := E_anti (by exact_mod_cast hn)
  have c : z ≤ e+20000000000 := by exact_mod_cast a2.trans (b.trans h1)
  omega
def aG (N U : ℕ) : ℕ := aGg N 20000000000 100000000000000000000000000000000000000 U
theorem aGg_ok {N d b U e a k : ℕ} (h : Nat.div N U ≤ e+d) (he : 0 < k) (hk : k ≤ e) (hb : Nat.succ (Nat.div N k) ≤ b) : (if e = 0 then a else Nat.succ (Nat.div N e)) ≤ aGg N d b U := by
  unfold aGg
  exact pos_core (sub_core h) he hk hb
theorem aG_ok {N n U : ℕ} (hN : (N:ℝ) = (Q:ℝ)*Q) (hN' : Nat.succ (Nat.div N 200000000000000000000000000) ≤ 100000000000000000000000000000000000000) (hn : n ≤ 24000000) (hU : E (-(n:ℝ)) ≤ U) :
    (if loF n = 0 then 100000000000000000000000000000000000 else Nat.succ (Nat.div N (loF n))) ≤ aG N U := by
  have h := nat_core hN hn hU
  exact aGg_ok (k:=200000000000000000000000000) (div_core h.1) (by norm_num) h.2 hN'
theorem aH_eq (U : ℕ) : aH U = aG 10000000000000000000000000000000000000000000000000000000000000000 U := by
  exact aHg_eq _ _ _ _
theorem posF_eq (e : ℕ) : posF e = if e = 0 then 100000000000000000000000000000000000 else Nat.succ (Nat.div 10000000000000000000000000000000000000000000000000000000000000000 e) := by
  unfold posF
  rw [rec_beq]
theorem N_eq : ((10000000000000000000000000000000000000000000000000000000000000000:ℕ):ℝ) = (Q:ℝ)*Q := by rw [Q_eq]; norm_num
theorem N_le : Nat.succ (Nat.div 10000000000000000000000000000000000000000000000000000000000000000 200000000000000000000000000) ≤ 100000000000000000000000000000000000000 := by decide +kernel
theorem aH_ok {n U : ℕ} (hn : n ≤ 24000000) (hU : E (-(n:ℝ)) ≤ U) : posF (loF n) ≤ aH U := by
  rw [aH_eq,posF_eq]
  exact aG_ok N_eq N_le hn hU
/-! ### The rates grow -/
theorem quad_mono {l j b b' : ℕ} (h : b ≤ b') (h' : b'*4611686018427387904 < l*100000000000000000000000000000000) :
    quadF l b j ≤ Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul l 100000000000000000000000000000000) j) j) b') (Nat.mul 1600 (Nat.sub (Nat.mul l 100000000000000000000000000000000) (Nat.mul b' 4611686018427387904)))) := by
  refine Nat.succ_le_succ (Nat.div_le_div ?_ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)) ?_)
  · show l*b*100000000000000000000000000000000*j*j ≤ l*100000000000000000000000000000000*j*j*b'
    calc l*b*100000000000000000000000000000000*j*j = l*100000000000000000000000000000000*j*j*b := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  · exact Nat.mul_ne_zero (by norm_num) (Nat.sub_ne_zero_of_lt h')
theorem div_cross {x y x' y' : ℕ} (h : x*y' ≤ x'*y) (h' : 0 < y → 0 < y') : x/y ≤ x'/y' := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · rw [hy,Nat.div_zero]; exact Nat.zero_le _
  · rw [Nat.le_div_iff_mul_le (h' hy)]
    refine Nat.le_of_mul_le_mul_right ?_ hy
    calc x/y*y'*y = x/y*y*y' := by ring
      _ ≤ x*y' := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := h
theorem lin_mono {u u' m l b b' j : ℕ} (hu : u ≤ u') (hb : b ≤ b') : linF u m l b j ≤ linF u' m l b' j := by
  refine Nat.add_le_add (Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_right _ hu))) (Nat.succ_le_succ (div_cross ?_ ?_))
  · show u*u*(b*4611686018427387904-l*100000000000000000000000000000000)*(l*b'*100000000000000000000000000000000) ≤ u'*u'*(b'*4611686018427387904-l*100000000000000000000000000000000)*(l*b*100000000000000000000000000000000)
    have h1 : (b*4611686018427387904-l*100000000000000000000000000000000)*b' ≤ (b'*4611686018427387904-l*100000000000000000000000000000000)*b := by
      rw [Nat.sub_mul,Nat.sub_mul,show b*4611686018427387904*b' = b'*4611686018427387904*b by ring]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _
    calc _ = u*u*((b*4611686018427387904-l*100000000000000000000000000000000)*b')*(l*100000000000000000000000000000000) := by ring
      _ ≤ u'*u'*((b'*4611686018427387904-l*100000000000000000000000000000000)*b)*(l*100000000000000000000000000000000) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hu hu) h1)
      _ = _ := by ring
  · show 0 < l*b*100000000000000000000000000000000 → 0 < l*b'*100000000000000000000000000000000
    intro h
    have h2 : 0 < l*b := Nat.pos_of_ne_zero fun h0 => by rw [h0,Nat.zero_mul] at h; exact lt_irrefl 0 h
    exact Nat.mul_pos (lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ hb)) (by norm_num)
/-! ### The sum -/
def tA (B lj lq b U : Nat) : Nat := force (minF (Nat.add U 20000000000) B) fun a => Nat.mul b (Nat.succ (Nat.div (Nat.mul lj a) (Nat.mul 1600 (Nat.sub lq (Nat.mul a 4611686018427387904)))))
def tB (j4 C mw c1 c2 l lq b i U V : Nat) : Nat :=
  force (Nat.succ (Nat.div (Nat.mul mw (Nat.add V 20000000000)) 2951479051793528258560)) fun u => force (Bool.rec (aH U) (Nat.add U 20000000000) (Nat.ble (Nat.mul j4 i) C)) fun a =>
    Nat.mul b (Nat.add (Nat.succ (Nat.div (Nat.mul u c1) c2))
      (Nat.succ (Nat.div (Nat.mul (Nat.mul u u) (Nat.sub (Nat.mul a 4611686018427387904) lq)) (Nat.mul (Nat.mul l a) 100000000000000000000000000000000))))
def up (U R : Nat) : Nat := Nat.succ (Nat.div (Nat.mul U R) 100000000000000000000000000000000)
def go (j4 C B lj lq mw c1 c2 l R r : Nat) (L : List Nat) : Nat → Nat → Nat → Nat → Nat := List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ => 0)
  (fun b _ ih c i U V => force (up U R) fun U1 => Nat.rec (motive := fun _ => Nat) (force (up V r) fun V1 => Nat.add (ih 0 (Nat.succ i) U1 V1) (tB j4 C mw c1 c2 l lq b i U V))
    (fun c _ => Nat.add (ih c (Nat.succ i) U1 V) (tA B lj lq b U)) c) L
section
variable {m l j cut h w B R r : ℕ}
local notation "j4" => Nat.mul 250 j
local notation "CC" => C0 j
local notation "SP" => spreadF m l j cut (fun _ => (h,w))
local notation "GO" => go j4 CC B (Nat.mul (Nat.mul (Nat.mul l 100000000000000000000000000000000) j) j) (Nat.mul l 100000000000000000000000000000000) (Nat.mul m w)
  (Nat.add (Nat.mul (Nat.mul 80 j) m) (Nat.mul (Nat.mul 10 j) j)) (Nat.mul 1600 m) l R r
theorem term_A {i U : ℕ} (hc : cut ≤ 1000) (hC : CC ≤ 4294967295) (hB : B = ratF (Nat.mul j4 (Nat.sub cut 1)) CC) (hl : B*4611686018427387904 < l*100000000000000000000000000000000)
    (hi : i < cut) (hU : E ((CC:ℝ)-(j4:ℕ)*(i:ℝ)) ≤ U) :
    SP i ≤ tA B (Nat.mul (Nat.mul (Nat.mul l 100000000000000000000000000000000) j) j) (Nat.mul l 100000000000000000000000000000000) (at' BH (Nat.add (Nat.sub 999 i) (Nat.sub i 1000))) U := by
  have h1 : Nat.mul j4 i ≤ CC := by
    show 250*j*i ≤ 249750*j+625*j*j
    have : 250*j*i ≤ 250*j*999 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 : ratF (Nat.mul j4 i) CC ≤ Nat.add U 20000000000 := by
    unfold ratF
    rw [rec_ble,if_pos h1]
    have h3 := hi_up (n:=Nat.sub CC (Nat.mul j4 i)) (le_trans (Nat.sub_le _ _) hC)
    have h4 : ((Nat.sub CC (Nat.mul j4 i):ℕ):ℝ) = (CC:ℝ)-(j4:ℕ)*(i:ℝ) := by
      show ((CC-j4*i:ℕ):ℝ) = _
      rw [Nat.cast_sub (show j4*i ≤ CC from h1),Nat.cast_mul]
    rw [h4] at h3
    have : ((hiF (Nat.sub CC (Nat.mul j4 i)):ℕ):ℝ) ≤ ((U+20000000000:ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold tA spreadF rateF
  rw [fe,rec_ble,if_pos (show Nat.succ i ≤ cut from hi),th ⟨Nat.add (Nat.sub 999 i) (Nat.sub i 1000),by show 999-i+(i-1000) < 1001; omega⟩]
  dsimp only
  generalize bellHF (Nat.add (Nat.sub 999 i) (Nat.sub i 1000)) = q
  refine Nat.mul_le_mul_left q ?_
  rw [show Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j) = CC from rfl,←hB,min_eq,min_eq]
  refine quad_mono (min_le_min_right _ h2) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (min_le_right _ _)) hl)
theorem term_B {i U V : ℕ} (hC : CC ≤ 4294967295) (hm : 1000*m*2000 ≤ 4294967295) (hx : 250*j*2000 ≤ CC+24000000)
    (hi : cut ≤ i) (h2 : i < 2000) (hU : E ((CC:ℝ)-(j4:ℕ)*(i:ℝ)) ≤ U) (hV : E ((1000*m*(i-h):ℕ):ℝ) ≤ V) :
    SP i ≤ tB j4 CC (Nat.mul m w) (Nat.add (Nat.mul (Nat.mul 80 j) m) (Nat.mul (Nat.mul 10 j) j)) (Nat.mul 1600 m) l (Nat.mul l 100000000000000000000000000000000)
      (at' BH (Nat.add (Nat.sub 999 i) (Nat.sub i 1000))) i U V := by
  have hu : upF m w h i ≤ Nat.succ (Nat.div (Nat.mul (Nat.mul m w) (Nat.add V 20000000000)) 2951479051793528258560) := by
    refine Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_))
    have h3 := hi_up (n:=1000*m*(i-h)) ((Nat.mul_le_mul_left _ (by omega)).trans hm)
    have : ((hiF (1000*m*(i-h)):ℕ):ℝ) ≤ ((V+20000000000:ℕ):ℝ) := by push_cast at h3 hV ⊢; linarith
    exact_mod_cast this
  have hb : ratF (Nat.mul j4 i) CC ≤ Bool.rec (aH U) (Nat.add U 20000000000) (Nat.ble (Nat.mul j4 i) CC) := by
    unfold ratF
    rw [rec_ble,rec_ble]
    split
    · next h1 =>
      have h3 := hi_up (n:=Nat.sub CC (Nat.mul j4 i)) (le_trans (Nat.sub_le _ _) hC)
      have h4 : ((Nat.sub CC (Nat.mul j4 i):ℕ):ℝ) = (CC:ℝ)-(j4:ℕ)*(i:ℝ) := by
        show ((CC-j4*i:ℕ):ℝ) = _
        rw [Nat.cast_sub (show j4*i ≤ CC from h1),Nat.cast_mul]
      rw [h4] at h3
      have : ((hiF (Nat.sub CC (Nat.mul j4 i)):ℕ):ℝ) ≤ ((U+20000000000:ℕ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    · next h1 =>
      have h1 : CC ≤ j4*i := (not_le.mp h1).le
      refine aH_ok ?_ ?_
      · show j4*i-CC ≤ 24000000
        have : j4*i ≤ 250*j*2000 := Nat.mul_le_mul_left _ h2.le
        omega
      · have h4 : ((Nat.sub (Nat.mul j4 i) CC:ℕ):ℝ) = (j4:ℕ)*(i:ℝ)-(CC:ℝ) := by
          show ((j4*i-CC:ℕ):ℝ) = _
          rw [Nat.cast_sub h1,Nat.cast_mul]
        rw [h4,neg_sub]; exact hU
  unfold tB spreadF rateF
  rw [fe,fe,rec_ble,if_neg (show ¬Nat.succ i ≤ cut from by show ¬(i+1 ≤ cut); omega),th ⟨Nat.add (Nat.sub 999 i) (Nat.sub i 1000),by show 999-i+(i-1000) < 1001; omega⟩]
  dsimp only
  generalize bellHF (Nat.add (Nat.sub 999 i) (Nat.sub i 1000)) = q
  exact Nat.mul_le_mul_left q (lin_mono hu hb)
theorem go_ge (hc : cut ≤ 1000) (hh : h ≤ cut) (hC : CC ≤ 4294967295) (hm : 1000*m*2000 ≤ 4294967295) (hx : 250*j*2000 ≤ CC+24000000)
    (hB : B = ratF (Nat.mul j4 (Nat.sub cut 1)) CC) (hl : B*4611686018427387904 < l*100000000000000000000000000000000) (hR : E (-((j4:ℕ):ℝ)) ≤ R) (hr : E ((1000*m:ℕ):ℝ) ≤ r)
    (L : List ℕ) (c i U V : ℕ) (hL : i+L.length = 2000) (hW : ∀ q, q < L.length → L.getD q 0 = at' BH (Nat.add (Nat.sub 999 (i+q)) (Nat.sub (i+q) 1000)))
    (hci : i+c = cut ∨ c = 0 ∧ cut ≤ i) (hU : E ((CC:ℝ)-(j4:ℕ)*(i:ℝ)) ≤ U) (hV : E ((1000*m*(max i cut-h):ℕ):ℝ) ≤ V) : totF SP i L.length ≤ GO L c i U V := by
  induction L generalizing c i U V with
  | nil => exact Nat.zero_le _
  | cons b L ih =>
    have hb : b = at' BH (Nat.add (Nat.sub 999 i) (Nat.sub i 1000)) := hW 0 (Nat.succ_pos _)
    rw [List.length_cons] at hL
    have hW' : ∀ q, q < L.length → L.getD q 0 = at' BH (Nat.add (Nat.sub 999 (i+1+q)) (Nat.sub (i+1+q) 1000)) := fun q hq => by
      have := hW (q+1) (by rw [List.length_cons]; omega)
      rw [List.getD_cons_succ] at this
      rw [this,show i+(q+1) = i+1+q by omega]
    have hU' : E ((CC:ℝ)-(j4:ℕ)*((i+1:ℕ):ℝ)) ≤ ((up U R:ℕ):ℝ) := by
      have := step_up hU hR
      rwa [show (CC:ℝ)-(j4:ℕ)*(i:ℝ)+-((j4:ℕ):ℝ) = (CC:ℝ)-(j4:ℕ)*((i+1:ℕ):ℝ) by push_cast; ring] at this
    rw [List.length_cons,tot_head]
    cases c with
    | zero =>
      have hi : cut ≤ i := by omega
      have e : GO (b::L) 0 i U V = force (up U R) fun U1 => force (up V r) fun V1 => Nat.add (GO L 0 (Nat.succ i) U1 V1) (tB j4 CC (Nat.mul m w)
        (Nat.add (Nat.mul (Nat.mul 80 j) m) (Nat.mul (Nat.mul 10 j) j)) (Nat.mul 1600 m) l (Nat.mul l 100000000000000000000000000000000) b i U V) := rfl
      rw [e,fe,fe]
      rw [max_eq_left hi] at hV
      refine Nat.add_le_add (ih 0 (i+1) _ _ (by omega) hW' (Or.inr ⟨rfl,by omega⟩) hU' ?_) ?_
      · have := step_up hV hr
        rw [max_eq_left (by omega)]
        rwa [show ((1000*m*(i-h):ℕ):ℝ)+((1000*m:ℕ):ℝ) = ((1000*m*(i+1-h):ℕ):ℝ) by rw [←Nat.cast_add,show i+1-h = i-h+1 by omega,Nat.mul_add,Nat.mul_one]] at this
      · rw [hb]; exact term_B hC hm hx hi (by omega) hU hV
    | succ c =>
      have hi : i < cut := by omega
      have e : GO (b::L) (c+1) i U V = force (up U R) fun U1 => Nat.add (GO L c (Nat.succ i) U1 V) (tA B (Nat.mul (Nat.mul (Nat.mul l 100000000000000000000000000000000) j) j) (Nat.mul l 100000000000000000000000000000000) b U) := rfl
      rw [e,fe]
      refine Nat.add_le_add (ih c (i+1) _ _ (by omega) hW' (Or.inl (by omega)) hU' ?_) ?_
      · rw [max_eq_right (by omega)] at hV ⊢; exact hV
      · rw [hb]; exact term_A hc hC hB hl hi hU
end
theorem fit_mono {p j t t' : ℕ} (h : t ≤ t') (e : fitT p j t' = true) : fitT p j t = true := by
  refine BW.ble_iff.mpr (le_trans ?_ (BW.ble_iff.mp e))
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _
/-- the test of a price -/
def pri (m l p j cut h w : Nat) : Bool := force (Nat.mul 250 j) fun j4 => force (C0 j) fun C => force (Nat.mul l 100000000000000000000000000000000) fun lq =>
  force (ratG (Nat.mul j4 (Nat.sub cut 1)) C) fun B => force (Nat.mul (Nat.mul lq j) j) fun lj => force (loG j4) fun e => force (Nat.mul 1000 m) fun m0 =>
  both (both (both (Nat.ble cut 1000) (Nat.ble h cut)) (both (Nat.ble C 4294967295) (Nat.ble (Nat.mul m0 2000) 4294967295)))
    (both (both (Nat.ble (Nat.mul j4 2000) (Nat.add C 24000000)) (Nat.ble (Nat.succ (Nat.mul B 4611686018427387904)) lq))
      (both (Nat.ble 1 e) (force (Nat.succ (Nat.div 10000000000000000000000000000000000000000000000000000000000000000 e)) fun R =>
        force (ls m0) fun r => force (ls C) fun U => force (ls (Nat.mul m0 (Nat.sub cut h))) fun V =>
        force (Nat.mul m w) fun mw => force (Nat.add (Nat.mul (Nat.mul 80 j) m) (Nat.mul (Nat.mul 10 j) j)) fun c1 => force (Nat.mul 1600 m) fun c2 =>
        force (go j4 C B lj lq mw c1 c2 l R r WL cut 0 U V) fun t => fitT p j t)))
theorem pri_ok {m l p j cut h w : Nat} (e : pri m l p j cut h w = true) : Priced m l p j cut (fun _ => (h,w)) := by
  unfold pri at e
  simp only [fe,BW.both_iff,BW.ble_iff,lo_G,rat_G] at e
  obtain ⟨⟨⟨h1,h2⟩,h3,h4⟩,⟨h5,h6⟩,h7,h8⟩ := e
  obtain ⟨w1,w2⟩ := chW_ok WL_ok
  rw [Nat.zero_add] at w1
  refine priced_ok (BW.ble_iff.mpr h6) (fit_mono ?_ h8)
  have h0 := go_ge (w:=w) h1 h2 h3 h4 h5 rfl h6 (inv_up h7 (lo_up _)) (ls_ok (n:=1000*m) (le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h4)) WL cut 0 (ls (C0 j)) (ls (Nat.mul (Nat.mul 1000 m) (Nat.sub cut h))) (by rw [Nat.zero_add]; exact w1) w2
    (Or.inl (Nat.zero_add _)) (by rw [Nat.cast_zero,mul_zero,sub_zero]; exact ls_ok h3) (by rw [max_eq_right (Nat.zero_le _)]; exact ls_ok (n:=1000*m*(cut-h)) ((Nat.mul_le_mul_left _ (by omega)).trans h4))
  rw [w1] at h0
  exact h0
end RW.OrdU
end
