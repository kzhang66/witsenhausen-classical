module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP81Mid
@[expose] public section

/-! A short leaf for two simultaneous convolutions. Each original block is
split into smaller blocks of equal total length. The final equality takes
the result all the way back to the original checker. -/
namespace Wits.Gaussian.V14.Phase.Light.Narrow
open Wits.Gaussian.V14.Phase Polynomial
open Wits.Gaussian.V14.Phase.Light.Mid (Small R7_pos cnv cnv_zero cnv_split cnv_mod cnv_le
  pol pol_eval coeff_cnv dg dg_big eval_dg dg_mul land_mask mask_eq shr_eq shl_eq
  raysG raysG_cons rib chargeC okR okR_ok)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 7000
set_option autoImplicit false

/-! ### Two digits at once -/
/-- `s` holds the digits `n-1` of `r*h` and `r*k` in its cells 8 and 17. -/
def Got (n r h k s B : ℕ) : Prop :=
  ∃ p : ℕ[X], p.eval R7 = s ∧ (∀ i, p.coeff i ≤ B) ∧ p.coeff 8 = cnv r h n ∧ p.coeff 17 = cnv r k n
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
theorem Got.leaf {a b r h k : ℕ} (hr : Small a r) (hh : Small b h) (hk : Small b k) (lr : r < R7^9) (lh : h < R7^9) :
    Got 9 r h k (r*(h+k*R7^9)) (9*(2*(a*b))) := by
  refine ⟨pol r*pol h+X^9*(pol r*pol k),?_,fun i => ?_,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,pol_eval,pol_eval,pol_eval];ring
  · rw [coeff_add,coeff_X_pow_mul',coeff_cnv]
    have t := cnv_le hr hh lr (i+1)
    split
    · rw [coeff_cnv];have u := cnv_le hr hk lr (i-9+1);linarith only [t,u]
    · linarith only [t,Nat.zero_le (9*(a*b))]
  · rw [coeff_add,coeff_X_pow_mul',coeff_cnv,ite_eq_right (by norm_num),add_zero]
  · rw [coeff_add,coeff_X_pow_mul',ite_eq_left (by norm_num),coeff_cnv,coeff_cnv]
    have : cnv r h (17+1) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.lt_or_ge i 9 with g|g
      · rw [dg_big lh (show 9 ≤ 17+1-1-i by omega),mul_zero]
      · rw [dg_big lr g,zero_mul]
    rw [this,zero_add]

/-! ### The table -/
inductive BT | leaf (x : ℕ) | node (w m : ℕ) (a b c d : BT)
noncomputable def bt {α : Type} : ℕ → ℕ → ℕ → (BT → α) → α :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (BT → α) → α) (fun h k f => BW.force (Nat.add h (Nat.shiftLeft k 24768)) fun x => f (.leaf x))
  (fun n ih h k f => BW.force h fun h => BW.force k fun k => BW.force (Nat.mul 24768 (Nat.pow 4 n)) fun w => BW.force (Nat.sub (Nat.shiftLeft 1 w) 1) fun m =>
    ih (Nat.land h m) (Nat.land k m) fun a =>
    ih (Nat.land (Nat.shiftRight h w) m) (Nat.land (Nat.shiftRight k w) m) fun b =>
    ih (Nat.land (Nat.shiftRight h (Nat.mul w 2)) m) (Nat.land (Nat.shiftRight k (Nat.mul w 2)) m) fun c =>
    ih (Nat.shiftRight h (Nat.mul w 3)) (Nat.shiftRight k (Nat.mul w 3)) fun d => f (.node w m a b c d))
def Tr : ℕ → ℕ → ℕ → BT
  | 0,h,k => .leaf (h+k*R7^9)
  | n+1,h,k => .node (2752*(9*4^n)) (R7^(9*4^n)-1)
      (Tr n (h%R7^(9*4^n)) (k%R7^(9*4^n))) (Tr n (h/R7^(9*4^n)%R7^(9*4^n)) (k/R7^(9*4^n)%R7^(9*4^n)))
      (Tr n (h/R7^(9*4^n*2)%R7^(9*4^n)) (k/R7^(9*4^n*2)%R7^(9*4^n))) (Tr n (h/R7^(9*4^n*3)) (k/R7^(9*4^n*3)))
theorem shl_9 (k : ℕ) : Nat.shiftLeft k 24768 = k*R7^9 := by rw [show (24768:ℕ) = 2752*9 by norm_num];exact shl_eq _ _
theorem bt_eq {α : Type} : ∀ (n h k : ℕ) (f : BT → α), bt n h k f = f (Tr n h k)
  | 0,h,k,f => by
    have e : bt 0 h k f = BW.force (h+Nat.shiftLeft k 24768) fun x => f (.leaf x) := rfl
    rw [e,shl_9,BW.force_eq];rfl
  | n+1,h,k,f => by
    have w : Nat.mul 24768 (Nat.pow 4 n) = 2752*(9*4^n) := by change 24768*4^n = _;ring
    have e : bt (n+1) h k f = (fun w m => bt n (Nat.land h m) (Nat.land k m) fun a =>
      bt n (Nat.land (Nat.shiftRight h w) m) (Nat.land (Nat.shiftRight k w) m) fun b =>
      bt n (Nat.land (Nat.shiftRight h (w*2)) m) (Nat.land (Nat.shiftRight k (w*2)) m) fun c =>
      bt n (Nat.shiftRight h (w*3)) (Nat.shiftRight k (w*3)) fun d => f (.node w m a b c d))
      (Nat.mul 24768 (Nat.pow 4 n)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24768 (Nat.pow 4 n))) 1) := rfl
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

theorem P_ok {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∀ (n r h k : ℕ), Small a r → Small b h → Small b k → r < R7^(9*4^n) → h < R7^(9*4^n) →
    Got (9*4^n) r h k (P (Tr n h k) r) (9*4^n*(2*(a*b)))
  | 0,r,h,k,hr,hh,hk,lr,lh => by
    rw [pow_zero,mul_one] at *
    exact Got.leaf hr hh hk lr lh
  | n+1,r,h,k,hr,hh,hk,lr,lh => by
    rw [show 9*4^(n+1) = (9*4^n+9*4^n)+(9*4^n+9*4^n) by ring] at *
    have e : P (Tr (n+1) h k) r = (P (Tr n (h/R7^(9*4^n*3)) (k/R7^(9*4^n*3))) (Nat.land r (R7^(9*4^n)-1)) +
        P (Tr n (h/R7^(9*4^n*2)%R7^(9*4^n)) (k/R7^(9*4^n*2)%R7^(9*4^n))) (Nat.land (Nat.shiftRight r (2752*(9*4^n))) (R7^(9*4^n)-1))) +
        (P (Tr n (h/R7^(9*4^n)%R7^(9*4^n)) (k/R7^(9*4^n)%R7^(9*4^n))) (Nat.land (Nat.shiftRight r (2752*(9*4^n)*2)) (R7^(9*4^n)-1)) +
        P (Tr n (h%R7^(9*4^n)) (k%R7^(9*4^n))) (Nat.shiftRight r (2752*(9*4^n)*3))) := rfl
    rw [e,mul_assoc 2752,mul_assoc 2752,land_mask,land_mask,land_mask,shr_eq,shr_eq,shr_eq]
    clear e
    have ih := P_ok ha hb n
    set M := 9*4^n with hM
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

/-- Trees of 576 cells, the last one first: the blocks `z ≤ i < z+n` of the table; the blocks below `z` stay the unevaluated term `L₀`. -/
noncomputable def tsG {α : Type} (b : ℕ → ℕ → (BT → α) → α) (H K z : ℕ) (L₀ : List BT) : ℕ → (List BT → α) → α :=
  Nat.rec (motive := fun _ => (List BT → α) → α) (fun f => f L₀) (fun n ih f => ih fun L =>
    BW.force (Nat.sub (Nat.shiftLeft 1 1585152) 1) fun m => BW.force (Nat.mul 1585152 (Nat.add z n)) fun w =>
    b (Nat.land (Nat.shiftRight H w) m) (Nat.land (Nat.shiftRight K w) m) fun t => f (List.cons t L))
theorem tsG_succ {α : Type} (b : ℕ → ℕ → (BT → α) → α) (H K z : ℕ) (L₀ : List BT) (n : ℕ) (f : List BT → α) : tsG b H K z L₀ (n+1) f = tsG b H K z L₀ n fun L =>
    b (Nat.land (Nat.shiftRight H (Nat.mul 1585152 (Nat.add z n))) (Nat.sub (Nat.shiftLeft 1 1585152) 1))
      (Nat.land (Nat.shiftRight K (Nat.mul 1585152 (Nat.add z n))) (Nat.sub (Nat.shiftLeft 1 1585152) 1)) fun t => f (List.cons t L) := rfl
def TL (H K : ℕ) : ℕ → List BT
  | 0 => []
  | n+1 => Tr 3 (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576) :: TL H K n
noncomputable def ts {α : Type} (H K z : ℕ) : ℕ → (List BT → α) → α := tsG (bt 3) H K z (TL H K z)
theorem ts_eq {α : Type} (H K z : ℕ) : ∀ (n : ℕ) (f : List BT → α), ts H K z n f = f (TL H K (z+n))
  | 0,_ => rfl
  | n+1,f => by
    have w : Nat.mul 1585152 (Nat.add z n) = 2752*(576*(z+n)) := by change 1585152*(z+n) = _;ring
    unfold ts
    rw [tsG_succ,w,show (1585152:ℕ) = 2752*576 by norm_num]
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
noncomputable def sq (m : ℕ) (L : List BT) : ℕ → ℕ → ℕ := sqG 1585152 m L
theorem sq_cons (m : ℕ) (t : BT) (L : List BT) (r a : ℕ) : sq m (t::L) r a =
    BW.pick (Nat.beq r 0) a (sq m L (Nat.shiftRight r 1585152) (Nat.add a (P t (Nat.land r m)))) := sqG_cons _ m t L r a
theorem sq_ok {a b H K : ℕ} (ha : 0 < a) (hb : 0 < b) (hH : Small b H) (hK : Small b K) : ∀ (n r v : ℕ), Small a r →
    ∃ s, sq (R7^576-1) (TL H K n) r v = v+s ∧ Got (576*n) r H K s (576*n*(2*(a*b)))
  | 0,r,v,_ => ⟨0,rfl,by rw [mul_zero,zero_mul];exact Got.nil r H K⟩
  | n+1,r,v,hr => by
    cases hz : Nat.beq r 0
    · have e : sq (R7^576-1) (TL H K (n+1)) r v = sq (R7^576-1) (TL H K n) (Nat.shiftRight r (2752*576))
          (v+P (Tr 3 (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576)) (Nat.land r (R7^576-1))) := by
        rw [show TL H K (n+1) = Tr 3 (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576) :: TL H K n from rfl,sq_cons,hz,show (1585152:ℕ) = 2752*576 by norm_num]
        rfl
      rw [e,land_mask,shr_eq]
      obtain ⟨s,s₁,s₂⟩ := sq_ok ha hb hH hK n (r/R7^576)
        (v+P (Tr 3 (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576)) (r%R7^576)) (hr.high _)
      have Q : 0 < R7^576 := pow_pos R7_pos _
      have g := P_ok ha hb 3 (r%R7^576) (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576) (hr.low ha _) ((hH.high _).low hb _) ((hK.high _).low hb _)
        (by rw [show 9*4^3 = 576 by norm_num];exact Nat.mod_lt _ Q) (by rw [show 9*4^3 = 576 by norm_num];exact Nat.mod_lt _ Q)
      rw [show 9*4^3 = 576 by norm_num] at g
      refine ⟨_,by rw [s₁,add_assoc],?_⟩
      rw [show 576*(n+1) = 576+576*n by ring,add_mul]
      refine Got.join ?_ ?_
      · refine Got.congr (h:=H/R7^(576*n)) (k:=K/R7^(576*n)) g rfl rfl
      · refine Got.congr (h:=H) (k:=K) ?_ (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm
        obtain ⟨p,p₁,p₂,p₃,p₄⟩ := s₂
        exact ⟨p,p₁,p₂,by rw [p₃,cnv_mod],by rw [p₄,cnv_mod]⟩
    · have hz := Nat.eq_of_beq_eq_true hz
      subst hz
      refine ⟨0,?_,Got.zero ..⟩
      rw [show TL H K (n+1) = Tr 3 (H/R7^(576*n)%R7^576) (K/R7^(576*n)%R7^576) :: TL H K n from rfl,sq_cons];rfl

/-- The two cells `j` of `r*H` and `r*K`. -/
noncomputable def cellsG {α : Type} (Bf : ℕ → ℕ) (Rf : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (Sf : ℕ → ℕ → ℕ → ℕ) (yf tf : ℕ → ℕ) (r j : ℕ) (f : ℕ → ℕ → α) : α :=
  BW.force (Bf j) fun B => BW.force (Rf r B j) fun R => BW.force m fun m => BW.force (Sf m B R) fun s => BW.force (yf s) fun y => BW.force (tf s) fun t => f y t
theorem cellsG_eq {α : Type} (Bf : ℕ → ℕ) (Rf : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (Sf : ℕ → ℕ → ℕ → ℕ) (yf tf : ℕ → ℕ) (r j : ℕ) (f : ℕ → ℕ → α) :
    cellsG Bf Rf m Sf yf tf r j f = f (yf (Sf m (Bf j) (Rf r (Bf j) j))) (tf (Sf m (Bf j) (Rf r (Bf j) j))) := rfl
noncomputable def cells {α : Type} (T : ℕ) (L : List BT) (r j : ℕ) (f : ℕ → ℕ → α) : α :=
  cellsG (fun j => Nat.succ (Nat.div j 576)) (fun r B j => Nat.shiftLeft r (Nat.mul 2752 (Nat.sub (Nat.mul 576 B) (Nat.succ j)))) (Nat.sub (Nat.shiftLeft 1 1585152) 1)
    (fun m B R => sq m (dr (Nat.sub T B) L) R 0) (fun s => Nat.land (Nat.shiftRight s 22016) (Nat.sub (Nat.shiftLeft 1 2752) 1))
    (fun s => Nat.land (Nat.shiftRight s 46784) (Nat.sub (Nat.shiftLeft 1 2752) 1)) r j f
theorem mask_one : Nat.sub (Nat.shiftLeft 1 2752) 1 = R7^1-1 := by have := mask_eq 1;rwa [mul_one] at this
theorem mask_tree : Nat.sub (Nat.shiftLeft 1 1585152) 1 = R7^576-1 := by rw [show (1585152:ℕ) = 2752*576 by norm_num];exact mask_eq _
theorem shr_8 (s : ℕ) : Nat.shiftRight s 22016 = s/R7^8 := by rw [show (22016:ℕ) = 2752*8 by norm_num];exact shr_eq _ _
theorem shr_17 (s : ℕ) : Nat.shiftRight s 46784 = s/R7^17 := by rw [show (46784:ℕ) = 2752*17 by norm_num];exact shr_eq _ _
theorem cells_unf {α : Type} (T : ℕ) (L : List BT) (r j : ℕ) (f : ℕ → ℕ → α) : cells T L r j f =
      (fun s => f (dg s 8) (dg s 17)) (sq (R7^576-1) (dr (T-(j/576+1)) L) (r*R7^(576*(j/576+1)-(j+1))) 0) := by
  unfold cells
  rw [cellsG_eq,mask_tree]
  simp only [mask_one,land_mask,shr_8,shr_17]
  simp only [pow_one]
  rw [show Nat.shiftLeft r (Nat.mul 2752 (Nat.sub (Nat.mul 576 (Nat.succ (Nat.div j 576))) (Nat.succ j))) = r*R7^(576*(j/576+1)-(j+1)) from shl_eq r _]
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
theorem bound_a {B : ℕ} (hB : B ≤ 32) : 576*B*(2*(2^448*2^2256)) < R7 := by
  refine (Nat.mul_le_mul_right _ (show 576*B ≤ 2^15 from (Nat.mul_le_mul_left 576 hB).trans (by norm_num))).trans_lt ?_
  unfold R7 slot
  rw [←pow_add,←pow_succ',←pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
theorem bound_b : 8192*(2^448*2^2256) < R7 := by
  unfold R7 slot
  rw [show 8192 = 2^13 by norm_num,←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
theorem place {j T : ℕ} (hj : j < 576*T) : ∃ B d, B = j/576+1 ∧ B ≤ T ∧ 576*B = d+(j+1) :=
  ⟨j/576+1,576*(j/576+1)-(j+1),rfl,by omega,by omega⟩
theorem cells_eq {α : Type} {r H K j T : ℕ} (hT : T ≤ 32) (hr : Small (2^448) r) (lr : r < R7^8192) (hH : Small (2^2256) H) (hK : Small (2^2256) K)
    (hj : j < 576*T) (f : ℕ → ℕ → α) : cells T (TL H K T) r j f = f (dg (r*H) j) (dg (r*K) j) := by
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
  have shift : ∀ x, cnv (r*R7^d) x (576*B) = cnv r x (j+1) := by
    intro x
    rw [hd,cnv_split,Nat.mul_mod_left,cnv_zero,zero_add,Nat.mul_div_cancel _ (pow_pos R7_pos d),cnv_mod]
  have fin : ∀ {x}, Small (2^2256) x → dg (r*x) j = cnv r x (j+1) := by
    intro x hx
    exact dg_mul fun i => (cnv_le hr hx lr i).trans_lt bound_b
  have g₁ := eval_dg 8 p C
  have g₂ := eval_dg 17 p C
  rw [p₁,p₃,shift,←fin hH] at g₁
  rw [p₁,p₄,shift,←fin hK] at g₂
  change f (dg s 8) (dg s 17) = _
  rw [g₁,g₂]

/-- The rays `xs`; the density is added to `v` with origin `o`. -/
noncomputable def rays (c o s T : ℕ) (L : List BT) (f : ℕ → Bool) (l : List Pair) : ℕ → Bool :=
  raysG (fun x => rib c x.1.a x.1.b x.1.d x.1.e) (fun x => anchor7 x.1) (fun x => tag7 x.1) (fun r j => okR T r j) (fun r j k => cells (2*T) L r j k)
    (fun x q y t => inDomain7 x.1 && Nat.ble s q && chargeC x.1 y t == x.1.target && inDomain7 (second x) && chargeC (second x) y t == x.2)
    (fun q => Nat.sub 18204 q) (fun w q => Nat.shiftLeft w (Nat.mul 2752 (Nat.sub q o))) f l

theorem rays_cons (c o s T : ℕ) (L : List BT) (f : ℕ → Bool) (x : Pair) (xs : List Pair) (v : ℕ) : rays c o s T L f (x::xs) v =
    cond (okR T (rib c x.1.a x.1.b x.1.d x.1.e) (Nat.sub 18204 (anchor7 x.1))) (cells (2*T) L (rib c x.1.a x.1.b x.1.d x.1.e) (Nat.sub 18204 (anchor7 x.1)) fun y t =>
      cond (inDomain7 x.1 && Nat.ble s (anchor7 x.1) && chargeC x.1 y t == x.1.target && inDomain7 (second x) && chargeC (second x) y t == x.2)
        (rays c o s T L f xs (Nat.add v (Nat.shiftLeft (Nat.mul (rib c x.1.a x.1.b x.1.d x.1.e) (tag7 x.1)) (Nat.mul 2752 (Nat.sub (anchor7 x.1) o))))) false) false := by
  unfold rays
  exact raysG_cons _ _ _ _ _ _ _ _ f x xs v

theorem rays_eq {H K T : ℕ} (hT : T ≤ 16)
    (hH : Small (2^2256) H) (hK : Small (2^2256) K)
    (c o s : ℕ) (f : ℕ → Bool) (l : List Pair) (v : ℕ) :
    rays c o s T (TL H K (2*T)) f l v = Mid.rays c o s T (Mid.TL H K T) f l v := by
  induction l generalizing v with
  | nil => trans f v <;> rfl
  | cons x xs ih =>
    rw [rays_cons, Mid.rays_cons]
    cases hx : okR T (rib c x.1.a x.1.b x.1.d x.1.e) (Nat.sub 18204 (anchor7 x.1)) with
    | false => trans false <;> rfl
    | true =>
      obtain ⟨hj,hr,lr⟩ := okR_ok hx
      have ht : 2*T ≤ 32 := by omega
      have hj' : Nat.sub 18204 (anchor7 x.1) < 576*(2*T) := by omega
      rw [cells_eq ht hr lr hH hK hj', Mid.cells_eq hT hr lr hH hK hj, ih]

/-- Several groups of rays. -/
noncomputable def groups (c o T : ℕ) (L : List BT) (e : ℕ) : List (ℕ × List Pair) → ℕ → Bool
  | [],v => Nat.beq v e
  | g::gs,v => cond (Nat.ble o g.1) (rays c o g.1 T L (groups c o T L e gs) g.2 v) false

theorem groups_eq {H K T : ℕ} (hT : T ≤ 16)
    (hH : Small (2^2256) H) (hK : Small (2^2256) K)
    (c o e : ℕ) (l : List (ℕ × List Pair)) :
    groups c o T (TL H K (2*T)) e l = Mid.groups c o T (Mid.TL H K T) e l := by
  induction l with
  | nil => funext v; rfl
  | cons x xs ih =>
    funext v
    rw [groups, Mid.groups, ih, rays_eq hT hH hK]
end Wits.Gaussian.V14.Phase.Light.Narrow
namespace Wits.Gaussian.V14.Phase.Light.Packed
noncomputable def manyN (z n o e : ℕ) (l : List (ℕ × List Pair)) : Bool :=
  cond (Nat.ble (Nat.add z n) 16)
    (BW.force HM fun H => BW.force K fun K => Narrow.ts H K (2*z) (2*n) fun L =>
      BW.force e fun e => BW.force (Nat.add z n) fun T => Narrow.groups cooling o T L e l 0) false
theorem manyN_to {z n o e : ℕ} {l : List (ℕ × List Pair)}
    (h : manyN z n o e l = true) : many z n o e l = true := by
  unfold manyN at h
  unfold many
  obtain ⟨hb,h⟩ := Mid.cond_and h
  have ht : z+n ≤ 16 := Nat.le_of_ble_eq_true hb
  rw [BW.force_eq,BW.force_eq,HM_eq,Narrow.ts_eq,BW.force_eq,BW.force_eq,←Nat.mul_add,Nat.add_eq,
    Narrow.groups_eq ht small_H small_K] at h
  rw [hb,BW.force_eq,BW.force_eq,HM_eq,Mid.ts_eq,BW.force_eq,BW.force_eq,Nat.add_eq]
  exact h
end Wits.Gaussian.V14.Phase.Light.Packed
end
