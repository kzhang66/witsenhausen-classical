/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14CP94Depot000
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Fast lower bounds of the sums `score z l`. The factors `ar X` for the arguments `X, X-q, X-2q, ...` come from one value
by a multiplication and a division per step, the barrier term has a simple lower bound, and the final division is done once.
Only a part of the summation range is used. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 300000
set_option maxHeartbeats 1000000
namespace BW.Low
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Fee BW.Debit BW.Verify
noncomputable section
/-! `ar` between two powers -/
def u : ℚ := 1000000000000000
theorem u_pos : 0 < u := by unfold u; norm_num
def it (n a : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ r => BW.Fee.sq r) n
theorem it_succ (n a : ℕ) : it (n+1) a = it n a*it n a/1000000000000000 := by
  show BW.Fee.sq (it n a) = _
  rw [← Nat.pow_two]; rfl
theorem it_hi (n a : ℕ) (y : ℚ) (h : (a:ℚ) ≤ u*y) : (it n a:ℚ) ≤ u*y^(2^n) := by
  induction n with
  | zero => simpa [it] using h
  | succ n ih =>
    rw [it_succ]
    refine (Nat.cast_div_le).trans ?_
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) ih 2
    rw [Nat.cast_mul,← pow_two,div_le_iff₀ (by norm_num),pow_succ 2 n,pow_mul]
    refine this.trans (le_of_eq ?_)
    unfold u; push_cast; ring
theorem it_lo (n a : ℕ) (y : ℚ) (hy : 0 ≤ y) (hy' : y ≤ 1) (h : u*y ≤ a+1) : u*y^(2^n) ≤ it n a+(2*2^n-1) := by
  induction n with
  | zero => simpa [it] using (by linarith : u*y ≤ a+(2-1))
  | succ n ih =>
    have h₁ : ((it n a:ℕ):ℚ)^2/u < ((it n a*it n a/1000000000000000:ℕ):ℚ)+1 := by
      rw [div_lt_iff₀ u_pos]
      have := Nat.lt_div_mul_add (a := it n a*it n a) (show 0 < 1000000000000000 by norm_num)
      have := (Nat.cast_lt (α := ℚ)).mpr this
      rw [Nat.cast_add,Nat.cast_mul] at this; unfold u; push_cast at this ⊢; linarith
    rw [it_succ,pow_succ 2 n,pow_mul,pow_succ (2:ℚ) n]
    generalize ((it n a*it n a/1000000000000000:ℕ):ℚ) = g at *
    generalize hw : y^(2^n) = w at *
    have hw0 : 0 ≤ w := by rw [← hw]; positivity
    have hw1 : w ≤ 1 := by rw [← hw]; exact pow_le_one₀ hy hy'
    generalize hd : (2*2^n-1:ℚ) = d at *
    have hd0 : 0 ≤ d := by rw [← hd]; have : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num); linarith
    have h₂ : u*w^2-2*d ≤ ((it n a:ℕ):ℚ)^2/u := by
      rw [le_div_iff₀ u_pos]
      have h₃ : (0:ℚ) ≤ (it n a:ℕ) := Nat.cast_nonneg _
      have hu := u_pos
      nlinarith [sq_nonneg (((it n a:ℕ):ℚ)-u*w),mul_nonneg (mul_nonneg hu.le hw0) (show 0 ≤ ((it n a:ℕ):ℚ)+d-u*w by linarith),mul_nonneg (mul_nonneg hu.le hd0) (sub_nonneg.mpr hw1)]
    have h₄ : (2*(2^n*2)-1:ℚ) = 2*d+1 := by rw [← hd]; ring
    rw [h₄]; linarith
def Y (x : ℕ) : ℚ := u*(((5242880000-x:ℕ):ℚ)/5242880000)^(2^18)
theorem arF_it (x : ℕ) : arF x = it 18 (1000000000000000*(5242880000-x)/5242880000) := rfl
theorem ar_le (x : ℕ) : (ar x:ℚ) ≤ Y x := by
  rw [ar_eq,arF_it]; refine it_hi _ _ _ (Nat.cast_div_le.trans (le_of_eq ?_))
  unfold u; push_cast; ring
theorem ar_ge (x : ℕ) : Y x ≤ ar x+524287 := by
  rw [ar_eq,arF_it]
  have h := it_lo 18 (1000000000000000*(5242880000-x)/5242880000) (((5242880000-x:ℕ):ℚ)/5242880000) (by positivity)
    (by rw [div_le_one (by norm_num)]; exact_mod_cast Nat.sub_le 5242880000 x) (by
      have := Nat.lt_div_mul_add (a := 1000000000000000*(5242880000-x)) (show 0 < 5242880000 by norm_num)
      have := (Nat.cast_lt (α := ℚ)).mpr this
      rw [Nat.cast_add,Nat.cast_mul] at this
      rw [mul_div_assoc',div_le_iff₀ (by norm_num)]
      unfold u; push_cast at this ⊢; linarith)
  unfold Y
  refine h.trans (le_of_eq ?_)
  norm_num
theorem Y_zero : Y 0 = u := by unfold Y; norm_num
theorem Y_mul (a b : ℕ) : u*Y (a+b) ≤ Y a*Y b := by
  unfold Y
  have hu := u_pos
  generalize (2^18 : ℕ) = n
  rw [show u*(((5242880000-a:ℕ):ℚ)/5242880000)^n*(u*(((5242880000-b:ℕ):ℚ)/5242880000)^n) =
    u*(u*((((5242880000-a:ℕ):ℚ)/5242880000)*(((5242880000-b:ℕ):ℚ)/5242880000))^n) by rw [mul_pow]; ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hu.le) hu.le
  rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : (5242880000-(a+b))*5242880000 ≤ (5242880000-a)*(5242880000-b) := by
    rcases le_total 5242880000 (a+b) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; omega
    · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h
      rw [show 5242880000-(a+b) = c by omega,show 5242880000-a = b+c by omega,show 5242880000-b = a+c by omega]
      nlinarith [Nat.zero_le (a*b)]
  have := (Nat.cast_le (α := ℚ)).mpr this
  push_cast at this ⊢; nlinarith
theorem Y_le (x : ℕ) : Y x ≤ u := by
  unfold Y; have hu := u_pos
  exact mul_le_of_le_one_right hu.le (pow_le_one₀ (by positivity) (by rw [div_le_one (by norm_num)]; exact_mod_cast Nat.sub_le 5242880000 x))
/-- one step -/
theorem step_ok {X q e d : ℕ} (h : (e:ℚ) ≤ Y (X+q)) (hd : ar q+524288 ≤ d) : ((e*1000000000000000/d:ℕ):ℚ) ≤ Y X := by
  have hq : Y q ≤ d := (ar_ge q).trans (by have := (Nat.cast_le (α := ℚ)).mpr hd; push_cast at this; linarith)
  have hd0 : (0:ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ hd0]
  have hY : 0 ≤ Y X := by unfold Y; have := u_pos; positivity
  have h₁ := mul_le_mul_of_nonneg_left h u_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hq hY
  have h₃ := Y_mul X q
  push_cast; unfold u at *; linarith
/-! the barrier term -/
theorem adj_mono {x h h' t : ℕ} (hh : h ≤ h') : adjusted x h t ≤ adjusted x h' t := by
  have h₁ : inside x h ≤ inside x h' := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
  have h₂ : Saving.Hard.Price.Acc.barLo (inside x h) (2*t) ≤ Saving.Hard.Price.Acc.barLo (inside x h') (2*t) := by
    have h₃ : 200*Saving.Hard.Price.Acc.Q-2*t*inside x h' ≤ 200*Saving.Hard.Price.Acc.Q-2*t*inside x h := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h₁) _
    exact tsub_le_tsub h₁ (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₃)) _)
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂)
theorem adj_low {x h t : ℕ} (hx : 0 < x) (ht : 0 < t) :
    h-((8000000000000000000-2*x*t*h)*(8000000000000000000-2*x*t*h)/(5872000000000000000*(2*x*t))+2) ≤ adjusted x h t := by
  have hQ : Saving.Hard.Price.Acc.Q = 40000000000000000*2500000000000000 := by rw [← qs.1.1]; decide +kernel
  have hu : 40*unit = 40000000000000000 := by rw [← qs.2]; decide +kernel
  have hw : 0 < 2*x*t := by positivity
  generalize hX : 8000000000000000000-2*x*t*h = X
  generalize hm : X*X/(5872000000000000000*(2*x*t)) = m
  have hm' : X*X < (m+1)*(5872000000000000000*(2*x*t)) := by
    rw [← hm]; have := Nat.lt_div_mul_add (a := X*X) (show 0 < 5872000000000000000*(2*x*t) by positivity)
    rw [Nat.add_mul,Nat.one_mul]; exact this
  rcases Nat.lt_or_ge h (m+2) with hh | hh
  · rw [Nat.sub_eq_zero_of_le hh.le]; exact Nat.zero_le _
  have hf : inside x h = x*h*2500000000000000 := by
    unfold inside; rw [hu,hQ,← Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_div_cancel _ (by norm_num)]
  unfold adjusted Saving.Hard.Price.Acc.barLo
  dsimp only
  rw [hf,hu,hQ]
  have hd : 200*(40000000000000000*2500000000000000)-2*t*(x*h*2500000000000000) = X*2500000000000000 := by
    rw [← hX,Nat.sub_mul]; congr 1; ring
  rw [hd,Nat.le_div_iff_mul_le (by positivity)]
  have hn : 5*(X*2500000000000000)*(X*2500000000000000)/(734*(2*t)*(40000000000000000*2500000000000000)) < (m+1)*(x*2500000000000000) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show m+2+k-(m+2) = k by omega]
  generalize 5*(X*2500000000000000)*(X*2500000000000000)/(734*(2*t)*(40000000000000000*2500000000000000)) = n at *
  have h₁ : k*(x*2500000000000000)+(n+1) ≤ x*(m+2+k)*2500000000000000 := by nlinarith [Nat.zero_le (x*2500000000000000)]
  have h₂ : k*(x*2500000000000000) ≤ x*(m+2+k)*2500000000000000-(n+1) := Nat.le_sub_of_add_le h₁
  calc k*(x*(40000000000000000*2500000000000000)) = 40000000000000000*(k*(x*2500000000000000)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
/-! the loop -/
/-- `share` from the odds -/
def hh (c e : Nat) : Nat := force (raw% (c*(e-524288))/1152921504606846976) fun o => raw% (o*1000000000000000)/(1000000000000000+o)
def tm (c x2 e t : Nat) : Nat := force (hh c e) fun h => force (raw% x2*t) fun w => force (raw% 8000000000000000000-w*h) fun X =>
  force (raw% h-(X*X/(5872000000000000000*w)+2)) fun r => raw% gauP t*(r*r)
def nx (d e : Nat) : Nat := force (raw% (e*1000000000000000)/d) fun y => pick (Nat.ble y 1000000000000000) y 1000000000000000
def loop (c x2 d n : Nat) : Nat → Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ s => s)
  (fun _ ih e t s => force (raw% s+tm c x2 e t) fun s => force (nx d e) fun e => force (Nat.succ t) fun t => ih e t s) n
def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k s => s+f k) n
theorem sumN_shift (f : ℕ → ℕ) (n : ℕ) : sumN f (n+1) = f 0+sumN (fun k => f (k+1)) n := by
  induction n with
  | zero => show 0+f 0 = f 0+0; omega
  | succ n ih => show sumN f (n+1)+f (n+1) = f 0+(sumN (fun k => f (k+1)) n+f (n+1)); rw [ih]; omega
/-- the odds with `ar` replaced by `v` -/
def Od (o : ℕ → ℕ) (c : ℕ) : Prop := ∀ v, c*v/1152921504606846976 ≤ o v
def shr (o : ℕ → ℕ) (v : ℕ) : ℕ := o v*unit/(unit+o v)
theorem shr_ge {o : ℕ → ℕ} {c e v : ℕ} (ho : Od o c) (hv : e-524288 ≤ v) : hh c e ≤ shr o v := by
  have e₀ : hh c e = c*(e-524288)/1152921504606846976*1000000000000000/(1000000000000000+c*(e-524288)/1152921504606846976) := by unfold hh; rw [fe]; rfl
  have hu : unit = 1000000000000000 := by rw [← U_eq]; decide +kernel
  have h₁ : c*(e-524288)/1152921504606846976 ≤ o v := (Nat.div_le_div_right (Nat.mul_le_mul_left _ hv)).trans (ho v)
  rw [e₀]; unfold shr; rw [hu]
  generalize c*(e-524288)/1152921504606846976 = a at *
  generalize o v = b at *
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h₂ := Nat.div_mul_le_self (a*1000000000000000) (1000000000000000+a)
  generalize a*1000000000000000/(1000000000000000+a) = m at *
  have h₃ : m ≤ 1000000000000000 := by
    by_contra h; have : 1000000000000001 ≤ m := by omega
    nlinarith
  have h₄ : m ≤ a := by nlinarith
  have h₅ : m*(b-a) ≤ 1000000000000000*(b-a) := Nat.mul_le_mul_right _ h₃
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [Nat.add_sub_cancel_left] at h₅
  nlinarith
/-- the argument of `ar` -/
def ag (q t : ℕ) : ℕ := (q*(q-4*t)+3)/4
theorem ag_step (q t : ℕ) (h : 4*(t+1) ≤ q) : ag q t = ag q (t+1)+q := by
  unfold ag
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  generalize hq : 4*(t+1)+k = q
  rw [show q-4*t = k+4 by omega,show q-4*(t+1) = k by omega,Nat.mul_add]
  omega
theorem ag_end (q t : ℕ) (h : q ≤ 4*t) : ag q t = 0 := by unfold ag; rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]
theorem gau_ge {t : ℕ} (h : t < 608) : gauP t = ar ((t+1)^2) := by
  have := gz_eq t; unfold gz at this; rwa [pick_ble,if_neg (by omega)] at this
def trm (o : ℕ → ℕ) (x q t : ℕ) : ℕ := ar ((t+1)^2)*(adjusted x (shr o (ar (ag q t))) t*adjusted x (shr o (ar (ag q t))) t)
theorem tm_le {o : ℕ → ℕ} {c x q e t : ℕ} (ho : Od o c) (hx : 0 < x) (ht : 0 < t) (ht' : t < 608) (he : (e:ℚ) ≤ Y (ag q t)) :
    tm c (2*x) e t ≤ trm o x q t := by
  have hv : e-524288 ≤ ar (ag q t) := by
    have : (e:ℚ) ≤ ((ar (ag q t)+524287:ℕ):ℚ) := by push_cast; exact he.trans (ar_ge _)
    have := (Nat.cast_le (α := ℚ)).mp this; omega
  have h₁ := (adj_low (h := hh c e) hx ht).trans (adj_mono (shr_ge ho hv))
  have e₀ : tm c (2*x) e t = gauP t*((hh c e-((8000000000000000000-2*x*t*hh c e)*(8000000000000000000-2*x*t*hh c e)/(5872000000000000000*(2*x*t))+2))*
      (hh c e-((8000000000000000000-2*x*t*hh c e)*(8000000000000000000-2*x*t*hh c e)/(5872000000000000000*(2*x*t))+2))) := by
    unfold tm; rw [fe,fe,fe,fe]; rfl
  rw [e₀,gau_ge ht']
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₁)
theorem nx_ok {q d e t : ℕ} (hd : ar q+524288 ≤ d) (he : (e:ℚ) ≤ Y (ag q t)) : (nx d e:ℚ) ≤ Y (ag q (t+1)) := by
  have e₀ : nx d e = min (e*1000000000000000/d) 1000000000000000 := by
    unfold nx; rw [fe,pick_ble]; show (if e*1000000000000000/d ≤ 1000000000000000 then e*1000000000000000/d else 1000000000000000) = _
    rw [Nat.min_def]
  rw [e₀]
  rcases le_total (4*(t+1)) q with h | h
  · rw [ag_step q t h] at he
    exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (step_ok he hd)
  · rw [ag_end q _ h,Y_zero]
    exact (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (by unfold u; norm_num)
theorem loop_le {o : ℕ → ℕ} {c x q d : ℕ} (ho : Od o c) (hx : 0 < x) (hd : ar q+524288 ≤ d) (n : ℕ) : ∀ e t s : ℕ, 0 < t → t+n ≤ 608 →
    (e:ℚ) ≤ Y (ag q t) → loop c (2*x) d n e t s ≤ s+sumN (fun k => trm o x q (t+k)) n := by
  induction n with
  | zero => intro e t s _ _ _; exact Nat.le_refl _
  | succ n ih =>
    intro e t s ht hn he
    have e₀ : loop c (2*x) d (n+1) e t s = loop c (2*x) d n (nx d e) (t+1) (s+tm c (2*x) e t) := by
      show force (s+tm c (2*x) e t) (fun s => force (nx d e) fun e => force (Nat.succ t) fun t => loop c (2*x) d n e t s) = _
      rw [fe,fe,fe]
    rw [e₀,sumN_shift]
    refine (ih _ _ _ (by omega) (by omega) (nx_ok hd he)).trans ?_
    have h₁ := tm_le ho hx ht (by omega) he
    have h₂ : sumN (fun k => trm o x q (t+1+k)) n = sumN (fun k => trm o x q (t+(k+1))) n := by
      congr 1; funext k; congr 1; omega
    rw [h₂,Nat.add_zero]; omega
/-! the sum of the quotients -/
theorem quot (f : ℕ → ℕ) (n : ℕ) {d : ℕ} (hd : 0 < d) : 3989*sumN f n/d ≤ sumN (fun k => 3989*f k/d) n+n := by
  suffices h : 3989*sumN f n ≤ (sumN (fun k => 3989*f k/d) n+n)*d from Nat.div_le_of_le_mul (by rwa [Nat.mul_comm d])
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    show 3989*(sumN f n+f n) ≤ (sumN (fun k => 3989*f k/d) n+3989*f n/d+(n+1))*d
    have := (Nat.lt_div_mul_add (a := 3989*f n) hd).le
    rw [Nat.mul_add,show (sumN (fun k => 3989*f k/d) n+3989*f n/d+(n+1))*d = (sumN (fun k => 3989*f k/d) n+n)*d+(3989*f n/d*d+d) by ring]
    exact Nat.add_le_add ih this
theorem block_ge (f : ℕ → ℕ) (a n : ℕ) : ∀ m, a+n ≤ m → sumN (fun k => f (a+k)) n ≤ GateCount.block f m := by
  have h₀ : ∀ m, sumN (fun k => f (a+k)) n ≤ GateCount.block f (a+n+m) := by
    have h₁ : sumN (fun k => f (a+k)) n ≤ GateCount.block f (a+n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.add_le_add_right ih _
    intro m
    induction m with
    | zero => exact h₁
    | succ m ih => exact ih.trans (Nat.le_add_right _ _)
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact h₀ k
/-- lower bound of the sum over `t0 ≤ t < t0+n` -/
def low (c l t0 n : Nat) : Nat := force (raw% 5*(l+2)) fun q => force (raw% 2*(l-57)) fun x2 => force (raw% arF q+524288) fun d => force (arF (raw% (q*(q-4*t0)+3)/4)) fun e =>
  raw% (3989*loop c x2 d n e t0 0)/U7-n
def ok (l t0 n : Nat) : Bool := both (Nat.ble 80 t0) (both (Nat.ble 58 l) (Nat.ble (raw% t0+n) (raw% 80+cnt l)))
theorem low_le {o : ℕ → ℕ} {c l t0 n : ℕ} (ho : Od o c) (h : ok l t0 n = true) :
    low c l t0 n ≤ GateCount.block (fun u => 3989*ar ((80+u+1)^2)*adjusted (l-57) (shr o (ar (ag (5*(l+2)) (80+u)))) (80+u)*
      adjusted (l-57) (shr o (ar (ag (5*(l+2)) (80+u)))) (80+u)/(1000000*unit^2)) (min 520 ((5*l-415)/2)) := by
  unfold ok at h; rw [both_iff,both_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₃ : t0+n ≤ 80+min 520 ((5*l-415)/2) := by rw [← cnt_eq]; exact h₃
  have hU : 0 < 1000000*unit^2 := by rw [← U7_eq]; exact Nat.pos_of_ne_zero (by decide +kernel)
  have h₄ := loop_le (c := c) (x := l-57) (q := 5*(l+2)) (d := ar (5*(l+2))+524288) ho (by omega) (Nat.le_refl _) n (ar (ag (5*(l+2)) t0)) t0 0 (by omega) (by omega) (ar_le _)
  have e₀ : low c l t0 n = 3989*loop c (2*(l-57)) (ar (5*(l+2))+524288) n (ar (ag (5*(l+2)) t0)) t0 0/(1000000*unit^2)-n := by
    unfold low; rw [fe,fe,fe,fe,← U7_eq]
    rw [← ar_eq,← ar_eq]; rfl
  rw [e₀,Nat.zero_add] at *
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h₁
  refine Nat.sub_le_of_le_add ((Nat.div_le_div_right (Nat.mul_le_mul_left _ h₄)).trans ((quot _ _ hU).trans (Nat.add_le_add_right ?_ _)))
  refine le_trans (le_of_eq ?_) (block_ge _ a n _ (by omega))
  congr 1; funext k
  unfold trm; rw [← Nat.add_assoc,Nat.add_right_comm]
  congr 1
  ring_nf
theorem od (A : ℕ) {B : ℕ} (hB : 0 < B) : Od (fun v => A*v/B) (A*1152921504606846976/B) := by
  intro v
  show A*1152921504606846976/B*v/1152921504606846976 ≤ A*v/B
  rw [Nat.le_div_iff_mul_le hB]
  have h₁ := Nat.div_mul_le_self (A*1152921504606846976/B*v) 1152921504606846976
  have h₂ := Nat.mul_le_mul_right v (Nat.div_mul_le_self (A*1152921504606846976) B)
  generalize A*1152921504606846976/B*v/1152921504606846976 = m at *
  generalize A*1152921504606846976/B = k at *
  refine Nat.le_of_mul_le_mul_right (c := 1152921504606846976) ?_ (by norm_num)
  nlinarith
theorem tilt_ag {l : ℕ} (h : 58 ≤ l) (t : ℕ) : FineGate.Force.Sharp.tilt (l-10) t = ag (5*(l+2)) t := by
  unfold FineGate.Force.Sharp.tilt ag; rw [show l-10+12 = l+2 by omega]
def tmg (c x2 g e t : Nat) : Nat := force (hh c e) fun h => force (raw% x2*t) fun w => force (raw% 8000000000000000000-w*h) fun X =>
  force (raw% h-(X*X/(5872000000000000000*w)+2)) fun r => raw% force (raw% t+g) gauP*(r*r)
def trg (o : ℕ → ℕ) (x q g t : ℕ) : ℕ := ar ((t+g+1)^2)*(adjusted x (shr o (ar (ag q t))) t*adjusted x (shr o (ar (ag q t))) t)
theorem tmg_le {o : ℕ → ℕ} {c x q g e t : ℕ} (ho : Od o c) (hx : 0 < x) (ht : 0 < t) (ht' : t+g < 608) (he : (e:ℚ) ≤ Y (ag q t)) :
    tmg c (2*x) g e t ≤ trg o x q g t := by
  have hv : e-524288 ≤ ar (ag q t) := by
    have : (e:ℚ) ≤ ((ar (ag q t)+524287:ℕ):ℚ) := by push_cast; exact he.trans (ar_ge _)
    have := (Nat.cast_le (α := ℚ)).mp this; omega
  have h₁ := (adj_low (h := hh c e) hx ht).trans (adj_mono (shr_ge ho hv))
  have e₀ : tmg c (2*x) g e t = gauP (t+g)*((hh c e-((8000000000000000000-2*x*t*hh c e)*(8000000000000000000-2*x*t*hh c e)/(5872000000000000000*(2*x*t))+2))*
      (hh c e-((8000000000000000000-2*x*t*hh c e)*(8000000000000000000-2*x*t*hh c e)/(5872000000000000000*(2*x*t))+2))) := by
    unfold tmg; rw [fe,fe,fe,fe,fe]; rfl
  rw [e₀,gau_ge ht']
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₁)
theorem ag_stepw (q t w : ℕ) (h : 4*(t+w) ≤ q) : ag q t = ag q (t+w)+q*w := by
  unfold ag
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [show q-4*t = k+4*w by omega,show q-4*(t+w) = k by omega,Nat.mul_add,show q*(4*w) = 4*(q*w) by ring]
  omega
theorem nxw_ok {q w d e t : ℕ} (hd : ar (q*w)+524288 ≤ d) (he : (e:ℚ) ≤ Y (ag q t)) : (nx d e:ℚ) ≤ Y (ag q (t+w)) := by
  have e₀ : nx d e = min (e*1000000000000000/d) 1000000000000000 := by
    unfold nx; rw [fe,pick_ble]; show (if e*1000000000000000/d ≤ 1000000000000000 then e*1000000000000000/d else 1000000000000000) = _
    rw [Nat.min_def]
  rw [e₀]
  rcases le_total (4*(t+w)) q with h | h
  · rw [ag_stepw q t w h] at he
    exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (step_ok he hd)
  · rw [ag_end q _ h,Y_zero]
    exact (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (by unfold u; norm_num)
def lps (c x2 g w d N n : Nat) : Nat → Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
  (fun _ ih e t s => force (raw% s+tmg c x2 g e t) fun s => pick (Nat.ble N s) true (force (nx d e) fun e => force (Nat.add t w) fun t => ih e t s)) n
theorem lps_le {o : ℕ → ℕ} {c x q g w d N : ℕ} (ho : Od o c) (hx : 0 < x) (hd : ar (q*w)+524288 ≤ d) (n : ℕ) : ∀ e t s : ℕ, 0 < t → (∀ k, k < n → t+w*k+g < 608) →
    (e:ℚ) ≤ Y (ag q t) → lps c (2*x) g w d N n e t s = true → N ≤ s+sumN (fun k => trg o x q g (t+w*k)) n := by
  induction n with
  | zero => intro e t s _ _ _ h; exact absurd (show false = true from h) (by decide)
  | succ n ih =>
    intro e t s ht hn he h
    have h : force (s+tmg c (2*x) g e t) (fun s => pick (Nat.ble N s) true (force (nx d e) fun e => force (t+w) fun t => lps c (2*x) g w d N n e t s)) = true := h
    rw [fe,fe,fe,pick_ble] at h
    have h₁ := tmg_le ho hx ht (by have := hn 0 (by omega); omega) he
    rw [sumN_shift]
    show N ≤ s+(trg o x q g (t+w*0)+_)
    rw [Nat.mul_zero,Nat.add_zero]
    split at h
    · rename_i hN; omega
    · have h₂ := ih _ _ _ (by omega) (fun k hk => by have := hn (k+1) (by omega); rw [Nat.mul_add] at this; omega) (nxw_ok hd he) h
      have h₃ : sumN (fun k => trg o x q g (t+w+w*k)) n = sumN (fun k => trg o x q g (t+w*(k+1))) n := by
        congr 1; funext k; congr 1; ring
      rw [h₃] at h₂; omega
/-- is the sum over `t0, t0+w, ...` (`n` terms, factor 3989, divided) at least `f`? -/
def lst (c q x2 g w t0 n f : Nat) : Bool := force q fun q => force x2 fun x2 => force n fun n => force f fun f => force t0 fun t0 => force (raw% arF (q*w)+524288) fun d => force (arF (raw% (q*(q-4*t0)+3)/4)) fun e =>
  force (raw% ((f+n)*U7)/3989+1) fun N => lps c x2 g w d N n e t0 0
theorem lst_ok {o : ℕ → ℕ} {c x q g w t0 n f : ℕ} (ho : Od o c) (hx : 0 < x) (ht : 0 < t0) (hn : ∀ k, k < n → t0+w*k+g < 608) (h : lst c q (2*x) g w t0 n f = true) :
    f ≤ sumN (fun k => 3989*trg o x q g (t0+w*k)/(1000000*unit^2)) n := by
  unfold lst at h; rw [fe,fe,fe,fe,fe,fe,fe,fe] at h
  have h : lps c (2*x) g w (arF (q*w)+524288) ((f+n)*U7/3989+1) n (arF ((q*(q-4*t0)+3)/4)) t0 0 = true := h
  rw [← ar_eq,← ar_eq,U7_eq] at h
  have h₁ := lps_le ho hx (Nat.le_refl _) n _ _ _ ht hn (ar_le _) h
  have hU : 0 < 1000000*unit^2 := by rw [← U7_eq]; exact Nat.pos_of_ne_zero (by decide +kernel)
  rw [Nat.zero_add] at h₁
  have h₂ := quot (fun k => trg o x q g (t0+w*k)) n hU
  refine Nat.le_of_add_le_add_right (b := n) (le_trans ?_ h₂)
  rw [Nat.le_div_iff_mul_le hU]
  generalize (f+n)*(1000000*unit^2) = z at *
  have h₃ := Nat.div_add_mod z 3989
  have h₄ := Nat.mod_lt z (show 3989 > 0 by norm_num)
  omega
/-- the start of the sum; the terms before it are left out -/
def tz (l : Nat) : Nat := pick (Nat.ble l 170) 80 (raw% 80+(l-170)*3/2)
def lsc (c l u f t0 : Nat) : Bool := both (Nat.ble 80 t0) (both (Nat.ble 58 l) (both (Nat.ble t0 (raw% 80+cnt l)) (lst c (raw% 5*(u+2)) (raw% 2*(l-57)) 0 1 t0 (raw% 80+cnt l-t0) f)))
/-- first with the short range, then with the full one -/
def lsd (c l u f : Nat) : Bool := pick (force (tz l) (lsc c l u f)) true (lsc c l u f 80)
theorem lsc_ok {o : ℕ → ℕ} {c l u t0 f : ℕ} (ho : Od o c) (h : lsc c l u f t0 = true) :
    f ≤ GateCount.block (fun v => 3989*ar ((80+v+1)^2)*adjusted (l-57) (shr o (ar (ag (5*(u+2)) (80+v)))) (80+v)*
      adjusted (l-57) (shr o (ar (ag (5*(u+2)) (80+v)))) (80+v)/(1000000*unit^2)) (min 520 ((5*l-415)/2)) := by
  unfold lsc at h; rw [both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have h₃ : t0 ≤ 80+min 520 ((5*l-415)/2) := by rw [← cnt_eq]; exact h₃
  have h₄ : lst c (5*(u+2)) (2*(l-57)) 0 1 t0 (80+min 520 ((5*l-415)/2)-t0) f = true := by rw [← cnt_eq]; exact h₄
  have h₅ := lst_ok ho (by omega) (by omega) (fun k hk => by omega) h₄
  refine h₅.trans ?_
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h₁
  refine le_trans (le_of_eq ?_) (block_ge _ a (80+min 520 ((5*l-415)/2)-(80+a)) _ (by omega))
  congr 1; funext k
  unfold trg; rw [Nat.add_zero,Nat.one_mul,← Nat.add_assoc]
  congr 1
  ring_nf
theorem pick_or {a b : Bool} (h : pick a true b = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl
theorem lsd_or {c l u f : ℕ} (h : lsd c l u f = true) : ∃ t, lsc c l u f t = true := by
  unfold lsd at h
  rcases pick_or h with h | h
  · rw [fe] at h; exact ⟨_,h⟩
  · exact ⟨_,h⟩
theorem lsd_ok {o : ℕ → ℕ} {c l u f : ℕ} (ho : Od o c) (h : lsd c l u f = true) :
    f ≤ GateCount.block (fun v => 3989*ar ((80+v+1)^2)*adjusted (l-57) (shr o (ar (ag (5*(u+2)) (80+v)))) (80+v)*
      adjusted (l-57) (shr o (ar (ag (5*(u+2)) (80+v)))) (80+v)/(1000000*unit^2)) (min 520 ((5*l-415)/2)) := by
  obtain ⟨t,h⟩ := lsd_or h
  exact lsc_ok ho h
def cc1 (z : Nat) : Nat := raw% ((Nat.pow 1105 z-Nat.pow 1000 z)*1152921504606846976)/Nat.pow 1000 z
theorem cc1_od (z : ℕ) : Od (fun v => (1105^z-1000^z)*v/1000^z) (cc1 z) := od (1105^z-1000^z) (show 0 < 1000^z by positivity)
/-- `K ≤ S*f/(400*unit)` with the least `f` -/
def need (D K S : Nat) (k : Nat → Bool) : Bool := both (Nat.ble 1 S) (force (raw% K*D/S+1) k)
theorem need_ok' {D K S v : ℕ} {k : Nat → Bool} (hD : 0 < D) (h : need D K S k = true) (hk : ∀ f, k f = true → f ≤ v) : K ≤ S*v/D := by
  unfold need at h; rw [both_iff,ble_iff,fe] at h
  rw [Nat.le_div_iff_mul_le hD]
  have h₁ := hk _ h.2
  have h₁ : K*D/S+1 ≤ v := h₁
  have h₂ := Nat.lt_mul_div_succ (K*D) h.1
  exact h₂.le.trans (Nat.mul_le_mul_left _ h₁)
theorem U4 : 400*unit = 400000000000000000 := by rw [← U_eq]; decide +kernel
theorem U6 : 40000*unit = 40000000000000000000 := by rw [← U_eq]; decide +kernel
theorem need_ok {K S v : ℕ} {k : Nat → Bool} (h : need 400000000000000000 K S k = true) (hk : ∀ f, k f = true → f ≤ v) : K ≤ S*v/(400*unit) := by
  rw [U4]; exact need_ok' (by norm_num) h hk
def bdg (K z l u b h : Nat) : Bool := force (raw% 5*l-(h+1)) fun s => need 400000000000000000 K (raw% s*s) fun f => force (cc1 z) fun c => lsd c (raw% l+b) (raw% u+b) f
theorem shr_share (z l t : ℕ) (h : 58 ≤ l) : FineGate.Force.Sharp.share z (l-10) t = shr (fun v => (1105^z-1000^z)*v/1000^z) (ar (ag (5*(l+2)) t)) := by
  unfold FineGate.Force.Sharp.share FineGate.Force.Sharp.odds shr; rw [tilt_ag h]
theorem lsd_l {c l u f : ℕ} (h : lsd c l u f = true) : 58 ≤ l := by
  obtain ⟨t,h⟩ := lsd_or h
  unfold lsc at h; rw [both_iff,both_iff,ble_iff,ble_iff] at h; exact h.2.1
theorem budget_ok {K z l u b h : ℕ} (hh : bdg K z l u b h = true) (hu : 58 ≤ u+b) : 
    K ≤ (FineGate.Force.spanGap l h)^2*GateCount.block (fun v => 3989*ar ((80+v+1)^2)*adjusted (l+b-57) (FineGate.Force.Sharp.share z (u+b-10) (80+v)) (80+v)*
      adjusted (l+b-57) (FineGate.Force.Sharp.share z (u+b-10) (80+v)) (80+v)/(1000000*unit^2)) (min 520 ((5*(l+b)-415)/2))/(400*unit) := by
  unfold bdg at hh; rw [fe] at hh
  rw [Nat.pow_two]
  refine need_ok hh fun f hf => ?_
  rw [fe] at hf
  refine (lsd_ok (cc1_od z) hf).trans (le_of_eq ?_)
  refine block_congr (fun v => ?_) _
  have e := shr_share z (u+b) (80+v) hu
  rw [e]; rfl
/-- number of blocks of five -/
def blk (l : Nat) : Nat := force (raw% (l-78)/2) fun a => pick (Nat.ble a 66) a 66
theorem blk_eq (l : ℕ) : blk l = FineGate.Force.blocks l := by unfold blk FineGate.Force.blocks; rw [fe,pick_ble,Nat.min_comm,Nat.min_def]; rfl
def upr (l u : Nat) : Nat := force (raw% u-2) fun a => pick (Nat.ble l a) a l
theorem upr_eq (l u : ℕ) : upr l u = upper l u := by unfold upr upper; rw [fe,pick_ble,Nat.max_def]; rfl
/-- `K ≤ lowerRisk z l u h` -/
def lrk (K z l u h : Nat) : Bool := both (Nat.ble 53 l) (force (raw% 5*l-(h+1)) fun s => need 400000000000000000 K (raw% 5*(s*s)) fun f => force (cc1 z) fun c =>
  lst c (raw% 5*(upr l u+12)) (raw% 2*(l-52)) 4 5 80 (blk l) f)
theorem lower_ok {K z l u h : ℕ} (hh : lrk K z l u h = true) : K ≤ lowerRisk z l u h := by
  unfold lrk at hh; rw [both_iff,ble_iff,fe] at hh
  obtain ⟨hl,hh⟩ := hh
  unfold lowerRisk
  have h₀ := need_ok (v := sumN (fun k => 3989*trg (fun v => (1105^z-1000^z)*v/1000^z) (l-52) (5*(upper l u+12)) 4 (80+5*k)/(1000000*unit^2)) (FineGate.Force.blocks l)) hh fun f hf => by
    rw [fe] at hf
    have hf : lst (cc1 z) (5*(upr l u+12)) (2*(l-52)) 4 5 80 (blk l) f = true := hf
    rw [blk_eq,upr_eq] at hf
    have hb : FineGate.Force.blocks l ≤ 66 := Nat.min_le_left _ _
    exact lst_ok (cc1_od z) (by omega) (by omega) (fun k hk => by omega) hf
  refine h₀.trans (Nat.div_le_div_right (le_of_eq ?_))
  have e : earnings z l u = 5*sumN (fun k => 3989*trg (fun v => (1105^z-1000^z)*v/1000^z) (l-52) (5*(upper l u+12)) 4 (80+5*k)/(1000000*unit^2)) (FineGate.Force.blocks l) := by
    unfold earnings
    generalize FineGate.Force.blocks l = n
    induction n with
    | zero => rfl
    | succ n ih =>
      show GateCount.block _ n+5*blockDebit z l u (80+5*n) = 5*(sumN _ n+_)
      have e₁ : shareAt z l u (80+5*n) = adjusted (l-52) (shr (fun v => (1105^z-1000^z)*v/1000^z) (ar (ag (5*(upper l u+12)) (80+5*n)))) (80+5*n) := rfl
      have e₂ : ∀ a x : ℕ, 3989*a*x*x = 3989*(a*(x*x)) := fun a x => by ring
      have e₃ : blockDebit z l u (80+5*n) = 3989*trg (fun v => (1105^z-1000^z)*v/1000^z) (l-52) (5*(upper l u+12)) 4 (80+5*n)/(1000000*unit^2) := by
        unfold blockDebit; exact congrArg (· / _) ((e₂ _ _).trans (by rw [e₁]; rfl))
      rw [ih,e₃]
      exact (Nat.mul_add 5 _ _).symm
  rw [e,Nat.pow_two]
  show 5*((5*l-(h+1))*(5*l-(h+1)))*_ = _
  unfold FineGate.Force.spanGap
  ring
/-- the least `K` with `8800+(h+1)^2 ≤ 400*K+(i-h)^2` -/
def lk4 (i h : Nat) : Nat := raw% (8800+(h+1)*(h+1)+399-(i-h)*(i-h))/400
theorem lk4_ok {i h K : ℕ} (hk : lk4 i h ≤ K) : 8800+(h+1)^2 ≤ 400*K+(i-h)^2 := by
  have hk : (8800+(h+1)*(h+1)+399-(i-h)*(i-h))/400 ≤ K := hk
  rw [Nat.pow_two,Nat.pow_two]
  generalize (h+1)*(h+1) = a at *; generalize (i-h)*(i-h) = b at *; omega
def clr (z l u h : Nat) : Bool := force (lk4 l h) fun K => lrk K z l u h
theorem cleared {z l u h : ℕ} (e : clr z l u h = true) : Cleared z l u h := by
  unfold clr at e; rw [fe] at e
  unfold Cleared; exact lk4_ok (lower_ok e)
def rdb (z i b h : Nat) : Bool := both (Nat.ble 58 (raw% i+b)) (force (raw% 50*i-9*(h+1)) fun s => force (lk4 i h) fun K => need 40000000000000000000 K (raw% s*s) fun f => force (cc1 z) fun c => lsd c (raw% i+b) (raw% i+b) f)
def bdg2 (K z l u b h : Nat) : Bool := both (Nat.ble 58 (raw% u+b)) (bdg K z l u b h)
theorem budget_ok2 {K z l u b h : ℕ} (hh : bdg2 K z l u b h = true) : 
    K ≤ (FineGate.Force.spanGap l h)^2*GateCount.block (fun v => 3989*ar ((80+v+1)^2)*adjusted (l+b-57) (FineGate.Force.Sharp.share z (u+b-10) (80+v)) (80+v)*
      adjusted (l+b-57) (FineGate.Force.Sharp.share z (u+b-10) (80+v)) (80+v)/(1000000*unit^2)) (min 520 ((5*(l+b)-415)/2))/(400*unit) := by
  unfold bdg2 at hh; rw [both_iff,ble_iff] at hh
  exact budget_ok hh.2 hh.1
/-! the linear sums `amount` -/
/-- a lower bound of `o/(B+o)` -/
def hb (B c e : Nat) : Nat := force (raw% (c*(e-524288))/1152921504606846976) fun o => raw% (o*1000000000000000)/(B*1000000000000000+o)
def shb (B : ℕ) (o : ℕ → ℕ) (v : ℕ) : ℕ := o v*unit/(B*unit+o v)
theorem shb_ar {B U a b : ℕ} (hB : 0 < B) (hU : 0 < U) (h : a ≤ b) : a*U/(B*U+a) ≤ b*U/(B*U+b) := by
  have hw : 0 < B*U := Nat.mul_pos hB hU
  generalize B*U = w at *
  rw [Nat.le_div_iff_mul_le (Nat.add_pos_left hw _)]
  have h₂ := Nat.div_mul_le_self (a*U) (w+a)
  have h₃ : a*U/(w+a) ≤ U := by
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  generalize a*U/(w+a) = m at *
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  calc m*(w+(a+k)) = m*(w+a)+m*k := by ring
    _ ≤ a*U+U*k := Nat.add_le_add h₂ (Nat.mul_le_mul_right _ h₃)
    _ = (a+k)*U := by ring
theorem shb_ge {B : ℕ} {o : ℕ → ℕ} {c e v : ℕ} (hB : 0 < B) (ho : Od o c) (hv : e-524288 ≤ v) : hb B c e ≤ shb B o v := by
  have e₀ : hb B c e = c*(e-524288)/1152921504606846976*1000000000000000/(B*1000000000000000+c*(e-524288)/1152921504606846976) := by unfold hb; rw [fe]; rfl
  have hu : unit = 1000000000000000 := by rw [← U_eq]; decide +kernel
  have h₁ : c*(e-524288)/1152921504606846976 ≤ o v := (Nat.div_le_div_right (Nat.mul_le_mul_left _ hv)).trans (ho v)
  rw [e₀]; unfold shb; rw [hu]
  exact shb_ar hB (by norm_num) h₁
def trb (B : ℕ) (o : ℕ → ℕ) (q t : ℕ) : ℕ := ar ((t+1)^2)*shb B o (ar (ag q t))
theorem tmb_le {B : ℕ} {o : ℕ → ℕ} {c q e t : ℕ} (hB : 0 < B) (ho : Od o c) (ht' : t < 608) (he : (e:ℚ) ≤ Y (ag q t)) :
    gauP t*hb B c e ≤ trb B o q t := by
  have hv : e-524288 ≤ ar (ag q t) := by
    have : (e:ℚ) ≤ ((ar (ag q t)+524287:ℕ):ℚ) := by push_cast; exact he.trans (ar_ge _)
    have := (Nat.cast_le (α := ℚ)).mp this; omega
  rw [gau_ge ht']
  exact Nat.mul_le_mul_left _ (shb_ge hB ho hv)
def lpb (B c d N n : Nat) : Nat → Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
  (fun _ ih e t s => force (raw% s+gauP t*hb B c e) fun s => pick (Nat.ble N s) true (force (nx d e) fun e => force (Nat.succ t) fun t => ih e t s)) n
theorem lpb_le {B : ℕ} {o : ℕ → ℕ} {c q d N : ℕ} (hB : 0 < B) (ho : Od o c) (hd : ar q+524288 ≤ d) (n : ℕ) : ∀ e t s : ℕ, t+n ≤ 608 →
    (e:ℚ) ≤ Y (ag q t) → lpb B c d N n e t s = true → N ≤ s+sumN (fun k => trb B o q (t+k)) n := by
  induction n with
  | zero => intro e t s _ _ h; exact absurd (show false = true from h) (by decide)
  | succ n ih =>
    intro e t s hn he h
    have h : force (s+gauP t*hb B c e) (fun s => pick (Nat.ble N s) true (force (nx d e) fun e => force (t+1) fun t => lpb B c d N n e t s)) = true := h
    rw [fe,fe,fe,pick_ble] at h
    have h₁ := tmb_le hB ho (by omega) he
    rw [sumN_shift]
    show N ≤ s+(trb B o q (t+0)+_)
    rw [Nat.add_zero]
    split at h
    · rename_i hN; omega
    · have h₂ := ih _ _ _ (by omega) (nx_ok hd he) h
      have h₃ : sumN (fun k => trb B o q (t+1+k)) n = sumN (fun k => trb B o q (t+(k+1))) n := by
        congr 1; funext k; congr 1; omega
      rw [h₃] at h₂; omega
/-- is `amount z B l u` at least `f`? -/
def amt (z B l u f : Nat) : Bool := force (raw% 5*(u+10)) fun q => force (raw% arF q+524288) fun d => force (arF (raw% (q*(q-4*0)+3)/4)) fun e =>
  force (cc1 z) fun c => force (raw% 80+cnt (raw% l+8)) fun n => force (raw% ((f+n)*1000000000000000000000)/3989+1) fun N => lpb B c d N n e 0 0
theorem amt_ok {z B l u f : ℕ} (hB : 0 < B) (h : amt z B l u f = true) :
    f ≤ sumN (fun t => 3989*trb B (fun v => (1105^z-1000^z)*v/1000^z) (5*(u+10)) t/(1000000*unit)) (80+min 520 ((5*(l+8)-415)/2)) := by
  unfold amt at h; rw [fe,fe,fe,fe,fe,fe] at h
  have h : lpb B (cc1 z) (arF (5*(u+10))+524288) ((f+(80+cnt (l+8)))*1000000000000000000000/3989+1) (80+cnt (l+8)) (arF ((5*(u+10)*(5*(u+10)-4*0)+3)/4)) 0 0 = true := h
  rw [← ar_eq,← ar_eq,cnt_eq] at h
  have hU : 1000000*unit = 1000000000000000000000 := by rw [← U_eq]; decide +kernel
  have h₁ := lpb_le hB (cc1_od z) (Nat.le_refl _) _ _ _ _ (by omega) (ar_le _) h
  rw [Nat.zero_add] at h₁
  have h₂ := quot (fun k => trb B (fun v => (1105^z-1000^z)*v/1000^z) (5*(u+10)) (0+k)) (80+min 520 ((5*(l+8)-415)/2)) (show 0 < 1000000*unit by rw [hU]; norm_num)
  simp only [Nat.zero_add] at h₁ h₂
  rw [hU] at h₂ ⊢
  refine Nat.le_of_add_le_add_right (b := 80+min 520 ((5*(l+8)-415)/2)) (le_trans ?_ h₂)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  generalize (f+(80+min 520 ((5*(l+8)-415)/2)))*1000000000000000000000 = z at *
  have h₃ := Nat.div_add_mod z 3989
  have h₄ := Nat.mod_lt z (show 3989 > 0 by norm_num)
  omega
/-- the final comparison of `Toll.Enough` at the value `f` in place of `amount` -/
def cmp (H B d g f : Nat) : Bool := pick (Nat.ble (raw% H*(1000000000000000+f)) (raw% 625*B*f*((d+g)*(d+g)))) true
  (both (Nat.ble (raw% 1000000000000000*d) (raw% f*g)) (Nat.ble (raw% 1000000000000000*H) (raw% 625*B*(1000000000000000*(d*d)+f*(g*g)))))
theorem cmp_ok {H B d g f C : ℕ} (h : cmp H B d g f = true) (hf : f ≤ C) :
    H*(unit+C) ≤ 625*B*C*(d+g)^2 ∨ unit*d ≤ C*g ∧ unit*H ≤ 625*B*(unit*d^2+C*g^2) := by
  have hu : unit = 1000000000000000 := by rw [← U_eq]; decide +kernel
  rw [hu,Nat.pow_two,Nat.pow_two,Nat.pow_two]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hf
  unfold cmp at h
  rcases pick_or h with h | h
  · left
    have h : H*(1000000000000000+f) ≤ 625*B*f*((d+g)*(d+g)) := ble_iff.mp h
    generalize (d+g)*(d+g) = s at *
    rcases Nat.eq_zero_or_pos f with rfl | hp
    · have : H = 0 := by simpa using h
      subst this; simp
    · have h₁ : H ≤ 625*B*s := by
        refine Nat.le_of_mul_le_mul_right (c := f) ?_ hp
        calc H*f ≤ H*(1000000000000000+f) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          _ ≤ _ := h
          _ = _ := by ring
      have h₂ := Nat.mul_le_mul_right k h₁
      calc H*(1000000000000000+(f+k)) = H*(1000000000000000+f)+H*k := by ring
        _ ≤ _ := Nat.add_le_add h h₂
        _ = _ := by ring
  · right
    rw [both_iff,ble_iff,ble_iff] at h
    have h₁ : 1000000000000000*d ≤ f*g := h.1
    have h₂ : 1000000000000000*H ≤ 625*B*(1000000000000000*(d*d)+f*(g*g)) := h.2
    exact ⟨h₁.trans (Nat.mul_le_mul_right _ hf),h₂.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) _))⟩
/-- a value `f` for `cmp`; nothing is claimed about it -/
def gsf (H B d g : Nat) : Nat := force (raw% 625*B) fun w => force (raw% w*((d+g)*(d+g))) fun M =>
  force (pick (Nat.ble M H) 1000000000000000000 (raw% H*1000000000000000/(M-H)+1)) fun a =>
  force (raw% 1000000000000000*d/g+1) fun x => force (raw% 1000000000000000*(H-w*(d*d))/(w*(g*g))+1) fun y => force (pick (Nat.ble x y) y x) fun b => pick (Nat.ble a b) a b
def eno (t z B l u h d g : Nat) : Bool := both (both (Nat.ble 1 B) (both (Nat.ble 50 u) (both (Nat.ble (raw% d+g+2) (raw% 4*l)) (Nat.ble (raw% g+h+1) (raw% 5*l)))))
  (force (raw% t*t+B*250000+625*(B-1)*(8800+(h+1)*(h+1))) fun H => force (gsf H B d g) fun f => both (cmp H B d g f) (amt z B l u f))
end
end BW.Low
/-- `omega`, after the direct proofs from one hypothesis; these give much smaller terms -/
macro "omq" : tactic => `(tactic| first | assumption | exact Nat.gt_of_not_le (by assumption) | exact Nat.add_le_add_right (by assumption) 2 | omega)
