/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.T1



/- Source module: T2 -/
@[expose] public section

/-! Lane B: the Gaussian table, digits of the recurrence and their errors. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset
open Pan (pf Gd)

def conv {R : Type*} [CommSemiring R] (u v : ℕ → R) (k : ℕ) : R := ∑ i ∈ Finset.range (k+1), u i*v (k-i)

section
open Polynomial
theorem MP_eq : Pan.MP = pf 256 24 (fun _ => 2^256-2^104) := by decide +kernel
theorem pf_mul_low {w n : ℕ} (hn : 0 < n) (u v : ℕ → ℕ) : ∃ r, pf w n u*pf w n v = pf w n (conv u v)+2^(w*n)*r := by
  set p : ℕ[X] := ∑ i ∈ Finset.range n, C (u i)*X^i with hp
  set q : ℕ[X] := ∑ i ∈ Finset.range n, C (v i)*X^i with hq
  have cf : ∀ (f : ℕ → ℕ) k, (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).coeff k = if k < n then f k else 0 := fun f k => by
    simp [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  have ev : ∀ f : ℕ → ℕ, pf w n f = (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).eval (2^w) := fun f => by
    rw [Pan.pf_sum,eval_finsetSum]
    exact sum_congr rfl fun k _ => by rw [eval_mul,eval_C,eval_pow,eval_X,pow_mul]
  have hd : (p*q).natDegree < n+n := by
    have h : ∀ f : ℕ → ℕ, (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).natDegree ≤ n-1 := fun f =>
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [cf,if_neg (by omega)]
    have := natDegree_mul_le (p:=p) (q:=q)
    have h₁ := h u; have h₂ := h v
    rw [←hp] at h₁; rw [←hq] at h₂
    omega
  refine ⟨∑ k ∈ Finset.range n, (p*q).coeff (n+k)*2^(w*k),?_⟩
  rw [ev u,ev v,←hp,←hq,←eval_mul,eval_eq_sum_range' hd,sum_range_add,Pan.pf_sum]
  have h₂ : ∑ k ∈ Finset.range n, (p*q).coeff (n+k)*(2^w)^(n+k) = ∑ k ∈ Finset.range n, 2^(w*n)*((p*q).coeff (n+k)*2^(w*k)) :=
    sum_congr rfl fun k _ => by rw [←pow_mul,mul_add,pow_add]; ring
  have h₁ : ∑ k ∈ Finset.range n, (p*q).coeff k*(2^w)^k = ∑ k ∈ Finset.range n, conv u v k*2^(w*k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [←pow_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,conv]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    (try dsimp only)
    rw [hp,hq,cf,cf,if_pos (by omega),if_pos (by omega)]
  rw [h₁,h₂,←mul_sum]
end

theorem conv_bound {u v : ℕ → ℕ} (hu : ∀ n, u n ≤ 2^105) (hv : ∀ n, v n ≤ 2^105) {k : ℕ} (hk : k < 24) : conv u v k < 2^256 := by
  have h : conv u v k ≤ ∑ i ∈ Finset.range (k+1), 2^105*2^105 := sum_le_sum fun i _ => Nat.mul_le_mul (hu i) (hv _)
  rw [sum_const,card_range,smul_eq_mul] at h
  have h' : (k+1)*(2^105*2^105) ≤ 24*(2^105*2^105) := Nat.mul_le_mul_right _ (by omega)
  exact lt_of_le_of_lt (h.trans h') (by norm_num)
theorem mpv_eq {u v : ℕ → ℕ} (hu : ∀ n, u n ≤ 2^105) (hv : ∀ n, v n ≤ 2^105) : mpv (pf 256 24 u) (pf 256 24 v) = pf 256 24 (fun k => conv u v k/2^104) := by
  obtain ⟨r,hr⟩ := pf_mul_low (w:=256) (n:=24) (by norm_num) u v
  have h₁ : pf 256 24 (conv u v) < 2^(256*24) := Pan.pf_lt _ fun k hk => conv_bound hu hv hk
  have h₂ : pf 256 24 (fun _ => 2^256-2^104) < 2^(256*24) := Pan.pf_lt _ fun k _ => by norm_num
  have h : pf 256 24 u*pf 256 24 v&&&Pan.MP = 2^104*pf 256 24 (fun k => conv u v k/2^104) := by
    have hs := Pan.land_step (b:=r) (d:=0) h₁ h₂
    rw [mul_zero,add_zero,Nat.and_zero,mul_zero,add_zero] at hs
    rw [hr,MP_eq,hs,Pan.pf_land (fun k hk => conv_bound hu hv hk) (fun k _ => by norm_num),←Pan.pf_mul]
    exact Pan.pf_congr fun k hk => Pan.mask_high (by norm_num) (conv_bound hu hv hk)
  rw [mpv,h,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by positivity)]

/-! ### Real sequences -/
def nm (f : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.range 24, |f n|
theorem nm_nonneg (f : ℕ → ℝ) : 0 ≤ nm f := sum_nonneg fun _ _ => abs_nonneg _
theorem nm_add (f g : ℕ → ℝ) : nm (fun n => f n+g n) ≤ nm f+nm g := by
  unfold nm; rw [←sum_add_distrib]; exact sum_le_sum fun n _ => abs_add_le _ _
theorem nm_conv (f g : ℕ → ℝ) : nm (conv f g) ≤ nm f*nm g := by
  have h : ∀ k ∈ Finset.range 24, |conv f g k| ≤ ∑ i ∈ Finset.range 24, if i ≤ k then |f i| * |g (k-i)| else 0 := fun k hk => by
    have hk := Finset.mem_range.mp hk
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [←sum_filter]
    refine le_of_eq (sum_congr ?_ fun i _ => abs_mul _ _)
    ext i; simp only [Finset.mem_range,mem_filter]; omega
  refine (sum_le_sum h).trans ?_
  rw [sum_comm,nm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [←sum_filter,←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : ∑ k ∈ (Finset.range 24).filter (fun k => i ≤ k), |g (k-i)| = ∑ k ∈ Finset.range (24-i), |g k| := by
    refine sum_nbij' (fun k => k-i) (fun k => k+i) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk; (try dsimp only); omega
    · intro k _; (try dsimp only); omega
    · intro k _; rfl
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
theorem conv_sub (f g f' g' : ℕ → ℝ) (k : ℕ) : conv f g k-conv f' g' k = conv (fun n => f n-f' n) g k+conv f' (fun n => g n-g' n) k := by
  unfold conv; rw [←sum_sub_distrib,←sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- value of a digit -/
def rv (d : ℕ → ℕ) (n : ℕ) : ℝ := (d n:ℝ)/2^104
theorem rv_step {u v : ℕ → ℕ} {f g : ℕ → ℝ} : nm (fun k => rv (fun k => conv u v k/2^104) k-conv f g k) ≤
    nm (fun n => rv u n-f n)*(nm g+nm (fun n => rv v n-g n))+nm f*nm (fun n => rv v n-g n)+24/2^104 := by
  have h : ∀ k, |rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k| ≤ 1/2^104 := fun k => by
    have e : conv (rv u) (rv v) k = ((conv u v k:ℕ):ℝ)/2^104/2^104 := by
      unfold conv rv; push_cast; rw [sum_div,sum_div]; exact sum_congr rfl fun _ _ => by ring
    have h₁ : ((conv u v k/2^104:ℕ):ℝ) ≤ ((conv u v k:ℕ):ℝ)/2^104 :=
      (Nat.cast_div_le (α:=ℝ) (m:=conv u v k) (n:=2^104)).trans (le_of_eq (by rw [Nat.cast_pow,Nat.cast_ofNat]))
    have h₂ : ((conv u v k:ℕ):ℝ)/2^104 < ((conv u v k/2^104:ℕ):ℝ)+1 := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a:=conv u v k) (b:=2^104) (by positivity)
      have h₃ : conv u v k < (conv u v k/2^104+1)*2^104 := by linarith
      exact_mod_cast h₃
    rw [e,rv,←sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
  have h' : nm (fun k => rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k) ≤ 24/2^104 := by
    refine (sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
    rw [sum_const,card_range]; norm_num
  have hv : nm (rv v) ≤ nm g+nm (fun n => rv v n-g n) := by
    have := nm_add g (fun n => rv v n-g n)
    simpa using this
  have e : (fun k => rv (fun k => conv u v k/2^104) k-conv f g k) = fun k => (rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k)+
      (conv (fun n => rv u n-f n) (rv v) k+conv f (fun n => rv v n-g n) k) := by
    funext k; rw [←conv_sub]; ring
  rw [e]
  refine (nm_add _ _).trans ?_
  have h₁ := (nm_add (fun k => conv (fun n => rv u n-f n) (rv v) k) (fun k => conv f (fun n => rv v n-g n) k)).trans (add_le_add (nm_conv _ _) (nm_conv _ _))
  have h₂ := mul_le_mul_of_nonneg_left hv (nm_nonneg (fun n => rv u n-f n))
  linarith

/-- the exact digits -/
def ge (a x : ℝ) (n : ℕ) : ℝ := Real.exp a*x^n/n.factorial
theorem ge_conv (a b x y : ℝ) (k : ℕ) : conv (ge a x) (ge b y) k = ge (a+b) (x+y) k := by
  unfold conv ge
  rw [Real.exp_add,add_pow,mul_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc := Nat.choose_mul_factorial_mul_factorial hi
  have h₁ : (i.factorial:ℝ) ≠ 0 := by positivity
  have h₂ : ((k-i).factorial:ℝ) ≠ 0 := by positivity
  have h₃ : (k.factorial:ℝ) ≠ 0 := by positivity
  have hc' : (k.choose i:ℝ)*i.factorial*(k-i).factorial = k.factorial := by exact_mod_cast hc
  field_simp
  rw [←hc']; ring
theorem nm_ge (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : nm (ge a x) ≤ Real.exp (a+x) := by
  have h := Real.sum_le_exp_of_nonneg hx 24
  have e : nm (ge a x) = Real.exp a*∑ n ∈ Finset.range 24, x^n/n.factorial := by
    unfold nm ge; rw [mul_sum]
    exact sum_congr rfl fun n _ => by rw [abs_of_nonneg (by positivity)]; ring
  rw [e,Real.exp_add]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
end PanPlan
end
end

/- Source module: T3 -/
@[expose] public section

/-! Lane B: **Layer 1**, the table. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset
open Pan (pf Gd)

def cutd (f : ℕ → ℕ) (k : ℕ) : ℕ := if k < 24 then f k else 0
/-- digits of the ratio and of the rows -/
def dJ (d : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ℕ
  | 0 => d
  | l+1 => cutd fun k => conv (dJ d q l) (fun n => if n = 0 then q else 0) k/2^104
def dR (d : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun n => if n = 0 then 2^104 else 0
  | l+1 => cutd fun k => conv (dR d q l) (dJ d q l) k/2^104

def xJ (l : ℕ) : ℕ → ℝ := ge (-(2*(l:ℝ)+1)/36450) (1/540)
def xR (l : ℕ) : ℕ → ℝ := ge (-((l:ℝ)^2/36450)) ((l:ℝ)/540)
def xQ : ℕ → ℝ := ge (-(2/36450)) 0

theorem xJ_step (l : ℕ) : conv (xJ l) xQ = xJ (l+1) := by
  funext k; rw [xJ,xQ,ge_conv,xJ]; congr 1 <;> push_cast <;> ring
theorem xR_step (l : ℕ) : conv (xR l) (xJ l) = xR (l+1) := by
  funext k; rw [xR,xJ,ge_conv,xR]; congr 1 <;> push_cast <;> ring
theorem xQ_eq (n : ℕ) : xQ n = if n = 0 then Real.exp (-(2/36450)) else 0 := by
  unfold xQ ge; split_ifs with h
  · subst h; simp
  · simp [h]
theorem xR_zero (n : ℕ) : xR 0 n = if n = 0 then 1 else 0 := by
  unfold xR ge; split_ifs with h
  · subst h; simp
  · simp [h]

theorem nm_digit {f g : ℕ → ℝ} {n : ℕ} (hn : n < 24) : |f n| ≤ nm g+nm (fun n => f n-g n) := by
  have h₁ : |g n| ≤ nm g := single_le_sum (f:=fun n => |g n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
  have h₂ : |f n-g n| ≤ nm (fun n => f n-g n) := single_le_sum (f:=fun n => |f n-g n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
  calc |f n| = |g n+(f n-g n)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
theorem dig_small {d : ℕ → ℕ} {n : ℕ} (h : |rv d n| ≤ 2) : d n ≤ 2^105 := by
  have h := (abs_le.mp h).2
  rw [rv,div_le_iff₀ (by positivity)] at h
  have : (d n:ℝ) ≤ ((2^105:ℕ):ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem nm_cut (f : ℕ → ℕ) (g : ℕ → ℝ) : nm (fun n => rv (cutd f) n-g n) = nm (fun n => rv f n-g n) :=
  sum_congr rfl fun n hn => by simp only [rv,cutd,if_pos (Finset.mem_range.mp hn)]
theorem cut_small {f : ℕ → ℕ} {g : ℕ → ℝ} (h : nm g+nm (fun n => rv (cutd f) n-g n) ≤ 2) (n : ℕ) : cutd f n ≤ 2^105 := by
  by_cases hn : n < 24
  · exact dig_small ((nm_digit (f:=rv (cutd f)) (g:=g) hn).trans h)
  · rw [cutd,if_neg hn]; positivity

/-- the data of the recurrence -/
structure Rec (d : ℕ → ℕ) (q : ℕ) : Prop where
  J : nm (fun n => rv d n-xJ 0 n) ≤ 24/2^104
  q : |(q:ℝ)/2^104-Real.exp (-(2/36450))| ≤ 1/2^104
variable {d : ℕ → ℕ} {q : ℕ}

theorem q_nm (h : Rec d q) : nm (fun n => rv (fun n => if n = 0 then q else 0) n-xQ n) ≤ 1/2^104 := by
  unfold nm
  rw [sum_eq_single 0]
  · (try dsimp only); rw [xQ_eq,rv]; simpa using h.q
  · intro n _ hn; (try dsimp only); rw [xQ_eq,rv]; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h
theorem xQ_nm : nm xQ ≤ 1 := (nm_ge _ le_rfl).trans (Real.exp_le_one_iff.mpr (by norm_num))
theorem xJ_nm (l : ℕ) : nm (xJ l) ≤ Real.exp (-(2*(l:ℝ)+1)/36450+1/540) := nm_ge _ (by norm_num)
theorem xJ_nm' (l : ℕ) : nm (xJ l) ≤ 1.01 := by
  refine (xJ_nm l).trans ((Real.exp_le_exp.mpr (show _ ≤ (1/540:ℝ) from ?_)).trans ?_)
  · have : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have : -(2*(l:ℝ)+1)/36450 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    linarith
  · have := Real.exp_bound_div_one_sub_of_interval (x:=1/540) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
/-- the error of the ratio -/
theorem J_err (h : Rec d q) (l : ℕ) (hl : l ≤ 1600) : nm (fun n => rv (dJ d q l) n-xJ l n) ≤ (l+1)*(26/2^104) := by
  induction l with
  | zero => refine h.J.trans ?_; norm_num
  | succ l ih =>
    have ih := ih (by omega)
    have hs := rv_step (u:=dJ d q l) (v:=fun n => if n = 0 then q else 0) (f:=xJ l) (g:=xQ)
    rw [xJ_step] at hs
    rw [dJ,nm_cut]
    refine hs.trans ?_
    have h₁ := q_nm h
    have h₂ := xQ_nm
    have h₃ := xJ_nm' l
    have hq : nm xQ+nm (fun n => rv (fun n => if n = 0 then q else 0) n-xQ n) ≤ 1+1/2^104 := add_le_add h₂ h₁
    have a₁ := mul_le_mul ih hq (add_nonneg (nm_nonneg _) (nm_nonneg _)) (by positivity)
    have a₂ := mul_le_mul h₃ h₁ (nm_nonneg _) (by norm_num)
    have hl' : (l:ℝ) ≤ 1600 := by exact_mod_cast (by omega : l ≤ 1600)
    refine (add_le_add (add_le_add a₁ a₂) le_rfl).trans ?_
    push_cast
    have e : ((l:ℝ)+1)*(26/2^104)*(1+1/2^104) = ((l:ℝ)+1)*(26/2^104)+((l:ℝ)+1)*(26/2^104/2^104) := by ring
    rw [e]
    have : ((l:ℝ)+1)*(26/2^104/2^104) ≤ 1601*(26/2^104/2^104) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (1601:ℝ)*(26/2^104/2^104)+1.01*(1/2^104)+24/2^104 ≤ 26/2^104 := by norm_num
    linarith
/-- the size of a row -/
def mainR (l : ℕ) : ℝ := Real.exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)
theorem step_real {l M P γ E D ME JE x : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 1600) (hM : 0 ≤ M) (hP : P = M*γ) (hγ : 0.91 ≤ γ) (hγ' : γ ≤ 1.002)
    (hE : E ≤ l*6.2e-27*M+3e-28) (hE₀ : 0 ≤ E) (hD : D ≤ 1601*(26/2^104)) (hD₀ : 0 ≤ D) (hME : ME ≤ M) (hJE : JE ≤ γ) (hJE₀ : 0 ≤ JE)
    (hx : x ≤ E*(JE+D)+ME*D+24/2^104) (hc : γ ≤ 0.9804 ∨ 0.006 ≤ M) : x ≤ (l+1)*6.2e-27*P+3e-28 := by
  set δ : ℝ := 1601*(26/2^104) with hδ
  have hδ₁ : δ ≤ 2.06e-27 := by rw [hδ]; norm_num
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  have u : (24:ℝ)/2^104 ≤ 1.2e-30 := by norm_num
  have b₀ : 0 ≤ l*6.2e-27*M+3e-28 := by positivity
  have h₁ : E*(JE+D) ≤ (l*6.2e-27*M+3e-28)*(γ+2.06e-27) := mul_le_mul hE (add_le_add hJE (hD.trans hδ₁)) (add_nonneg hJE₀ hD₀) b₀
  have h₂ : ME*D ≤ M*2.06e-27 := mul_le_mul hME (hD.trans hδ₁) hD₀ hM
  have h₃ : l*M ≤ 1600*M := mul_le_mul_of_nonneg_right hl hM
  have h₄ : 0.91*M ≤ P := by rw [hP]; nlinarith
  have e : (l*6.2e-27*M+3e-28)*(γ+2.06e-27) = l*6.2e-27*P+(l*M)*(6.2e-27*2.06e-27)+3e-28*γ+3e-28*2.06e-27 := by rw [hP]; ring
  rw [e] at h₁
  rcases hc with hc | hc
  · linarith
  · linarith
theorem R_err (h : Rec d q) (l : ℕ) (hl : l ≤ 1600) : nm (fun n => rv (dR d q l) n-xR l n) ≤ l*6.2e-27*mainR l+3e-28 := by
  induction l with
  | zero =>
    have : nm (fun n => rv (dR d q 0) n-xR 0 n) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      (try dsimp only); rw [xR_zero,rv,dR]
      by_cases hn : n = 0
      · subst hn; simp; norm_num
      · simp [hn]
    rw [this]; simp; norm_num
  | succ l ih =>
    have ih := ih (by omega)
    have hs := rv_step (u:=dR d q l) (v:=dJ d q l) (f:=xR l) (g:=xJ l)
    rw [xR_step] at hs
    rw [dR,nm_cut]
    have hl' : (l:ℝ) ≤ 1599 := by exact_mod_cast (by omega : l ≤ 1599)
    have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have hJ : nm (fun n => rv (dJ d q l) n-xJ l n) ≤ 1601*(26/2^104) :=
      (J_err h l (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have e : mainR (l+1) = mainR l*Real.exp (-(2*(l:ℝ)+1)/36450+1/540) := by
      rw [mainR,mainR,←Real.exp_add]; congr 1; push_cast; ring
    have g₁ : 0.91 ≤ Real.exp (-(2*(l:ℝ)+1)/36450+1/540) := by
      have := Real.add_one_le_exp (-(2*(l:ℝ)+1)/36450+1/540); linarith
    have g₂ : Real.exp (-(2*(l:ℝ)+1)/36450+1/540) ≤ 1.002 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (1/540:ℝ) by linarith)).trans ?_
      exact (Real.exp_bound_div_one_sub_of_interval (x:=1/540) (by norm_num) (by norm_num)).trans (by norm_num)
    push_cast
    refine step_real hl₀ (by linarith) (Real.exp_pos _).le e g₁ g₂ ih (nm_nonneg _) hJ (nm_nonneg _) (nm_ge _ (by positivity)) (xJ_nm l) (nm_nonneg _) hs ?_
    by_cases h₄ : 400 ≤ l
    · left
      have h₄ : (400:ℝ) ≤ l := by exact_mod_cast h₄
      have : Real.exp (-(2*(l:ℝ)+1)/36450+1/540) ≤ Real.exp (-0.02) := Real.exp_le_exp.mpr (by linarith)
      have h₅ : (1.02:ℝ) ≤ Real.exp 0.02 := by have := Real.add_one_le_exp (0.02:ℝ); linarith
      rw [Real.exp_neg] at this
      have h₆ := inv_anti₀ (by norm_num) h₅
      refine this.trans (h₆.trans (by norm_num))
    · right
      have h₄ : (l:ℝ) ≤ 400 := by exact_mod_cast (by omega : l ≤ 400)
      have h₅ : Real.exp (-5) ≤ mainR l := Real.exp_le_exp.mpr (by nlinarith)
      refine le_trans ?_ h₅
      rw [Real.exp_neg,show (5:ℝ) = ((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
      have h₆ : Real.exp 1^5 ≤ 2.7182818286^5 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
      refine le_trans ?_ (inv_anti₀ (by positivity) h₆)
      norm_num

theorem mainR_le (l : ℕ) : mainR l ≤ 1.04 := by
  refine (Real.exp_le_exp.mpr (show _ ≤ (1/32:ℝ) by nlinarith [sq_nonneg ((l:ℝ)-33.75)])).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (x:=1/32) (by norm_num) (by norm_num)).trans (by norm_num)
theorem J_le (h : Rec d q) (h₀ : ∀ n, d n ≤ 2^105) (l : ℕ) (hl : l ≤ 1600) (n : ℕ) : dJ d q l n ≤ 2^105 := by
  cases l with
  | zero => exact h₀ n
  | succ l =>
    refine cut_small (g:=xJ (l+1)) ?_ n
    have h₁ := J_err h (l+1) hl
    have h₂ := xJ_nm' (l+1)
    have hl' : (((l+1:ℕ):ℝ)) ≤ 1600 := by exact_mod_cast hl
    have : (((l+1:ℕ):ℝ)+1)*(26/2^104) ≤ 1601*(26/2^104) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (1601:ℝ)*(26/2^104) ≤ 0.1 := by norm_num
    exact (add_le_add h₂ h₁).trans (by linarith)
theorem R_bound (h : Rec d q) (l : ℕ) (hl : l ≤ 1600) : nm (fun n => rv (dR d q l) n-xR l n) ≤ 1e-23*mainR l+3e-28 := by
  refine (R_err h l hl).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) le_rfl)
  have hl' : (l:ℝ) ≤ 1600 := by exact_mod_cast hl
  linarith
theorem R_le (h : Rec d q) (l : ℕ) (hl : l ≤ 1600) (n : ℕ) : dR d q l n ≤ 2^105 := by
  cases l with
  | zero => rw [dR]; (try dsimp only); split_ifs <;> norm_num
  | succ l =>
    refine cut_small (g:=xR (l+1)) ?_ n
    have h₁ := R_bound h (l+1) hl
    have h₂ : nm (xR (l+1)) ≤ mainR (l+1) := nm_ge _ (by positivity)
    have h₃ := mainR_le (l+1)
    exact (add_le_add h₂ h₁).trans (by linarith)

theorem cut_pf (f : ℕ → ℕ) : pf 256 24 (cutd f) = pf 256 24 f := Pan.pf_congr fun k hk => if_pos hk
theorem single_pf (a : ℕ) : a = pf 256 24 (fun n => if n = 0 then a else 0) := by
  rw [Pan.pf_sum,sum_eq_single 0 (fun n _ hn => by simp [hn]) (fun h => absurd (Finset.mem_range.mpr (by norm_num)) h)]; simp
theorem rows_pf {J : ℕ} (hJ : J = pf 256 24 d) (h : Rec d q) (h₀ : ∀ n, d n ≤ 2^105) (hq : q ≤ 2^105) (l : ℕ) (hl : l ≤ 1600) :
    rowJ J q l = pf 256 24 (dJ d q l) ∧ rowR J q l = pf 256 24 (dR d q l) := by
  induction l with
  | zero =>
    constructor
    · unfold rowJ dJ; exact hJ
    · unfold rowR dR; exact single_pf _
  | succ l ih =>
    obtain ⟨i₁,i₂⟩ := ih (by omega)
    constructor
    · unfold rowJ dJ
      rw [i₁,cut_pf]
      have e := mpv_eq (v:=fun n => if n = 0 then q else 0) (J_le h h₀ l (by omega)) (fun n => by (try dsimp only); split_ifs; exacts [hq,by positivity])
      rw [←single_pf q] at e
      exact e
    · unfold rowR dR
      rw [i₁,i₂,cut_pf]
      exact mpv_eq (R_le h l (by omega)) (J_le h h₀ l (by omega))

/-- **Layer 1** -/
theorem table_layer : TableLayer := by
  intro q₀ g Hs Hr hC hT
  refine ⟨rowsV g,?_,cols_table hT,fun z k => rowsG_eq z g k⟩
  obtain ⟨d₀,hd₀,hd₁⟩ := hC.J
  have hx : ∀ n : ℕ, Real.exp (-(1/36450))/(540^n*n.factorial) = xJ 0 n := fun n => by
    unfold xJ ge; rw [div_pow,one_pow]; field_simp; norm_num
  have hx₁ : ∀ n : ℕ, Real.exp (-(1/36450))/(540^n*n.factorial) ≤ (1:ℝ) := fun n =>
    div_le_one_of_le₀ ((Real.exp_le_one_iff.mpr (by norm_num)).trans (by
      have h₁ : (1:ℝ) ≤ 540^n := one_le_pow₀ (by norm_num)
      have h₂ : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
      exact one_le_mul_of_one_le_of_one_le h₁ h₂)) (by positivity)
  have hR : Rec (cutd d₀) g.q2 := by
    refine ⟨?_,hC.q2⟩
    rw [nm_cut]
    refine (sum_le_sum (g:=fun _ => 1/2^104) fun n hn => ?_).trans (le_of_eq (by rw [sum_const,card_range]; norm_num))
    (try dsimp only); rw [←hx]; exact hd₁ n (Finset.mem_range.mp hn)
  have h₀ : ∀ n, cutd d₀ n ≤ 2^105 := fun n => by
    by_cases hn : n < 24
    · rw [cutd,if_pos hn]
      refine dig_small ?_
      have h₁ := abs_le.mp (hd₁ n hn)
      have h₂ : 0 ≤ rv d₀ n := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
      have h₃ : (1:ℝ)/2^104 ≤ 1 := by norm_num
      have h₄ : rv d₀ n-Real.exp (-(1/36450))/(540^n*n.factorial) ≤ 1/2^104 := h₁.2
      rw [abs_of_nonneg h₂]
      linarith [hx₁ n]
    · rw [cutd,if_neg hn]; positivity
  have hq : g.q2 ≤ 2^105 := by
    have h₁ := (abs_le.mp hC.q2).2
    have h₂ : Real.exp (-(2/36450)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h₃ : (g.q2:ℝ)/2^104 ≤ 2 := by
      have : (1:ℝ)/2^104 ≤ 1 := by norm_num
      linarith
    rw [div_le_iff₀ (by positivity)] at h₃
    have : (g.q2:ℝ) ≤ ((2^105:ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hJ : g.J = pf 256 24 (cutd d₀) := by rw [cut_pf,Pan.pf_sum]; exact hd₀
  refine ⟨?_,fun l hl => ⟨dR (cutd d₀) g.q2 l,?_,R_le hR l hl,?_⟩⟩
  · rw [rowsV,tab_length]; rfl
  · rw [rowsV,tab_getD _ (show l < Pan.LT+1 from Nat.lt_succ_of_le hl),(rows_pf hJ hR h₀ hq l hl).2,Pan.pf_sum]
  · exact R_bound hR l hl
end PanPlan
end
end
