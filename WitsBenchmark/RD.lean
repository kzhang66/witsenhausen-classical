/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.DE
public import WitsBenchmark.EB_M





/- Source module: RB -/
@[expose] public section

/-! Lane D, real part B: one mesh point of a row. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

/-- the two row polynomials of one mesh point -/
noncomputable def fj (T : ℕ → ℝ) (β β2 ξ : ℝ) : ℝ := ∑ i ∈ range 20, FC (fun n => T n*β) (fun n => if n = 20 then 0 else T n*β2) T i*ξ^i
noncomputable def pj (T : ℕ → ℝ) (β β2 ξ : ℝ) : ℝ := ∑ i ∈ range 20, PC (fun n => T n*β) (fun n => if n = 20 then 0 else T n*β2) T i*ξ^i

theorem fj_eq (τ β β2 ξ : ℝ) : fj (fun n => τ^n/n.factorial) β β2 ξ = 8*ξ^2*β*eT 18 (ξ*τ)+256*β2*τ*eT 19 (ξ*τ)+16*(2*ξ*eT 19 (ξ*τ)+ξ^2*τ*eT 18 (ξ*τ))
    -128*β*(eT 20 (ξ*τ)+ξ*τ*eT 19 (ξ*τ))-16*ξ*β2*eT 19 (ξ*τ)-ξ^3*eT 17 (ξ*τ) := by
  unfold fj eT FC shR
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  norm_num
  ring
theorem pj_eq (τ β β2 ξ : ℝ) : pj (fun n => τ^n/n.factorial) β β2 ξ = 16*β2*eT 20 (ξ*τ)+ξ^2*eT 18 (ξ*τ)-8*ξ*β*eT 19 (ξ*τ) := by
  unfold pj eT PC shR
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  norm_num
  ring

theorem shR_lin (w : ℝ) (T T' : ℕ → ℝ) (n k : ℕ) : shR (fun n => T n-w*T' n) n k = shR T n k-w*shR T' n k := by
  unfold shR; split_ifs <;> ring
theorem shR_mul (T : ℕ → ℝ) (β : ℝ) (n k : ℕ) : shR (fun n => T n*β) n k = shR T n k*β := by
  unfold shR; split_ifs <;> ring
theorem fj_sub (w : ℝ) (T T' : ℕ → ℝ) (β β2 ξ : ℝ) : fj T β β2 ξ-w*fj T' β β2 ξ = fj (fun n => T n-w*T' n) β β2 ξ := by
  unfold fj
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold FC
  simp only [shR_mul,shR_lin]
  by_cases h : i+1 = 20
  · have h' : i ≠ 20 := by omega
    have e : ∀ T : ℕ → ℝ, shR (fun n => if n = 20 then 0 else T n*β2) i 1 = shR T i 1*β2 := fun T => by
      unfold shR; by_cases c : i < 1
      · rw [if_pos c,if_pos c,zero_mul]
      · rw [if_neg c,if_neg c]; (try dsimp only); rw [if_neg (by omega)]
    simp only [e,shR_lin]; rw [if_pos h,if_pos h,if_pos h]; ring
  · by_cases h2 : i = 21
    · subst h2; unfold shR; norm_num; ring
    have e : ∀ T : ℕ → ℝ, shR (fun n => if n = 20 then 0 else T n*β2) i 1 = shR T i 1*β2 := fun T => by
      unfold shR; by_cases c : i < 1
      · rw [if_pos c,if_pos c,zero_mul]
      · rw [if_neg c,if_neg c]; (try dsimp only); rw [if_neg (by omega)]
    simp only [e,shR_lin]; rw [if_neg h,if_neg h,if_neg h]; ring
theorem pj_sub (w : ℝ) (T T' : ℕ → ℝ) (β β2 ξ : ℝ) : pj T β β2 ξ-w*pj T' β β2 ξ = pj (fun n => T n-w*T' n) β β2 ξ := by
  unfold pj
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold PC
  simp only [shR_mul,shR_lin]
  have h : i ≠ 20 := by have := mem_range.mp hi; omega
  rw [if_neg h,if_neg h,if_neg h]; ring

theorem shR_le {T : ℕ → ℝ} {η : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) {i : ℕ} (hi : i < 20) (k : ℕ) : |shR T i k| ≤ η := by
  unfold shR; split_ifs
  · simpa using hη
  · exact h _ (by omega)
theorem pow_xi {ξ : ℝ} (hξ : |ξ| ≤ 1.081) {i : ℕ} (hi : i < 20) : |ξ^i| ≤ 4.4 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hξ i).trans ((pow_le_pow_right₀ (by norm_num) (by omega : i ≤ 19)).trans (by norm_num))
theorem fj_small {T : ℕ → ℝ} {η β β2 ξ : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) (hξ : |ξ| ≤ 1.081) :
    |fj T β β2 ξ| ≤ 88*(5136* |β2|+2568* |β|+321)*η := by
  unfold fj
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (5136* |β2|+2568* |β|+321)*η*4.4) fun i hi => ?_).trans (by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; linarith))
  have hi := mem_range.mp hi
  rw [abs_mul]
  refine mul_le_mul ?_ (pow_xi hξ hi) (abs_nonneg _) (by positivity)
  have nr : ((i:ℝ)+1) ≤ 20 := by exact_mod_cast hi
  have nr0 : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have a₁ := shR_le h hη hi 2
  have a₂ := shR_le h hη hi 1
  have a₃ := shR_le h hη hi 3
  have a₄ := h i hi
  have a₅ : |(if i+1 = 20 then (0:ℝ) else T (i+1)*β2)| ≤ |β2| *η := by
    split_ifs with c
    · simpa using mul_nonneg (abs_nonneg β2) hη
    · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (h _ (by omega)) (abs_nonneg _)
  have a₆ : |shR (fun n => if n = 20 then 0 else T n*β2) i 1| ≤ |β2| *η := by
    unfold shR; split_ifs with c
    · simpa using mul_nonneg (abs_nonneg β2) hη
    · (try dsimp only)
      rw [if_neg (by omega)]
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (h _ (by omega)) (abs_nonneg _)
  unfold FC
  rw [shR_mul]
  (try dsimp only)
  generalize (if i+1 = 20 then (0:ℝ) else T (i+1)*β2) = P at *
  generalize shR (fun n => if n = 20 then 0 else T n*β2) i 1 = Q at *
  have b₁ : |8*(shR T i 2*β)| ≤ 8*(η* |β|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]; gcongr
  have b₂ : |256*((i:ℝ)+1)*P| ≤ 256*20*(|β2| *η) := by rw [abs_mul,abs_of_nonneg (by positivity)]; gcongr
  have b₃ : |16*((i:ℝ)+1)*shR T i 1| ≤ 16*20*η := by rw [abs_mul,abs_of_nonneg (by positivity)]; gcongr
  have b₄ : |128*((i:ℝ)+1)*(T i*β)| ≤ 128*20*(η* |β|) := by rw [abs_mul,abs_of_nonneg (by positivity),abs_mul]; gcongr
  have b₅ : |16*Q| ≤ 16*(|β2| *η) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
  rw [abs_le] at *
  constructor <;> nlinarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2,b₄.1,b₄.2,b₅.1,b₅.2,a₃.1,a₃.2]
theorem pj_small {T : ℕ → ℝ} {η β β2 ξ : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) (hξ : |ξ| ≤ 1.081) :
    |pj T β β2 ξ| ≤ 88*(16* |β2|+8* |β|+1)*η := by
  unfold pj
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (16* |β2|+8* |β|+1)*η*4.4) fun i hi => ?_).trans (by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; linarith))
  have hi := mem_range.mp hi
  rw [abs_mul]
  refine mul_le_mul ?_ (pow_xi hξ hi) (abs_nonneg _) (by positivity)
  have a₁ := shR_le h hη hi 2
  have a₂ := shR_le h hη hi 1
  have a₄ := h i hi
  unfold PC
  (try dsimp only)
  rw [shR_mul,if_neg (by omega : i ≠ 20)]
  have b₁ : |8*(shR T i 1*β)| ≤ 8*(η* |β|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]; gcongr
  have b₂ : |16*(T i*β2)| ≤ 16*(η* |β2|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
  rw [abs_le] at *
  constructor <;> nlinarith [b₁.1,b₁.2,b₂.1,b₂.2,a₁.1,a₁.2]

/-! ### The remainder of the series -/
theorem exp_half : exp (1/2:ℝ) ≤ 1.6488 := by
  have h := Real.exp_one_lt_d9
  have h' : exp (1/2:ℝ)^2 = exp 1 := by rw [←Real.exp_nat_mul]; norm_num
  nlinarith [exp_pos (1/2:ℝ)]
theorem gauss_pow {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) (m : ℕ) : exp (-(8*τ^2))*exp |ξ*τ| *(ξ*τ)^(2*m) ≤ 1.6488*(m.factorial/6.34^m) := by
  set x := ξ*τ with hx
  have h₁ : x^2 ≤ 1.169*τ^2 := by
    have : ξ^2 ≤ 1.081^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
    rw [hx,mul_pow]; nlinarith [sq_nonneg τ]
  have h₂ : exp (-(8*τ^2))*exp |x| ≤ 1.6488*exp (-(6.34*x^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_half (exp_pos _).le)
    rw [←exp_add,←exp_add]; refine exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have h₃ : x^(2*m) ≤ m.factorial/6.34^m*exp (6.34*x^2) := by
    have := Real.pow_div_factorial_le_exp (6.34*x^2) (by positivity) m
    rw [div_le_iff₀ (by positivity),mul_pow,←pow_mul] at this
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ 1.6488*exp (-(6.34*x^2))*(m.factorial/6.34^m*exp (6.34*x^2)) := mul_le_mul h₂ h₃ (by rw [pow_mul]; positivity) (by positivity)
    _ = 1.6488*(m.factorial/6.34^m)*(exp (-(6.34*x^2))*exp (6.34*x^2)) := by ring
    _ = _ := by rw [←exp_add,neg_add_cancel,exp_zero,mul_one]
/-- weighted remainders -/
def Rem (w ξ τ r₁ r₂ r₃ r₄ : ℝ) : Prop := w* |exp (ξ*τ)-eT 17 (ξ*τ)| ≤ r₁ ∧ w* |exp (ξ*τ)-eT 18 (ξ*τ)| ≤ r₂ ∧ w* |exp (ξ*τ)-eT 19 (ξ*τ)| ≤ r₃ ∧ w* |exp (ξ*τ)-eT 20 (ξ*τ)| ≤ r₄
theorem rem_near {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) : Rem (exp (-(8*τ^2))) ξ τ 8.9e-17 5.8e-18 4e-19 2.5e-20 := by
  have g₈ := gauss_pow (τ:=τ) hξ 8
  have g₉ := gauss_pow (τ:=τ) hξ 9
  have g₀ := gauss_pow (τ:=τ) hξ 10
  have key : ∀ (n : ℕ) (A : ℝ), exp (-(8*τ^2))*exp |ξ*τ| * |ξ*τ|^n ≤ A → exp (-(8*τ^2))* |exp (ξ*τ)-eT n (ξ*τ)| ≤ A/n.factorial := fun n A hA => by
    refine (mul_le_mul_of_nonneg_left (eT_err n (ξ*τ)) (exp_pos _).le).trans ?_
    rw [show exp (-(8*τ^2))*(|ξ*τ|^n/n.factorial*exp |ξ*τ|) = exp (-(8*τ^2))*exp |ξ*τ| * |ξ*τ|^n/n.factorial by ring]
    exact div_le_div_of_nonneg_right hA (by positivity)
  have hW : 0 ≤ exp (-(8*τ^2))*exp |ξ*τ| := by positivity
  generalize exp (-(8*τ^2))*exp |ξ*τ| = W at *
  have hy := abs_nonneg (ξ*τ)
  have e : ∀ m : ℕ, (ξ*τ)^(2*m) = |ξ*τ|^(2*m) := fun m => by rw [pow_mul,pow_mul,sq_abs]
  rw [e] at g₈
  rw [e] at g₉
  rw [e] at g₀
  generalize |ξ*τ| = y at *
  norm_num [Nat.factorial] at g₈ g₉ g₀
  have a₁ : W*y^17 ≤ (W*y^16+W*y^18)/2 := by nlinarith [mul_nonneg hW (mul_nonneg (pow_nonneg hy 16) (sq_nonneg (y-1)))]
  have a₂ : W*y^19 ≤ (W*y^18+W*y^20)/2 := by nlinarith [mul_nonneg hW (mul_nonneg (pow_nonneg hy 18) (sq_nonneg (y-1)))]
  refine ⟨(key 17 _ (a₁.trans (div_le_div_of_nonneg_right (add_le_add g₈ g₉) (by norm_num)))).trans ?_,(key 18 _ g₉).trans ?_,
    (key 19 _ (a₂.trans (div_le_div_of_nonneg_right (add_le_add g₉ g₀) (by norm_num)))).trans ?_,(key 20 _ g₀).trans ?_⟩ <;> norm_num [Nat.factorial]
theorem exp28 : exp (-28.125:ℝ) ≤ 6.2e-13 := by
  have h := Real.exp_one_gt_d9
  have h₂ : (2.7182818283:ℝ)^28 ≤ exp 28 := by
    have := pow_le_pow_left₀ (by norm_num) h.le 28
    rwa [←Real.exp_nat_mul,show ((28:ℕ):ℝ)*1 = 28 by norm_num] at this
  have h₃ := Real.add_one_le_exp (0.125:ℝ)
  rw [exp_neg]
  refine inv_le_of_inv_le₀ (by norm_num) ?_
  rw [show (28.125:ℝ) = 28+0.125 by norm_num,exp_add]
  refine le_trans ?_ (mul_le_mul h₂ h₃ (by norm_num) (exp_pos _).le)
  norm_num
theorem rem_far {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) (h₁ : 1.875 ≤ |τ|) (h₂ : |τ| ≤ 2.521) : Rem (exp (-(8*τ^2))) ξ τ 7e-19 1.1e-19 1.5e-20 2.1e-21 := by
  have hx : |ξ*τ| ≤ 2.7253 := by rw [abs_mul]; exact (mul_le_mul hξ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hw : exp (-(8*τ^2)) ≤ 6.2e-13 := le_trans (exp_le_exp.mpr (by have := pow_le_pow_left₀ (by norm_num) h₁ 2; rw [sq_abs] at this; norm_num at this ⊢; linarith)) exp28
  have he : exp |ξ*τ| ≤ 15.3 := by
    refine (exp_le_exp.mpr hx).trans ?_
    have h := Real.exp_one_lt_d9
    have h₃ : exp (2.75:ℝ) = exp 1^2*exp (3/4) := by rw [←Real.exp_nat_mul,←exp_add]; norm_num
    have b := Real.exp_bound' (x:=0.2747) (by norm_num) (by norm_num) (n:=4) (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at b
    have h₄ : exp (2.7253:ℝ) = exp 1^3*(exp (0.2747))⁻¹ := by rw [←Real.exp_nat_mul,←exp_neg,←exp_add]; norm_num
    have h₅ : 1+0.2747+0.2747^2/2+0.2747^3/6 ≤ exp (0.2747:ℝ) := by
      have := Real.sum_le_exp_of_nonneg (x:=0.2747) (by norm_num) 4
      norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
    rw [h₄]
    have h₆ : exp 1^3 ≤ (2.7182818286:ℝ)^3 := pow_le_pow_left₀ (exp_pos _).le h.le 3
    refine (mul_le_mul h₆ (inv_anti₀ (by norm_num) h₅) (by positivity) (by norm_num)).trans (by norm_num)
  have key : ∀ (n : ℕ), exp (-(8*τ^2))* |exp (ξ*τ)-eT n (ξ*τ)| ≤ 6.2e-13*(2.7253^n/n.factorial*15.3) := fun n => by
    refine mul_le_mul hw ((eT_err n (ξ*τ)).trans ?_) (abs_nonneg _) (by norm_num)
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)) he (exp_pos _).le (by positivity)
  refine ⟨(key 17).trans ?_,(key 18).trans ?_,(key 19).trans ?_,(key 20).trans ?_⟩ <;> norm_num [Nat.factorial]
end PanD.R
end

/- Source module: RC -/
@[expose] public section

/-! Lane D, real part C: from one mesh point to a row. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

theorem abs_add4 (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
theorem w_mul {w a c r C : ℝ} (hw : 0 ≤ w) (h : w* |a| ≤ r) (hc : |c| ≤ C) : |w*(c*a)| ≤ C*r := by
  rw [abs_mul,abs_mul,abs_of_nonneg hw,show w*(|c| * |a|) = |c| *(w* |a|) by ring]
  exact mul_le_mul hc h (by positivity) ((abs_nonneg _).trans hc)
/-- the exact numbers for the full series -/
noncomputable def Xf (ξ t β β2 : ℝ) : ℝ := 128*((ξ/4-β)*(1+(ξ/4-β)*(t/2-ξ/8)))+(β2-β^2)*(64*t-16*ξ)
noncomputable def Xp (ξ β β2 : ℝ) : ℝ := 16*(ξ/4-β)^2+16*(β2-β^2)
theorem fj_rem {w ξ τ β β2 r₁ r₂ r₃ r₄ B B2 M : ℝ} (hw : 0 ≤ w) (hR : Rem w ξ τ r₁ r₂ r₃ r₄) (hξ : |ξ| ≤ 1.081) (hβ : |β| ≤ B) (hβ2 : |β2| ≤ B2) (hτ : |τ| ≤ M) :
    |w*fj (fun n => τ^n/n.factorial) β β2 ξ-w*exp (ξ*τ)*Xf ξ (4*τ) β β2| ≤ 1.27*r₁+(9.36*B+18.72*M)*r₂+(256*B2*M+34.6+138.4*B*M+17.3*B2)*r₃+128*B*r₄ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hR
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans hβ2
  have hM : 0 ≤ M := (abs_nonneg _).trans hτ
  have x₂ : |ξ| ^2 ≤ 1.17 := (pow_le_pow_left₀ (abs_nonneg _) hξ 2).trans (by norm_num)
  have x₃ : |ξ| ^3 ≤ 1.27 := (pow_le_pow_left₀ (abs_nonneg _) hξ 3).trans (by norm_num)
  have hx := abs_nonneg ξ
  rw [fj_eq]
  have e : w*(8*ξ^2*β*eT 18 (ξ*τ)+256*β2*τ*eT 19 (ξ*τ)+16*(2*ξ*eT 19 (ξ*τ)+ξ^2*τ*eT 18 (ξ*τ))
    -128*β*(eT 20 (ξ*τ)+ξ*τ*eT 19 (ξ*τ))-16*ξ*β2*eT 19 (ξ*τ)-ξ^3*eT 17 (ξ*τ))-w*exp (ξ*τ)*Xf ξ (4*τ) β β2 =
    w*(ξ^3*(exp (ξ*τ)-eT 17 (ξ*τ)))+w*(-(8*ξ^2*β+16*ξ^2*τ)*(exp (ξ*τ)-eT 18 (ξ*τ)))+
      w*(-(256*β2*τ+32*ξ-128*β*ξ*τ-16*ξ*β2)*(exp (ξ*τ)-eT 19 (ξ*τ)))+w*(128*β*(exp (ξ*τ)-eT 20 (ξ*τ))) := by unfold Xf; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add (w_mul hw h₁ ?_) (w_mul hw h₂ ?_)) (w_mul hw h₃ ?_)) (w_mul hw h₄ ?_))
  · rw [abs_pow]; exact x₃
  · rw [abs_neg]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (by norm_num : (0:ℝ) < 16)]
    have a := mul_le_mul x₂ hβ (abs_nonneg _) (by norm_num)
    have b := mul_le_mul x₂ hτ (abs_nonneg _) (by norm_num)
    linarith
  · rw [abs_neg]
    have a₁ : |256*β2*τ| ≤ 256*B2*M := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 256)]; gcongr
    have a₂ : |32*ξ| ≤ 34.6 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]; linarith
    have a₃ : |128*β*ξ*τ| ≤ 128*B*1.081*M := by rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128)]; gcongr
    have a₄ : |16*ξ*β2| ≤ 16*1.081*B2 := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
    have p₁ : 0 ≤ B*M := by positivity
    rw [abs_le] at *
    constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128)]; linarith
theorem pj_rem {w ξ τ β β2 r₁ r₂ r₃ r₄ B B2 : ℝ} (hw : 0 ≤ w) (hR : Rem w ξ τ r₁ r₂ r₃ r₄) (hξ : |ξ| ≤ 1.081) (hβ : |β| ≤ B) (hβ2 : |β2| ≤ B2) :
    |w*pj (fun n => τ^n/n.factorial) β β2 ξ-w*exp (ξ*τ)*Xp ξ β β2| ≤ 1.17*r₂+8.65*B*r₃+16*B2*r₄ := by
  obtain ⟨-,h₂,h₃,h₄⟩ := hR
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have x₂ : |ξ| ^2 ≤ 1.17 := (pow_le_pow_left₀ (abs_nonneg _) hξ 2).trans (by norm_num)
  rw [pj_eq]
  have e : w*(16*β2*eT 20 (ξ*τ)+ξ^2*eT 18 (ξ*τ)-8*ξ*β*eT 19 (ξ*τ))-w*exp (ξ*τ)*Xp ξ β β2 =
    w*(-(ξ^2)*(exp (ξ*τ)-eT 18 (ξ*τ)))+w*(8*ξ*β*(exp (ξ*τ)-eT 19 (ξ*τ)))+w*(-(16*β2)*(exp (ξ*τ)-eT 20 (ξ*τ))) := by unfold Xp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (w_mul hw h₂ ?_) (w_mul hw h₃ ?_))) (w_mul hw h₄ ?_))
  · rw [abs_neg,abs_pow]; exact x₂
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have := mul_le_mul hξ hβ (abs_nonneg _) (by norm_num); linarith
  · rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; linarith

/-- the data of one mesh point: distance from the centre, row of the table, receiver minus centre and its square -/
structure Jd (t : ℝ) (T : ℕ → ℝ) (β β2 : ℝ) : Prop where
  ht : |t| ≤ 10.084
  tab : ∀ n < 20, |T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)| ≤ 1.05e-23
  tab' : 7.5 ≤ |t| → ∀ n < 20, |T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)| ≤ 4e-28
  b : |β| ≤ 110
  b' : |t| ≤ 7.5 → |β| ≤ 21.1
  sq : |β2-β^2| ≤ 1.36e-15
variable {t β β2 ξ : ℝ} {T : ℕ → ℝ}
theorem Jd.b2 (h : Jd t T β β2) {B : ℝ} (hb : |β| ≤ B) : |β2| ≤ B^2+1 := by
  have a := abs_sub_abs_le_abs_sub β2 (β^2)
  have b : |β^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have := h.sq
  linarith [show (1.36e-15:ℝ) ≤ 1 by norm_num]
theorem Jd.force (h : Jd t T β β2) (hξ : |ξ| ≤ 1.081) : |fj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ t β β2| ≤ 1.3e-13 := by
  have hw := (exp_pos (-(8*(t/4)^2))).le
  have hτ : |t/4| = |t|/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have e : fj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ t β β2 = fj (fun n => T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)) β β2 ξ+
      (exp (-(8*(t/4)^2))*fj (fun n => (t/4)^n/n.factorial) β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ (4*(t/4)) β β2) := by
    rw [←fj_sub,show 4*(t/4) = t by ring]; ring
  rw [e]
  rcases le_total |t| 7.5 with ht | ht
  · have b₁ := h.b' ht
    have b₂ := h.b2 b₁
    have a₁ := fj_small (β:=β) (β2:=β2) h.tab (by norm_num) hξ
    have a₂ := fj_rem hw (rem_near (τ:=t/4) hξ) hξ b₁ b₂ (show |t/4| ≤ 1.875 by rw [hτ]; linarith)
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(5136* |β2|+2568* |β|+321)*1.05e-23 ≤ 88*(5136*(21.1^2+1)+2568*21.1+321)*(1.05e-23:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
  · have b₁ := h.b
    have b₂ := h.b2 b₁
    have a₁ := fj_small (β:=β) (β2:=β2) (h.tab' ht) (by norm_num) hξ
    have a₂ := fj_rem hw (rem_far (τ:=t/4) hξ (by rw [hτ]; linarith) (by rw [hτ]; linarith [h.ht])) hξ b₁ b₂ (show |t/4| ≤ 2.521 by rw [hτ]; linarith [h.ht])
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(5136* |β2|+2568* |β|+321)*4e-28 ≤ 88*(5136*(110^2+1)+2568*110+321)*(4e-28:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
theorem Jd.price (h : Jd t T β β2) (hξ : |ξ| ≤ 1.081) : |pj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2| ≤ 5e-16 := by
  have hw := (exp_pos (-(8*(t/4)^2))).le
  have hτ : |t/4| = |t|/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have e : pj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2 = pj (fun n => T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)) β β2 ξ+
      (exp (-(8*(t/4)^2))*pj (fun n => (t/4)^n/n.factorial) β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2) := by
    rw [←pj_sub]; ring
  rw [e]
  rcases le_total |t| 7.5 with ht | ht
  · have b₁ := h.b' ht
    have b₂ := h.b2 b₁
    have a₁ := pj_small (β:=β) (β2:=β2) h.tab (by norm_num) hξ
    have a₂ := pj_rem hw (rem_near (τ:=t/4) hξ) hξ b₁ b₂
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(16* |β2|+8* |β|+1)*1.05e-23 ≤ 88*(16*(21.1^2+1)+8*21.1+1)*(1.05e-23:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
  · have b₁ := h.b
    have b₂ := h.b2 b₁
    have a₁ := pj_small (β:=β) (β2:=β2) (h.tab' ht) (by norm_num) hξ
    have a₂ := pj_rem hw (rem_far (τ:=t/4) hξ (by rw [hτ]; linarith) (by rw [hτ]; linarith [h.ht])) hξ b₁ b₂
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(16* |β2|+8* |β|+1)*4e-28 ≤ 88*(16*(110^2+1)+8*110+1)*(4e-28:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)

/-! ### The closed form -/
noncomputable def φF (t s β : ℝ) : ℝ := exp (-((t-s)^2/2))*((s-β)*(1+(s-β)*(t-s)/2))
noncomputable def φP (t s β : ℝ) : ℝ := exp (-((t-s)^2/2))*(s-β)^2
theorem bell_mul (t s : ℝ) : exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))) = exp (-((t-s)^2/2)) := by
  rw [←exp_add,←exp_add]; congr 1; ring
theorem bell_1 (d : ℝ) : |d| *exp (-(d^2/2)) ≤ 1 := by
  have h := Real.add_one_le_exp (d^2/2)
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  nlinarith [sq_nonneg (|d|-1),sq_abs d]
theorem bell_2 (d : ℝ) : d^2*exp (-(d^2/2)) ≤ 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (x:=d^2/2) (by positivity)
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  nlinarith [sq_nonneg (d^2/2-1)]
theorem bell_3 (d : ℝ) : exp (-(d^2/2)) ≤ 1.6488*exp (-|d|) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_half (exp_pos _).le)
  rw [←exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (|d|-1),sq_abs d])
theorem bell_le (d : ℝ) : exp (-(d^2/2)) ≤ 1 := exp_le_one_iff.mpr (by have := sq_nonneg d; linarith)
theorem Jd.forceS (h : Jd t T β β2) {s : ℝ} (hs : |s| ≤ 0.2702) : |exp (-(s^2/2))*fj T β β2 (4*s)-128*φF t s β| ≤ 2.2e-13 := by
  have hξ : |4*s| ≤ 1.081 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have a := h.force hξ
  have e : exp (-(s^2/2))*fj T β β2 (4*s)-128*φF t s β = exp (-(s^2/2))*(fj T β β2 (4*s)-exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xf (4*s) t β β2)+
      exp (-((t-s)^2/2))*((β2-β^2)*(64*(t-s))) := by
    rw [mul_sub,show exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xf (4*s) t β β2) = exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4)))*Xf (4*s) t β β2 by ring,bell_mul]
    unfold φF Xf; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=1.3e-13) (d:=64*1.36e-15) ?_ ?_).trans (by norm_num))
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (bell_le s) a (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ) < 64),
      show exp (-((t-s)^2/2))*(|β2-β^2| *(64* |t-s|)) = 64* |β2-β^2| *(|t-s| *exp (-((t-s)^2/2))) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h.sq (by norm_num)) (bell_1 _) (by positivity) (by norm_num)).trans_eq (mul_one _)
theorem Jd.priceS (h : Jd t T β β2) {s : ℝ} (hs : |s| ≤ 0.2702) : |exp (-(s^2/2))*pj T β β2 (4*s)-16*φP t s β| ≤ 5e-16+16*1.36e-15*1.6488*exp (-|t-s|) := by
  have hξ : |4*s| ≤ 1.081 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have a := h.price hξ
  have e : exp (-(s^2/2))*pj T β β2 (4*s)-16*φP t s β = exp (-(s^2/2))*(pj T β β2 (4*s)-exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xp (4*s) β β2)+
      exp (-((t-s)^2/2))*(16*(β2-β^2)) := by
    rw [mul_sub,show exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xp (4*s) β β2) = exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4)))*Xp (4*s) β β2 by ring,bell_mul]
    unfold φP Xp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (bell_le s) a (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ) < 16)]
    refine (mul_le_mul (bell_3 _) (mul_le_mul_of_nonneg_left h.sq (by norm_num)) (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-! ### Change of the point -/
theorem lip_of {f f' : ℝ → ℝ} {K a b : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |x| ≤ 0.28 → |f' x| ≤ K) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |f a-f b| ≤ K* |a-b| := by
  have := (convex_Icc (-0.28:ℝ) 0.28).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=f') (C:=K) (x:=b) (y:=a) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x (abs_le.mpr hx)) (abs_le.mp h₂) (abs_le.mp h₁)
  simpa [Real.norm_eq_abs] using this
theorem φP_lip {a b : ℝ} (hβ : |β| ≤ 110) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |φP t a β-φP t b β| ≤ 1.3e4* |a-b| := by
  refine lip_of (f:=fun s => φP t s β) (f':=fun s => exp (-((t-s)^2/2))*(t-s)*(s-β)^2+exp (-((t-s)^2/2))*(2*(s-β))) (fun x => ?_) (fun x hx => ?_) h₁ h₂
  · have d₁ : HasDerivAt (fun s => -((t-s)^2/2)) (t-x) x := by
      have := ((((hasDerivAt_id x).const_sub t).pow 2).div_const 2).neg
      refine this.congr_deriv ?_; simp; ring
    have d₂ : HasDerivAt (fun s => (s-β)^2) (2*(x-β)) x := by
      have := ((hasDerivAt_id x).sub_const β).pow 2
      refine this.congr_deriv ?_; simp
    exact d₁.exp.mul d₂
  · (try dsimp only)
    have hx' : |x-β| ≤ 110.28 := (abs_sub _ _).trans (by linarith)
    have b₁ := bell_1 (t-x)
    have b₂ := bell_le (t-x)
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_pow,abs_two]
    have c₁ := mul_le_mul b₁ q (by positivity) (by norm_num)
    have c₂ := mul_le_mul b₂ hx' (abs_nonneg _) (by norm_num)
    norm_num at c₁ c₂ ⊢; linarith
theorem φF_lip {a b : ℝ} (hβ : |β| ≤ 110) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |φF t a β-φF t b β| ≤ 1.3e4* |a-b| := by
  refine lip_of (f:=fun s => φF t s β) (f':=fun s => exp (-((t-s)^2/2))*(t-s)*((s-β)*(1+(s-β)*(t-s)/2))+exp (-((t-s)^2/2))*(1+(s-β)*(t-s)-(s-β)^2/2)) (fun x => ?_) (fun x hx => ?_) h₁ h₂
  · have d₁ : HasDerivAt (fun s => -((t-s)^2/2)) (t-x) x := by
      have := ((((hasDerivAt_id x).const_sub t).pow 2).div_const 2).neg
      refine this.congr_deriv ?_; simp; ring
    have d₂ : HasDerivAt (fun s => (s-β)*(1+(s-β)*(t-s)/2)) (1+(x-β)*(t-x)-(x-β)^2/2) x := by
      have k₁ := (hasDerivAt_id x).sub_const β
      have k₂ := (hasDerivAt_id x).const_sub t
      have := k₁.mul (((k₁.mul k₂).div_const 2).const_add 1)
      refine this.congr_deriv ?_; simp; ring
    exact d₁.exp.mul d₂
  · (try dsimp only)
    have hx' : |x-β| ≤ 110.28 := (abs_sub _ _).trans (by linarith)
    have b₁ := bell_1 (t-x)
    have b₂ := bell_le (t-x)
    have b₃ := bell_2 (t-x)
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    have e₀ := exp_pos (-((t-x)^2/2))
    generalize exp (-((t-x)^2/2)) = E at *
    generalize t-x = d at *
    generalize x-β = y at *
    have e : E*d*(y*(1+y*d/2))+E*(1+y*d-y^2/2) = 2*(y*(E*d))+y^2/2*(d^2*E)+E-y^2/2*E := by ring
    have c₁ : |y*(E*d)| ≤ 110.28*1 := by rw [abs_mul,abs_mul,abs_of_pos e₀,mul_comm E]; exact mul_le_mul hx' b₁ (by positivity) (by norm_num)
    rw [sq_abs] at q
    have c₂ : 0 ≤ y^2/2*(d^2*E) := by positivity
    have c₃ : y^2/2*(d^2*E) ≤ 110.28^2/2*1 := mul_le_mul (by linarith) b₃ (by positivity) (by norm_num)
    have c₄ : 0 ≤ y^2/2*E := by positivity
    have c₅ : y^2/2*E ≤ 110.28^2/2*1 := mul_le_mul (by linarith) b₂ (by positivity) (by norm_num)
    rw [e]
    rw [abs_le] at c₁ ⊢
    norm_num at c₁ c₃ c₅ ⊢
    constructor <;> linarith [c₁.1,c₁.2]

/-! ### Change of the receiver -/
theorem φF_ex {o γ : ℝ} (hγ : |γ-t| ≤ 12) : |φF t o β-φF t o γ| ≤ exp (-((t-o)^2/2))* |β-γ| *(1+ |t-o| *(|t-o|+12)+ |β-γ| * |t-o|/2) := by
  have e : φF t o β-φF t o γ = exp (-((t-o)^2/2))*((γ-β)*(1+(t-o)*(-(t-o)-(γ-t))+(γ-β)*(t-o)/2)) := by unfold φF; ring
  rw [e,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm γ β,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (exp_pos _).le
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_of_eq abs_one) ?_)) ?_)
  · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_neg]; linarith
  · rw [abs_div,abs_mul,abs_two,abs_sub_comm γ β]
theorem φP_ex {o γ : ℝ} (hγ : |γ-t| ≤ 12) : |φP t o β-φP t o γ| ≤ exp (-((t-o)^2/2))* |β-γ| *(24+2* |t-o|+ |β-γ|) := by
  have e : φP t o β-φP t o γ = exp (-((t-o)^2/2))*((γ-β)*(-2*(t-o)-2*(γ-t)+(γ-β))) := by unfold φP; ring
  rw [e,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm γ β,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (exp_pos _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm γ β]
  refine add_le_add_left ((abs_sub _ _).trans ?_) _
  rw [abs_mul,abs_mul,abs_neg,abs_two]; linarith
end PanD.R
end

/- Source module: RD -/
@[expose] public section

/-! Lane D, real part D: the sums over the window and outside. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

noncomputable def uf : ℝ := 1/√(2*π)
theorem uf_pos : 0 < uf := by unfold uf; positivity
theorem uf_le : uf ≤ 0.4 := by
  unfold uf
  rw [div_le_iff₀ (by positivity)]
  have h : (2.5:ℝ) ≤ √(2*π) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  linarith
theorem uf_ge : 0.39 ≤ uf := by
  unfold uf
  rw [le_div_iff₀ (by positivity)]
  have h : √(2*π) ≤ 2.55 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_lt_d2]⟩
  linarith
theorem exp_low (n : ℕ) : (1/2.7182818286:ℝ)^n ≤ exp (-(n:ℝ)) := by
  rw [one_div,inv_pow,exp_neg]
  refine inv_anti₀ (exp_pos _) ?_
  have := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le n
  rwa [←Real.exp_nat_mul,mul_one] at this
theorem exp_high (n : ℕ) : exp (-(n:ℝ)) ≤ (1/2.7182818283:ℝ)^n := by
  rw [one_div,inv_pow,exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  rwa [←Real.exp_nat_mul,mul_one] at this

variable {t β β2 γ o s κ : ℝ}
/-- receiver error at a point -/
def Nr (t o β γ κ : ℝ) : Prop := uf*exp (-((t-o)^2/2))* |β-γ| ≤ 1.6e-15*exp (-|t-o|)+κ
theorem nr_abs (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) {n : ℕ} (hd : (t-o)^2/2 ≤ n) {A : ℝ} (hA : 3.6e-15 ≤ A*(0.39*(1/2.7182818286)^n)) : |β-γ| ≤ A := by
  unfold Nr at h
  have h₁ : exp (-|t-o|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h₂ : 0.39*(1/2.7182818286:ℝ)^n ≤ uf*exp (-((t-o)^2/2)) := mul_le_mul uf_ge ((exp_low n).trans (exp_le_exp.mpr (by linarith))) (by positivity) uf_pos.le
  have h₃ := abs_nonneg (β-γ)
  have h₄ : (0:ℝ) < 0.39*(1/2.7182818286:ℝ)^n := by positivity
  generalize uf*exp (-((t-o)^2/2)) = W at *
  generalize 0.39*(1/2.7182818286:ℝ)^n = V at *
  by_contra hc
  push_neg at hc
  have : A*V < |β-γ| *W := by
    have h₅ := mul_le_mul_of_nonneg_left h₂ h₃
    have h₆ := mul_lt_mul_of_pos_right hc h₄
    linarith
  linarith [hκ.2]
theorem nr_close (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 6) : |β-γ| ≤ 1e-6 :=
  nr_abs hκ h (n:=18) (by have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; push_cast; linarith) (by norm_num)
theorem nr_beta (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (ho : |o| ≤ 0.2701) (hγ : |γ-t| ≤ 12) (ht : |t| ≤ 7.5) : |β| ≤ 21.1 := by
  have hd : |t-o| ≤ 7.8 := (abs_sub _ _).trans (by linarith)
  have := nr_abs hκ h (n:=31) (A:=0.5) (by have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; push_cast; linarith) (by norm_num)
  rw [show β = (β-γ)+(γ-t)+t by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add this hγ)) ht).trans (by norm_num))

/-- the exchange of the receiver at one point, for any polynomial factor -/
theorem ex_gen {Y P0 P1 P2 Q0 Q1 q1 : ℝ} (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2)
    (hq0 : 0 ≤ Q0) (hq1 : 0 ≤ q1)
    (hY : Y ≤ exp (-((t-o)^2/2))* |β-γ| *(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|))) (hQ : Q1 = 110*q1)
    (hM : P0+P1*10.4+P2*10.4^2+110*(Q0+q1*10.4) ≤ 810) (hs : 1e-6*(Q0+q1*6) ≤ 1e-5) :
    uf*Y ≤ 1.6e-15*(exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*Q0+Q1* |t-o|)) else 0)+810*κ := by
  unfold Nr at h
  have hd0 := abs_nonneg (t-o)
  have hΔ := abs_nonneg (β-γ)
  have he := exp_pos (-|t-o|)
  have h₁ : uf*Y ≤ (1.6e-15*exp (-|t-o|)+κ)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) := by
    refine (mul_le_mul_of_nonneg_left hY uf_pos.le).trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity)))
  have hK : κ*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 810*κ := by
    rw [mul_comm 810]; refine mul_le_mul_of_nonneg_left (le_trans ?_ hM) hκ.1
    gcongr
  refine h₁.trans ?_
  rw [add_mul]
  refine add_le_add ?_ hK
  split_ifs with hc
  · have : |β-γ| *(Q0+q1* |t-o|) ≤ 110*Q0+Q1* |t-o| := by
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_of_eq (by rw [hQ]; ring))
    have h3 : 1.6e-15*exp (-|t-o|)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 1.6e-15*exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2+(110*Q0+Q1* |t-o|)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans (le_of_eq (by ring))
  · push_neg at hc
    have h4 := nr_close hκ h hc
    have : |β-γ| *(Q0+q1* |t-o|) ≤ 1e-5 := le_trans (mul_le_mul h4 (by gcongr) (by positivity) (by norm_num)) hs
    have h3 : 1.6e-15*exp (-|t-o|)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 1.6e-15*exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans (le_of_eq (by ring))
theorem exF (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (hγ : |γ-t| ≤ 12) :
    uf* |φF t o β-φF t o γ| ≤ 1.6e-15*(exp (-|t-o|)*(1+1e-5+12* |t-o|+1* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*0+55* |t-o|)) else 0)+810*κ :=
  ex_gen (q1:=1/2) hκ h hd hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((φF_ex hγ).trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num)
theorem exP (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (hγ : |γ-t| ≤ 12) :
    uf* |φP t o β-φP t o γ| ≤ 1.6e-15*(exp (-|t-o|)*(24+1e-5+2* |t-o|+0* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*1+0* |t-o|)) else 0)+810*κ :=
  ex_gen (q1:=0) hκ h hd hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((φP_ex hγ).trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num)

/-! ### Sums over the window -/
abbrev Win : Finset ℤ := Icc (-1361:ℤ) 1361
theorem win_card : ((Win.card:ℕ):ℝ) = 2723 := by
  have : Win.card = 2723 := by rw [Int.card_Icc]; rfl
  rw [this]; norm_num
theorem win_t {j : ℤ} (hj : j ∈ Win) : |(j:ℝ)/135| ≤ 10.084 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have a : (-1361:ℝ) ≤ j := by exact_mod_cast h₁
  have b : (j:ℝ) ≤ 1361 := by exact_mod_cast h₂
  rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith
theorem exp6 : exp (-6:ℝ) ≤ 0.00248 := by
  have := exp_high 6; push_cast at this; exact this.trans (by norm_num)
theorem sum_window {f : ℤ → ℝ} {o c P0 P1 P2 Q0 Q1 : ℝ} (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2) (hq0 : 0 ≤ Q0) (hq1 : 0 ≤ Q1)
    (h : ∀ j ∈ Win, |f j| ≤ 1/135*(c+(1.6e-15*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2))+
      (if 6 < |(j:ℝ)/135-o| then 1.6e-15*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0)))) :
    |∑ j ∈ Win, f j| ≤ 2723/135*c+1.6e-15*(2.032*(P0+P1+2*P2)+0.00248*(2.032*(Q0+Q1*7))) := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have a := exp_sum Win o h0 h1 h2
  have b := exp_tail (Win.filter fun j : ℤ => 6 < |(j:ℝ)/135-o|) o (D:=6) (by norm_num) hq0 hq1 (fun j hj => (mem_filter.mp hj).2.le)
  have b' : exp (-6:ℝ)*(2.032*(Q0+Q1*(6+1))) ≤ 0.00248*(2.032*(Q0+Q1*7)) := by
    rw [show (6:ℝ)+1 = 7 by norm_num]; exact mul_le_mul_of_nonneg_right exp6 (by positivity)
  rw [sum_filter] at b
  have e : ∑ j ∈ Win, 1/135*(c+(1.6e-15*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2))+
      (if 6 < |(j:ℝ)/135-o| then 1.6e-15*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0))) =
      2723/135*c+1.6e-15*(∑ j ∈ Win, 1/135*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2)))+
        1.6e-15*(∑ j ∈ Win, if 6 < |(j:ℝ)/135-o| then 1/135*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0) := by
    have k : (2723/135*c:ℝ) = ∑ _j ∈ Win, 1/135*c := by rw [sum_const,nsmul_eq_mul,win_card]; ring
    rw [k,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e]
  linarith

/-- the data of a row -/
structure Rw (T : ℤ → ℕ → ℝ) (β β2 γ : ℤ → ℝ) : Prop where
  pt : ∀ j ∈ Win, Jd ((j:ℝ)/135) (T j) (β j) (β2 j)
  cl : ∀ j ∈ Win, |γ j-(j:ℝ)/135| ≤ 12
  df : ∀ j ∈ Win, |β j-γ j| ≤ 110
variable {T : ℤ → ℕ → ℝ} {b b2 g : ℤ → ℝ}
theorem win_d {j : ℤ} (hj : j ∈ Win) (ho : |o| ≤ 0.2701) : |(j:ℝ)/135-o| ≤ 10.4 := (abs_sub _ _).trans (by linarith [win_t hj])
/-- **force** -/
theorem Rw.force (h : Rw T b b2 g) (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (ho : |o| ≤ 0.2701) (hs : |s-o| ≤ 1/2^66) (hn : ∀ j ∈ Win, Nr ((j:ℝ)/135) o (b j) (g j) κ) :
    |exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (T j) (b j) (b2 j) (4*s))-∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) o (g j))| ≤ 8e-14+2e4*κ := by
  have hs' : |s| ≤ 0.2702 := by
    have := abs_sub_abs_le_abs_sub s o; have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine (sum_window (o:=o) (c:=0.4*(2.2e-13/128+1.3e4*(1/2^66))+810*κ) (P0:=1+1e-5) (P1:=12) (P2:=1) (Q0:=110*0) (Q1:=55) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun j hj => ?_).trans ?_
  · have a₁ := (h.pt j hj).forceS hs'
    have a₂ := φF_lip (t:=(j:ℝ)/135) (h.pt j hj).b (show |s| ≤ 0.28 by linarith) (show |o| ≤ 0.28 by linarith)
    have a₃ := exF hκ (hn j hj) (win_d hj ho) (h.df j hj) (h.cl j hj)
    have a₄ : 1.3e4* |s-o| ≤ 1.3e4*(1/2^66) := by linarith
    have e : exp (-(s^2/2))*(uf/(128*135)*fj (T j) (b j) (b2 j) (4*s))-1/135*(uf*φF ((j:ℝ)/135) o (g j)) =
      1/135*(uf*((exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)-128*φF ((j:ℝ)/135) s (b j))/128+(φF ((j:ℝ)/135) s (b j)-φF ((j:ℝ)/135) o (b j)))+
        uf*(φF ((j:ℝ)/135) o (b j)-φF ((j:ℝ)/135) o (g j))) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul uf,abs_mul uf,abs_of_pos uf_pos]
    have a₅ : |(exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)-128*φF ((j:ℝ)/135) s (b j))/128+(φF ((j:ℝ)/135) s (b j)-φF ((j:ℝ)/135) o (b j))| ≤ 2.2e-13/128+1.3e4*(1/2^66) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (a₂.trans a₄))
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 128)]; exact div_le_div_of_nonneg_right a₁ (by norm_num)
    have a₆ := mul_le_mul uf_le a₅ (abs_nonneg _) (by norm_num)
    linarith
  · norm_num; linarith [hκ.1]
/-- **price** -/
theorem Rw.price (h : Rw T b b2 g) (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (ho : |o| ≤ 0.2701) (hs : |s-o| ≤ 1/2^66) (hn : ∀ j ∈ Win, Nr ((j:ℝ)/135) o (b j) (g j) κ) :
    |exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (T j) (b j) (b2 j) (4*s))-∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) o (g j))| ≤ 9e-14+2e4*κ := by
  have hs' : |s| ≤ 0.2702 := by
    have := abs_sub_abs_le_abs_sub s o; have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine (sum_window (o:=o) (c:=0.4*(5e-16/16+1.3e4*(1/2^66))+810*κ) (P0:=24+1e-5+0.562) (P1:=2) (P2:=0) (Q0:=110*1) (Q1:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun j hj => ?_).trans ?_
  · have a₁ := (h.pt j hj).priceS hs'
    have a₂ := φP_lip (t:=(j:ℝ)/135) (h.pt j hj).b (show |s| ≤ 0.28 by linarith) (show |o| ≤ 0.28 by linarith)
    have a₃ := exP hκ (hn j hj) (win_d hj ho) (h.df j hj) (h.cl j hj)
    have a₄ : 1.3e4* |s-o| ≤ 1.3e4*(1/2^66) := by linarith
    have a₇ : exp (-|(j:ℝ)/135-s|) ≤ 1.0002*exp (-|(j:ℝ)/135-o|) := by
      have k₁ : exp (0.0001:ℝ) ≤ 1.0002 := by
        have := Real.exp_bound' (x:=0.0001) (by norm_num) (by norm_num) (n:=1) (by norm_num)
        norm_num at this ⊢; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₁ (exp_pos _).le)
      rw [←exp_add]; refine exp_le_exp.mpr ?_
      have := abs_sub_abs_le_abs_sub ((j:ℝ)/135-o) ((j:ℝ)/135-s)
      rw [show (j:ℝ)/135-o-((j:ℝ)/135-s) = s-o by ring] at this
      have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
    have e : exp (-(s^2/2))*(uf/(16*135)*pj (T j) (b j) (b2 j) (4*s))-1/135*(uf*φP ((j:ℝ)/135) o (g j)) =
      1/135*(uf*((exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16+(φP ((j:ℝ)/135) s (b j)-φP ((j:ℝ)/135) o (b j)))+
        uf*(φP ((j:ℝ)/135) o (b j)-φP ((j:ℝ)/135) o (g j))) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul uf,abs_mul uf,abs_of_pos uf_pos]
    have hE := exp_pos (-|(j:ℝ)/135-o|)
    have a₅ : |(exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16+(φP ((j:ℝ)/135) s (b j)-φP ((j:ℝ)/135) o (b j))| ≤
        5e-16/16+1.3e4*(1/2^66)+1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|) := by
      refine (abs_add_le _ _).trans ?_
      have k : |(exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16| ≤ 5e-16/16+1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|) := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16),div_le_iff₀ (by norm_num)]
        refine a₁.trans ?_
        have := mul_le_mul_of_nonneg_left a₇ (show (0:ℝ) ≤ 16*1.36e-15*1.6488 by norm_num)
        linarith
      linarith [a₂.trans a₄]
    have a₆ := mul_le_mul uf_le a₅ (abs_nonneg _) (by norm_num)
    have a₈ : (0.4:ℝ)*(1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|)) ≤ 1.6e-15*(0.562*exp (-|(j:ℝ)/135-o|)) := by
      have : (0.4:ℝ)*(1.36e-15*1.6488*1.0002) ≤ 1.6e-15*0.562 := by norm_num
      have := mul_le_mul_of_nonneg_right this hE.le
      linarith
    linarith
  · norm_num; linarith [hκ.1]

/-! ### Size of the polynomials -/
theorem φ_size (h : |t| ≤ 7.5 → |β| ≤ 21.1) (hb : |β| ≤ 110) (ht : |t| ≤ 10.084) (hs : |s| ≤ 0.2702) : |φF t s β| ≤ 260 ∧ |φP t s β| ≤ 460 := by
  have he := exp_pos (-((t-s)^2/2))
  have key : ∀ X : ℝ, |s-β| ≤ X → exp (-((t-s)^2/2))*(X+X^2* |t-s|/2) ≤ 260 → exp (-((t-s)^2/2))*X^2 ≤ 460 → |φF t s β| ≤ 260 ∧ |φP t s β| ≤ 460 := by
    intro X hX h₁ h₂
    have q := pow_le_pow_left₀ (abs_nonneg _) hX 2
    have hX0 := (abs_nonneg _).trans hX
    constructor
    · unfold φF; rw [abs_mul,abs_of_pos he]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ he.le) h₁
      rw [show (s-β)*(1+(s-β)*(t-s)/2) = (s-β)+(s-β)^2*(t-s)/2 by ring]
      refine (abs_add_le _ _).trans (add_le_add hX ?_)
      rw [abs_div,abs_mul,abs_pow,abs_two]; gcongr
    · unfold φP; rw [abs_mul,abs_of_pos he,abs_pow]
      exact le_trans (mul_le_mul_of_nonneg_left q he.le) h₂
  have b₁ := bell_1 (t-s)
  have b₂ := bell_le (t-s)
  rcases le_total |t| 7.5 with ht' | ht'
  · refine key 21.4 ((abs_sub _ _).trans (by linarith [h ht'])) ?_ ?_
    · have : exp (-((t-s)^2/2))*(21.4+21.4^2* |t-s|/2) = 21.4*exp (-((t-s)^2/2))+21.4^2/2*(|t-s| *exp (-((t-s)^2/2))) := by ring
      rw [this]; linarith
    · linarith
  · have hd : 7.2 ≤ |t-s| := by have := abs_sub_abs_le_abs_sub t s; linarith
    have hd' : |t-s| ≤ 10.4 := (abs_sub _ _).trans (by linarith)
    have e₁ : exp (-((t-s)^2/2)) ≤ 1e-10 := by
      have q := pow_le_pow_left₀ (by norm_num) hd 2
      rw [sq_abs] at q
      have := exp_high 25
      refine (exp_le_exp.mpr (?_ : -((t-s)^2/2) ≤ -((25:ℕ):ℝ))).trans (this.trans (by norm_num))
      push_cast; linarith
    refine key 110.4 ((abs_sub _ _).trans (by linarith)) ?_ ?_
    · refine (mul_le_mul e₁ (show 110.4+110.4^2* |t-s|/2 ≤ 110.4+110.4^2*10.4/2 by gcongr) (by positivity) (by norm_num)).trans (by norm_num)
    · refine (mul_le_mul_of_nonneg_right e₁ (by positivity)).trans (by norm_num)
theorem un_exp (s : ℝ) (hs : |s| ≤ 0.2702) {A B : ℝ} (hA : |exp (-(s^2/2))*A| ≤ B) : |A| ≤ 1.04*B := by
  have h₁ : A = exp (s^2/2)*(exp (-(s^2/2))*A) := by rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
  have h₂ : exp (s^2/2) ≤ 1.04 := by
    have q := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at q
    refine (exp_le_exp.mpr (show s^2/2 ≤ 0.0366 by linarith)).trans ?_
    have := Real.exp_bound' (x:=0.0366) (by norm_num) (by norm_num) (n:=2) (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
  rw [h₁,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul h₂ hA (abs_nonneg _) (by norm_num)
theorem Rw.sizeF (h : Rw T b b2 g) (hs : |s| ≤ 0.2702) : |uf/(128*135)*∑ j ∈ Win, fj (T j) (b j) (b2 j) (4*s)| ≤ 2^14 := by
  have k : ∀ j ∈ Win, |fj (T j) (b j) (b2 j) (4*s)| ≤ 1.04*(128*260+1) := fun j hj => un_exp s hs (by
    have a := (h.pt j hj).forceS hs
    have c := (φ_size (h.pt j hj).b' (h.pt j hj).b (h.pt j hj).ht hs).1
    have := abs_sub_abs_le_abs_sub (exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)) (128*φF ((j:ℝ)/135) s (b j))
    rw [abs_mul 128,abs_of_pos (by norm_num : (0:ℝ) < 128)] at this
    linarith [show (2.2e-13:ℝ) ≤ 1 by norm_num])
  have l := (abs_sum_le_sum_abs _ _).trans (sum_le_sum k)
  rw [sum_const,nsmul_eq_mul,win_card] at l
  rw [abs_mul,abs_of_pos (div_pos uf_pos (by norm_num))]
  refine (mul_le_mul (div_le_div_of_nonneg_right uf_le (by norm_num)) l (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem Rw.sizeP (h : Rw T b b2 g) (hs : |s| ≤ 0.2702) : |uf/(16*135)*∑ j ∈ Win, pj (T j) (b j) (b2 j) (4*s)| ≤ 2^14 := by
  have k : ∀ j ∈ Win, |pj (T j) (b j) (b2 j) (4*s)| ≤ 1.04*(16*460+1) := fun j hj => un_exp s hs (by
    have a := (h.pt j hj).priceS hs
    have c := (φ_size (h.pt j hj).b' (h.pt j hj).b (h.pt j hj).ht hs).2
    have := abs_sub_abs_le_abs_sub (exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)) (16*φP ((j:ℝ)/135) s (b j))
    rw [abs_mul 16,abs_of_pos (by norm_num : (0:ℝ) < 16)] at this
    have c' : exp (-|(j:ℝ)/135-s|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have : 5e-16+16*1.36e-15*1.6488*exp (-|(j:ℝ)/135-s|) ≤ 1 := by
      refine (add_le_add_right (mul_le_mul_of_nonneg_left c' (by norm_num)) _).trans (by norm_num)
    linarith)
  have l := (abs_sum_le_sum_abs _ _).trans (sum_le_sum k)
  rw [sum_const,nsmul_eq_mul,win_card] at l
  rw [abs_mul,abs_of_pos (div_pos uf_pos (by norm_num))]
  refine (mul_le_mul (div_le_div_of_nonneg_right uf_le (by norm_num)) l (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-! ### Outside the window -/
theorem outside {S : Finset ℤ} (hS : ∀ j ∈ S, j ∉ Win) (ho : |o| ≤ 0.2701) (hg : ∀ j ∈ S, |g j| ≤ 90.5) :
    |∑ j ∈ S, 1/135*(uf*φF ((j:ℝ)/135) o (g j))| ≤ 1e-15 ∧ |∑ j ∈ S, 1/135*(uf*φP ((j:ℝ)/135) o (g j))| ≤ 1e-15 := by
  have hd : ∀ j ∈ S, 9.8 ≤ |(j:ℝ)/135-o| := fun j hj => by
    have h₁ := hS j hj
    have h₂ : 1362 ≤ |(j:ℝ)| := by
      rw [mem_Icc,not_and_or] at h₁
      have : 1362 ≤ |j| := by rcases h₁ with h₁ | h₁ <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
      rw [←Int.cast_abs]; exact_mod_cast this
    have h₃ := abs_sub_abs_le_abs_sub ((j:ℝ)/135) o
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 135)] at h₃
    have : (10.08:ℝ) ≤ |(j:ℝ)|/135 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have he : ∀ j ∈ S, exp (-(((j:ℝ)/135-o)^2/2)) ≤ exp (-38)*exp (-|(j:ℝ)/135-o|) := fun j hj => by
    rw [←exp_add]; refine exp_le_exp.mpr ?_
    have := hd j hj
    nlinarith [sq_abs ((j:ℝ)/135-o)]
  have hx : ∀ j ∈ S, |o-g j| ≤ 91 := fun j hj => (abs_sub _ _).trans (by linarith [hg j hj])
  have tl := exp_tail S o (D:=9.8) (P0:=8281) (P1:=4141) (by norm_num) (by norm_num) (by norm_num) hd
  have hE : exp (-38:ℝ)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1)))) ≤ 2.5e-15 := by
    have h₁ := exp_high 47
    rw [←mul_assoc,←exp_add]
    refine (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by norm_num : (-38:ℝ)+ -9.8 ≤ -((47:ℕ):ℝ))).trans h₁) (by norm_num)).trans (by norm_num)
  have fin : ∀ f : ℤ → ℝ, (∀ j ∈ S, |f j| ≤ exp (-(((j:ℝ)/135-o)^2/2))*(8281+4141* |(j:ℝ)/135-o|)) → |∑ j ∈ S, 1/135*(uf*f j)| ≤ 1e-15 := fun f hf => by
    have l : ∑ j ∈ S, |1/135*(uf*f j)| ≤ ∑ j ∈ S, 0.4*exp (-38)*(1/135*(exp (-|(j:ℝ)/135-o|)*(8281+4141* |(j:ℝ)/135-o|))) := sum_le_sum fun j hj => ?_
    refine (abs_sum_le_sum_abs _ _).trans (l.trans ?_)
    swap
    · rw [abs_mul,abs_mul,abs_of_pos uf_pos,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
      have a := (hf j hj).trans (mul_le_mul_of_nonneg_right (he j hj) (by positivity))
      have := mul_le_mul uf_le a (abs_nonneg _) (by norm_num)
      linarith
    · rw [←mul_sum]
      have := mul_le_mul_of_nonneg_left tl (show (0:ℝ) ≤ 0.4*exp (-38) by positivity)
      refine this.trans ?_
      have : (0.4:ℝ)*exp (-38)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1)))) = 0.4*(exp (-38)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1))))) := by ring
      rw [this]; linarith
  constructor
  · refine fin _ fun j hj => ?_
    unfold φF; rw [abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have hx' := hx j hj
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [show (o-g j)*(1+(o-g j)*((j:ℝ)/135-o)/2) = (o-g j)+(o-g j)^2*((j:ℝ)/135-o)/2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_pow,abs_two]
    have := mul_le_mul_of_nonneg_right q (abs_nonneg ((j:ℝ)/135-o))
    have h0 := abs_nonneg ((j:ℝ)/135-o)
    linarith
  · refine fin _ fun j hj => ?_
    unfold φP; rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have q := pow_le_pow_left₀ (abs_nonneg _) (hx j hj) 2
    have h0 := abs_nonneg ((j:ℝ)/135-o)
    linarith
end PanD.R
end
