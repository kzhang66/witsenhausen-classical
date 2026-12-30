/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.B4_M







public import WitsBenchmark.B3






/- Source module: B5 -/
@[expose] public section

/-! Lane B, part 5: the error of one cell in closed form, and its size against the mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Finset Real
open Wits.Gaussian (unitFactor)
open Wits.Gaussian.V13.Flow (gauss)

/-! ### The closed form -/
def c9 : ℝ := 65536/2^61
def c1 : ℝ := 4.3445e-19
def T1 (D : ℝ) : ℝ := c1*((D+12.69)*(0.21875*(D+2.2858)))*exp (D/4)*exp (-(D^2/2))
def T9 (D : ℝ) : ℝ := c9*(D+12)*((D/4)^9/362880)*exp (D/16)*exp (-(D^2/2))
def T8 (D : ℝ) : ℝ := c9/4*((D/4)^8/40320)*exp (D/12)*exp (-(D^2/2))
def Tt (τ S D : ℝ) : ℝ := 8.001*τ*(D+12.3)*((D/4)^20/2432902008176640000)*exp (S*D)*exp (-(D^2/2))
def Tb (Λ D : ℝ) : ℝ := 8.002*Λ*3e-28*(D+12.25)
def To (S D : ℝ) : ℝ := 8.001*(D+12.3)*exp (S*D)*exp (-(D^2/2))

theorem exp_low {y : ℝ} (_ : 0 ≤ y) : 1+y ≤ exp y := by linarith [Real.add_one_le_exp y]
theorem exp_quad {y : ℝ} (hy : 0 ≤ y) : 1+y+y^2/2 ≤ exp y := Real.quadratic_le_exp_of_nonneg hy
/-- the part with the orders up to 8 -/
theorem Pm_low {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (n : ℕ) : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k+a) ≤ (7*x+a)*exp x := by
  have h₁ := Real.sum_le_exp_of_nonneg hx n
  have h₂ := Real.sum_le_exp_of_nonneg hx (n+1)
  have e : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k+a) = 7*x*∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ)+a*∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ) := by
    have e₁ : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k) = 7*x*∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ) := by
      rw [sum_range_succ',mul_sum]
      simp only [Nat.cast_zero,mul_zero,add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hk : ((k+1).factorial:ℝ) = (k+1)*(k.factorial:ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
      have h₀ : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h₃ : ((k:ℝ)+1) ≠ 0 := by positivity
      rw [hk]; push_cast; field_simp; (try ring)
    rw [←e₁,mul_sum,←sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 7*x by positivity)
  have := mul_le_mul_of_nonneg_left h₂ ha
  linarith
theorem Pm_zero {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3) : Pm x 0 ≤ 1/2^80*((7*x+4)*exp x)+1/2^61*(x^9/362880*exp (x/4)) := by
  have h₁ := Pm_low (a:=4) hx (by norm_num) 8
  have h₂ : x^9/362880*(1+x/4+x^2/32) ≤ x^9/362880*exp (x/4) := mul_le_mul_of_nonneg_left ((by ring : 1+x/4+x^2/32 = 1+x/4+(x/4)^2/2).le.trans (exp_quad (by positivity))) (by positivity)
  have h₃ : ∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) ≤ x^9/362880*(1+x/4+x^2/32) := by
    have e : ∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) = x^9/362880*(1+2*x/10+3*x^2/110+4*x^3/1320+5*x^4/17160+6*x^5/240240+7*x^6/3603600+8*x^7/57657600+
        9*x^8/980179200+10*x^9/17643225600+11*x^10/335221286400) := by
      simp only [sum_range_succ,sum_range_zero,Nat.factorial]; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p : ∀ k : ℕ, x^(k+1) ≤ x*3^k := fun k => by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k) hx
    have p₁ := p 1; have p₂ := p 2; have p₃ := p 3; have p₄ := p 4; have p₅ := p 5; have p₆ := p 6; have p₇ := p 7; have p₈ := p 8; have p₉ := p 9
    have p₀ := sq_nonneg x
    norm_num at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉
    linarith
  have e : Pm x 0 = 1/2^80*∑ n ∈ Finset.range 9, x^n/n.factorial*(7*n+4)+1/2^61*∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) := by
    rw [Pm,show 20 = 9+11 from rfl,sum_range_add,mul_sum,mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun n hn => ?_) (sum_congr rfl fun n _ => ?_)
    · rw [momErr,if_pos (by have := Finset.mem_range.mp hn; omega)]; push_cast; ring
    · rw [momErr,if_neg (by omega),add_comm 9 n]; push_cast; ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left (h₃.trans h₂) (by positivity))
theorem Pm_one {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3) : Pm x 1 ≤ 1/2^80*((7*x+11)*exp x)+1/2^61*(x^8/40320*exp (x/3)) := by
  have h₁ := Pm_low (a:=11) hx (by norm_num) 7
  have h₂ : x^8/40320*(1+x/3+x^2/18) ≤ x^8/40320*exp (x/3) := mul_le_mul_of_nonneg_left ((by ring : 1+x/3+x^2/18 = 1+x/3+(x/3)^2/2).le.trans (exp_quad (by positivity))) (by positivity)
  have h₃ : ∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) ≤ x^8/40320*(1+x/3+x^2/18) := by
    have e : ∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) = x^8/40320*(1+2*x/9+3*x^2/90+4*x^3/990+5*x^4/11880+6*x^5/154440+7*x^6/2162160+8*x^7/32432400+
        9*x^8/518918400+10*x^9/8821612800+11*x^10/158789030400+12*x^11/3016991577600) := by
      simp only [sum_range_succ,sum_range_zero,Nat.factorial]; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p : ∀ k : ℕ, x^(k+1) ≤ x*3^k := fun k => by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k) hx
    have p₁ := p 1; have p₂ := p 2; have p₃ := p 3; have p₄ := p 4; have p₅ := p 5; have p₆ := p 6; have p₇ := p 7; have p₈ := p 8; have p₉ := p 9; have p₁₀ := p 10
    have p₀ := sq_nonneg x
    norm_num at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀
    linarith
  have e : Pm x 1 = 1/2^80*∑ n ∈ Finset.range 8, x^n/n.factorial*(7*n+11)+1/2^61*∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) := by
    rw [Pm,show 20 = 8+12 from rfl,sum_range_add,mul_sum,mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun n hn => ?_) (sum_congr rfl fun n _ => ?_)
    · rw [momErr,if_pos (by have := Finset.mem_range.mp hn; omega)]; push_cast; ring
    · rw [momErr,if_neg (by omega),add_comm 8 n]; push_cast; ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left (h₃.trans h₂) (by positivity))

/-- both sums of a kept cell together -/
theorem kept_bd {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x Λ τ : ℝ} (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (hS : 0 ≤ S) (hS' : S ≤ 0.2701) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x)
    (hx' : |L| ≤ 12) {d a : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hxs : x = s*|x|)
    (hd : ∑ n ∈ Finset.range 20, |d n-exp (-(L^2/2))*|x|^n/n.factorial| ≤ 1e-23*exp (-(L^2/2)+|x|)+3e-28) (ha : ∀ n ≤ 20, |mom K m o n-a n| ≤ momErr n)
    (hΛ : ∀ n ≤ 20, (4*S)^n ≤ Λ) (h₀ : mom K m o 0 ≤ 8.001/2^16) (h₂₀ : mom K m o 20 ≤ τ*mom K m o 0) (hΛ' : Λ ≤ 4.7) (hτ : 0 ≤ τ) :
    2^16*((|L|+12)*|∑ n ∈ Finset.range 20, s^n*d n*a (n+0)-wex K m o L 0|+|∑ n ∈ Finset.range 20, s^n*d n*a (n+1)-wex K m o L 1|/4) ≤
      T1 |L|+T9 |L|+T8 |L|+Tt τ S |L|+Tb Λ |L| := by
  have e₀ := cell_error (q:=0) hK hm ho hx hs hxs hd ha hΛ (by norm_num)
  have e₁ := cell_error (q:=1) hK hm ho hx hs hxs hd ha hΛ le_rfl
  have hD : |x| = |L|/4 := by rw [hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; ring
  set D := |L| with hDd
  have hD₀ : 0 ≤ D := abs_nonneg _
  have hL : L^2 = D^2 := (sq_abs L).symm
  have p₀ := Pm_zero (abs_nonneg x) (by rw [hD]; linarith)
  have p₁ := Pm_one (abs_nonneg x) (by rw [hD]; linarith)
  have hΛ₁ : 1 ≤ Λ := by simpa using hΛ 0 (by norm_num)
  rw [hD,hL] at e₀ e₁
  rw [hD] at p₀ p₁
  set g := exp (-(D^2/2)) with hg
  have hg₀ : 0 < g := exp_pos _
  set a₀ := mom K m o 0
  have ha₀ : 0 ≤ a₀ := mom_even hK hm (by decide)
  set b := mom K m o 20
  have eθ : exp (-(D^2/2)+D/4) = g*exp (D/4) := by rw [exp_add]
  rw [eθ] at e₀ e₁
  set θ := 1e-23*(g*exp (D/4))+3e-28 with hθ
  have hθ₀ : 0 ≤ θ := by positivity
  set R := (D/4)^20/(Nat.factorial 20:ℝ)*exp (4*S*(D/4)) with hR
  have hR₀ : 0 ≤ R := by positivity
  have hb : 0 ≤ b := mom_even hK hm (by decide)
  have k₁ : (D+12)*(g*Pm (D/4) 0+θ*(Λ*a₀+1/2^57)+g*R*(4*S)^0*b)+(g*Pm (D/4) 1+θ*(Λ*a₀+1/2^57)+g*R*(4*S)^1*b)/4 ≤
      g*((D+12)*Pm (D/4) 0+Pm (D/4) 1/4)+θ*(Λ*a₀+1/2^57)*(D+12.25)+g*R*b*(D+12.3) := by
    have : g*R*b*S ≤ g*R*b*0.2701 := mul_le_mul_of_nonneg_left hS' (by positivity)
    have : 0 ≤ g*R*b := by positivity
    rw [pow_zero,pow_one]; linarith
  have k₂ := add_le_add (mul_le_mul_of_nonneg_left e₀ (by positivity : 0 ≤ D+12)) (div_le_div_of_nonneg_right e₁ (by norm_num : (0:ℝ) ≤ 4))
  have k₃ : 2^16*(Λ*a₀+1/2^57) ≤ 8.002*Λ := by
    have : Λ*a₀ ≤ Λ*(8.001/2^16) := mul_le_mul_of_nonneg_left h₀ (by linarith)
    have : 2^16*(Λ*(8.001/2^16)+1/2^57) = 8.001*Λ+2^16/2^57 := by ring
    have : (2:ℝ)^16/2^57 ≤ 0.001 := by norm_num
    linarith
  have k₄ : 2^16*b ≤ 8.001*τ := by
    have : τ*a₀ ≤ τ*(8.001/2^16) := mul_le_mul_of_nonneg_left h₀ hτ
    have : 2^16*(τ*(8.001/2^16)) = 8.001*τ := by ring
    linarith
  have k₅ : θ*(2^16*(Λ*a₀+1/2^57))*(D+12.25) ≤ θ*(8.002*Λ)*(D+12.25) := by gcongr
  have k₆ : g*R*(2^16*b)*(D+12.3) ≤ g*R*(8.001*τ)*(D+12.3) := by gcongr
  have k₇ : g*((D+12)*Pm (D/4) 0+Pm (D/4) 1/4) ≤ g*((D+12)*(1/2^80*((7*(D/4)+4)*exp (D/4))+1/2^61*((D/4)^9/362880*exp (D/4/4)))+
      (1/2^80*((7*(D/4)+11)*exp (D/4))+1/2^61*((D/4)^8/40320*exp (D/4/3)))/4) := by gcongr
  have eR : R = (D/4)^20/2432902008176640000*exp (S*D) := by
    have e₂₀ : ((Nat.factorial 20:ℕ):ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
    rw [hR,e₂₀,show 4*S*(D/4) = S*D by ring]
  have k₈ : 2^16*(g*((D+12)*(1/2^80*((7*(D/4)+4)*exp (D/4)))+(1/2^80*((7*(D/4)+11)*exp (D/4)))/4))+8.002*Λ*1e-23*(g*exp (D/4)*(D+12.25)) ≤ T1 D := by
    have q : 0 ≤ g*exp (D/4) := by positivity
    have a₁ : 2^16*(1/2^80*((D+12)*(7*(D/4)+4)+(7*(D/4)+11)/4))+8.002*Λ*1e-23*(D+12.25) ≤ c1*((D+12.69)*(0.21875*(D+2.2858))) := by
      have b₁ : 8.002*Λ*1e-23*(D+12.25) ≤ 8.002*4.7*1e-23*(D+12.25) := by gcongr
      have b₂ : 0 ≤ D*D := mul_nonneg hD₀ hD₀
      unfold c1; norm_num at b₁ ⊢; nlinarith
    calc _ = (2^16*(1/2^80*((D+12)*(7*(D/4)+4)+(7*(D/4)+11)/4))+8.002*Λ*1e-23*(D+12.25))*(g*exp (D/4)) := by ring
      _ ≤ c1*((D+12.69)*(0.21875*(D+2.2858)))*(g*exp (D/4)) := mul_le_mul_of_nonneg_right a₁ q
      _ = T1 D := by unfold T1; ring
  refine (mul_le_mul_of_nonneg_left (k₂.trans k₁) (by positivity)).trans ?_
  have e₂ : D/4/4 = D/16 := by ring
  have e₃ : D/4/3 = D/12 := by ring
  rw [e₂,e₃] at k₇
  have f₂ : T9 D+T8 D = 2^16*(g*((D+12)*(1/2^61*((D/4)^9/362880*exp (D/16)))+(1/2^61*((D/4)^8/40320*exp (D/12)))/4)) := by unfold T9 T8 c9; ring
  have f₃ : Tt τ S D = g*R*(8.001*τ)*(D+12.3) := by rw [eR]; unfold Tt; ring
  have f₄ : θ*(8.002*Λ)*(D+12.25) = 8.002*Λ*1e-23*(g*exp (D/4)*(D+12.25))+Tb Λ D := by rw [hθ]; unfold Tb; ring
  linarith

/-! ### Majorants -/
theorem lin_exp {a h D : ℝ} (ha : 0 < a+h) : D+h ≤ (a+h)*exp ((D-a)/(a+h)) := by
  have := Real.add_one_le_exp ((D-a)/(a+h))
  have e : (a+h)*((D-a)/(a+h)+1) = D+h := by field_simp; (try ring)
  rw [←e]; exact mul_le_mul_of_nonneg_left this ha.le
theorem pow_exp {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (n : ℕ) : (D/4)^n ≤ (a/4)^n*exp (n*(D/a-1)) := by
  have h := Real.add_one_le_exp (D/a-1)
  rw [sub_add_cancel] at h
  have h₁ := pow_le_pow_left₀ (by positivity) h n
  rw [←exp_nat_mul] at h₁
  have e : (D/4)^n = (a/4)^n*(D/a)^n := by rw [←mul_pow]; congr 1; field_simp; (try ring)
  rw [e]; exact mul_le_mul_of_nonneg_left h₁ (by positivity)

def X1 (a D : ℝ) : ℝ := (D-a)/(a+12.69)+(D-a)/(a+2.2858)+D/4-D^2/2
def X9 (a D : ℝ) : ℝ := (D-a)/(a+12)+9*(D/a-1)+D/16-D^2/2
def X8 (a D : ℝ) : ℝ := 8*(D/a-1)+D/12-D^2/2
def Xt (a S D : ℝ) : ℝ := (D-a)/(a+12.3)+20*(D/a-1)+S*D-D^2/2
def Xo (S D : ℝ) : ℝ := (D-12)/24.3+S*D-D^2/2
theorem T1_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T1 D ≤ c1*((a+12.69)*(0.21875*(a+2.2858)))*exp (X1 a D) := by
  have e : exp (X1 a D) = exp ((D-a)/(a+12.69))*exp ((D-a)/(a+2.2858))*exp (D/4)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12.69) (D:=D) (by linarith)
  have h' := lin_exp (a:=a) (h:=2.2858) (D:=D) (by linarith)
  have hc : 0 ≤ c1 := by unfold c1; norm_num
  rw [T1,e]
  calc c1*((D+12.69)*(0.21875*(D+2.2858)))*exp (D/4)*exp (-(D^2/2)) = (D+12.69)*(D+2.2858)*(c1*0.21875*exp (D/4)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by linarith) (by positivity)) (by positivity)
    _ = _ := by ring
theorem T9_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T9 D ≤ c9*(a+12)*((a/4)^9/362880)*exp (X9 a D) := by
  have e : exp (X9 a D) = exp ((D-a)/(a+12))*exp ((9:ℕ)*(D/a-1))*exp (D/16)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12) (D:=D) (by linarith)
  have h' := pow_exp ha hD 9
  have hc : 0 ≤ c9 := by unfold c9; positivity
  rw [T9,e]
  calc c9*(D+12)*((D/4)^9/362880)*exp (D/16)*exp (-(D^2/2)) = (D+12)*(D/4)^9*(c9/362880*exp (D/16)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
theorem T8_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T8 D ≤ c9/4*((a/4)^8/40320)*exp (X8 a D) := by
  have e : exp (X8 a D) = exp ((8:ℕ)*(D/a-1))*exp (D/12)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add]; congr 1
  have h' := pow_exp ha hD 8
  have hc : 0 ≤ c9 := by unfold c9; positivity
  rw [T8,e]
  calc c9/4*((D/4)^8/40320)*exp (D/12)*exp (-(D^2/2)) = (D/4)^8*(c9/4/40320*exp (D/12)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by ring
theorem Tt_le {a D τ S : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hτ : 0 ≤ τ) : Tt τ S D ≤ 8.001*τ*(a+12.3)*((a/4)^20/2432902008176640000)*exp (Xt a S D) := by
  have e : exp (Xt a S D) = exp ((D-a)/(a+12.3))*exp ((20:ℕ)*(D/a-1))*exp (S*D)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12.3) (D:=D) (by linarith)
  have h' := pow_exp ha hD 20
  rw [Tt,e]
  calc 8.001*τ*(D+12.3)*((D/4)^20/2432902008176640000)*exp (S*D)*exp (-(D^2/2)) = (D+12.3)*(D/4)^20*(8.001*τ/2432902008176640000*exp (S*D)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
theorem To_le {D S : ℝ} : To S D ≤ 8.001*24.3*exp (Xo S D) := by
  have e : exp (Xo S D) = exp ((D-12)/(12+12.3))*exp (S*D)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add]; congr 1; unfold Xo; ring
  have h := lin_exp (a:=12) (h:=12.3) (D:=D) (by norm_num)
  rw [To,e]
  calc 8.001*(D+12.3)*exp (S*D)*exp (-(D^2/2)) = (D+12.3)*(8.001*exp (S*D)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-! ### Against the mass -/
theorem exp_32 (n : ℕ) : exp ((n:ℝ)/32) ≤ 1.0317435^n := by
  have h : exp (1/32) ≤ 1.0317435 := by
    refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (32:ℕ) ≠ 0)).mp ?_
    rw [←exp_nat_mul]
    refine le_trans (le_of_eq (by norm_num)) (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [show (n:ℝ)/32 = n*(1/32) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h n
theorem exp_neg_m (m : ℕ) : exp (-(m:ℝ)) ≤ 0.36788^m := by
  have h : exp (-1) ≤ 0.36788 := by
    rw [exp_neg]; exact (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le).trans (by norm_num)
  rw [show -(m:ℝ) = m*(-1) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h m
theorem fin {w β M T C E W F c : ℝ} (n m : ℕ) (hw₀ : 0 ≤ w) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hT : T ≤ C*exp E) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M)
    (h : W+E+F ≤ n/32-m) (hc : 2.13343*C*(1.0317435^n*0.36788^m) ≤ c) : w*(β*T) ≤ c*M := by
  have hM₀ : 0 ≤ M := le_trans (by positivity) hM
  have e : exp W*exp E ≤ (1.0317435^n*0.36788^m)*exp (-F) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (exp_32 n) (exp_neg_m m) (exp_pos _).le (by positivity)) (exp_pos _).le)
    rw [←exp_add,←exp_add,←exp_add]; exact exp_le_exp.mpr (by linarith)
  calc w*(β*T) ≤ w*(β*(C*exp E)) := by gcongr
    _ ≤ 0.39895*exp W*(β*(C*exp E)) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 0.39895*C*β*(exp W*exp E) := by ring
    _ ≤ 0.39895*C*β*((1.0317435^n*0.36788^m)*exp (-F)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = 0.39895/0.187*C*(1.0317435^n*0.36788^m)*(0.187*(β*exp (-F))) := by ring
    _ ≤ 0.39895/0.187*C*(1.0317435^n*0.36788^m)*M := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ 2.13343*C*(1.0317435^n*0.36788^m)*M := by gcongr; norm_num
    _ ≤ c*M := mul_le_mul_of_nonneg_right hc hM₀
/-- the weight of a signal at distance `d` -/
theorem weight_le {t : ℝ} : gauss t*exp |t| ≤ 0.39895*exp (0.5-(|t|-1)^2/2) := by
  have e : gauss t*exp |t| = unitFactor*exp (0.5-(|t|-1)^2/2) := by
    rw [gauss,mul_assoc,←exp_add]; congr 2; rw [←sq_abs t]; ring
  rw [e]; exact mul_le_mul_of_nonneg_right uf_le (exp_pos _).le
theorem num_c1 : 0 ≤ c1 := by unfold c1; norm_num
theorem num_c9 : 0 ≤ c9 := by unfold c9; positivity
end PanPlan
end
end

/- Source module: B6 -/
@[expose] public section

/-! Lane B, part 6: numerical certificates, one theorem for each term of the error and each position of the cell (generated). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real
theorem qE1 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T1 D) ≤ 3.306e-16*M := by
  have key : 0.5-(d-1)^2/2+X1 5.7 D+(D^2/2+0.2001*D) ≤ (77:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X1 5.7 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (77:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X1 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7741),sq_nonneg (D-5.7941),sq_nonneg (d-2.0840),sq_nonneg (d-2.1040)]
  have hc : (2.13343:ℝ)*(c1*((5.7+12.69)*(0.21875*(5.7+2.2858))))*(1.0317435^77*0.36788^0) ≤ 3.306e-16 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((5.7+12.69)*(0.21875*(5.7+2.2858)))) := by unfold c1; norm_num
  rcases key with h | h
  · exact fin 77 0 hw₀ hC hβ (T1_le (a:=5.7) (by norm_num) hD) hw ho h hc
  · exact fin 77 0 hw₀ hC hβ (T1_le (a:=5.7) (by norm_num) hD) hw hv h hc
theorem qE9 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T9 D) ≤ 2.812e-16*M := by
  have key : 0.5-(d-1)^2/2+X9 5.6 D+(D^2/2+0.2001*D) ≤ (49:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X9 5.6 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (49:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X9 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7782),sq_nonneg (D-5.7982),sq_nonneg (d-2.0799),sq_nonneg (d-2.0999)]
  have hc : (2.13343:ℝ)*(c9*(5.6+12)*((5.6/4)^9/362880))*(1.0317435^49*0.36788^0) ≤ 2.812e-16 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(5.6+12)*((5.6/4)^9/362880)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 49 0 hw₀ hC hβ (T9_le (a:=5.6) (by norm_num) hD) hw ho h hc
  · exact fin 49 0 hw₀ hC hβ (T9_le (a:=5.6) (by norm_num) hD) hw hv h hc
theorem qE8 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T8 D) ≤ 2.780e-17*M := by
  have key : 0.5-(d-1)^2/2+X8 5.7 D+(D^2/2+0.2001*D) ≤ (47:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X8 5.7 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (47:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X8 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7109),sq_nonneg (D-5.7309),sq_nonneg (d-2.1471),sq_nonneg (d-2.1671)]
  have hc : (2.13343:ℝ)*(c9/4*((5.7/4)^8/40320))*(1.0317435^47*0.36788^0) ≤ 2.780e-17 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((5.7/4)^8/40320)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 47 0 hw₀ hC hβ (T8_le (a:=5.7) (by norm_num) hD) hw ho h hc
  · exact fin 47 0 hw₀ hC hβ (T8_le (a:=5.7) (by norm_num) hD) hw hv h hc
theorem qEt {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*Tt (1.001/4096) 0.2001 D) ≤ 4.443e-16*M := by
  have key : 0.5-(d-1)^2/2+Xt 6.2 0.2001 D+(D^2/2+0.2001*D) ≤ (25:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+Xt 6.2 0.2001 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (25:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-6.2461),sq_nonneg (D-6.2661),sq_nonneg (d-3.0317),sq_nonneg (d-3.0517)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/4096)*(6.2+12.3)*((6.2/4)^20/2432902008176640000))*(1.0317435^25*0.36788^0) ≤ 4.443e-16 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/4096)*(6.2+12.3)*((6.2/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 25 0 hw₀ hC hβ (Tt_le (a:=6.2) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 25 0 hw₀ hC hβ (Tt_le (a:=6.2) (by norm_num) hD (by norm_num)) hw hv h hc
theorem qI1 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T1 D) ≤ 2.795e-16*M := by
  have key : 0.5-(d-1)^2/2+X1 4.5 D+(D^2/2+0.2701*D) ≤ (79:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X1 4.5 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (79:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X1 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.4111),sq_nonneg (D-4.4311),sq_nonneg (d-1.8173),sq_nonneg (d-1.8373)]
  have hc : (2.13343:ℝ)*(c1*((4.5+12.69)*(0.21875*(4.5+2.2858))))*(1.0317435^79*0.36788^0) ≤ 2.795e-16 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((4.5+12.69)*(0.21875*(4.5+2.2858)))) := by unfold c1; norm_num
  rcases key with h | h
  · exact fin 79 0 hw₀ hC hβ (T1_le (a:=4.5) (by norm_num) hD) hw ho h hc
  · exact fin 79 0 hw₀ hC hβ (T1_le (a:=4.5) (by norm_num) hD) hw hv h hc
theorem qI9 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T9 D) ≤ 4.066e-17*M := by
  have key : 0.5-(d-1)^2/2+X9 4.8 D+(D^2/2+0.2701*D) ≤ (33:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X9 4.8 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (33:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X9 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.7580),sq_nonneg (D-4.7780),sq_nonneg (d-2.2502),sq_nonneg (d-2.2702)]
  have hc : (2.13343:ℝ)*(c9*(4.8+12)*((4.8/4)^9/362880))*(1.0317435^33*0.36788^0) ≤ 4.066e-17 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(4.8+12)*((4.8/4)^9/362880)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 33 0 hw₀ hC hβ (T9_le (a:=4.8) (by norm_num) hD) hw ho h hc
  · exact fin 33 0 hw₀ hC hβ (T9_le (a:=4.8) (by norm_num) hD) hw hv h hc
theorem qI8 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T8 D) ≤ 5.160e-18*M := by
  have key : 0.5-(d-1)^2/2+X8 4.6 D+(D^2/2+0.2701*D) ≤ (48:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X8 4.6 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (48:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X8 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.5863),sq_nonneg (D-4.6063),sq_nonneg (d-2.1519),sq_nonneg (d-2.1719)]
  have hc : (2.13343:ℝ)*(c9/4*((4.6/4)^8/40320))*(1.0317435^48*0.36788^0) ≤ 5.160e-18 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((4.6/4)^8/40320)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 48 0 hw₀ hC hβ (T8_le (a:=4.6) (by norm_num) hD) hw ho h hc
  · exact fin 48 0 hw₀ hC hβ (T8_le (a:=4.6) (by norm_num) hD) hw hv h hc
theorem qIt {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*Tt (1.001/4096) 0.2001 D) ≤ 1.488e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.7 0.2001 D+(D^2/2+0.2001*D) ≤ (3:ℕ)/32-(1:ℕ) ∨ 0.5-(d-1)^2/2+Xt 5.7 0.2001 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (3:ℕ)/32-(1:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.9845),sq_nonneg (D-6.0045),sq_nonneg (d-3.7281),sq_nonneg (d-3.7481)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/4096)*(5.7+12.3)*((5.7/4)^20/2432902008176640000))*(1.0317435^3*0.36788^1) ≤ 1.488e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/4096)*(5.7+12.3)*((5.7/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 3 1 hw₀ hC hβ (Tt_le (a:=5.7) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 3 1 hw₀ hC hβ (Tt_le (a:=5.7) (by norm_num) hD (by norm_num)) hw hv h hc
theorem qet {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+0))) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 1.283e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(D^2/2+0.2701*D) ≤ (17:ℕ)/32-(6:ℕ) ∨ 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(ρ^2/2+0.2701*ρ+0) ≤ (17:ℕ)/32-(6:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.5182),sq_nonneg (D-5.5382),sq_nonneg (d-5.1542),sq_nonneg (d-5.1742)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000))*(1.0317435^17*0.36788^6) ≤ 1.283e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw hv h hc
theorem own1 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T1 D) ≤ 4.595e-17*M := by
  have key : 0.5-(d-1)^2/2+X1 2.1 D+(D^2/2+0.2701*D) ≤ (40:ℕ)/32-(0:ℕ) := by
    unfold X1; push_cast; ring_nf
    linarith [sq_nonneg (d-1.8057),sq_nonneg (d-1.8257)]
  have hc : (2.13343:ℝ)*(c1*((2.1+12.69)*(0.21875*(2.1+2.2858))))*(1.0317435^40*0.36788^0) ≤ 4.595e-17 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((2.1+12.69)*(0.21875*(2.1+2.2858)))) := by unfold c1; norm_num
  exact fin 40 0 hw₀ hC hβ (T1_le (a:=2.1) (by norm_num) hD) hw ho key hc
theorem own9 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T9 D) ≤ 4.041e-19*M := by
  have key : 0.5-(d-1)^2/2+X9 3.9 D+(D^2/2+0.2701*D) ≤ (11:ℕ)/32-(2:ℕ) := by
    unfold X9; push_cast; ring_nf
    linarith [sq_nonneg (d-3.6932),sq_nonneg (d-3.7132)]
  have hc : (2.13343:ℝ)*(c9*(3.9+12)*((3.9/4)^9/362880))*(1.0317435^11*0.36788^2) ≤ 4.041e-19 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(3.9+12)*((3.9/4)^9/362880)) := by unfold c9; norm_num
  exact fin 11 2 hw₀ hC hβ (T9_le (a:=3.9) (by norm_num) hD) hw ho key hc
theorem own8 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T8 D) ≤ 6.513e-20*M := by
  have key : 0.5-(d-1)^2/2+X8 3.8 D+(D^2/2+0.2701*D) ≤ (21:ℕ)/32-(2:ℕ) := by
    unfold X8; push_cast; ring_nf
    linarith [sq_nonneg (d-3.4487),sq_nonneg (d-3.4687)]
  have hc : (2.13343:ℝ)*(c9/4*((3.8/4)^8/40320))*(1.0317435^21*0.36788^2) ≤ 6.513e-20 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((3.8/4)^8/40320)) := by unfold c9; norm_num
  exact fin 21 2 hw₀ hC hβ (T8_le (a:=3.8) (by norm_num) hD) hw ho key hc
theorem ownt {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 1.283e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(D^2/2+0.2701*D) ≤ (17:ℕ)/32-(6:ℕ) := by
    unfold Xt; push_cast; ring_nf
    linarith [sq_nonneg (d-5.2227),sq_nonneg (d-5.2427)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000))*(1.0317435^17*0.36788^6) ≤ 1.283e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000)) := by norm_num
  exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw ho key hc
theorem far1 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T1 D) ≤ 7.076e-22*M := by
  have key : 0.5+X1 6.1 D+F ≤ (9:ℕ)/32-(11:ℕ) := by
    unfold X1; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c1*((6.1+12.69)*(0.21875*(6.1+2.2858))))*(1.0317435^9*0.36788^11) ≤ 7.076e-22 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((6.1+12.69)*(0.21875*(6.1+2.2858)))) := by unfold c1; norm_num
  exact fin 9 11 hw₀ hC hβ (T1_le (a:=6.1) (by norm_num) hD) hw ho key hc
theorem far9 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T9 D) ≤ 1.519e-21*M := by
  have key : 0.5+X9 6.4 D+F ≤ (5:ℕ)/32-(12:ℕ) := by
    unfold X9; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c9*(6.4+12)*((6.4/4)^9/362880))*(1.0317435^5*0.36788^12) ≤ 1.519e-21 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(6.4+12)*((6.4/4)^9/362880)) := by unfold c9; norm_num
  exact fin 5 12 hw₀ hC hβ (T9_le (a:=6.4) (by norm_num) hD) hw ho key hc
theorem far8 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T8 D) ≤ 1.305e-22*M := by
  have key : 0.5+X8 6.7 D+F ≤ (29:ℕ)/32-(13:ℕ) := by
    unfold X8; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c9/4*((6.7/4)^8/40320))*(1.0317435^29*0.36788^13) ≤ 1.305e-22 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((6.7/4)^8/40320)) := by unfold c9; norm_num
  exact fin 29 13 hw₀ hC hβ (T8_le (a:=6.7) (by norm_num) hD) hw ho key hc
theorem fart {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 2.341e-18*M := by
  have key : 0.5+Xt 6.9 0.2701 D+F ≤ (7:ℕ)/32-(12:ℕ) := by
    unfold Xt; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(6.9+12.3)*((6.9/4)^20/2432902008176640000))*(1.0317435^7*0.36788^12) ≤ 2.341e-18 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(6.9+12.3)*((6.9/4)^20/2432902008176640000)) := by norm_num
  exact fin 7 12 hw₀ hC hβ (Tt_le (a:=6.9) (by norm_num) hD (by norm_num)) hw ho key hc
end PanPlan
end
end

/- Source module: B7 -/
@[expose] public section

/-! Lane B, part 7: the budget of a cell according to its position. `w` is the weight of a signal at distance `d`, `β` the scale of the cell, `D` its distance,
`ρ` the distance of the nearest centre, `Δ` the distance of the neighbour, `M` the mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real

def Kk (τ S Λ D : ℝ) : ℝ := T1 D+T9 D+T8 D+Tt τ S D+Tb Λ D
theorem Kk_mono {τ τ' S S' Λ Λ' D : ℝ} (hD : 0 ≤ D) (h₀ : 0 ≤ τ) (h₁ : τ ≤ τ') (h₂ : S ≤ S') (h₃ : Λ ≤ Λ') : Kk τ S Λ D ≤ Kk τ' S' Λ' D := by
  have hτ : 0 ≤ τ' := h₀.trans h₁
  have : S*D ≤ S'*D := mul_le_mul_of_nonneg_right h₂ hD
  unfold Kk Tt Tb; gcongr

variable {w β M D ρ d Δ F : ℝ}
theorem w_half (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) : w ≤ 0.39895*exp 0.5 :=
  hw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [sq_nonneg (d-1)])) (by norm_num))
theorem w_rho {R : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : ρ ≤ R) (h₃ : 1.3 ≤ R) : 0.5-(d-1)^2/2+(ρ^2/2+0.2701*ρ) ≤ 1.5402*R-0.3065 := by
  rcases le_total 1.2701 ρ with h | h
  · have : (ρ-1.2701)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · nlinarith [sq_nonneg (d-1)]
theorem Tb_fin {W Λ c R : ℝ} (n : ℕ) (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hD : D ≤ R) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M)
    (h : W+F ≤ n/32) (hc : 2.13343*(8.002*Λ*3e-28*(R+12.25))*(1.0317435^n*0.36788^0) ≤ c) : w*(β*Tb Λ D) ≤ c*M := by
  refine fin n 0 hw₀ (by positivity) hβ (E:=0) (T:=Tb Λ D) ?_ hw hM (by push_cast; linarith) hc
  rw [exp_zero,mul_one]; unfold Tb; gcongr
theorem add5 {a b c e f M : ℝ} {x₁ x₂ x₃ x₄ x₅ y : ℝ} (h₁ : w*(β*a) ≤ x₁*M) (h₂ : w*(β*b) ≤ x₂*M) (h₃ : w*(β*c) ≤ x₃*M) (h₄ : w*(β*e) ≤ x₄*M) (h₅ : w*(β*f) ≤ x₅*M)
    (hM : 0 ≤ M) (h : x₁+x₂+x₃+x₄+x₅ ≤ y) : w*(β*(a+b+c+e+f)) ≤ y*M := by
  have := mul_le_mul_of_nonneg_right h hM
  linarith
theorem weaker {F' : ℝ} (hβ : 0 ≤ β) (hM : 0.187*(β*exp (-F)) ≤ M) (h : F ≤ F') : 0.187*(β*exp (-F')) ≤ M :=
  le_trans (by have := exp_le_exp.mpr (neg_le_neg h); gcongr) hM

set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves rational powers with an exponent above 256 as they are
/-- the nearest cell -/
theorem cell_p (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (h₂ : D ≤ 10.1) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*Kk (1.001/24) 0.2701 4.7 D) ≤ 6.6e-17*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  refine add5 (own1 hw₀ hβ hD h₁ hw ho) (own9 hw₀ hβ hD h₁ hw ho) (own8 hw₀ hβ hD h₁ hw ho) (ownt hw₀ hβ hD h₁ hw ho)
    (Tb_fin (c:=2.6e-18) (R:=10.1) 489 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=10.1) hD h₁ h₂ (by norm_num)
  push_cast; linarith
/-- the second cell when the nearest one is an end -/
theorem cell_qE (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 1100/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) :
    w*(β*Kk (1.001/4096) 0.2001 1.001 D) ≤ 1.2775e-15*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  refine add5 (qE1 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qE9 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qE8 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qEt hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=8.2e-17) (R:=8.9) 654 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith
/-- the second cell when the nearest one is an inner cell -/
theorem cell_qI (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 880/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) :
    w*(β*Kk (1.001/4096) 0.2001 1.001 D) ≤ 3.5e-16*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  have ho' : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M := weaker hβ ho (by linarith)
  refine add5 (qI1 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qI9 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qI8 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qIt hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=2e-18) (R:=8.9) 477 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith
/-- the second cell is an end -/
theorem cell_qe (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 1100/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+0))) ≤ M) :
    w*(β*Kk (1.001/24) 0.2701 4.7 D) ≤ 3.5e-16*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  have hv' : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M := weaker hβ hv (by linarith)
  have hg' : 880/135 ≤ D+ρ := le_trans (by norm_num) hg
  refine add5 (qI1 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qI9 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qI8 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qet hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=2e-18) (R:=8.9) 477 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv' ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith

/-- a cell next to its neighbour: the distance of the neighbour and the ratio of the scales -/
def Step (Δ D L : ℝ) : Prop := (Δ+880/135 ≤ D ∧ L ≤ 8.3177663) ∨ (Δ+1100/135 ≤ D ∧ L ≤ 13.8629438)
theorem Step.far {Δ D L : ℝ} (h : Step Δ D L) (h₀ : 0 ≤ Δ) : Δ+6.518 ≤ D ∧ Δ^2/2+0.2701*Δ+L-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178 := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ D+Δ by linarith)]
  · refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ D+Δ by linarith)]
/-- a cell behind its neighbour; `c` is the budget of its absolute error -/
theorem cell_far {L Λ c : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Step Δ D L) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) (hb : w*(β*Tb Λ D) ≤ c*M) : w*(β*Kk (1.001/24) 0.2701 Λ D) ≤ (c+2.5e-18)*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  obtain ⟨a,b⟩ := hs.far h₀
  have hD : 0 ≤ D := by linarith
  have hw := w_half hw
  exact add5 (far1 hw₀ hβ hD h₀ a hw b ho) (far9 hw₀ hβ hD h₀ a hw b ho) (far8 hw₀ hβ hD h₀ a hw b ho) (fart hw₀ hβ hD h₀ a hw b ho) hb hM (by linarith)
/-- behind the nearest cell -/
theorem back_p {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hL : (ρ ≤ 4.46 ∧ L ≤ 8.3177663) ∨ (ρ ≤ 3.72 ∧ L ≤ 13.8629438)) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+L))) ≤ M) : w*(β*Tb 4.7 D) ≤ 1.6e-16*M := by
  refine Tb_fin (R:=11.86) 618 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)
  rcases hL with ⟨a,b⟩ | ⟨a,b⟩
  · have := w_rho (R:=4.46) h₀ h₁ a (by norm_num)
    push_cast; linarith
  · have := w_rho (R:=3.72) h₀ h₁ a (by norm_num)
    push_cast; linarith
/-- behind the second cell, nearest cell inside -/
theorem back_qI (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ 5.342)
    (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+16.6355326))) ≤ M) (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+8.3177663))) ≤ M) : w*(β*Tb 1.001 D) ≤ 3.8e-16*M := by
  rcases le_total ρ 3.52 with h | h
  · refine Tb_fin (R:=11.86) 697 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)
    have := w_rho (R:=3.52) h₀ h₁ h (by norm_num)
    push_cast; linarith
  · refine Tb_fin (R:=11.86) 697 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    have : (2.2499:ℝ)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    push_cast; nlinarith
/-- behind the second cell, nearest cell an end -/
theorem back_qE {L Λ : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 3.76 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ 5.13)
    (hL : (Λ = 1.001 ∧ L ≤ 8.3177663) ∨ (Λ = 4.7 ∧ L ≤ 0)) (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+L))) ≤ M) : w*(β*Tb Λ D) ≤ 6e-17*M := by
  have h₃ : (2.4899:ℝ)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rcases hL with ⟨rfl,a⟩ | ⟨rfl,a⟩
  · refine Tb_fin (R:=11.86) 638 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    push_cast; nlinarith
  · refine Tb_fin (R:=11.86) 480 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    push_cast; nlinarith

/-! ### Omitted cells -/
theorem To_fin {W S c : ℝ} (k : ℕ) (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M) (h : W+Xo S D+F ≤ -k)
    (hc : 2.13343*(8.001*24.3)*(1.0317435^0*0.36788^k) ≤ c) : w*(β*To S D) ≤ c*M :=
  fin 0 k hw₀ (by norm_num) hβ To_le hw hM (by push_cast; linarith) hc
/-- next to its neighbour -/
theorem omit_next {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Step Δ D L) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) : w*(β*To 0.2701 D) ≤ 2.5e-16*M := by
  refine To_fin 42 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  rcases hs with ⟨a,b⟩ | ⟨a,b⟩
  · have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
    ring_nf at q ⊢; linarith
  · have q : Δ^2 ≤ (D-1100/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
    ring_nf at q ⊢; linarith
/-- the same with the better bounds of inner cells -/
theorem omit_in (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+880/135 ≤ D) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+8.3177663))) ≤ M) : w*(β*To 0.2001 D) ≤ 9.2e-17*M := by
  refine To_fin 43 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2001 D = (D-12)/24.3+0.2001*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
theorem omit_end (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+880/135 ≤ D) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+0))) ≤ M) : w*(β*To 0.2701 D) ≤ 9.2e-17*M := by
  refine To_fin 43 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
/-- at least two cells behind -/
theorem omit_far {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+1760/135 ≤ D) (hL : L ≤ 33.28) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) : w*(β*To 0.2701 D) ≤ 1.8e-18*M := by
  refine To_fin 47 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-1760/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
end PanPlan
end
end

/- Source module: B8 -/
@[expose] public section

/-! Lane B, part 8: the budget of all cells at a mesh point, in terms of distances and exponents only. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open scoped Classical

/-- what is known at a mesh point: `En` marks the two end cells, `Δ` the distances of the centres, `ex` the exponents, `β` the scales, `kept` the cells in the test -/
structure Pt {n : ℕ} (En kept : Fin n → Prop) (Δ β : Fin n → ℝ) (ex : Fin n → ℕ) (w d M : ℝ) : Prop where
  w₀ : 0 ≤ w
  w : w ≤ 0.39895*exp (0.5-(d-1)^2/2)
  β₀ : ∀ i, 0 ≤ β i
  ratio : ∀ i k l, ex k ≤ ex i+l → β i ≤ β k*2^l
  Δ₀ : ∀ i, 0 ≤ Δ i
  mass : ∀ i, 0.187*(β i*exp (-(Δ i^2/2+(if En i then 0.2701 else 0.2001)*Δ i))) ≤ M
  near : ∀ i, kept i → Δ i ≤ 11.8519
  exl : ∀ i, ex i ≤ 48
/-- the bound for the error of a cell -/
def er {n : ℕ} (En kept : Fin n → Prop) (Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if kept i then (if En i then Kk (1.001/24) 0.2701 4.7 (Δ i) else Kk (1.001/4096) 0.2001 1.001 (Δ i)) else To (if En i then 0.2701 else 0.2001) (Δ i)

theorem To_mono {S S' D : ℝ} (hD : 0 ≤ D) (h : S ≤ S') : To S D ≤ To S' D := by
  have : S*D ≤ S'*D := mul_le_mul_of_nonneg_right h hD
  unfold To; gcongr

variable {n : ℕ} {En kept : Fin n → Prop} {Δ β : Fin n → ℝ} {ex : Fin n → ℕ} {w d M : ℝ}
theorem Pt.M₀ (h : Pt En kept Δ β ex w d M) (i : Fin n) : 0 ≤ M := le_trans (by have := h.β₀ i; positivity) (h.mass i)
/-- the mass from the point of view of another cell -/
theorem Pt.via (h : Pt En kept Δ β ex w d M) (i k : Fin n) {l : ℕ} {L S : ℝ} (hl : ex k ≤ ex i+l) (hL : l*0.6931471808 ≤ L) (hS : (if En k then (0.2701:ℝ) else 0.2001) ≤ S) :
    0.187*(β i*exp (-(Δ k^2/2+S*Δ k+L))) ≤ M := by
  refine le_trans ?_ (h.mass k)
  have h₁ : (2:ℝ)^l ≤ exp L := by
    rw [show (2:ℝ)^l = exp (l*Real.log 2) by rw [exp_nat_mul,exp_log (by norm_num)]]
    refine exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg l)) hL)
  have h₂ := h.Δ₀ k
  have h₃ := h.β₀ k
  have h₄ : exp (-(Δ k^2/2+S*Δ k+L)) ≤ exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k))*exp (-L) := by
    rw [←exp_add]; refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hS h₂
    linarith
  have h₅ : β i*exp (-L) ≤ β k := by
    calc β i*exp (-L) ≤ β k*2^l*exp (-L) := mul_le_mul_of_nonneg_right (h.ratio i k l hl) (exp_pos _).le
      _ ≤ β k*exp L*exp (-L) := by gcongr
      _ = β k := by rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc β i*exp (-(Δ k^2/2+S*Δ k+L)) ≤ β i*(exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k))*exp (-L)) := mul_le_mul_of_nonneg_left h₄ (h.β₀ i)
    _ = β i*exp (-L)*exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₅ (exp_pos _).le
theorem S_le (k : Fin n) : (if En k then (0.2701:ℝ) else 0.2001) ≤ 0.2701 := by split_ifs <;> norm_num
theorem S_in {k : Fin n} (h : ¬En k) : (if En k then (0.2701:ℝ) else 0.2001) ≤ 0.2001 := by rw [if_neg h]

/-- `er` of a cell against the bigger constants -/
theorem er_kept (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : kept i) : er En kept Δ i ≤ Kk (1.001/24) 0.2701 4.7 (Δ i) := by
  rw [er,if_pos hk]; split_ifs
  · exact le_rfl
  · exact Kk_mono (hD i) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem er_kept_in (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : kept i) (h : ¬En i) : er En kept Δ i ≤ Kk (1.001/24) 0.2701 1.001 (Δ i) := by
  rw [er,if_pos hk,if_neg h]; exact Kk_mono (hD i) (by norm_num) (by norm_num) (by norm_num) le_rfl
theorem er_omit (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : ¬kept i) : er En kept Δ i ≤ To 0.2701 (Δ i) := by
  rw [er,if_neg hk]; exact To_mono (hD i) (S_le i)
theorem scale {a b x : ℝ} {i : Fin n} (h : Pt En kept Δ β ex w d M) (hab : a ≤ b) (hb : w*(β i*b) ≤ x) : w*(β i*a) ≤ x :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (h.β₀ i)) h.w₀) hb

theorem Pt.own_p (h : Pt En kept Δ β ex w d M) {p : Fin n} (hk : kept p) (h₁ : Δ p ≤ d+0.2701) (h₂ : Δ p ≤ 10.1) : w*(β p*er En kept Δ p) ≤ 6.6e-17*M := by
  refine scale h (er_kept h.Δ₀ hk) (cell_p h.w₀ (h.β₀ p) (h.Δ₀ p) h₁ h₂ h.w ?_)
  have := h.via p p (l:=0) (L:=0) (S:=0.2701) (by omega) (by norm_num) (S_le p)
  rwa [add_zero] at this
/-- directly behind the nearest cell -/
theorem Pt.back_p (h : Pt En kept Δ β ex w d M) {p i : Fin n} (h₁ : Δ p ≤ d+0.2701)
    (hs : (Δ p+880/135 ≤ Δ i ∧ ex p ≤ ex i+12 ∧ Δ p ≤ 4.46) ∨ (Δ p+1100/135 ≤ Δ i ∧ ex p ≤ ex i+20))
    (ho : ¬kept i → 11.85 ≤ Δ i) : w*(β i*er En kept Δ i) ≤ 2.5e-16*M := by
  obtain ⟨l,L,hl,hL,hS,hs'⟩ : ∃ (l : ℕ) (L : ℝ), ex p ≤ ex i+l ∧ l*0.6931471808 ≤ L ∧ Step (Δ p) (Δ i) L ∧
      (Δ i ≤ 11.8519 → (Δ p ≤ 4.46 ∧ L ≤ 8.3177663) ∨ (Δ p ≤ 3.72 ∧ L ≤ 13.8629438)) := by
    rcases hs with ⟨a,b,c⟩ | ⟨a,b⟩
    · exact ⟨12,8.3177663,b,by norm_num,Or.inl ⟨a,le_rfl⟩,fun _ => Or.inl ⟨c,le_rfl⟩⟩
    · exact ⟨20,13.8629438,b,by norm_num,Or.inr ⟨a,le_rfl⟩,fun e => Or.inr ⟨by linarith,le_rfl⟩⟩
  have hv := h.via i p hl hL (S_le p)
  by_cases hk : kept i
  · have hn := h.near i hk
    refine scale h (er_kept h.Δ₀ hk) ((cell_far h.w₀ (h.β₀ i) (h.Δ₀ p) hS h.w hv
      (PanPlan.back_p h.w₀ (h.β₀ i) (h.Δ₀ p) h₁ (by linarith) h.w (hs' hn) hv)).trans (mul_le_mul_of_nonneg_right (by norm_num) (h.M₀ i)))
  · exact scale h (er_omit h.Δ₀ hk) (omit_next h.w₀ (h.β₀ i) (h.Δ₀ p) hS (ho hk) h.w hv)
theorem Pt.behind (h : Pt En kept Δ β ex w d M) {k i : Fin n} (hs : Δ k+1760/135 ≤ Δ i) (ho : ¬kept i) : w*(β i*er En kept Δ i) ≤ 1.8e-18*M :=
  scale h (er_omit h.Δ₀ ho) (omit_far (L:=33.28) h.w₀ (h.β₀ i) (h.Δ₀ k) hs le_rfl h.w (h.via i k (l:=48) (by have := h.exl k; omega) (by norm_num) (S_le k)))

theorem Pt.add (h : Pt En kept Δ β ex w d M) (hn : n ≤ 13) {g : Fin n → ℝ} {b : ℝ} (hg : ∀ i, w*(β i*er En kept Δ i) ≤ (g i+1.8e-18)*M) (hb : ∑ i, g i ≤ b) (i₀ : Fin n) :
    w*∑ i, β i*er En kept Δ i ≤ (b+2.4e-17)*M := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => hg i).trans ?_
  rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (n:ℝ) ≤ 13 := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (by linarith) (h.M₀ i₀)
theorem sum_one {c : ℝ} (hc : 0 ≤ c) (a : ℕ) : ∑ i : Fin n, (if i.val = a then c else 0) ≤ c := by
  by_cases h : a < n
  · rw [sum_eq_single (⟨a,h⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext e)) (fun h' => absurd (mem_univ _) h')]
    simp
  · rw [sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)]; exact hc

/-- **outside of all centres** -/
theorem Pt.out (h : Pt En kept Δ β ex w d M) {p : Fin n} {a : ℕ} (hk : kept p) (h₁ : Δ p ≤ d+0.2701) (h₂ : Δ p ≤ 10.1) (hn : n ≤ 13) (ha : a ≠ p.val)
    (hq : ∀ i, i.val = a → Δ p+1100/135 ≤ Δ i ∧ ex p ≤ ex i+20 ∧ (¬kept i → 11.85 ≤ Δ i))
    (hf : ∀ i, i ≠ p → i.val ≠ a → Δ p+1760/135 ≤ Δ i ∧ ¬kept i) : w*∑ i, β i*er En kept Δ i ≤ 1.5e-15*M := by
  have hM := h.M₀ p
  refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = a then 2.5e-16 else 0)) (b:=6.6e-17+2.5e-16) (fun i => ?_) ?_ p).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hM)
  · (try dsimp only)
    by_cases hp : i = p
    · subst hp; rw [if_pos rfl,if_neg (Ne.symm ha)]
      exact (h.own_p hk h₁ h₂).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · rw [if_neg fun e => hp (Fin.ext e)]
      by_cases hi : i.val = a
      · rw [if_pos hi]
        obtain ⟨q₁,q₂,q₃⟩ := hq i hi
        exact (h.back_p h₁ (Or.inr ⟨q₁,q₂⟩) q₃).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
      · rw [if_neg hi]
        obtain ⟨q₁,q₂⟩ := hf i hp hi
        exact (h.behind q₁ q₂).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
  · rw [sum_add_distrib]; exact add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)

/-- **between two centres**: `p` is the nearer one, `q` the other one, `a` is behind `p`, `b` behind `q` -/
theorem Pt.between (h : Pt En kept Δ β ex w d M) {p q : Fin n} {a b : ℕ} (hk : kept p) (hk' : kept q) (h₁ : Δ p ≤ d+0.2701) (hn : n ≤ 13) (hpq : p ≠ q)
    (hpa : p.val ≠ a) (hpb : p.val ≠ b) (hqa : q.val ≠ a) (hqb : q.val ≠ b) (hab : a ≠ b)
    (hle : Δ p ≤ Δ q) (hs : Δ p+Δ q ≤ 1200/135) (hg : 880/135 ≤ Δ p+Δ q) (hge : En p ∨ En q → 1100/135 ≤ Δ p+Δ q) (hne : ¬(En p ∧ En q))
    (x₁ : ex p ≤ ex q+20) (x₂ : ¬En p → ex p ≤ ex q+12) (x₃ : En q → ex p ≤ ex q)
    (ha : ∀ i, i.val = a → ¬En p ∧ Δ p+880/135 ≤ Δ i ∧ ex p ≤ ex i+12 ∧ (¬kept i → 11.85 ≤ Δ i))
    (hb : ∀ i, i.val = b → ¬En q ∧ Δ q+880/135 ≤ Δ i ∧ ex q ≤ ex i+12 ∧ (En i → ex q ≤ ex i) ∧ (En p → 2110/135 ≤ Δ i+Δ p) ∧ (¬kept i → 11.85 ≤ Δ i))
    (hf : ∀ i, i ≠ p → i ≠ q → i.val ≠ a → i.val ≠ b → (Δ p+1760/135 ≤ Δ i ∨ Δ q+1760/135 ≤ Δ i) ∧ ¬kept i) :
    w*∑ i, β i*er En kept Δ i ≤ 1.5e-15*M := by
  have hM := h.M₀ p
  have hp₀ := h.Δ₀ p
  have hq₀ := h.Δ₀ q
  have up : ∀ {x y z : ℝ}, x ≤ y*M → y ≤ z → x ≤ z*M := fun a b => a.trans (mul_le_mul_of_nonneg_right b hM)
  have c₁ : w*(β p*er En kept Δ p) ≤ 6.6e-17*M := h.own_p hk h₁ (by linarith)
  have l₀ : ((0:ℕ):ℝ)*0.6931471808 ≤ 0 := by norm_num
  have l₁ : ((12:ℕ):ℝ)*0.6931471808 ≤ 8.3177663 := by norm_num
  have l₂ : ((20:ℕ):ℝ)*0.6931471808 ≤ 13.8629438 := by norm_num
  have l₃ : ((24:ℕ):ℝ)*0.6931471808 ≤ 16.6355326 := by norm_num
  have oq : ∀ {S}, (if En q then (0.2701:ℝ) else 0.2001) ≤ S → 0.187*(β q*exp (-(Δ q^2/2+S*Δ q))) ≤ M := fun {S} e => by
    have := h.via q q (l:=0) (L:=0) (by omega) l₀ e
    rwa [add_zero] at this
  by_cases e : En p
  · have e' : ¬En q := fun e' => hne ⟨e,e'⟩
    have c₂ : w*(β q*er En kept Δ q) ≤ 1.2775e-15*M := by
      rw [er,if_pos hk',if_neg e']
      exact cell_qE h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith [hge (Or.inl e)]) (oq (S_in e')) (h.via q p x₁ l₂ (S_le p))
    have c₃ : ∀ i, i.val = b → w*(β i*er En kept Δ i) ≤ 9.2e-17*M := fun i hi => by
      obtain ⟨-,q₂,q₃,q₄,q₅,q₆⟩ := hb i hi
      have q₅ := q₅ e
      by_cases k : kept i
      · have hD := h.near i k
        have hst : Step (Δ q) (Δ i) 8.3177663 := Or.inl ⟨q₂,le_rfl⟩
        by_cases ei : En i
        · rw [er,if_pos k,if_pos ei]
          exact up (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q)) (back_qE h.w₀ (h.β₀ i) (by linarith) h₁ (by linarith) h.w hq₀ (by linarith)
            (Or.inr ⟨rfl,le_rfl⟩) (h.via i q (l:=0) (q₄ ei) l₀ (S_in e')))) (by norm_num)
        · exact up (scale h (er_kept_in h.Δ₀ k ei) (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q))
            (back_qE h.w₀ (h.β₀ i) (by linarith) h₁ (by linarith) h.w hq₀ (by linarith) (Or.inl ⟨rfl,le_rfl⟩) (h.via i q q₃ l₁ (S_in e'))))) (by norm_num)
      · rw [er,if_neg k]; split_ifs with ei
        · exact omit_end h.w₀ (h.β₀ i) hq₀ q₂ (q₆ k) h.w (h.via i q (l:=0) (q₄ ei) l₀ (S_le q))
        · exact omit_in h.w₀ (h.β₀ i) hq₀ q₂ (q₆ k) h.w (h.via i q q₃ l₁ (S_in e'))
    refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = q.val then 1.2775e-15 else 0)+(if i.val = b then 9.2e-17 else 0))
      (b:=6.6e-17+1.2775e-15+9.2e-17) (fun i => ?_) ?_ p).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · (try dsimp only)
      by_cases i₁ : i = p
      · subst i₁; rw [if_pos rfl,if_neg fun e => hpq (Fin.ext e),if_neg hpb]; exact up c₁ (by norm_num)
      by_cases i₂ : i = q
      · subst i₂; rw [if_neg fun e => i₁ (Fin.ext e),if_pos rfl,if_neg hqb]; exact up c₂ (by norm_num)
      rw [if_neg fun e => i₁ (Fin.ext e),if_neg fun e => i₂ (Fin.ext e)]
      by_cases i₃ : i.val = b
      · rw [if_pos i₃]; exact up (c₃ i i₃) (by norm_num)
      rw [if_neg i₃]
      have i₄ : i.val ≠ a := fun hi => (ha i hi).1 e
      obtain ⟨f₁ | f₁,f₂⟩ := hf i i₁ i₂ i₄ i₃
      · exact up (h.behind f₁ f₂) (by norm_num)
      · exact up (h.behind f₁ f₂) (by norm_num)
    · rw [sum_add_distrib,sum_add_distrib]; exact add_le_add (add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)
  · have x₂ := x₂ e
    have c₂ : w*(β q*er En kept Δ q) ≤ 3.5e-16*M := by
      rw [er,if_pos hk']; split_ifs with e'
      · exact cell_qe h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith [hge (Or.inr e')]) (oq (S_le q)) (h.via q p (l:=0) (x₃ e') l₀ (S_le p))
      · exact cell_qI h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith) (oq (S_in e')) (h.via q p x₂ l₁ (S_le p))
    have c₄ : ∀ i, i.val = a → w*(β i*er En kept Δ i) ≤ 2.5e-16*M := fun i hi => by
      obtain ⟨-,q₂,q₃,q₄⟩ := ha i hi
      exact h.back_p h₁ (Or.inl ⟨q₂,q₃,by linarith⟩) q₄
    have c₃ : ∀ i, i.val = b → w*(β i*er En kept Δ i) ≤ 3.9e-16*M := fun i hi => by
      obtain ⟨e',q₂,q₃,q₄,-,q₆⟩ := hb i hi
      have hst : Step (Δ q) (Δ i) 8.3177663 := Or.inl ⟨q₂,le_rfl⟩
      by_cases k : kept i
      · have hD := h.near i k
        by_cases ei : En i
        · rw [er,if_pos k,if_pos ei]
          exact up (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q)) (PanPlan.back_p h.w₀ (h.β₀ i) hp₀ h₁ (by linarith) h.w (Or.inl ⟨by linarith,le_rfl⟩)
            (h.via i p (l:=12) (x₂.trans (by have := q₄ ei; omega)) l₁ (S_le p)))) (by norm_num)
        · exact up (scale h (er_kept_in h.Δ₀ k ei) (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q))
            (back_qI h.w₀ (h.β₀ i) hp₀ h₁ (by linarith) h.w hq₀ (by linarith) (h.via i p (l:=24) (by omega) l₃ (S_le p)) (h.via i q q₃ l₁ (S_in e'))))) (by norm_num)
      · exact up (scale h (er_omit h.Δ₀ k) (omit_next h.w₀ (h.β₀ i) hq₀ hst (q₆ k) h.w (h.via i q q₃ l₁ (S_le q)))) (by norm_num)
    refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = q.val then 3.5e-16 else 0)+(if i.val = a then 2.5e-16 else 0)+(if i.val = b then 3.9e-16 else 0))
      (b:=6.6e-17+3.5e-16+2.5e-16+3.9e-16) (fun i => ?_) ?_ p).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · (try dsimp only)
      by_cases i₁ : i = p
      · subst i₁; rw [if_pos rfl,if_neg fun e => hpq (Fin.ext e),if_neg hpa,if_neg hpb]; exact up c₁ (by norm_num)
      by_cases i₂ : i = q
      · subst i₂; rw [if_neg fun e => i₁ (Fin.ext e),if_pos rfl,if_neg hqa,if_neg hqb]; exact up c₂ (by norm_num)
      rw [if_neg fun e => i₁ (Fin.ext e),if_neg fun e => i₂ (Fin.ext e)]
      by_cases i₃ : i.val = a
      · rw [if_pos i₃,if_neg (by rw [i₃]; exact hab)]; exact up (c₄ i i₃) (by norm_num)
      rw [if_neg i₃]
      by_cases i₄ : i.val = b
      · rw [if_pos i₄]; exact up (c₃ i i₄) (by norm_num)
      rw [if_neg i₄]
      obtain ⟨f₁ | f₁,f₂⟩ := hf i i₁ i₂ i₃ i₄
      · exact up (h.behind f₁ f₂) (by norm_num)
      · exact up (h.behind f₁ f₂) (by norm_num)
    · rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)
end PanPlan
end
end

/- Source module: B9 -/
@[expose] public section

/-! Lane B, part 9: the mesh points of a segment satisfy the hypotheses of the budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)

namespace B
variable {m : ℕ} {D : Desc m}
theorem c_eq (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem ex_eq (i : Fin (m+1)) : D.ex i.val = D.sh i := by unfold Desc.ex; rw [dif_pos i.isLt]
theorem K_zero : D.K 0 = D.c 0-1361 := by simp [Desc.K]
theorem K_mid {j : ℕ} (h : 1 ≤ j) (h' : j ≤ m+1) : D.K j = D.c (j-1) := by unfold Desc.K; rw [if_neg (by omega), if_pos h']
theorem K_end : D.K (m+1+1) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega), if_neg (by omega)]
theorem mono (h : Tame D) {a : ℕ} : ∀ t, a+t ≤ m → D.c a+880*t ≤ D.c (a+t) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih => intro h'; have h1 := ih (by omega); have h2 := (h.gap (a+t) (by omega)).1; show D.c a+880*(t+1) ≤ D.c (a+t+1); linarith only [h1,h2]
theorem mono' (h : Tame D) {a b : ℕ} (h' : a ≤ b) (hb : b ≤ m) : D.c a+880*(b-a) ≤ D.c b := by
  have := mono h (a := a) (b-a) (by omega); rwa [Nat.add_sub_cancel' h'] at this

/-- whole distance of the cell `i` from the mesh point -/
def xx (D : Desc m) (k : ℕ) (i : Fin (m+1)) : ℕ := Pan.dis (D.C i) k
theorem dist (k : ℕ) (i : Fin (m+1)) : |mesh k-ctr D i| = xx D k i/135 := by
  have h : (xx D k i:ℝ) = |(k:ℝ)-D.C i| := by
    unfold xx Pan.dis
    rcases le_total k (D.C i) with h | h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [h,mesh,ctr,←sub_div,abs_div,abs_of_pos (show (0:ℝ) < 135 by norm_num)]; congr 2; ring
/-- cells whose sums are part of the test in segment `j` -/
def Kept (D : Desc m) (j k : ℕ) (i : Fin (m+1)) : Prop := (j ≤ i.val+2 ∧ i.val ≤ j+1) ∧ xx D k i ≤ 1600
theorem le_cast {a b c : ℕ} (h : a+c ≤ b) : (a:ℝ)/135+c/135 ≤ b/135 := by
  rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

abbrev PtD (D : Desc m) (j k : ℕ) (β : Fin (m+1) → ℝ) (w d M : ℝ) : Prop :=
  Pt (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) β D.sh w d M
theorem far_cast {D : Desc m} {k : ℕ} {i : Fin (m+1)} (h : 1600 < xx D k i) : (11.85:ℝ) ≤ (xx D k i:ℝ)/135 := by
  rw [le_div_iff₀ (by norm_num)]
  have : (1601:ℝ) ≤ xx D k i := by exact_mod_cast h
  linarith

open scoped Classical in
theorem budget (h : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {β : Fin (m+1) → ℝ} {w d M : ℝ} (hP : PtD D j k β w d M)
    (hd : ∃ i, (xx D k i:ℝ)/135 ≤ d+0.2701) :
    w*∑ i, β i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i ≤ 1.5e-15*M := by
  have g₁ := h.low
  have g₂ := h.two
  have ga := h.gap
  have xe : ∀ i : Fin (m+1), xx D k i = k-D.c i.val+(D.c i.val-k) := fun i => by rw [c_eq]; rfl
  have ee : ∀ i : Fin (m+1), D.sh i = D.ex i.val := fun i => (ex_eq i).symm
  have kn : ∀ i : Fin (m+1), (j ≤ i.val+2 ∧ i.val ≤ j+1) → ¬Kept D j k i → 1600 < xx D k i := fun i a b => by
    by_contra c; exact b ⟨a,not_lt.mp c⟩
  have mn : ∀ a b, a ≤ b → b ≤ m → D.c a+880*(b-a) ≤ D.c b := fun a b => mono' h
  have hd' : ∀ p : Fin (m+1), (∀ i, xx D k p ≤ xx D k i) → (xx D k p:ℝ)/135 ≤ d+0.2701 := fun p hp => by
    obtain ⟨i,hi⟩ := hd
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hp i) (by norm_num)).trans hi
  rcases Nat.eq_zero_or_pos j with j₀ | j₀
  · -- in front of the first centre
    subst j₀
    rw [K_zero] at h₀
    rw [zero_add,K_mid le_rfl (by omega)] at h₁
    simp only [Nat.sub_self] at h₁
    set p : Fin (m+1) := ⟨0,by omega⟩ with hp
    have hx : xx D k p = D.c 0-k := by rw [xe]; show k-D.c 0+(D.c 0-k) = _; omega
    refine hP.out (p:=p) (a:=1) ⟨⟨by omega,by show 0 ≤ 1; omega⟩,by omega⟩ (hd' p fun i => by have := xe i; have := mn 0 i.val (by omega) (by omega); omega) ?_ (by omega) (by show 1 ≠ 0; omega) (fun i hi => ?_) (fun i hi hi' => ?_)
    · rw [div_le_iff₀ (by norm_num)]
      have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast (by omega : xx D k p ≤ 1361)
      linarith
    · have hi₂ := xe i; rw [hi] at hi₂
      have := h.first; have := (h.step 0 (by omega)).1
      refine ⟨?_,?_,fun hk => far_cast (kn i (by omega) hk)⟩
      · exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1100) (by omega)
      · rw [ee i,ee p,hi]; exact this
    · have hi₁ : 2 ≤ i.val := by
        have : i.val ≠ 0 := fun e => hi (Fin.ext e)
        omega
      have hi₂ := xe i
      have := mn 0 i.val (by omega) (by omega)
      refine ⟨?_,fun hk => by have := hk.1.2; omega⟩
      exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1760) (by omega)
  rcases Nat.lt_or_ge m j with j₁ | j₁
  · -- behind the last centre
    have j₂ : j = m+1 := by omega
    subst j₂
    rw [K_end] at h₁
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₀
    set p : Fin (m+1) := ⟨m,by omega⟩ with hp
    have hx : xx D k p = k-D.c m := by rw [xe]; show k-D.c m+(D.c m-k) = _; omega
    refine hP.out (p:=p) (a:=m-1) ⟨⟨by show m+1 ≤ m+2; omega,by show m ≤ m+1+1; omega⟩,by omega⟩ (hd' p fun i => by have := xe i; have := mn i.val m (by omega) (by omega); omega) ?_ (by omega) (by show m-1 ≠ m; omega) (fun i hi => ?_)
      (fun i hi hi' => ?_)
    · rw [div_le_iff₀ (by norm_num)]
      have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast (by omega : xx D k p ≤ 1361)
      linarith
    · have hi₂ := xe i; rw [hi] at hi₂
      have := h.last; have q := (h.step (m-1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at q
      refine ⟨?_,?_,fun hk => far_cast (kn i (by omega) hk)⟩
      · exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1100) (by omega)
      · rw [ee i,ee p,hi]; exact q
    · have hi₁ : i.val+2 ≤ m := by
        have : i.val ≠ m := fun e => hi (Fin.ext e)
        have := i.isLt
        omega
      have hi₂ := xe i
      have := mn i.val m (by omega) (by omega)
      refine ⟨?_,fun hk => by have := hk.1.1; omega⟩
      exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1760) (by omega)
  · -- between two centres
    rw [K_mid j₀ (by omega)] at h₀
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₁
    set l : Fin (m+1) := ⟨j-1,by omega⟩ with hl
    set r : Fin (m+1) := ⟨j,by omega⟩ with hr
    have lv : l.val = j-1 := rfl
    have rv : r.val = j := rfl
    have xl : xx D k l = k-D.c (j-1) := by rw [xe,lv]; omega
    have xr : xx D k r = D.c j-k := by rw [xe,rv]; omega
    have g := ga (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at g
    have G : xx D k l+xx D k r = D.c j-D.c (j-1) := by omega
    have kl : Kept D j k l := ⟨⟨by omega,by omega⟩,by omega⟩
    have kr : Kept D j k r := ⟨⟨by omega,by omega⟩,by omega⟩
    have cs : ((xx D k l+xx D k r:ℕ):ℝ)/135 = (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := by push_cast; ring
    have s₁ : (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 ≤ 1200/135 := by
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : xx D k l+xx D k r ≤ 1200)) (by norm_num)
    have s₂ : 880/135 ≤ (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := by
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 880 ≤ xx D k l+xx D k r)) (by norm_num)
    have nr : ∀ i, xx D k l ≤ xx D k i ∨ xx D k r ≤ xx D k i := fun i => by
      have := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega); omega
      · have := mn j i.val (by omega) (by omega); omega
    have El : End l ↔ j = 1 := by unfold End; rw [lv]; omega
    have Er : End r ↔ j = m := by unfold End; rw [rv]; omega
    have G' : j = 1 ∨ j = m → D.c (j-1)+1100 ≤ D.c j := by
      rintro (e | e)
      · subst e; exact h.first
      · subst e; exact h.last
    have s₃ : End l ∨ End r → 1100/135 ≤ (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := fun e => by
      rw [El,Er] at e
      have := G' e
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1100 ≤ xx D k l+xx D k r)) (by norm_num)
    have s₄ : ¬(End l ∧ End r) := by rw [El,Er]; omega
    have t := h.step (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at t
    have t' : 1 < j → j < m → D.ex (j-1) ≤ D.ex j+12 ∧ D.ex j ≤ D.ex (j-1)+12 := fun a b => by
      have := h.inner (j-1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel j₀] at this
    have t₁ : j = 1 → D.ex j ≤ D.ex (j-1) := fun e => by subst e; exact h.firstE
    have t₂ : j = m → D.ex (j-1) ≤ D.ex j := fun e => by subst e; exact h.lastE
    have lr : l ≠ r := fun e => by have := congrArg Fin.val e; omega
    have la : ∀ a, a+1 = m → D.ex a ≤ D.ex (a+1) := fun a e => by
      have := h.lastE
      rw [show m-1 = a by omega] at this; rwa [e]
    have sa : ∀ a, a+2 = m → D.c a+2110 ≤ D.c (a+2) := fun a e => by
      have := h.span'
      rw [show m-2 = a by omega] at this; rwa [e]
    -- the cell behind `l`
    have bl : ∀ i : Fin (m+1), 2 ≤ j → i.val = j-2 → ¬End l ∧ xx D k l+880 ≤ xx D k i ∧ D.sh l ≤ D.sh i+12 ∧ (End i → D.sh l ≤ D.sh i) ∧ (End r → 2110 ≤ xx D k i+xx D k r) ∧
        (¬Kept D j k i → 1600 < xx D k i) := fun i h₂ hi => by
      have gi := ga (j-2) (by omega)
      rw [show j-2+1 = j-1 by omega] at gi
      have hx := xe i; rw [hi] at hx
      refine ⟨by rw [El]; omega,by omega,?_,fun e => ?_,fun e => ?_,kn i (by omega)⟩
      · rw [ee l,ee i,hi,lv]
        by_cases e : j = 2
        · subst e; exact h.firstE.trans (Nat.le_add_right _ _)
        · have := (h.inner (j-2) (by omega) (by omega)).2
          rwa [show j-2+1 = j-1 by omega] at this
      · have e' : j = 2 := by unfold End at e; omega
        rw [ee l,ee i,hi,lv,e']; exact h.firstE
      · rw [Er] at e
        have := sa (j-2) (by omega)
        rw [show j-2+2 = j by omega] at this
        omega
    -- the cell behind `r`
    have br : ∀ i : Fin (m+1), i.val = j+1 → ¬End r ∧ xx D k r+880 ≤ xx D k i ∧ D.sh r ≤ D.sh i+12 ∧ (End i → D.sh r ≤ D.sh i) ∧ (End l → 2110 ≤ xx D k i+xx D k l) ∧
        (¬Kept D j k i → 1600 < xx D k i) := fun i hi => by
      have hm : j+1 ≤ m := by have := i.isLt; omega
      have gi := ga j (by omega)
      have hx := xe i; rw [hi] at hx
      refine ⟨by rw [Er]; omega,by omega,?_,fun e => ?_,fun e => ?_,kn i (by omega)⟩
      · rw [ee r,ee i,hi,rv]
        by_cases e : j+1 = m
        · exact (la j e).trans (Nat.le_add_right _ _)
        · exact (h.inner j j₀ (by omega)).1
      · have e' : j+1 = m := by unfold End at e; omega
        rw [ee r,ee i,hi,rv]; exact la j e'
      · rw [El] at e; subst e
        have : D.c (1-1)+2110 ≤ D.c (1+1) := h.span
        omega
    -- all others
    have bf : ∀ i : Fin (m+1), i.val ≠ j-1 → i.val ≠ j → (2 ≤ j → i.val ≠ j-2) → i.val ≠ j+1 →
        (xx D k l+1760 ≤ xx D k i ∨ xx D k r+1760 ≤ xx D k i) ∧ ¬Kept D j k i := fun i a₁ a₂ a₃ a₄ => by
      have hx := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega)
        exact ⟨Or.inl (by omega),fun hk => by have := hk.1.1; omega⟩
      · have := mn j i.val (by omega) (by omega)
        exact ⟨Or.inr (by omega),fun hk => by have := hk.1.2; omega⟩
    have up : ∀ {a b c : ℕ}, a+c ≤ b → (a:ℝ)/135+(c:ℝ)/135 ≤ (b:ℝ)/135 := fun h => le_cast h
    set a : ℕ := if 2 ≤ j then j-2 else m+2 with ha
    have a₁ : ∀ i : Fin (m+1), i.val = a → 2 ≤ j ∧ i.val = j-2 := fun i hi => by
      have := i.isLt
      by_cases c : 2 ≤ j
      · rw [ha,if_pos c] at hi; exact ⟨c,hi⟩
      · rw [ha,if_neg c] at hi; omega
    have a₂ : a = j-2 ∧ 2 ≤ j ∨ a = m+2 := by by_cases c : 2 ≤ j; exacts [.inl ⟨if_pos c,c⟩,.inr (if_neg c)]
    have a₃ : ∀ i : Fin (m+1), i.val ≠ a → (2 ≤ j → i.val ≠ j-2) := fun i hi c => by rwa [ha,if_pos c] at hi
    rcases le_total (xx D k l) (xx D k r) with o | o
    · refine hP.between (p:=l) (q:=r) (a:=a) (b:=j+1) kl kr (hd' l fun i => by have := nr i; omega) (by omega) lr (by omega) (by omega) (by omega) (by omega) (by omega)
        (div_le_div_of_nonneg_right (by exact_mod_cast o) (by norm_num)) s₁ s₂ s₃ s₄ ?_ (fun e => ?_) (fun e => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i i₁ i₂ i₃ i₄ => ?_)
      · rw [ee l,ee r]; exact t.1
      · rw [ee l,ee r]; rw [El] at e
        by_cases e' : j = m
        · exact (t₂ e').trans (Nat.le_add_right _ _)
        · exact (t' (by omega) (by omega)).1
      · rw [ee l,ee r]; exact t₂ (Er.mp e)
      · obtain ⟨c,hi⟩ := a₁ i hi
        obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bl i c hi
        exact ⟨b₁,by exact_mod_cast up b₂,b₃,fun e => far_cast (b₆ e)⟩
      · obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := br i hi
        refine ⟨b₁,by exact_mod_cast up b₂,b₃,b₄,fun e => ?_,fun e => far_cast (b₆ e)⟩
        rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast b₅ e) (by norm_num)
      · obtain ⟨f₁,f₂⟩ := bf i (fun e => i₁ (Fin.ext e)) (fun e => i₂ (Fin.ext e)) (a₃ i i₃) i₄
        exact ⟨f₁.imp (fun f => by exact_mod_cast up f) (fun f => by exact_mod_cast up f),f₂⟩
    · have sw : ∀ {x y z : ℝ}, x+y ≤ z → y+x ≤ z := fun h => by linarith
      have sw' : ∀ {x y z : ℝ}, z ≤ x+y → z ≤ y+x := fun h => by linarith
      refine hP.between (p:=r) (q:=l) (a:=j+1) (b:=a) kr kl (hd' r fun i => by have := nr i; omega) (by omega) lr.symm (by omega) (by omega) (by omega) (by omega) (by omega)
        (div_le_div_of_nonneg_right (by exact_mod_cast o) (by norm_num)) (sw s₁) (sw' s₂) (fun e => sw' (s₃ e.symm)) (fun e => s₄ e.symm) ?_ (fun e => ?_) (fun e => ?_) (fun i hi => ?_)
        (fun i hi => ?_) (fun i i₁ i₂ i₃ i₄ => ?_)
      · rw [ee l,ee r]; exact t.2
      · rw [ee l,ee r]; rw [Er] at e
        by_cases e' : j = 1
        · exact (t₁ e').trans (Nat.le_add_right _ _)
        · exact (t' (by omega) (by omega)).2
      · rw [ee l,ee r]; exact t₁ (El.mp e)
      · obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := br i hi
        exact ⟨b₁,by exact_mod_cast up b₂,b₃,fun e => far_cast (b₆ e)⟩
      · obtain ⟨c,hi⟩ := a₁ i hi
        obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bl i c hi
        refine ⟨b₁,by exact_mod_cast up b₂,b₃,b₄,fun e => ?_,fun e => far_cast (b₆ e)⟩
        rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast b₅ e) (by norm_num)
      · obtain ⟨f₁,f₂⟩ := bf i (fun e => i₂ (Fin.ext e)) (fun e => i₁ (Fin.ext e)) (a₃ i i₄) i₃
        exact ⟨f₁.symm.imp (fun f => by exact_mod_cast up f) (fun f => by exact_mod_cast up f),f₂⟩

/-- the nearest cell -/
theorem nearest (h : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) : ∃ p : Fin (m+1), Kept D j k p ∧ xx D k p ≤ 1361 ∧
    (∀ i, xx D k p ≤ xx D k i ∧ (i ≠ p → xx D k p+880 ≤ xx D k i ∨ xx D k i ≤ 1200)) ∧
    (xx D k p ≤ 600 ∨ ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i) := by
  have g₁ := h.low
  have g₂ := h.two
  have ga := h.gap
  have xe : ∀ i : Fin (m+1), xx D k i = k-D.c i.val+(D.c i.val-k) := fun i => by rw [c_eq]; rfl
  have ee : ∀ i : Fin (m+1), D.sh i = D.ex i.val := fun i => (ex_eq i).symm
  have mn : ∀ a b, a ≤ b → b ≤ m → D.c a+880*(b-a) ≤ D.c b := fun a b => mono' h
  rcases Nat.eq_zero_or_pos j with j₀ | j₀
  · subst j₀
    rw [K_zero] at h₀
    rw [zero_add,K_mid le_rfl (by omega)] at h₁
    simp only [Nat.sub_self] at h₁
    set p : Fin (m+1) := ⟨0,by omega⟩ with hp
    have hx : xx D k p = D.c 0-k := by rw [xe]; show k-D.c 0+(D.c 0-k) = _; omega
    have far : ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i := fun i hi => by
      have hi₂ := xe i
      have i₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
      by_cases i₁ : i.val = 1
      · rw [i₁] at hi₂
        have := h.first; have := (h.step 0 (by omega)).1
        refine Or.inl ⟨by omega,?_⟩
        rw [ee i,ee p,i₁]; exact this
      · have := mn 0 i.val (by omega) (by omega)
        exact Or.inr (by omega)
    refine ⟨p,⟨⟨by omega,by show 0 ≤ 1; omega⟩,by omega⟩,by omega,fun i => ?_,Or.inr far⟩
    by_cases e : i = p
    · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
    · have := far i e; omega
  rcases Nat.lt_or_ge m j with j₁ | j₁
  · have j₂ : j = m+1 := by omega
    subst j₂
    rw [K_end] at h₁
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₀
    set p : Fin (m+1) := ⟨m,by omega⟩ with hp
    have hx : xx D k p = k-D.c m := by rw [xe]; show k-D.c m+(D.c m-k) = _; omega
    have far : ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i := fun i hi => by
      have hi₂ := xe i
      have := i.isLt
      have i₀ : i.val ≠ m := fun e => hi (Fin.ext e)
      by_cases i₁ : i.val = m-1
      · rw [i₁] at hi₂
        have := h.last; have q := (h.step (m-1) (by omega)).2
        rw [Nat.sub_add_cancel (by omega)] at q
        refine Or.inl ⟨by omega,?_⟩
        rw [ee i,ee p,i₁]; exact q
      · have := mn i.val m (by omega) (by omega)
        exact Or.inr (by omega)
    refine ⟨p,⟨⟨by show m+1 ≤ m+2; omega,by show m ≤ m+1+1; omega⟩,by omega⟩,by omega,fun i => ?_,Or.inr far⟩
    by_cases e : i = p
    · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
    · have := far i e; omega
  · rw [K_mid j₀ (by omega)] at h₀
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₁
    set l : Fin (m+1) := ⟨j-1,by omega⟩ with hl
    set r : Fin (m+1) := ⟨j,by omega⟩ with hr
    have lv : l.val = j-1 := rfl
    have rv : r.val = j := rfl
    have xl : xx D k l = k-D.c (j-1) := by rw [xe,lv]; omega
    have xr : xx D k r = D.c j-k := by rw [xe,rv]; omega
    have g := ga (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at g
    have nr : ∀ i, i ≠ l → i ≠ r → xx D k l+880 ≤ xx D k i ∨ xx D k r+880 ≤ xx D k i := fun i a b => by
      have a : i.val ≠ j-1 := fun e => a (Fin.ext e)
      have b : i.val ≠ j := fun e => b (Fin.ext e)
      have := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega); omega
      · have := mn j i.val (by omega) (by omega); omega
    rcases le_total (xx D k l) (xx D k r) with o | o
    · refine ⟨l,⟨⟨by omega,by omega⟩,by omega⟩,by omega,fun i => ?_,Or.inl (by omega)⟩
      by_cases e : i = l
      · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
      by_cases e' : i = r
      · subst e'; exact ⟨o,fun _ => Or.inr (by omega)⟩
      · have := nr i e e'; omega
    · refine ⟨r,⟨⟨by omega,by omega⟩,by omega⟩,by omega,fun i => ?_,Or.inl (by omega)⟩
      by_cases e : i = r
      · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
      by_cases e' : i = l
      · subst e'; exact ⟨o,fun _ => Or.inr (by omega)⟩
      · have := nr i e' e; omega
end B
end PanPlan
end
end

/- Source module: B10 -/
@[expose] public section

/-! Lane B, part 10: the sums of the test at a mesh point against mass and first moment of the family. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian (unitFactor)
namespace B
variable {m : ℕ} {D : Desc m}

/-! ### The cells in the scale of the test -/
def Kc (D : Desc m) (i : Fin (m+1)) : ℝ := 2^(D.sh i)/2^16*(5*√(2*π))
theorem Kc_pos (i : Fin (m+1)) : 0 < Kc D i := by unfold Kc; positivity
def os (D : Desc m) (v : ℝ) (i : Fin (m+1)) (j : Fin 48) : ℝ := D.off i (ruleNode j) v
def ms (D : Desc m) (v : ℝ) (i : Fin (m+1)) (j : Fin 48) : ℝ := (D.F v).nodeMass i j
theorem amp_mom (i : Fin (m+1)) (n : ℕ) (v : ℝ) : D.amp i n v = mom (Kc D i) (ms D v i) (os D v i) n := rfl
/-- the exact sums of a cell -/
def wx (D : Desc m) (y v : ℝ) (i : Fin (m+1)) (q : ℕ) : ℝ := wex (Kc D i) (ms D v i) (os D v i) (y-ctr D i) q
theorem wx_part (y v : ℝ) (i : Fin (m+1)) : wx D y v i 0 = Kc D i*part D i y v := by
  rw [wx,wex,part]; congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [r_off,pow_zero,mul_one]; rfl
/-- offsets of the two types of cells -/
def So (i : Fin (m+1)) : ℝ := by classical exact if End i then 0.2701 else 0.2001
theorem So_pos (i : Fin (m+1)) : 0 ≤ So i := by unfold So; split_ifs <;> norm_num
theorem So_le (i : Fin (m+1)) : So i ≤ 0.2701 := by unfold So; split_ifs <;> norm_num
theorem os_le (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) (j : Fin 48) : |os D v i j| ≤ So i := by
  have := hs.off i (ruleNode j) v (node_le j) hv
  unfold So; split_ifs with h
  · exact this.1
  · exact this.2 h
theorem exp_S {x o S : ℝ} (ho : |o| ≤ S) : exp (-(x^2/2)-S*|x|)*exp (-(o^2/2)) ≤ exp (-((x-o)^2/2)) ∧
    exp (-((x-o)^2/2)) ≤ exp (-(x^2/2)+S*|x|)*exp (-(o^2/2)) := by
  have h1 : |x*o| ≤ |x| * S := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ho (abs_nonneg _)
  have h2 := abs_le.mp h1
  rw [←exp_add,←exp_add]
  constructor <;> refine exp_le_exp.mpr ?_ <;> nlinarith [h2.1,h2.2]
theorem wx_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) :
    exp (-((y-ctr D i)^2/2)-So i*|y-ctr D i|)*D.amp i 0 v ≤ wx D y v i 0 ∧ wx D y v i 0 ≤ exp (-((y-ctr D i)^2/2)+So i*|y-ctr D i|)*D.amp i 0 v := by
  rw [amp_mom,mom,wx,wex]
  have e : ∀ E : ℝ, E*(Kc D i*∑ j, ms D v i j*exp (-(os D v i j^2/2))*(4*os D v i j)^0) = Kc D i*∑ j, ms D v i j*(E*exp (-(os D v i j^2/2))) := fun E => by
    rw [mul_left_comm,mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [e,e]
  have hK := (Kc_pos (D:=D) i).le
  constructor <;> refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hK <;> rw [pow_zero,mul_one] <;>
    refine mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
  · exact (exp_S (os_le hs hv i j)).1
  · exact (exp_S (os_le hs hv i j)).2
theorem wx_nonneg {y v : ℝ} (h : At D v) (i : Fin (m+1)) : 0 ≤ wx D y v i 0 := by
  rw [wx_part]; exact mul_nonneg (Kc_pos i).le (part_pos h i y).le

/-- scale of a cell in a block -/
def bt (D : Desc m) (hm : ℕ) (i : Fin (m+1)) : ℝ := 2^hm/2^(D.sh i)/2^16
theorem bt_pos (hm : ℕ) (i : Fin (m+1)) : 0 < bt D hm i := by unfold bt; positivity
theorem mass_sum (hm : ℕ) (y v : ℝ) : massAt D hm y v = ∑ i, 2^hm/2^(D.sh i)*wx D y v i 0 := by
  rw [massAt_eq,tot,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wx_part,Kc,K5]
  have : (2:ℝ)^(D.sh i) ≠ 0 := by positivity
  field_simp; (try ring)
theorem mass_cell {hm : ℕ} {y v : ℝ} (h : At D v) (i : Fin (m+1)) : 2^hm/2^(D.sh i)*wx D y v i 0 ≤ massAt D hm y v := by
  rw [mass_sum]
  exact single_le_sum (f:=fun i => 2^hm/2^(D.sh i)*wx D y v i 0) (fun i _ => mul_nonneg (by positivity) (wx_nonneg h i)) (mem_univ i)

/-- the exact numbers satisfy the equation of the receiver -/
theorem exact_zero {hm : ℕ} {y v : ℝ} (h : At D v) : ∑ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid y)*wx D y v i 0+wx D y v i 1/4) = 0 := by
  have hp : 0 < (D.F v).gridTotal y := by rw [total_eq]; exact mul_pos uf_pos (tot_pos h y)
  have hg : (D.F v).gridMoment y-(D.F v).grid y*(D.F v).gridTotal y = 0 := by rw [Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family.grid,div_mul_cancel₀ _ hp.ne',sub_self]
  have hm' := moment_eq (D:=D) y v
  have e : unitFactor*∑ i, ((ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j) = 0 := by
    have q : ∀ i, (ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j =
        ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)+(y-(D.F v).grid y)*part D i y v := fun i => by
      rw [part,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have : (D.F v).r i (ruleNode j) = ctr D i+os D v i j := by have := r_off (D:=D) i y (ruleNode j) v; unfold os; linarith
      rw [this]; ring
    rw [sum_congr rfl fun i _ => q i,sum_add_distrib,mul_add,←hm',←mul_sum]
    have := total_eq (D:=D) y v
    rw [tot] at this
    linear_combination hg-(y-(D.F v).grid y)*this
  have e' := (mul_eq_zero.mp e).resolve_left uf_pos.ne'
  have q : ∀ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid y)*wx D y v i 0+wx D y v i 1/4) =
      2^hm/2^16*(5*√(2*π))*((ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j) := fun i => by
    have : wx D y v i 1/4 = Kc D i*∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j := by
      rw [wx,wex,mul_div_assoc,sum_div]; congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [r_off]; show ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2))*(4*os D v i j)^1/4 = ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2))*os D v i j
      ring
    rw [this,wx_part,Kc]
    have : (2:ℝ)^(D.sh i) ≠ 0 := by positivity
    field_simp; (try ring)
  rw [sum_congr rfl fun i _ => q i,←mul_sum,e',mul_zero]

/-! ### The numbers of the test -/
/-- what the table and the moments give -/
structure Lit (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) : Prop where
  row : ∀ l ≤ 1600, ∑ n ∈ Finset.range 20, |(t l n:ℝ)/2^104-exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤ 1e-23*exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28
  mom : ∀ i, ∀ n ≤ 20, ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-aeval v (P i n)/2^104| ≤ momErr n
/-- the sums of the test, 0 for omitted cells -/
def Tk (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (j k : ℕ) (v : ℝ) (i : Fin (m+1)) (q : ℕ) : ℝ := by
  classical exact if Kept D j k i then Pan.Tc t (P i) (D.C i) k q v/2^208 else 0
variable {t : ℕ → ℕ → ℕ} {P : Fin (m+1) → ℕ → ℤ[X]}

theorem mesh_sub (k : ℕ) (i : Fin (m+1)) : mesh k-ctr D i = 4*((Pan.sg (D.C i) k:ℝ)*((xx D k i:ℝ)/540)) := by
  have : (Pan.sg (D.C i) k:ℝ)*(xx D k i:ℝ) = (k:ℝ)-D.C i := by
    unfold Pan.sg xx Pan.dis; split_ifs with h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]; simp
    · have h := (not_le.mp h).le
      rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; push_cast; ring
  rw [mesh,ctr]; linear_combination -1/135*this
theorem sg_or (c k : ℕ) : ((Pan.sg c k:ℤ):ℝ) = 1 ∨ ((Pan.sg c k:ℤ):ℝ) = -1 := by unfold Pan.sg; split_ifs <;> simp

/-- hypotheses of `kept_bd` and `cell_error` for one cell -/
theorem kept_val (hL : Lit D t P) {j k : ℕ} {i : Fin (m+1)} (hk : Kept D j k i) (v : ℝ) (q : ℕ) :
    Tk D t P j k v i q = ∑ n ∈ Finset.range 20, ((Pan.sg (D.C i) k:ℤ):ℝ)^n*((t (xx D k i) n:ℝ)/2^104)*(aeval v (P i (n+q))/2^104) := by
  have hd : Pan.dis (D.C i) k ≤ 1600 := hk.2
  rw [Tk,if_pos hk,Pan.Tc,if_pos hd,sum_div]
  exact sum_congr rfl fun n _ => by unfold xx; ring
theorem pow_lam {S Λ : ℝ} (h₀ : 0 ≤ S) (h₁ : 1 ≤ Λ) (h₂ : (4*S)^20 ≤ Λ) : ∀ n ≤ 20, (4*S)^n ≤ Λ := fun n hn => by
  rcases le_total (4*S) 1 with h | h
  · exact (pow_le_one₀ (by positivity) h).trans h₁
  · exact (pow_le_pow_right₀ h hn).trans h₂

section
variable (hs : Sizes D) (hL : Lit D t P) {j k : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : At D v)
include hs hL hv h
open scoped Classical in
/-- the error of a kept cell -/
theorem kept_er {i : Fin (m+1)} (hk : Kept D j k i) :
    2^16*((xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4) ≤
      er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have hx := mesh_sub (D:=D) k i
  have hs₁ := sg_or (D.C i) k
  set s := ((Pan.sg (D.C i) k:ℤ):ℝ) with hsd
  have ha : |s*((xx D k i:ℝ)/540)| = (xx D k i:ℝ)/540 := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (xx D k i:ℝ)/540 by positivity)]
    rcases hs₁ with e | e <;> rw [e] <;> simp
  have hd : |mesh k-ctr D i| = (xx D k i:ℝ)/135 := dist k i
  have h16 : (xx D k i:ℝ) ≤ 1600 := by exact_mod_cast hk.2
  have hL2 : (mesh k-ctr D i)^2/2 = (xx D k i:ℝ)^2/36450 := by rw [←sq_abs,hd]; ring
  have row : ∑ n ∈ Finset.range 20, |(t (xx D k i) n:ℝ)/2^104-exp (-((mesh k-ctr D i)^2/2))*|s*((xx D k i:ℝ)/540)|^n/n.factorial| ≤
      1e-23*exp (-((mesh k-ctr D i)^2/2)+|s*((xx D k i:ℝ)/540)|)+3e-28 := by
    rw [ha,hL2]; exact hL.row _ hk.2
  have hms := hs.mass i v hv
  have htl := hs.tail i v hv
  have key : ∀ {S Λ τ : ℝ}, 0 ≤ S → S ≤ 0.2701 → (∀ j, |os D v i j| ≤ S) → 1 ≤ Λ → Λ ≤ 4.7 → (4*S)^20 ≤ Λ → 0 ≤ τ → D.amp i 20 v ≤ τ*D.amp i 0 v →
      2^16*((xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4) ≤ Kk τ S Λ ((xx D k i:ℝ)/135) := by
    intro S Λ τ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    have := kept_bd (K:=Kc D i) (m:=ms D v i) (o:=os D v i) (S:=S) (Λ:=Λ) (τ:=τ) (L:=mesh k-ctr D i) (x:=s*((xx D k i:ℝ)/540)) (s:=s) (d:=fun n => (t (xx D k i) n:ℝ)/2^104)
      (a:=fun n => aeval v (P i n)/2^104) (Kc_pos i).le (fun j => (h.pos i j).le) a₁ a₂ a₃ hx (by rw [hd,div_le_iff₀ (by norm_num)]; linarith) hs₁ (by rw [ha]) row
      (fun n hn => by rw [←amp_mom]; exact hL.mom i n hn v hv) (pow_lam a₁ a₄ a₆) (by rw [←amp_mom]; exact hms.2) (by rw [←amp_mom,←amp_mom]; exact a₈) a₅ a₇
    rw [hd] at this
    rw [kept_val hL hk,kept_val hL hk]
    exact this
  rw [er,if_pos hk]
  split_ifs with e
  · exact key (S:=0.2701) (by norm_num) le_rfl (fun j => (os_le hs hv i j).trans (So_le i)) (by norm_num) le_rfl (by norm_num) (by norm_num) htl.1
  · exact key (S:=0.2001) (by norm_num) (by norm_num) (fun j => (hs.off i _ v (node_le j) hv).2 e) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((htl.2 e).trans (le_of_eq (by norm_num)))
omit hL in
open scoped Classical in
/-- an omitted cell -/
theorem omit_er {i : Fin (m+1)} (hk : ¬Kept D j k i) :
    2^16*((xx D k i/135+12.3)*wx D (mesh k) v i 0) ≤ er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have h₁ := (wx_two hs hv h i (mesh k)).2
  have h₂ := (hs.mass i v hv).2
  rw [dist k i,←sq_abs,dist k i,exp_add] at h₁
  rw [er,if_neg hk,To]
  have e : So i = (if End i then (0.2701:ℝ) else 0.2001) := rfl
  rw [←e]
  set x := (xx D k i:ℝ)/135
  have hx : 0 ≤ x := by positivity
  have h₃ : wx D (mesh k) v i 0 ≤ exp (-(x^2/2))*exp (So i*x)*(8.001/2^16) := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  calc 2^16*((x+12.3)*wx D (mesh k) v i 0) ≤ 2^16*((x+12.3)*(exp (-(x^2/2))*exp (So i*x)*(8.001/2^16))) := by gcongr
    _ = _ := by ring
end
end B
end PanPlan
end
end

/- Source module: B11 -/
@[expose] public section

/-! Lane B, part 11: **the two claims on a mesh point** for the real sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian (unitFactor)
namespace B
variable {m : ℕ} {D : Desc m} {t : ℕ → ℕ → ℕ} {P : Fin (m+1) → ℕ → ℤ[X]}

section
open scoped Classical
theorem pt (hs : Sizes D) (hT : Tame D) {j k hm : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : At D v) {w d : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) :
    PtD D j k (bt D hm) w d (massAt D hm (mesh k) v) where
  w₀ := hw₀
  w := hw
  β₀ i := (bt_pos hm i).le
  ratio i i' l hl := by
    have h₁ : (2:ℝ)^(D.sh i') ≤ 2^(D.sh i)*2^l := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) hl
    unfold bt
    rw [div_div,div_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2^hm*2^16 by positivity)
    linarith
  Δ₀ i := by positivity
  mass i := by
    have h₁ := (wx_two hs hv h i (mesh k)).1
    have h₂ := (hs.mass i v hv).1
    rw [dist k i,←sq_abs,dist k i] at h₁
    refine le_trans ?_ (mass_cell h (hm:=hm) i)
    have e : (if End i then (0.2701:ℝ) else 0.2001) = So i := rfl
    rw [e]
    set x := (xx D k i:ℝ)/135
    have h₃ : exp (-(x^2/2)-So i*x)*(0.187/2^16) ≤ wx D (mesh k) v i 0 := (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans h₁
    have e' : -(x^2/2+So i*x) = -(x^2/2)-So i*x := by ring
    rw [e',bt]
    calc 0.187*(2^hm/2^(D.sh i)/2^16*exp (-(x^2/2)-So i*x)) = 2^hm/2^(D.sh i)*(exp (-(x^2/2)-So i*x)*(0.187/2^16)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  near i hi := by
    rw [div_le_iff₀ (by norm_num)]
    have : (xx D k i:ℝ) ≤ 1600 := by exact_mod_cast hi.2
    linarith
  exl := hT.exl
end

theorem close (hs : Sizes D) (hT : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) :
    |(D.F v).grid (mesh k)-mesh k| ≤ 12 := by
  obtain ⟨p,-,p₁,p₂,-⟩ := nearest hT hj h₀ h₁
  refine grid_close hs hv h (n:=p) ⟨?_,fun i => ⟨?_,fun hi => ?_⟩,hT.exl p⟩
  · rw [dist]; exact div_le_div_of_nonneg_right (by exact_mod_cast p₁) (by norm_num)
  · rw [dist,dist]
    have : (xx D k p:ℝ)/135 ≤ xx D k i/135 := div_le_div_of_nonneg_right (by exact_mod_cast (p₂ i).1) (by norm_num)
    linarith
  · rw [dist] at hi ⊢; rw [dist]
    by_cases e : i = p
    · subst e
      have : (xx D k i:ℝ)/135 ≤ 1361/135 := div_le_div_of_nonneg_right (by exact_mod_cast p₁) (by norm_num)
      linarith
    rcases (p₂ i).2 e with q | q
    · have : (xx D k p:ℝ)/135+880/135 ≤ xx D k i/135 := by exact_mod_cast le_cast q
      linarith
    · have : (xx D k i:ℝ)/135 ≤ 1200/135 := div_le_div_of_nonneg_right (by exact_mod_cast q) (by norm_num)
      linarith

/-- the numbers of the test, as sums over all cells -/
def Ts (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (hm j k : ℕ) (v : ℝ) : ℝ := ∑ i, 2^hm/2^(D.sh i)*Tk D t P j k v i 0
def Ns (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (hm j k : ℕ) (v : ℝ) : ℝ :=
  ∑ i, 2^hm/2^(D.sh i)*(4*D.C i*Tk D t P j k v i 0+135*Tk D t P j k v i 1)

theorem wx_one (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) : |wx D y v i 1| ≤ 4*0.2701*wx D y v i 0 := by
  rw [wx,wx,wex,wex,abs_mul,abs_of_pos (Kc_pos i),mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) (Kc_pos i).le
  have h₀ : 0 ≤ ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2)) := mul_nonneg (h.pos i j).le (exp_pos _).le
  rw [abs_mul,abs_of_nonneg h₀,pow_one,pow_zero,mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [(os_le hs hv i j).trans (So_le i)]

section
variable (hs : Sizes D) (hL : Lit D t P) (hT : Tame D) {j k hm : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {v : ℝ} (hv : |v| ≤ 1) (h : At D v)
include hs hL hT hj h₀ h₁ hv h
open scoped Classical in
theorem equation_le : |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| ≤
    ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have hc := close hs hT hj h₀ h₁ hv h
  have ez := exact_zero h (hm:=hm) (y:=mesh k)
  have e : Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v = ∑ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid (mesh k))*(Tk D t P j k v i 0-wx D (mesh k) v i 0)+
      (Tk D t P j k v i 1-wx D (mesh k) v i 1)/4) := by
    rw [←sub_zero (Ns D t P hm j k v/540-_),←ez,Ns,Ts,sum_div,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold ctr; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hb : bt D hm i = 2^hm/2^(D.sh i)/2^16 := rfl
  have hp : (0:ℝ) ≤ 2^hm/2^(D.sh i) := by positivity
  rw [abs_mul,abs_of_nonneg hp,hb,div_mul_eq_mul_div (2^hm/2^(D.sh i):ℝ) (2^16),mul_div_assoc (2^hm/2^(D.sh i):ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hG : |ctr D i-(D.F v).grid (mesh k)| ≤ xx D k i/135+12 := by
    have := abs_sub_le (ctr D i) (mesh k) ((D.F v).grid (mesh k))
    rw [abs_sub_comm (ctr D i) (mesh k),dist,abs_sub_comm (mesh k) ((D.F v).grid (mesh k))] at this
    linarith
  have a₁ : |(ctr D i-(D.F v).grid (mesh k))*(Tk D t P j k v i 0-wx D (mesh k) v i 0)+(Tk D t P j k v i 1-wx D (mesh k) v i 1)/4| ≤
      (xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact add_le_add (mul_le_mul_of_nonneg_right hG (abs_nonneg _)) le_rfl
  refine (mul_le_mul_of_nonneg_left a₁ (by positivity)).trans ?_
  by_cases hk : Kept D j k i
  · exact kept_er hs hL hv h hk
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (omit_er hs hv h hk)
    have e₀ : ∀ q, Tk D t P j k v i q = 0 := fun q => if_neg hk
    have a₂ := wx_one hs hv h i (mesh k)
    have a₃ := wx_nonneg h (y:=mesh k) i
    rw [e₀,e₀,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg a₃]
    linarith
theorem equation (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) : gauss (mesh k-(D.F v).r i z)*|Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| ≤
    1.5e-15*exp (-|mesh k-(D.F v).r i z|)*massAt D hm (mesh k) v := by
  classical
  have e := equation_le (hm:=hm) hs hL hT hj h₀ h₁ hv h
  set d := mesh k-(D.F v).r i z with hd
  have hg : 0 ≤ gauss d := (gauss_le d).1
  have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=gauss d*exp |d|) (d:=|d|) (by positivity) weight_le) ⟨i,by
    have := dist_lo hs hv hz i (y:=mesh k)
    rw [dist] at this; linarith⟩
  have b' := (mul_le_mul_of_nonneg_left e (show 0 ≤ gauss d*exp |d| by positivity)).trans b
  have hE := exp_pos (-|d|)
  have h₃ := mul_le_mul_of_nonneg_left b' hE.le
  have h₄ : exp (-|d|)*exp |d| = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  calc gauss d*|Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v|
      = exp (-|d|)*(gauss d*exp |d| * |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v|) := by linear_combination -gauss d * |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| * h₄
    _ ≤ _ := h₃
    _ = _ := by ring

omit hT hj h₀ h₁ in
/-- the error of the nearest cell relative to its own mass -/
theorem own_mass {p : Fin (m+1)} (hk : Kept D j k p) (h' : xx D k p ≤ 1361) : |Tk D t P j k v p 0-wx D (mesh k) v p 0| ≤ 9e-4*wx D (mesh k) v p 0 := by
  have hx := mesh_sub (D:=D) k p
  have hs₁ := sg_or (D.C p) k
  set s := ((Pan.sg (D.C p) k:ℤ):ℝ) with hsd
  set x := (xx D k p:ℝ)/540 with hxd
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ 2.5204 := by
    rw [hxd,div_le_iff₀ (by norm_num)]
    have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast h'
    linarith
  have ha : |s*x| = x := by
    rw [abs_mul,abs_of_nonneg hx₀]
    rcases hs₁ with e | e <;> rw [e] <;> simp
  have hd : |mesh k-ctr D p| = 4*x := by rw [dist k p,hxd]; ring
  have hL2 : (mesh k-ctr D p)^2/2 = 8*x^2 := by rw [←sq_abs,hd]; ring
  have row : ∑ n ∈ Finset.range 20, |(t (xx D k p) n:ℝ)/2^104-exp (-((mesh k-ctr D p)^2/2))*|s*x|^n/n.factorial| ≤ 1e-23*exp (-(8*x^2)+x)+3e-28 := by
    have := hL.row _ hk.2
    rw [ha,hL2,show 8*x^2 = (xx D k p:ℝ)^2/36450 by rw [hxd]; ring]; exact this
  have c := cell_error (K:=Kc D p) (m:=ms D v p) (o:=os D v p) (S:=0.2701) (Λ:=4.7) (L:=mesh k-ctr D p) (x:=s*x) (s:=s) (d:=fun n => (t (xx D k p) n:ℝ)/2^104)
    (a:=fun n => aeval v (P p n)/2^104) (q:=0) (Kc_pos p).le (fun j => (h.pos p j).le) (fun j => (os_le hs hv p j).trans (So_le p)) hx hs₁ (by rw [ha]) row
    (fun n hn => by rw [←amp_mom]; exact hL.mom p n hn v hv) (pow_lam (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  rw [ha,hL2,←amp_mom,←amp_mom] at c
  rw [kept_val hL hk]
  refine c.trans ?_
  have w := (wx_two hs hv h p (mesh k)).1
  have hS := So_le p
  rw [hd,hL2] at w
  have a₀ := (hs.mass p v hv).1
  have a₂₀ := (hs.tail p v hv).1
  have p20 : 0 ≤ D.amp p 20 v := by rw [amp_mom]; exact mom_even (Kc_pos p).le (fun j => (h.pos p j).le) (by decide)
  set A := D.amp p 0 v
  set g := exp (-(8*x^2)) with hg
  have hg₀ : 0 < g := exp_pos _
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) a₀
  have ex : exp x ≤ 21 := (exp_le_exp.mpr (by norm_num; linarith : x ≤ ((3:ℕ):ℝ)*1)).trans (by
    rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num))
  have e3 : exp (-3) ≥ 0.049 := by
    have : exp (3:ℝ) ≤ 20.1 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ)*1 by norm_num,exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
    rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) this)
  have g1 : g*0.049 ≤ exp (-(8*x^2)-So p*(4*x)) := by
    rw [show -(8*x^2)-So p*(4*x) = -(8*x^2)+-(So p*(4*x)) by ring,exp_add]
    refine mul_le_mul_of_nonneg_left (e3.le.trans (exp_le_exp.mpr ?_)) hg₀.le
    nlinarith [So_pos p]
  have g2 : (3.4e-24:ℝ) ≤ exp (-(8*x^2)-So p*(4*x)) := by
    have : exp (-((54:ℕ):ℝ)) ≤ exp (-(8*x^2)-So p*(4*x)) := exp_le_exp.mpr (by push_cast; nlinarith [So_pos p])
    refine le_trans ?_ this
    rw [exp_neg]
    refine le_trans ?_ (inv_anti₀ (exp_pos _) (exp_nat_le 54))
    norm_num
  set E := exp (-(8*x^2)-So p*(4*x))
  have q₁ : Pm x 0 ≤ 21/2^57 := by
    have : Pm x 0 ≤ (∑ n ∈ Finset.range 20, x^n/n.factorial)*(1/2^57) := by
      rw [Pm,sum_mul]; exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (momErr_le (by have := Finset.mem_range.mp hn; omega)) (by positivity)
    refine this.trans ?_
    have := (Real.sum_le_exp_of_nonneg hx₀ 20).trans ex
    linarith
  have q₂ : x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x) ≤ 1e-9 := by
    have e₂₀ : ((Nat.factorial 20:ℕ):ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
    have : exp (4*0.2701*x) ≤ 20.1 := by
      refine (exp_le_exp.mpr (by norm_num; linarith : 4*0.2701*x ≤ ((3:ℕ):ℝ)*1)).trans ?_
      rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
    rw [e₂₀]
    exact (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₀ hx₁ 20) (by norm_num)) this (exp_pos _).le (by positivity)).trans (by norm_num)
  have e₁ : exp (-(8*x^2)+x) = g*exp x := exp_add _ _
  rw [e₁]
  have hR : 0 ≤ x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x) := by positivity
  have r₁ : g*Pm x 0 ≤ 2e-9*(g*0.049*A) := by
    have : 21/2^57 ≤ 2e-9*0.049*A*(1:ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₀ (by norm_num)) (by norm_num)); norm_num
    have := mul_le_mul_of_nonneg_left (q₁.trans this) hg₀.le
    linarith
  have r₂ : 4.7*A+1/2^57 ≤ 4.8*A := by
    have : (1:ℝ)/2^57 ≤ 0.1*(0.187/2^16) := by norm_num
    linarith
  have r₃ : (1e-23*(g*exp x)+3e-28)*(4.7*A+1/2^57) ≤ (1e-23*(g*21)+3e-28)*(4.8*A) := by gcongr
  have r₄ : g*(x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x))*(4*0.2701)^0*D.amp p 20 v ≤ g*1e-9*(1*(1.001/24*A)) := by
    rw [pow_zero,mul_one,one_mul]; gcongr
  have r₅ : g*0.049*A ≤ E*A := mul_le_mul_of_nonneg_right g1 hA.le
  have r₆ : 3.4e-24*A ≤ E*A := mul_le_mul_of_nonneg_right g2 hA.le
  have : 9e-4*(E*A) ≤ 9e-4*wx D (mesh k) v p 0 := mul_le_mul_of_nonneg_left w (by norm_num)
  refine le_trans ?_ this
  have hgA : 0 < g*A := mul_pos hg₀ hA
  linarith

open scoped Classical in
theorem mass_le : |Ts D t P hm j k v-massAt D hm (mesh k) v| ≤ 1e-3*massAt D hm (mesh k) v := by
  obtain ⟨p,p₀,p₁,p₂,p₃⟩ := nearest hT hj h₀ h₁
  have hM := tot_pos h (mesh k)
  set M := massAt D hm (mesh k) v with hMd
  have M₀ : 0 ≤ M := by rw [hMd,massAt_eq]; exact mul_nonneg (mul_nonneg (by positivity) K5_pos.le) hM.le
  -- the error of a cell in the mass
  have cell : ∀ i, |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := fun i => by
    have hp : (0:ℝ) ≤ 2^hm/2^(D.sh i) := by positivity
    have hb : bt D hm i = 2^hm/2^(D.sh i)/2^16 := rfl
    rw [abs_mul,abs_of_nonneg hp,hb,div_mul_eq_mul_div (2^hm/2^(D.sh i):ℝ) (2^16),mul_div_assoc (2^hm/2^(D.sh i):ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hx : (0:ℝ) ≤ xx D k i/135 := by positivity
    by_cases hk : Kept D j k i
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (kept_er hs hL hv h hk)
      have a := abs_nonneg (Tk D t P j k v i 0-wx D (mesh k) v i 0)
      have b := abs_nonneg (Tk D t P j k v i 1-wx D (mesh k) v i 1)
      have := mul_nonneg hx a
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (omit_er hs hv h hk)
      have a := wx_nonneg h (y:=mesh k) i
      rw [show Tk D t P j k v i 0 = 0 from if_neg hk,zero_sub,abs_neg,abs_of_nonneg a]
      have := mul_nonneg hx a
      linarith
  have e : Ts D t P hm j k v-M = ∑ i, 2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0) := by
    rw [hMd,mass_sum,Ts,←sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rcases p₃ with p₃ | p₃
  · -- an inner point: the weighted budget with a signal at distance 4.2
    have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(4.2-1)^2/2)) (d:=4.2) (by positivity) le_rfl) ⟨p,by
      have : (xx D k p:ℝ) ≤ 600 := by exact_mod_cast p₃
      rw [div_le_iff₀ (by norm_num)]; linarith⟩
    have w₁ : (1e-3:ℝ) ≤ 0.39895*exp (0.5-(4.2-1)^2/2) := by
      have : exp (-((5:ℕ):ℝ)) ≤ exp (0.5-(4.2-1)^2/2) := exp_le_exp.mpr (by norm_num)
      have h₅ : (0.0067:ℝ) ≤ exp (-((5:ℕ):ℝ)) := by
        rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) (exp_nat_le 5))
      linarith
    refine (sum_le_sum fun i _ => cell i).trans ?_
    set S := ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i
    have hS : 0 ≤ S := (sum_nonneg fun i _ => abs_nonneg _).trans (sum_le_sum fun i _ => cell i)
    have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
    linarith
  · -- outside of all centres
    by_cases p₄ : xx D k p ≤ 600
    · have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(4.2-1)^2/2)) (d:=4.2) (by positivity) le_rfl) ⟨p,by
        have : (xx D k p:ℝ) ≤ 600 := by exact_mod_cast p₄
        rw [div_le_iff₀ (by norm_num)]; linarith⟩
      have w₁ : (1e-3:ℝ) ≤ 0.39895*exp (0.5-(4.2-1)^2/2) := by
        have : exp (-((5:ℕ):ℝ)) ≤ exp (0.5-(4.2-1)^2/2) := exp_le_exp.mpr (by norm_num)
        have h₅ : (0.0067:ℝ) ≤ exp (-((5:ℕ):ℝ)) := by
          rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) (exp_nat_le 5))
        linarith
      refine (sum_le_sum fun i _ => cell i).trans ?_
      set S := ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i
      have hS : 0 ≤ S := (sum_nonneg fun i _ => abs_nonneg _).trans (sum_le_sum fun i _ => cell i)
      have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
      linarith
    have q := pt (j:=j) (k:=k) (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(1-1)^2/2)) (d:=1) (by positivity) le_rfl
    have w₁ : (0.39:ℝ) ≤ 0.39895*exp (0.5-(1-1)^2/2) := by
      have : (1:ℝ) ≤ exp (0.5-(1-1)^2/2) := one_le_exp (by norm_num)
      linarith
    have oth : ∀ i, i ≠ p → |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ 1e-15*M := fun i hi => by
      have hfar : 1600 < xx D k i := by rcases p₃ i hi with a | a <;> omega
      have hk : ¬Kept D j k i := fun hk => by have := hk.2; omega
      have hD := far_cast hfar
      have b : 0.39895*exp (0.5-(1-1)^2/2)*(bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i) ≤ 2.5e-16*M := by
        rcases p₃ i hi with ⟨a,a'⟩ | a
        · have hS : Step ((xx D k p:ℝ)/135) ((xx D k i:ℝ)/135) 13.8629438 := Or.inr ⟨by exact_mod_cast le_cast a,le_rfl⟩
          exact scale q (er_omit q.Δ₀ hk) (omit_next q.w₀ (q.β₀ i) (q.Δ₀ p) hS hD q.w (q.via i p a' (by norm_num) (S_le p)))
        · exact (q.behind (k:=p) (by exact_mod_cast le_cast a) hk).trans (mul_le_mul_of_nonneg_right (by norm_num) M₀)
      have hS := (abs_nonneg _).trans (cell i)
      have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
      linarith [cell i]
    have own : |2^hm/2^(D.sh p)*(Tk D t P j k v p 0-wx D (mesh k) v p 0)| ≤ 9e-4*M := by
      have hp : (0:ℝ) ≤ 2^hm/2^(D.sh p) := by positivity
      rw [abs_mul,abs_of_nonneg hp]
      have a := mul_le_mul_of_nonneg_left (own_mass hs hL hv h p₀ p₁) hp
      have b := mass_cell h (hm:=hm) (y:=mesh k) p
      linarith
    have hs' : ∀ i, |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ ((if i.val = p.val then 9e-4 else 0)+1e-15)*M := fun i => by
      by_cases hi : i = p
      · subst hi; rw [if_pos rfl]; linarith
      · rw [if_neg fun e => hi (Fin.ext e)]; linarith [oth i hi]
    refine (sum_le_sum fun i _ => hs' i).trans ?_
    rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have a := sum_one (n:=m+1) (c:=9e-4) (by norm_num) p.val
    have b : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (by have := hT.two.2; omega : m+1 ≤ 13)
    refine mul_le_mul_of_nonneg_right ?_ M₀
    linarith
end
end B
end PanPlan
end
end
