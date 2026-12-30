/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W19Real
public import WitsBenchmark.W19Eval
public import Mathlib.Analysis.Real.Pi.Bounds



/- Source module: W19Moment -/
@[expose] public section

/-! The moments of a cell computed by `moments` contain the real moments. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L} {e : ℕ}

/-- Consecutive members of a list of values. -/
def HasL (S : Shape) (M : Marks S.L) (e : ℕ) : (ℕ → ℝ) → List Q → Prop
  | _,[] => True
  | x,P::l => Mem S M e (x 0) P ∧ HasL S M e (fun n => x (n+1)) l

theorem HasL.drop {x : ℕ → ℝ} {l : List Q} (h : HasL S M e x l) (m : ℕ) :
    HasL S M e (fun n => x (n+m)) (l.drop m) := by
  induction m generalizing x l with
  | zero => simpa using h
  | succ m ih =>
    cases l with
    | nil => simp [HasL]
    | cons P l =>
      have hh := ih h.2
      simpa [add_assoc,add_comm,add_left_comm] using hh

theorem HasL.take {x : ℕ → ℝ} {l : List Q} (h : HasL S M e x l) (m : ℕ) :
    HasL S M e x (l.take m) := by
  induction m generalizing x l with
  | zero => simp [HasL]
  | succ m ih =>
    cases l with
    | nil => simp [HasL]
    | cons P l => exact ⟨h.1,ih h.2⟩

theorem floor_div (a : ℤ) {N : ℕ} (hN : 0 < N) :
    |(a:ℝ)/(N:ℝ) - ((a/(N:ℤ):ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℤ) < N := by exact_mod_cast hN
  have h₁ := Int.mul_ediv_add_emod a (N:ℤ)
  have h₂ := Int.emod_nonneg a hp.ne'
  have h₃ := Int.emod_lt_of_pos a hp
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  have he : (a:ℝ)/(N:ℝ) - ((a/(N:ℤ):ℤ):ℝ) = ((a%(N:ℤ):ℤ):ℝ)/(N:ℝ) := by
    rw [div_sub' hq.ne',div_left_inj' hq.ne']
    have : (a:ℝ) = (N:ℝ)*((a/(N:ℤ):ℤ):ℝ)+((a%(N:ℤ):ℤ):ℝ) := by exact_mod_cast h₁.symm
    linarith
  rw [he,abs_of_nonneg (div_nonneg (by exact_mod_cast h₂) hq.le),div_le_one hq]
  exact_mod_cast h₃.le

theorem ONE_real : ((ONE:ℕ):ℝ) = 2^56 := by norm_num [ONE]
theorem ONE_int : ((ONE:ℕ):ℤ) = 2^56 := by norm_num [ONE]

theorem coefP_ok (r0 : ℤ) (l : ℕ) :
    |((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^56 - (coefP r0 l:ℝ)| ≤ 1 := by
  have hN : 0 < l.factorial*2^(10*l) := by positivity
  have h := floor_div (r0^l*(ONE:ℤ)) hN
  have he : ((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^56 =
      ((r0^l*(ONE:ℤ):ℤ):ℝ)/((l.factorial*2^(10*l):ℕ):ℝ) := by
    rw [ONE_int]
    push_cast
    rw [div_pow,←pow_mul]
    field_simp
    rw [show (72057594037927936:ℝ) = 2^56 by norm_num]
  rw [he]
  exact h

/-- A value times a coefficient that is known at scale `2^56`. -/
theorem Mem.coef {x c : ℝ} {P : Q} (h : Mem S M 56 x P) {k : ℤ} (hc : |c*2^56-k| ≤ 1) :
    Mem S M 112 (c*x) ((P.times k).pad P.mag) := by
  have h₁ : Mem S M 112 (k*x/2^56) (P.times k) := by
    obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
    refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
    have he : (k:ℝ)*x/2^56*2^112 = k*x*2^56 := by ring
    rwa [he]
  refine h₁.weaken ?_
  have he : c*x*2^112 - (k:ℝ)*x/2^56*2^112 = (c*2^56-k)*(x*2^56) := by ring
  rw [he,abs_mul]
  calc
    _ ≤ 1*(P.mag:ℝ) := mul_le_mul hc h.mag (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem zeroQ_ok (S : Shape) (M : Marks S.L) (e : ℕ) : Mem S M e 0 zeroQ :=
  Mem.const S M e (by simp)

theorem dotP_ok (r0 : ℤ) {x : ℕ → ℝ} {m : List Q} (h : HasL S M 56 x m) (l : ℕ) :
    Mem S M 112 (∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+i)/((l+i).factorial:ℝ) * x i)
      (dotP r0 l m) := by
  induction m generalizing x l with
  | nil => simpa [dotP] using zeroQ_ok S M 112
  | cons P m ih =>
    have h₁ := h.1.coef (coefP_ok r0 l)
    have h₂ := ih h.2 (l+1)
    have h₃ := h₁.add h₂
    rw [List.length_cons,sum_range_succ',add_comm]
    have he : ∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+(i+1))/((l+(i+1)).factorial:ℝ) * x (i+1) =
        ∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+1+i)/((l+1+i).factorial:ℝ) * x (i+1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show l+(i+1) = l+1+i by omega]
    rw [he]
    exact h₃

theorem tailN_ok {y E : ℝ} {yN EN : ℕ} (n : ℕ) (hy : 0 ≤ y) (hE : 0 ≤ E) (h₁ : y*2^56 ≤ yN)
    (h₂ : E*2^56 ≤ EN) : y^n/(n.factorial:ℝ)*E*2^56 ≤ tailN n yN EN := by
  have hN : 0 < n.factorial*2^(56*n) := by positivity
  have h₃ : y^n/(n.factorial:ℝ)*E*2^56 ≤ ((yN^n*EN:ℕ):ℝ)/((n.factorial*2^(56*n):ℕ):ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hN)]
    push_cast
    have h₄ : (y*2^56)^n*(E*2^56) ≤ (yN:ℝ)^n*EN :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n) h₂ (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h₄
    rw [mul_pow,←pow_mul]
    field_simp
  refine h₃.trans ?_
  unfold tailN
  have h₄ := (Nat.lt_div_mul_add (a:=yN^n*EN) (b:=n.factorial*2^(56*n)) hN).le
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  have h₅ : ((yN^n*EN:ℕ):ℝ) ≤ ((yN^n*EN/(n.factorial*2^(56*n)):ℕ):ℝ)*((n.factorial*2^(56*n):ℕ):ℝ)+
      ((n.factorial*2^(56*n):ℕ):ℝ) := by exact_mod_cast h₄
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact h₅

/-- Rounded-up product at scale `2^56`. -/
theorem up_mul {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x*2^56 ≤ a) (h₂ : y*2^56 ≤ b) :
    x*y*2^56 ≤ ((a*b/ONE+1:ℕ):ℝ) := by
  have hN : 0 < ONE := by unfold ONE; positivity
  have h₃ := (Nat.lt_div_mul_add (a:=a*b) (b:=ONE) hN).le
  have h₄ : ((a*b:ℕ):ℝ) ≤ ((a*b/ONE:ℕ):ℝ)*2^56+2^56 := by
    have : ((a*b:ℕ):ℝ) ≤ ((a*b/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₃
    rw [ONE_real] at this
    exact this
  have h₅ : (x*2^56)*(y*2^56) ≤ (a:ℝ)*b := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
  push_cast at h₄ ⊢
  have hp : (0:ℝ) < 2^56 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  calc
    x*y*2^56*2^56 = (x*2^56)*(y*2^56) := by ring
    _ ≤ _ := h₅
    _ ≤ _ := h₄
    _ = _ := by ring

/-- The real data of one cell and what the stored numbers say about them. -/
structure CellOK (S : Shape) (M : Marks S.L) (MS : ℕ) (C : Cell) (U τ : ℝ)
    (ω β : Fin 48 → ℝ) : Prop where
  U : Mem S M 56 U C.U
  tau : Mem S M 56 τ C.tau
  mu : HasL S M 56 (fun m => ∑ k, ω k * (4*β k)^m) C.mu
  len : C.mu.length = MS+5
  pos : ∀ k, 0 ≤ ω k
  b : ∀ k, |β k| *2^56 ≤ C.b
  w0 : (∑ k, ω k)*2^56 ≤ C.w0

theorem expU_ok {y : ℝ} {a : ℕ} (h : y*2^56 ≤ a) : Real.exp y * 2^60 ≤ expU a := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hy : y ≤ (a:ℝ)/2^56 := by rwa [le_div_iff₀ hp]
  unfold expU
  cases ha : Nat.ble a (2^62)
  · have h₁ : y ≤ ((a/ONE+1:ℕ):ℝ) := by
      refine hy.trans ?_
      have h₂ := (Nat.lt_div_mul_add (a:=a) (b:=ONE) (by unfold ONE; positivity)).le
      have h₃ : (a:ℝ) ≤ ((a/ONE:ℕ):ℝ)*2^56+2^56 := by
        have : (a:ℝ) ≤ ((a/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₂
        rw [ONE_real] at this
        exact this
      rw [div_le_iff₀ hp]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right (exp_nat h₁) (by positivity)).trans (le_of_eq ?_)
    simp only [cond_false]
    push_cast
    rw [pow_add]
  · have h₀ : |((a:ℤ):ℝ)| ≤ 2^62 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.le_of_ble_eq_true ha
    have h₁ := (expI_ok h₀).2
    simp only [cond_true]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) h₁
    simpa using hy

/-- Move the constant term. -/
theorem Mem.move {x : ℝ} {P : Q} (h : Mem S M e x P) (k : ℤ) :
    Mem S M e (x-k/2^e) ⟨P.a-k,P.b,P.c,P.w,P.z,P.r⟩ := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (x-(k:ℝ)/2^e)*2^e - (((P.a-k:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g) =
      x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g) := by
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^e ≠ 0)]
    push_cast
    ring
  change |(x-(k:ℝ)/2^e)*2^e - (((P.a-k:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g)| ≤ _
  rw [he]
  exact h₅

theorem Mem.half (hS : S.Fits) {x : ℝ} {P : Q} (h : Mem S M e x P) : Mem S M e (x/2) (half S P) := by
  have := h.scale hS (by have := hS.wide; omega : 1 ≤ S.F.k) 1
  have he : x*(((1:ℤ):ℝ)/2^1) = x/2 := by push_cast; ring
  rwa [he] at this
theorem Mem.quarter (hS : S.Fits) {x : ℝ} {P : Q} (h : Mem S M e x P) :
    Mem S M e (x/4) (quarter S P) := by
  have := h.scale hS (by have := hS.wide; omega : 2 ≤ S.F.k) 1
  have he : x*(((1:ℤ):ℝ)/2^2) = x/4 := by push_cast; ring
  rwa [he] at this
theorem Mem.times' (hS : S.Fits) (hs : S.s = 56) {x y : ℝ} {P R : Q} (h : Mem S M 56 x P)
    (h' : Mem S M 56 y R) : Mem S M 56 (x*y) (S.mul P R) := by
  have := Mem.mul hS (hs ▸ h) (hs ▸ h')
  rwa [hs] at this

/-- Real moments of a cell. -/
noncomputable def cellP (ω β : Fin 48 → ℝ) (R : ℝ) (s : ℕ) : ℝ :=
  ∑ k, ω k * Real.exp (R*β k) * β k^s

theorem moments_ok (hS : S.Fits) (hs : S.s = 56) {MS : ℕ} {C : Cell} {U τ : ℝ} {ω β : Fin 48 → ℝ}
    (hC : CellOK S M MS C U τ ω β) {R : ℝ} {Rq : Q} (hR : Mem S M 56 R Rq) :
    Mem S M 56 (cellP ω β R 0) (moments S MS C Rq).1 ∧
    Mem S M 56 (cellP ω β R 1) (moments S MS C Rq).2.1 ∧
    Mem S M 56 (cellP ω β R 2) (moments S MS C Rq).2.2 := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h56 : 56 ≤ S.F.k := by have := hS.wide; omega
  set r0 : ℤ := (Rq.a+2^47) >>> 48 with hr0
  set r : ℝ := (r0:ℝ)/2^10 with hr
  set d : ℝ := (R-(r0:ℝ)/2^8)/4 with hd
  set b : ℝ := (C.b:ℝ)/2^56 with hb
  have hb₀ : 0 ≤ b := by positivity
  have hβ : ∀ k, |4*β k| ≤ 4*b := fun k => by
    have := hC.b k
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rwa [hb,le_div_iff₀ hp]
  have hRd : R = 4*(r+d) := by rw [hr,hd]; ring
  -- the shifted argument
  have he : Mem S M 56 d (quarter S ⟨Rq.a-r0*2^48,Rq.b,Rq.c,Rq.w,Rq.z,Rq.r⟩) := by
    have h₁ := (hR.move (r0*2^48)).quarter hS
    have h₂ : (R-((r0*2^48:ℤ):ℝ)/2^56)/4 = d := by
      rw [hd]
      push_cast
      ring
    rwa [h₂] at h₁
  set eq := quarter S ⟨Rq.a-r0*2^48,Rq.b,Rq.c,Rq.w,Rq.z,Rq.r⟩ with heq
  -- the five sums
  let μ : ℕ → ℝ := fun m => ∑ k, ω k * (4*β k)^m
  let Z : ℕ → ℝ := fun m => ∑ l ∈ range (MS+1), r^l/(l.factorial:ℝ) * μ (l+m)
  have hZ : ∀ m ≤ 4, Mem S M 56 (Z m) (S.down 56 (dotP r0 0 ((C.mu.drop m).take (MS+1)))) := by
    intro m hm
    have h₁ := dotP_ok r0 ((hC.mu.drop m).take (MS+1)) 0
    have h₂ : ((C.mu.drop m).take (MS+1)).length = MS+1 := by
      rw [List.length_take,List.length_drop,hC.len]
      omega
    rw [h₂] at h₁
    simp only [zero_add] at h₁
    exact Mem.down hS h56 h₁
  -- the common remainder
  set rb := r0.natAbs*C.b/2^8+1 with hrb
  set q := 4*eq.mag*C.b/ONE+1 with hq
  set E := expU rb*expU q/2^64+1 with hE
  set t := (2*tailN (MS+1) rb E+tailN 3 q E)*C.w0/ONE+1 with ht
  have hy₁ : |r| *(4*b)*2^56 ≤ rb := by
    have h₁ : |r| *(4*b)*2^56 = ((r0.natAbs*C.b:ℕ):ℝ)/2^8 := by
      rw [hr,hb,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^10)]
      push_cast [natAbs_real]
      field_simp
      ring
    rw [h₁,hrb,div_le_iff₀ (by positivity)]
    have h₂ := (Nat.lt_div_mul_add (a:=r0.natAbs*C.b) (b:=2^8) (by positivity)).le
    have h₃ : ((r0.natAbs*C.b:ℕ):ℝ) ≤ ((r0.natAbs*C.b/2^8:ℕ):ℝ)*((2^8:ℕ):ℝ)+((2^8:ℕ):ℝ) := by
      exact_mod_cast h₂
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine h₃.trans (le_of_eq ?_)
    norm_num
  have hy₂ : |d| *(4*b)*2^56 ≤ q := by
    have h₁ : |d| *2^56 ≤ eq.mag := by
      have := he.mag
      rwa [abs_mul,abs_of_pos hp] at this
    have h₂ : (4*b)*2^56 ≤ ((4*C.b:ℕ):ℝ) := by
      rw [hb]
      push_cast
      rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
    have h₃ := up_mul (abs_nonneg d) (by positivity : (0:ℝ) ≤ 4*b) h₁ h₂
    refine h₃.trans (le_of_eq ?_)
    rw [hq]
    congr 3
    ring
  have hEE : Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b))*2^56 ≤ E := by
    have h₁ := expU_ok hy₁
    have h₂ := expU_ok hy₂
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
    have h₄ : Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b))*2^56 =
        (Real.exp (|r| *(4*b))*2^60)*(Real.exp (|d| *(4*b))*2^60)/2^64 := by ring
    rw [h₄,hE,div_le_iff₀ (by positivity)]
    have h₅ := (Nat.lt_div_mul_add (a:=expU rb*expU q) (b:=2^64) (by positivity)).le
    have h₆ : ((expU rb*expU q:ℕ):ℝ) ≤ ((expU rb*expU q/2^64:ℕ):ℝ)*((2^64:ℕ):ℝ)+((2^64:ℕ):ℝ) := by
      exact_mod_cast h₅
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    push_cast at h₆ ⊢
    linarith
  set EE := Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b)) with hEE'
  have hEE₀ : 0 ≤ EE := by positivity
  set T := ((|r| *(4*b))^(MS+1)/((MS+1).factorial:ℝ) + (|d| *(4*b))^3/6)*EE with hT
  have hT₀ : 0 ≤ T := by positivity
  have hTT : T*2^56 ≤ ((2*tailN (MS+1) rb E+tailN 3 q E:ℕ):ℝ) := by
    have h₁ := tailN_ok (MS+1) (by positivity : 0 ≤ |r| *(4*b)) hEE₀ hy₁ hEE
    have h₂ := tailN_ok 3 (by positivity : 0 ≤ |d| *(4*b)) hEE₀ hy₂ hEE
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]] at h₂
    have h₃ : T*2^56 = (|r| *(4*b))^(MS+1)/((MS+1).factorial:ℝ)*EE*2^56 +
        (|d| *(4*b))^3/6*EE*2^56 := by rw [hT]; ring
    have h₄ : (0:ℝ) ≤ (tailN (MS+1) rb E:ℕ) := Nat.cast_nonneg _
    rw [h₃]
    push_cast
    linarith
  have hW₀ : 0 ≤ ∑ k, ω k := sum_nonneg fun k _ => hC.pos k
  have ht₀ : T*(∑ k, ω k)*2^56 ≤ t := up_mul hT₀ hW₀ hTT hC.w0
  have hbb : b*2^56 ≤ C.b := by rw [hb,div_mul_cancel₀ _ hp.ne']
  have ht₁ : T*(∑ k, ω k)*b*2^56 ≤ ((t*C.b/ONE+1:ℕ):ℝ) :=
    up_mul (by positivity) hb₀ ht₀ hbb
  have ht₂ : T*(∑ k, ω k)*b*b*2^56 ≤ (((t*C.b/ONE+1)*C.b/ONE+1:ℕ):ℝ) :=
    up_mul (by positivity) hb₀ ht₁ hbb
  have hμ : μ 0 = ∑ k, ω k := by simp [μ]
  have key := fun s => moment_split ω (fun k => 4*β k) hC.pos hβ r d s (MS+1) taylor_exp
  have hP : ∀ s, ∑ k, ω k * Real.exp ((r+d)*(4*β k)) * (4*β k)^s = 4^s * cellP ω β R s := by
    intro s
    unfold cellP
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hRd,mul_pow]
    ring_nf
  have combine : ∀ s, s ≤ 2 → Mem S M 56 (Z s + d*(Z (s+1) + d/2*Z (s+2)))
      ((S.down 56 (dotP r0 0 ((C.mu.drop s).take (MS+1)))).add
        (S.mul eq ((S.down 56 (dotP r0 0 ((C.mu.drop (s+1)).take (MS+1)))).add
          (half S (S.mul eq (S.down 56 (dotP r0 0 ((C.mu.drop (s+2)).take (MS+1))))))))) := by
    intro s h
    have h₁ := (he.times' hS hs (hZ (s+2) (by omega))).half hS
    have h₂ := (hZ s (by omega)).add (he.times' hS hs ((hZ (s+1) (by omega)).add h₁))
    have h₃ : d*Z (s+2)/2 = d/2*Z (s+2) := by ring
    rwa [h₃] at h₂
  refine ⟨?_,?_,?_⟩
  · refine (combine 0 (by norm_num)).weaken ?_
    have h₁ : |4^0*cellP ω β R 0 - (Z 0 + d*(Z (0+1) + d/2*Z (0+2)))| ≤ ((4*b)^0*μ 0)*T := by
      have h := key 0
      simp only at h
      rw [hP 0] at h
      exact h
    rw [hμ] at h₁
    simp only [pow_zero,one_mul] at h₁
    rw [←sub_mul,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans ?_
    refine le_trans (le_of_eq ?_) ht₀
    ring
  · have h₀ := ((combine 1 (by norm_num)).quarter hS)
    refine h₀.weaken ?_
    have h₁ : |4^1*cellP ω β R 1 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2)))| ≤ ((4*b)^1*μ 0)*T := by
      have h := key 1
      simp only at h
      rw [hP 1] at h
      exact h
    rw [hμ] at h₁
    have h₂ : cellP ω β R 1 * 2^56 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2)))/4*2^56 =
        (4^1*cellP ω β R 1 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2))))*(2^56/4) := by ring
    rw [h₂,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56/4)]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) ht₁
    ring
  · have h₀ := (combine 2 (by norm_num)).scale hS (by have := hS.wide; omega : 4 ≤ S.F.k) 1
    refine h₀.weaken ?_
    have h₁ : |4^2*cellP ω β R 2 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2)))| ≤ ((4*b)^2*μ 0)*T := by
      have h := key 2
      simp only at h
      rw [hP 2] at h
      exact h
    rw [hμ] at h₁
    have h₂ : cellP ω β R 2 * 2^56 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2)))*(((1:ℤ):ℝ)/2^4)*2^56 =
        (4^2*cellP ω β R 2 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2))))*(2^56/16) := by push_cast; ring
    rw [h₂,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56/16)]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) ht₂
    ring

end W19
end

/- Source module: W19Data -/
@[expose] public section

/-! The real row quantities, and their form in terms of the cell moments. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Real content of a panel: node weights and signals of the cells, centres, reference logarithms,
the logarithms and signals of the two ends at each cut, and the lifts. -/
structure Data where
  C : ℕ
  W : ℕ → Fin 48 → ℝ
  u : ℕ → Fin 48 → ℝ
  U : ℕ → ℝ
  τ : ℕ → ℝ
  L : ℕ → Bool → ℝ
  v : ℕ → Bool → ℝ
  q : ℕ → ℕ → ℝ

namespace Data
noncomputable section
variable (D : Data)
def β (i : ℕ) (k : Fin 48) : ℝ := D.u i k - D.U i
def ω (i : ℕ) (k : Fin 48) : ℝ := D.W i k * Real.exp (-(D.β i k^2/2) - D.τ i)
/-- Density of a node, without the common normalizing factor. -/
def ν (y : ℝ) (i : ℕ) (k : Fin 48) : ℝ := D.W i k * Real.exp (-((y-D.u i k)^2/2))
def mass (y : ℝ) : ℝ := ∑ i ∈ range D.C, ∑ k, D.ν y i k
def mean (y : ℝ) : ℝ := (∑ i ∈ range D.C, ∑ k, D.ν y i k * (y-D.u i k)) / D.mass y
def column (y h : ℝ) (i : ℕ) : ℝ := ∑ k, ((h-(y-D.u i k))*(y-D.u i k)+1) * D.ν y i k
def side (y h : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  0.2 * Real.exp (-((y-D.v f e)^2/2)+D.L f e) * (h-(y-D.v f e))
/-- The displacement speed of column `c` at cut `f`, seen from cell `i`, times the Jacobian. -/
def speed (y J : ℝ) (f c i : ℕ) : ℝ :=
  (D.side y (D.mean y) f false - D.side y (D.mean y) f true +
    ∑ j ∈ range D.C, D.column y (D.mean y) j * (D.q j c - D.q i c)) / D.mass y * J

/-! With a common factor `exp T` removed. -/
def G (y T : ℝ) (i : ℕ) : ℝ := Real.exp (-((y-D.U i)^2/2) + D.τ i - T)
def P (y : ℝ) (i s : ℕ) : ℝ := cellP (D.ω i) (D.β i) (y-D.U i) s
def den (y T : ℝ) : ℝ := ∑ i ∈ range D.C, D.G y T i * D.P y i 0
def num (y T : ℝ) (w : ℕ) : ℝ :=
  ∑ i ∈ range D.C, D.G y T i * ((D.U w-D.U i) * D.P y i 0 - D.P y i 1)
def colT (y T h : ℝ) (i : ℕ) : ℝ :=
  D.G y T i * (D.P y i 0 + (h-(y-D.U i))*((y-D.U i)*D.P y i 0 - D.P y i 1) +
    ((y-D.U i)*D.P y i 1 - D.P y i 2))
def sideT (y T h : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  0.2 * Real.exp (-((y-D.v f e)^2/2)+D.L f e-T) * (h-(y-D.v f e))

theorem nu_eq (y T : ℝ) (i : ℕ) (k : Fin 48) : D.ν y i k =
    Real.exp T * (D.G y T i * (D.ω i k * Real.exp ((y-D.U i)*D.β i k))) := by
  have h : Real.exp (-((y-D.u i k)^2/2)) = Real.exp T *
      (Real.exp (-((y-D.U i)^2/2) + D.τ i - T) *
        (Real.exp (-(D.β i k^2/2) - D.τ i) * Real.exp ((y-D.U i)*D.β i k))) := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    unfold β
    ring
  unfold ν G ω
  rw [h]
  ring

theorem off_eq (y : ℝ) (i : ℕ) (k : Fin 48) : y-D.u i k = (y-D.U i)-D.β i k := by
  unfold β
  ring

theorem nu_sum (y T : ℝ) (i : ℕ) (a b c : ℝ) :
    ∑ k, D.ν y i k * (a + b*D.β i k + c*D.β i k^2) =
      Real.exp T * (D.G y T i * (a*D.P y i 0 + b*D.P y i 1 + c*D.P y i 2)) := by
  unfold P cellP
  simp only [D.nu_eq y T i,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem sum_zero (y T : ℝ) (i : ℕ) : ∑ k, D.ν y i k = Real.exp T * (D.G y T i * D.P y i 0) := by
  have h := D.nu_sum y T i 1 0 0
  simpa using h

theorem sum_one (y T : ℝ) (i : ℕ) : ∑ k, D.ν y i k * (y-D.u i k) =
    Real.exp T * (D.G y T i * ((y-D.U i)*D.P y i 0 - D.P y i 1)) := by
  have h := D.nu_sum y T i (y-D.U i) (-1) 0
  have h₁ : ∀ k, y-D.u i k = (y-D.U i) + (-1)*D.β i k + 0*D.β i k^2 := fun k => by
    rw [D.off_eq]
    ring
  simp only [h₁]
  rw [h]
  ring

theorem column_eq (y T h : ℝ) (i : ℕ) : D.column y h i = Real.exp T * D.colT y T h i := by
  unfold column colT
  have h₀ := D.nu_sum y T i ((h-(y-D.U i))*(y-D.U i)+1) (-(h-(y-D.U i))+(y-D.U i)) (-1)
  have h₁ : ∀ k, ((h-(y-D.u i k))*(y-D.u i k)+1) * D.ν y i k =
      D.ν y i k * (((h-(y-D.U i))*(y-D.U i)+1) + (-(h-(y-D.U i))+(y-D.U i))*D.β i k +
        (-1)*D.β i k^2) := fun k => by
    rw [D.off_eq]
    ring
  simp only [h₁]
  rw [h₀]
  ring

theorem side_eq (y T h : ℝ) (f : ℕ) (e : Bool) :
    D.side y h f e = Real.exp T * D.sideT y T h f e := by
  unfold side sideT
  have h₁ : Real.exp (-((y-D.v f e)^2/2)+D.L f e) =
      Real.exp T * Real.exp (-((y-D.v f e)^2/2)+D.L f e-T) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [h₁]
  ring

theorem mass_eq (y T : ℝ) : D.mass y = Real.exp T * D.den y T := by
  unfold mass den
  rw [mul_sum]
  exact sum_congr rfl fun i _ => D.sum_zero y T i

theorem mean_eq (y T : ℝ) (w : ℕ) (h : D.den y T ≠ 0) :
    D.mean y = (y-D.U w) + D.num y T w / D.den y T := by
  have h₁ : ∑ i ∈ range D.C, ∑ k, D.ν y i k * (y-D.u i k) =
      Real.exp T * ((y-D.U w)*D.den y T + D.num y T w) := by
    unfold den num
    rw [mul_sum,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [D.sum_one y T i]
    ring
  unfold mean
  rw [h₁,D.mass_eq y T,mul_div_mul_left _ _ (Real.exp_pos T).ne',add_div,
    mul_div_cancel_right₀ _ h]

theorem speed_eq (y T J : ℝ) (f c i : ℕ) : D.speed y J f c i =
    D.sideT y T (D.mean y) f false * (J/D.den y T) - D.sideT y T (D.mean y) f true * (J/D.den y T) +
      ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (J/D.den y T) * (D.q j c - D.q i c) := by
  unfold speed
  have h₁ : D.side y (D.mean y) f false - D.side y (D.mean y) f true +
      ∑ j ∈ range D.C, D.column y (D.mean y) j * (D.q j c - D.q i c) =
      Real.exp T * (D.sideT y T (D.mean y) f false - D.sideT y T (D.mean y) f true +
        ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (D.q j c - D.q i c)) := by
    rw [D.side_eq y T,D.side_eq y T,mul_add,mul_sub,mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [D.column_eq y T]
    ring
  rw [h₁,D.mass_eq y T,mul_div_mul_left _ _ (Real.exp_pos T).ne']
  have h₂ : ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (J/D.den y T) * (D.q j c - D.q i c) =
      (∑ j ∈ range D.C, D.colT y T (D.mean y) j * (D.q j c - D.q i c)) * (J/D.den y T) := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h₂]
  ring

/-- `colT` as a sum over the nodes. -/
theorem colT_sum (y T h : ℝ) (i : ℕ) : D.colT y T h i =
    ∑ k, Real.exp (-T) * D.ν y i k * ((h-(y-D.u i k))*(y-D.u i k)+1) := by
  have h₁ := D.column_eq y T h i
  have h₂ : D.colT y T h i = Real.exp (-T) * D.column y h i := by
    rw [h₁,←mul_assoc,←Real.exp_add]
    simp
  rw [h₂]
  unfold column
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring
theorem den_term (y T : ℝ) (i : ℕ) : D.G y T i * D.P y i 0 =
    ∑ k, Real.exp (-T) * D.ν y i k * 1 := by
  have h₁ := D.sum_zero y T i
  have h₂ : D.G y T i * D.P y i 0 = Real.exp (-T) * ∑ k, D.ν y i k := by
    rw [h₁,←mul_assoc,←Real.exp_add]
    simp
  rw [h₂,mul_sum]
  exact sum_congr rfl fun k _ => by ring
theorem num_term (y T : ℝ) (w i : ℕ) : D.G y T i * ((D.U w-D.U i)*D.P y i 0 - D.P y i 1) =
    ∑ k, Real.exp (-T) * D.ν y i k * (D.U w - D.u i k) := by
  have h₁ := D.nu_sum y T i (D.U w-D.U i) (-1) 0
  have h₂ : D.G y T i * ((D.U w-D.U i)*D.P y i 0 - D.P y i 1) =
      Real.exp (-T) * ∑ k, D.ν y i k * ((D.U w-D.U i) + (-1)*D.β i k + 0*D.β i k^2) := by
    rw [h₁,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero]
    ring
  rw [h₂,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold β
  ring
end
end Data
end W19
end

/- Source module: W19Far_M -/
@[expose] public section

/-! ### W19Far -/
section
/-! Bounds for the cells that a row leaves out, and sums over lists of kept cells. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L} {e : ℕ}

theorem ladder_ok (n : ℕ) (l : List ℕ) : n ≤ 2^(ladder n l) := by
  induction l with
  | nil => exact Nat.lt_two_pow_self.le
  | cons k l ih =>
    unfold ladder
    cases h : Nat.ble n (2^k)
    · exact ih
    · exact Nat.le_of_ble_eq_true h
theorem two_log {n : ℕ} (hn : 0 < n) :
    2*Real.log ((2:ℝ)^56*n) * 2^56 ≤ (lnTwo n:ℝ) := by
  have h₁ : (n:ℝ) ≤ (2:ℝ)^(bitsN n) := by
    have := ladder_ok n [18,19,20,21,22,23,24,25,26,27,28,30,32,36,40,64]
    exact_mod_cast this
  have h₂ : (2:ℝ)^56*n ≤ (2:ℝ)^(bitsN n+56) := by
    calc
      _ ≤ (2:ℝ)^56*(2:ℝ)^(bitsN n) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [←pow_add]; congr 1; omega
  have hp : (0:ℝ) < (2:ℝ)^56*n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h₃ := Real.log_le_log hp h₂
  rw [Real.log_pow] at h₃
  have h₄ : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have h₅ : (0:ℝ) ≤ ((bitsN n+56:ℕ):ℝ) := Nat.cast_nonneg _
  have h₆ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold lnTwo
  push_cast at h₃ h₅ h₆ ⊢
  nlinarith

/-- A Gaussian factor below `2^-56/n`. -/
theorem tiny {n : ℕ} (hn : 0 < n) {x : ℝ} (h : (lnTwo n:ℝ) ≤ -(2*x*2^56)) :
    Real.exp x * 2^56 * n ≤ 1 := by
  have h₁ := (two_log hn).trans h
  have hp : (0:ℝ) < (2:ℝ)^56*n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h₂ : Real.log ((2:ℝ)^56*n) ≤ -x := by
    have : (0:ℝ) < 2^56 := by positivity
    nlinarith
  have h₃ : (2:ℝ)^56*n ≤ Real.exp (-x) := by
    rw [←Real.exp_log hp]
    exact Real.exp_le_exp.mpr h₂
  calc
    _ = Real.exp x * ((2:ℝ)^56*n) := by ring
    _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add]; simp

theorem gapN_ok {y u b : ℝ} {Y U : Q} {bN : ℕ} (hy : Mem S M 56 y Y) (hu : Mem S M 56 u U)
    (hb : b*2^56 ≤ bN) :
    (gapN Y U bN:ℝ) ≤ max 0 ((|y-u| -b)*2^56) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₁ := hy.dev
  have h₂ := hu.dev
  have h₃ : |((Y.a-U.a:ℤ):ℝ)| ≤ |y-u| *2^56 + Y.dev + U.dev := by
    have h₄ : ((Y.a-U.a:ℤ):ℝ) = (y-u)*2^56 + -(y*2^56-Y.a) + (u*2^56-U.a) := by push_cast; ring
    rw [h₄]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos hp]
    linarith
  unfold gapN
  by_cases h : Y.dev+U.dev+bN ≤ (Y.a-U.a).natAbs
  · refine le_max_of_le_right ?_
    rw [Nat.cast_sub h,natAbs_real]
    push_cast at h₃ ⊢
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp

/-- The square used by the tests. -/
theorem gapN_sq {y u b : ℝ} {Y U : Q} {bN : ℕ} (hy : Mem S M 56 y Y) (hu : Mem S M 56 u U)
    (hb : b*2^56 ≤ bN) {β : ℝ} (hβ : |β| ≤ b) :
    ((gapN Y U bN*gapN Y U bN:ℕ):ℝ) ≤ (y-u-β)^2*2^112 := by
  have h₁ := gapN_ok hy hu hb
  have h₂ : max 0 ((|y-u| -b)*2^56) ≤ |y-u-β| *2^56 := by
    refine max_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := abs_sub_abs_le_abs_sub (y-u) β
    linarith
  have h₃ := h₁.trans h₂
  push_cast
  calc
    _ ≤ (|y-u-β| *2^56)*(|y-u-β| *2^56) := mul_le_mul h₃ h₃ (Nat.cast_nonneg _) (by positivity)
    _ = |y-u-β|^2*2^112 := by ring
    _ = _ := by rw [sq_abs]

/-- Sums over a list of kept indices. -/
theorem fold_add {α : Type*} (l : List α) (f : α → ℝ) (q : α → Q)
    (h : ∀ x ∈ l, Mem S M e (f x) (q x)) {a : ℝ} {A : Q} (hA : Mem S M e a A) :
    Mem S M e (a+(l.map f).sum) (l.foldl (fun A x => A.add (q x)) A) := by
  induction l generalizing a A with
  | nil => simpa using hA
  | cons x l ih =>
    have h₁ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (hA.add (h x List.mem_cons_self))
    rw [List.map_cons,List.sum_cons,←add_assoc]
    exact h₁

/-- Split a full sum into kept and omitted indices. -/
theorem keep_sum {C : ℕ} {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < C) (f : ℕ → ℝ) :
    ∑ i ∈ range C, f i = (l.map f).sum + ∑ i ∈ range C, if i ∈ l then 0 else f i := by
  have h₁ : (l.map f).sum = ∑ i ∈ range C, if i ∈ l then f i else 0 := by
    rw [←List.sum_toFinset f hl,←sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [List.mem_toFinset,mem_filter,mem_range]
    exact ⟨fun h => ⟨hs i h,h⟩,fun h => h.2⟩
  rw [h₁,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem omitted {C : ℕ} {l : List ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < C, i ∉ l → |f i| ≤ c) : |∑ i ∈ range C, if i ∈ l then 0 else f i| ≤ C*c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => c) fun i hi => ?_).trans (by simp)
  split_ifs with hh
  · simpa using hc
  · exact h i (mem_range.mp hi) hh

/-- A full sum over the cells is enclosed by the fold over the kept ones. -/
theorem kept_mem {C : ℕ} {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < C) {f : ℕ → ℝ}
    {q : ℕ → Q} (h : ∀ i ∈ l, Mem S M e (f i) (q i)) {c : ℕ}
    (ho : ∀ i < C, i ∉ l → |f i| *2^e ≤ 1) (hc : C ≤ c) :
    Mem S M e (∑ i ∈ range C, f i) (l.foldl (fun A i => A.add (q i)) ⟨0,0,0,0,0,c⟩) := by
  have hp : (0:ℝ) < 2^e := by positivity
  have h₁ : Mem S M e (∑ i ∈ range C, if i ∈ l then 0 else f i) ⟨0,0,0,0,0,c⟩ := by
    refine Mem.bound S M e ?_
    have h₂ := omitted (C:=C) (l:=l) (f:=f) (c:=1/2^e) (by positivity) (fun i hi hn => by
      rw [le_div_iff₀ hp]
      exact ho i hi hn)
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ ((C:ℝ)*(1/2^e))*2^e := mul_le_mul_of_nonneg_right h₂ hp.le
      _ = (C:ℝ) := by field_simp
      _ ≤ _ := by exact_mod_cast hc
  rw [keep_sum hl hs f,add_comm]
  exact fold_add l f q h h₁

end W19
end

/-! ### W19Site -/
section
/-! Families given by lists, and the series of the observation side. -/
namespace W19
open Finset
set_option autoImplicit false

/-- A list of length `n` whose entries satisfy `R`. -/
def Fam {α : Type*} (n : ℕ) (l : List α) (R : ℕ → α → Prop) : Prop :=
  l.length = n ∧ ∀ i (h : i < l.length), R i l[i]

namespace Fam
variable {α α' α'' : Type*} {n : ℕ} {l : List α} {l' : List α'}
theorem nil {R : ℕ → α → Prop} : Fam 0 [] R := ⟨rfl,fun i h => absurd h (Nat.not_lt_zero i)⟩
theorem cons {R : ℕ → α → Prop} {a : α} (h : R 0 a) (h' : Fam n l (fun i => R (i+1))) :
    Fam (n+1) (a::l) R := by
  refine ⟨by rw [List.length_cons,h'.1],fun i hi => ?_⟩
  cases i with
  | zero => exact h
  | succ i => exact h'.2 i (Nat.lt_of_succ_lt_succ hi)
theorem map {R : ℕ → α → Prop} {R' : ℕ → α' → Prop} (h : Fam n l R) (f : α → α')
    (hf : ∀ i a, i < n → R i a → R' i (f a)) : Fam n (l.map f) R' := by
  refine ⟨by rw [List.length_map,h.1],fun i hi => ?_⟩
  rw [List.length_map] at hi
  rw [List.getElem_map]
  exact hf i _ (h.1 ▸ hi) (h.2 i hi)
theorem self (l : List α) : Fam l.length l (fun i a => l[i]? = some a) :=
  ⟨rfl,fun i hi => List.getElem?_eq_getElem hi⟩
theorem range (n : ℕ) : Fam n (List.range n) (fun i a => a = i) :=
  ⟨List.length_range,fun i hi => List.getElem_range hi⟩
theorem zip {R : ℕ → α → Prop} {R' : ℕ → α' → Prop} {R'' : ℕ → α'' → Prop} (h : Fam n l R)
    (h' : Fam n l' R') (f : α → α' → α'')
    (hf : ∀ i a b, i < n → R i a → R' i b → R'' i (f a b)) : Fam n (List.zipWith f l l') R'' := by
  have hl : (List.zipWith f l l').length = n := by
    rw [List.length_zipWith,h.1,h'.1,Nat.min_self]
  refine ⟨hl,fun i hi => ?_⟩
  rw [List.getElem_zipWith]
  have hn : i < n := hl ▸ hi
  exact hf i _ _ hn (h.2 i (h.1.symm ▸ hn)) (h'.2 i (h'.1.symm ▸ hn))
theorem mono {R R' : ℕ → α → Prop} (h : Fam n l R) (hr : ∀ i a, i < n → R i a → R' i a) :
    Fam n l R' := ⟨h.1,fun i hi => hr i _ (h.1 ▸ hi) (h.2 i hi)⟩
end Fam

variable {S : Shape} {M : Marks S.L}

/-- `K (R/4)^m/m!`. -/
noncomputable def wR (K R : ℝ) (m : ℕ) : ℝ := K*((R/4)^m/(m.factorial:ℝ))
noncomputable def w1R (K R : ℝ) (m : ℕ) : ℝ := if 1 ≤ m then wR K R (m-1) else 0
noncomputable def w2R (K R : ℝ) (m : ℕ) : ℝ := if 2 ≤ m then wR K R (m-2) else 0

theorem w1_next (K R : ℝ) (m : ℕ) : w1R K R (m+1) = wR K R m := by simp [w1R]
theorem w2_next (K R : ℝ) (m : ℕ) : w2R K R (m+1) = w1R K R m := by
  cases m with
  | zero => simp [w1R,w2R]
  | succ m => simp [w1R,w2R]
theorem wR_next (K R : ℝ) (m : ℕ) : wR K R m*(R/4)*(1/((m:ℝ)+1)) = wR K R (m+1) := by
  unfold wR
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have h₁ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h₂ : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- The stored site coefficient. -/
noncomputable def siteC (K R e : ℝ) (m : ℕ) : ℝ := K*Λ R e m/4^m

theorem siteC_eq (K R e : ℝ) (m : ℕ) : siteC K R e m =
    wR K R m*(e*R+1) + w1R K R m*((R-e)/4) - w2R K R m*(((1:ℤ):ℝ)/2^4) := by
  match m with
  | 0 => simp [siteC,wR,w1R,w2R,Λ,-mul_eq_mul_left_iff]; ring
  | 1 => simp [siteC,wR,w1R,w2R,Λ,-mul_eq_mul_left_iff]; ring
  | m+2 =>
    have h₁ : 1 ≤ m+2 := by omega
    have h₂ : 2 ≤ m+2 := by omega
    have h₃ : m+2-1 = m+1 := by omega
    have h₄ : m+2-2 = m := by omega
    simp only [siteC,wR,w1R,w2R,Λ,h₁,h₂,h₃,h₄,if_true,div_pow]
    have h₅ : ((m+2).factorial:ℝ) ≠ 0 := by exact_mod_cast (m+2).factorial_ne_zero
    have h₆ : ((m+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (m+1).factorial_ne_zero
    have h₇ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h₈ : (4:ℝ)^(m+2) = 4^m*16 := by rw [pow_add]; norm_num
    have h₉ : (4:ℝ)^(m+1) = 4^m*4 := by rw [pow_succ]
    have h₀ : (4:ℝ)^m ≠ 0 := by positivity
    rw [h₈,h₉]
    push_cast
    field_simp
    ring

theorem unitQ_ok (S : Shape) (M : Marks S.L) : Mem S M 56 1 unitQ :=
  Mem.const S M 56 (by norm_num [ONE])

theorem inv_step (m : ℕ) : |1/((m:ℝ)+1)*2^62 - (((2:ℤ)^62/((m:ℤ)+1):ℤ):ℝ)| ≤ 1 := by
  have h := floor_div ((2:ℤ)^62) (N:=m+1) (Nat.succ_pos m)
  have h₁ : (((2:ℤ)^62:ℤ):ℝ)/((m+1:ℕ):ℝ) = 1/((m:ℝ)+1)*2^62 := by
    push_cast
    ring
  rw [h₁] at h
  simpa using h

theorem series_ok (hS : S.Fits) (hs : S.s = 56) {K R e : ℝ} {r p₀ p₁ : Q} (hr : Mem S M 56 (R/4) r)
    (h₀ : Mem S M 56 (e*R+1) p₀) (h₁ : Mem S M 56 ((R-e)/4) p₁) (n m : ℕ) {w2 w1 w : Q}
    (hw2 : Mem S M 56 (w2R K R m) w2) (hw1 : Mem S M 56 (w1R K R m) w1) (hw : Mem S M 56 (wR K R m) w) :
    Fam n (series S r p₀ p₁ n m w2 w1 w) (fun t q => Mem S M 56 (siteC K R e (m+t)) q) := by
  have hq : 62 ≤ S.F.k := by have := hS.wide; omega
  have hq4 : 4 ≤ S.F.k := by omega
  induction n generalizing m w2 w1 w with
  | zero => exact Fam.nil
  | succ n ih =>
    unfold series
    simp only [Q.force_eq]
    have hL := (((hw.times' hS hs h₀).add (hw1.times' hS hs h₁)).sub (hw2.scale hS hq4 1)).tidy hS
    rw [←siteC_eq] at hL
    have hn : Mem S M 56 (wR K R (m+1)) (S.near ((2:ℤ)^62/((m:ℤ)+1)) 62 (S.mul w r)) := by
      have := (hw.times' hS hs hr).near hS hq (inv_step m)
      rwa [wR_next] at this
    refine Fam.cons (by simpa using hL) ?_
    have h₂ := ih (m+1) (w2:=w1) (w1:=w) (by rwa [w2_next]) (by rwa [w1_next]) hn
    refine h₂.mono fun i a _ h => ?_
    rwa [show m+(i+1) = m+1+i by omega]

/-- The remainder of the site series. -/
theorem siteTail_ok (hS : S.Fits) {K R e b : ℝ} {MT bN : ℕ} (hMT : 1 ≤ MT) {Rq p₀ p₁ G : Q}
    (hK : 0 ≤ K) (hR : Mem S M 56 R Rq) (h₀ : Mem S M 56 (e*R+1) p₀) (h₁ : Mem S M 56 (R-e) p₁)
    (hG : Mem S M 56 K G) (hb₀ : 0 ≤ b) (hb : b*2^56 ≤ bN) {β : ℝ} (hβ : |β| ≤ b) :
    |K*(((e+β)*(R-β)+1)*Real.exp (R*β)) - ∑ m ∈ range (MT+1), siteC K R e m*(4*β)^m| * 2^56 ≤
      siteTail MT bN Rq p₀ p₁ G := by
  have hp : (0:ℝ) < 2^56 := by positivity
  obtain ⟨n,rfl⟩ : ∃ n, MT = n+1 := ⟨MT-1,by omega⟩
  have mag : ∀ {x : ℝ} {P : Q}, Mem S M 56 x P → |x| *2^56 ≤ P.mag := fun {x P} h => by
    have := h.mag
    rwa [abs_mul,abs_of_pos hp] at this
  have hsum : ∑ m ∈ range (n+1+1), siteC K R e m*(4*β)^m = K*∑ m ∈ range (n+2), Λ R e m*β^m := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    unfold siteC
    rw [mul_pow]
    have : (4:ℝ)^m ≠ 0 := by positivity
    field_simp
  rw [hsum,←mul_sub,abs_mul,abs_of_nonneg hK]
  have he := site_error (R:=R) (e:=e) (β:=β) (b:=b) n hβ taylor_exp
  set E := Real.exp (|R| *b) with hE
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  set rb := Rq.mag*bN/ONE+1 with hrb
  set EN := expU rb/16+1 with hEN
  have hy : |R| *b*2^56 ≤ rb := up_mul (abs_nonneg _) hb₀ (mag hR) hb
  have hy₀ : 0 ≤ |R| *b := by positivity
  have hEE : E*2^56 ≤ EN := by
    have h₂ := expU_ok hy
    have h₃ := (Nat.lt_div_mul_add (a:=expU rb) (b:=16) (by norm_num)).le
    have h₄ : (expU rb:ℝ) ≤ ((expU rb/16:ℕ):ℝ)*16+16 := by exact_mod_cast h₃
    rw [hEN]
    push_cast at h₄ ⊢
    have h₅ : E*2^60 = E*2^56*16 := by ring
    rw [←hE,h₅] at h₂
    linarith
  have t₂ := tailN_ok (n+2) hy₀ hE₀ hy hEE
  have t₁ := tailN_ok (n+1) hy₀ hE₀ hy hEE
  have t₀ := tailN_ok n hy₀ hE₀ hy hEE
  have hbb : b*b*2^56 ≤ ((bN*bN/ONE+1:ℕ):ℝ) := up_mul hb₀ hb₀ hb hb
  have hpb : |R-e| *b*2^56 ≤ ((p₁.mag*bN/ONE+1:ℕ):ℝ) := up_mul (abs_nonneg _) hb₀ (mag h₁) hb
  have a₂ := up_mul (by positivity) (abs_nonneg (e*R+1)) t₂ (mag h₀)
  have a₁ := up_mul (by positivity) (by positivity) t₁ hpb
  have a₀ := up_mul (by positivity) (by positivity) t₀ hbb
  have total : (|1+e*R| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * E * 2^56 ≤
      ((tailN (n+1+1) rb EN*p₀.mag/ONE + tailN (n+1) rb EN*(p₁.mag*bN/ONE+1)/ONE +
        tailN (n+1-1) rb EN*(bN*bN/ONE+1)/ONE + 3:ℕ):ℝ) := by
    have h₅ : n+1-1 = n := by omega
    rw [h₅]
    push_cast at a₂ a₁ a₀ ⊢
    rw [show |1+e*R| = |e*R+1| by rw [add_comm]]
    have h₆ : (|e*R+1| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * E * 2^56 =
        (|R| *b)^(n+2)/((n+2).factorial:ℝ)*E*|e*R+1| *2^56 +
        (|R| *b)^(n+1)/((n+1).factorial:ℝ)*E*(|R-e| *b)*2^56 +
        (|R| *b)^n/(n.factorial:ℝ)*E*(b*b)*2^56 := by ring
    rw [h₆]
    linarith
  have hKG : K*2^56 ≤ G.mag := by
    have := mag hG
    rwa [abs_of_nonneg hK] at this
  have h₇ := up_mul (by positivity) hK total hKG
  refine le_trans ?_ h₇
  have h₈ := mul_le_mul_of_nonneg_left he hK
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₈ hp.le
    _ = _ := by ring

end W19
end
end

/- Source module: W19Row -/
@[expose] public section

/-! Soundness of `rowEval`. -/
namespace W19
open Finset
set_option autoImplicit false

structure PanelOK (P : Panel) (M : Marks P.S.L) (D : Data) : Prop where
  fits : P.S.Fits
  s56 : P.S.s = 56
  len : P.cells.length = D.C
  small : D.C ≤ 14
  mt : 1 ≤ P.MT
  cell : ∀ i < D.C, CellOK P.S M P.MS (cellAt P i) (D.U i) (D.τ i) (D.ω i) (D.β i)
  pos : ∀ i < D.C, ∀ k, 0 ≤ D.W i k
  top : ∀ i < D.C, ∑ k, D.W i k ≤ 2*Real.exp (((cellAt P i).lx:ℝ)/2^56)
  node : ∀ i < D.C, ∀ k, |D.u i k| ≤ 46
  centre : ∀ i < D.C, |D.U i| ≤ 46
  reach : ∀ i < D.C, (cellAt P i).bz ≤ 6*ONE
  cut : ∀ c < P.U, cutAt P c + 1 < D.C
  endL : ∀ c < P.U, ∀ e, Mem P.S M 56 (D.L (cutAt P c) e) (knotAt P (cutAt P c) e).L
  endv : ∀ c < P.U, ∀ e, Mem P.S M 56 (D.v (cutAt P c) e) (knotAt P (cutAt P c) e).u
  endb : ∀ c < P.U, ∀ e, |D.v (cutAt P c) e| ≤ 46
  endt : ∀ c < P.U, ∀ e, D.L (cutAt P c) e * 2^56 ≤ (knotAt P (cutAt P c) e).lx
  diff : ∀ i < D.C, ∀ j < D.C, ∀ c < P.U,
    |(D.q j c-D.q i c)*2^60 - ((((P.diff.getD i []).getD j []).getD c 0:ℤ):ℝ)| ≤ 1
  size : ∀ i < D.C, ∀ j < D.C, ∀ c < P.U, |D.q j c-D.q i c| ≤ 3

variable {P : Panel} {M : Marks P.S.L} {D : Data}

theorem Mem.abs {S : Shape} {M : Marks S.L} {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) :
    |x| *2^e ≤ A.mag := by
  have := h.mag
  rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^e)] at this

theorem Mem.near56 {S : Shape} {M : Marks S.L} (hS : S.Fits) {x c : ℝ} {A : Q} (h : Mem S M 56 x A)
    {k : ℤ} (hc : |c*2^62-k| ≤ 1) : Mem S M 56 (x*c) (S.near k 62 A) :=
  h.near hS (by have := hS.wide; omega) hc

theorem centred_ok (hP : PanelOK P M D) {y u : ℝ} {Y A : Q} (hy : Mem P.S M 56 y Y)
    (hu : Mem P.S M 56 u A) : Mem P.S M 56 (y-u) (centred P.S Y A) := (hy.sub hu).tidy hP.fits

theorem tiltT_ok (hP : PanelOK P M D) {R t p : ℝ} {Rw tau p0 : Q} (hR : Mem P.S M 56 R Rw)
    (ht : Mem P.S M 56 t tau) (hp : Mem P.S M 56 p p0) : ∃ T, Mem P.S M 56 T (tiltT P.S Rw tau p0) := by
  obtain ⟨z,hz⟩ := (Mem.vary hp).straight
  have h56 : 56 ≤ P.S.F.k := by have := hP.fits.wide; omega
  obtain ⟨T,hT⟩ := (((hR.sq hP.fits hP.s56).add ht).add
    (hz.scale hP.fits h56 (ONE*ONE/p0.a))).straight
  exact ⟨T,hT.tidy hP.fits⟩

theorem gauss_ok (hP : PanelOK P M D) {R t T : ℝ} {Rq tau Tq : Q} (hR : Mem P.S M 56 R Rq)
    (ht : Mem P.S M 56 t tau) (hT : Mem P.S M 56 T Tq) :
    Mem P.S M 56 (Real.exp (-(R^2/2)+t-T)) (gauss P.S Rq tau Tq) :=
  (((hR.sq hP.fits hP.s56).add ht).sub hT).gexp hP.fits hP.s56

/-- What the entry of a source cell says. -/
structure SrcOK (P : Panel) (M : Marks P.S.L) (D : Data) (y T : ℝ) (i : ℕ) (s : Src) : Prop where
  ix : s.i = i
  R : Mem P.S M 56 (y-D.U i) s.R
  G : Mem P.S M 56 (D.G y T i) s.G
  p0 : Mem P.S M 56 (D.P y i 0) s.p0
  p1 : Mem P.S M 56 (D.P y i 1) s.p1
  p2 : Mem P.S M 56 (D.P y i 2) s.p2

theorem srcAt_ok (hP : PanelOK P M D) {y T : ℝ} {Y Tq : Q} (hy : Mem P.S M 56 y Y)
    (hT : Mem P.S M 56 T Tq) {i : ℕ} (hi : i < D.C) : SrcOK P M D y T i (srcAt P Tq Y i) := by
  have hC := hP.cell i hi
  have hR := centred_ok hP hy hC.U
  have hm := moments_ok hP.fits hP.s56 hC hR
  exact ⟨rfl,hR,gauss_ok hP hR hC.tau hT,hm.1,hm.2.1,hm.2.2⟩

section one
variable {y J T h : ℝ} {Y Jq Tq hw V : Q} {win : ℕ}

theorem offQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {u : ℝ} {A : Q} (hu : Mem P.S M 56 u A) : Mem P.S M 56 (h-(y-u)) (offQ P win hw A) := by
  have h₁ := (hh.add (hu.sub (hP.cell win hwin).U)).tidy hP.fits
  have h₂ : h-(y-D.U win)+(u-D.U win) = h-(y-u) := by ring
  rwa [h₂] at h₁

theorem numQ_ok (hP : PanelOK P M D) (hwin : win < D.C) {i : ℕ} (hi : i < D.C) {s : Src}
    (hs : SrcOK P M D y T i s) :
    Mem P.S M 56 (D.G y T i * ((D.U win-D.U i)*D.P y i 0 - D.P y i 1)) (numQ P win s) := by
  unfold numQ
  refine hs.G.times' hP.fits hP.s56 ?_
  cases hb : Nat.beq s.i win
  · have h₁ := (((hP.cell win hwin).U.sub (hP.cell i hi).U).times' hP.fits hP.s56 hs.p0).sub hs.p1
    simp only [cond_false]
    rw [hs.ix]
    exact h₁
  · have he : i = win := by rw [←hs.ix]; exact Nat.eq_of_beq_eq_true hb
    simp only [cond_true]
    have h₁ : (D.U win-D.U i)*D.P y i 0 - D.P y i 1 = -D.P y i 1 := by rw [he]; ring
    rw [h₁]
    exact hs.p1.neg

theorem colQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {v : ℝ} (hV : Mem P.S M 56 v V) {i : ℕ} (hi : i < D.C) {s : Src} (hs : SrcOK P M D y T i s) :
    Mem P.S M 56 (D.colT y T h i * v) (colQ P win hw V s) := by
  have he := offQ_ok hP hwin hh (hP.cell i hi).U
  rw [←hs.ix] at he
  have hf := hP.fits
  have h5 := hP.s56
  have h₁ := (hs.G.times' hf h5 ((hs.p0.add (he.times' hf h5 ((hs.R.times' hf h5 hs.p0).sub hs.p1))).add
    ((hs.R.times' hf h5 hs.p1).sub hs.p2))).times' hf h5 hV
  unfold colQ
  rw [hs.ix] at h₁ ⊢
  exact h₁

theorem fifth_ok (e : Bool) : |(bif e then (-0.2:ℝ) else 0.2)*2^62 - ((bif e then -fifthQ else fifthQ:ℤ):ℝ)| ≤ 1 := by
  cases e <;> norm_num [fifthQ,abs_le]

theorem jumpQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hy : Mem P.S M 56 y Y)
    (hT : Mem P.S M 56 T Tq) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {v : ℝ} (hV : Mem P.S M 56 v V) {c : ℕ} (hc : c < P.U) (e : Bool) :
    Mem P.S M 56 ((bif e then -1 else 1) * (D.sideT y T h (cutAt P c) e * v))
      (jumpQ P win Tq Y hw V (cutAt P c) e) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  have h₁ := (((gauss_ok hP (centred_ok hP hy hu) (hP.endL c hc e) hT).times' hf h5
    (offQ_ok hP hwin hh hu)).times' hf h5 hV).near56 hf (fifth_ok e)
  have h₂ : Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T)*(h-(y-D.v (cutAt P c) e))*v*
      (bif e then (-0.2:ℝ) else 0.2) = (bif e then -1 else 1) * (D.sideT y T h (cutAt P c) e * v) := by
    unfold Data.sideT
    cases e <;> simp only [cond_true,cond_false] <;> ring
  rwa [h₂] at h₁

/-- The normal constant. -/
noncomputable def unitR : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem siteQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hN : |unitR*2^62-unitN| ≤ 1)
    (hy : Mem P.S M 56 y Y) (hh : Mem P.S M 56 (h-(y-D.U win)) hw) {i : ℕ} (hi : i < D.C) :
    let K := Real.exp (-((y-D.U i)^2/2))*unitR
    Fam (P.MT+1) (siteQ P win Y hw i).1
      (fun m q => Mem P.S M 56 (siteC K (y-D.U i) (h-(y-D.U i)) m) q) ∧
    ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |K*((((h-(y-D.U i))+β)*((y-D.U i)-β)+1)*Real.exp ((y-D.U i)*β)) -
        ∑ m ∈ range (P.MT+1), siteC K (y-D.U i) (h-(y-D.U i)) m*(4*β)^m| * 2^56 ≤
          (siteQ P win Y hw i).2 := by
  intro K
  have hf := hP.fits
  have h5 := hP.s56
  have hu := (hP.cell i hi).U
  have hR := centred_ok hP hy hu
  have he := offQ_ok hP hwin hh hu
  have hG : Mem P.S M 56 K (P.S.near unitN 62 (P.S.gexp (P.S.sq (centred P.S Y (cellAt P i).U)))) :=
    ((hR.sq hf h5).gexp hf h5).near56 hf hN
  have h₀ : Mem P.S M 56 ((h-(y-D.U i))*(y-D.U i)+1)
      ((P.S.mul (offQ P win hw (cellAt P i).U) (centred P.S Y (cellAt P i).U)).add unitQ) :=
    (he.times' hf h5 hR).add (unitQ_ok _ _)
  have h₁ := hR.sub he
  have hK : 0 ≤ K := by
    have : 0 ≤ unitR := by unfold unitR; positivity
    positivity
  constructor
  · have h₂ := series_ok hf h5 (K:=K) (R:=y-D.U i) (e:=h-(y-D.U i)) (hR.quarter hf) h₀ (h₁.quarter hf)
      (P.MT+1) 0 (w2:=zeroQ) (w1:=zeroQ) (by simpa [w2R] using zeroQ_ok P.S M 56)
      (by simpa [w1R] using zeroQ_ok P.S M 56) (by simpa [wR] using hG)
    simpa [siteQ] using h₂
  · intro b β hb₀ hb hβ
    exact siteTail_ok hf hP.mt hK hR h₀ h₁ hG hb₀ hb hβ

theorem priceQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hN : |unitR*2^62-unitN| ≤ 1)
    (hy : Mem P.S M 56 y Y) (hh : Mem P.S M 56 (h-(y-D.U win)) hw) {c : ℕ} (hc : c < P.U) (e : Bool) :
    Mem P.S M 56 (Real.exp (-((y-D.v (cutAt P c) e)^2/2))*unitR*(h-(y-D.v (cutAt P c) e)))
      (priceQ P win Y hw (cutAt P c) e) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  exact ((((centred_ok hP hy hu).sq hf h5).gexp hf h5).near56 hf hN).times' hf h5 (offQ_ok hP hwin hh hu)

theorem gradQ_ok (hP : PanelOK P M D) (hwin : win < D.C)
    (hy : Mem P.S M 56 y Y) (hJ : Mem P.S M 56 J Jq) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {c : ℕ} (hc : c < P.U) (e : Bool) {x : ℝ} {q : Q} (hq : Mem P.S M 56 x q) :
    Mem P.S M 56 (x*((h-(y-D.v (cutAt P c) e))*(y-D.v (cutAt P c) e)/2+1)*J)
      (gradQ P win Y Jq hw (cutAt P c) e q) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  exact (hq.times' hf h5 ((((offQ_ok hP hwin hh hu).times' hf h5 (centred_ok hP hy hu)).half hf).add
    (unitQ_ok _ _))).times' hf h5 hJ
end one

end W19
end

/- Source module: W19Core -/
@[expose] public section

/-! Omitted terms, the conditional mean and the column speeds of one row. -/
namespace W19
open Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data}
variable {y J T h : ℝ} {Y Jq Tq hw V : Q} {win : ℕ}

/-- The logarithmic test, read as a real bound. -/
theorem far_exp (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 0 < n) {lx : ℤ} {ρ : ℕ} {z : ℝ}
    (hρ : ((ρ*ρ:ℕ):ℝ) ≤ z^2*2^112)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ) ≤ (ρ*ρ:ℕ)) :
    Real.exp (-(z^2/2)-T+(lx:ℝ)/2^56) * 2^56 * n ≤ 1 := by
  refine tiny hn ?_
  have h₁ : (((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ):ℝ) ≤ ((ρ*ρ:ℕ):ℝ) := by exact_mod_cast h
  have h₂ := h₁.trans hρ
  have h₃ := (abs_le.mp hT.dev).1
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₄ : (((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ):ℝ) =
      ((lnTwo n:ℝ)+2*(Tq.dev:ℝ)-2*(Tq.a:ℝ)+2*lx)*2^56 := by
    unfold ONE
    push_cast
    ring
  rw [h₄] at h₂
  have h₅ : z^2*2^112 = (z^2*2^56)*2^56 := by ring
  rw [h₅] at h₂
  have h₆ := le_of_mul_le_mul_right h₂ hp
  have h₇ : -(2*(-(z^2/2)-T+(lx:ℝ)/2^56)*2^56) = z^2*2^56+2*(T*2^56)-2*lx := by
    field_simp
    ring
  rw [h₇]
  linarith

theorem omit_cell (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {i : ℕ}
    (hi : i < D.C) {n : ℕ} (hn : 0 < n)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*(cellAt P i).lx*ONE : ℤ) ≤
      (gapN Y (cellAt P i).U (cellAt P i).b*gapN Y (cellAt P i).U (cellAt P i).b:ℕ))
    {f : Fin 48 → ℝ} {F : ℝ} (hf : ∀ k, |f k| ≤ F) (hF₀ : 0 ≤ F) (hF : 2*F ≤ n) :
    |∑ k, Real.exp (-T) * D.ν y i k * f k| * 2^56 ≤ 1 := by
  have hC := hP.cell i hi
  have hp : (0:ℝ) < 2^56 := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set l : ℝ := ((cellAt P i).lx:ℝ)/2^56 with hl
  have h₁ : ∀ k, Real.exp (-T) * D.ν y i k ≤ D.W i k * (Real.exp (-l)/(2^56*n)) := by
    intro k
    have hb : |D.β i k| ≤ ((cellAt P i).b:ℝ)/2^56 := by rw [le_div_iff₀ hp]; exact hC.b k
    have h₂ := gapN_sq hy hC.U (b:=((cellAt P i).b:ℝ)/2^56) (by rw [div_mul_cancel₀ _ hp.ne']) hb
    have h₃ := far_exp hT hn h₂ h
    rw [←D.off_eq y i k] at h₃
    have h₄ : Real.exp (-T) * D.ν y i k =
        D.W i k * (Real.exp (-l) * Real.exp (-((y-D.u i k)^2/2)-T+l)) := by
      unfold Data.ν
      have : Real.exp (-T) * Real.exp (-((y-D.u i k)^2/2)) =
          Real.exp (-l) * Real.exp (-((y-D.u i k)^2/2)-T+l) := by
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [←this]
      ring
    rw [h₄]
    refine mul_le_mul_of_nonneg_left ?_ (hP.pos i hi k)
    rw [div_eq_mul_inv (Real.exp (-l))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [←one_div,le_div_iff₀ (by positivity)]
    calc
      _ = Real.exp (-((y-D.u i k)^2/2)-T+l)*2^56*n := by ring
      _ ≤ 1 := h₃
  have h₀ : ∀ k, 0 ≤ Real.exp (-T) * D.ν y i k := fun k =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hP.pos i hi k) (Real.exp_pos _).le)
  have h₅ : |∑ k, Real.exp (-T) * D.ν y i k * f k| ≤
      ∑ k, D.W i k * (Real.exp (-l)/(2^56*n)) * F := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (h₀ k)]
    exact mul_le_mul (h₁ k) (hf k) (abs_nonneg _) ((h₀ k).trans (h₁ k))
  have h₆ : ∑ k, D.W i k * (Real.exp (-l)/(2^56*n)) * F =
      (∑ k, D.W i k) * ((Real.exp (-l)/(2^56*n)) * F) := by
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [h₆] at h₅
  have h₇ : (∑ k, D.W i k) * ((Real.exp (-l)/(2^56*n)) * F) ≤
      2*Real.exp l * ((Real.exp (-l)/(2^56*n)) * F) :=
    mul_le_mul_of_nonneg_right (hP.top i hi) (by positivity)
  have h₈ : 2*Real.exp l * ((Real.exp (-l)/(2^56*n)) * F) = (2*F/n)/2^56 := by
    have : Real.exp l * Real.exp (-l) = 1 := by rw [←Real.exp_add]; simp
    calc
      _ = 2*(Real.exp l * Real.exp (-l))*F/(2^56*n) := by ring
      _ = _ := by rw [this,mul_one,div_div,mul_comm (n:ℝ)]
  rw [h₈] at h₇
  have h₉ := h₅.trans h₇
  rw [le_div_iff₀ hp] at h₉
  exact h₉.trans ((div_le_one hn').mpr hF)

theorem omit_end (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {c : ℕ}
    (hc : c < P.U) (e : Bool) {n : ℕ} (hn : 0 < n)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*(knotAt P (cutAt P c) e).lx*ONE : ℤ) ≤
      (gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0:ℕ))
    {f F : ℝ} (hf : |f| ≤ F) (hF : F ≤ n) :
    |Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) * f| * 2^56 ≤ 1 := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
  rw [sub_zero] at h₂
  have h₃ := far_exp hT hn h₂ h
  have h₄ : D.L (cutAt P c) e ≤ ((knotAt P (cutAt P c) e).lx:ℝ)/2^56 := by
    rw [le_div_iff₀ hp]
    exact hP.endt c hc e
  have h₅ : Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) ≤
      Real.exp (-((y-D.v (cutAt P c) e)^2/2)-T+((knotAt P (cutAt P c) e).lx:ℝ)/2^56) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have h₆ := mul_le_mul h₅ (hf.trans hF) (abs_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₆ hp.le
    _ = _ := by ring
    _ ≤ 1 := h₃

/-! ### Mean -/
/-- What the tests of a row give: every omitted source term is below one unit. -/
structure FarSrc (P : Panel) (D : Data) (g : Seg) (Y T : Q) (n : ℕ) : Prop where
  cell : ∀ i < D.C, i ∉ g.near → ((lnTwo n+2*(T.dev:ℤ)-2*T.a)*ONE+2*(cellAt P i).lx*ONE : ℤ) ≤
    (gapN Y (cellAt P i).U (cellAt P i).b*gapN Y (cellAt P i).U (cellAt P i).b:ℕ)
  edge : ∀ c < P.U, ∀ e, (c,e) ∉ g.src →
    ((lnTwo n+2*(T.dev:ℤ)-2*T.a)*ONE+2*(knotAt P (cutAt P c) e).lx*ONE : ℤ) ≤
      (gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0:ℕ)

theorem den_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 2 ≤ n) (hf : FarSrc P D g Y Tq n) :
    Mem P.S M 56 (D.den y T)
      ((g.near.map (srcAt P Tq Y)).foldl (fun (A : Q) (s : Src) => A.add (denQ P s)) ⟨0,0,0,0,0,16⟩) := by
  rw [List.foldl_map]
  refine kept_mem hg hg' (q:=fun i => denQ P (srcAt P Tq Y i)) (fun i hi => ?_) (fun i hi hn' => ?_)
    (hP.small.trans (by norm_num))
  · have hs := srcAt_ok hP hy hT (hg' i hi)
    exact hs.G.times' hP.fits hP.s56 hs.p0
  · rw [D.den_term y T i]
    exact omit_cell hP hy hT hi (by omega) (hf.cell i hi hn') (F:=1) (fun k => by simp) zero_le_one
      (by exact_mod_cast hn)

theorem num_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hwin : win < D.C) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 200 ≤ n)
    (hf : FarSrc P D g Y Tq n) :
    Mem P.S M 56 (D.num y T win)
      ((g.near.map (srcAt P Tq Y)).foldl (fun (A : Q) (s : Src) => A.add (numQ P win s))
        ⟨0,0,0,0,0,16⟩) := by
  rw [List.foldl_map]
  refine kept_mem hg hg' (q:=fun i => numQ P win (srcAt P Tq Y i)) (fun i hi => ?_)
    (fun i hi hn' => ?_) (hP.small.trans (by norm_num))
  · exact numQ_ok hP hwin (hg' i hi) (srcAt_ok hP hy hT (hg' i hi))
  · rw [D.num_term y T win i]
    refine omit_cell hP hy hT hi (by omega) (hf.cell i hi hn') (F:=92) (fun k => ?_) (by norm_num) ?_
    · have h₁ := hP.centre win hwin
      have h₂ := hP.node i hi k
      calc
        _ ≤ |D.U win| + |D.u i k| := abs_sub _ _
        _ ≤ 92 := by linarith
    · have : (200:ℝ) ≤ n := by exact_mod_cast hn
      linarith

/-! ### Column speeds -/
theorem Mem.up {S : Shape} {M : Marks S.L} {x : ℝ} {A : Q} (h : Mem S M 56 x A) :
    Mem S M (56+60) x (A.times (2^60)) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times (2^60)).ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (((2:ℤ)^60:ℤ):ℝ)*x*2^56 = x*2^(56+60) := by push_cast; ring
  rwa [he] at h₅

theorem Mem.coefs {S : Shape} {M : Marks S.L} {x c : ℝ} {A : Q} (h : Mem S M 56 x A) {k : ℤ}
    (hc : |c*2^60-k| ≤ 1) : Mem S M (56+60) (x*c) ((A.times k).pad A.mag) := by
  have h₁ : Mem S M (56+60) (k*x/2^60) (A.times k) := by
    obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
    refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
    have he : (k:ℝ)*x/2^60*2^(56+60) = k*x*2^56 := by ring
    rwa [he]
  refine h₁.weaken ?_
  have he : x*c*2^(56+60) - (k:ℝ)*x/2^60*2^(56+60) = (c*2^60-k)*(x*2^56) := by ring
  rw [he,abs_mul]
  calc
    _ ≤ 1*(A.mag:ℝ) := mul_le_mul hc h.mag (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem add_pad (A B : Q) (n : ℕ) : (A.add B).pad n = A.add (B.pad n) := by
  simp [Q.add,Q.pad,Nat.add_assoc]

/-- Sum over the kept ends of one column. -/
theorem pair_sum (l : List (ℕ × Bool)) (hl : l.Nodup) (c : ℕ) (f : Bool → ℝ) :
    (l.map fun x => if x.1 = c then f x.2 else 0).sum =
      (if (c,false) ∈ l then f false else 0) + (if (c,true) ∈ l then f true else 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := List.nodup_cons.mp hl
    rw [List.map_cons,List.sum_cons,ih h₁.2]
    obtain ⟨a,e⟩ := x
    by_cases ha : a = c
    · subst ha
      cases e
      · have : (a,false) ∉ l := h₁.1
        simp [this]
      · have : (a,true) ∉ l := h₁.1
        simp [this]
        ring
    · have h₂ : ∀ e', ((c,e') = (a,e)) = False := fun e' => by
        simp only [Prod.mk.injEq,eq_iff_iff,iff_false,not_and]
        exact fun h => absurd h.symm ha
      simp [ha,h₂]

theorem jump_fold {S : Shape} {M : Marks S.L} (l : List (ℕ × Bool)) (c : ℕ) (f : Bool → ℝ)
    (q : ℕ × Bool → Q) (h : ∀ x ∈ l, x.1 = c → Mem S M 56 (f x.2) (q x)) {a : ℝ} {A : Q}
    (hA : Mem S M (56+60) a A) :
    Mem S M (56+60) (a+(l.map fun x => if x.1 = c then f x.2 else 0).sum)
      (l.foldl (fun (A : Q) x => bif Nat.beq x.1 c then A.add ((q x).times (2^60)) else A) A) := by
  induction l generalizing a A with
  | nil => simpa using hA
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,←add_assoc,List.foldl_cons]
    refine ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
    by_cases hx : x.1 = c
    · have hb : Nat.beq x.1 c = true := by rw [hx]; exact Nat.beq_refl c
      rw [if_pos hx,hb,cond_true]
      exact hA.add (h x List.mem_cons_self hx).up
    · have hb : Nat.beq x.1 c = false := by
        cases hh : Nat.beq x.1 c
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) hx
      rw [if_neg hx,hb,cond_false,add_zero]
      exact hA

/-- The computed speeds enclose the real ones. -/
theorem speeds_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hs : g.src.Nodup) {i₀ : ℕ} (hi₀ : i₀ < D.C) (f₀ : ℕ → ℝ) (dq : ℕ → Q) (jr : ℕ → Bool → ℝ)
    (jq : ℕ × Bool → Q) (hd : ∀ i ∈ g.near, Mem P.S M 56 (f₀ i) (dq i))
    (hj : ∀ x ∈ g.src, x.1 < P.U → Mem P.S M 56 (jr x.1 x.2) (jq x))
    (od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1)
    (oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1) :
    Fam P.U (speeds P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x.1,jq x)) i₀)
      (fun c q => Mem P.S M 56 (jr c false + jr c true +
        ∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i₀ c)) q) := by
  unfold speeds
  refine (Fam.range P.U).map _ fun c c' hc hcc => ?_
  subst hcc
  have h60 : 60 ≤ P.S.F.k := by have := hP.fits.wide; omega
  simp only [List.foldl_map]
  -- kept part
  have h₁ := jump_fold g.src c' (jr c') jq
    (fun x hx hxc => by have := hj x hx (hxc ▸ hc); rwa [hxc] at this) (zeroQ_ok P.S M (56+60))
  rw [zero_add,pair_sum g.src hs c' (jr c')] at h₁
  have h₂ := fold_add g.near (fun j => f₀ j*(D.q j c'-D.q i₀ c'))
    (fun j => ((dq j).times (((P.diff.getD i₀ []).getD j []).getD c' 0)).pad (dq j).mag)
    (fun j hj' => (hd j hj').coefs (hP.diff i₀ hi₀ j (hg' j hj') c' hc)) h₁
  simp only [←add_pad] at h₂
  have h₃ := Mem.down hP.fits h60 h₂
  refine h₃.weaken ?_
  rw [keep_sum hg hg' (fun j => f₀ j*(D.q j c'-D.q i₀ c'))]
  set kept := (g.near.map fun j => f₀ j*(D.q j c'-D.q i₀ c')).sum
  have h₄ := omitted (C:=D.C) (l:=g.near) (f:=fun j => f₀ j*(D.q j c'-D.q i₀ c')) (c:=1/2^56)
    (by positivity) (fun j hj' hn => by
      rw [le_div_iff₀ (by positivity),abs_mul]
      refine le_trans ?_ (od j hj' hn)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.size i₀ hi₀ j hj' c' hc)
        (abs_nonneg _)) (by positivity))
  set rest := ∑ j ∈ range D.C, if j ∈ g.near then 0 else f₀ j*(D.q j c'-D.q i₀ c')
  have h₅ : ∀ e, |jr c' e - (if (c',e) ∈ g.src then jr c' e else 0)| * 2^56 ≤ 1 := by
    intro e
    by_cases he : (c',e) ∈ g.src
    · simp [he]
    · rw [if_neg he,sub_zero]
      exact oj c' hc e he
  have h₆ : (jr c' false + jr c' true + (kept+rest))*2^56 -
      ((if (c',false) ∈ g.src then jr c' false else 0) + (if (c',true) ∈ g.src then jr c' true else 0) +
        kept)*2^56 =
      ((jr c' false - (if (c',false) ∈ g.src then jr c' false else 0)) +
        (jr c' true - (if (c',true) ∈ g.src then jr c' true else 0)) + rest)*2^56 := by ring
  rw [h₆,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)]
  have h₇ := abs_add_three (jr c' false - (if (c',false) ∈ g.src then jr c' false else 0))
    (jr c' true - (if (c',true) ∈ g.src then jr c' true else 0)) rest
  have h₈ : |rest| *2^56 ≤ 14 := by
    have h₉ := mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ 2^56)
    have h₀ : (D.C:ℝ) ≤ 14 := by exact_mod_cast hP.small
    refine h₉.trans (le_trans (le_of_eq ?_) h₀)
    field_simp
  have a₁ := h₅ false
  have a₂ := h₅ true
  have := mul_le_mul_of_nonneg_right h₇ (by positivity : (0:ℝ) ≤ 2^56)
  push_cast
  linarith

end W19
end

/- Source module: W19Good -/
@[expose] public section

/-! The whole row: `rowEval` encloses the site coefficients, the column speeds and the cut ends. -/
namespace W19
open Finset
set_option autoImplicit false

theorem unit_close : |unitR*2^62-unitN| ≤ 1 := by
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ha : ((unitN:ℝ)-1)/2^62 ≤ unitR := by
    unfold unitR
    rw [le_inv_comm₀ (by norm_num [unitN]) hs,Real.sqrt_le_iff]
    refine ⟨by norm_num [unitN],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left h₂.le (by norm_num)) ?_
    norm_num [unitN]
  have hb : unitR ≤ ((unitN:ℝ)+1)/2^62 := by
    unfold unitR
    rw [inv_le_comm₀ hs (by norm_num [unitN]),Real.le_sqrt' (by norm_num [unitN])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁.le (by norm_num))
    norm_num [unitN]
  rw [div_le_iff₀ (by positivity)] at ha
  rw [le_div_iff₀ (by positivity)] at hb
  rw [abs_le]
  constructor <;> linarith

variable {P : Panel} {M : Marks P.S.L} {D : Data}

theorem rowEval_eq (P : Panel) (g : Seg) (j : ℤ) : rowEval P g j =
    let Y := (shiftRow P j).1
    let W := cellAt P g.win
    let Rw := centred P.S Y W.U
    let T := tiltT P.S Rw W.tau (moments P.S P.MS W Rw).1
    rowCore P g Y (shiftRow P j).2 T (g.near.map (srcAt P T Y)) := by
  unfold rowEval
  simp only [Q.force_eq,momentsF_eq,srcAtF_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases hb : Nat.beq i g.win
  · rfl
  · have he : i = g.win := Nat.eq_of_beq_eq_true hb
    subst he
    rfl

/-- The real site factor of cell `i`: the coefficients of the series and its value. -/
noncomputable def siteK (D : Data) (y : ℝ) (i : ℕ) : ℝ := Real.exp (-((y-D.U i)^2/2))*unitR
noncomputable def siteV (D : Data) (y : ℝ) (i : ℕ) (β : ℝ) : ℝ :=
  siteK D y i*((((D.mean y-(y-D.U i))+β)*((y-D.U i)-β)+1)*Real.exp ((y-D.U i)*β))
noncomputable def priceV (D : Data) (y : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  Real.exp (-((y-D.v f e)^2/2))*unitR*(D.mean y-(y-D.v f e))
noncomputable def gradV (D : Data) (y J : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  priceV D y f e*((D.mean y-(y-D.v f e))*(y-D.v f e)/2+1)*J

structure RowGood (P : Panel) (M : Marks P.S.L) (D : Data) (g : Seg) (y J : ℝ) (o : RowOut) : Prop where
  site : Fam g.site.length o.site (fun a l => ∀ i, g.site[a]? = some i →
    Fam (P.MT+1) l (fun m q => Mem P.S M 56
      (siteC (siteK D y i) (y-D.U i) (D.mean y-(y-D.U i)) m) q))
  speed : Fam g.site.length o.speed (fun a l => ∀ i, g.site[a]? = some i →
    Fam P.U l (fun c q => Mem P.S M 56 (D.speed y J (cutAt P c) c i) q))
  rem : Fam g.site.length o.rem (fun a r => ∀ i, g.site[a]? = some i → ∀ b β : ℝ, 0 ≤ b →
    b*2^56 ≤ (cellAt P i).bz → |β| ≤ b → |siteV D y i β - ∑ m ∈ range (P.MT+1),
      siteC (siteK D y i) (y-D.U i) (D.mean y-(y-D.U i)) m*(4*β)^m| * 2^56 ≤ r)
  ends : Fam g.obs.length o.ends (fun a l => ∀ x, g.obs[a]? = some x →
    Mem P.S M 56 (priceV D y x.1 x.2) l.1 ∧
    Fam P.U l.2.1 (fun c q => Mem P.S M 56 (D.speed y J (cutAt P c) c (endAt x.1 x.2)) q) ∧
    Mem P.S M 56 (gradV D y J x.1 x.2) l.2.2)
  farSite : ∀ i < D.C, i ∉ g.site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
    |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1
  farPrice : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → ∀ c' < P.U,
    |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1
  farGrad : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64

/-- Sum of magnitudes. -/
theorem mag_fold {α : Type*} (l : List α) (q : α → Q) (f : α → ℝ)
    (h : ∀ x ∈ l, |f x| *2^56 ≤ (q x).mag) (a : ℕ) :
    (a:ℝ) + (l.map fun x => |f x|).sum*2^56 ≤ ((l.foldl (fun n x => n+(q x).mag) a:ℕ):ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.foldl_cons]
    refine le_trans ?_ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _)
    have := h x List.mem_cons_self
    push_cast
    linarith

theorem floor_two (n : ℕ) : (n:ℝ)+16 ≤ ((n/ONE+2:ℕ):ℝ)*2^56 := by
  have h := (Nat.lt_div_mul_add (a:=n) (b:=ONE) (by unfold ONE; positivity)).le
  have h₁ : (n:ℝ) ≤ ((n/ONE:ℕ):ℝ)*2^56+2^56 := by
    have : (n:ℝ) ≤ ((n/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h
    rw [ONE_real] at this
    exact this
  push_cast
  nlinarith

theorem unit_small : 0 ≤ unitR ∧ unitR ≤ 0.4 := by
  have h := unit_close
  have h₁ := (abs_le.mp h).2
  refine ⟨by unfold unitR; positivity,?_⟩
  have h₂ : unitR*2^62 ≤ 0.4*2^62 := by
    refine le_trans (by linarith : unitR*2^62 ≤ unitN+1) ?_
    norm_num [unitN]
  exact le_of_mul_le_mul_right h₂ (by positivity)

/-- Bounds for the polynomial factors once the row passes its size tests. -/
theorem poly_diff {h d : ℝ} (hh : |h| ≤ 126) (hd : |d| ≤ 112) : |h-d| ≤ 238 :=
  (abs_sub _ _).trans (by linarith)
theorem poly_tilt {h d : ℝ} (hh : |h| ≤ 126) (hd : |d| ≤ 112) : |(h-d)*d+1| ≤ 27000 := by
  calc
    _ ≤ |(h-d)*d| + |(1:ℝ)| := abs_add_le _ _
    _ ≤ 238*112+1 := by
      rw [abs_mul,abs_one]
      exact add_le_add (mul_le_mul (poly_diff hh hd) hd (abs_nonneg _) (by norm_num)) le_rfl
    _ ≤ _ := by norm_num

/-- A Gaussian factor whose exponent passes the observation test. -/
theorem far_obs {n ρ : ℕ} (hn : 0 < n) {z : ℝ} (hρ : ((ρ*ρ:ℕ):ℝ) ≤ z^2*2^112)
    (h : lnTwo n*ONE ≤ ρ*ρ) : Real.exp (-(z^2/2))*2^56*n ≤ 1 := by
  refine tiny hn ?_
  have h₁ : ((lnTwo n*ONE:ℕ):ℝ) ≤ ((ρ*ρ:ℕ):ℝ) := by exact_mod_cast h
  have h₂ := h₁.trans hρ
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₃ : (lnTwo n:ℝ)*2^56 ≤ (z^2*2^56)*2^56 := by
    have h₄ : ((lnTwo n*ONE:ℕ):ℝ) = (lnTwo n:ℝ)*2^56 := by rw [Nat.cast_mul,ONE_real]
    rw [h₄] at h₂
    calc
      _ ≤ _ := h₂
      _ = _ := by ring
  have h₅ := le_of_mul_le_mul_right h₃ hp
  calc
    _ ≤ _ := h₅
    _ = _ := by ring

structure SegOK (P : Panel) (D : Data) (g : Seg) : Prop where
  near : g.near.Nodup
  src : g.src.Nodup
  nearC : ∀ i ∈ g.near, i < D.C
  siteC : ∀ i ∈ g.site, i < D.C
  win : g.win < D.C
  obs : ∀ x ∈ g.obs, ∃ c < P.U, cutAt P c = x.1

theorem segOK_ok (hP : PanelOK P M D) {g : Seg} (h : segOK P g = true) : SegOK P D g := by
  unfold segOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  refine ⟨h₁,h₂,fun i hi => ?_,fun i hi => ?_,?_,fun x hx => ?_⟩
  · exact hP.len ▸ Nat.blt_eq.mp (h₃ i hi)
  · exact hP.len ▸ Nat.blt_eq.mp (h₄ i hi)
  · exact hP.len ▸ Nat.blt_eq.mp h₅
  · obtain ⟨c,hc,he⟩ := h₆ x hx
    exact ⟨c,hc,Nat.eq_of_beq_eq_true he⟩

structure FarOK (P : Panel) (D : Data) (g : Seg) (Y J T hw : Q) (v s : ℕ) : Prop where
  y : Y.mag ≤ 60*ONE
  j : J.mag ≤ 2*ONE
  w : hw.mag ≤ 20*ONE
  source : FarSrc P D g Y T (50000*v)
  site : ∀ i < D.C, i ∉ g.site → lnTwo (50000*s)*ONE ≤
    gapN Y (cellAt P i).U (cellAt P i).bz*gapN Y (cellAt P i).U (cellAt P i).bz
  obs : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → lnTwo (50000*s)*ONE ≤
    gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0

theorem farOK_ok (hP : PanelOK P M D) {g : Seg} {Y J T hw V : Q} {s : ℕ}
    (h : farOK P g Y J T hw V s = true) : FarOK P D g Y J T hw ((V.mag/ONE+1)*4) s := by
  unfold farOK at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    List.contains_iff_mem,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hb : ∀ e : Bool, e ∈ [false,true] := fun e => by cases e <;> simp
  refine ⟨h₁,h₂,h₃,⟨fun i hi hn => ?_,fun c hc e hn => ?_⟩,fun i hi hn => ?_,fun c hc e hn => ?_⟩
  · have := ((h₄ i (hP.len.symm ▸ hi)).1).resolve_left hn
    push_cast at this ⊢
    exact this
  · have := ((h₅ c hc e (hb e)).1).resolve_left hn
    push_cast at this ⊢
    exact this
  · exact ((h₄ i (hP.len.symm ▸ hi)).2).resolve_left hn
  · exact ((h₅ c hc e (hb e)).2).resolve_left hn

end W19
end
