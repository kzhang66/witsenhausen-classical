/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PL3
public import WitsBenchmark.PEval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

public import WitsBenchmark.D_d1
public import WitsBenchmark.V14OuterArc_M
public import Mathlib.Data.List.GetD








public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.List.GetD



public import WitsBenchmark.PracFarGrid_M
public import WitsBenchmark.PracGridDebit
public import WitsBenchmark.PracRuleNode





public import WitsBenchmark.E18Grid
public import WitsBenchmark.E18Vary
public import WitsBenchmark.CP67Derivative_T
public import WitsBenchmark.CP63Price
public import WitsBenchmark.CP48Integrated_T
public import WitsBenchmark.V14TabPiCheck
public import WitsBenchmark.BpDef


public import WitsBenchmark.PanStatements

/- Source module: PanA1 -/
@[expose] public section

/-! Lane A, file 1: every step of the packed arithmetic with the exactly computed function.
`Is U d a`: the number `U` holds the polynomial function `a` of degree at most `d`. A step either fails for every type of result, or goes on with
one number, for every type of result and every continuation (`Runs`). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

def Is (U d : ℕ) (a : ℝ → ℝ) : Prop := ∃ p, Pol U p ∧ (∀ k, d < k → p.coeff k = 0) ∧ ∀ v : ℝ, a v = aeval v p/2^104
/-- rounding error of a reduction without dropped digits -/
noncomputable def e0 : ℝ := 24/2^104

section
variable {U V W d d' : ℕ} {a b c : ℝ → ℝ}
theorem Is.mono (h : Is U d a) (hd : d ≤ d') : Is U d' a := let ⟨p,h1,h2,h3⟩ := h; ⟨p,h1,fun k hk => h2 k (by omega),h3⟩
theorem Is.has (h : Is U d a) {f : ℝ → ℝ} {r : ℝ} (hf : ∀ v : ℝ, |v| ≤ 1 → |f v - a v| ≤ r) : Has U f r :=
  let ⟨p,h1,_,h3⟩ := h; ⟨p,h1,fun v hv => by rw [← h3]; exact hf v hv⟩
end

def Runs {α : Type} (c : ∀ β : Type, β → (α → β) → β) (P : α → Prop) : Prop :=
  (∀ (β : Type) (z : β) (k : α → β), c β z k = z) ∨ ∃ U, (∀ (β : Type) (z : β) (k : α → β), c β z k = k U) ∧ P U
section
variable {α α' : Type}
theorem Runs.hit {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} (h : Runs c P) {β : Type} {z w : β} {K : α → β} (h' : c β z K = w) (hz : z ≠ w) :
    ∃ U, (∀ (β : Type) (z : β) (k : α → β), c β z k = k U) ∧ P U ∧ K U = w := by
  rcases h with h | ⟨U,h1,h2⟩
  · exact absurd ((h β z K).symm.trans h') hz
  · exact ⟨U,h1,h2,(h1 β z K).symm.trans h'⟩
theorem Runs.imp {c : ∀ β : Type, β → (α → β) → β} {P Q : α → Prop} (h : Runs c P) (hPQ : ∀ U, P U → Q U) : Runs c Q :=
  Or.imp id (fun ⟨U,h1,h2⟩ => ⟨U,h1,hPQ U h2⟩) h
theorem Runs.bind {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} {f : α → ∀ β : Type, β → (α' → β) → β} {Q : α' → Prop} (h : Runs c P)
    (hf : ∀ U, P U → Runs (f U) Q) : Runs (fun β z k => c β z (fun U => f U β z k)) Q := by
  rcases h with h | ⟨U,h1,h2⟩
  · exact Or.inl fun β z k => h β z _
  · rcases hf U h2 with h | ⟨V,h3,h4⟩
    · exact Or.inl fun β z k => (h1 β z _).trans (h β z k)
    · exact Or.inr ⟨V,fun β z k => (h1 β z _).trans (h3 β z k),h4⟩
theorem Runs.ret {P : α → Prop} {a : α} (h : P a) : Runs (fun _ _ k => k a) P := Or.inr ⟨a,fun _ _ _ => rfl,h⟩
end

theorem red_all (T M s E : ℕ) : (∀ (β : Type) (z : β) (k : ℕ → β), red T M s z E k = z) ∨
    ∀ (β : Type) (z : β) (k : ℕ → β), red T M s z E k = k (Nat.shiftRight (Nat.land E M) s) := by
  by_cases hc : Nat.beq (Nat.land E T) PP = true
  · right; intro β z k; rw [red, fc_eq, gd_eq, if_pos hc, fc_eq]
  · left; intro β z k; rw [red, fc_eq, gd_eq, if_neg hc]

theorem red_is {T M s t B : ℕ} (hc : RC T M s t B) {a b : ℕ} {q : ℤ[X]} (hq0 : ∀ k, 48 ≤ k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) (hE : (a : ℤ) - b = pkz q + B) :
    Runs (fun _ z k => red T M s z (Nat.sub a b) k) fun W => ∃ c, Is W 23 c ∧ (∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ ep s t) ∧
      ∀ d ≤ 23, (∀ k, d < k → q.coeff k = 0) → Is W d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ e0 := by
  have h0 := bias_pos hc.hB hq0 hq
  have hE' : ((Nat.sub a b : ℕ) : ℤ) = pkz q + B := by
    rw [← hE] at h0 ⊢; exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp h0)
  rcases red_all T M s (Nat.sub a b) with h | h
  · exact Or.inl h
  refine Or.inr ⟨_, h, ?_⟩
  rcases red_ok hc.hT hc.hM hc.hB hc.hs hc.ht (z := (none : Option ℕ)) (k := some) hq0 hq hE' with h' | ⟨U, p, h1, h2, h3, h4⟩
  · rw [h] at h'; exact absurd h' (Option.some_ne_none _)
  rw [h] at h1; rw [Option.some.inj h1]
  have hvk : ∀ v : ℝ, |v| ≤ 1 → ∀ k, |v^k| ≤ 1 := fun v hv k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
  have key : ∀ v : ℝ, |v| ≤ 1 → |aeval v p / 2^104 - aeval v q / 2^(s+104)| ≤ e0 + ∑ k ∈ Finset.range 24, |(q.coeff (24+k) : ℝ)|/2^(s+104) := by
    intro v hv
    rw [abs_sub_comm, aeval_eq (n := 24+24) (by norm_num) (fun k hk => hq0 k hk), aeval_eq (n := 24) (by norm_num) h2.deg, sum_range_add, add_div, add_sub_right_comm, sum_div, sum_div,
      ← sum_sub_distrib, sum_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1/2^104) fun k hk => ?_).trans (by simp [e0]; norm_num))
      rw [h3 k (Finset.mem_range.mp hk)]
      have hs : (0:ℤ) < 2^s := by positivity
      have e1 := Int.emod_add_mul_ediv (q.coeff k) (2^s)
      have e2 := Int.emod_nonneg (q.coeff k) hs.ne'
      have e3 := Int.emod_lt_of_pos (q.coeff k) hs
      set m := q.coeff k % 2^s
      set d := q.coeff k / 2^s
      have e4 : (q.coeff k : ℝ) = m + 2^s * d := by rw [← e1]; push_cast; ring
      have e5 : (0:ℝ) ≤ m := by exact_mod_cast e2
      have e6 : (m:ℝ) ≤ 2^s := by exact_mod_cast e3.le
      have : (q.coeff k : ℝ) * v^k / 2^(s+104) - (d:ℝ) * v^k / 2^104 = (m / 2^s) * v^k / 2^104 := by
        rw [e4, pow_add]; field_simp; (try ring)
      rw [this, abs_div, abs_mul, abs_of_nonneg (div_nonneg e5 (by positivity)), abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_one₀ ((div_le_one (by positivity)).mpr e6) (abs_nonneg _) (hvk v hv k)) (by positivity)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2^(s+104) by positivity)]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hvk v hv _) (abs_nonneg _)).trans (by rw [mul_one])) (by positivity)
  have hz : ∀ k, q.coeff k = 0 → p.coeff k = 0 := fun k hk => by
    by_cases h24 : k < 24
    · rw [h3 k h24, hk, Int.zero_ediv]
    · exact h2.deg k (by omega)
  refine ⟨fun v => aeval v p/2^104, ⟨p, h2, fun k hk => h2.deg k (by omega), fun _ => rfl⟩, fun v hv => (key v hv).trans ?_, fun d hd hq' =>
    ⟨⟨p, h2, fun k hk => hz k (hq' k hk), fun _ => rfl⟩, fun v hv => (key v hv).trans (le_of_eq ?_)⟩⟩
  · unfold ep e0
    refine add_le_add le_rfl ((sum_le_sum (g := fun _ => (2:ℝ)^t/2^(s+104)) fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)).trans (by simp; rw [mul_div_assoc]))
    exact_mod_cast h4 (24+k) (by omega)
  · rw [sum_eq_zero fun k _ => by rw [hq' (24+k) (by omega), Int.cast_zero, abs_zero, zero_div], add_zero]

/-! ### Products -/
theorem mul_deg {p q : ℤ[X]} {d d' : ℕ} (hp : ∀ k, d < k → p.coeff k = 0) (hq : ∀ k, d' < k → q.coeff k = 0) (k : ℕ) (hk : d+d' < k) : (p*q).coeff k = 0 := by
  rw [coeff_mul]; refine sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : d < x.1
  · rw [hp _ h, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

theorem mul_is {T M s t B C : ℕ} (hc : RC T M s t B) (hC : C = N0*N0+B) {U V d d' : ℕ} {a b : ℝ → ℝ} (hU : Is U d a) (hV : Is V d' b) :
    Runs (fun _ z k => red T M s z (Nat.sub (Nat.add (Nat.mul U V) C) (Nat.mul N0 (Nat.add U V))) k) fun W => ∃ c, Is W 23 c ∧
      (∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v*(2^104/2^s)| ≤ ep s t) ∧ (d+d' ≤ 23 → Is W (d+d') c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v*(2^104/2^s)| ≤ e0) := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  obtain ⟨q, hq, hqd, hqa⟩ := hV
  have e : ∀ v : ℝ, aeval v (p*q) / (2:ℝ)^(s+104) = a v*b v*(2^104/2^s) := fun v => by rw [hpa, hqa, map_mul, pow_add]; field_simp; (try ring)
  refine (red_is hc (q := p*q) (mul_coeff_zero hp.deg hq.deg)
    (fun k => (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k).trans (by norm_num)) ?_).imp fun W => ?_
  · have h1 := hp.eq; have h2 := hq.eq
    show ((U*V+C : ℕ) : ℤ) - ((N0*(U+V) : ℕ) : ℤ) = _
    rw [hC]; push_cast; rw [h1, h2, show pkz (p*q) = pkz p * pkz q from eval_mul]; ring
  · rintro ⟨c, h1, h2, h3⟩
    simp only [e] at h2 h3
    exact ⟨c, h1, h2, fun hd => h3 _ hd (mul_deg hpd hqd)⟩

theorem mr_is {U V d d' : ℕ} {a b : ℝ → ℝ} (hU : Is U d a) (hV : Is V d' b) :
    Runs (fun _ z k => mr z U V k) fun W => ∃ c, Is W 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v| ≤ ep 104 120 :=
  (mul_is rc4 C4_eq hU hV).imp fun _ ⟨c, h1, h2, _⟩ => ⟨c, h1, fun v hv => by simpa using h2 v hv⟩

/-- `2 a b - w` without dropped digits -/
theorem dbl_is {T M t B K : ℕ} (hc : RC T M 104 t B) (hC : K = 2*(N0*N0)+N0*2^104+B) {U V W d₁ d₂ d₃ d : ℕ} {a b w : ℝ → ℝ} (hU : Is U d₁ a) (hV : Is V d₂ b) (hW : Is W d₃ w)
    (h12 : d₁+d₂ ≤ d) (h3 : d₃ ≤ d) (hd : d ≤ 23) : Runs (fun _ z k => red T M 104 z (Nat.sub (Nat.add (Nat.shiftLeft (Nat.mul U V) 1) K)
    (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add U V) 1)) (Nat.shiftLeft W 104))) k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (2*(a v*b v) - w v)| ≤ e0 := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  obtain ⟨q, hq, hqd, hqa⟩ := hV
  obtain ⟨w', hw, hwd, hwa⟩ := hW
  have e : ∀ v : ℝ, aeval v (C 2*(p*q) - C (2^104)*w' : ℤ[X]) / (2:ℝ)^(104+104) = 2*(a v*b v) - w v := fun v => by
    rw [hpa, hqa, hwa, map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, pow_add]; simp only [algebraMap_int_eq, eq_intCast]; push_cast; field_simp; (try ring)
  refine (red_is hc (q := C 2*(p*q) - C (2^104)*w') (fun k hk => ?_) (fun k => ?_) ?_).imp fun Y => ?_
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_coeff_zero hp.deg hq.deg k hk, hw.deg k (by omega)]; simp
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    refine (abs_coeff_sub (A := 2*(24*(2^124*2^124))) (B := 2^104*2^124) ?_ ?_).trans (by norm_num)
    · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k) (by norm_num)
    · rw [abs_mul, abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hw.coeff_abs k) (by positivity)
  · have h1 := hp.eq; have h2 := hq.eq; have h3 := hw.eq
    show ((((U*V) <<< 1)+_ : ℕ) : ℤ) - ((N0*((U+V) <<< 1) + W <<< 104 : ℕ) : ℤ) = _
    have h4 : pkz (C 2*(p*q) - C (2^104)*w') = 2*(pkz p*pkz q) - 2^104*pkz w' := by simp only [pkz, eval_sub, eval_mul, eval_C]
    rw [h4, hC, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; push_cast; rw [h1, h2, h3]; ring
  · rintro ⟨c, _, _, h5⟩
    simp only [e] at h5
    refine ⟨c, h5 d hd fun k hk => ?_⟩
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_deg hpd hqd k (by omega), hwd k (by omega)]; simp
theorem mrd_is {U V W d₁ d₂ d₃ : ℕ} (d : ℕ) {a b w : ℝ → ℝ} (hU : Is U d₁ a) (hV : Is V d₂ b) (hW : Is W d₃ w)
    (h12 : d₁+d₂ ≤ d) (h3 : d₃ ≤ d) (hd : d ≤ 23) : Runs (fun _ z k => mrd z U V W k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (2*(a v*b v) - w v)| ≤ e0 := dbl_is rc4 CD_eq hU hV hW h12 h3 hd

/-! ### Linear steps: a number `P-N` with the polynomial `q` -/
theorem lin_is {T M s t B : ℕ} (hc : RC T M s t B) {P N d : ℕ} {q : ℤ[X]} (h : (P:ℤ) - N = pkz q) (hd : d ≤ 23) (hq0 : ∀ k, d < k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) : Runs (fun _ z k => red T M s z (Nat.sub (Nat.add P B) N) k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ e0 := by
  refine (red_is hc (q := q) (fun k hk => hq0 k (by omega)) hq ?_).imp fun Y ⟨c, _, _, h5⟩ => ⟨c, h5 d hd hq0⟩
  show ((P+B : ℕ):ℤ) - N = _
  push_cast; rw [← h]; ring

/-- product with a constant -/
theorem mc_is {U d : ℕ} {a : ℝ → ℝ} (hU : Is U d a) (hd : d ≤ 23) {q : ℕ} (hq : q ≤ 2^130) :
    Runs (fun _ z k => mc z q U k) fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*(q/2^104)| ≤ e0 := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  refine (lin_is rc4 (P := U*q) (N := N0*q) (q := C (q:ℤ)*p) (d := d) ?_ hd (fun k hk => ?_) fun k => ?_).imp fun Y ⟨c, h1, h2⟩ => ⟨c, h1, fun v hv => ?_⟩
  · simp only [pkz, eval_mul, eval_C]; push_cast; rw [hp.eq, pkz]; ring
  · rw [coeff_C_mul, hpd k hk, mul_zero]
  · rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
    have : (q:ℤ) ≤ 2^130 := by exact_mod_cast hq
    exact (mul_le_mul this (hp.coeff_abs k) (abs_nonneg _) (by positivity)).trans (by norm_num)
  · have := h2 v hv
    rwa [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast, show (q:ℝ)*aeval v p/2^(104+104) = a v*(q/2^104) by rw [hpa, pow_add]; field_simp; (try ring)] at this

/-- the exact combination in `dotI` -/
theorem dotI_is (d D : ℕ) (cs : List ℤ) : ∀ {Us : List ℕ} {a : ℕ → ℝ → ℝ}, (∀ n < Us.length, Is (Us.getD n 0) D (a n)) → ∀ (P N : ℕ),
    ∃ (P' N' : ℕ) (q : ℤ[X]), (∀ (β : Type) (k : ℕ → ℕ → β), dotI d cs Us P N k = k P' N') ∧ (P':ℤ) - N' = P - N + pkz q ∧ (∀ k, D < k → q.coeff k = 0) ∧
      (∀ k, |q.coeff k| ≤ ia d cs * 2^124) ∧ ∀ v : ℝ, aeval v q/2^(104+104) = ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v := by
  induction cs with
  | nil => 
    intro Us a _ P N
    exact ⟨P, N, 0, fun _ _ => rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => by simp [ia], fun v => by simp⟩
  | cons c cs ih =>
    intro Us a hU P N
    cases Us with
    | nil =>
      refine ⟨P, N, 0, fun _ _ => rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => ?_, fun v => by simp⟩
      rw [coeff_zero, abs_zero]; exact mul_nonneg (List.sum_nonneg (by simp)) (by positivity)
    | cons U Us =>
      obtain ⟨p, hp, hpd, hpa⟩ : Is U D (a 0) := by simpa using hU 0 (by simp)
      have hU' : ∀ n < Us.length, Is (Us.getD n 0) D (fun v => a (n+1) v) := fun n hn => by simpa using hU (n+1) (by simpa using hn)
      have key : ∃ P1 N1 : ℕ, (∀ (β : Type) (k : ℕ → ℕ → β), dotI d (c::cs) (U::Us) P N k = dotI d cs Us P1 N1 k) ∧ (P1:ℤ) - N1 = P - N + ic d c * pkz p := by
        cases c with
        | ofNat c =>
          refine ⟨P + U*(c <<< 104 / d), N + N0*(c <<< 104 / d), fun β k => ?_, ?_⟩
          · exact fc3 (c <<< 104 / d) (fun c => P + U*c) (fun c => N + N0*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
        | negSucc c =>
          refine ⟨P + N0*((c+1) <<< 104 / d), N + U*((c+1) <<< 104 / d), fun β k => ?_, ?_⟩
          · exact fc3 ((c+1) <<< 104 / d) (fun c => P + N0*c) (fun c => N + U*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
      obtain ⟨P1, N1, e1, e2⟩ := key
      obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := ih hU' P1 N1
      refine ⟨P', N', C (ic d c)*p + q, fun β k => (e1 β k).trans (h1 β k), ?_, fun k hk => ?_, fun k => ?_, fun v => ?_⟩
      · rw [h2, e2]; simp only [pkz, eval_add, eval_mul, eval_C]; ring
      · rw [coeff_add, coeff_C_mul, hpd k hk, h3 k hk]; simp
      · rw [coeff_add, coeff_C_mul]
        refine (abs_add_le _ _).trans ?_
        rw [show ia d (c::cs) * 2^124 = |ic d c| * 2^124 + ia d cs * 2^124 by simp only [ia, List.map_cons, List.sum_cons]; ring, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp.coeff_abs k) (abs_nonneg _)) (h4 k)
      · rw [map_add, map_mul, aeval_C, add_div, h5, List.length_cons, List.length_cons, Nat.succ_min_succ, sum_range_succ', List.getD_cons_zero, hpa, pow_add]
        simp only [algebraMap_int_eq, eq_intCast, List.getD_cons_succ]
        rw [add_comm]; congr 1; field_simp

/-- **a linear combination with a start** `q0` -/
theorem dot_is (d : ℕ) {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) {P N : ℕ} {q0 : ℤ[X]}
    (h0 : (P:ℤ) - N = pkz q0) (hq0 : ∀ k, D < k → q0.coeff k = 0) (hq1 : ∀ k, |q0.coeff k| ≤ 2^253) (hia : ia d cs ≤ 2^129) :
    Runs (fun _ z k => dotI d cs Us P N fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (aeval v q0/2^(104+104) + ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v)| ≤ e0 := by
  obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := dotI_is d D cs hU P N
  have := (lin_is rc4 (P := P') (N := N') (q := q0+q) (d := D) (by rw [show pkz (q0+q) = pkz q0 + pkz q from eval_add, h2, h0]) hD
    (fun k hk => by rw [coeff_add, hq0 k hk, h3 k hk, add_zero]) (fun k => ?_)).imp fun Y ⟨c, h6, h7⟩ => (⟨c, h6, fun v hv => by
      have := h7 v hv; rwa [map_add, add_div, h5] at this⟩ : ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (aeval v q0/2^(104+104) + ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v)| ≤ e0)
  · rcases this with h | ⟨U, h, h'⟩
    · exact Or.inl fun β z k => (h1 β _).trans (h β z k)
    · exact Or.inr ⟨U, fun β z k => (h1 β _).trans (h β z k), h'⟩
  · rw [coeff_add]
    have h6 : ia d cs * 2^124 ≤ 2^129*2^124 := Int.mul_le_mul_of_nonneg_right hia (by positivity)
    exact ((abs_add_le _ _).trans (add_le_add (hq1 k) ((h4 k).trans h6))).trans (by norm_num)

theorem comb_is {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) (hia : ia SC cs ≤ 2^129) :
    Runs (fun _ z k => comb z Us 0 0 cs k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - ∑ n ∈ Finset.range (min cs.length Us.length), (ic SC (cs.getD n 0):ℝ)/2^104*a n v| ≤ e0 :=
  (dot_is SC hD cs hU (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => coeff_zero k) (fun k => by simp) hia).imp fun _ ⟨c, h1, h2⟩ =>
    ⟨c, h1, fun v hv => by simpa using h2 v hv⟩
theorem combC_is {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) (hia : ia (2^104) cs ≤ 2^129) :
    Runs (fun _ z k => combC z Us cs k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - ∑ n ∈ Finset.range (min cs.length Us.length), (ic (2^104) (cs.getD n 0):ℝ)/2^104*a n v| ≤ e0 :=
  (dot_is (2^104) hD cs hU (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => coeff_zero k) (fun k => by simp) hia).imp fun _ ⟨c, h1, h2⟩ =>
    ⟨c, h1, fun v hv => by simpa using h2 v hv⟩
end Pan
end

/- Source module: PanA2 -/
@[expose] public section

/-! Lane A, file 2: Chebyshev polynomials: product formula, orthogonality, bounds of the coefficients from a bound of the function, sizes on
`[-1.05,1.05]` and `[-1.15,1.15]`. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan.A
open Real Finset
open Wits.Gaussian.V14.Outer (cheb evaluate recur cheb_majorant cheb_progress)

theorem cheb_T (n : ℕ) (x : ℝ) : cheb n x = (Polynomial.Chebyshev.T ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,ih,ik]; push_cast
    rw [Polynomial.Chebyshev.T_add_two]; simp
theorem cheb_mul (m d : ℕ) (x : ℝ) : cheb (m+(m+d)) x = 2*(cheb m x*cheb (m+d) x)-cheb d x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℝ ((m+d:ℕ):ℤ) (m:ℤ))
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat] at h
  rw [cheb_T,cheb_T m,cheb_T (m+d),cheb_T d]
  rw [show (((m+(m+d):ℕ)):ℤ) = ((m+d:ℕ):ℤ)+(m:ℤ) by push_cast; ring]
  rw [show ((m+d:ℕ):ℤ)-(m:ℤ) = (d:ℤ) by push_cast; ring] at h
  linarith
theorem cheb_cos (n : ℕ) (θ : ℝ) : cheb n (cos θ) = cos (n*θ) := by
  rw [cheb_T,Polynomial.Chebyshev.T_real_cos]; push_cast; rfl

theorem int_cos (k : ℤ) (hk : k ≠ 0) : ∫ θ in (0:ℝ)..π, cos (k*θ) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk',integral_cos,mul_zero,sin_zero,sub_zero,sin_int_mul_pi,smul_zero]
theorem orth (m n : ℕ) : ∫ θ in (0:ℝ)..π, cos (m*θ)*cos (n*θ) = if m = n then (if n = 0 then π else π/2) else 0 := by
  have e : ∀ θ : ℝ, cos (m*θ)*cos (n*θ) = (cos (((m-n:ℤ):ℝ)*θ)+cos (((m+n:ℤ):ℝ)*θ))/2 := fun θ => by
    push_cast; rw [sub_mul,add_mul,cos_sub,cos_add]; ring
  have hc : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ => cos ((k:ℝ)*θ)) MeasureTheory.volume 0 π := fun k => (by fun_prop : Continuous fun θ : ℝ => cos ((k:ℝ)*θ)).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hc _) (hc _)]
  have h1 : (∫ θ in (0:ℝ)..π, cos (((0:ℤ):ℝ)*θ)) = π := by simp
  split_ifs with h h'
  · subst h; subst h'; simp
  · subst h; rw [sub_self,h1,int_cos _ (by omega)]; ring
  · rw [int_cos _ (by omega),int_cos _ (by omega)]; ring

/-- **coefficients from a bound on `[-1,1]`** -/
theorem coeff_bound {N : ℕ} {a : ℕ → ℝ} {B : ℝ} (h : ∀ x : ℝ, |x| ≤ 1 → |∑ n ∈ range N, cheb n x*a n| ≤ B) {n : ℕ} (hn : n < N) : |a n| ≤ 2*B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 (by simp))
  have h1 : ∫ θ in (0:ℝ)..π, (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ) = a n*(if n = 0 then π else π/2) := by
    simp only [cheb_cos,sum_mul]
    rw [intervalIntegral.integral_finsetSum fun (k:ℕ) _ => (by fun_prop : Continuous fun θ : ℝ => cos ((k:ℝ)*θ)*a k*cos ((n:ℝ)*θ)).intervalIntegrable _ _]
    have e : ∀ k ∈ range N, ∫ θ in (0:ℝ)..π, cos (k*θ)*a k*cos (n*θ) = if k = n then a n*(if n = 0 then π else π/2) else 0 := fun k _ => by
      have : ∀ θ : ℝ, cos (k*θ)*a k*cos (n*θ) = a k*(cos (k*θ)*cos (n*θ)) := fun θ => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul,orth]
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk]
    rw [sum_congr rfl e,sum_ite_eq',if_pos (mem_range.mpr hn)]
  have h2 : |∫ θ in (0:ℝ)..π, (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ)| ≤ B*π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := B) (f := fun θ => (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ)) fun θ _ => by
      rw [norm_eq_abs,abs_mul]
      exact (mul_le_mul (h _ (abs_cos_le_one θ)) (abs_cos_le_one _) (abs_nonneg _) hB).trans (by rw [mul_one])
    rwa [norm_eq_abs,sub_zero,abs_of_pos pi_pos] at this
  rw [h1,abs_mul] at h2
  have hp := pi_pos
  have h3 : π/2 ≤ |(if n = 0 then π else π/2)| := by split_ifs <;> rw [abs_of_pos (by positivity)]; linarith
  have h4 := (mul_le_mul_of_nonneg_left h3 (abs_nonneg (a n))).trans h2
  refine le_of_not_gt fun hh => ?_
  have := mul_lt_mul_of_pos_right hh (half_pos hp)
  linarith

theorem evaluate_sum {α : Type} (x : ℝ) (u : α → ℝ) (d : α) (xs : List α) : ∀ k, evaluate x u k xs = ∑ n ∈ range xs.length, cheb (k+n) x*u (xs.getD n d) := by
  induction xs with
  | nil => intro k; simp [evaluate]
  | cons c cs ih =>
    intro k; rw [evaluate,ih,List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,Nat.add_zero]
    rw [add_comm]; congr 1; exact sum_congr rfl fun n _ => by rw [show k+1+n = k+(n+1) by omega]

/-- upper bounds of `T_n(1.05)` and of the error of the computed values in units `2^-104` -/
def F5 : ℕ → ℝ := fun n => ([1,1.05,1.205,1.4805,1.905,2.52,3.387,4.594,6.26,8.55,11.7,16.02,21.95,30.09,41.3,56.6,77.6,106.4,146,200,275].getD n 0)
theorem cheb5 {x : ℝ} (hx : |x| ≤ 1.05) {n : ℕ} (hn : n < 21) : |cheb n x| ≤ F5 n := by
  refine (cheb_majorant (by norm_num) hx n).trans ?_
  have h0 : cheb 0 (1.05:ℝ) = 1 := rfl
  have h1 : cheb 1 (1.05:ℝ) = 1.05 := rfl
  have h2 : cheb 2 (1.05:ℝ) = 2*1.05*1.05-1 := by rw [recur,h0,h1]
  have ST : ∀ m d (A B D E : ℝ), cheb m (1.05:ℝ) ≤ A → cheb (m+d) (1.05:ℝ) ≤ B → D ≤ cheb d (1.05:ℝ) → 2*(A*B)-D ≤ E → cheb (m+(m+d)) (1.05:ℝ) ≤ E := by
    intro m d A B D E ha hb hd he
    have p : 0 ≤ cheb (m+d) (1.05:ℝ) := zero_le_one.trans (cheb_progress (by norm_num) _).1
    have q : 0 ≤ cheb m (1.05:ℝ) := zero_le_one.trans (cheb_progress (by norm_num) _).1
    rw [cheb_mul]; have := mul_le_mul ha hb p (q.trans ha); linarith
  have l0 : (1:ℝ) ≤ cheb 0 (1.05:ℝ) := h0.ge
  have l1 : (1.05:ℝ) ≤ cheb 1 (1.05:ℝ) := h1.ge
  have u2 : cheb 2 (1.05:ℝ) ≤ 1.205 := by rw [h2]; norm_num
  have u3 := ST 1 1 1.05 1.205 1.05 1.4805 h1.le u2 l1 (by norm_num)
  have u4 := ST 2 0 1.205 1.205 1 1.90405 u2 u2 l0 (by norm_num)
  have u5 := ST 2 1 1.205 1.4805 1.05 2.51801 u2 u3 l1 (by norm_num)
  have u6 := ST 3 0 1.4805 1.4805 1 3.3838 u3 u3 l0 (by norm_num)
  have u7 := ST 3 1 1.4805 1.90405 1.05 4.588 u3 u4 l1 (by norm_num)
  have u8 := ST 4 0 1.90405 1.90405 1 6.251 u4 u4 l0 (by norm_num)
  have u9 := ST 4 1 1.90405 2.51801 1.05 8.539 u4 u5 l1 (by norm_num)
  have u10 := ST 5 0 2.51801 2.51801 1 11.681 u5 u5 l0 (by norm_num)
  have u11 := ST 5 1 2.51801 3.3838 1.05 15.992 u5 u6 l1 (by norm_num)
  have u12 := ST 6 0 3.3838 3.3838 1 21.901 u6 u6 l0 (by norm_num)
  have u13 := ST 6 1 3.3838 4.588 1.05 30.001 u6 u7 l1 (by norm_num)
  have u14 := ST 7 0 4.588 4.588 1 41.1 u7 u7 l0 (by norm_num)
  have u15 := ST 7 1 4.588 6.251 1.05 56.31 u7 u8 l1 (by norm_num)
  have u16 := ST 8 0 6.251 6.251 1 77.16 u8 u8 l0 (by norm_num)
  have u17 := ST 8 1 6.251 8.539 1.05 105.71 u8 u9 l1 (by norm_num)
  have u18 := ST 9 0 8.539 8.539 1 144.83 u9 u9 l0 (by norm_num)
  have u19 := ST 9 1 8.539 11.681 1.05 198.45 u9 u10 l1 (by norm_num)
  have u20 := ST 10 0 11.681 11.681 1 271.9 u10 u10 l0 (by norm_num)
  norm_num at u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  interval_cases n <;> simp only [F5,List.getD_cons_zero,List.getD_cons_succ]
  · exact h0.le
  · exact h1.le
  · exact u2
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem cheb15 {z : ℝ} (hz : |z| ≤ 1.15) {n : ℕ} (hn : n < 11) : |cheb n z| ≤ (Pan.TW15.getD n 0:ℕ)/1024 := by
  refine (cheb_majorant (by norm_num) hz n).trans ?_
  have h0 : cheb 0 (1.15:ℝ) = 1 := rfl
  have h1 : cheb 1 (1.15:ℝ) = 1.15 := rfl
  have h2 : cheb 2 (1.15:ℝ) = 1.645 := by rw [recur,h0,h1]; norm_num
  have h3 : cheb 3 (1.15:ℝ) = 2.6335 := by rw [recur,h2,h1]; norm_num
  have h4 : cheb 4 (1.15:ℝ) = 4.41205 := by rw [recur,h3,h2]; norm_num
  have h5 : cheb 5 (1.15:ℝ) = 7.514215 := by rw [recur,h4,h3]; norm_num
  have h6 : cheb 6 (1.15:ℝ) = 12.8706445 := by rw [recur,h5,h4]; norm_num
  have h7 : cheb 7 (1.15:ℝ) = 22.08826735 := by rw [recur,h6,h5]; norm_num
  have h8 : cheb 8 (1.15:ℝ) = 37.932370405 := by rw [recur,h7,h6]; norm_num
  have h9 : cheb 9 (1.15:ℝ) = 65.1561845815 := by rw [recur,h8,h7]; norm_num
  have h10 : cheb 10 (1.15:ℝ) = 111.92685413245 := by rw [recur,h9,h8]; norm_num
  interval_cases n <;> simp only [Pan.TW15,List.getD_cons_zero,List.getD_cons_succ,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10] <;> norm_num
end PanPlan.A
end
end

/- Source module: PanA3 -/
@[expose] public section

/-! Lane A, file 3: Chebyshev values at the phase, combinations with the trial coefficients, derivatives, one site. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep mrd chebs comb combC combs SC ic ia pkz)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate recur cheb_majorant cheb_progress)

/-- `U` holds `T_n(X v)` up to `e` units -/
def CT (X : ℝ → ℝ) (U n : ℕ) (e : ℝ) : Prop := ∃ c, Is U n c ∧ ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-c v| ≤ e/2^104
def E5 : ℕ → ℝ := fun n => ([0,2,35,107,195,390,660,1014,1512,2497,3958,5997,8968,12961,18660,26616,37887,57146,85424,126140,185261].getD n 0)
theorem E5_nn {n : ℕ} (hn : n < 21) : 0 ≤ E5 n := by interval_cases n <;> simp [E5]
theorem F5_nn {n : ℕ} (hn : n < 21) : 0 ≤ F5 n := (abs_nonneg _).trans (cheb5 (x := 0) (by norm_num) hn)

theorem e0_eq : e0 = 24/2^104 := rfl

theorem affine_is {U : ℕ} {a h : ℤ} (hU : (U:ℤ) = N0+a+h*2^256) (ha : |a| < 2^124) (hh : |h| < 2^124) :
    Is U 1 (fun v => (a:ℝ)/2^104+(h:ℝ)/2^104*v) := by
  have ha' := abs_lt.mp ha
  have hh' := abs_lt.mp hh
  have hc : ∀ k, (Polynomial.C a+Polynomial.C h*Polynomial.X).coeff k = if k = 0 then a else if k = 1 then h else 0 := fun k => by
    rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    rcases k with _|_|k <;> simp
  refine ⟨Polynomial.C a+Polynomial.C h*Polynomial.X,⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [hc,if_neg (by omega),if_neg (by omega)]
  · rw [hc]; split_ifs
    · exact ha'.1.le
    · exact hh'.1.le
    · norm_num
  · rw [hc]; split_ifs
    · exact ha'.2
    · exact hh'.2
    · norm_num
  · rw [hU]; simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]; ring
  · rw [hc,if_neg (by omega),if_neg (by omega)]
  · rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]; simp only [algebraMap_int_eq,eq_intCast]; ring
theorem one_is : Is one 0 (fun _ => 1) := by
  have h : ∀ k, (Polynomial.C (2^104:ℤ)).coeff k = if k = 0 then 2^104 else 0 := fun k => Polynomial.coeff_C
  refine ⟨Polynomial.C (2^104),⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [h,if_neg (by omega)]
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; split_ifs <;> norm_num
  · rw [pkz,Polynomial.eval_C]; exact_mod_cast (show one = 2^104+N0 by decide +kernel)
  · rw [h,if_neg (by omega)]
  · rw [Polynomial.aeval_C,algebraMap_int_eq,eq_intCast,Int.cast_pow,Int.cast_ofNat,div_self (by positivity)]
theorem zero_is : Is N0 0 (fun _ => 0) :=
  ⟨0,⟨fun _ _ => rfl,fun _ => by simp,fun _ => by simp,by simp [pkz]⟩,fun _ _ => rfl,fun v => by simp⟩

variable {X : ℝ → ℝ}
theorem ct_step (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {U V W : ℕ} (m d : ℕ) {ea eb ew : ℝ} (e : ℝ) (hU : CT X U m ea) (hV : CT X V (m+d) eb) (hW : CT X W d ew)
    (hn : m+(m+d) ≤ 20) (ha : 0 ≤ ea ∧ ea ≤ 2^20) (hb : 0 ≤ eb ∧ eb ≤ 2^20) (he : 2*(F5 m*eb+F5 (m+d)*ea+1)+ew+24 ≤ e) :
    Runs (fun _ z k => mrd z U V W k) fun Y => CT X Y (m+(m+d)) e := by
  obtain ⟨a,ha1,ha2⟩ := hU
  obtain ⟨b,hb1,hb2⟩ := hV
  obtain ⟨w,hw1,hw2⟩ := hW
  refine (Pan.mrd_is (m+(m+d)) ha1 hb1 hw1 le_rfl (by omega) (by omega)).imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
  have p := Pan.prod_err (ha2 v hv) (hb2 v hv) (cheb5 (n := m) (hX v hv) (by omega)) (cheb5 (n := m+d) (hX v hv) (by omega))
  have q := h2 v hv
  have r := hw2 v hv
  have s : ea/2^104*(eb/2^104) ≤ 1/2^104 := by
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul ha.2 hb.2 hb.1 (by positivity); linarith [show (2:ℝ)^20*2^20*2^104 ≤ 1*(2^104*2^104) by norm_num,mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ 2^104 by positivity)]
  rw [cheb_mul]
  have t : |2*(cheb m (X v)*cheb (m+d) (X v))-cheb d (X v)-c v| ≤ 2*|cheb m (X v)*cheb (m+d) (X v)-a v*b v|+|cheb d (X v)-w v|+|c v-(2*(a v*b v)-w v)| := by
    rw [show 2*(cheb m (X v)*cheb (m+d) (X v))-cheb d (X v)-c v = 2*(cheb m (X v)*cheb (m+d) (X v)-a v*b v)-(cheb d (X v)-w v)-(c v-(2*(a v*b v)-w v)) by ring]
    refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (le_of_eq ?_)) _)
    rw [abs_mul,abs_two]
  refine t.trans ?_
  rw [e0_eq] at q
  calc _ ≤ 2*(F5 m*(eb/2^104)+F5 (m+d)*(ea/2^104)+1/2^104)+ew/2^104+24/2^104 := by linarith
    _ = (2*(F5 m*eb+F5 (m+d)*ea+1)+ew+24)/2^104 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)

theorem chebs_is (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {x : ℕ} (hx : CT X x 1 2) :
    Runs (fun _ z k => chebs z x k) fun Ts : List ℕ => Ts.length = 21 ∧ ∀ n < 21, CT X (Ts.getD n 0) n (E5 n) := by
  have h0 : CT X one 0 0 := ⟨_,one_is,fun v _ => by simp [cheb]⟩
  unfold chebs
  refine (ct_step hX 1 0 35 hx hx h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t2 h2 => ?_
  refine (ct_step hX 1 1 107 hx h2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t3 h3 => ?_
  refine (ct_step hX 2 0 195 h2 h2 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t4 h4 => ?_
  refine (ct_step hX 2 1 390 h2 h3 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t5 h5 => ?_
  refine (ct_step hX 3 0 660 h3 h3 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t6 h6 => ?_
  refine (ct_step hX 3 1 1014 h3 h4 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t7 h7 => ?_
  refine (ct_step hX 4 0 1512 h4 h4 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t8 h8 => ?_
  refine (ct_step hX 4 1 2497 h4 h5 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t9 h9 => ?_
  refine (ct_step hX 5 0 3958 h5 h5 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t10 h10 => ?_
  refine (ct_step hX 5 1 5997 h5 h6 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t11 h11 => ?_
  refine (ct_step hX 6 0 8968 h6 h6 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t12 h12 => ?_
  refine (ct_step hX 6 1 12961 h6 h7 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t13 h13 => ?_
  refine (ct_step hX 7 0 18660 h7 h7 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t14 h14 => ?_
  refine (ct_step hX 7 1 26616 h7 h8 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t15 h15 => ?_
  refine (ct_step hX 8 0 37887 h8 h8 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t16 h16 => ?_
  refine (ct_step hX 8 1 57146 h8 h9 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t17 h17 => ?_
  refine (ct_step hX 9 0 85424 h9 h9 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t18 h18 => ?_
  refine (ct_step hX 9 1 126140 h9 h10 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t19 h19 => ?_
  refine (ct_step hX 10 0 185261 h10 h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t20 h20 => ?_
  refine Runs.ret ⟨rfl,fun n hn => ?_⟩
  interval_cases n
  exacts [h0,hx,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]

/-! ### Combinations with the trial coefficients -/
theorem SC_eq : ((SC:ℕ):ℝ) = (Wits.Gaussian.V14.Outer.scale:ℝ) := by
  have : SC = Wits.Gaussian.V14.Outer.scale := rfl
  rw [this]
theorem ord_err (c : ℤ) : |ordinate c-(ic SC c:ℝ)/2^104| ≤ 1/2^104 := by
  have := Pan.ic_err SC (by decide +kernel) c; rwa [SC_eq] at this
theorem ia_cons (d : ℕ) (c : ℤ) (cs : List ℤ) : ia d (c::cs) = |ic d c|+ia d cs := by simp [ia]
theorem ia_le {d : ℕ} {B : ℤ} (hB : 0 ≤ B) : ∀ {cs : List ℤ}, (∀ c ∈ cs, |ic d c| ≤ B) → ia d cs ≤ cs.length*B
  | [], _ => by simp [ia]
  | c::cs, h => by
    rw [ia_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (ia_le hB fun c hc => h c (List.mem_cons_of_mem _ hc)) (h c List.mem_cons_self)
theorem ia_ord {cs : List ℤ} (hl : cs.length ≤ 21) (hC : ∀ c ∈ cs, |ordinate c| ≤ 200) : ia SC cs ≤ 2^129 := by
  have h : ∀ c ∈ cs, |ic SC c| ≤ 201*2^104 := fun c hc => by
    have h1 := ord_err c; have h2 := hC c hc
    have h3 : |(ic SC c:ℝ)/2^104| ≤ 201 := by
      have := abs_sub_abs_le_abs_sub ((ic SC c:ℝ)/2^104) (ordinate c); rw [abs_sub_comm] at this
      linarith [show (1:ℝ)/2^104 ≤ 1 by norm_num]
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)] at h3
    exact_mod_cast h3
  have h5 : (cs.length:ℤ) ≤ 21 := by exact_mod_cast hl
  exact (ia_le (by norm_num) h).trans ((mul_le_mul_of_nonneg_right h5 (by norm_num)).trans (by norm_num))

theorem sumE : ∑ n ∈ range 21, E5 n ≤ 575430 := by norm_num [sum_range_succ,E5]
theorem sumF : ∑ n ∈ range 21, (F5 n+1) ≤ 1040 := by norm_num [sum_range_succ,F5]

/-- the error of a combination -/
theorem cmb_err (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {t : ℕ → ℝ → ℝ} (ht : ∀ n < 21, ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-t n v| ≤ E5 n/2^104) {cs : List ℤ} (hl : cs.length ≤ 21)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ c ∈ cs, |ordinate c| ≤ C) {v : ℝ} (hv : |v| ≤ 1) :
    |evaluate (X v) ordinate 0 cs-∑ n ∈ range (min cs.length 21), (ic SC (cs.getD n 0):ℝ)/2^104*t n v| ≤ (C*575430+1040)/2^104 := by
  rw [evaluate_sum _ _ 0,min_eq_left hl,← sum_sub_distrib]
  have key : ∀ n ∈ range cs.length, |cheb (0+n) (X v)*ordinate (cs.getD n 0)-(ic SC (cs.getD n 0):ℝ)/2^104*t n v| ≤ (C*E5 n+(F5 n+1))/2^104 := fun n hn => by
    have hn := mem_range.mp hn
    have hm : cs.getD n 0 ∈ cs := by rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
    have h1 := ht n (by omega) v hv
    have h2 := cheb5 (hX v hv) (n := n) (by omega)
    have h3 := ord_err (cs.getD n 0)
    have h4 := hC _ hm
    have h5 : |t n v| ≤ F5 n+1 := by
      have := abs_sub_abs_le_abs_sub (t n v) (cheb n (X v)); rw [abs_sub_comm] at this
      have : E5 n/2^104 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (single_le_sum (f := E5) (s := range 21) (fun i hi => E5_nn (mem_range.mp hi)) (mem_range.mpr (show n < 21 by omega))).trans sumE
        linarith [show (575430:ℝ) ≤ 2^104 by norm_num]
      linarith
    generalize ordinate (cs.getD n 0) = o at *
    generalize (ic SC (cs.getD n 0):ℝ)/2^104 = i at *
    rw [zero_add,show cheb n (X v)*o-i*t n v = o*(cheb n (X v)-t n v)+(o-i)*t n v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_div]
    refine add_le_add ((mul_le_mul h4 h1 (abs_nonneg _) hC0).trans (le_of_eq (by ring))) ((mul_le_mul h3 h5 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hl) fun n hn _ => ?_).trans ?_
  · have h1 := E5_nn (mem_range.mp hn); have h2 := F5_nn (mem_range.mp hn); positivity
  · rw [← sum_div,sum_add_distrib,← mul_sum]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left sumE hC0) sumF) (by positivity)

/-- the list of the Chebyshev values -/
def TsOk (X : ℝ → ℝ) (Ts : List ℕ) : Prop := Ts.length = 21 ∧ ∀ n < 21, CT X (Ts.getD n 0) n (E5 n)
theorem TsOk.fns {Ts : List ℕ} (h : TsOk X Ts) : ∃ t : ℕ → ℝ → ℝ, (∀ n < 21, Is (Ts.getD n 0) 20 (t n)) ∧
    ∀ n < 21, ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-t n v| ≤ E5 n/2^104 := by
  have : ∀ n, ∃ c, n < 21 → Is (Ts.getD n 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-c v| ≤ E5 n/2^104 := fun n => by
    by_cases hn : n < 21
    · obtain ⟨c,h1,h2⟩ := h.2 n hn; exact ⟨c,fun _ => ⟨h1.mono (by omega),h2⟩⟩
    · exact ⟨0,fun hh => absurd hh hn⟩
  choose t ht using this
  exact ⟨t,fun n hn => (ht n hn).1,fun n hn => (ht n hn).2⟩

/-- `U` holds the function `f` up to `e` units, degree 20 -/
def Near (U : ℕ) (f : ℝ → ℝ) (e : ℝ) : Prop := ∃ c, Is U 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f v-c v| ≤ e/2^104

theorem comb_near (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {cs : List ℤ} (hl : cs.length ≤ 21) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 200)
    (hC : ∀ c ∈ cs, |ordinate c| ≤ C) : Runs (fun _ z k => comb z Ts 0 0 cs k) fun Y => Near Y (fun v => evaluate (X v) ordinate 0 cs) (C*575430+1064) := by
  obtain ⟨t,h1,h2⟩ := hT.fns
  refine (Pan.comb_is (by norm_num) cs (Us := Ts) (a := t) (D := 20) (fun n hn => h1 n (by rwa [hT.1] at hn)) (ia_ord hl fun c hc => (hC c hc).trans hC1)).imp
    fun Y ⟨c,h3,h4⟩ => ⟨c,h3,fun v hv => ?_⟩
  have h5 := cmb_err hX h2 hl hC0 hC hv
  have h6 := h4 v hv
  rw [hT.1] at h6; rw [abs_sub_comm,e0_eq] at h6
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h5 h6
    _ = _ := by ring

set_option maxRecDepth 20000 in
/-- the first coefficient: with the shift and the centre -/
theorem comb0_near (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {cs : List ℤ} (hl : cs.length ≤ 21) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 200)
    (hC : ∀ c ∈ cs, |ordinate c| ≤ C) {shift c : ℕ} {σ : ℝ → ℝ} {es : ℝ} (hs : Near shift σ es) (hc : c ≤ 2^20) :
    Runs (fun _ z k => comb z Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)) cs k)
      fun Y => Near Y (fun v => evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135) (C*575430+1065+es) := by
  obtain ⟨t,h1,h2⟩ := hT.fns
  obtain ⟨s,⟨p,hp,hpd,hpa⟩,hs2⟩ := hs
  set j : ℕ := c*2^208/135 with hj
  have hj1 : (j:ℤ) ≤ 2^250 := by
    have : j ≤ c*2^208 := Nat.div_le_self _ _
    have h' : c*2^208 ≤ 2^20*2^208 := Nat.mul_le_mul_right _ hc
    exact_mod_cast (this.trans h').trans (by norm_num)
  have hj2 : |(c:ℝ)/135-(j:ℝ)/2^208| ≤ 1/2^104 := by
    have h1 := Nat.div_add_mod (c*2^208) 135
    have h2 := Nat.mod_lt (c*2^208) (show 0 < 135 by norm_num)
    have h3 : (135:ℝ)*(j:ℝ)+((c*2^208%135:ℕ):ℝ) = c*2^208 := by exact_mod_cast h1
    have h4 : ((c*2^208%135:ℕ):ℝ) ≤ 135 := by exact_mod_cast h2.le
    have h5 : (0:ℝ) ≤ ((c*2^208%135:ℕ):ℝ) := Nat.cast_nonneg _
    generalize ((c*2^208%135:ℕ):ℝ) = r at *
    have h6 : (c:ℝ)/135-(j:ℝ)/2^208 = r/135/2^208 := by field_simp; (try linarith)
    rw [h6,abs_of_nonneg (by positivity)]
    calc r/135/2^208 ≤ 1/2^208 := div_le_div_of_nonneg_right ((div_le_one (by norm_num)).mpr h4) (by positivity)
      _ ≤ _ := by norm_num
  clear_value j
  have cC : ∀ (M : ℤ) k, (Polynomial.C M).coeff k = if k = 0 then M else 0 := fun M k => Polynomial.coeff_C
  have hP : (Pan.P0c:ℤ) = N0*2^104+60*2^208 := by
    have q : Pan.P0c = N0*2^104+60*2^208 := by decide +kernel
    rw [q,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  have hj0 : (0:ℤ) ≤ j := Int.natCast_nonneg _
  have H := Pan.dot_is SC (D := 20) (by norm_num) cs (Us := Ts) (a := t) (fun n hn => h1 n (by rwa [hT.1] at hn)) (P := Pan.P0c) (N := shift*2^104+j)
    (q0 := Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p) ?_ (fun k hk => ?_) (fun k => ?_) (ia_ord hl fun c hc => (hC c hc).trans hC1)
  · have e : Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135) = shift*2^104+j := by
      rw [hj]; show shift <<< 104+c <<< 208/135 = _; rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    rw [e]
    refine H.imp fun Y ⟨w,h3,h4⟩ => ⟨w,h3,fun v hv => ?_⟩
    have h5 := cmb_err hX h2 hl hC0 hC hv
    have h6 := h4 v hv
    have h7 := hs2 v hv
    have h8 : Polynomial.aeval v (Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p)/(2:ℝ)^(104+104) = 60-(j:ℝ)/2^208-s v := by
      rw [hpa,map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
    rw [hT.1,h8,e0_eq] at h6
    generalize ∑ n ∈ range (min cs.length 21), (ic SC (cs.getD n 0):ℝ)/2^104*t n v = S at *
    show |evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135-w v| ≤ _
    have h9 : evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135-w v
      = (evaluate (X v) ordinate 0 cs-S)-(σ v-s v)-((c:ℝ)/135-(j:ℝ)/2^208)-(w v-(60-(j:ℝ)/2^208-s v+S)) := by ring
    rw [h9]
    calc _ ≤ |evaluate (X v) ordinate 0 cs-S|+|σ v-s v|+|(c:ℝ)/135-(j:ℝ)/2^208|+|w v-(60-(j:ℝ)/2^208-s v+S)| :=
          (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
      _ ≤ (C*575430+1040)/2^104+es/2^104+1/2^104+24/2^104 := add_le_add (add_le_add (add_le_add h5 h7) hj2) h6
      _ = _ := by ring
  · rw [show pkz (Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p) = (60*2^208-(j:ℤ))-2^104*pkz p by
      simp only [pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hP,hp.eq]; ring
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,cC,if_neg (by omega),hpd k hk]; simp
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    refine (Pan.abs_coeff_sub (A := 2^251) (B := 2^104*2^124) ?_ ?_).trans (by norm_num)
    · rw [cC]; split_ifs
      · rw [abs_le]; constructor <;> norm_num at hj1 ⊢ <;> linarith
      · norm_num
    · rw [abs_mul,abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hp.coeff_abs k) (by positivity)

/-- all combinations of a list, when none is missing -/
theorem combs_all (Ts : List ℕ) : ∀ (l : List (List ℤ)), (combs Ts l).length ≤ l.length ∧ ((combs Ts l).length = l.length →
    ∀ n < l.length, ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts 0 0 (l.getD n []) k = k ((combs Ts l).getD n 0))
  | [] => ⟨le_rfl,fun _ n hn => absurd hn (by simp)⟩
  | c::l => by
    have ih := combs_all Ts l
    have e : combs Ts (c::l) = comb [] Ts 0 0 c fun U => U::combs Ts l := rfl
    have R : Runs (fun _ z k => comb z Ts 0 0 c k) fun _ => True := by
      obtain ⟨P,N,h⟩ : ∃ P N, ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC c Ts 0 0 k = k P N := by
        have : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC cs Us P N k = k P' N' := by
          intro cs
          induction cs with
          | nil => exact fun Us P N => ⟨P,N,fun _ _ => rfl⟩
          | cons c cs ih =>
            intro Us P N
            cases Us with
            | nil => exact ⟨P,N,fun _ _ => rfl⟩
            | cons U Us =>
              cases c with
              | ofNat c =>
                obtain ⟨P',N',h⟩ := ih Us (P+U*(c <<< 104/SC)) (N+N0*(c <<< 104/SC))
                exact ⟨P',N',fun β k => (Pan.fc3 (c <<< 104/SC) (fun c => P+U*c) (fun c => N+N0*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
              | negSucc c =>
                obtain ⟨P',N',h⟩ := ih Us (P+N0*((c+1) <<< 104/SC)) (N+U*((c+1) <<< 104/SC))
                exact ⟨P',N',fun β k => (Pan.fc3 ((c+1) <<< 104/SC) (fun c => P+N0*c) (fun c => N+U*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
        exact this c Ts 0 0
      rcases Pan.red_all Pan.T4 Pan.M4 104 (Nat.sub (Nat.add P Pan.B4) N) with h' | h'
      · exact Or.inl fun β z k => (h β _).trans (h' β z k)
      · exact Or.inr ⟨_,fun β z k => (h β _).trans (h' β z k),trivial⟩
    rcases R with h | ⟨U,h,-⟩ <;> simp only at h
    · rw [e,h]; exact ⟨by simp,fun hh => absurd hh (by simp)⟩
    · rw [e,h]; refine ⟨by simpa using ih.1,fun hh n hn => ?_⟩
      cases n with
      | zero => intro β z k; simpa using h β z k
      | succ n => intro β z k; simpa using ih.2 (by simpa using hh) n (by simpa using hn) β z k
theorem sameLen_eq : ∀ {V : List ℕ} {l : List (List ℤ)}, Pan.sameLen V l = true → V.length = l.length
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | _::V, _::l, h => by rw [List.length_cons,List.length_cons,sameLen_eq (V := V) (l := l) h]
theorem fL_eq {β : Type} (z : β) (l : List ℕ) (k : List ℕ → β) : Pan.fL z l k = k l := by
  have h1 : ∀ (l acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => ih (a::acc) k) l acc k = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; exact (ih (a::acc) k).trans (by simp)
  have h2 : ∀ (l acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => Pan.fc a fun a => ih (a::acc) k) l acc k = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; exact (Pan.fc_eq a _).trans ((ih (a::acc) k).trans (by simp))
  exact (h1 l [] _).trans ((h2 _ [] k).trans (by simp))
end PanPlan.A
end
end

/- Source module: PanA4 -/
@[expose] public section

/-! Lane A, file 4: derivatives of the Chebyshev values; sizes from the digits (`nrm`, `low`, `offN`). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC ic ia pkz ders nrm low offN nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate recur cheb_majorant cheb_progress)

/-! ### Derivatives -/
theorem cheb_diff (n : ℕ) : Differentiable ℝ (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more n ih ik => rw [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x from funext (recur n)]; fun_prop
theorem cheb_deriv (n : ℕ) (x : ℝ) : deriv (cheb (n+2)) x = 2*(x*deriv (cheb (n+1)) x+cheb (n+1) x)-deriv (cheb n) x := by
  have h1 := (cheb_diff (n+1) x).hasDerivAt
  have h0 := (cheb_diff n x).hasDerivAt
  have h := ((((hasDerivAt_id x).const_mul 2).mul h1).sub h0).deriv
  rw [show cheb (n+2) = (fun x => (2*id x)*cheb (n+1) x)-cheb n from funext fun x => recur n x]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [id]; ring

theorem CE_eq : Pan.CE+N0*2^104 = 2*(N0*N0)+Pan.B4w := by decide +kernel
theorem der_is {x d1 T d0 e : ℕ} {a b t c : ℝ → ℝ} (hx : Is x 1 a) (h1 : Is d1 e b) (hT : Is T (e+1) t) (h0 : Is d0 (e+1) c) (he : e+1 ≤ 23) :
    Runs (fun _ z k => Pan.red Pan.T4w Pan.M4 104 z (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul x d1) (Nat.shiftLeft T 104)) 1) Pan.CE)
      (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add x d1) 1)) (Nat.shiftLeft d0 104))) k)
      fun Y => ∃ w, Is Y (e+1) w ∧ ∀ v : ℝ, |v| ≤ 1 → |w v-(2*(a v*b v+t v)-c v)| ≤ e0 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hx
  obtain ⟨q,hq,hqd,hqa⟩ := h1
  obtain ⟨r,hr,hrd,hra⟩ := hT
  obtain ⟨s,hs,hsd,hsa⟩ := h0
  have cf : ∀ k, (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s).coeff k = 2*(p*q).coeff k+2^105*r.coeff k-2^104*s.coeff k := fun k => by
    rw [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  have h0 : ∀ k, e+1 < k → (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s).coeff k = 0 := fun k hk => by
    rw [cf,Pan.mul_deg hpd hqd k (by omega),hrd k hk,hsd k hk]; simp
  have e1 : ∀ v : ℝ, Polynomial.aeval v (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s)/(2:ℝ)^(104+104) = 2*(a v*b v+t v)-c v := fun v => by
    rw [hpa,hqa,hra,hsa,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_C,pow_add]
    simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
  refine (Pan.red_is Pan.rc4w (q := Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s) (fun k hk => h0 k (by omega)) (fun k => ?_) ?_).imp fun Y => ?_
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k)
    have b2 := abs_le.mp (hr.coeff_abs k)
    have b3 := abs_le.mp (hs.coeff_abs k)
    rw [abs_le]; constructor <;> norm_num at b1 b2 b3 ⊢ <;> linarith [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]
  · show ((((x*d1+T <<< 104) <<< 1)+Pan.CE : ℕ) : ℤ)-((N0*((x+d1) <<< 1)+d0 <<< 104 : ℕ) : ℤ) = _
    have h4 : pkz (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s) = 2*(pkz p*pkz q)+2^105*pkz r-2^104*pkz s := by
      simp only [pkz,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    have h5 : (Pan.CE:ℤ) = 2*(N0*N0)+Pan.B4w-N0*2^104 := by
      have := congrArg (Nat.cast : ℕ → ℤ) CE_eq; push_cast at this; linarith
    rw [h4,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq]; push_cast; rw [h5,hp.eq,hq.eq,hr.eq,hs.eq]; ring
  · rintro ⟨w,_,_,h5⟩
    simp only [e1] at h5
    exact ⟨w,h5 _ he h0⟩

variable {X : ℝ → ℝ}
/-- `U` holds `T_n' (X v)` -/
def DT (X : ℝ → ℝ) (U n : ℕ) : Prop := ∃ c, Is U (n-1) c ∧ ∀ v : ℝ, |v| ≤ 1 → |deriv (cheb n) (X v)-c v| ≤ 2^20*3^n/2^104
theorem deriv_le {x : ℝ} (hx : |x| ≤ 1.05) (n : ℕ) (hn : n+1 ≤ 21) : |deriv (cheb n) x| ≤ 2*3^n ∧ |deriv (cheb (n+1)) x| ≤ 2*3^(n+1) := by
  have F : ∀ k < 21, 1 ≤ k → F5 k ≤ 0.56*3^k := fun k hk h1 => by interval_cases k <;> norm_num [F5]
  induction n with
  | zero =>
    have e0 : cheb 0 = fun _ => (1:ℝ) := rfl
    have e1 : cheb 1 = fun x => (x:ℝ) := rfl
    rw [zero_add,e0,e1]; simp; norm_num
  | succ n ih =>
    have ih := ih (by omega)
    refine ⟨ih.2,?_⟩
    rw [cheb_deriv]
    have h := cheb5 hx (n := n+1) (by omega)
    have h' := F (n+1) (by omega) (by omega)
    have h2 : |x*deriv (cheb (n+1)) x| ≤ 1.05*(2*3^(n+1)) := by rw [abs_mul]; exact mul_le_mul hx ih.2 (abs_nonneg _) (by norm_num)
    have g1 := abs_le.mp ih.1
    have g2 := abs_le.mp h
    have g3 := abs_le.mp h2
    have p : (3:ℝ)^(n+1) = 3*3^n := by ring
    have p' : (3:ℝ)^(n+1+1) = 9*3^n := by ring
    have p0 : (0:ℝ) < 3^n := by positivity
    rw [p] at h' g3; rw [p',abs_le]
    constructor <;> linarith [g1.1,g1.2,g2.1,g2.2,g3.1,g3.2]

theorem ders_ok (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {x : ℕ} (hx : CT X x 1 2) (L : List ℕ) : ∀ (n d1 d0 : ℕ) (acc : List ℕ), n+1+L.length ≤ 21 →
    (∀ j < L.length, CT X (L.getD j 0) (n+1+j) (E5 (n+1+j))) → DT X d1 (n+1) → DT X d0 n →
    ders x L d1 d0 acc = [] ∨ ∃ M : List ℕ, ders x L d1 d0 acc = acc.reverse++M ∧ M.length = L.length ∧ ∀ j < L.length, DT X (M.getD j 0) (n+2+j) := by
  have rv : ∀ (l a : List ℕ), Pan.revL l a = l.reverse++a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons h l ih => intro a; show Pan.revL l (h::a) = _; rw [ih]; simp
  induction L with
  | nil => intro n d1 d0 acc _ _ _ _; exact Or.inr ⟨[],by show Pan.revL acc [] = _; rw [rv],rfl,fun j hj => absurd hj (by simp)⟩
  | cons T L ih =>
    intro n d1 d0 acc hn hL h1 h0
    rw [List.length_cons] at hn
    have hT : CT X T (n+1) (E5 (n+1)) := by simpa using hL 0 (by simp)
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := h1
    obtain ⟨t,ht,ht'⟩ := hT
    obtain ⟨c,hc,hc'⟩ := h0
    have R := (der_is (e := n) ha hb ht (hc.mono (by omega)) (by omega)).imp (Q := fun Y => DT X Y (n+2)) fun Y ⟨w,hw,hw'⟩ => ⟨w,hw,fun v hv => by
      have g0 := hw' v hv
      have g1 := ha' v hv
      have g2 := hb' v hv
      have g3 := ht' v hv
      have g4 := hc' v hv
      have g5 := (deriv_le (hX v hv) n (by omega)).2
      have g6 := Pan.prod_err g1 g2 (cheb5 (n := 1) (hX v hv) (by norm_num)) g5
      have g7 : E5 (n+1) ≤ 185261*3^n := by
        have : ∀ k < 21, E5 k ≤ 185261 := fun k hk => by interval_cases k <;> norm_num [E5]
        have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
        exact (this (n+1) (by omega)).trans (by linarith)
      have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
      rw [cheb_deriv]
      have c1 : cheb 1 (X v) = X v := rfl
      rw [c1] at g6
      have p : (3:ℝ)^(n+1) = 3*3^n := by ring
      have p' : (3:ℝ)^(n+2) = 9*3^n := by ring
      rw [p] at g6; rw [p']
      have F1 : F5 1 = 1.05 := by norm_num [F5]
      rw [F1] at g6; rw [e0_eq] at g0
      have g8 : 2/2^104*(2^20*(3*(3:ℝ)^n)/2^104) ≤ 3^n/2^104 := by
        rw [show 2/2^104*(2^20*(3*(3:ℝ)^n)/2^104) = 3^n/2^104*(6*2^20/2^104) by ring]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      have t1 : |2*(X v*deriv (cheb (n+1)) (X v)+cheb (n+1) (X v))-deriv (cheb n) (X v)-w v| ≤
          2*|X v*deriv (cheb (n+1)) (X v)-a v*b v|+2*|cheb (n+1) (X v)-t v|+|deriv (cheb n) (X v)-c v|+|w v-(2*(a v*b v+t v)-c v)| := by
        rw [show 2*(X v*deriv (cheb (n+1)) (X v)+cheb (n+1) (X v))-deriv (cheb n) (X v)-w v = 2*(X v*deriv (cheb (n+1)) (X v)-a v*b v)+2*(cheb (n+1) (X v)-t v)
          -(deriv (cheb n) (X v)-c v)-(w v-(2*(a v*b v+t v)-c v)) by ring]
        refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (le_of_eq ?_)) _)) _)
        rw [abs_mul,abs_mul,abs_two]
      refine t1.trans ?_
      have g9 : 2*|cheb (n+1) (X v)-t v| ≤ 370522*3^n/2^104 := by
        refine (mul_le_mul_of_nonneg_left (g3.trans (div_le_div_of_nonneg_right g7 (by positivity))) (by norm_num)).trans (le_of_eq (by ring))
      have g10 : (24:ℝ)/2^104 ≤ 24*3^n/2^104 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (2:ℝ)*(1.05*(2^20*(3*(3:ℝ)^n)/2^104)+2*(3*3^n)*(2/2^104)+3^n/2^104)+370522*3^n/2^104+2^20*3^n/2^104+24*3^n/2^104 := by linarith
        _ = (2*(1.05*(2^20*3)+12+1)+370522+2^20+24)*(3:ℝ)^n/2^104 := by ring
        _ ≤ (2^20*9)*(3:ℝ)^n/2^104 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        _ = _ := by ring⟩
    have e : ∀ acc, ders x (T::L) d1 d0 acc = Pan.red Pan.T4w Pan.M4 104 [] (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul x d1) (Nat.shiftLeft T 104)) 1) Pan.CE)
      (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add x d1) 1)) (Nat.shiftLeft d0 104))) fun d => ders x L d d1 (d::acc) := fun _ => rfl
    rcases R with h | ⟨Y,h,hY⟩
    · exact Or.inl ((e acc).trans (h _ _ _))
    · rw [e]; simp only at h; rw [h]
      rcases ih (n+1) Y d1 (Y::acc) (by omega) (fun j hj => by have := hL (j+1) (by simpa using hj); rw [List.getD_cons_succ] at this; rwa [show n+1+1+j = n+1+(j+1) by omega]) hY ⟨b,hb,hb'⟩ with h' | ⟨M,h1,h2,h3⟩
      · exact Or.inl h'
      · refine Or.inr ⟨Y::M,by rw [h1]; simp,by simp [h2],fun j hj => ?_⟩
        cases j with
        | zero => exact hY
        | succ j => rw [List.getD_cons_succ,show n+2+(j+1) = n+1+2+j by omega]; exact h3 j (by simpa using hj)

/-! ### Sizes from the digits -/
theorem X1_eq : Pan.X1 = 2^256-1 := by decide +kernel
def nrmN (n : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
    (fun _ ih U a => Pan.fc (Nat.land U Pan.X1) fun d =>
      Pan.fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216)) (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a =>
      Pan.fc (Nat.shiftRight U 256) fun U => ih U a) n
theorem step_dig {f : ℕ → ℕ} (n : ℕ) (h : f 0 < 2^256) : Nat.land (Pan.pf 256 (n+1) f) Pan.X1 = f 0 ∧ Nat.shiftRight (Pan.pf 256 (n+1) f) 256 = Pan.pf 256 n fun k => f (k+1) := by
  constructor
  · rw [X1_eq]; show Pan.pf 256 (n+1) f &&& (2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Pan.pf,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · show Pan.pf 256 (n+1) f >>> 256 = _
    rw [Nat.shiftRight_eq_div_pow,Pan.pf,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
theorem lit124 : (nat_lit 21267647932558653966460912964485513216) = 2^124 := by norm_num
theorem nrmN_eq (n : ℕ) : ∀ (f : ℕ → ℕ) (a : ℕ), (∀ k < n, f k < 2^256) → nrmN n (Pan.pf 256 n f) a = a+∑ k ∈ range n, ((f k-2^124)+(2^124-f k)) := by
  induction n with
  | zero => intro f a _; simp [nrmN]
  | succ n ih =>
    intro f a hf
    have e : ∀ U a, nrmN (n+1) U a = nrmN n (Nat.shiftRight U 256) (Nat.add a (Nat.add (Nat.sub (Nat.land U Pan.X1) (nat_lit 21267647932558653966460912964485513216))
        (Nat.sub (nat_lit 21267647932558653966460912964485513216) (Nat.land U Pan.X1)))) := fun U a => by
      have s : nrmN (n+1) U a = Pan.fc (Nat.land U Pan.X1) fun d => Pan.fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216))
        (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a => Pan.fc (Nat.shiftRight U 256) fun U => nrmN n U a := rfl
      rw [s,Pan.fc_eq,Pan.fc_eq,Pan.fc_eq]
    obtain ⟨h1,h2⟩ := step_dig (f := f) n (hf 0 (by omega))
    rw [e,h1,h2,ih _ _ fun k hk => hf (k+1) (by omega),sum_range_succ',lit124]
    show a+((f 0-2^124)+(2^124-f 0))+_ = _
    ring
theorem pol_pf {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) : U = Pan.pf 256 24 (fun k => (p.coeff k+(2^124:ℕ)).toNat) := by
  have := Pan.pk_eq (n := 24) (by norm_num) h.deg (b := fun _ => 2^124) fun k _ => by have := h.lo k; push_cast; linarith
  rw [← Pan.N0_eq,← h.eq] at this; exact_mod_cast this.symm
theorem dig_facts {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) (k : ℕ) : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) = p.coeff k+2^124 ∧ (p.coeff k+(2^124:ℕ)).toNat < 2^256 := by
  have h1 := h.lo k; have h2 := h.hi k
  have e : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) = p.coeff k+2^124 := by rw [Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; rfl
  refine ⟨e,?_⟩
  have : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) < 2^256 := by rw [e]; norm_num at h2 ⊢; linarith
  exact_mod_cast this
set_option maxRecDepth 20000 in
theorem nrm_eq {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) : (nrm U:ℤ) = ∑ k ∈ range 24, |p.coeff k| := by
  have h1 : nrm U = nrmN 24 U 0 := rfl
  rw [h1]; conv_lhs => rw [pol_pf h]
  rw [nrmN_eq _ _ _ fun k _ => (dig_facts h k).2]
  push_cast; rw [zero_add]
  refine sum_congr rfl fun k _ => ?_
  have h2 := (dig_facts h k).1
  generalize (p.coeff k+(2^124:ℕ)).toNat = d at *
  generalize p.coeff k = c at *
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; omega
  · rw [abs_of_nonpos hc]; omega
theorem Is.le_nrm {U d : ℕ} {a : ℝ → ℝ} (h : Is U d a) {v : ℝ} (hv : |v| ≤ 1) : |a v| ≤ (nrm U:ℝ)/2^104 := by
  obtain ⟨p,hp,_,ha⟩ := h
  rw [ha,Pan.aeval_eq (n := 24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : ((nrm U:ℕ):ℝ) = ∑ k ∈ range 24, |(p.coeff k:ℝ)| := by exact_mod_cast nrm_eq hp
  rw [this]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv)
theorem low_def (U : ℕ) : low U = Nat.sub (Nat.shiftLeft (Nat.sub (Nat.land U Pan.X1) (nat_lit 21267647932558653966460912964485513216)) 1) (nrm U) := rfl
theorem low_eq (U : ℕ) : low U = (Nat.land U Pan.X1-2^124)*2-nrm U := by
  rw [low_def,lit124]; generalize Nat.land U Pan.X1 = d; generalize nrm U = n
  show ((d-2^124) <<< 1)-n = _; rw [Nat.shiftLeft_eq,pow_one]
theorem dig0 {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) : ((Nat.land U Pan.X1:ℕ):ℤ) = p.coeff 0+2^124 := by
  have h := (step_dig (f := fun k => (p.coeff k+(2^124:ℕ)).toNat) 23 (dig_facts hp 0).2).1
  have h' := pol_pf hp
  rw [← (dig_facts hp 0).1,← h]; exact congrArg (fun U : ℕ => ((Nat.land U Pan.X1:ℕ):ℤ)) h'
theorem low_num {d n : ℕ} {c : ℤ} (h2 : (d:ℤ) = c+2^124) (h0 : 0 < (d-2^124)*2-n) : (((d-2^124)*2-n:ℕ):ℤ) ≤ 2*c-n := by
  norm_num at h2 h0 ⊢; omega
theorem low_int {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) (h0 : 0 < low U) : (low U:ℤ) ≤ 2*p.coeff 0-nrm U := by
  have h := low_eq U
  generalize low U = l at *
  subst h; exact low_num (dig0 hp) h0
theorem low_real {c : ℕ → ℝ} {v : ℝ} (hv : |v| ≤ 1) : 2*c 0-∑ k ∈ range (23+1), |c k| ≤ ∑ k ∈ range (23+1), c k*v^k := by
  rw [sum_range_succ',sum_range_succ' (fun k => c k*v^k),pow_zero,mul_one]
  have h6 : |∑ k ∈ range 23, c (k+1)*v^(k+1)| ≤ ∑ k ∈ range 23, |c (k+1)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv))
  linarith [(abs_le.mp h6).1,le_abs_self (c 0)]
theorem low_cast {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) (h0 : 0 < low U) : (low U:ℝ) ≤ 2*(p.coeff 0:ℝ)-∑ k ∈ range 24, |(p.coeff k:ℝ)| := by
  have h4 := low_int hp h0
  rw [nrm_eq hp] at h4
  generalize low U = l at *
  exact_mod_cast h4
theorem Is.low_le {U d : ℕ} {a : ℝ → ℝ} (h : Is U d a) {v : ℝ} (hv : |v| ≤ 1) (h0 : 0 < low U) : (low U:ℝ)/2^104 ≤ a v := by
  obtain ⟨p,hp,_,ha⟩ := h
  have h5 := low_cast hp h0
  generalize low U = l at *
  rw [ha,Pan.aeval_eq (n := 24) (by norm_num) hp.deg]
  exact div_le_div_of_nonneg_right (h5.trans (low_real (c := fun k => (p.coeff k:ℝ)) hv)) (by positivity)

theorem offN_cons (v w : ℕ) (V ws : List ℕ) (a : ℕ) : offN (v::V) (w::ws) a = offN V ws (Nat.add a (Nat.mul (nrm v) w)) := by
  have s : offN (v::V) (w::ws) a = Pan.fc (Nat.add a (Nat.mul (nrm v) w)) fun a => offN V ws a := rfl
  rw [s,Pan.fc_eq]
theorem offN_eq (V : List ℕ) : ∀ (ws : List ℕ) (a : ℕ), V.length ≤ ws.length → offN V ws a = a+∑ k ∈ range V.length, nrm (V.getD k 0)*ws.getD k 0 := by
  induction V with
  | nil => intro ws a _; rw [List.length_nil,sum_range_zero,add_zero]; rfl
  | cons v V ih =>
    intro ws a h
    cases ws with
    | nil => exact absurd h (by rw [List.length_cons,List.length_nil]; omega)
    | cons w ws =>
      rw [offN_cons,ih ws _ (by simpa using h),List.length_cons,sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero]
      show a+nrm v*w+_ = _
      ring
theorem nthL_eq : ∀ (l : List ℕ) (n : ℕ), nthL l n = l.getD n 0
  | [], 0 => rfl
  | [], _+1 => rfl
  | _::_, 0 => rfl
  | _::l, n+1 => (nthL_eq l n).trans (by simp)
end PanPlan.A
end
end

/- Source module: PanA5 -/
@[expose] public section

/-! Lane A, file 5: one site, the exponential at a node, and the powers of a node. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC ic ia pkz combC site Nd Gr G1 G2 grades pows moms arg hexp sqs hr EC expL expW exp12)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-! ### One site -/
theorem ic_one (c : ℤ) : ic (2^104) c = c := by
  have h : ∀ n : ℕ, n <<< 104/2^104 = n := fun n => by rw [Nat.shiftLeft_eq]; exact Nat.mul_div_cancel _ (by positivity)
  cases c with
  | ofNat n => show (((n <<< 104/2^104:ℕ)):ℤ) = _; rw [h]; rfl
  | negSucc n => show -((((n+1) <<< 104/2^104:ℕ)):ℤ) = _; rw [h]; rfl
theorem combC_one {β : Type} (z : β) (Ts : List ℕ) (cs : List ℤ) (k : ℕ → β) : combC z Ts cs k = Pan.dotI (2^104) cs Ts 0 0 fun P N => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add P Pan.B4) N) k := by
  have h : (nat_lit 20282409603651670423947251286016) = 2^104 := by norm_num
  unfold combC; rw [h]

/-- a node in numbers: Chebyshev values up to 2 units and sizes at most 128 -/
structure NodeN (n : Nd) (z w : ℝ) (Z : ℕ → ℝ) : Prop where
  len : n.t.length = 11
  t : ∀ k < 11, |(n.t.getD k 0:ℝ)/2^104-cheb k z| ≤ 2/2^104
  a : |(n.a:ℝ)/2^104-((1-z)/10+1/16)| ≤ 1/2^104
  b : |(n.b:ℝ)/2^104-((1+z)/10+1/16)| ≤ 1/2^104
  q : |(n.q:ℝ)/2^104-w| ≤ 1/2^104
  hz : |z| ≤ 1.15
  Z : ∀ k < 11, |cheb k z| ≤ Z k ∧ Z k ≤ 112

theorem ia_node {t : List ℤ} (hl : t.length = 11) (h : ∀ k < 11, |(t.getD k 0:ℝ)| ≤ 113*2^104) : ia (2^104) t ≤ 2^129 := by
  have : ∀ c ∈ t, |ic (2^104) c| ≤ 113*2^104 := fun c hc => by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
    have := h k (by omega); rw [List.getD_eq_getElem _ _ hk] at this
    rw [ic_one]; exact_mod_cast this
  refine (ia_le (by norm_num) this).trans ?_
  rw [hl]; norm_num

/-- signal of a site from the values `V` -/
theorem comb_site {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {V : List ℕ} (hl : V.length ≤ 11) {f : ℕ → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hV : ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1) :
    Runs (fun _ z k => combC z V n.t k) fun Y => Near Y (fun v => ∑ k ∈ range V.length, cheb k z*f k v) ((∑ k ∈ range 11, Z k)*e+46) := by
  have : ∀ k, ∃ c, k < V.length → Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1 := fun k => by
    by_cases hk : k < V.length
    · obtain ⟨c,h⟩ := hV k hk; exact ⟨c,fun _ => h⟩
    · exact ⟨0,fun h => absurd h hk⟩
  choose c hc using this
  have ht : ∀ k < 11, |(n.t.getD k 0:ℝ)| ≤ 113*2^104 := fun k hk => by
    have h1 := hn.t k hk; have h2 := hn.Z k hk
    have h3 : |(n.t.getD k 0:ℝ)/2^104| ≤ 113 := by
      have := abs_sub_abs_le_abs_sub ((n.t.getD k 0:ℝ)/2^104) (cheb k z)
      linarith [show (2:ℝ)/2^104 ≤ 1 by norm_num]
    rwa [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)] at h3
  have H := Pan.dot_is (2^104) (D := 20) (by norm_num) n.t (Us := V) (a := c) (fun k hk => (hc k hk).1) (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => rfl) (fun k => by simp) (ia_node hn.len ht)
  simp only [combC_one]
  refine H.imp fun Y ⟨s,h1,h2⟩ => ⟨s,h1,fun v hv => ?_⟩
  have h3 := h2 v hv
  rw [map_zero,zero_div,zero_add,hn.len,min_eq_right hl,abs_sub_comm,e0_eq] at h3
  have h4 : |∑ k ∈ range V.length, cheb k z*f k v-∑ k ∈ range V.length, (ic (2^104) (n.t.getD k 0):ℝ)/2^104*c k v| ≤ ((∑ k ∈ range 11, Z k)*e+22)/2^104 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => (Z k*e+2)/2^104) fun k hk => ?_).trans ?_)
    · have hk := mem_range.mp hk
      obtain ⟨g1,g2⟩ := (hc k hk).2 v hv
      have g3 := hn.t k (by omega); have g4 := (hn.Z k (by omega)).1
      rw [ic_one]; rw [abs_sub_comm] at g3
      generalize (n.t.getD k 0:ℝ)/2^104 = i at *
      show |cheb k z*f k v-i*c k v| ≤ (Z k*e+2)/2^104
      rw [show cheb k z*f k v-i*c k v = cheb k z*(f k v-c k v)+(cheb k z-i)*c k v by ring,add_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,mul_div_assoc]; exact mul_le_mul g4 g1 (abs_nonneg _) ((abs_nonneg _).trans g4)
      · rw [abs_mul]; exact (mul_le_mul g3 g2 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    · refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hl) fun k hk _ => ?_).trans (le_of_eq ?_)
      · have := (abs_nonneg _).trans (hn.Z k (mem_range.mp hk)).1; positivity
      · rw [← sum_div,sum_add_distrib,← sum_mul]; simp; norm_num
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h4 h3
    _ = _ := by ring

theorem BX_eq : Pan.BX = Pan.B4+N0*2^101 := by decide +kernel
/-- input of a site -/
theorem inp_site {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 2^30) (h0 : Near p0 f0 e) (h1 : Near p1 f1 e)
    (b0 : ∀ v : ℝ, |v| ≤ 1 → |f0 v| ≤ 50) (b1 : ∀ v : ℝ, |v| ≤ 1 → |f1 v| ≤ 50) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX)
      (Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100))) k) fun Y => Near Y (fun v => ((1-z)*f0 v+(1+z)*f1 v)/2/5) (0.23*e+126) := by
  obtain ⟨c0,⟨p,hp,hpd,hpa⟩,g0⟩ := h0
  obtain ⟨c1,⟨q,hq,hqd,hqa⟩,g1⟩ := h1
  have hz := abs_le.mp hn.hz
  have bn : ∀ {m : ℕ} {y : ℝ}, |(m:ℝ)/2^104-(y/10+1/16)| ≤ 1/2^104 → |y| ≤ 2.15 → (m:ℤ) ≤ 2^104 := fun {m y} h hy => by
    have h1 := (abs_le.mp h).2; have h2 := (abs_le.mp hy).2
    have : (m:ℝ)/2^104 ≤ 1 := by linarith [show (1:ℝ)/2^104 ≤ 1/100 by norm_num]
    rw [div_le_one (by positivity)] at this; exact_mod_cast this
  have ba := bn hn.a (abs_le.mpr ⟨by linarith,by linarith⟩)
  have bb := bn hn.b (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h := Pan.lin_is Pan.rc4 (P := p0*n.a+p1*n.b+N0*2^101) (N := N0*(n.a+n.b)+(p0+p1)*2^100) (d := 20)
    (q := Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q) ?_ (by norm_num) (fun k hk => ?_) fun k => ?_
  · have e1 : Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX = Nat.add (p0*n.a+p1*n.b+N0*2^101) Pan.B4 := by
      rw [BX_eq]; show p0*n.a+p1*n.b+(Pan.B4+N0*2^101) = p0*n.a+p1*n.b+N0*2^101+Pan.B4; ring
    have e2 : Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100) = N0*(n.a+n.b)+(p0+p1)*2^100 := by
      show N0*(n.a+n.b)+(p0+p1) <<< 100 = _; rw [Nat.shiftLeft_eq]
    rw [e1,e2]
    refine h.imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
    have h3 := h2 v hv
    have e3 : Polynomial.aeval v (Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q)/(2:ℝ)^(104+104) = ((n.a:ℝ)/2^104-1/16)*c0 v+((n.b:ℝ)/2^104-1/16)*c1 v := by
      rw [hpa,hqa,map_add,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,pow_add]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
    rw [e3,abs_sub_comm,e0_eq] at h3
    have ga := hn.a; have gb := hn.b
    generalize (n.a:ℝ)/2^104 = A at *
    generalize (n.b:ℝ)/2^104 = B at *
    have k0 := g0 v hv; have k1 := g1 v hv; have l0 := b0 v hv; have l1 := b1 v hv
    have he2 : e/2^104 ≤ 1 := by rw [div_le_one (by positivity)]; exact he1.trans (by norm_num)
    have m0 : |c0 v| ≤ 51 := by have := abs_sub_abs_le_abs_sub (c0 v) (f0 v); rw [abs_sub_comm] at this; linarith
    have m1 : |c1 v| ≤ 51 := by have := abs_sub_abs_le_abs_sub (c1 v) (f1 v); rw [abs_sub_comm] at this; linarith
    have t0 : |(1-z)/10*(f0 v-c0 v)| = (1-z)/10*|f0 v-c0 v| ∨ |(1-z)/10*(f0 v-c0 v)| ≤ 0.015*(e/2^104) := by
      by_cases hh : 0 ≤ 1-z
      · left; rw [abs_mul,abs_of_nonneg (by linarith)]
      · right; rw [abs_mul,abs_of_neg (by linarith)]; exact mul_le_mul (by linarith) k0 (abs_nonneg _) (by norm_num)
    have t1 : |(1-z)/10*(f0 v-c0 v)|+|(1+z)/10*(f1 v-c1 v)| ≤ 0.23*(e/2^104) := by
      have hh : 0 ≤ e/2^104 := by positivity
      rw [abs_mul,abs_mul]
      have u0 := mul_le_mul_of_nonneg_left k0 (abs_nonneg ((1-z)/10))
      have u1 := mul_le_mul_of_nonneg_left k1 (abs_nonneg ((1+z)/10))
      have u2 : |(1-z)/10|+|(1+z)/10| ≤ 0.23 := by
        rcases abs_cases ((1-z)/10) with h | h <;> rcases abs_cases ((1+z)/10) with h' | h' <;> linarith
      have := mul_le_mul_of_nonneg_right u2 hh
      linarith
    have t2 : |(A-((1-z)/10+1/16))*c0 v| ≤ 51/2^104 := by rw [abs_mul]; exact (mul_le_mul ga m0 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have t3 : |(B-((1+z)/10+1/16))*c1 v| ≤ 51/2^104 := by rw [abs_mul]; exact (mul_le_mul gb m1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    show |((1-z)*f0 v+(1+z)*f1 v)/2/5-c v| ≤ _
    have e4 : ((1-z)*f0 v+(1+z)*f1 v)/2/5-c v = (1-z)/10*(f0 v-c0 v)+(1+z)/10*(f1 v-c1 v)-(A-((1-z)/10+1/16))*c0 v-(B-((1+z)/10+1/16))*c1 v+
      ((A-1/16)*c0 v+(B-1/16)*c1 v-c v) := by ring
    rw [e4]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans t1) t2)) t3)) h3).trans (le_of_eq ?_))
    ring
  · rw [show pkz (Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q) = ((n.a:ℤ)-2^100)*pkz p+((n.b:ℤ)-2^100)*pkz q by
      simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hp.eq,hq.eq]; ring
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,hpd k hk,hqd k hk]; simp
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
    have H : ∀ {m : ℕ} {c : ℤ}, (m:ℤ) ≤ 2^104 → |c| ≤ 2^124 → |((m:ℤ)-2^100)*c| ≤ 2^104*2^124 := fun {m c} hm hc => by
      rw [abs_mul]; refine mul_le_mul (abs_le.mpr ⟨?_,?_⟩) hc (abs_nonneg _) (by positivity)
      · have : (0:ℤ) ≤ m := Int.natCast_nonneg _; norm_num; linarith
      · linarith [show (0:ℤ) ≤ 2^100 by positivity]
    exact ((abs_add_le _ _).trans (add_le_add (H ba (hp.coeff_abs k)) (H bb (hq.coeff_abs k)))).trans (by norm_num)

theorem site_eq {β : Type} (bad : β) (V : List ℕ) (p0 p1 : ℕ) (n : Nd) (k : ℕ → ℕ → β) : site bad V p0 p1 n k = combC bad V n.t fun s =>
    Pan.red Pan.T4 Pan.M4 104 bad (Nat.sub (Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX) (Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100))) fun X => k s X := by
  cases n; rfl
/-- **a site** -/
theorem site_near {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {V : List ℕ} (hl : V.length ≤ 11) {f : ℕ → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hV : ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1)
    {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e' : ℝ} (he0 : 0 ≤ e') (he1 : e' ≤ 2^30) (h0 : Near p0 f0 e') (h1 : Near p1 f1 e')
    (b0 : ∀ v : ℝ, |v| ≤ 1 → |f0 v| ≤ 50) (b1 : ∀ v : ℝ, |v| ≤ 1 → |f1 v| ≤ 50) :
    (∀ (β : Type) (bad : β) (k : ℕ → ℕ → β), site bad V p0 p1 n k = bad) ∨ ∃ s X, (∀ (β : Type) (bad : β) (k : ℕ → ℕ → β), site bad V p0 p1 n k = k s X) ∧
      Near s (fun v => ∑ k ∈ range V.length, cheb k z*f k v) ((∑ k ∈ range 11, Z k)*e+46) ∧ Near X (fun v => ((1-z)*f0 v+(1+z)*f1 v)/2/5) (0.23*e'+126) := by
  rcases comb_site hn hl he hV with h | ⟨s,h,hs⟩
  · exact Or.inl fun β bad k => (site_eq ..).trans (h β bad _)
  rcases inp_site hn he0 he1 h0 h1 b0 b1 with h' | ⟨X,h',hX⟩
  · exact Or.inl fun β bad k => (site_eq ..).trans ((h β bad _).trans (h' β bad _))
  · exact Or.inr ⟨s,X,fun β bad k => (site_eq ..).trans ((h β bad _).trans (h' β bad _)),hs,hX⟩

/-! ### The exponential -/
theorem CA_eq : Pan.CA = 2*(N0*N0)+Pan.B15 := by decide +kernel
theorem arg_is {X s L : ℕ} {a b : ℝ → ℝ} (hX : Is X 20 a) (hs : Is s 20 b) (hL : L ≤ 2^250) :
    Runs (fun _ z k => arg z L X s k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-((a v*a v+b v*b v)/2^11-(L:ℝ)/2^219)| ≤ ep 115 128 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hX
  obtain ⟨q,hq,hqd,hqa⟩ := hs
  have hL' : (L:ℤ) ≤ 2^250 := by exact_mod_cast hL
  have hL0 : (0:ℤ) ≤ L := Int.natCast_nonneg _
  have cf : ∀ k, (p*p+q*q-Polynomial.C (L:ℤ)).coeff k = (p*p).coeff k+(q*q).coeff k-if k = 0 then (L:ℤ) else 0 := fun k => by
    rw [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C]
  have h := Pan.red_is Pan.rc15 (a := X*X+s*s+Pan.CA) (b := N0*((X+s)*2)+L) (q := p*p+q*q-Polynomial.C (L:ℤ)) (fun k hk => ?_) (fun k => ?_) ?_
  · have e1 : ∀ (β : Type) (z : β) (k : ℕ → β), arg z L X s k = Pan.red Pan.T15 Pan.M15 115 z (Nat.sub (X*X+s*s+Pan.CA) (N0*((X+s)*2)+L)) k := fun β z k => by
      have : Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul X X) (Nat.mul s s)) Pan.CA) (Nat.mul N0 (Nat.shiftLeft (Nat.add X s) 1))) L = Nat.sub (X*X+s*s+Pan.CA) (N0*((X+s)*2)+L) := by
        show X*X+s*s+Pan.CA-N0*((X+s) <<< 1)-L = X*X+s*s+Pan.CA-(N0*((X+s)*2)+L)
        rw [Nat.shiftLeft_eq,pow_one,Nat.sub_sub]
      unfold arg; rw [this]
    simp only [e1]
    refine h.imp fun Y ⟨c,h1,h2,_⟩ => ⟨c,h1,fun v hv => ?_⟩
    have := h2 v hv
    rwa [show Polynomial.aeval v (p*p+q*q-Polynomial.C (L:ℤ))/(2:ℝ)^(115+104) = (a v*a v+b v*b v)/2^11-(L:ℝ)/2^219 by
      rw [hpa,hqa,map_sub,map_add,map_mul,map_mul,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast,Int.cast_natCast]; field_simp; (try ring)] at this
  · rw [cf,Pan.mul_coeff_zero hp.deg hp.deg k hk,Pan.mul_coeff_zero hq.deg hq.deg k hk,if_neg (by omega)]; simp
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hp.coeff_abs k)
    have b2 := abs_le.mp (Pan.mul_coeff_abs hq.deg hq.coeff_abs hq.coeff_abs k)
    rw [abs_le]; norm_num at b1 b2 hL' ⊢; constructor <;> split_ifs <;> linarith [b1.1,b1.2,b2.1,b2.2]
  · rw [show pkz (p*p+q*q-Polynomial.C (L:ℤ)) = pkz p*pkz p+pkz q*pkz q-L by simp only [pkz,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C],CA_eq]
    push_cast; rw [hp.eq,hq.eq]; ring

theorem hstep_is {a h c m : ℕ} {f g : ℝ → ℝ} (hc : c+N0*N0 = Pan.B4+m*2^104) (hm : m ≤ 2^104) (hU : Is a 23 f) (hV : Is h 23 g) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add c (Nat.mul N0 (Nat.add a h))) (Nat.mul a h)) k) fun Y =>
      ∃ w, Is Y 23 w ∧ ∀ v : ℝ, |v| ≤ 1 → |w v-((m:ℝ)/2^104-f v*g v)| ≤ ep 104 120 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hU
  obtain ⟨q,hq,hqd,hqa⟩ := hV
  have hm' : (m:ℤ) ≤ 2^104 := by exact_mod_cast hm
  have hm0 : (0:ℤ) ≤ m := Int.natCast_nonneg _
  obtain ⟨M,hM⟩ : ∃ M : ℤ, M = m*2^104 := ⟨_,rfl⟩
  have hMr : (M:ℝ) = m*2^104 := by rw [hM]; push_cast; ring
  have cf : ∀ k, (Polynomial.C M-p*q).coeff k = (if k = 0 then M else 0)-(p*q).coeff k := fun k => by rw [Polynomial.coeff_sub,Polynomial.coeff_C]
  refine (Pan.red_is Pan.rc4 (q := Polynomial.C M-p*q) (fun k hk => ?_) (fun k => ?_) ?_).imp fun Y ⟨w,h1,h2,_⟩ => ⟨w,h1,fun v hv => ?_⟩
  · rw [cf,Pan.mul_coeff_zero hp.deg hq.deg k hk,if_neg (by omega),sub_zero]
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k)
    rw [hM,abs_le]; norm_num at b1 hm' ⊢; constructor <;> split_ifs <;> linarith [b1.1,b1.2]
  · show ((c+N0*(a+h) : ℕ) : ℤ)-((a*h : ℕ) : ℤ) = _
    have h5 : (c:ℤ) = Pan.B4+m*2^104-N0*N0 := by have := congrArg (Nat.cast : ℕ → ℤ) hc; push_cast at this; linarith
    rw [show pkz (Polynomial.C M-p*q) = M-pkz p*pkz q by simp only [pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [h5,hp.eq,hq.eq,hM]; ring
  · have := h2 v hv
    rwa [show Polynomial.aeval v (Polynomial.C M-p*q)/(2:ℝ)^(104+104) = (m:ℝ)/2^104-f v*g v by
      rw [hpa,hqa,map_sub,map_mul,Polynomial.aeval_C,pow_add]; simp only [algebraMap_int_eq,eq_intCast]; rw [hMr]; field_simp; (try ring)] at this

theorem hexp_is {a : ℕ} {f : ℝ → ℝ} (ha : Is a 23 f) (hf : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/16) {ρ : ℝ} (hρ : 1/2^104+ep 104 120+ρ/16 ≤ ρ) :
    ∀ {cs : List ℕ} {ws : List ℝ}, List.Forall₂ (EC (1/2^104)) cs ws → ∀ {h : ℕ} {g g' : ℝ → ℝ}, Is h 23 g' → (∀ v : ℝ, |v| ≤ 1 → |g v-g' v| ≤ ρ) →
      Runs (fun _ z k => hexp z a cs h k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |hr (f v) ws (g v)-c v| ≤ ρ := by
  intro cs ws hcs
  induction hcs with
  | nil => intro h g g' hh hg; exact Runs.ret ⟨g',hh,hg⟩
  | @cons c w cs ws hc _ ih =>
    intro h g g' hh hg
    obtain ⟨m,h1,h2,h3,-⟩ := hc
    refine (hstep_is h1 h2 ha hh).bind (f := fun h _ z k => hexp z a cs h k) fun Y ⟨w',hw,hw'⟩ => ?_
    refine ih (g := fun v => w-f v*g v) hw fun v hv => ?_
    have k1 := hw' v hv; have k2 := hf v hv; have k3 := hg v hv
    rw [show w-f v*g v-w' v = (w-m/2^104)-f v*(g v-g' v)-(w' v-(m/2^104-f v*g' v)) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h3 ?_)) k1).trans (?_ : 1/2^104+ρ/16+ep 104 120 ≤ ρ))
    · rw [abs_mul]; exact (mul_le_mul k2 k3 (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    · linarith

theorem hr_exp16 {a : ℝ} (ha : |a| ≤ 1/16) : |Real.exp (-a)-hr a expW (1/479001600)| ≤ 3/2^86 := by
  have h := Real.exp_bound (x := -a) (n := 13) (by rw [abs_neg]; linarith) (by norm_num)
  have e : hr a expW (1/479001600) = ∑ m ∈ range 13, (-a)^m/(Nat.factorial m) := by
    simp [hr,expW,sum_range_succ,Nat.factorial]; ring
  rw [e]; refine h.trans ?_
  have h2 : |(-a)|^13 ≤ (1/16)^13 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg]; exact ha) 13
  calc _ ≤ (1/16:ℝ)^13*((Nat.succ 13:ℕ)/((Nat.factorial 13 : ℕ)*(13:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
theorem exp12_is : Is exp12 0 (fun _ => ((2^104/479001600:ℕ):ℝ)/2^104) := by
  have h : ∀ k, (Polynomial.C ((2^104/479001600:ℕ):ℤ)).coeff k = if k = 0 then ((2^104/479001600:ℕ):ℤ) else 0 := fun k => Polynomial.coeff_C
  refine ⟨Polynomial.C ((2^104/479001600:ℕ):ℤ),⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [h,if_neg (by omega)]
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; split_ifs <;> norm_num
  · rw [pkz,Polynomial.eval_C]; exact_mod_cast (show exp12 = 2^104/479001600+N0 by decide +kernel)
  · rw [h,if_neg (by omega)]
  · rw [Polynomial.aeval_C,algebraMap_int_eq,eq_intCast,Int.cast_natCast]

/-- **`exp (-α)`** -/
theorem exp_is {a : ℕ} {f α : ℝ → ℝ} (ha : Is a 23 f) (hα : ∀ v : ℝ, |v| ≤ 1 → |α v| ≤ 0.06) (hf : ∀ v : ℝ, |v| ≤ 1 → |α v-f v| ≤ 2/3/2^84) :
    Runs (fun _ z k => hexp z a expL exp12 k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |exp (-α v)-c v| ≤ 1/2^82 := by
  have hf' : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/16 := fun v hv => by
    have := abs_sub_abs_le_abs_sub (f v) (α v); rw [abs_sub_comm] at this
    linarith [hα v hv,hf v hv,show (2:ℝ)/3/2^84 ≤ 1/1000 by norm_num]
  refine (hexp_is ha hf' (ρ := 1.61/2^84) (by unfold ep; norm_num) Pan.expL_ok (g := fun _ => 1/479001600) (exp12_is.mono (by norm_num)) fun v _ => by norm_num [abs_le]).imp
    fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
  have k1 := h2 v hv; have k2 := hr_exp16 (hf' v hv); have k3 := hf v hv
  have k4 : |exp (-α v)-exp (-f v)| ≤ 1.1*(2/3/2^84) := by
    have e : exp (-α v)-exp (-f v) = exp (-f v)*(exp (f v-α v)-1) := by rw [mul_sub,← exp_add]; ring_nf
    have l1 : exp (-f v) ≤ 1.07 := by
      have h5 := (abs_le.mp (hf' v hv)).1
      have : exp (-f v) ≤ exp (1/16) := exp_le_exp.mpr (by linarith)
      have h6 := Real.abs_exp_sub_one_sub_id_le (x := 1/16) (by norm_num [abs_le])
      have := (abs_le.mp h6).2; norm_num at this ⊢; linarith
    have l2 : |exp (f v-α v)-1| ≤ 1.02*(2/3/2^84) := by
      have h7 : |f v-α v| ≤ 2/3/2^84 := by rw [abs_sub_comm]; exact k3
      have h8 := Real.abs_exp_sub_one_sub_id_le (x := f v-α v) (h7.trans (by norm_num))
      have h9 : (f v-α v)^2 ≤ 0.02*(2/3/2^84) := by
        rw [← sq_abs,pow_two]; exact mul_le_mul (h7.trans (by norm_num)) h7 (abs_nonneg _) (by norm_num)
      have := abs_add_le (exp (f v-α v)-1-(f v-α v)) (f v-α v)
      rw [sub_add_cancel] at this; linarith
    rw [e,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul l1 l2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e : exp (-α v)-c v = (exp (-α v)-exp (-f v))+(exp (-f v)-hr (f v) expW (1/479001600))+(hr (f v) expW (1/479001600)-c v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k4 k2)) k1).trans (by norm_num))

/-- **repeated squaring**, error relative to `max 1 f` -/
theorem sqs_is (n : ℕ) : ∀ {U : ℕ} {f g : ℝ → ℝ} {δ : ℝ}, Is U 23 g → 0 ≤ δ → (∀ v : ℝ, |v| ≤ 1 → 0 ≤ f v ∧ |f v-g v| ≤ δ*max 1 (f v)) →
    (2+1/2^40)^n*(δ+ep 104 120) ≤ 1/2^40 →
    Runs (fun _ z k => sqs z n U k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f v^(2^n)-c v| ≤ (2+1/2^40)^n*(δ+ep 104 120)*max 1 (f v^(2^n)) := by
  have hep : 0 ≤ ep 104 120 := by unfold ep; positivity
  induction n with
  | zero =>
    intro U f g δ hU hδ hf _
    refine Runs.ret ⟨g,hU,fun v hv => ?_⟩
    have := (hf v hv).2
    rw [pow_zero,pow_zero,pow_one,one_mul]
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (le_max_left _ _)))
  | succ n ih =>
    intro U f g δ hU hδ hf h1
    have h3 : (1:ℝ) ≤ (2+1/2^40)^(n+1) := one_le_pow₀ (by norm_num)
    have hs : δ+ep 104 120 ≤ 1/2^40 := (le_mul_of_one_le_left (by positivity) h3).trans h1
    have hd : δ*δ ≤ 1/2^40*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    set δ' := 2*δ+δ*δ+ep 104 120 with hδ'
    have hk : (2+1/2^40)^n*(δ'+ep 104 120) ≤ (2+1/2^40)^(n+1)*(δ+ep 104 120) := by
      rw [show (2+1/2^40:ℝ)^(n+1) = (2+1/2^40)^n*(2+1/2^40) from pow_succ _ _,mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ 1/2^40*ep 104 120 := by positivity
      rw [hδ']; linarith
    refine (Pan.mr_is hU hU).bind (f := fun h _ z k => sqs z n h k) fun Y ⟨c,h4,h5⟩ => ?_
    refine (ih (f := fun v => f v*f v) (δ := δ') h4 (by positivity) (fun v hv => ⟨mul_self_nonneg _,?_⟩) (hk.trans h1)).imp fun Y ⟨w,h6,h7⟩ => ⟨w,h6,fun v hv => ?_⟩
    · obtain ⟨p0,p1⟩ := hf v hv
      have p2 := h5 v hv
      have M : max 1 (f v*f v) = max 1 (f v)*max 1 (f v) := by
        rcases le_total (f v) 1 with h | h
        · rw [max_eq_left h,max_eq_left (mul_le_one₀ h p0 h),mul_one]
        · rw [max_eq_right h,max_eq_right (one_le_mul_of_one_le_of_one_le h h)]
      have m1 : 1 ≤ max 1 (f v) := le_max_left _ _
      have m2 : f v ≤ max 1 (f v) := le_max_right _ _
      show |f v*f v-c v| ≤ _
      rw [M]; generalize max 1 (f v) = m at *
      have q := Pan.prod_err p1 p1 (show |f v| ≤ m by rwa [abs_of_nonneg p0]) (show |f v| ≤ m by rwa [abs_of_nonneg p0])
      rw [show f v*f v-c v = (f v*f v-g v*g v)-(c v-g v*g v) by ring]
      refine (abs_sub _ _).trans ((add_le_add q p2).trans ?_)
      have : ep 104 120 ≤ ep 104 120*(m*m) := le_mul_of_one_le_right hep (one_le_mul_of_one_le_of_one_le m1 m1)
      rw [hδ']; linarith
    · have q := h7 v hv
      have e : (f v*f v)^(2^n) = f v^(2^(n+1)) := by rw [← pow_two,← pow_mul,pow_succ']
      rw [e] at q
      exact q.trans (mul_le_mul_of_nonneg_right hk (zero_le_one.trans (le_max_left _ _)))
end PanPlan.A
end
end

/- Source module: PanA6 -/
@[expose] public section

/-! Lane A, file 6: running sums over the nodes and the moments of a cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC pkz site Nd Gr G1 G2 grades pows moms arg hexp sqs expL exp12 Acc nodes forceL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-! ### Constants of the orders -/
def t2 (n : ℕ) : ℕ := if n ≤ 8 then 136 else 152
def tm (n : ℕ) : ℕ := if n ≤ 8 then 140 else 156
structure GrOk (n : ℕ) (g : Gr) : Prop where
  two : ∃ B, RC g.T2 Pan.M2 102 (t2 n) B ∧ g.C2 = N0*N0+B
  four : RC g.T4 Pan.M4 104 (t2 n) g.B4
  m : ∃ B, RC g.Tm Pan.M20 120 (tm n) B ∧ g.Cm = N0*N0+B
theorem G1_ok {n : ℕ} (hn : n ≤ 8) : GrOk n G1 := by
  have e1 : t2 n = 136 := if_pos hn
  have e2 : tm n = 140 := if_pos hn
  refine ⟨⟨Pan.pf 256 48 (Pan.bd 102 136),?_,by decide +kernel⟩,?_,⟨Pan.pf 256 48 (Pan.bd 120 140),?_,by decide +kernel⟩⟩ <;> simp only [e1,e2]
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
theorem G2_ok {n : ℕ} (hn : ¬n ≤ 8) : GrOk n G2 := by
  have e1 : t2 n = 152 := if_neg hn
  have e2 : tm n = 156 := if_neg hn
  refine ⟨⟨Pan.pf 256 48 (Pan.bd 102 152),?_,by decide +kernel⟩,?_,⟨Pan.pf 256 48 (Pan.bd 120 156),?_,by decide +kernel⟩⟩ <;> simp only [e1,e2]
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
def Gs (n : ℕ) (gs : List Gr) : Prop := ∀ i < gs.length, GrOk (n+i) (gs.getD i G1)
theorem grades_ok : Gs 0 grades := by
  intro i hi
  have hi : i < 21 := hi
  rw [zero_add]
  interval_cases i
  all_goals first | exact G1_ok (by norm_num) | exact G2_ok (by norm_num)
theorem Gs.tail {n : ℕ} {g : Gr} {gs : List Gr} (h : Gs n (g::gs)) : GrOk n g ∧ Gs (n+1) gs :=
  ⟨by simpa using h 0 (by simp),fun i hi => by have := h (i+1) (by simpa using hi); rwa [List.getD_cons_succ,show n+(i+1) = n+1+i by omega] at this⟩

/-! ### Powers of `4 s` -/
theorem pows_cons (s q a : ℕ) (l : List ℕ) (g : Gr) (gs : List Gr) (p : ℕ) : pows s q (a::l) (g::gs) p =
    Pan.red g.T2 Pan.M2 102 [] (Nat.sub (Nat.add (Nat.mul p s) g.C2) (Nat.mul N0 (Nat.add p s))) fun p' => (a+p*q)::pows s q l gs p' := by
  have h : ∀ (a : ℕ) (m : List ℕ), (List.rec (motive := fun _ => List ℕ) [a] (fun h t _ => a::h::t) m : List ℕ) = a::m := fun a m => by cases m <;> rfl
  cases g with | mk T2 C2 T4 B4 Tm Cm =>
  have e : pows s q (a::l) (Gr.mk T2 C2 T4 B4 Tm Cm::gs) p = Pan.fc (Nat.add a (Nat.mul p q)) fun a => Pan.red T2 Pan.M2 102 [] (Nat.sub (Nat.add (Nat.mul p s) C2) (Nat.mul N0 (Nat.add p s))) fun p =>
      List.rec (motive := fun _ => List ℕ) [a] (fun h t _ => a::h::t) (pows s q l gs p) := rfl
  rw [e,Pan.fc_eq]; simp only [h]; rfl

theorem pows_ok {s : ℕ} {σ : ℝ → ℝ} (hs : Is s 20 σ) (q : ℕ) (l : List ℕ) : ∀ (gs : List Gr) (n p : ℕ) (a : ℝ → ℝ), Gs n gs → Is p 23 a →
    (pows s q l gs p).length ≤ l.length ∧ ((pows s q l gs p).length = l.length → ∃ (P : ℕ → ℕ) (ϖ : ℕ → ℝ → ℝ), ϖ 0 = a ∧
      (∀ i < l.length, Is (P i) 23 (ϖ i) ∧ (pows s q l gs p).getD i 0 = l.getD i 0+P i*q) ∧
      ∀ i, i+1 < l.length → ∀ v : ℝ, |v| ≤ 1 → |ϖ (i+1) v-4*(ϖ i v*σ v)| ≤ ep 102 (t2 (n+i))) := by
  induction l with
  | nil => exact fun gs n p a _ _ => ⟨le_rfl,fun _ => ⟨fun _ => 0,fun _ => a,rfl,fun i hi => absurd hi (by simp),fun i hi => absurd hi (by simp)⟩⟩
  | cons b l ih =>
    intro gs n p a hg hp
    cases gs with
    | nil => exact ⟨Nat.zero_le _,fun h => absurd h (by show ¬0 = _; simp)⟩
    | cons g gs =>
      obtain ⟨h0,h1⟩ := hg.tail
      obtain ⟨B,hB,hC⟩ := h0.two
      rw [pows_cons]
      rcases Pan.mul_is hB hC hp hs with h | ⟨p',h,c,h2,h3,-⟩ <;> simp only at h
      · rw [h]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      · rw [h]
        obtain ⟨i1,i2⟩ := ih gs (n+1) p' c h1 h2
        refine ⟨by simpa using i1,fun hl => ?_⟩
        obtain ⟨P,ϖ,j0,j1,j2⟩ := i2 (by simpa using hl)
        refine ⟨fun i => Nat.casesOn i p P,fun i => Nat.casesOn i a ϖ,rfl,fun i hi => ?_,fun i hi v hv => ?_⟩
        · cases i with
          | zero => exact ⟨hp,by simp⟩
          | succ i => simpa using j1 i (by simpa using hi)
        · cases i with
          | zero =>
            show |ϖ 0 v-4*(a v*σ v)| ≤ _
            have := h3 v hv
            rw [j0]; rw [show a v*σ v*((2:ℝ)^104/2^102) = 4*(a v*σ v) by norm_num; ring] at this; exact this
          | succ i => rw [show n+(i+1) = n+1+i by omega]; exact j2 i (by simpa using hi) v hv

/-! ### Running sums -/
/-- the number `a` is a sum of packed polynomials with total weight `Q`; `f` is the sum of the computed functions with weights in units `2^-104` -/
def Acs (a Q : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℤ, (a:ℤ) = pkz p+N0*Q ∧ (∀ k, 24 ≤ k → p.coeff k = 0) ∧ (∀ k, |p.coeff k| ≤ Q*2^124) ∧
  ∀ v : ℝ, f v = Polynomial.aeval v p/2^208
theorem Acs.zero : Acs 0 0 (fun _ => 0) := ⟨0,by simp [pkz],fun _ _ => rfl,fun _ => by simp,fun v => by simp⟩
theorem Acs.add {a Q P q : ℕ} {f ϖ : ℝ → ℝ} (h : Acs a Q f) (hP : Is P 23 ϖ) : Acs (a+P*q) (Q+q) (fun v => f v+ϖ v*((q:ℝ)/2^104)) := by
  obtain ⟨p,h1,h2,h3,h4⟩ := h
  obtain ⟨r,hr,hrd,hra⟩ := hP
  refine ⟨p+Polynomial.C (q:ℤ)*r,?_,fun k hk => ?_,fun k => ?_,fun v => ?_⟩
  · rw [show pkz (p+Polynomial.C (q:ℤ)*r) = pkz p+q*pkz r by simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [h1,hr.eq]; ring
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,h2 k hk,hrd k (by omega)]; simp
  · have k1 := h3 k
    have k2 : |(q:ℤ)*r.coeff k| ≤ q*2^124 := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]; exact mul_le_mul_of_nonneg_left (hr.coeff_abs k) (Int.natCast_nonneg q)
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Nat.cast_add]
    generalize (2:ℤ)^124 = B at *
    have := abs_add_le (p.coeff k) ((q:ℤ)*r.coeff k)
    linarith
  · show f v+ϖ v*((q:ℝ)/2^104) = _
    rw [h4,hra,map_add,map_mul,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast,Int.cast_natCast]
    rw [show (2:ℝ)^208 = 2^104*2^104 by rw [← pow_add]]; field_simp; (try ring)

theorem moms_cons (QN ln a : ℕ) (l : List ℕ) (g : Gr) (gs : List Gr) : moms QN ln (a::l) (g::gs) = Pan.red g.T4 Pan.M4 104 [] (Nat.sub (Nat.add a g.B4) QN) fun a =>
    Pan.red g.Tm Pan.M20 120 [] (Nat.sub (Nat.add (Nat.mul a ln) g.Cm) (Nat.mul N0 (Nat.add a ln))) fun a => a::moms QN ln l gs := by cases g; rfl
theorem moms_ok {Q ln : ℕ} (hQ : Q ≤ 2^120) {lam : ℝ → ℝ} (hl : Is ln 20 lam) (l : List ℕ) : ∀ (gs : List Gr) (n : ℕ), Gs n gs →
    (moms (N0*Q) ln l gs).length ≤ l.length ∧ ((moms (N0*Q) ln l gs).length = l.length → ∀ i < l.length, ∀ f, Acs (l.getD i 0) Q f →
      ∃ c, Is ((moms (N0*Q) ln l gs).getD i 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-f v*lam v/2^16| ≤ ep 120 (tm (n+i))+|lam v|/2^16*ep 104 (t2 (n+i))) := by
  induction l with
  | nil => exact fun gs n _ => ⟨le_rfl,fun _ i hi => absurd hi (by simp)⟩
  | cons a l ih =>
    intro gs n hg
    cases gs with
    | nil => exact ⟨Nat.zero_le _,fun h => absurd h (by show ¬0 = _; simp)⟩
    | cons g gs =>
      obtain ⟨h0,h1⟩ := hg.tail
      obtain ⟨B,hB,hC⟩ := h0.m
      rw [moms_cons]
      rcases Pan.red_all g.T4 Pan.M4 104 (Nat.sub (Nat.add a g.B4) (N0*Q)) with h | h
      · rw [h]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      rw [h]; set a' := Nat.shiftRight (Nat.land (Nat.sub (Nat.add a g.B4) (N0*Q)) Pan.M4) 104 with ha'
      clear_value a'
      rcases Pan.red_all g.Tm Pan.M20 120 (Nat.sub (Nat.add (Nat.mul a' ln) g.Cm) (Nat.mul N0 (Nat.add a' ln))) with k | k
      · rw [k]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      rw [k]; set a'' := Nat.shiftRight (Nat.land (Nat.sub (Nat.add (Nat.mul a' ln) g.Cm) (Nat.mul N0 (Nat.add a' ln))) Pan.M20) 120 with ha''
      clear_value a''
      obtain ⟨i1,i2⟩ := ih gs (n+1) h1
      refine ⟨by simpa using i1,fun hh i hi f hf => ?_⟩
      cases i with
      | succ i =>
        rw [List.getD_cons_succ,show n+(i+1) = n+1+i by omega]; rw [List.getD_cons_succ] at hf
        exact i2 (by simpa using hh) i (by simpa using hi) f hf
      | zero =>
        rw [List.getD_cons_zero,add_zero]; rw [List.getD_cons_zero] at hf
        obtain ⟨p,p1,p2,p3,p4⟩ := hf
        have hQ' : (Q:ℤ) ≤ 2^120 := by exact_mod_cast hQ
        have R := Pan.red_is h0.four (a := a+g.B4) (b := N0*Q) (q := p) (fun k hk => p2 k (by omega))
          (fun k => (p3 k).trans ((mul_le_mul_of_nonneg_right hQ' (by positivity)).trans (by norm_num))) (by push_cast; rw [p1]; ring)
        obtain ⟨c,c1,c2⟩ : ∃ c, Is a' 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-f v| ≤ ep 104 (t2 n) := by
          rcases R with r | ⟨U,r,c,r1,r2,-⟩
          · exact absurd ((h (Option ℕ) none some).symm.trans (r (Option ℕ) none some)) (Option.some_ne_none _)
          · have := (h (Option ℕ) none some).symm.trans (r (Option ℕ) none some)
            rw [Option.some.inj this]
            exact ⟨c,r1,fun v hv => by have := r2 v hv; rwa [show (2:ℝ)^(104+104) = 2^208 from rfl,← p4] at this⟩
        obtain ⟨d,d1,d2⟩ : ∃ d, Is a'' 23 d ∧ ∀ v : ℝ, |v| ≤ 1 → |d v-c v*lam v*(2^104/2^120)| ≤ ep 120 (tm n) := by
          rcases Pan.mul_is hB hC c1 hl with r | ⟨U,r,c,r1,r2,-⟩
          · exact absurd ((k (Option ℕ) none some).symm.trans (r (Option ℕ) none some)) (Option.some_ne_none _)
          · have := (k (Option ℕ) none some).symm.trans (r (Option ℕ) none some)
            rw [Option.some.inj this]
            exact ⟨c,r1,r2⟩
        refine ⟨d,d1,fun v hv => ?_⟩
        rw [show d v-f v*lam v/2^16 = (d v-c v*lam v*(2^104/2^120))+lam v/2^16*(c v-f v) by
          rw [show ((2:ℝ)^104/2^120) = 1/2^16 by norm_num]; ring]
        refine (abs_add_le _ _).trans (add_le_add (d2 v hv) ?_)
        rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ) < 2^16 by positivity)]
        exact mul_le_mul_of_nonneg_left (c2 v hv) (by positivity)

/-! ### All nodes of a cell -/
/-- error of the power `n` at a node: `aE n + bE n * E` -/
def aE : ℕ → ℝ
  | 0 => 1/2^71
  | n+1 => 1.0805*aE n+ep 102 (t2 n)
def bE : ℕ → ℝ
  | 0 => 1/2^71
  | n+1 => 1.0805*bE n+5/2^71
theorem ep_nn (s t : ℕ) : 0 ≤ ep s t := by unfold ep; positivity
theorem aE_nn : ∀ n, 0 ≤ aE n
  | 0 => by unfold aE; positivity
  | n+1 => by have := aE_nn n; have := ep_nn 102 (t2 n); unfold aE; positivity
theorem bE_nn : ∀ n, 0 ≤ bE n
  | 0 => by unfold bE; positivity
  | n+1 => by have := bE_nn n; unfold bE; positivity

theorem pow_err {E x σ : ℝ} {ϖ : ℕ → ℝ} (hE : 0 ≤ E) (hx : |x| ≤ 1.0804) (hσ : |x-4*σ| ≤ 1/2^71) (h0 : |E-ϖ 0| ≤ aE 0+bE 0*E) {N : ℕ} (hN : N ≤ 21)
    (h : ∀ i, i+1 < N → |ϖ (i+1)-4*(ϖ i*σ)| ≤ ep 102 (t2 i)) : ∀ i < N, |E*x^i-ϖ i| ≤ aE i+bE i*E := by
  intro i
  induction i with
  | zero => intro _; rwa [pow_zero,mul_one]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega); have h2 := h i hi
    have h3 : |4*σ| ≤ 1.0805 := by
      have := abs_sub_abs_le_abs_sub (4*σ) x; rw [abs_sub_comm] at this; linarith [show (1:ℝ)/2^71 ≤ 0.0001 by norm_num]
    have h4 : |E*x^i| ≤ 5*E := by
      rw [abs_mul,abs_of_nonneg hE,abs_pow,mul_comm]
      refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans ((pow_le_pow_right₀ (by norm_num) (show i ≤ 20 by omega)).trans (by norm_num))) hE
    rw [show E*x^(i+1)-ϖ (i+1) = 4*σ*(E*x^i-ϖ i)+E*x^i*(x-4*σ)-(ϖ (i+1)-4*(ϖ i*σ)) by rw [pow_succ]; ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (b := 1.0805*(aE i+bE i*E)) (d := 5*E*(1/2^71)) ?_ ?_)) h2).trans (le_of_eq ?_))
    · rw [abs_mul]; exact mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)
    · rw [abs_mul]; exact mul_le_mul h4 hσ (abs_nonneg _) (by positivity)
    · rw [aE,bE]; ring

/-- what is known at one node: the offset, the input, the exponential -/
structure NodeV (V : List ℕ) (p0 p1 L : ℕ) (n : Nd) (w : ℝ) (E x : ℝ → ℝ) : Prop where
  w0 : 0.002 ≤ w
  q : |(n.q:ℝ)/2^104-w| ≤ 1/2^104
  size : ∀ v : ℝ, |v| ≤ 1 → 0 ≤ E v ∧ |x v| ≤ 1.0804
  run : ∀ (k : ℕ → ℕ → ℕ → Acc) (r : List ℕ) (sx : List (ℕ × ℕ)),
    (site .bad V p0 p1 n fun s X => arg .bad L X s fun a => hexp .bad a expL exp12 fun h => sqs .bad 10 h fun e => k s X e) = .ok r sx →
    ∃ s X e σ η, k s X e = .ok r sx ∧ Is s 20 σ ∧ Is e 23 η ∧ ∀ v : ℝ, |v| ≤ 1 → |x v-4*σ v| ≤ 1/2^71 ∧ |E v-η v| ≤ 1/2^71*max 1 (E v)

theorem nodes_cons (V : List ℕ) (p0 p1 L : ℕ) (n : Nd) (l : List Nd) (m : List ℕ) (r : List (ℕ × ℕ)) :
    nodes V p0 p1 L (n::l) m r = (site .bad V p0 p1 n fun s X => arg .bad L X s fun a => hexp .bad a expL exp12 fun h => sqs .bad 10 h fun e =>
      forceL .bad (pows s n.q m grades e) fun m => nodes V p0 p1 L l m ((s,X)::r)) := by cases n; rfl

theorem small_E {i : ℕ} (hi : i < 21) : aE i ≤ 1/2 ∧ bE i ≤ 1/2 := by
  have H : ∀ i, aE i ≤ 2^i/2^40 ∧ bE i ≤ 2^i/2^40 := fun i => by
    induction i with
    | zero => constructor <;> norm_num [aE,bE]
    | succ i ih =>
      have h1 : ep 102 (t2 i) ≤ 1/2^49 := by unfold t2; split_ifs <;> norm_num [ep]
      have h2 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)/2^40 ≤ 2^i/2^40 := div_le_div_of_nonneg_right h2 (by positivity)
      have h4 : (2:ℝ)^(i+1)/2^40 = 2*(2^i/2^40) := by ring
      rw [h4]; generalize (2:ℝ)^i/2^40 = x at *
      norm_num at h1 h3
      constructor
      · rw [aE]; linarith [ih.1]
      · rw [bE]; norm_num; linarith [ih.2]
  have h5 : (2:ℝ)^i/2^40 ≤ 1/2 := by
    have : (2:ℝ)^i ≤ 2^20 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  exact ⟨(H i).1.trans h5,(H i).2.trans h5⟩
theorem node_term {w q E y ϖ a b : ℝ} (hw : 0.002 ≤ w) (hq : |q-w| ≤ 1/2^104) (hE : 0 ≤ E) (hy : |y| ≤ 5*E) (ha : 0 ≤ a ∧ a ≤ 1/2) (hb : 0 ≤ b ∧ b ≤ 1/2) (h : |y-ϖ| ≤ a+b*E) :
    |w*y-ϖ*q| ≤ (a+1/2^90)*w+(b+1/2^90)*(w*E) := by
  have h1 : |ϖ| ≤ 6*E+1 := by
    have := abs_sub_abs_le_abs_sub ϖ y; rw [abs_sub_comm] at this
    linarith [mul_le_mul_of_nonneg_right hb.2 hE]
  rw [show w*y-ϖ*q = w*(y-ϖ)-ϖ*(q-w) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ w by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ w by linarith)
  have h3 := mul_le_mul h1 hq (abs_nonneg _) (by positivity)
  have h4 : (6*E+1)*(1/2^104) ≤ 1/2^90*w+1/2^90*(w*E) := by
    have k1 : (1:ℝ)/2^104 ≤ 1/2^90*w := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)); norm_num
    have k2 : 6*(1/2^104) ≤ 1/2^90*w := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)); norm_num
    have := mul_le_mul_of_nonneg_right k2 hE; linarith
  linarith

theorem max_le (E : ℝ) (hE : 0 ≤ E) : max 1 E ≤ 1+E := max_le_iff.mpr ⟨by linarith,by linarith⟩
theorem nodes_ok {V : List ℕ} {p0 p1 L : ℕ} (l : List Nd) : ∀ (js : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ))), List.Forall₂ (fun n j => NodeV V p0 p1 L n j.1 j.2.1 j.2.2) l js →
    ∀ (m : List ℕ) (r : List (ℕ × ℕ)) (m' : List ℕ) (r' : List (ℕ × ℕ)), m.length ≤ 21 → nodes V p0 p1 L l m r = .ok m' r' → m'.length ≤ m.length ∧ (m'.length = m.length →
      ∀ i < m.length, ∀ (Q : ℕ) (f S W M : ℝ → ℝ), Acs (m.getD i 0) Q f → (∀ v : ℝ, |v| ≤ 1 → |S v-f v| ≤ (aE i+1/2^90)*W v+(bE i+1/2^90)*M v) →
        ∃ f', Acs (m'.getD i 0) (Q+(l.map Nd.q).sum) f' ∧ ∀ v : ℝ, |v| ≤ 1 → |S v+(js.map fun j => j.1*(j.2.1 v*j.2.2 v^i)).sum-f' v| ≤
          (aE i+1/2^90)*(W v+(js.map fun j => j.1).sum)+(bE i+1/2^90)*(M v+(js.map fun j => j.1*j.2.1 v).sum)) := by
  induction l with
  | nil =>
    intro js hj m r m' r' _ h
    cases hj
    have h : Acc.ok m r = .ok m' r' := h
    injection h with h1 h2; subst h1
    exact ⟨le_rfl,fun _ i _ Q f S W M hf hS => ⟨f,by simpa using hf,fun v hv => by simpa using hS v hv⟩⟩
  | cons n l ih =>
    intro js hj m r m' r' hm h
    cases hj with
    | @cons _ j _ js hn hj =>
    rw [nodes_cons] at h
    obtain ⟨s,X,e,σ,η,h1,hs,he,hv⟩ := hn.run (fun s X e => forceL .bad (pows s n.q m grades e) fun m => nodes V p0 p1 L l m ((s,X)::r)) _ _ h
    obtain ⟨g1,g2⟩ := pows_ok hs n.q m grades 0 e η grades_ok he
    generalize hP : pows s n.q m grades e = m₁ at *
    have h1 : nodes V p0 p1 L l m₁ ((s,X)::r) = .ok m' r' := by
      cases m₁ with
      | nil => exact absurd (show Acc.bad = Acc.ok m' r' from h1) (by simp)
      | cons a m₁ => exact h1
    obtain ⟨i1,i2⟩ := ih js hj m₁ _ m' r' (g1.trans hm) h1
    refine ⟨i1.trans g1,fun hl i hi Q f S W M hf hS => ?_⟩
    have hl1 : m₁.length = m.length := le_antisymm g1 (by omega)
    obtain ⟨P,ϖ,q0,q1,q2⟩ := g2 hl1
    obtain ⟨k1,k2⟩ := q1 i hi
    have hA := hf.add (q := n.q) k1
    rw [← k2] at hA
    obtain ⟨f',f1,f2⟩ := i2 (by omega) i (by omega) _ _ (fun v => S v+j.1*(j.2.1 v*j.2.2 v^i)) (fun v => W v+j.1) (fun v => M v+j.1*j.2.1 v) hA fun v hv' => by
      obtain ⟨s1,s2⟩ := hn.size v hv'
      obtain ⟨t1,t2'⟩ := hv v hv'
      have t3 := pow_err (E := j.2.1 v) (x := j.2.2 v) (σ := σ v) (ϖ := fun i => ϖ i v) s1 s2 t1 (by
        show |j.2.1 v-ϖ 0 v| ≤ _
        rw [q0]; refine t2'.trans ((mul_le_mul_of_nonneg_left (max_le _ s1) (by positivity)).trans (le_of_eq ?_)); unfold aE bE; ring) hm
        (fun i hi => by have := q2 i hi v hv'; rwa [zero_add] at this) i hi
      have t4 : |j.2.1 v*j.2.2 v^i| ≤ 5*j.2.1 v := by
        rw [abs_mul,abs_of_nonneg s1,abs_pow,mul_comm]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) s2 i).trans ((pow_le_pow_right₀ (by norm_num) (show i ≤ 20 by omega)).trans (by norm_num))) s1
      have t5 := small_E (show i < 21 by omega)
      have t6 := node_term hn.w0 hn.q s1 t4 ⟨aE_nn i,t5.1⟩ ⟨bE_nn i,t5.2⟩ t3
      rw [show S v+j.1*(j.2.1 v*j.2.2 v^i)-(f v+ϖ i v*((n.q:ℝ)/2^104)) = (S v-f v)+(j.1*(j.2.1 v*j.2.2 v^i)-ϖ i v*((n.q:ℝ)/2^104)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add (hS v hv') t6).trans (le_of_eq (by ring)))
    refine ⟨f',by simpa [add_assoc] using f1,fun v hv' => ?_⟩
    have := f2 v hv'
    simp only [List.map_cons,List.sum_cons]
    simpa only [add_assoc] using this
end PanPlan.A
end
end

/- Source module: PanA7 -/
@[expose] public section

/-! Lane A, file 7: one node and one cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs N0 e0 ep SC site Nd Cd Cel pows moms arg hexp sqs expL exp12 Acc nodes combs comb grades)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-- the exponential of a node in the scale of the test -/
def nE (sh : ℕ) (x S : ℝ → ℝ) (v : ℝ) : ℝ := 2^sh*exp (-((x v)^2+(S v)^2)/2)
theorem nE_pow (sh : ℕ) (x S : ℝ → ℝ) (v : ℝ) : exp (-(((x v)^2+(S v)^2)/2^11-sh*Real.log 2/2^10))^(2^10) = nE sh x S v := by
  have h2 : (2:ℝ)^sh = exp (sh*Real.log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [nE,h2,← exp_add,← exp_nat_mul]; congr 1; push_cast; ring

theorem arg_err {x χ S σ lg l c : ℝ} (hx : |x| ≤ 10) (hS : |S| ≤ 0.2701) (h1 : |x-χ| ≤ 1.3237e7/2^104) (h2 : |S-σ| ≤ 1.2282e9/2^104)
    (h3 : |l-lg| ≤ 1/2^209) (h4 : |c-((χ*χ+σ*σ)/2^11-l/2^10)| ≤ ep 115 128) : |(x^2+S^2)/2^11-lg/2^10-c| ≤ 2/3/2^84 := by
  have sq : ∀ {x χ B e : ℝ}, |x| ≤ B → |x-χ| ≤ e → e ≤ 1/2^70 → |x^2-χ*χ| ≤ e*(2*B+1/2^70) := fun {x χ B e} hx h he => by
    rw [show x^2-χ*χ = (x-χ)*(2*x-(x-χ)) by ring,abs_mul]
    refine mul_le_mul h ((abs_sub _ _).trans (add_le_add ?_ (h.trans he))) (abs_nonneg _) ((abs_nonneg _).trans h)
    rw [abs_mul,abs_two]; exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have k1 := sq hx h1 (by norm_num)
  have k2 := sq hS h2 (by norm_num)
  rw [show (x^2+S^2)/2^11-lg/2^10-c = ((x^2-χ*χ)/2^11+(S^2-σ*σ)/2^11)+((l-lg)/2^10-(c-((χ*χ+σ*σ)/2^11-l/2^10))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ((abs_sub _ _).trans (add_le_add ?_ h4))).trans
    (?_ : (1.3237e7/2^104*(2*10+1/2^70)/2^11+1.2282e9/2^104*(2*0.2701+1/2^70)/2^11)+(1/2^209/2^10+ep 115 128) ≤ 2/3/2^84))
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^11 by positivity)]; exact div_le_div_of_nonneg_right k1 (by positivity)
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^11 by positivity)]; exact div_le_div_of_nonneg_right k2 (by positivity)
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^10 by positivity)]; exact div_le_div_of_nonneg_right h3 (by positivity)
  · unfold ep; norm_num

theorem alpha_le {x S : ℝ} {sh : ℕ} (hx : |x| ≤ 10) (hS : |S| ≤ 0.2701) (hsh : sh ≤ 48) : |(x^2+S^2)/2^11-sh*Real.log 2/2^10| ≤ 0.06 := by
  have h1 : x^2 ≤ 10^2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
  have h2 : S^2 ≤ 0.2701^2 := sq_le_sq' (by linarith [(abs_le.mp hS).1]) (abs_le.mp hS).2
  have h3 : (sh:ℝ) ≤ 48 := by exact_mod_cast hsh
  have h4 := Real.log_two_lt_d9
  have h5 := Real.log_two_gt_d9
  have h6 : (sh:ℝ)*Real.log 2 ≤ 48*0.6931471808 := mul_le_mul h3 h4.le (by linarith) (by norm_num)
  have h7 : 0 ≤ (sh:ℝ)*Real.log 2 := by positivity
  rw [abs_le]; constructor <;> norm_num at h1 h2 h6 ⊢ <;> linarith [sq_nonneg x,sq_nonneg S]

theorem L_le {L sh : ℕ} (hsh : sh ≤ 48) (hL : |(L:ℝ)/2^209-sh*Real.log 2| ≤ 1/2^209) : L ≤ 2^250 := by
  have h3 : (sh:ℝ) ≤ 48 := by exact_mod_cast hsh
  have h6 : (sh:ℝ)*Real.log 2 ≤ 48*0.6931471808 := mul_le_mul h3 Real.log_two_lt_d9.le (log_nonneg (by norm_num)) (by norm_num)
  have h7 := (abs_le.mp hL).2
  have h8 : (L:ℝ)/2^209 ≤ 2^41 := by linarith [show (1:ℝ)/2^209 ≤ 1 by norm_num,show (48*0.6931471808+1:ℝ) ≤ 2^41 by norm_num]
  rw [div_le_iff₀ (by positivity),← pow_add] at h8; exact_mod_cast h8

/-- values of the trial that are given to the nodes -/
def VOk (V : List ℕ) (f : ℕ → ℝ → ℝ) : Prop := V.length ≤ 11 ∧ ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ 1.1165e8/2^104 ∧ |c v| ≤ 1
def Sg (V : List ℕ) (f : ℕ → ℝ → ℝ) (z v : ℝ) : ℝ := ∑ k ∈ range V.length, cheb k z*f k v
def Xi (f0 f1 : ℝ → ℝ) (z v : ℝ) : ℝ := ((1-z)*f0 v+(1+z)*f1 v)/2/5
structure CutOk (p : ℕ) (f : ℝ → ℝ) : Prop where
  near : Near p f 5.7545e7
  size : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 50

theorem node_ok {n : Nd} {z w : ℝ} (hn : NodeN n z w (fun _ => 1)) (hz : |z| ≤ 1) (hw : 0.002 ≤ w) {V : List ℕ} {f : ℕ → ℝ → ℝ} (hV : VOk V f)
    {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} (h0 : CutOk p0 f0) (h1 : CutOk p1 f1) (hS : ∀ v : ℝ, |v| ≤ 1 → |Sg V f z v| ≤ 0.2701)
    {L sh : ℕ} (hsh : sh ≤ 48) (hL : |(L:ℝ)/2^209-sh*Real.log 2| ≤ 1/2^209) :
    NodeV V p0 p1 L n w (nE sh (Xi f0 f1 z) (Sg V f z)) (fun v => 4*Sg V f z v) := by
  have hx : ∀ v : ℝ, |v| ≤ 1 → |Xi f0 f1 z v| ≤ 10 := fun v hv => by
    have a0 := abs_le.mp (h0.size v hv); have a1 := abs_le.mp (h1.size v hv); have hz := abs_le.mp hz
    have b0 := mul_le_mul_of_nonneg_left a0.2 (show 0 ≤ 1-z by linarith)
    have b1 := mul_le_mul_of_nonneg_left a0.1 (show 0 ≤ 1-z by linarith)
    have b2 := mul_le_mul_of_nonneg_left a1.2 (show 0 ≤ 1+z by linarith)
    have b3 := mul_le_mul_of_nonneg_left a1.1 (show 0 ≤ 1+z by linarith)
    unfold Xi; rw [abs_le]; constructor <;> linarith
  refine ⟨hw,hn.q,fun v hv => ⟨by unfold nE; positivity,?_⟩,fun k r sx h => ?_⟩
  · rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]; linarith [hS v hv]
  have nb : (Acc.bad:Acc) ≠ Acc.ok r sx := by simp
  rcases site_near hn hV.1 (by norm_num) hV.2 (by norm_num) (by norm_num) h0.near h1.near h0.size h1.size with b | ⟨s,X,hk,⟨σ,hσ,hσ'⟩,⟨χ,hχ,hχ'⟩⟩
  · exact absurd ((b _ _ _).symm.trans h) nb
  replace h := (hk _ _ _).symm.trans h
  obtain ⟨a,-,⟨c,hc,hc'⟩,h⟩ := (arg_is hχ hσ (L_le hsh hL)).hit h nb
  have hσ1 : ∀ v : ℝ, |v| ≤ 1 → |Sg V f z v-σ v| ≤ 1.2282e9/2^104 := fun v hv => (hσ' v hv).trans (by simp; norm_num)
  have hχ1 : ∀ v : ℝ, |v| ≤ 1 → |Xi f0 f1 z v-χ v| ≤ 1.3237e7/2^104 := fun v hv => (hχ' v hv).trans (by norm_num)
  obtain ⟨h',-,⟨g,hg,hg'⟩,h⟩ := (exp_is (α := fun v => ((Xi f0 f1 z v)^2+(Sg V f z v)^2)/2^11-sh*Real.log 2/2^10) hc
    (fun v hv => alpha_le (hx v hv) (hS v hv) hsh) fun v hv => arg_err (l := (L:ℝ)/2^209) (hx v hv) (hS v hv) (hχ1 v hv) (hσ1 v hv) hL
      (by have := hc' v hv; rwa [show (L:ℝ)/2^219 = (L:ℝ)/2^209/2^10 by rw [div_div,← pow_add]] at this)).hit h nb
  obtain ⟨e,-,⟨η,hη,hη'⟩,h⟩ := (sqs_is 10 (f := fun v => exp (-(((Xi f0 f1 z v)^2+(Sg V f z v)^2)/2^11-sh*Real.log 2/2^10))) (δ := 1/2^82) hg (by positivity)
    (fun v hv => ⟨(exp_pos _).le,(hg' v hv).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))⟩) (by unfold ep; norm_num)).hit h nb
  refine ⟨s,X,e,σ,η,h,hσ,hη,fun v hv => ⟨?_,?_⟩⟩
  · rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    refine (mul_le_mul_of_nonneg_left (hσ1 v hv) (by norm_num)).trans (by norm_num)
  · have := hη' v hv
    rw [nE_pow] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by unfold ep; norm_num) (zero_le_one.trans (le_max_left _ _)))

/-! ### Half the length of a cell -/
theorem len_is {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e : ℝ} (h0 : Near p0 f0 e) (h1 : Near p1 f1 e) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103)) k) fun Y =>
      Near Y (fun v => (f1 v-f0 v)/2) (e+24) := by
  obtain ⟨c0,⟨p,hp,hpd,hpa⟩,g0⟩ := h0
  obtain ⟨c1,⟨q,hq,hqd,hqa⟩,g1⟩ := h1
  have h := Pan.lin_is Pan.rc4 (P := p1*2^103) (N := p0*2^103) (d := 20) (q := Polynomial.C (2^103)*(q-p)) ?_ (by norm_num) (fun k hk => ?_) fun k => ?_
  · have e1 : Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103) = Nat.sub (Nat.add (p1*2^103) Pan.B4) (p0*2^103) := by
      show p1 <<< 103+Pan.B4-p0 <<< 103 = _; rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]; rfl
    rw [e1]
    refine h.imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
    have h3 := h2 v hv
    rw [show Polynomial.aeval v (Polynomial.C (2^103)*(q-p))/(2:ℝ)^(104+104) = (c1 v-c0 v)/2 by
      rw [hpa,hqa,map_mul,map_sub,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring),abs_sub_comm,e0_eq] at h3
    have k0 := g0 v hv; have k1 := g1 v hv
    show |(f1 v-f0 v)/2-c v| ≤ _
    rw [show (f1 v-f0 v)/2-c v = (f1 v-c1 v)/2-(f0 v-c0 v)/2+((c1 v-c0 v)/2-c v) by ring]
    rw [abs_le] at h3 k0 k1 ⊢
    rw [add_div]; constructor <;> linarith [h3.1,h3.2,k0.1,k0.2,k1.1,k1.2]
  · rw [show Pan.pkz (Polynomial.C (2^103)*(q-p)) = 2^103*(Pan.pkz q-Pan.pkz p) by simp only [Pan.pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hp.eq,hq.eq]; ring
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_sub,hpd k hk,hqd k hk]; simp
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_sub]
    have b1 := abs_le.mp (hp.coeff_abs k)
    have b2 := abs_le.mp (hq.coeff_abs k)
    rw [abs_le]; norm_num at b1 b2 ⊢; constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]

/-! ### The moments of a cell -/
theorem cell_eq (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift p0 p1 : ℕ) (d : Cd) (c0 : List ℤ) (cs : List (List ℤ)) : Pan.cell nds QN Ts shift p0 p1 d (c0::cs) =
    comb .bad Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft d.c 208) 135)) c0 fun v0 =>
      Pan.fL .bad (combs Ts cs) fun V => Pan.red Pan.T4 Pan.M4 104 .bad (Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103)) fun ln =>
      Pan.Acc.rec (motive := fun _ => Cel) .bad (fun m sx => Pan.fL .bad (moms QN ln m grades) fun A => .ok A (v0::V) p0 p1 sx) (nodes (v0::V) p0 p1 d.L nds Pan.zeros21 []) := by
  cases d; rfl
theorem sum_q : ∀ (l : List Nd) (js : List ((ℝ) × (ℝ → ℝ) × (ℝ → ℝ))), List.Forall₂ (fun n (j : ℝ × (ℝ → ℝ) × (ℝ → ℝ)) => |(n.q:ℝ)/2^104-j.1| ≤ 1/2^104) l js →
    (((l.map Nd.q).sum:ℕ):ℝ)/2^104 ≤ (js.map fun j => j.1+1/2^104).sum
  | _,_,.nil => by simp
  | _,_,.cons h t => by
    have := sum_q _ _ t
    simp only [List.map_cons,List.sum_cons]; rw [Nat.cast_add,add_div]
    linarith [(abs_le.mp h).2]

/-- **a cell**: the literals `B` are the sums of the nodes times half the length -/
theorem cell_ok {nds : List Nd} {Ts : List ℕ} {shift p0 p1 v0 : ℕ} {d : Cd} {c0 : List ℤ} {cs : List (List ℤ)} {f0 f1 : ℝ → ℝ} (h0 : CutOk p0 f0) (h1 : CutOk p1 f1)
    (hc0 : ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft d.c 208) 135)) c0 k = k v0)
    {js : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ))} (hj : List.Forall₂ (fun n j => NodeV (v0::combs Ts cs) p0 p1 d.L n j.1 j.2.1 j.2.2) nds js) (hQ : (nds.map Nd.q).sum ≤ 2^120)
    {B A V : List ℕ} {q0 q1 : ℕ} {sx : List (ℕ × ℕ)} (h : Pan.cell nds (N0*(nds.map Nd.q).sum) Ts shift p0 p1 d (c0::cs) = .ok A V q0 q1 sx) (hA : A = B) (hB : B.length = 21) :
    ∃ lam : ℝ → ℝ, (∀ v : ℝ, |v| ≤ 1 → |(f1 v-f0 v)/2-lam v| ≤ 1/2^77) ∧ ∀ i < 21, ∃ f' c : ℝ → ℝ, Is (B.getD i 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 →
      |(js.map fun j => j.1*(j.2.1 v*j.2.2 v^i)).sum-f' v| ≤ (aE i+1/2^90)*(js.map fun j => j.1).sum+(bE i+1/2^90)*(js.map fun j => j.1*j.2.1 v).sum ∧
      |c v-f' v*lam v/2^16| ≤ ep 120 (tm i)+|lam v|/2^16*ep 104 (t2 i) := by
  have nb : ∀ A V p q sx, (Cel.bad:Cel) ≠ Cel.ok A V p q sx := by simp
  rw [cell_eq,hc0,fL_eq] at h
  obtain ⟨ln,-,⟨lam,hl,hl'⟩,h⟩ := (len_is h0.near h1.near).hit h (nb _ _ _ _ _)
  cases hN : nodes (v0::combs Ts cs) p0 p1 d.L nds Pan.zeros21 [] with
  | bad => rw [hN] at h; exact absurd h (nb _ _ _ _ _)
  | ok m sx' =>
    rw [hN] at h
    replace h : Cel.ok (moms (N0*(nds.map Nd.q).sum) ln m grades) (v0::combs Ts cs) p0 p1 sx' = Cel.ok A V q0 q1 sx := by
      rw [← h]; exact (fL_eq Cel.bad (moms (N0*(nds.map Nd.q).sum) ln m grades) fun A => Cel.ok A (v0::combs Ts cs) p0 p1 sx').symm
    injection h with h _ _ _ _
    have z21 : Pan.zeros21.length = 21 := rfl
    obtain ⟨i1,i2⟩ := nodes_ok nds js hj Pan.zeros21 [] m sx' (by rw [z21]) hN
    obtain ⟨k1,k2⟩ := moms_ok hQ hl m grades 0 grades_ok
    rw [h,hA] at k1 k2; rw [z21] at i1 i2
    have hm : m.length = 21 := by omega
    refine ⟨lam,fun v hv => (hl' v hv).trans (by norm_num),fun i hi => ?_⟩
    obtain ⟨f',f1',f2⟩ := i2 hm i hi 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by
      have : Pan.zeros21.getD i 0 = 0 := by unfold Pan.zeros21; interval_cases i <;> rfl
      rw [this]; exact Acs.zero) (fun v _ => by simp)
    rw [zero_add] at f1'
    obtain ⟨c,c1,c2⟩ := k2 (by rw [hB,hm]) i (by omega) f' f1'
    rw [zero_add] at c2
    exact ⟨f',c,c1,fun v hv => ⟨by simpa only [zero_add] using f2 v hv,c2 v hv⟩⟩

/-! ### Errors of the moments -/
/-- **the errors that the test guarantees** -/
def momErr' (n : ℕ) : ℝ := if n ≤ 8 then (7*n+4)/2^80 else (n-8)/2^61
def aT (n : ℕ) : ℝ := [0.5,24.56,50.55,78.64,108.99,141.78,177.21,215.49,256.85,301.54,1573255.36,3272831.97,5109224.49,7093446.61,9237398.61,11553938.75,14056960.37,16761475.23,19683703.54,22841171.23,26252815.07].getD n 0
def bT (n : ℕ) : ℝ := [0.5,3.06,5.82,8.8,12.02,15.5,19.26,23.33,27.72,32.47,37.6,43.14,49.13,55.6,62.59,70.14,78.3,87.12,96.65,106.95,118.07].getD n 0
theorem tab_ok {n : ℕ} (hn : n < 21) : aE n ≤ aT n/2^70 ∧ bE n ≤ bT n/2^70 := by
  have sA : ∀ n < 20, 1.0805*(aT n/2^70)+ep 102 (t2 n) ≤ aT (n+1)/2^70 := fun n hn => by interval_cases n <;> norm_num [aT,t2,ep]
  have sB : ∀ n < 20, 1.0805*(bT n/2^70)+5/2^71 ≤ bT (n+1)/2^70 := fun n hn => by interval_cases n <;> norm_num [bT]
  induction n with
  | zero => constructor <;> norm_num [aE,bE,aT,bT]
  | succ n ih =>
    have ih := ih (by omega)
    exact ⟨(by rw [aE]; linarith [ih.1] : aE (n+1) ≤ 1.0805*(aT n/2^70)+ep 102 (t2 n)).trans (sA n (by omega)),
      (by rw [bE]; linarith [ih.2] : bE (n+1) ≤ 1.0805*(bT n/2^70)+5/2^71).trans (sB n (by omega))⟩
theorem err_tab {n : ℕ} (hn : n < 21) : (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*8.1+35/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) ≤ momErr' n := by
  obtain ⟨h1,h2⟩ := tab_ok hn
  have h3 : (1/2^16)*((aT n/2^70+1/2^90)*12.3+(bT n/2^70+1/2^90)*8.1+35/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) ≤ momErr' n := by
    interval_cases n <;> norm_num [aT,bT,t2,tm,ep,momErr']
  refine le_trans ?_ h3
  gcongr
theorem mom_num {n : ℕ} (hn : n < 21) {l lam S f' c W M : ℝ} (hl : 1.74 ≤ l ∧ l ≤ 6.1) (h1 : |l-lam| ≤ 1/2^77) (hW : 0 ≤ W ∧ W ≤ 2.001) (hM : 0 ≤ M) (hS : |S| ≤ 5*M)
    (h2 : |S-f'| ≤ (aE n+1/2^90)*W+(bE n+1/2^90)*M) (h3 : |c-f'*lam/2^16| ≤ ep 120 (tm n)+|lam|/2^16*ep 104 (t2 n)) :
    |l*S/2^16-c| ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M)+(4*(l*M)+2)/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) := by
  have ha := small_E hn; have ha0 := aE_nn n; have hb0 := bE_nn n; have he := ep_nn 104 (t2 n)
  have g1 : |lam| ≤ 6.2 := by
    have := abs_sub_abs_le_abs_sub lam l; rw [abs_sub_comm] at this
    rw [abs_of_nonneg (show 0 ≤ l by linarith [hl.1])] at this; linarith [hl.2,show (1:ℝ)/2^77 ≤ 0.1 by norm_num]
  have g2 : |f'| ≤ 6*M+2 := by
    have := abs_sub_abs_le_abs_sub f' S; rw [abs_sub_comm] at this
    have k1 := mul_le_mul (show aE n+1/2^90 ≤ 0.6 by norm_num at ha ⊢; linarith [ha.1]) hW.2 hW.1 (by norm_num)
    have k2 := mul_le_mul_of_nonneg_right (show bE n+1/2^90 ≤ 0.6 by norm_num at ha ⊢; linarith [ha.2]) hM
    linarith
  have g3 : 1.74*M ≤ l*M := mul_le_mul_of_nonneg_right hl.1 hM
  rw [show l*S/2^16-c = (l*(S-f')+f'*(l-lam))/2^16-(c-f'*lam/2^16) by ring]
  have j1 : |l*(S-f')| ≤ (aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ l by linarith [hl.1])]
    refine (mul_le_mul_of_nonneg_left h2 (by linarith [hl.1])).trans ?_
    have : l*W ≤ 12.3 := (mul_le_mul hl.2 hW.2 hW.1 (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ aE n+1/2^90 by positivity)
    linarith
  have j2 : |f'*(l-lam)| ≤ (4*(l*M)+2)/2^77 := by
    rw [abs_mul]; refine (mul_le_mul g2 h1 (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have j3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g1 (show (0:ℝ) ≤ 2^16 by positivity)) he
  refine (abs_sub _ _).trans ((add_le_add (b := ((aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M)+(4*(l*M)+2)/2^77)/2^16) ?_ (h3.trans (add_le_add_right j3 _))).trans (le_of_eq (by ring)))
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2^16 by positivity)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add j1 j2)) (by positivity)
/-- the mass from its literal -/
theorem mass_num {y c : ℝ} (hc : c ≤ 8/2^16) (h : |y/2^16-c| ≤ (1/2^16)*((aE 0+1/2^90)*12.3+(bE 0+1/2^90)*y+(4*y+2)/2^77+6.2*ep 104 (t2 0))+ep 120 (tm 0)) : y ≤ 8.001 := by
  have := (abs_le.mp h).2
  norm_num [aE,bE,t2,tm,ep] at this ⊢; norm_num at hc; linarith
theorem mom_fin {n : ℕ} (hn : n < 21) {y a : ℝ} (hy : y ≤ 8.001) (h : a ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*y+(4*y+2)/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n)) :
    a ≤ momErr' n := by
  refine h.trans (le_trans ?_ (err_tab hn))
  have hb0 := bE_nn n
  have := mul_le_mul_of_nonneg_left (show y ≤ 8.1 by linarith) (show 0 ≤ bE n+1/2^90 by positivity)
  have : (4*y+2)/2^77 ≤ 35/2^77 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  gcongr
end PanPlan.A
end
end

/- Source module: PanA8 -/
@[expose] public section

/-! Lane A, file 8: the lists of `gate` and `cellsT` taken apart, the coefficients of a good family, the values of the trial. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs N0 e0 ep SC site Nd Cd Cel combs comb nrm low offN TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

theorem gdT {b x : Bool} (h : Pan.gd b false x = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl,h⟩
theorem gdN (b : Bool) (x y : ℕ) : Pan.gd b x y = if b = true then y else x := by cases b <;> rfl
theorem Runs.val {α : Type} {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} (h : Runs c P) {U : α} (h' : ∀ (β : Type) (z : β) (k : α → β), c β z k = k U) : P U := by
  rcases h with h | ⟨V,h1,h2⟩
  · exact absurd ((h (Option α) none some).symm.trans (h' (Option α) none some)) (by simp)
  · rw [← Option.some.inj ((h1 (Option α) none some).symm.trans (h' (Option α) none some))]; exact h2

theorem comb_runs (Ts : List ℕ) (P N : ℕ) (c : List ℤ) : Runs (fun _ z k => comb z Ts P N c k) fun _ => True := by
  obtain ⟨P,N,h⟩ : ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC c Ts P N k = k P' N' := by
    have : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC cs Us P N k = k P' N' := by
      intro cs
      induction cs with
      | nil => exact fun Us P N => ⟨P,N,fun _ _ => rfl⟩
      | cons c cs ih =>
        intro Us P N
        cases Us with
        | nil => exact ⟨P,N,fun _ _ => rfl⟩
        | cons U Us =>
          cases c with
          | ofNat c =>
            obtain ⟨P',N',h⟩ := ih Us (P+U*(c <<< 104/SC)) (N+N0*(c <<< 104/SC))
            exact ⟨P',N',fun β k => (Pan.fc3 (c <<< 104/SC) (fun c => P+U*c) (fun c => N+N0*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
          | negSucc c =>
            obtain ⟨P',N',h⟩ := ih Us (P+N0*((c+1) <<< 104/SC)) (N+U*((c+1) <<< 104/SC))
            exact ⟨P',N',fun β k => (Pan.fc3 ((c+1) <<< 104/SC) (fun c => P+N0*c) (fun c => N+U*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
    exact this c Ts P N
  rcases Pan.red_all Pan.T4 Pan.M4 104 (Nat.sub (Nat.add P Pan.B4) N) with h' | h'
  · exact Or.inl fun β z k => (h β _).trans (h' β z k)
  · exact Or.inr ⟨_,fun β z k => (h β _).trans (h' β z k),trivial⟩

/-! ### Sizes of one cell -/
theorem lenR : ∀ A : List ℕ, (List.rec (motive := fun _ => ℕ) 0 (fun _ _ n => Nat.succ n) A : ℕ) = A.length
  | [] => rfl
  | _::A => congrArg Nat.succ (lenR A)
structure SizeOk (f : Bool) (A V : List ℕ) : Prop where
  len : A.length = 21
  off : offN V TW15 0 ≤ if f = true then 5607680607217613838812936035557703 else 4153837486827862102824397063376076
  top : nrm (A.getD 0 0) ≤ 2475880078570760549798248448
  bot : 58028439341502200385896448 ≤ low (A.getD 0 0)
  tail : (if f = true then nrm (A.getD 20 0)*24 else nrm (A.getD 20 0)*2^12) ≤ low (A.getD 0 0)
theorem size_ok {f : Bool} {A V : List ℕ} (h : Pan.sizeC f A V = true) : SizeOk f A V := by
  unfold Pan.sizeC at h
  obtain ⟨h1,h⟩ := gdT h
  obtain ⟨h2,h⟩ := gdT h
  obtain ⟨h3,h⟩ := gdT h
  rw [Pan.fc_eq] at h
  obtain ⟨h4,h⟩ := gdT h
  rw [Pan.fc_eq] at h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h
  rw [lenR] at h1
  rw [gdN] at h2 h5; rw [nthL_eq] at h3 h4 h5; rw [nthL_eq] at h5
  refine ⟨h1,h2,h3,h4,le_trans (le_of_eq ?_) h5⟩
  split_ifs
  · rfl
  · exact (Nat.shiftLeft_eq _ _).symm

/-! ### `gate` over the cells -/
def cZ (shift c : ℕ) : ℕ := Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)
/-- what the gate says about one cell -/
def GateAt (Ts : List ℕ) (shift : ℕ) (cs : List (List ℤ)) (d : Cd) (A : List ℕ) (P : Prop) : Prop :=
  ∃ c0 cs' v0, cs = c0::cs' ∧ (∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift d.c) c0 k = k v0) ∧ (combs Ts cs').length = cs'.length ∧
    ∃ f : Bool, (f = true → P) ∧ SizeOk f A (v0::combs Ts cs')
theorem GateAt.imp {Ts : List ℕ} {shift : ℕ} {cs : List (List ℤ)} {d : Cd} {A : List ℕ} {P Q : Prop} (h : GateAt Ts shift cs d A P) (hPQ : P → Q) : GateAt Ts shift cs d A Q :=
  let ⟨a,b,c,h1,h2,h3,f,h4,h5⟩ := h; ⟨a,b,c,h1,h2,h3,f,fun h => hPQ (h4 h),h5⟩
theorem gateC_cons (Ts : List ℕ) (shift : ℕ) (c0 : List ℤ) (cs : List (List ℤ)) (rest : List (List (List ℤ))) (d : Cd) (ds : List Cd) (A : List ℕ) (As : List (List ℕ)) (b : Bool) :
    Pan.gateC Ts shift ((c0::cs)::rest) (d::ds) (A::As) b = comb false Ts Pan.P0c (cZ shift d.c) c0 fun v0 => Pan.fL false (combs Ts cs) fun V =>
      Pan.gd (Pan.sameLen V cs) false (Pan.gd (Pan.sizeC (Pan.gd b (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) rest) true) A (v0::V)) false
        (Pan.gateC Ts shift rest ds As false)) := by cases d; rfl
theorem gateC_ok (Ts : List ℕ) (shift : ℕ) (d0 : Cd) : ∀ (cells : List (List (List ℤ))) (ds : List Cd) (As : List (List ℕ)) (b : Bool), Pan.gateC Ts shift cells ds As b = true →
    ds.length = cells.length ∧ As.length = cells.length ∧ ∀ i < cells.length, GateAt Ts shift (cells.getD i []) (ds.getD i d0) (As.getD i []) ((b = true ∧ i = 0) ∨ i+1 = cells.length)
  | [], [], [], _, _ => ⟨rfl,rfl,fun i hi => absurd hi (by simp)⟩
  | [], [], _::_, _, h => absurd h Bool.false_ne_true
  | [], _::_, _, _, h => absurd h Bool.false_ne_true
  | _::_, [], _, _, h => absurd h Bool.false_ne_true
  | _::_, _::_, [], _, h => absurd h Bool.false_ne_true
  | []::_, _::_, _::_, _, h => absurd h Bool.false_ne_true
  | (c0::cs)::rest, d::ds, A::As, b, h => by
    rw [gateC_cons] at h
    obtain ⟨v0,h0,-,h⟩ := (comb_runs Ts Pan.P0c (cZ shift d.c) c0).hit h Bool.false_ne_true
    rw [fL_eq] at h
    obtain ⟨h1,h⟩ := gdT h
    obtain ⟨h2,h⟩ := gdT h
    obtain ⟨i1,i2,i3⟩ := gateC_ok Ts shift d0 rest ds As false h
    refine ⟨by simp [i1],by simp [i2],fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨c0,cs,v0,rfl,h0,sameLen_eq h1,_,fun hf => ?_,size_ok h2⟩
      cases b with
      | true => exact Or.inl ⟨rfl,rfl⟩
      | false =>
        cases rest with
        | nil => exact Or.inr rfl
        | cons _ _ => exact absurd hf Bool.false_ne_true
    | succ i =>
      refine (i3 i (by simpa using hi)).imp fun h => ?_
      rcases h with ⟨h,_⟩ | h
      · exact absurd h Bool.false_ne_true
      · exact Or.inr (by simpa using h)

/-! ### The cells with their literals -/
theorem eqL_eq' : ∀ {l l' : List ℕ}, Pan.eqL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Nat.beq a b) false (Pan.eqL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gdT h'
    rw [Nat.eq_of_beq_eq_true h₁,eqL_eq' h₂]
theorem cells_ok (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift : ℕ) (d0 : Cd) : ∀ (cs : List (List (List ℤ))) (ps : List ℕ) (ds : List Cd) (As : List (List ℕ)),
    Pan.eqCs (Pan.cells nds QN Ts shift cs ps ds) As = true → As.length = cs.length →
    ∀ i < cs.length, ∃ A V q0 q1 sx, Pan.cell nds QN Ts shift (ps.getD i 0) (ps.getD (i+1) 0) (ds.getD i d0) (cs.getD i []) = .ok A V q0 q1 sx ∧ A = As.getD i []
  | [], _, _, _, _, _ => fun i hi => absurd hi (by simp)
  | _::_, _, _, [], _, h => absurd h (by simp)
  | _::_, [], _, _::_, h, _ => absurd h Bool.false_ne_true
  | _::_, [_], _, _::_, h, _ => absurd h Bool.false_ne_true
  | _::_, _::_::_, [], _::_, h, _ => absurd h Bool.false_ne_true
  | c::cs, p0::p1::ps, d::ds, B::As, h, hl => by
    have e : Pan.cells nds QN Ts shift (c::cs) (p0::p1::ps) (d::ds) = Cel.rec (motive := fun _ => List Cel) [] (fun A V q0 q1 sx =>
      Cel.ok A V q0 q1 sx::Pan.cells nds QN Ts shift cs (p1::ps) ds) (Pan.cell nds QN Ts shift p0 p1 d c) := rfl
    rw [e] at h
    generalize hC : Pan.cell nds QN Ts shift p0 p1 d c = C at h
    cases C with
    | bad => exact absurd h Bool.false_ne_true
    | ok A V q0 q1 sx =>
      have h : Pan.gd (Pan.eqL A B) false (Pan.eqCs (Pan.cells nds QN Ts shift cs (p1::ps) ds) As) = true := h
      obtain ⟨h1,h2⟩ := gdT h
      intro i hi
      cases i with
      | zero => exact ⟨A,V,q0,q1,sx,hC,eqL_eq' h1⟩
      | succ i => exact cells_ok nds QN Ts shift d0 cs (p1::ps) ds As h2 (by simpa using hl) i (by simpa using hi)

/-! ### Coefficients -/
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos)
theorem cut_coef {l : List ℤ} (h : ∀ x : ℝ, |x| ≤ 1 → |cutPos x l| ≤ 50) : ∀ c ∈ l, |ordinate c| ≤ 100 := by
  intro c hc
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hc
  have := coeff_bound (N := l.length) (a := fun n => ordinate (l.getD n 0)) (B := 50) (fun x hx => by
    have := h x hx; rw [cutPos,evaluate_sum x ordinate 0 l 0] at this; simpa only [zero_add] using this) hn
  simp only [List.getD_eq_getElem _ _ hn] at this
  linarith
theorem cell_coef {B : List (List ℤ)} (h : ∀ x : ℝ, |x| ≤ 1 → ∀ z : ℝ, |z| ≤ 1 → |Wits.Gaussian.V14.Outer.trial B x z| ≤ 48.4) : ∀ l ∈ B, ∀ c ∈ l, |ordinate c| ≤ 194 := by
  intro l hl c hc
  obtain ⟨m,hm,rfl⟩ := List.getElem_of_mem hl
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hc
  have h1 : ∀ x : ℝ, |x| ≤ 1 → |evaluate x ordinate 0 B[m]| ≤ 2*48.4 := fun x hx => by
    have := coeff_bound (N := B.length) (a := fun n => evaluate x ordinate 0 (B.getD n [])) (B := 48.4) (fun z hz => by
      have := h x hx z hz; rw [Wits.Gaussian.V14.Outer.trial,evaluate_sum z _ [] B 0] at this; simpa only [zero_add] using this) hm
    simpa only [List.getD_eq_getElem _ _ hm] using this
  have := coeff_bound (N := B[m].length) (a := fun n => ordinate (B[m].getD n 0)) (B := 2*48.4) (fun x hx => by
    have := h1 x hx; rw [evaluate_sum x ordinate 0 B[m] 0] at this; simpa only [zero_add] using this) hn
  simp only [List.getD_eq_getElem _ _ hn] at this
  linarith

/-! ### Values of the trial -/
/-- coefficient `k` in `z` of signal minus centre -/
def cf (X σ : ℝ → ℝ) (y : ℝ) (B : List (List ℤ)) (k : ℕ) (v : ℝ) : ℝ := evaluate (X v) ordinate 0 (B.getD k [])-(if k = 0 then σ v+y else 0)
theorem Sg_eq {X σ : ℝ → ℝ} {y : ℝ} {B : List (List ℤ)} {V : List ℕ} (hV : V.length = B.length) (hB : 1 ≤ B.length) (z v : ℝ) :
    Sg V (cf X σ y B) z v = Wits.Gaussian.V14.Outer.trial B (X v) z-σ v-y := by
  rw [Sg,Wits.Gaussian.V14.Outer.trial,evaluate_sum z _ [] B 0,hV]
  obtain ⟨n,hn⟩ : ∃ n, B.length = n+1 := ⟨B.length-1,by omega⟩
  rw [hn,sum_range_succ',sum_range_succ']
  simp only [cf,if_neg (Nat.succ_ne_zero _),sub_zero,zero_add,if_true]
  simp only [cheb]; ring

theorem TW_ge {k : ℕ} (hk : k < 11) : 1024 ≤ TW15.getD k 0 := by unfold TW15; interval_cases k <;> simp
theorem TW_len : TW15.length = 11 := rfl
/-- sizes of the values -/
theorem V_ok {X : ℝ → ℝ} (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {shift c : ℕ} {σ : ℝ → ℝ} (hs : Near shift σ 30) (hc : c ≤ 2^20)
    {c0 : List ℤ} {cs : List (List ℤ)} (hl : (c0::cs).length ≤ 11) (hl' : ∀ l ∈ c0::cs, l.length ≤ 21) (hC : ∀ l ∈ c0::cs, ∀ c ∈ l, |ordinate c| ≤ 194) {v0 : ℕ}
    (h0 : ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift c) c0 k = k v0) (h1 : (combs Ts cs).length = cs.length) {W : ℕ} (hW : W ≤ 2^114) (h2 : offN (v0::combs Ts cs) TW15 0 ≤ W) :
    VOk (v0::combs Ts cs) (cf X σ (((c:ℝ)-8100)/135) (c0::cs)) ∧ (v0::combs Ts cs).length = (c0::cs).length ∧
    ∀ z v : ℝ, |z| ≤ 1.15 → |v| ≤ 1 → |Sg (v0::combs Ts cs) (cf X σ (((c:ℝ)-8100)/135) (c0::cs)) z v| ≤ (W:ℝ)/1024/2^104+0.00001 := by
  have hL : (v0::combs Ts cs).length = (c0::cs).length := by simp [h1]
  have N : ∀ k < (v0::combs Ts cs).length, Near ((v0::combs Ts cs).getD k 0) (cf X σ (((c:ℝ)-8100)/135) (c0::cs) k) 1.1165e8 := by
    have mono : ∀ {U : ℕ} {f g : ℝ → ℝ} {e e' : ℝ}, Near U f e → e ≤ e' → (∀ v, g v = f v) → Near U g e' := fun ⟨c,h1,h2⟩ he hg =>
      ⟨c,h1,fun v hv => by rw [hg]; exact (h2 v hv).trans (div_le_div_of_nonneg_right he (by positivity))⟩
    intro k hk
    cases k with
    | zero =>
      refine mono (Runs.val (comb0_near hX hT (hl' c0 (by simp)) (C := 194) (by norm_num) (by norm_num) (hC c0 (by simp)) hs hc) h0) (by norm_num) fun v => ?_
      simp only [cf,if_true,List.getD_cons_zero]; ring
    | succ k =>
      have hk : k < cs.length := by rw [hL] at hk; simpa using hk
      have hm : cs.getD k [] ∈ c0::cs := by rw [List.getD_eq_getElem _ _ hk]; exact List.mem_cons_of_mem _ (List.getElem_mem hk)
      refine mono (Runs.val (comb_near hX hT (hl' _ hm) (C := 194) (by norm_num) (by norm_num) (hC _ hm)) ((combs_all Ts cs).2 h1 k hk)) (by norm_num) fun v => ?_
      simp only [cf,if_neg (Nat.succ_ne_zero _),sub_zero,List.getD_cons_succ]
  rw [offN_eq _ _ _ (by rw [hL,TW_len]; exact hl),zero_add] at h2
  have hterm : ∀ k ∈ range (v0::combs Ts cs).length, nrm ((v0::combs Ts cs).getD k 0)*TW15.getD k 0 ≤ W := fun k hk =>
    (single_le_sum (f := fun k => nrm ((v0::combs Ts cs).getD k 0)*TW15.getD k 0) (fun _ _ => Nat.zero_le _) hk).trans h2
  generalize v0::combs Ts cs = V at *
  generalize cf X σ (((c:ℝ)-8100)/135) (c0::cs) = f at *
  have hV11 : V.length ≤ 11 := hL ▸ hl
  have hterm' : ∀ k < V.length, (nrm (V.getD k 0):ℝ)/2^104 ≤ 1 := fun k hk => by
    have h3 := hterm k (mem_range.mpr hk)
    have h4 := (Nat.mul_le_mul_left (nrm (V.getD k 0)) (TW_ge (show k < 11 by omega))).trans h3
    have h5 : nrm (V.getD k 0) ≤ 2^104 := by
      have := h4.trans hW
      generalize nrm (V.getD k 0) = j at *
      norm_num at this ⊢; omega
    rw [div_le_one (by positivity)]; exact_mod_cast h5
  refine ⟨⟨hV11,fun k hk => ?_⟩,hL,fun z v hz hv => ?_⟩
  · obtain ⟨c,h3,h4⟩ := N k hk
    exact ⟨c,h3,fun v hv => ⟨h4 v hv,(PanPlan.A.Is.le_nrm h3 hv).trans (hterm' k hk)⟩⟩
  · have T : ∀ k < V.length, |cheb k z*f k v| ≤ ((nrm (V.getD k 0)*TW15.getD k 0:ℕ):ℝ)/1024/2^104+112*(1.1165e8/2^104) := fun k hk => by
      obtain ⟨c,h3,h4⟩ := N k hk
      have h5 := h4 v hv; have h6 := PanPlan.A.Is.le_nrm h3 hv
      have h7 : |f k v| ≤ (nrm (V.getD k 0):ℝ)/2^104+1.1165e8/2^104 := by
        have := abs_sub_abs_le_abs_sub (f k v) (c v); linarith
      have h8 := cheb15 hz (show k < 11 by omega)
      have h9 : (TW15.getD k 0:ℝ)/1024 ≤ 112 := by
        have hk : k < 11 := by omega
        unfold TW15; interval_cases k <;> norm_num
      rw [abs_mul]
      refine (mul_le_mul h8 h7 (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_add]; push_cast
      refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h9 (by positivity))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => T k (mem_range.mp hk)).trans ?_)
    rw [sum_add_distrib,← sum_div,← sum_div,← Nat.cast_sum,sum_const,card_range,nsmul_eq_mul]
    refine add_le_add (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)) (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_right (show (V.length:ℝ) ≤ 11 by exact_mod_cast hV11) (by positivity)).trans (by norm_num)
end PanPlan.A
end
end

/- Source module: PanA9 -/
@[expose] public section

/-! Lane A, file 9: the layer of the cells. The layer is proved with the errors `momErr'` of the moments in place of `momErr`; everything else is as
stated in PanStatements. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Has Gd Pd Cd Cel Nd Is Runs N0 one combs comb nrm low TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos blend density)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd}

/-- `Mom` with the errors that the test guarantees -/
def Mom' {m : ℕ} (D : Desc m) (As : List (List ℕ)) : Prop :=
  As.length = m+1 ∧ ∀ i : Fin (m+1), (As.getD i.val []).length = 21 ∧
    ∀ n ≤ 20, Has ((As.getD i.val []).getD n 0) (D.amp i n) (momErr' n)

theorem Near.has {U : ℕ} {f h : ℝ → ℝ} {e r : ℝ} (hU : Near U f e) (he : e/2^104 ≤ r) (hf : ∀ v : ℝ, |v| ≤ 1 → h v = f v) : Has U h r :=
  let ⟨_,h1,h2⟩ := hU; h1.has fun v hv => by rw [hf v hv]; exact (h2 v hv).trans he
theorem fsum {n : ℕ} (f : Fin n → ℝ) : ((List.finRange n).map f).sum = ∑ j, f j := by rw [← List.ofFn_eq_map,List.sum_ofFn]
theorem f2_get {α β : Type} {R : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ R l k) (a : α) {i : ℕ} (hi : i < k.length) : R (l.getD i a) k[i] := by
  have hl : i < l.length := h.length_eq ▸ hi
  rw [List.getD_eq_getElem _ _ hl]; exact h.get hl hi

/-! ### The family -/
/-- facts about one cell at one phase -/
structure Geo (D : Desc m) (i : Fin (m+1)) (x : ℝ) : Prop where
  x₀ : |cutPos x (D.cuts i.castSucc)| ≤ 50
  x₁ : |cutPos x (D.cuts i.succ)| ≤ 50
  lo : 3.48 ≤ cutPos x (D.cuts i.succ)-cutPos x (D.cuts i.castSucc)
  hi : cutPos x (D.cuts i.succ)-cutPos x (D.cuts i.castSucc) ≤ 12.2
  signal : ∀ z : ℝ, |z| ≤ 1 → |Wits.Gaussian.V14.Outer.trial (D.cells i) x z| ≤ 48.4
theorem geo (hD : D.Good) (i : Fin (m+1)) {x : ℝ} (hx : |x| ≤ 1.05) : Geo D i x := by
  obtain ⟨n,E,B,h⟩ := hD.ok x hx
  have h := h i
  rw [hD.phase,hD.cuts,hD.cells] at h
  refine ⟨h.facts.x₀,h.facts.x₁,h.facts.length,h.length,fun z hz => ?_⟩
  have h1 := h.facts.signal z hz; have h2 := h.shift
  have := abs_sub_abs_le_abs_sub (Wits.Gaussian.V14.Outer.trial (D.cells i) x z) (D.fam x).shift
  linarith
theorem cut50 (hD : D.Good) (i : Fin (m+2)) {x : ℝ} (hx : |x| ≤ 1.05) : |cutPos x (D.cuts i)| ≤ 50 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (geo hD (Fin.last m) hx).x₁
  · exact (geo hD j hx).x₀
theorem le105 {x : ℝ} (h : |x| ≤ 1) : |x| ≤ 1.05 := h.trans (by norm_num)
theorem cutC (hD : D.Good) (i : Fin (m+2)) : ∀ c ∈ D.cuts i, |ordinate c| ≤ 100 := cut_coef fun _ hx => cut50 hD i (le105 hx)
theorem cellC (hD : D.Good) (i : Fin (m+1)) : ∀ l ∈ D.cells i, ∀ c ∈ l, |ordinate c| ≤ 194 := cell_coef fun _ hx z hz => (geo hD i (le105 hx)).signal z hz

/-! ### The common part of both tests -/
/-- an affine function from its two integers -/
theorem aff {U : ℕ} {a h : ℤ} (hU : (U:ℤ) = N0+a+h*2^256) {y t : ℝ} (ha : |(a:ℝ)/2^104-y| ≤ 1/2^104) (hh : |(h:ℝ)/2^104-t| ≤ 1/2^104) (hy : |y| ≤ 4) (ht : |t| ≤ 4) :
    ∃ c, Is U 1 c ∧ ∀ v : ℝ, |v| ≤ 1 → |y+t*v-c v| ≤ 2/2^104 := by
  have big : ∀ {a : ℤ} {y : ℝ}, |(a:ℝ)/2^104-y| ≤ 1/2^104 → |y| ≤ 4 → |a| < 2^124 := fun {a y} h hy => by
    have h4 : |(a:ℝ)/2^104| < 2^20 := by
      have := abs_sub_abs_le_abs_sub ((a:ℝ)/2^104) y; linarith [show (1:ℝ)/2^104 ≤ 1 by norm_num,show (5:ℝ) < 2^20 by norm_num]
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_lt_iff₀ (by positivity),← pow_add] at h4; exact_mod_cast h4
  refine ⟨_,affine_is hU (big ha hy) (big hh ht),fun v hv => ?_⟩
  rw [show y+t*v-((a:ℝ)/2^104+(h:ℝ)/2^104*v) = -(((a:ℝ)/2^104-y)+((h:ℝ)/2^104-t)*v) by ring,abs_neg]
  have l : |((h:ℝ)/2^104-t)*v| ≤ 1/2^104 := by rw [abs_mul]; exact (mul_le_mul hh hv (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  exact (abs_add_le _ _).trans ((add_le_add ha l).trans (le_of_eq (by ring)))
theorem par (hD : D.Good) : |D.x₀| ≤ 2 ∧ |D.h| ≤ 2 := by
  constructor
  · have := hD.range 0 (by simp); unfold Desc.X at this; rw [mul_zero,add_zero] at this; linarith
  · rw [abs_of_pos hD.half.1]; linarith [hD.half.2]
theorem ct_x (hD : D.Good) (hF : Fits D g p) : CT D.X p.x 1 2 := by
  obtain ⟨a,h,h1,h2,h3⟩ := hF.x
  exact aff h1 h2 h3 (by linarith [(par hD).1]) (by linarith [(par hD).2])

theorem shift_run (hD : D.Good) (hF : Fits D g p) : Runs (fun _ z k => Pan.mc z p.pin p.x1 k) fun Y => Near Y (fun v => (D.F v).shift) 30 := by
  obtain ⟨s0,s1,s2⟩ := hD.scale
  have he0 : (0:ℝ) ≤ D.e := Nat.cast_nonneg _
  have he1 : (D.e:ℝ) ≤ 1 := by exact_mod_cast s2
  have pn := hF.pin
  obtain ⟨a,h,h1,h2,h3⟩ := hF.x
  obtain ⟨c,hc,hc'⟩ := aff (U := p.x1) (a := a+D.e*2^104) (h := h) (y := D.x₀+D.e) (t := D.h) (by rw [hF.x1]; push_cast; rw [h1]; ring)
    (by rwa [show ((a+D.e*2^104:ℤ):ℝ)/2^104-(D.x₀+D.e) = (a:ℝ)/2^104-D.x₀ by push_cast; field_simp; (try ring)]) h3
    (by have := (abs_le.mp (par hD).1); rw [abs_le]; constructor <;> linarith [this.1,this.2]) (by linarith [(par hD).2])
  have pb : (p.pin:ℝ)/2^104 ≤ 1.66 := by linarith [(abs_le.mp pn).2,show (1:ℝ)/2^104 ≤ 0.01 by norm_num]
  have pq : p.pin ≤ 2^130 := by
    have : (p.pin:ℝ)/2^104 ≤ 2^26 := pb.trans (by norm_num)
    rw [div_le_iff₀ (by positivity),← pow_add] at this; exact_mod_cast this
  refine (Pan.mc_is hc (by norm_num) pq).imp fun Y ⟨w,h4,h5⟩ => ⟨w,h4.mono (by norm_num),fun v hv => ?_⟩
  have k1 := h5 v hv; have k2 := hc' v hv
  have k3 := hD.range v hv
  have e : (D.F v).shift = D.s*(D.e+D.X v) := hD.shift _
  show |(D.F v).shift-w v| ≤ _
  rw [e0_eq] at k1
  generalize (p.pin:ℝ)/2^104 = q at *
  have q0 : 0 ≤ q+1/2^104 := by linarith [(abs_le.mp pn).1]
  have X : D.X v = D.x₀+D.h*v := rfl
  rw [e,show D.s*(D.e+D.X v)-w v = -((q-D.s)*(D.e+D.X v))+q*(D.x₀+D.e+D.h*v-c v)-(w v-c v*q) by rw [X]; ring]
  have k4 : |D.e+D.X v| ≤ 2.05 := by have := abs_le.mp k3; rw [abs_le]; constructor <;> linarith [this.1,this.2]
  have qa : |q| ≤ 1.66 := by rw [abs_le]; constructor <;> linarith [show (1:ℝ)/2^104 ≤ 0.01 by norm_num]
  have l1 : |-((q-D.s)*(D.e+D.X v))| ≤ 1/2^104*2.05 := by rw [abs_neg,abs_mul]; exact mul_le_mul pn k4 (abs_nonneg _) (by positivity)
  have l2 : |q*(D.x₀+D.e+D.h*v-c v)| ≤ 1.66*(2/2^104) := by rw [abs_mul]; exact mul_le_mul qa k2 (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add l1 l2)) k1).trans (by norm_num))

/-- the numbers of the common part, with what they are; `P` is what is left of the test -/
structure Data (D : Desc m) (g : Gd) (p : Pd) (shift : ℕ) (Ts : List ℕ) : Prop where
  goT : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.chebs z p.x k = k Ts
  goS : ∀ {β : Type} (z : β) (k : ℕ → β), Pan.mc z p.pin p.x1 k = k shift
  ts : TsOk D.X Ts
  sh : Near shift (fun v => (D.F v).shift) 30
  len : (combs Ts p.cuts).length = m+2
  ders : 1 ≤ (Pan.ders p.x Ts.tail one N0 []).getD 18 0
  gate : p.cd.length = p.cells.length ∧ ∀ i < p.cells.length, ∀ d0, ∀ As : List (List ℕ), Pan.gate p As = true →
    As.length = p.cells.length ∧ GateAt Ts shift (p.cells.getD i []) (p.cd.getD i d0) (As.getD i []) (i = 0 ∨ i+1 = p.cells.length)
theorem gate_eq (p : Pd) (As : List (List ℕ)) : Pan.gate p As = Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift =>
    Pan.fL false (combs Ts p.cuts) fun ps => Pan.gd (Pan.sameLen ps p.cuts) false
      (Pan.gd (Nat.ble 1 (nthL (Pan.ders p.x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) one N0 []) 18)) false (Pan.gateC Ts shift p.cells p.cd As true)) := by
  cases p; rfl
theorem tail_eq (Ts : List ℕ) : (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts : List ℕ) = Ts.tail := by cases Ts <;> rfl
theorem data (hD : D.Good) (hF : Fits D g p) {As : List (List ℕ)} (h : Pan.gate p As = true) : ∃ shift Ts, Data D g p shift Ts := by
  have h0 := h
  rw [gate_eq] at h
  obtain ⟨Ts,h1,h2,h⟩ := (chebs_is hD.range (ct_x hD hF)).hit h Bool.false_ne_true
  obtain ⟨shift,h3,h4,h⟩ := (shift_run hD hF).hit h Bool.false_ne_true
  rw [fL_eq] at h
  obtain ⟨h5,h⟩ := gdT h
  obtain ⟨h6,h⟩ := gdT h
  have h6 := Nat.le_of_ble_eq_true h6
  rw [nthL_eq,tail_eq] at h6
  refine ⟨shift,Ts,h1 _,h3 _,h2,h4,?_,h6,(gateC_ok Ts shift ⟨0,0,0⟩ _ _ _ _ h).1,fun i hi d0 As h => ?_⟩
  · rw [sameLen_eq h5,hF.cuts,List.length_ofFn]
  · rw [gate_eq,h1] at h
    beta_reduce at h
    rw [h3] at h
    beta_reduce at h
    rw [fL_eq] at h
    obtain ⟨-,k2,k3⟩ := gateC_ok Ts shift d0 _ _ _ _ (gdT (gdT h).2).2
    exact ⟨k2,(k3 i hi).imp fun h => h.imp And.right id⟩
end PanPlan.A
end
end
