/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.DE
public import WitsBenchmark.PL3






public import Mathlib.Data.List.GetD

public import WitsBenchmark.RD










public import WitsBenchmark.PanStatements
public import WitsBenchmark.PanAssembly

/- Source module: DF -/
@[expose] public section

/-! Lane D, part F: Horner's rule, the exponential, forces and prices, the tests of the norm. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 X1 K25 K125 KC25 CF K5 KC5 CV CP Nd)

theorem PN.has {U : ℕ} (h : PN U) : Has U (fun v => val U v) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp,fun v _ => by show |val U v-_| ≤ 0; rw [hp.valD]; simp⟩
theorem _root_.Pan.Has.at {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : At U f r := has_val h
theorem At.mono {U : ℕ} {f : ℝ → ℝ} {r r' : ℝ} (h : At U f r) (hr : r ≤ r') : At U f r' := ⟨h.1,fun v hv => (h.2 v hv).trans hr⟩

theorem ep_w : ep 102 136 ≤ 1/2^65 := by unfold ep; norm_num
theorem ep_v : ep 104 136 ≤ 1/2^67 := by unfold ep; norm_num
theorem ep_n : ep 104 120 ≤ 1/2^83 := by unfold ep; norm_num
theorem ep_pos (s t : ℕ) : 0 ≤ ep s t := by unfold ep; positivity

/-! ### The exponential in `bell` -/
noncomputable def expV : List ℝ := [1/10321920,1/645120,1/46080,1/3840,1/384,1/48,1/8,1/2,1]
theorem expH_ok : List.Forall₂ (Pan.EC (1/2^104)) Pan.expH expV := by
  have H : ∀ (c n : ℕ) , 0 < n → c + N0*N0 = B4 + (2^104/n)*2^104 → Pan.EC (1/2^104) c (1/(n:ℝ)) := by
    intro c n hn h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨2^104/n, h, Nat.div_le_self _ _, ?_, ?_⟩
    · have := fl_err (k:=2^104/n) (a:=2^104) (b:=n) (A:=2^104) (B:=n) (by norm_num) rfl rfl hn
      generalize ((2^104/n : ℕ):ℝ) = d at *
      rw [show 1/(n:ℝ)-d/2^104 = -((d-2^104/n)/2^104) by field_simp; (try ring),abs_neg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
      exact div_le_div_of_nonneg_right this (by positivity)
    · rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr hn'
  unfold Pan.expH expV
  refine .cons (by simpa using H _ 10321920 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 645120 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 46080 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 3840 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 384 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 48 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 8 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 2 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 1 (by norm_num) (by decide +kernel)) .nil))))))))
theorem exp9_ok : Has Pan.exp9 (fun _ => 1/185794560) (1/2^104) := by
  refine ⟨C (2^104/185794560), ⟨fun k hk => ?_, fun k => ?_, fun k => ?_, ?_⟩, fun v _ => ?_⟩
  · rw [coeff_C, if_neg (by omega)]
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [pkz, eval_C]; exact_mod_cast (show Pan.exp9 = 2^104/185794560 + N0 by decide +kernel)
  · rw [aeval_C, algebraMap_int_eq, eq_intCast]
    norm_num [abs_le]
theorem hr_half {a : ℝ} (ha : |a| ≤ 0.08) : |Real.exp (-(a/2)) - Pan.hr a expV (1/185794560)| ≤ 1/2^67 := by
  have h := Real.exp_bound (x := -(a/2)) (n := 10) (by rw [abs_neg,abs_div,abs_two]; linarith) (by norm_num)
  have e : Pan.hr a expV (1/185794560) = ∑ m ∈ range 10, (-(a/2))^m / (Nat.factorial m) := by
    simp [Pan.hr, expV, sum_range_succ, Nat.factorial]; ring
  rw [e]; refine h.trans ?_
  have h2 : |(-(a/2))|^10 ≤ (0.04)^10 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg,abs_div,abs_two]; linarith) 10
  calc _ ≤ (0.04:ℝ)^10 * ((Nat.succ 10:ℕ) / ((Nat.factorial 10 : ℕ) * (10:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
/-- `exp (-s²/2)` -/
theorem bexp_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.28) (k : ℕ → Bool) :
    (Pan.mr false s s fun a => Pan.hexp false a Pan.expH Pan.exp9 k) = false ∨
    ∃ e, (Pan.mr false s s fun a => Pan.hexp false a Pan.expH Pan.exp9 k) = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66) := by
  have u := ep_n
  have u0 := ep_pos 104 120
  have h₁ : Pan.Step false (Pan.mr false s s) fun Y => Has Y (fun v => val s v*val s v) (0.28*0+0.28*0+0*0+ep 104 120) := fun k => Pan.mr_ok hs.has hs.has hs' hs'
  refine h₁.bind (Q:=fun b => b = false ∨ ∃ e, b = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66)) (Or.inl rfl) fun a ha => ?_
  have hq : ∀ v : ℝ, |v| ≤ 1 → |val s v*val s v| ≤ 0.08 := fun v hv => by
    rw [abs_mul]; exact (mul_le_mul (hs' v hv) (hs' v hv) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine Pan.hexp_ok false (Q:=fun b => b = false ∨ ∃ e, b = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66)) (Or.inl rfl) (ρ:=1/2^79) (δ:=1/2^104)
    (ha.mono (by linarith : _ ≤ (1:ℝ)/2^83)) (by positivity) (by norm_num) (fun v hv => (hq v hv).trans (by norm_num)) (by norm_num at u ⊢; linarith) (by positivity) expH_ok
    (exp9_ok.mono (by norm_num)) (fun v _ => by rw [abs_of_nonneg] <;> norm_num) fun Y hY _ => ?_
  obtain ⟨a₁,a₂⟩ := hY.at
  refine Or.inr ⟨Y,rfl,a₁,fun v hv => ?_⟩
  have h3 := hr_half (hq v hv)
  have h4 := a₂ v hv
  show |val Y v-Real.exp (-(val s v^2/2))| ≤ _
  rw [show val s v^2/2 = val s v*val s v/2 by ring]
  rw [abs_sub_comm] at h3
  refine (abs_sub_le _ _ _).trans ((add_le_add h4 h3).trans (by norm_num))

/-! ### Horner's rule -/
theorem horn_step {s h p : ℕ} (hs : PN s) (hh : PN h) (hp : PN p) (k : ℕ → Bool) :
    red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft p 102)) (Nat.mul N0 (Nat.add h s))) k = false ∨
    ∃ U, red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft p 102)) (Nat.mul N0 (Nat.add h s))) k = k U ∧
      At U (fun v => val h v*(4*val s v)+val p v) (1/2^65) := by
  rw [show Nat.shiftLeft p 102 = p*2^102 from Nat.shiftLeft_eq _ _]
  have e₁ : ((Pan.CH:ℕ):ℤ) = N0*N0+Pan.B2w-N0*2^102 := by decide +kernel
  rcases red_mul Pan.rc2w false k ((((Lin.of hh).mul (Lin.of hs)).add ((Lin.of hp).smul (2^102)).up).mono (by norm_num))
    (a:=h*s+Pan.CH+p*2^102) (b:=N0*(h+s)) (by rw [Nat.cast_add,Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  refine le_of_eq_of_le (congrArg abs ?_) ((h₀ v hv).trans ep_w)
  push_cast; field_simp; (try ring)
theorem horn_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) {p : ℕ → ℕ} : ∀ (N : ℕ) (h : ℕ) (k : ℕ → Bool), N ≤ 20 →
    (∀ i < N, PN (p i)) → PN h → Pan.horn s (desc 0 N p) h k = false ∨ ∃ U, Pan.horn s (desc 0 N p) h k = k U ∧
      At U (fun v => val h v*(4*val s v)^N+∑ i ∈ range N, val (p i) v*(4*val s v)^i) (N*(6/2^65))
  | 0, h, k, _, _, hh => Or.inr ⟨h,rfl,hh,fun v _ => by simp⟩
  | N+1, h, k, hN, hp, hh => by
    have E : ∀ (a : ℕ) (l : List ℕ), Pan.horn s (a::l) h k = red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft a 102))
      (Nat.mul N0 (Nat.add h s))) fun h => Pan.horn s l h k := fun _ _ => rfl
    rw [desc_succ,zero_add,E]
    rcases horn_step hs hh (hp N (Nat.lt_succ_self N)) (fun h => Pan.horn s (desc 0 N p) h k) with h₁ | ⟨U,h₁,hU,hU'⟩
    · exact Or.inl h₁
    rcases horn_ok hs hs' N U k (by omega) (fun i hi => hp i (by omega)) hU with h₂ | ⟨W,h₂,hW,hW'⟩
    · exact Or.inl (h₁.trans h₂)
    refine Or.inr ⟨W,h₁.trans h₂,hW,fun v hv => ?_⟩
    have a₁ := hW' v hv
    have a₂ := hU' v hv
    have a₃ : |(4*val s v)^N| ≤ 6 := by
      rw [abs_pow]
      have : |4*val s v| ≤ 1.0808 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [hs' v hv]
      refine (pow_le_pow_left₀ (abs_nonneg _) this N).trans ((pow_le_pow_right₀ (by norm_num) (show N ≤ 20 by omega)).trans (by norm_num))
    have e : val W v-(val h v*(4*val s v)^(N+1)+∑ i ∈ range (N+1), val (p i) v*(4*val s v)^i) =
        (val W v-(val U v*(4*val s v)^N+∑ i ∈ range N, val (p i) v*(4*val s v)^i))+(val U v-(val h v*(4*val s v)+val (p N) v))*(4*val s v)^N := by
      rw [sum_range_succ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a₁ (b:=_) (d:=1/2^65*6) ?_).trans (le_of_eq ?_))
    · rw [abs_mul]; exact mul_le_mul a₂ a₃ (abs_nonneg _) (by positivity)
    · push_cast; ring

/-- the row polynomial with its density -/
noncomputable def rowV (p : ℕ → ℕ) (s : ℕ) (v : ℝ) : ℝ := Real.exp (-(val s v^2/2))*∑ i ∈ range 20, val (p i) v*(4*val s v)^i
/-- the size of the polynomial, for a good error of the product -/
theorem bell_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) {p : ℕ → ℕ} (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → ℕ → Bool) :
    Pan.bell (desc 0 20 p) s k = false ∨ ∃ h e, Pan.bell (desc 0 20 p) s k = k h e ∧ PN h ∧ PN e ∧ ∀ v : ℝ, |v| ≤ 1 → |val h v*val e v-rowV p s v| ≤ 1/2^51+1/2^57 := by
  unfold Pan.bell
  rcases bexp_ok hs (fun v hv => (hs' v hv).trans (by norm_num)) (fun e => Pan.horn s (desc 0 20 p) N0 fun h => k h e) with h₁ | ⟨e,h₁,he,he'⟩
  · exact Or.inl h₁
  rcases horn_ok hs hs' 20 N0 (fun h => k h e) le_rfl hp pn_N0 with h₂ | ⟨h,h₂,hh,hh'⟩
  · exact Or.inl (h₁.trans h₂)
  refine Or.inr ⟨h,e,h₁.trans h₂,hh,he,fun v hv => ?_⟩
  have a₁ := he' v hv
  have a₂ := hh' v hv
  (try dsimp only at a₁ a₂)
  rw [val_N0,zero_mul,zero_add] at a₂
  have hH := hB v hv
  unfold rowV
  set S := ∑ i ∈ range 20, val (p i) v*(4*val s v)^i
  set E := Real.exp (-(val s v^2/2))
  have hE : |E| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (val s v)])
  have e₁ : val h v*val e v-E*S = val h v*(val e v-E)+E*(val h v-S) := by ring
  have hh1 : |val h v| ≤ 2^15+1 := by
    have := abs_sub_abs_le_abs_sub (val h v) S
    have := a₂.trans (show ((20:ℕ):ℝ)*(6/2^65) ≤ 1 by norm_num)
    linarith
  rw [e₁]
  refine (abs_add_le _ _).trans ((add_le_add (b:=(2^15+1)*(1/2^66)) (d:=1*(((20:ℕ):ℝ)*(6/2^65))) ?_ ?_).trans (by norm_num))
  · rw [abs_mul]; exact mul_le_mul hh1 a₁ (abs_nonneg _) (by norm_num)
  · rw [abs_mul]; exact mul_le_mul hE a₂ (abs_nonneg _) (by norm_num)
end PanD
end

/- Source module: DG -/
@[expose] public section

/-! Lane D, part G: force and price at one point, the tests of the norm. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 X1 K25 K125 KC25 CF K5 KC5 CV CP Nd norm1)

/-- a point: signal minus centre `s`, shift, input over 5 -/
structure Pt (shift s X : ℕ) : Prop where
  pm : PN shift
  ps : PN s
  px : PN X
  sv : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702
  mv : ∀ v : ℝ, |v| ≤ 1 → |val shift v| ≤ 2^7
  Xv : ∀ v : ℝ, |v| ≤ 1 → |val X v| ≤ 2^7
variable {shift s X c : ℕ} {p : ℕ → ℕ}
theorem forceT_ok (h : Pt shift s X) (hc : c ≤ 2^14) (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → Bool) :
    Pan.forceT (desc 0 20 p) shift c s X k = false ∨ ∃ F, Pan.forceT (desc 0 20 p) shift c s X k = k F ∧
      At F (fun v => rowV p s v+((val s v+val shift v-5*val X v)/25+c/3375-12/5)) (1/2^50) := by
  unfold Pan.forceT
  rcases bell_ok h.ps h.sv hp hB _ with h₁ | ⟨a,e,h₁,ha,he,hv'⟩
  · exact Or.inl h₁
  rw [h₁]
  have e₁ : ((CF:ℕ):ℤ) = N0*N0+Pan.B4w+3*N0*K25-(60*2^208/25:ℕ) := by decide +kernel
  have e₂ : (K125:ℤ) = 5*K25 := by decide +kernel
  have k₁ : (K25:ℤ) ≤ 2^100 := by decide +kernel
  have k₂ : (KC25:ℤ) ≤ 2^197 := by decide +kernel
  have hcz : (c:ℤ) ≤ 2^14 := by exact_mod_cast hc
  have hq : |(KC25*c:ℤ)-(60*2^208/25:ℕ)| ≤ 2^212 := by
    have t₁ : (KC25*c:ℤ) ≤ 2^197*2^14 := mul_le_mul k₂ hcz (Int.natCast_nonneg _) (by norm_num)
    have t₂ : (0:ℤ) ≤ KC25*c := by positivity
    have t₃ : ((60*2^208/25:ℕ):ℤ) ≤ 2^211 := by decide +kernel
    have t₄ : (0:ℤ) ≤ ((60*2^208/25:ℕ):ℤ) := Int.natCast_nonneg _
    generalize ((60*2^208/25:ℕ):ℤ) = Q at *
    rw [abs_le]
    constructor
    · have : (2:ℤ)^211 ≤ 2^212 := by norm_num
      linarith
    · refine (sub_le_self _ t₄).trans (t₁.trans (by norm_num))
  have l := ((Lin.of ha).mul (Lin.of he)).add ((((((Lin.of h.ps).add (Lin.of h.pm)).smul K25).add ((Lin.of h.px).smul (-(5*K25)))).add (Lin.const ((KC25*c:ℤ)-(60*2^208/25:ℕ)) (D:=24) (by norm_num))).up)
  have hK : (0:ℤ) ≤ K25 := Int.natCast_nonneg _
  rcases red_mul Pan.rc4w false k (l.mono (by
      rw [abs_neg,abs_of_nonneg hK,abs_of_nonneg (mul_nonneg (by norm_num) hK)]
      have := mul_le_mul_of_nonneg_right k₁ (show (0:ℤ) ≤ 2^124 by norm_num)
      have e : (24:ℤ)*(2^124*2^124)+(K25*(2^124+2^124)+5*K25*2^124+|(KC25*c:ℤ)-(60*2^208/25:ℕ)|) ≤ 24*(2^124*2^124)+7*(2^100*2^124)+2^212 := by linarith
      exact e.trans (by norm_num)))
    (a:=a*e+(s+shift)*K25+(KC25*c+CF)) (b:=N0*(a+e)+X*K125) (by
      rw [Nat.cast_add,Nat.cast_add (KC25*c),e₁,Nat.cast_add (N0*(a+e)),Nat.cast_mul X,e₂]; push_cast; ring) with h₂ | ⟨F,h₂,hF,hF'⟩
  · exact Or.inl h₂
  refine Or.inr ⟨F,h₂,hF,fun v hv => ?_⟩
  have g₁ := (hF' v hv).trans ep_v
  have g₂ := hv' v hv
  have c₁ : |(K25:ℝ)-2^104/25| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K25) (a:=2^104) (b:=25) (by decide +kernel) (by norm_num)
  have c₂ : |(KC25:ℝ)-2^208/3375| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=KC25) (a:=2^208) (b:=3375) (by decide +kernel) (by norm_num)
  have c₃ : |((60*2^208/25:ℕ):ℝ)-60*2^208/25| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=60*2^208/25) (a:=60*2^208) (b:=25) rfl (by norm_num)
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  (try dsimp only at g₁ ⊢)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat] at g₁
  have s₁ := h.sv v hv
  have s₂ := h.mv v hv
  have s₃ := h.Xv v hv
  generalize val s v = S at *
  generalize val shift v = M at *
  generalize val X v = Y at *
  generalize ((60*2^208/25:ℕ):ℝ) = Q at *
  generalize (KC25:ℝ) = k25 at *
  generalize (K25:ℝ) = q25 at *
  generalize rowV p s v = R at *
  have e : val F v-(R+((S+M-5*Y)/25+c/3375-12/5)) =
      (val F v-(2^104*val a v*(2^104*val e v)+(q25*(2^104*S+2^104*M)+-(5*q25)*(2^104*Y)+(k25*c-Q)))/2^(104+104))+(val a v*val e v-R)
      +((q25-2^104/25)*(S+M-5*Y)/2^104+((k25-2^208/3375)*c-(Q-60*2^208/25))/2^208) := by field_simp; (try ring)
  rw [e]
  have t₁ : |(q25-2^104/25)*(S+M-5*Y)/2^104| ≤ 1*2^10/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul c₁ ?_ (abs_nonneg _) (by norm_num)) (by positivity)
    rw [abs_le] at s₁ s₂ s₃ ⊢
    norm_num at s₁ s₂ s₃ ⊢
    constructor <;> linarith [s₁.1,s₁.2,s₂.1,s₂.2,s₃.1,s₃.2]
  have t₂ : |((k25-2^208/3375)*c-(Q-60*2^208/25))/2^208| ≤ (1*2^14+1)/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ c₃)) (by positivity)
    rw [abs_mul,abs_of_nonneg hc0]; exact mul_le_mul c₂ hcr hc0 (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₁ g₂)) ((abs_add_le _ _).trans (add_le_add t₁ t₂))).trans ?_)
  norm_num
theorem lin_N0 : Lin 24 (N0:ℤ) (2^124) (fun v => ∑ i ∈ range 24, 2^124*v^i) := by
  refine ⟨∑ i ∈ range 24, C (2^124)*X^i,fun k hk => ?_,fun k => ?_,?_,fun v => ?_⟩
  · rw [finsetSum_coeff]; exact sum_eq_zero fun i hi => by rw [coeff_C_mul,coeff_X_pow,if_neg (by rw [mem_range] at hi; omega),mul_zero]
  · rw [finsetSum_coeff]; simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,sum_ite_eq]; split_ifs <;> norm_num
  · rw [N0_sum]; simp only [pkz,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  · simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X]; simp
/-- the linear part of the price -/
theorem priceV_ok (h : Pt shift s X) (hc : c ≤ 2^14) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add s shift) K5) (Nat.add (Nat.mul KC5 c) CV)) (Nat.shiftLeft X 104)) k = false ∨
    ∃ V, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add s shift) K5) (Nat.add (Nat.mul KC5 c) CV)) (Nat.shiftLeft X 104)) k = k V ∧
      At V (fun v => (val s v+val shift v)/5+c/675-12-val X v) (1/2^74) := by
  rw [show Nat.shiftLeft X 104 = X*2^104 from Nat.shiftLeft_eq _ _]
  have e₁ : ((CV:ℕ):ℤ) = B4+3*N0*K5-(60*2^208/5:ℕ) := by decide +kernel
  have e₂ : (2^104:ℤ) = 5*K5+1 := by decide +kernel
  have k₁ : (K5:ℤ) ≤ 2^102 := by decide +kernel
  have k₂ : (KC5:ℤ) ≤ 2^199 := by decide +kernel
  have hcz : (c:ℤ) ≤ 2^14 := by exact_mod_cast hc
  have hK : (0:ℤ) ≤ K5 := Int.natCast_nonneg _
  have hq : |(KC5*c:ℤ)-(60*2^208/5:ℕ)| ≤ 2^214 := by
    have t₁ : (KC5*c:ℤ) ≤ 2^199*2^14 := mul_le_mul k₂ hcz (Int.natCast_nonneg _) (by norm_num)
    have t₂ : (0:ℤ) ≤ KC5*c := by positivity
    have t₃ : ((60*2^208/5:ℕ):ℤ) ≤ 2^213 := by decide +kernel
    have t₄ : (0:ℤ) ≤ ((60*2^208/5:ℕ):ℤ) := Int.natCast_nonneg _
    generalize ((60*2^208/5:ℕ):ℤ) = Q at *
    rw [abs_le]
    constructor
    · have : (2:ℤ)^213 ≤ 2^214 := by norm_num
      linarith
    · refine (sub_le_self _ t₄).trans (t₁.trans (by norm_num))
  have l := (((((Lin.of h.ps).add (Lin.of h.pm)).smul K5).add ((Lin.of h.px).smul (-2^104))).add (lin_N0.smul (-1))).add (Lin.const ((KC5*c:ℤ)-(60*2^208/5:ℕ)) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_neg,abs_neg,abs_one,abs_of_nonneg hK,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2^104)]
      have := mul_le_mul_of_nonneg_right k₁ (show (0:ℤ) ≤ 2^124 by norm_num)
      have e : (K5*(2^124+2^124)+2^104*2^124+1*2^124+|(KC5*c:ℤ)-(60*2^208/5:ℕ)|:ℤ) ≤ 2*(2^102*2^124)+2^104*2^124+1*2^124+2^214 := by linarith
      exact e.trans (by norm_num)))
    (a:=(s+shift)*K5+(KC5*c+CV)) (b:=X*2^104) (by
      rw [Nat.cast_add,Nat.cast_add (KC5*c),e₁]; push_cast; linear_combination (-(N0:ℤ))*e₂) with h₂ | ⟨F,h₂,hF,hF'⟩
  · exact Or.inl h₂
  refine Or.inr ⟨F,h₂,hF,fun v hv => ?_⟩
  have g₁ := hF' v hv
  have c₁ : |(K5:ℝ)-2^104/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K5) (a:=2^104) (b:=5) (by decide +kernel) (by norm_num)
  have c₂ : |(KC5:ℝ)-2^208/675| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=KC5) (a:=2^208) (b:=675) (by decide +kernel) (by norm_num)
  have c₃ : |((60*2^208/5:ℕ):ℝ)-60*2^208/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=60*2^208/5) (a:=60*2^208) (b:=5) rfl (by norm_num)
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have hN : |∑ i ∈ range 24, (2:ℝ)^124*v^i| ≤ 2^129 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^124) fun k _ => ?_).trans (by rw [sum_const,card_range]; norm_num))
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^124)]
    exact (mul_le_mul_of_nonneg_left (ev_bound hv k) (by positivity)).trans_eq (mul_one _)
  (try dsimp only at g₁ ⊢)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_neg,Int.cast_pow,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat,Int.cast_one] at g₁
  have s₁ := h.sv v hv
  have s₂ := h.mv v hv
  generalize val s v = S at *
  generalize val shift v = M at *
  generalize val X v = Y at *
  generalize ((60*2^208/5:ℕ):ℝ) = Q at *
  generalize (KC5:ℝ) = k25 at *
  generalize (K5:ℝ) = q25 at *
  generalize ∑ i ∈ range 24, (2:ℝ)^124*v^i = W at *
  have e : val F v-((S+M)/5+c/675-12-Y) =
      (val F v-(q25*(2^104*S+2^104*M)+-2^104*(2^104*Y)+-1*W+(k25*c-Q))/2^(104+104))
      +((q25-2^104/5)*(S+M)/2^104+(((k25-2^208/675)*c-(Q-60*2^208/5))/2^208-W/2^208)) := by field_simp; (try ring)
  rw [e]
  have t₁ : |(q25-2^104/5)*(S+M)/2^104| ≤ 1*2^10/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul c₁ ?_ (abs_nonneg _) (by norm_num)) (by positivity)
    rw [abs_le] at s₁ s₂ ⊢
    norm_num at s₁ s₂ ⊢
    constructor <;> linarith [s₁.1,s₁.2,s₂.1,s₂.2]
  have t₂ : |((k25-2^208/675)*c-(Q-60*2^208/5))/2^208| ≤ (1*2^14+1)/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ c₃)) (by positivity)
    rw [abs_mul,abs_of_nonneg hc0]; exact mul_le_mul c₂ hcr hc0 (by norm_num)
  have t₃ : |W/2^208| ≤ 2^129/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]; exact div_le_div_of_nonneg_right hN (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add g₁ ((abs_add_le _ _).trans (add_le_add t₁ ((abs_sub _ _).trans (add_le_add t₂ t₃))))).trans ?_)
  norm_num
theorem priceT_ok (h : Pt shift s X) (hc : c ≤ 2^14) (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → Bool) :
    Pan.priceT (desc 0 20 p) shift c s X k = false ∨ ∃ F, Pan.priceT (desc 0 20 p) shift c s X k = k F ∧
      At F (fun v => rowV p s v+((val s v+val shift v)/5+c/675-12-val X v)^2) (1/2^50) := by
  unfold Pan.priceT
  rcases bell_ok h.ps h.sv hp hB _ with h₁ | ⟨a,e,h₁,ha,he,hv'⟩
  · exact Or.inl h₁
  rw [h₁]
  rcases priceV_ok h hc (fun v => red Pan.T4w M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul a e) (Nat.mul v v)) CP) (Nat.mul N0 (Nat.add (Nat.add a e) (Nat.shiftLeft v 1)))) k) with h₂ | ⟨V,h₂,hV,hV'⟩
  · exact Or.inl h₂
  rw [h₂,show Nat.shiftLeft V 1 = V*2 from Nat.shiftLeft_eq _ _]
  have e₁ : ((CP:ℕ):ℤ) = 2*(N0*N0)+Pan.B4w := by decide +kernel
  rcases red_mul Pan.rc4w false k ((((Lin.of ha).mul (Lin.of he)).add ((Lin.of hV).mul (Lin.of hV))).mono (by norm_num))
    (a:=a*e+V*V+CP) (b:=N0*(a+e+V*2)) (by rw [Nat.cast_add,e₁]; push_cast; ring) with h₃ | ⟨F,h₃,hF,hF'⟩
  · exact Or.inl h₃
  refine Or.inr ⟨F,h₃,hF,fun v hv => ?_⟩
  have g₁ := (hF' v hv).trans ep_v
  have g₂ := hv' v hv
  have g₃ := hV' v hv
  (try dsimp only at g₁ g₃ ⊢)
  set w := (val s v+val shift v)/5+c/675-12-val X v with hw
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have hw' : |w| ≤ 2^9 := by
    have s₁ := h.sv v hv
    have s₂ := h.mv v hv
    have s₃ := h.Xv v hv
    rw [hw]
    rw [abs_le] at s₁ s₂ s₃ ⊢
    have hcr' : (c:ℝ) ≤ 16384 := hcr.trans_eq (by norm_num)
    norm_num at s₁ s₂ s₃ ⊢
    constructor <;> linarith [hcr',s₁.1,s₁.2,s₂.1,s₂.2,s₃.1,s₃.2]
  have hV2 : |val V v+w| ≤ 2^10+1 := by
    have : |val V v+w| ≤ |val V v-w|+2*|w| := by
      rw [show val V v+w = (val V v-w)+2*w by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_)); rw [abs_mul,abs_two]
    have := g₃.trans (show (1:ℝ)/2^74 ≤ 1 by norm_num)
    linarith
  have e : val F v-(rowV p s v+w^2) = (val F v-(2^104*val a v*(2^104*val e v)+2^104*val V v*(2^104*val V v))/2^(104+104))+(val a v*val e v-rowV p s v)
      +(val V v-w)*(val V v+w) := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₁ g₂)) (d:=1/2^74*(2^10+1)) ?_).trans (by norm_num))
  rw [abs_mul]; exact mul_le_mul g₃ hV2 (abs_nonneg _) (by positivity)

/-! ### The norm -/
theorem absN (d m : ℕ) : ((Nat.add (Nat.sub d m) (Nat.sub m d):ℕ):ℤ) = |(d:ℤ)-m| := by
  show ((d-m+(m-d):ℕ):ℤ) = _
  rcases le_total d m with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by linarith [show (d:ℤ) ≤ m by exact_mod_cast h])]; ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by linarith [show (m:ℤ) ≤ d by exact_mod_cast h])]
theorem norm1_sum {e U : ℕ} (h : norm1 e U = true) : ∑ i ∈ range 24, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ (e:ℤ) := by
  have H : ∀ (n U a : ℕ), (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => Nat.ble a e)
    (fun _ ih U a => fc (Nat.land U X1) fun d => fc (Nat.add a (Nat.add (Nat.sub d 21267647932558653966460912964485513216) (Nat.sub 21267647932558653966460912964485513216 d))) fun a =>
      fc (Nat.shiftRight U 256) fun U => ih U a) n U a : Bool) = true → (a:ℤ)+∑ i ∈ range n, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ (e:ℤ) := by
    intro n
    induction n with
    | zero => intro U a h; rw [sum_range_zero,add_zero]; exact_mod_cast Nat.le_of_ble_eq_true h
    | succ n ih =>
      intro U a h
      (try dsimp only at h)
      rw [fc_eq,fc_eq,fc_eq] at h
      have := ih _ _ h
      rw [sum_range_succ',mul_zero,pow_zero,Nat.div_one]
      have e₁ : Nat.land U X1 = U%2^256 := by rw [show X1 = 2^256-1 by decide +kernel]; exact Nat.and_two_pow_sub_one_eq_mod _ _
      have e₂ : ∀ i, Nat.shiftRight U 256/2^(256*i) = U/2^(256*(i+1)) := fun i => by
        rw [show Nat.shiftRight U 256 = U/2^256 from Nat.shiftRight_eq_div_pow _ _,Nat.div_div_eq_div_mul,←pow_add]; congr 2; ring
      simp only [e₂] at this
      rw [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,Nat.cast_add,absN,e₁] at this
      push_cast at this ⊢
      linarith
  have := H 24 U 0 h
  rwa [Nat.cast_zero,zero_add] at this
theorem norm1_pn {e U : ℕ} (h : norm1 e U = true) (hU : PN U) {v : ℝ} (hv : |v| ≤ 1) : |val U v| ≤ e/2^104 := by
  obtain ⟨p,hp⟩ := hU
  have h₁ := norm1_sum h
  have h₂ : ∑ i ∈ range 24, |p.coeff i| ≤ (e:ℤ) := by
    refine le_of_eq_of_le (sum_congr rfl fun i hi => ?_) h₁
    rw [hp.digitD (mem_range.mp hi),Int.toNat_of_nonneg (by linarith [hp.lo i])]; congr 1; ring
  rw [hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  have h₃ : ∑ i ∈ range 24, |(p.coeff i:ℝ)| ≤ e := by exact_mod_cast h₂
  exact (sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ev_bound hv k)).trans h₃
theorem digits_sum {B : ℕ} (hB : 0 < B) : ∀ (n U : ℕ), U < B^n → U = ∑ i ∈ range n, U/B^i%B*B^i
  | 0, U, h => by rw [pow_zero] at h; rw [sum_range_zero]; omega
  | n+1, U, h => by
    have h' : U/B < B^n := by rw [Nat.div_lt_iff_lt_mul hB,←pow_succ]; exact h
    have := digits_sum hB n _ h'
    rw [sum_range_succ',pow_zero,Nat.div_one,mul_one]
    have e₂ : ∑ i ∈ range n, U/B^(i+1)%B*B^(i+1) = (∑ i ∈ range n, U/B/B^i%B*B^i)*B := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul,pow_succ',mul_assoc,mul_comm (B^i) B]
    rw [e₂,←this]
    exact (Nat.div_add_mod' U B).symm
theorem digits_zero {B : ℤ} (hB : 0 < B) : ∀ (n : ℕ) (g : ℕ → ℤ), (∀ i < n, |g i| < B) → ∑ i ∈ range n, g i*B^i = 0 → ∀ i < n, g i = 0
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, g, hg, hs, i, hi => by
    rw [sum_range_succ',pow_zero,mul_one] at hs
    have e₂ : ∑ i ∈ range n, g (i+1)*B^(i+1) = B*∑ i ∈ range n, g (i+1)*B^i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [e₂] at hs
    have h₀ : g 0 = 0 := Int.eq_zero_of_abs_lt_dvd (m:=B) ⟨-∑ i ∈ range n, g (i+1)*B^i,by linarith⟩ (hg 0 (Nat.succ_pos _))
    rw [h₀,add_zero] at hs
    have h₁ := digits_zero hB n (fun i => g (i+1)) (fun i hi => hg _ (Nat.succ_lt_succ hi)) ((mul_eq_zero.mp hs).resolve_left hB.ne')
    cases i with
    | zero => exact h₀
    | succ i => exact h₁ i (Nat.lt_of_succ_lt_succ hi)
/-- the test on a difference: truncated subtraction and digits outside the range do no harm when the function is not huge -/
theorem norm1_lin {e a b : ℕ} (h : norm1 e (Nat.sub a b) = true) {x : ℤ} {f : ℝ → ℝ} (l : Lin 24 x (2^126) f) (hx : (a:ℤ)-b = x+N0)
    {v : ℝ} (hv : |v| ≤ 1) (hf : |f v| ≤ 2^127) : |f v| ≤ e := by
  rcases le_or_gt (2^127) e with he | he
  · exact hf.trans (by exact_mod_cast he)
  have h₁ := norm1_sum h
  have he' : (e:ℤ) < 2^127 := by exact_mod_cast he
  obtain ⟨q,q₀,q₁,q₂,q₃⟩ := l
  by_cases hab : b ≤ a
  · have hU : ((Nat.sub a b:ℕ):ℤ) = x+N0 := by rw [←hx]; exact Nat.cast_sub hab
    set U := Nat.sub a b
    have hd : ∀ i < 24, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ 2^127 := fun i hi =>
      ((single_le_sum (f:=fun i => |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124|) (fun i _ => abs_nonneg _) (mem_range.mpr hi)).trans h₁).trans he'.le
    -- the number is below 2^6144
    have hlt : U < 2^(256*24) := by
      have : (U:ℤ) < 2^(256*24) := by
        rw [hU,q₂,pkz,Pan.eval_eq (n:=24) (by norm_num) q₀,N0_sum,←sum_add_distrib]
        refine lt_of_le_of_lt (sum_le_sum (g:=fun k => (2^127:ℤ)*(2^256)^k) fun k _ => ?_) ?_
        · rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (q₁ k)).2,show (2:ℤ)^126+2^124 ≤ 2^127 by norm_num]) (by positivity)
        · rw [←mul_sum]; decide +kernel
      exact_mod_cast this
    have hsum : (U:ℤ) = ∑ i ∈ range 24, ((U/2^(256*i)%2^256:ℕ):ℤ)*(2^256)^i := by
      have := digits_sum (B:=2^256) (by positivity) 24 U (by rw [←pow_mul]; exact hlt)
      conv_lhs => rw [this]
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i _ => by rw [Nat.cast_mul,Nat.cast_pow,←pow_mul]; norm_num
    -- the digits are the coefficients
    have hc : ∀ i < 24, q.coeff i = ((U/2^(256*i)%2^256:ℕ):ℤ)-2^124 := by
      have hz : ∑ i ∈ range 24, (q.coeff i-(((U/2^(256*i)%2^256:ℕ):ℤ)-2^124))*(2^256)^i = 0 := by
        simp only [sub_mul,sum_sub_distrib]
        rw [←hsum,←N0_sum,hU,q₂,pkz,Pan.eval_eq (n:=24) (by norm_num) q₀]; ring
      intro i hi
      have := digits_zero (B:=2^256) (by positivity) 24 _ (fun i hi => ?_) hz i hi
      · linarith
      · refine lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (q₁ i) (hd i hi))) (by norm_num)
    rw [←q₃,Pan.aeval_eq (n:=24) (by norm_num) q₀]
    have h₃ : ∑ i ∈ range 24, |(q.coeff i:ℝ)| ≤ e := by
      have : ∑ i ∈ range 24, |q.coeff i| ≤ (e:ℤ) := le_of_eq_of_le (sum_congr rfl fun i hi => by rw [hc i (mem_range.mp hi)]) h₁
      exact_mod_cast this
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ev_bound hv k)).trans h₃)
  · exfalso
    have : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)
    rw [this] at h₁
    simp only [Nat.zero_div,Nat.zero_mod] at h₁
    norm_num at h₁ he'
    linarith
end PanD
end

/- Source module: DP -/
@[expose] public section

/-! Lane D, part P: what `prep` hands over; the first row of the table; the rows used in the sums. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq pf X1 Y1 SpE MY Rs Gd)

theorem pf_sum (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pf w n f = ∑ i ∈ range n, f i*2^(w*i)
  | 0, _ => rfl
  | n+1, f => by
    show f 0+2^w*pf w n (fun k => f (k+1)) = _
    rw [pf_sum w n,sum_range_succ',mul_zero,pow_zero,mul_one,add_comm,mul_sum]
    refine congrArg₂ (·+·) (sum_congr rfl fun i _ => ?_) rfl
    rw [mul_add,pow_add,mul_one]; ring

/-! ### Even digits with stride 24 -/
def Dv (d : ℕ → ℕ) (i : ℕ) : ℕ := ∑ m ∈ range 10, if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0
theorem spread (B : ℕ) (d : ℕ → ℕ) : (∑ m ∈ range 10, B^(22*m))*(∑ n ∈ range 24, d n*B^n) = ∑ i ∈ range 240, Dv d i*B^i := by
  have h : ∀ m < 10, ∑ i ∈ range 240, (if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0)*B^i = B^(22*m)*∑ n ∈ range 24, d n*B^n := by
    intro m hm
    rw [mul_sum]
    have e : ∑ i ∈ range 240, (if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0)*B^i = ∑ i ∈ Ico (22*m) (22*m+24), d (i-22*m)*B^i := by
      rw [←sum_subset (s₁:=Ico (22*m) (22*m+24)) (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega) fun i _ hi => by
        rw [mem_Ico] at hi; rw [if_neg hi,zero_mul]]
      exact sum_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [if_pos hi]
    rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.add_sub_cancel_left,pow_add]; ring
  rw [sum_mul]
  simp only [Dv,sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl fun m hm => h m (mem_range.mp hm)).symm
theorem Dv_even (d : ℕ → ℕ) {m : ℕ} (hm : m < 10) : Dv d (24*m) = d (2*m) := by
  unfold Dv
  rw [sum_eq_single m]
  · rw [if_pos (by omega)]; congr 1; omega
  · intro b hb hne
    rw [mem_range] at hb
    rw [if_neg]; omega
  · intro h; exact absurd (mem_range.mpr hm) h
theorem Dv_le {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 2^105) (i : ℕ) : Dv d i < 2^256 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 2^105) fun m _ => ?_) (by rw [sum_const,card_range]; norm_num)
  split_ifs
  · exact hd _
  · exact Nat.zero_le _
theorem stride (g : ℕ → ℕ) (h : ∀ i, i%24 ≠ 0 → g i = 0) : ∀ M, ∑ i ∈ range (24*M), g i = ∑ m ∈ range M, g (24*m)
  | 0 => rfl
  | M+1 => by
    have h₀ : ∑ j ∈ range 23, g (24*M+(j+1)) = 0 := sum_eq_zero fun j hj => h _ (by rw [mem_range] at hj; omega)
    rw [mul_add,mul_one,sum_range_add,stride g h M,sum_range_succ (fun m => g (24*m)) M,sum_range_succ' _ 23,h₀,zero_add,add_zero]
theorem even_part {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 2^105) :
    Nat.land (Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n))) MY = ∑ m ∈ range 10, d (2*m)*2^(6144*m) := by
  have e₁ : SpE = ∑ m ∈ range 10, (2^256)^(22*m) := by decide +kernel
  have e₂ : MY = pf 256 240 (fun i => if i%24 = 0 then 2^256-1 else 0) := by decide +kernel
  have e₃ : Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n)) = pf 256 240 (Dv d) := by
    rw [pf_sum,show Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n)) = SpE*(∑ n ∈ range 24, d n*2^(256*n)) from rfl,e₁]
    simp only [pow_mul 2 256]
    exact spread (2^256) d
  rw [e₂,e₃]
  refine (Pan.pf_land (fun i _ => Dv_le hd i) (fun i _ => by split_ifs <;> norm_num)).trans ?_
  rw [pf_sum,show 240 = 24*10 by norm_num,stride]
  · refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [if_pos (by omega),Dv_even d hm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt (hd _) (by norm_num)),show 256*(24*m) = 6144*m by ring]
  · intro i hi
    (try dsimp only)
    rw [if_neg hi]; simp

/-! ### Rows -/
def RowF (r : ℕ) : Prop := ∃ d : ℕ → ℕ, r = ∑ n ∈ range 24, d n*2^(256*n) ∧ ∀ n, d n ≤ 2^105
theorem rowF_dg {r : ℕ} {d : ℕ → ℕ} (h : r = ∑ n ∈ range 24, d n*2^(256*n)) (hd : ∀ n, d n ≤ 2^105) {n : ℕ} (hn : n < 24) : dg r (256*n) = d n := by
  rw [dg_eq,h]; exact digit_sum hn fun i _ => lt_of_le_of_lt (hd i) (by norm_num)
noncomputable def Ov (r : ℕ) : ℕ := Nat.land (Nat.mul SpE (Nat.shiftRight r 256)) MY
noncomputable def Ev (r : ℕ) : ℕ := Nat.land (Nat.mul SpE r) MY
theorem Ev_eq {r : ℕ} (h : RowF r) : Ev r = ∑ m ∈ range 10, dg r (256*(2*m))*2^(6144*m) := by
  obtain ⟨d,h₁,h₂⟩ := h
  have := even_part h₂
  rw [←h₁] at this
  exact this.trans (sum_congr rfl fun m hm => by rw [mem_range] at hm; rw [rowF_dg h₁ h₂ (by omega)])
theorem split_eq {β : Type} (r : ℕ) (k : ℕ → ℕ → β) : Pan.split r k = k (Ev r) (Ov r) := by unfold Pan.split; rw [fc_eq,fc_eq]; rfl
theorem rowsOf_eq : ∀ (n : ℕ) (l : List ℕ) (acc : List (ℕ × ℕ)) (e o : ℕ), n ≤ l.length →
    ∃ L o', Pan.rowsOf n l acc e o = .mk L (e+((l.take n).map Ev).sum) o'
  | 0, l, acc, e, o, _ => ⟨Pan.revL acc [],o,by simp; rfl⟩
  | n+1, [], _, _, _, h => absurd h (Nat.not_succ_le_zero n)
  | n+1, r::l, acc, e, o, h => by
    obtain ⟨L,o',h'⟩ := rowsOf_eq n l ((Ev r,Ov r)::acc) (e+Ev r)
      (o+Ov r) (Nat.le_of_succ_le_succ h)
    refine ⟨L,o',?_⟩
    have e₁ : Pan.rowsOf (n+1) (r::l) acc e o = Pan.split r fun E O => fc (Nat.add e E) fun e => fc (Nat.add o O) fun o => Pan.rowsOf n l ((E,O)::acc) e o := rfl
    rw [e₁,split_eq]
    refine (fc_eq _ _).trans ((fc_eq _ _).trans (h'.trans ?_))
    rw [List.take_succ_cons,List.map_cons,List.sum_cons,add_assoc]

/-- total weight of order `n` over the rows `1 ≤ l ≤ 1361`, both sides and the centre -/
noncomputable def zw (t : List ℕ) (n : ℕ) : ℕ := (if n = 0 then 2^104 else 0)+2*((t.take 1361).map fun r => dg r (256*n)).sum
noncomputable def zt (t : List ℕ) (n : ℕ) : ℕ := if n%2 = 0 then zw t n else 0
set_option maxRecDepth 20000 in
theorem zw_le {t : List ℕ} (h : ∀ r ∈ t, RowF r) {n : ℕ} (hn : n < 20) : zw t n ≤ 2^117 := by
  unfold zw
  have := list_sum_lt (fun r => dg r (256*n)) (2^105) (t.take 1361) fun r hr => by
    obtain ⟨d,h₁,h₂⟩ := h r (List.mem_of_mem_take hr)
    show dg r (256*n) ≤ _
    rw [rowF_dg h₁ h₂ (by omega)]; exact h₂ n
  have h' : (t.take 1361).length ≤ 1361 := by rw [List.length_take]; exact min_le_left _ _
  have h'' := Nat.mul_le_mul_right (2^105) h'
  generalize ((t.take 1361).map fun r => dg r (256*n)).sum = S at *
  generalize (t.take 1361).length = S' at *
  split_ifs <;> omega
theorem ze_eq {t : List ℕ} (h : ∀ r ∈ t, RowF r) : 2^104+2*((t.take 1361).map Ev).sum = ∑ m ∈ range 10, zw t (2*m)*2^(6144*m) := by
  have e₁ : ((t.take 1361).map Ev).sum = ∑ m ∈ range 10, ((t.take 1361).map fun r => dg r (256*(2*m))).sum*2^(6144*m) := by
    rw [show (t.take 1361).map Ev = (t.take 1361).map fun r => ∑ m ∈ range 10, dg r (256*(2*m))*2^(6144*m) from
      List.map_congr_left fun r hr => Ev_eq (h r (List.mem_of_mem_take hr)),list_sum_exch]
    exact sum_congr rfl fun m _ => by rw [←List.sum_map_mul_right]
  have e₂ : 2^104 = ∑ m ∈ range 10, (if 2*m = 0 then 2^104 else 0)*2^(6144*m) := by
    rw [sum_eq_single 0 (fun b _ hb => by rw [if_neg (by omega),zero_mul]) (fun h => absurd (mem_range.mpr (by norm_num)) h)]; simp
  rw [e₁,mul_sum]
  conv_lhs => rw [e₂]
  rw [←sum_add_distrib]
  exact sum_congr rfl fun m _ => by unfold zw; ring
/-- digit `i` in base `2^6144` -/
theorem big_digit {i : ℕ} (hi : i < 10) {d : ℕ → ℕ} (hd : ∀ m < 10, d m < 2^6144) : Nat.land ((∑ m ∈ range 10, d m*2^(6144*m)) >>> (6144*i)) Y1 = d i := by
  rw [show Y1 = 2^6144-1 by decide +kernel]
  refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
  rw [Nat.shiftRight_eq_div_pow]
  simp only [pow_mul]
  exact digit_pow (by positivity) i 10 d hi hd

theorem zeds_eq {d : ℕ → ℕ} (hd : ∀ m, d m < 2^256) : ∀ (N i : ℕ) (acc : List ℕ),
    Pan.zeds N (∑ m ∈ range N, d (i+m)*2^(6144*m)) acc = desc (2*i) (2*N) (fun n => if n%2 = 0 then d (n/2) else 0)++acc
  | 0, _, _ => rfl
  | N+1, i, acc => by
    have e : ∑ m ∈ range (N+1), d (i+m)*2^(6144*m) = d i+2^6144*∑ m ∈ range N, d (i+1+m)*2^(6144*m) := by
      rw [sum_range_succ',mul_sum,add_comm]
      refine congrArg₂ (·+·) (by simp) (sum_congr rfl fun m _ => ?_)
      rw [mul_add,pow_add,mul_one,show i+(m+1) = i+1+m by ring]; ring
    have e₁ : Nat.land (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) X1 = d i := by
      rw [e,show X1 = 2^256-1 by decide +kernel]
      refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
      rw [show (2:ℕ)^6144 = 2^256*2^5888 by rw [←pow_add],mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd i)]
    have e₂ : Nat.shiftRight (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) 6144 = ∑ m ∈ range N, d (i+1+m)*2^(6144*m) := by
      rw [e]
      refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ((hd i).trans (by norm_num)),zero_add]
    have e₀ : Pan.zeds (N+1) (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) acc = fc (Nat.land (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) X1) fun d' =>
      fc (Nat.shiftRight (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) 6144) fun z => Pan.zeds N z (0::d'::acc) := rfl
    rw [e₀,fc_eq,fc_eq,e₁,e₂,zeds_eq hd N (i+1),show 2*(N+1) = 2*N+1+1 by ring,desc_low,desc_low,List.append_assoc,List.append_assoc,
      show 2*i+1+1 = 2*(i+1) by ring]
    simp

/-- **what the row stage gets** -/
theorem prep_ok {g : Gd} {t : List ℕ} (h : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (k : Rs → Bool) :
    ∃ L ke ko, Pan.prep g (2^104::t) k = k ⟨L,2^104,ke,ko,desc 0 20 (zt t),Pan.pcs (asc 0 20 (zt t)) 0 0 0 0,g.kc,g.sp,g.le,g.ri⟩ ∧
      ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*zw t (2*i) := by
  cases g with
  | mk nds QN J q2 kc sp le ri =>
  obtain ⟨L,o,h₁⟩ := rowsOf_eq 1361 t [] 0 0 hl
  have e₀ : Nat.land (Nat.mul SpE (2^104)) MY = 2^104 := by decide +kernel
  have hz : ∀ m, m < 10 → zw t (2*m) ≤ 2^117 := fun m hm => zw_le h (by omega)
  refine ⟨L,(2^104+2*((t.take 1361).map Ev).sum)*N0,o*Pan.NN,?_,fun i hi => ?_⟩
  · show Pan.split (2^104) (fun E0 _ => Pan.Rw.rec (motive := fun _ => Bool) (fun l e o => fc (Nat.add E0 (Nat.shiftLeft e 1)) fun ze => fc (Nat.mul ze N0) fun ke =>
      fc (Nat.mul o Pan.NN) fun ko => Pan.fL false (Pan.zeds 10 ze []) fun zs => k ⟨l,E0,ke,ko,zs,Pan.pcs (Pan.revL zs []) 0 0 0 0,kc,sp,le,ri⟩)
        (Pan.rowsOf 1361 t [] 0 0)) = _
    rw [split_eq,show Ev (2^104) = 2^104 from e₀,h₁]
    show (fc _ fun ze => fc _ fun ke => fc _ fun ko => Pan.fL false _ _) = _
    rw [fc_eq,fc_eq,fc_eq,fL_eq]
    have e₁ : Nat.add (2^104) (Nat.shiftLeft (0+((t.take 1361).map Ev).sum) 1) = 2^104+2*((t.take 1361).map Ev).sum := by
      rw [zero_add]
      refine congrArg (2^104+·) ((Nat.shiftLeft_eq _ _).trans ?_)
      rw [pow_one,mul_comm]
    have e₂ : Pan.zeds 10 (2^104+2*((t.take 1361).map Ev).sum) [] = desc 0 20 (zt t) := by
      have := zeds_eq (d:=fun m => if m < 10 then zw t (2*m) else 0) (fun m => by
        (try dsimp only); split_ifs with hm
        · exact lt_of_le_of_lt (hz m hm) (by norm_num)
        · positivity) 10 0 []
      rw [List.append_nil] at this
      rw [ze_eq h]
      refine Eq.trans ?_ (this.trans (desc_congr fun n _ hn => ?_))
      · refine congrArg (Pan.zeds 10 · []) (sum_congr rfl fun m hm => ?_)
        rw [mem_range] at hm
        rw [zero_add,if_pos hm]
      · unfold zt
        by_cases c : n%2 = 0
        · rw [if_pos c,if_pos c,if_pos (by omega),show 2*(n/2) = n by omega]
        · rw [if_neg c,if_neg c]
    rw [e₁,e₂,revL_eq,List.append_nil,desc_rev]
    rfl
  · rw [ze_eq h,sum_mul]
    have := big_digit hi (d:=fun m => zw t (2*m)*N0) fun m hm => by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right N0 (hz m hm)) (by decide +kernel)
    rw [mul_comm N0]
    refine Eq.trans ?_ this
    congr 2
    exact sum_congr rfl fun m _ => by ring

/-! ### The first row, and the rows used in the sums -/
theorem table_head (q : ℕ) : ∀ (n R J : ℕ) (acc : List ℕ), ∃ l, Pan.table q n R J acc = l++R::acc
  | 0, R, J, acc => ⟨[],rfl⟩
  | n+1, R, J, acc => by
    have e : Pan.table q (n+1) R J acc = Pan.mp R J fun R' => Pan.mp J q fun J => Pan.table q n R' J (R::acc) := rfl
    rw [e]
    unfold Pan.mp
    rw [fc_eq,fc_eq]
    obtain ⟨l,h⟩ := table_head q n (Nat.shiftRight (Nat.land (Nat.mul R J) Pan.MP) 104) (Nat.shiftRight (Nat.land (Nat.mul J q) Pan.MP) 104) (R::acc)
    exact ⟨l++[_],by rw [h,List.append_assoc]; rfl⟩
theorem rows_head {g : Gd} {rows : List ℕ} (h : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows) : ∃ t, rows = 2^104::t := by
  cases g with
  | mk nds QN J q2 kc sp le ri =>
  have h₁ := h ([]:List ℕ) id
  have e : Pan.rowsG ([]:List ℕ) ⟨nds,QN,J,q2,kc,sp,le,ri⟩ id = Pan.fL [] (Pan.revL (Pan.table q2 Pan.LT (2^104) J []) []) id := rfl
  rw [e,fL_eq] at h₁
  obtain ⟨l,h₂⟩ := table_head q2 Pan.LT (2^104) J []
  rw [h₂,revL_eq,List.append_nil,List.reverse_append] at h₁
  exact ⟨l.reverse,h₁.symm⟩
/-- a row without the orders 20 to 23 -/
noncomputable def cut20 (r : ℕ) : ℕ := Nat.land r (Nat.pred (Nat.shiftLeft 1 5120))
theorem rowsM_eq (a : ℕ) (t : List ℕ) : Pan.rowsM (a::t) = (t.take 1361).map cut20 := by
  have h : ∀ (n : ℕ) (l : List ℕ), (Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) [] (fun r l _ => cut20 r::ih l) l) n l : List ℕ) = (l.take n).map cut20 := by
    intro n; induction n with
    | zero => intro l; simp
    | succ n ih =>
      intro l
      cases l with
      | nil => rfl
      | cons r l => rw [List.take_succ_cons,List.map_cons,←ih l]
  exact h 1361 t
theorem cut20_ok {r : ℕ} (h : RowF r) : RowP (cut20 r) ∧ ∀ n < 20, dg (cut20 r) (256*n) = dg r (256*n) := by
  obtain ⟨d,h₁,h₂⟩ := h
  have e : cut20 r = ∑ n ∈ range 20, d n*2^(256*n) := by
    unfold cut20
    rw [show Nat.pred (Nat.shiftLeft 1 5120) = 2^5120-1 by decide +kernel]
    refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
    rw [h₁,show 24 = 20+4 by norm_num,sum_range_add]
    have e₁ : ∑ x ∈ range 4, d (20+x)*2^(256*(20+x)) = 2^5120*∑ x ∈ range 4, d (20+x)*2^(256*x) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_add,pow_add]; ring
    rw [e₁,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (sum_lt (m:=20) fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num))
  refine ⟨⟨d,e,h₂⟩,fun n hn => ?_⟩
  rw [rowF_dg h₁ h₂ (by omega),dg_eq,e]
  exact digit_sum hn fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num)
end PanD
end

/- Source module: DH -/
@[expose] public section

/-! Lane D, part H: the row stage of one cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 Nd norm1 p1 p2 Rs Y1)

/-! ### Exact moments -/
variable (R L : Prs) (U₀ U₁ : ℕ) (x : ℕ) (z : ℕ → ℕ)
noncomputable def BX (n : ℕ) (v : ℝ) : ℝ := tot p1 U₀ R L n v/540-x/540*(z n/2^104)
noncomputable def DX (n : ℕ) (v : ℝ) : ℝ := if n = 20 then 0 else
  2^16*tot p2 U₁ R L n v/540^2-2*(x/540)*(tot p1 U₀ R L n v/540)+(x/540)^2*(z n/2^104)
/-- the two exact row polynomials -/
noncomputable def FX (n : ℕ) (v : ℝ) : ℝ := FC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) n
noncomputable def PX (n : ℕ) (v : ℝ) : ℝ := PC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) n

theorem shR_diff {f g : ℕ → ℝ} {N : ℕ} {ε : ℝ} (h : ∀ i < N, |f i-g i| ≤ ε) (hε : 0 ≤ ε) {n : ℕ} (hn : n < N) (k : ℕ) : |shR f n k-shR g n k| ≤ ε := by
  unfold shR; split_ifs
  · simpa using hε
  · exact h _ (by omega)
theorem FC_diff {B B' D D' Z : ℕ → ℝ} {ε η : ℝ} (hB : ∀ i < 20, |B i-B' i| ≤ ε) (hD : ∀ i < 21, |D i-D' i| ≤ η) (h0 : 0 ≤ ε) (h0' : 0 ≤ η) {n : ℕ} (hn : n < 20) :
    |FC B D Z n-FC B' D' Z n| ≤ 2568*ε+5136*η := by
  have a₁ := shR_diff hB h0 hn 2
  have a₂ := hD (n+1) (by omega)
  have a₃ := hB n hn
  have a₄ := shR_diff hD h0' (by omega : n < 21) 1
  have nr : ((n:ℝ)+1) ≤ 20 := by exact_mod_cast hn
  have nr0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  have b₁ : |((n:ℝ)+1)*(D (n+1)-D' (n+1))| ≤ 20*η := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr a₂ (abs_nonneg _) (by norm_num)
  have b₂ : |((n:ℝ)+1)*(B n-B' n)| ≤ 20*ε := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr a₃ (abs_nonneg _) (by norm_num)
  have e : FC B D Z n-FC B' D' Z n = 8*(shR B n 2-shR B' n 2)+256*(((n:ℝ)+1)*(D (n+1)-D' (n+1)))-128*(((n:ℝ)+1)*(B n-B' n))-16*(shR D n 1-shR D' n 1) := by
    unfold FC; ring
  rw [e]
  rw [abs_le] at a₁ a₄ b₁ b₂ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₄.1,a₄.2,b₁.1,b₁.2,b₂.1,b₂.2]
theorem PC_diff {B B' D D' Z : ℕ → ℝ} {ε η : ℝ} (hB : ∀ i < 20, |B i-B' i| ≤ ε) (hD : ∀ i < 21, |D i-D' i| ≤ η) (h0 : 0 ≤ ε) {n : ℕ} (hn : n < 20) :
    |PC B D Z n-PC B' D' Z n| ≤ 8*ε+16*η := by
  have a₁ := shR_diff hB h0 hn 1
  have a₂ := hD n (by omega)
  have e : PC B D Z n-PC B' D' Z n = 16*(D n-D' n)-8*(shR B n 1-shR B' n 1) := by unfold PC; ring
  rw [e]
  rw [abs_le] at a₁ a₂ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2]

variable {R L U₀ U₁ x z}
theorem Bn_BX {m : ℕ} {n : ℕ} (h : Near m (fun v => tot p1 U₀ R L n v/2^16) (24/2^104)) {b : ℕ} (hb : Near b (Bn x m (z n)) (1/2^70)) :
    At b (BX R L U₀ x z n) (1/2^69) := by
  refine ⟨hb.1,fun v hv => ?_⟩
  have a₁ := h.2 v hv
  have a₂ := hb.2 v hv
  (try dsimp only at a₁)
  have e : val b v-BX R L U₀ x z n v = (val b v-Bn x m (z n) v)+2^16/540*(val m v-tot p1 U₀ R L n v/2^16) := by unfold BX Bn; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a₂ (d:=2^16/540*(24/2^104)) ?_).trans (by norm_num))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^16/540)]; exact mul_le_mul_of_nonneg_left a₁ (by norm_num)
theorem Dn_DX (hx : x ≤ 2^16) {m d : ℕ} {n : ℕ} (hn : n < 20) (h : Near m (fun v => tot p1 U₀ R L n v/2^16) (24/2^104))
    (h' : Near d (fun v => tot p2 U₁ R L n v/2^16) (24/2^104)) {b : ℕ} (hb : Near b (Dn x m d (z n)) (1/2^58)) :
    At b (DX R L U₀ U₁ x z n) (1/2^57) := by
  refine ⟨hb.1,fun v hv => ?_⟩
  have a₁ := h.2 v hv
  have a₂ := hb.2 v hv
  have a₃ := h'.2 v hv
  have hxr : (x:ℝ) ≤ 2^16 := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  (try dsimp only at a₁ a₃)
  have e : val b v-DX R L U₀ U₁ x z n v = (val b v-Dn x m d (z n) v)+(2^32/540^2*(val d v-tot p2 U₁ R L n v/2^16)-2*(x/540)*(2^16/540*(val m v-tot p1 U₀ R L n v/2^16))) := by
    unfold DX Dn; rw [if_neg (by omega)]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a₂ ((abs_sub _ _).trans (add_le_add (b:=2^32/540^2*(24/2^104)) (d:=2*(2^16/540)*(2^16/540*(24/2^104))) ?_ ?_))).trans (by norm_num))
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^32/540^2)]; exact mul_le_mul_of_nonneg_left a₃ (by norm_num)
  · rw [abs_mul,abs_mul (2^16/540:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2^16/540),abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(x/540))]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left a₁ (by norm_num)) (by positivity) (by norm_num)

/-! ### From the packed sums to the two polynomials -/
/-- data of the sums of one cell -/
structure SumsOk (R L : Prs) (U₀ U₁ ke : ℕ) (z : ℕ → ℕ) : Prop where
  R1 : PrsOk p1 R
  L1 : PrsOk p1 L
  R2 : PrsOk p2 R
  L2 : PrsOk p2 L
  u0 : PN U₀
  u1 : PN U₁
  even : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i))
  odd : ∀ i < 10, wt R (2*i+1) = wt L (2*i+1)
  z : ∀ n < 20, z n ≤ 2^117
/-- constants of the family -/
structure KOk (f c : ℕ) (f₀ c₀ : ℝ) : Prop where
  kf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104
  kf' : f ≤ 2^90
  kc : |(c:ℝ)/2^104-c₀| ≤ 1/2^104
  kc' : c ≤ 2^93
  f0 : 0 ≤ f₀ ∧ f₀ ≤ 1/40000
  c0 : 0 ≤ c₀ ∧ c₀ ≤ 1/5000
theorem app_eq {α : Type} (l : List α) : l++[] = l := List.append_nil l
theorem coef_ok {ke f c : ℕ} {f₀ c₀ : ℝ} (hk : KOk f c f₀ c₀) (hx : x ≤ 2^16) (h' : SumsOk R L U₀ U₁ ke z) (k : List ℕ → List ℕ → Bool) :
    (Pan.fL false (Pan.momsD (2^104*U₀) ke (DL p1 R) (DL p1 L)) fun ms => Pan.fL false (Pan.momsD (2^104*U₁) ke (DL p2 R) (DL p2 L)) fun ds =>
      Pan.cent x ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D) = false ∨
    ∃ p q : ℕ → ℕ, (Pan.fL false (Pan.momsD (2^104*U₀) ke (DL p1 R) (DL p1 L)) fun ms => Pan.fL false (Pan.momsD (2^104*U₁) ke (DL p2 R) (DL p2 L)) fun ds =>
      Pan.cent x ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D) = k (desc 0 20 p) (desc 0 20 q) ∧
      ∀ i < 20, At (p i) (fun v => FX R L U₀ U₁ x z i v*f₀) (1/2^59) ∧ At (q i) (fun v => PX R L U₀ U₁ x z i v*c₀) (1/2^59) := by
  rw [fL_eq,fL_eq]
  rcases momsD_ok h'.R1 h'.L1 h'.u0 h'.even h'.odd with h₁ | ⟨m,h₁,hm⟩
  · rw [h₁]; exact Or.inl rfl
  rcases momsD_ok h'.R2 h'.L2 h'.u1 h'.even h'.odd with h₂ | ⟨d,h₂,hd⟩
  · rw [h₁,h₂,desc_succ]; exact Or.inl rfl
  rw [h₁,h₂]
  rcases cent_ok hx 20 [] [] (fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D)
      (fun n hn => ⟨h'.z n hn,(hm n hn).1,(hd n hn).1⟩) with h₃ | ⟨b,e,h₃,h₄⟩
  · exact Or.inl h₃
  rw [h₃,app_eq,app_eq]
  set e' : ℕ → ℕ := fun n => if n = 20 then N0 else e n with he'
  have a₁ : asc 0 20 e = e 0::asc 1 19 e := asc_succ 0 19 e
  have a₂ : asc 1 19 e++[N0] = asc 1 20 e' := by
    have a₀ : asc 1 19 e = asc 1 19 e' := asc_congr fun i _ hi => by simp only [he']; rw [if_neg (by omega)]
    rw [a₀]
    unfold asc
    rw [show List.range' 1 20 = List.range' 1 19++[20] from rfl,List.map_append]
    refine congrArg _ ?_
    simp only [he',List.map_cons,List.map_nil,if_true]
  have hb : ∀ n < 20, At (b n) (BX R L U₀ x z n) (1/2^69) := fun n hn => Bn_BX (hm n hn) (h₄ n hn).1
  have he : ∀ n < 21, At (e' n) (DX R L U₀ U₁ x z n) (1/2^57) := fun n hn => by
    simp only [he']; split_ifs with c
    · refine ⟨pn_N0,fun v _ => ?_⟩
      unfold DX; rw [if_pos c,val_N0]; norm_num
    · exact Dn_DX hx (by omega) (hm n (by omega)) (hd n (by omega)) (h₄ n (by omega)).2
  have key : (List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) (asc 0 20 b) N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) (e 0::asc 1 19 e) : Bool) =
      Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) (asc 0 20 b) N0 N0 (Pan.revL (Pan.revL (asc 1 19 e) []) [N0]) (e 0) N0 [] [] k := rfl
  have a₃ : Pan.revL (Pan.revL (asc 1 19 e) []) [N0] = asc 1 20 e' := by rw [revL_eq,revL_eq,List.append_nil,List.reverse_reverse,a₂]
  have a₄ : e 0 = e' 0 := rfl
  rw [a₁,key,a₃,pcs_ok,a₄]
  have h₅ := polys_ok hk.kf hk.kf' hk.kc hk.kc' (fun n hn => (hb n hn).1) (fun n hn => (he n hn).1) h'.z 20 0 [] [] k rfl
  rcases h₅ with h₅ | ⟨p,q,h₅,h₆⟩
  · exact Or.inl h₅
  refine Or.inr ⟨p,q,?_,fun i hi => ?_⟩
  · refine Eq.trans ?_ (h₅.trans (by rw [app_eq,app_eq])); rfl
  obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := h₆ i (Nat.zero_le _) hi
  refine ⟨⟨g₁,fun v hv => ?_⟩,⟨g₃,fun v hv => ?_⟩⟩
  · have := FC_diff (Z:=fun i => (z i:ℝ)/2^104) (fun i hi => (hb i hi).2 v hv) (fun i hi => (he i hi).2 v hv) (by positivity) (by positivity) hi
    have e₁ := g₂ v hv
    (try dsimp only at e₁ ⊢)
    unfold FX
    generalize FC (fun i => val (b i) v) (fun i => val (e' i) v) (fun i => (z i:ℝ)/2^104) i = A at *
    generalize FC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) i = A' at *
    rw [show val (p i) v-A'*f₀ = (val (p i) v-A*f₀)+(A-A')*f₀ by ring]
    refine (abs_add_le _ _).trans ((add_le_add e₁ (d:=(2568*(1/2^69)+5136*(1/2^57))*(1/40000)) ?_).trans (by norm_num))
    rw [abs_mul,abs_of_nonneg hk.f0.1]; exact mul_le_mul this hk.f0.2 hk.f0.1 (by positivity)
  · have := PC_diff (Z:=fun i => (z i:ℝ)/2^104) (fun i hi => (hb i hi).2 v hv) (fun i hi => (he i hi).2 v hv) (by positivity) hi
    have e₁ := g₄ v hv
    (try dsimp only at e₁ ⊢)
    unfold PX
    generalize PC (fun i => val (b i) v) (fun i => val (e' i) v) (fun i => (z i:ℝ)/2^104) i = A at *
    generalize PC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) i = A' at *
    rw [show val (q i) v-A'*c₀ = (val (q i) v-A*c₀)+(A-A')*c₀ by ring]
    refine (abs_add_le _ _).trans ((add_le_add e₁ (d:=(8*(1/2^69)+16*(1/2^57))*(1/5000)) ?_).trans (by norm_num))
    rw [abs_mul,abs_of_nonneg hk.c0.1]; exact mul_le_mul this hk.c0.2 hk.c0.1 (by positivity)

/-! ### The points -/
/-- what `Front.site` gives for one point -/
def Sp (V : List ℕ) (p0 p1 : ℕ) (n : Nd) (o χ : ℝ → ℝ) : Prop := (∀ k : ℕ → ℕ → Bool, Pan.site false V p0 p1 n k = false ∨
    ∃ s X, Pan.site false V p0 p1 n k = k s X ∧ Has s o (1/2^66) ∧ Has X χ (1/2^66)) ∧ ∀ v : ℝ, |v| ≤ 1 → |o v| ≤ 0.2701 ∧ |χ v| ≤ 2^6
/-- shift -/
def Mv (shift : ℕ) (μ : ℝ → ℝ) : Prop := Has shift μ (1/2^72) ∧ ∀ v : ℝ, |v| ≤ 1 → |μ v| ≤ 2^6
theorem pt_of {shift s X : ℕ} {μ o χ : ℝ → ℝ} (hμ : Mv shift μ) (hs : Has s o (1/2^66)) (hX : Has X χ (1/2^66)) (hb : ∀ v : ℝ, |v| ≤ 1 → |o v| ≤ 0.2701 ∧ |χ v| ≤ 2^6) :
    Pt shift s X := by
  have a₁ := has_val hμ.1
  have a₂ := has_val hs
  have a₃ := has_val hX
  have key : ∀ {a b r A : ℝ}, |a-b| ≤ r → |b| ≤ A → |a| ≤ A+r := fun {a b r A} h h' => by
    have := abs_sub_abs_le_abs_sub a b; linarith
  exact ⟨a₁.1,a₂.1,a₃.1,fun v hv => (key (a₂.2 v hv) (hb v hv).1).trans (by norm_num),fun v hv => (key (a₁.2 v hv) (hμ.2 v hv)).trans (by norm_num),
    fun v hv => (key (a₃.2 v hv) (hb v hv).2).trans (by norm_num)⟩
/-- a row polynomial at a point near the exact one -/
noncomputable def Rv (F : ℕ → ℝ) (s : ℝ) : ℝ := Real.exp (-(s^2/2))*∑ i ∈ range 20, F i*(4*s)^i
theorem poly_near {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) {s v : ℝ} (hv : |v| ≤ 1) (hs : |s| ≤ 0.2702) :
    |∑ i ∈ range 20, val (p i) v*(4*s)^i-∑ i ∈ range 20, G i v*(4*s)^i| ≤ 1/2^52 := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1/2^59*6) fun i hi => ?_).trans (by rw [sum_const,card_range]; norm_num))
  rw [←sub_mul,abs_mul]
  refine mul_le_mul ((hp i (mem_range.mp hi)).2 v hv) ?_ (abs_nonneg _) (by positivity)
  rw [abs_pow]
  have : |4*s| ≤ 1.0808 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  exact (pow_le_pow_left₀ (abs_nonneg _) this i).trans ((pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le).trans (by norm_num))
theorem rowV_near {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) {s : ℕ} {v : ℝ} (hv : |v| ≤ 1) (hs : |val s v| ≤ 0.2702) :
    |rowV p s v-Rv (fun i => G i v) (val s v)| ≤ 1/2^52 := by
  unfold rowV Rv
  rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (val s v)])) (poly_near hp hv hs) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

variable {shift c : ℕ} {μ : ℝ → ℝ} {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} {V : List ℕ} {p0 p1' : ℕ}
/-- a force is small at a point -/
def Fo (G : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (o χ : ℝ → ℝ) (E : ℝ) : Prop := ∀ v : ℝ, |v| ≤ 1 → ∃ s, |s-o v| ≤ 1/2^66 ∧
  |Rv (fun i => G i v) s+((o v+μ v-5*χ v)/25+c/3375-12/5)| ≤ E+1/2^49
/-- `u` is a price at a point -/
def Pr (G : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (o χ : ℝ → ℝ) (u : ℕ) : Prop := PN u ∧ ∀ v : ℝ, |v| ≤ 1 → ∃ s, |s-o v| ≤ 1/2^66 ∧
  |val u v-(Rv (fun i => G i v) s+((o v+μ v)/5+c/675-12-χ v)^2)| ≤ 1/2^49
theorem hB_of (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {s : ℕ}
    (hs : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15 := fun v hv => by
  have a := poly_near hp hv (hs v hv)
  have b := hG v _ hv (hs v hv)
  have := abs_sub_abs_le_abs_sub (∑ i ∈ range 20, val (p i) v*(4*val s v)^i) (∑ i ∈ range 20, G i v*(4*val s v)^i)
  norm_num at a b ⊢
  linarith
theorem site_at {a : Nd} {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) {k : ℕ → ℕ → Bool} (h : Pan.site false V p0 p1' a k = true) :
    ∃ s X, k s X = true ∧ Has s o (1/2^66) ∧ Has X χ (1/2^66) := by
  rcases hS.1 k with h₁ | ⟨s,X,h₁,hs,hX⟩
  · rw [h₁] at h; exact absurd h Bool.false_ne_true
  · exact ⟨s,X,h₁ ▸ h,hs,hX⟩
theorem allS_cons (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {e : ℕ} {a : Nd} {l : List Nd}
    (h : Pan.allS (desc 0 20 p) V p0 p1' shift c e (a::l) true = true) {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) :
    Fo G μ c o χ (e/2^104) ∧ Pan.allS (desc 0 20 p) V p0 p1' shift c e l true = true := by
  have E : Pan.allS (desc 0 20 p) V p0 p1' shift c e (a::l) true = Pan.site false V p0 p1' a fun s X => Pan.forceT (desc 0 20 p) shift c s X fun F =>
    gd (norm1 e F) false (Pan.allS (desc 0 20 p) V p0 p1' shift c e l true) := rfl
  rw [E] at h
  obtain ⟨s,X,h₁,hs,hX⟩ := site_at hS h
  have P := pt_of hμ hs hX hS.2
  rcases forceT_ok P hc (fun i hi => (hp i hi).1) (hB_of hp hG P.sv) (fun F => gd (norm1 e F) false (Pan.allS (desc 0 20 p) V p0 p1' shift c e l true)) with h₂ | ⟨F,h₂,hF⟩
  · rw [h₂] at h₁; exact absurd h₁ Bool.false_ne_true
  rw [h₂,gd_eq] at h₁
  have h₃ : norm1 e F = true := by by_contra hc; rw [if_neg hc] at h₁; exact Bool.false_ne_true h₁
  rw [if_pos h₃] at h₁
  refine ⟨fun v hv => ⟨val s v,(has_val hs).2 v hv,?_⟩,h₁⟩
  have a₁ := norm1_pn h₃ hF.1 hv
  have a₂ := hF.2 v hv
  have a₃ := rowV_near hp hv (P.sv v hv)
  have a₄ := (has_val hs).2 v hv
  have a₅ := (has_val hμ.1).2 v hv
  have a₆ := (has_val hX).2 v hv
  (try dsimp only at a₂)
  generalize val F v = f at *
  generalize rowV p s v = r at *
  generalize Rv (fun i => G i v) (val s v) = r' at *
  generalize val s v = s' at *
  generalize val shift v = m' at *
  generalize val X v = x' at *
  generalize (e:ℝ)/2^104 = E' at *
  rw [abs_le] at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  norm_num at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2,a₅.1,a₅.2,a₆.1,a₆.2]
theorem allS_ok (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {e : ℕ} : ∀ (l : List Nd),
    Pan.allS (desc 0 20 p) V p0 p1' shift c e l true = true → (∀ n ∈ l, ∃ o χ, Sp V p0 p1' n o χ) → ∀ n ∈ l, ∀ o χ, Sp V p0 p1' n o χ → Fo G μ c o χ (e/2^104)
  | [], _, _, n, hn, _, _, _ => absurd hn List.not_mem_nil
  | a::l, h, H, n, hn, o, χ, hS => by
    obtain ⟨o',χ',hS'⟩ := H a List.mem_cons_self
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (allS_cons hμ hc hp hG h hS).1
    · exact allS_ok hμ hc hp hG l (allS_cons hμ hc hp hG h hS').2 (fun n hn => H n (List.mem_cons_of_mem _ hn)) n hn o χ hS
theorem price_at (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {a : Nd} {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) {k : ℕ → Bool}
    (h : (Pan.site false V p0 p1' a fun s X => Pan.priceT (desc 0 20 p) shift c s X k) = true) : ∃ u, k u = true ∧ Pr G μ c o χ u := by
  obtain ⟨s,X,h₁,hs,hX⟩ := site_at hS h
  have P := pt_of hμ hs hX hS.2
  rcases priceT_ok P hc (fun i hi => (hp i hi).1) (hB_of hp hG P.sv) k with h₂ | ⟨F,h₂,hF⟩
  · rw [h₂] at h₁; exact absurd h₁ Bool.false_ne_true
  refine ⟨F,h₂ ▸ h₁,hF.1,fun v hv => ⟨val s v,(has_val hs).2 v hv,?_⟩⟩
  have a₂ := hF.2 v hv
  have a₃ := rowV_near hp hv (P.sv v hv)
  have a₄ := (has_val hs).2 v hv
  have a₅ := (has_val hμ.1).2 v hv
  have a₆ := (has_val hX).2 v hv
  have b₁ := (hS.2 v hv).1
  have b₂ := (hS.2 v hv).2
  have b₃ := hμ.2 v hv
  have hcr : (c:ℝ) ≤ 16384 := by exact_mod_cast hc.trans_eq (by norm_num)
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  (try dsimp only at a₂)
  generalize val F v = f at *
  generalize rowV p s v = r at *
  generalize Rv (fun i => G i v) (val s v) = r' at *
  generalize val s v = s' at *
  generalize val shift v = m' at *
  generalize val X v = x' at *
  generalize o v = o' at *
  generalize μ v = μ' at *
  generalize χ v = χ' at *
  set w := (s'+m')/5+c/675-12-x' with hw
  set w' := (o'+μ')/5+c/675-12-χ' with hw'
  have d₁ : |w-w'| ≤ 1/2^65 := by
    rw [hw,hw']
    rw [abs_le] at a₄ a₅ a₆ ⊢
    norm_num at a₄ a₅ a₆ ⊢
    constructor <;> linarith [a₄.1,a₄.2,a₅.1,a₅.2,a₆.1,a₆.2]
  have d₂ : |w+w'| ≤ 2^9 := by
    have : |w'| ≤ 2^7 := by
      rw [hw']
      rw [abs_le] at b₁ b₂ b₃ ⊢
      norm_num at b₁ b₂ b₃ ⊢
      constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2]
    have h' := (abs_add_le (w-w') (2*w'))
    rw [show w-w'+2*w' = w+w' by ring,abs_mul,abs_two] at h'
    norm_num at d₁ this ⊢; linarith
  have e : f-(r'+w'^2) = (f-(r+w^2))+(r-r')+(w-w')*(w+w') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a₂ a₃)) (d:=1/2^65*2^9) ?_).trans (by norm_num))
  rw [abs_mul]; exact mul_le_mul d₁ d₂ (abs_nonneg _) (by positivity)

/-! ### The row stage of one cell -/
/-- conclusions for a cell -/
structure CellOk (G H : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (V : List ℕ) (p0 p1 eN eS : ℕ) (st : Bool) (nds sp : List Nd) : Prop where
  nds : ∀ n ∈ nds, ∀ o χ, Sp V p0 p1 n o χ → Fo G μ c o χ (eN/2^104)
  sp : st = true → ∀ n ∈ sp, ∀ o χ, Sp V p0 p1 n o χ → Fo G μ c o χ (eS/2^104)
/-- the nine lists of the segments around the cell, for the sums `R`, `L` -/
structure Lists (S S' T T' : List (List ℕ)) (R L : Prs) (U₀ U₁ : ℕ) : Prop where
  b0 : Pan.nthL (Pan.nthD [] S 0) 0 = U₀
  d0 : Pan.nthL (Pan.nthD [] S 0) 1 = U₁
  R1 : Pan.addZ (Pan.nthD [] S 1) (Pan.nthD [] S' 3) = DL p1 R
  R2 : Pan.addZ (Pan.nthD [] S 2) (Pan.nthD [] S' 4) = DL p2 R
  L1 : Pan.addZ (Pan.nthD [] T 5) (Pan.nthD [] T' 7) = DL p1 L
  L2 : Pan.addZ (Pan.nthD [] T 6) (Pan.nthD [] T' 8) = DL p2 L
theorem rowD_ok {S S' T T' : List (List ℕ)} {ke f c' ko : ℕ} {f₀ c₀ : ℝ} {rw : List (ℕ × ℕ)} {nds sp : List Nd} {le ri : Nd} {eN eS : ℕ} {st : Bool}
    (hl : Lists S S' T T' R L U₀ U₁) (h : SumsOk R L U₀ U₁ ke z) (hk : KOk f c' f₀ c₀) (hμ : Mv shift μ) (hc : c ≤ 2^14)
    (hF : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, FX R L U₀ U₁ (4*c) z i v*f₀*(4*s)^i| ≤ 2^14)
    (hP : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, PX R L U₀ U₁ (4*c) z i v*c₀*(4*s)^i| ≤ 2^14)
    (hn : ∀ n ∈ nds, ∃ o χ, Sp V p0 p1' n o χ) (hs : ∀ n ∈ sp, ∃ o χ, Sp V p0 p1' n o χ) {ol χl or χr : ℝ → ℝ}
    (h₁ : Sp V p0 p1' le ol χl) (h₂ : Sp V p0 p1' ri or χr) {k : ℕ → ℕ → Bool}
    (hh : Pan.rowD ⟨rw,2^104,ke,ko,desc 0 20 z,Pan.pcs (asc 0 20 z) 0 0 0 0,⟨f,c'⟩,sp,le,ri⟩ nds shift c eN eS st V p0 p1' S S' T T' k = true) :
    CellOk (fun i v => FX R L U₀ U₁ (4*c) z i v*f₀) (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c V p0 p1' eN eS st nds sp ∧
    ∃ u v, k u v = true ∧ Pr (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c ol χl u ∧ Pr (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c or χr v := by
  have E : Pan.rowD ⟨rw,2^104,ke,ko,desc 0 20 z,Pan.pcs (asc 0 20 z) 0 0 0 0,⟨f,c'⟩,sp,le,ri⟩ nds shift c eN eS st V p0 p1' S S' T T' k =
    (Pan.fL false (Pan.momsD (2^104*Pan.nthL (Pan.nthD [] S 0) 0) ke (Pan.addZ (Pan.nthD [] S 1) (Pan.nthD [] S' 3)) (Pan.addZ (Pan.nthD [] T 5) (Pan.nthD [] T' 7))) fun ms =>
      Pan.fL false (Pan.momsD (2^104*Pan.nthL (Pan.nthD [] S 0) 1) ke (Pan.addZ (Pan.nthD [] S 2) (Pan.nthD [] S' 4)) (Pan.addZ (Pan.nthD [] T 6) (Pan.nthD [] T' 8))) fun ds =>
      Pan.cent (4*c) ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c'⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] fun P Q => Pan.fL false P fun P => Pan.fL false Q fun Q =>
          gd (Pan.allS P V p0 p1' shift c eN nds true) false (gd (gd st true (Pan.allS P V p0 p1' shift c eS sp true)) false
          (Pan.site false V p0 p1' le fun s X => Pan.priceT Q shift c s X fun u => Pan.site false V p0 p1' ri fun s X => Pan.priceT Q shift c s X fun v => k u v))) D) := rfl
  rw [E,hl.b0,hl.d0,hl.R1,hl.R2,hl.L1,hl.L2] at hh
  rcases coef_ok hk (x:=4*c) (by omega) h _ with h₃ | ⟨p,q,h₃,h₄⟩
  · rw [h₃] at hh; exact absurd hh Bool.false_ne_true
  rw [h₃,fL_eq,fL_eq,gd_eq,gd_eq] at hh
  have hp := fun i hi => (h₄ i hi).1
  have hq := fun i hi => (h₄ i hi).2
  have a₁ : Pan.allS (desc 0 20 p) V p0 p1' shift c eN nds true = true := by by_contra hc; rw [if_neg hc] at hh; exact Bool.false_ne_true hh
  rw [if_pos a₁] at hh
  have a₂ : (gd st true (Pan.allS (desc 0 20 p) V p0 p1' shift c eS sp true)) = true := by by_contra hc; rw [if_neg hc] at hh; exact Bool.false_ne_true hh
  rw [if_pos a₂] at hh
  obtain ⟨u,b₁,hu⟩ := price_at hμ hc hq hP h₁ hh
  obtain ⟨w,b₂,hw⟩ := price_at hμ hc hq hP h₂ b₁
  refine ⟨⟨allS_ok hμ hc hp hF nds a₁ hn,fun hst => ?_⟩,u,w,b₂,hu,hw⟩
  rw [gd_eq,if_pos hst] at a₂
  exact allS_ok hμ hc hp hF sp a₂ hs
end PanD
end

/- Source module: GA -/
@[expose] public section

/-! Lane D, glue A: the packed sums of one cell are the sums over the window. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 4000
namespace PanD
open Finset
open Pan (N0 dg p1 p2 Y1)
open PanD.R (Win fj pj Jd Rw uf Nr)

theorem win_sum (H : ℤ → ℝ) (N : ℕ) : ∑ j ∈ Icc (-(N:ℤ)) N, H j = H 0+(∑ l ∈ range N, H (l+1)+∑ l ∈ range N, H (-((l:ℤ)+1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) = insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Icc (-(N:ℤ)) N)) := by
      ext x; simp only [mem_Icc,mem_insert]; push_cast; omega
    rw [e,sum_insert (by simp only [mem_insert,mem_Icc]; omega),sum_insert (by simp only [mem_Icc]; omega),ih,sum_range_succ,sum_range_succ]
    ring
theorem list_sum_range (H : ℕ → ℝ) (n : ℕ) : ((List.range n).map H).sum = ∑ l ∈ range n, H l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
theorem list_sum_rangeN (H : ℕ → ℕ) (n : ℕ) : ((List.range n).map H).sum = ∑ l ∈ range n, H l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

variable (t : List ℕ) (pt : ℕ → ℕ × ℕ) (c : ℕ)
/-- digit of the row `l+1` -/
noncomputable def qd (l n : ℕ) : ℕ := dg (t.getD l 0) (256*n)
/-- signed digits of the row `|j|` -/
noncomputable def Th (j : ℤ) (n : ℕ) : ℝ := if j = 0 then (if n = 0 then 1 else 0) else (if j < 0 then (-1)^n else 1)*((qd t (j.natAbs-1) n:ℝ)/2^104)
noncomputable def Rl : Prs := (List.range 1361).map fun l => (cut20 (t.getD l 0),pt (c+(l+1)))
noncomputable def Ll : Prs := (List.range 1361).map fun l => (cut20 (t.getD l 0),pt (c-(l+1)))
/-- number of the mesh point `j` steps from the centre -/
def no (j : ℤ) : ℕ := ((c:ℤ)+j).toNat
variable {t pt c}
theorem Th_zero (n : ℕ) : Th t 0 n = if n = 0 then 1 else 0 := if_pos rfl
theorem Th_pos (l n : ℕ) : Th t ((l:ℤ)+1) n = (qd t l n:ℝ)/2^104 := by
  unfold Th; rw [if_neg (by omega),if_neg (by omega),one_mul,show ((l:ℤ)+1).natAbs-1 = l by omega]
theorem Th_neg (l n : ℕ) : Th t (-((l:ℤ)+1)) n = (-1)^n*((qd t l n:ℝ)/2^104) := by
  unfold Th; rw [if_neg (by omega),if_pos (by omega),show (-((l:ℤ)+1)).natAbs-1 = l by omega]
theorem no_zero : no c 0 = c := by unfold no; omega
theorem no_pos (l : ℕ) : no c ((l:ℤ)+1) = c+(l+1) := by unfold no; omega
theorem no_neg {l : ℕ} (hl : l < 1361) (hc : 1361 ≤ c) : no c (-((l:ℤ)+1)) = c-(l+1) := by unfold no; omega

theorem get_row {l : ℕ} (hl : 1361 ≤ t.length) (h : l < 1361) : t.getD l 0 ∈ t := by
  rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
theorem mo_R {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {n : ℕ} (hn : n < 20) (v : ℝ) (P : ℕ → ℕ × ℕ) :
    mo f ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) n v = ∑ l ∈ range 1361, (qd t l n:ℝ)/2^104*val (f (P l)) v := by
  unfold mo
  rw [List.map_map,list_sum_range]
  refine sum_congr rfl fun l hl' => ?_
  simp only [Function.comp_apply]
  rw [(cut20_ok (ht _ (get_row hl (mem_range.mp hl')))).2 n hn]; rfl
theorem wt_R (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {n : ℕ} (hn : n < 20) (P : ℕ → ℕ × ℕ) :
    wt ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) n = ∑ l ∈ range 1361, qd t l n := by
  unfold wt
  rw [List.map_map,list_sum_rangeN]
  refine sum_congr rfl fun l hl' => ?_
  simp only [Function.comp_apply]
  rw [(cut20_ok (ht _ (get_row hl (mem_range.mp hl')))).2 n hn]; rfl
theorem take_map (hl : 1361 ≤ t.length) : t.take 1361 = (List.range 1361).map fun l => t.getD l 0 := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  rw [List.getElem_take,List.getElem_map,List.getElem_range,List.getD_eq_getElem]
theorem zw_sum (hl : 1361 ≤ t.length) (n : ℕ) : zw t n = (if n = 0 then 2^104 else 0)+2*∑ l ∈ range 1361, qd t l n := by
  unfold zw; rw [take_map hl,List.map_map,list_sum_rangeN]; rfl
theorem prs_ok {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {P : ℕ → ℕ × ℕ} (hP : ∀ l < 1361, PN (f (P l))) :
    PrsOk f ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,by simp⟩
  · obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hx
    exact (cut20_ok (ht _ (get_row hl (List.mem_range.mp hl')))).1
  · obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hx
    exact hP l (List.mem_range.mp hl')
/-- packed points near the centre -/
def PtOk (pt : ℕ → ℕ × ℕ) (c : ℕ) : Prop := ∀ k, c-1361 ≤ k → k ≤ c+1361 → PN (p1 (pt k)) ∧ PN (p2 (pt k))
theorem sums_ok {ke : ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hp : PtOk pt c) (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*zw t (2*i)) :
    SumsOk (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) ke (zt t) where
  R1 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).1
  L1 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).1
  R2 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).2
  L2 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).2
  u0 := (hp _ (by omega) (by omega)).1
  u1 := (hp _ (by omega) (by omega)).2
  even := fun i hi => by
    have h₁ := wt_R ht hl (show 2*i < 20 by omega) fun l => pt (c+(l+1))
    have h₂ := wt_R ht hl (show 2*i < 20 by omega) fun l => pt (c-(l+1))
    have h₃ : (if 2*i = 0 then 2^104 else 0) = (if i = 0 then 2^104 else 0) := by
      by_cases h : i = 0
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]
    have h₄ : zw t (2*i) = (if i = 0 then 2^104 else 0)+wt (Rl t pt c) (2*i)+wt (Ll t pt c) (2*i) := by
      unfold Rl Ll; rw [zw_sum hl,h₁,h₂,h₃,two_mul,add_assoc]
    exact (hk i hi).trans (congrArg (fun x => N0*x) h₄)
  odd := fun i hi => (wt_R ht hl (by omega) fun l => pt (c+(l+1))).trans (wt_R ht hl (by omega) fun l => pt (c-(l+1))).symm
  z := fun n hn => by
    unfold zt; split_ifs
    · exact zw_le ht hn
    · positivity

/-- **a moment is a sum over the window** -/
theorem tot_win {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) {n : ℕ} (hn : n < 20) (v : ℝ) :
    tot f (f (pt c)) (Rl t pt c) (Ll t pt c) n v = ∑ j ∈ Win, Th t j n*val (f (pt (no c j))) v := by
  unfold tot Rl Ll
  rw [mo_R ht hl hn,mo_R ht hl hn,show (Win:Finset ℤ) = Icc (-((1361:ℕ):ℤ)) ((1361:ℕ):ℤ) from rfl,win_sum,Th_zero,no_zero,mul_sum]
  congr 1
  · split_ifs <;> simp
  congr 1
  · exact sum_congr rfl fun l _ => by rw [Th_pos,no_pos]
  · exact sum_congr rfl fun l h => by rw [Th_neg,no_neg (mem_range.mp h) hc]; ring
theorem zt_win (hl : 1361 ≤ t.length) (n : ℕ) : (zt t n:ℝ)/2^104 = ∑ j ∈ Win, Th t j n := by
  rw [show (Win:Finset ℤ) = Icc (-((1361:ℕ):ℤ)) ((1361:ℕ):ℤ) from rfl,win_sum,Th_zero,sum_congr rfl fun l _ => Th_pos l n,sum_congr rfl fun l _ => Th_neg l n,←mul_sum,←sum_div]
  unfold zt
  by_cases h : n%2 = 0
  · rw [if_pos h,zw_sum hl,(Nat.even_iff.mpr h).neg_one_pow]
    push_cast; split_ifs <;> field_simp <;> ring
  · rw [if_neg h,(Nat.odd_iff.mpr (by omega)).neg_one_pow,if_neg (by omega)]
    push_cast; ring

/-- centre, receiver minus centre, its packed square -/
noncomputable def yc (c : ℕ) : ℝ := ((c:ℝ)-8100)/135
noncomputable def be (B : ℕ → ℝ) (c : ℕ) (j : ℤ) : ℝ := B (no c j)-yc c
noncomputable def be2 (pt : ℕ → ℕ × ℕ) (B : ℕ → ℝ) (c : ℕ) (v : ℝ) (j : ℤ) : ℝ :=
  2^16/540^2*val (p2 (pt (no c j))) v-2*(yc c+60)*(B (no c j)+60)+(yc c+60)^2
variable {B : ℕ → ℝ} {v : ℝ}
theorem BX_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) {n : ℕ} (hn : n < 20) :
    BX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (4*c) (zt t) n v = ∑ j ∈ Win, Th t j n*be B c j := by
  unfold BX
  rw [tot_win ht hl hc hn,zt_win hl,sum_div,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hB j hj]; unfold be yc; push_cast; ring
theorem DX_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) {n : ℕ} (hn : n < 21) :
    DX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) n v = ∑ j ∈ Win, (if n = 20 then 0 else Th t j n*be2 pt B c v j) := by
  unfold DX
  by_cases h : n = 20
  · simp [h]
  simp only [if_neg h]
  rw [tot_win ht hl hc (by omega),tot_win ht hl hc (by omega),zt_win hl,sum_div,mul_sum,mul_sum,mul_sum,sum_div,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hB j hj]; unfold be2 yc; push_cast; ring
theorem shR_win {F : ℤ → ℕ → ℝ} {A : ℕ → ℝ} (h : ∀ i < 21, A i = ∑ j ∈ Win, F j i) {n : ℕ} (hn : n < 21) (k : ℕ) : shR A n k = ∑ j ∈ Win, shR (F j) n k := by
  unfold shR; split_ifs
  · simp
  · exact h _ (by omega)
theorem FC_win {b d z : ℤ → ℕ → ℝ} {A D Z : ℕ → ℝ} (h₁ : ∀ i < 20, A i = ∑ j ∈ Win, b j i) (h₂ : ∀ i < 21, D i = ∑ j ∈ Win, d j i)
    (h₃ : ∀ i, Z i = ∑ j ∈ Win, z j i) {n : ℕ} (hn : n < 20) : FC A D Z n = ∑ j ∈ Win, FC (b j) (d j) (z j) n := by
  have a₁ : shR A n 2 = ∑ j ∈ Win, shR (b j) n 2 := by
    unfold shR; split_ifs
    · simp
    · exact h₁ _ (by omega)
  unfold FC
  rw [a₁,shR_win h₂ (by omega : n < 21) 1,shR_win (fun i _ => h₃ i) (by omega : n < 21) 1,shR_win (fun i _ => h₃ i) (by omega : n < 21) 3,h₁ n hn,h₂ (n+1) (by omega)]
  simp only [mul_sum]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
theorem PC_win {b d z : ℤ → ℕ → ℝ} {A D Z : ℕ → ℝ} (h₁ : ∀ i < 20, A i = ∑ j ∈ Win, b j i) (h₂ : ∀ i < 21, D i = ∑ j ∈ Win, d j i)
    (h₃ : ∀ i, Z i = ∑ j ∈ Win, z j i) {n : ℕ} (hn : n < 20) : PC A D Z n = ∑ j ∈ Win, PC (b j) (d j) (z j) n := by
  have a₁ : shR A n 1 = ∑ j ∈ Win, shR (b j) n 1 := by
    unfold shR; split_ifs
    · simp
    · exact h₁ _ (by omega)
  unfold PC
  rw [a₁,shR_win (fun i _ => h₃ i) (by omega : n < 21) 2,h₂ n (by omega)]
  simp only [mul_sum]
  rw [←sum_add_distrib,←sum_sub_distrib]
/-- **the row polynomials are sums over the window** -/
theorem rows_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) (f₀ ξ : ℝ) :
    ∑ i ∈ range 20, FX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) i v*f₀*ξ^i = f₀*∑ j ∈ Win, fj (Th t j) (be B c j) (be2 pt B c v j) ξ ∧
    ∑ i ∈ range 20, PX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) i v*f₀*ξ^i = f₀*∑ j ∈ Win, pj (Th t j) (be B c j) (be2 pt B c v j) ξ := by
  unfold fj pj
  constructor
  · rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold FX
    rw [FC_win (fun i hi => BX_win ht hl hc hB hi) (fun i hi => DX_win ht hl hc hB hi) (fun i => zt_win hl i) (mem_range.mp hi),←sum_mul]; ring
  · rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold PX
    rw [PC_win (fun i hi => BX_win ht hl hc hB hi) (fun i hi => DX_win ht hl hc hB hi) (fun i => zt_win hl i) (mem_range.mp hi),←sum_mul]; ring

/-! ### The table -/
/-- same text as `PanPlan.TableOk` -/
def TabOk (rows : List ℕ) : Prop :=
  rows.length = 1601 ∧ ∀ l ≤ 1600, ∃ d : ℕ → ℕ, rows.getD l 0 = ∑ n ∈ Finset.range 24, d n*2^(256*n) ∧ (∀ n, d n ≤ 2^105) ∧
    ∑ n ∈ Finset.range 24, |(d n:ℝ)/2^104-Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤
      1e-23*Real.exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28
theorem tab_rowF {a : ℕ} (h : TabOk (a::t)) : 1361 ≤ t.length ∧ ∀ r ∈ t, RowF r := by
  have hl : t.length = 1600 := by have := h.1; rw [List.length_cons] at this; omega
  refine ⟨by omega,fun r hr => ?_⟩
  obtain ⟨l,hl',rfl⟩ := List.getElem_of_mem hr
  obtain ⟨d,h₁,h₂,-⟩ := h.2 (l+1) (by omega)
  refine ⟨d,?_,h₂⟩
  rw [←h₁,List.getD_cons_succ,List.getD_eq_getElem _ _ hl']
theorem tab_qd {a : ℕ} (h : TabOk (a::t)) {l : ℕ} (hl : l < 1361) {n : ℕ} (hn : n < 20) :
    |(qd t l n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial| ≤ 1e-23*Real.exp (-(((l+1:ℕ):ℝ)^2/36450)+((l+1:ℕ):ℝ)/540)+3e-28 := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h.2 (l+1) (by omega)
  rw [List.getD_cons_succ] at h₁
  have e : qd t l n = d n := by unfold qd; exact rowF_dg h₁ h₂ (by omega)
  rw [e]
  exact (single_le_sum (f:=fun n => |(d n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))).trans h₃
theorem Th_near {a : ℕ} (h : TabOk (a::t)) {j : ℤ} (hj : j ∈ Win) {n : ℕ} (hn : n < 20) :
    |Th t j n-Real.exp (-(8*((j:ℝ)/135/4)^2))*(((j:ℝ)/135/4)^n/n.factorial)| ≤ 1e-23*Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4)+3e-28 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = -((l:ℤ)+1) := ⟨(-j-1).toNat,by omega⟩
    have := tab_qd h (l:=l) (by omega) hn
    rw [Th_neg]
    have e : (((-((l:ℤ)+1):ℤ):ℝ)/135/4) = -(((l+1:ℕ):ℝ)/540) := by push_cast; ring
    have e' : |((-((l:ℤ)+1):ℤ):ℝ)/135|/4 = ((l+1:ℕ):ℝ)/540 := by
      have : ((-((l:ℤ)+1):ℤ):ℝ)/135 = -(((l+1:ℕ):ℝ)/135) := by push_cast; ring
      rw [this,abs_neg,abs_of_nonneg (by positivity)]; ring
    rw [e',e,neg_sq,neg_pow (((l+1:ℕ):ℝ)/540)]
    have k : (-1:ℝ)^n*((qd t l n:ℝ)/2^104)-Real.exp (-(8*(((l+1:ℕ):ℝ)/540)^2))*((-1)^n*(((l+1:ℕ):ℝ)/540)^n/n.factorial) =
      (-1)^n*((qd t l n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial) := by
      rw [show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring]; ring
    rw [k,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring]
    exact this
  · rw [Th_zero]
    have : (if n = 0 then (1:ℝ) else 0)-Real.exp (-(8*(((0:ℤ):ℝ)/135/4)^2))*((((0:ℤ):ℝ)/135/4)^n/n.factorial) = 0 := by
      cases n <;> simp
    rw [this,abs_zero]; positivity
  · obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = (l:ℤ)+1 := ⟨(j-1).toNat,by omega⟩
    have := tab_qd h (l:=l) (by omega) hn
    rw [Th_pos]
    have e : ((((l:ℤ)+1:ℤ):ℝ)/135/4) = ((l+1:ℕ):ℝ)/540 := by push_cast; ring
    have e' : |(((l:ℤ)+1:ℤ):ℝ)/135|/4 = ((l+1:ℕ):ℝ)/540 := by
      rw [abs_of_nonneg (by positivity)]; push_cast; ring
    rw [e',e,show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring,←mul_div_assoc]
    exact this
theorem Jd_of {a : ℕ} (h : TabOk (a::t)) {j : ℤ} (hj : j ∈ Win) {β β2 : ℝ} (hb : |β| ≤ 110) (hb' : |(j:ℝ)/135| ≤ 7.5 → |β| ≤ 21.1) (hs : |β2-β^2| ≤ 1.36e-15) :
    Jd ((j:ℝ)/135) (Th t j) β β2 := by
  have h0 := abs_nonneg ((j:ℝ)/135)
  refine ⟨R.win_t hj,fun n hn => (Th_near h hj hn).trans ?_,fun hf n hn => (Th_near h hj hn).trans ?_,hb,hb',hs⟩
  · have e₁ : Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4) ≤ 1.04 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (1/32:ℝ) by nlinarith [sq_nonneg (|(j:ℝ)/135|-1/4)])).trans ?_
      have := Real.exp_bound' (x:=1/32) (by norm_num) (by norm_num) (n:=2) (by norm_num)
      norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
    refine (add_le_add_left (mul_le_mul_of_nonneg_left e₁ (by norm_num)) _).trans (by norm_num)
  · have e₁ : Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4) ≤ 1e-6 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (-((26:ℕ):ℝ):ℝ) by push_cast; nlinarith)).trans ((R.exp_high 26).trans (by norm_num))
    refine (add_le_add_left (mul_le_mul_of_nonneg_left e₁ (by norm_num)) _).trans (by norm_num)
end PanD
end

/- Source module: DI -/
@[expose] public section

/-! Lane D, part I: all cells of a panel. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 Nd norm1 p1 p2 Rs Y1 Cr)

theorem nthD_getD {α : Type} (z : α) : ∀ (n : ℕ) (l : List α), Pan.nthD z l n = l.getD n z
  | 0, [] => rfl
  | 0, _::_ => rfl
  | _+1, [] => rfl
  | n+1, a::l => by rw [List.getD_cons_succ]; exact nthD_getD z n l
theorem nthL_getD : ∀ (n : ℕ) (l : List ℕ), Pan.nthL l n = l.getD n 0
  | 0, [] => rfl
  | 0, _::_ => rfl
  | _+1, [] => rfl
  | n+1, a::l => by rw [List.getD_cons_succ]; exact nthL_getD n l
/-- the test of a jump -/
noncomputable def jt (free : ℕ → Bool) (eJ J : ℕ) : Bool := gd (Nat.beq eJ 0) (norm1 eJ J) (free J)

variable {r : Rs} {nds : List Nd} {Ts : List ℕ} {shift : ℕ} {free : ℕ → Bool} {C : ℕ → Prop} {P Q : ℕ → ℕ → Prop}
/-- one cell, for every continuation -/
def StepOk (r : Rs) (nds : List Nd) (Ts : List ℕ) (shift : ℕ) (C : ℕ → Prop) (P Q : ℕ → ℕ → Prop) (i : ℕ) (h : Cr) (ce : List (List ℤ)) (p0 p1 : ℕ)
    (T' T S S' : List (List ℕ)) : Prop := ∀ k : ℕ → ℕ → Bool,
  (Pan.vals Ts shift h.c ce fun V => Pan.rowD r nds shift h.c h.eN h.eS h.st V p0 p1 S S' T T' k) = true → C i ∧ ∃ u v, k u v = true ∧ P i u ∧ Q i v
theorem rowsAllD_ok (hQ : ∀ i u, Q i u → u ≠ 0) (d : Cr) : ∀ (cr : List Cr) (cs : List (List (List ℤ))) (ps : List ℕ) (Ss : List (List (List ℕ))) (u i : ℕ),
    (∀ j < cr.length, StepOk r nds Ts shift C P Q (i+j) (cr.getD j d) (cs.getD j []) (ps.getD j 0) (ps.getD (j+1) 0) (Ss.getD j []) (Ss.getD (j+1) [])
      (Ss.getD (j+2) []) (Ss.getD (j+3) [])) →
    Pan.rowsAllD r nds Ts shift free cr cs ps Ss u = true →
    (∀ j < cr.length, C (i+j)) ∧ (u ≠ 0 → 0 < cr.length → ∃ u', P i u' ∧ jt free (cr.getD 0 d).eJ (Nat.sub (Nat.add u N0) u') = true) ∧
      ∀ j, j+1 < cr.length → ∃ a b, Q (i+j) a ∧ P (i+j+1) b ∧ jt free (cr.getD (j+1) d).eJ (Nat.sub (Nat.add a N0) b) = true
  | [], _, _, _, _, _, _, _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j),fun _ h => absurd h (Nat.lt_irrefl 0),fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | h::cr, [], _, _, _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, _::_, [], _, _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, _::_, _::_, [], _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, ce::cs, p0::ps, T'::Ss, u, i, H, hh => by
    have E : Pan.rowsAllD r nds Ts shift free (h::cr) (ce::cs) (p0::ps) (T'::Ss) u = Pan.vals Ts shift h.c ce fun V =>
      Pan.rowD r nds shift h.c h.eN h.eS h.st V p0 (Pan.nthL ps 0) (Pan.nthD [] Ss 1) (Pan.nthD [] Ss 2) (Pan.nthD [] Ss 0) T' fun u' v =>
          fc (Nat.sub (Nat.add u N0) u') fun J =>
          gd (gd (Nat.beq u 0) (jt free h.eJ J) true) false (Pan.rowsAllD r nds Ts shift free cr cs ps Ss v) := by cases h; rfl
    rw [E,nthL_getD,nthD_getD,nthD_getD,nthD_getD] at hh
    have H₀ := H 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero,add_zero,zero_add,List.getD_cons_succ] at H₀
    obtain ⟨hC,u',v,h₁,hP,hQ'⟩ := H₀ _ hh
    rw [fc_eq,gd_eq] at h₁
    have h₂ : (gd (Nat.beq u 0) (jt free h.eJ (Nat.sub (Nat.add u N0) u')) true) = true := by
      by_contra hc; rw [if_neg hc] at h₁; exact Bool.false_ne_true h₁
    rw [if_pos h₂] at h₁
    obtain ⟨a₁,a₂,a₃⟩ := rowsAllD_ok hQ d cr cs ps Ss v (i+1) (fun j hj => by
      have := H (j+1) (Nat.succ_lt_succ hj)
      simp only [List.getD_cons_succ] at this
      rw [show i+(j+1) = i+1+j by ring] at this; exact this) h₁
    refine ⟨fun j hj => ?_,fun hu _ => ⟨u',hP,?_⟩,fun j hj => ?_⟩
    · cases j with
      | zero => exact hC
      | succ j => rw [show i+(j+1) = i+1+j by ring]; exact a₁ j (Nat.lt_of_succ_lt_succ hj)
    · rw [gd_eq,if_neg (by intro hc; exact hu (Nat.eq_of_beq_eq_true hc))] at h₂; exact h₂
    · cases j with
      | zero =>
        obtain ⟨b,hb,hb'⟩ := a₂ (hQ _ _ hQ') (Nat.lt_of_succ_lt_succ hj)
        exact ⟨v,b,hQ',hb,hb'⟩
      | succ j =>
        obtain ⟨a,b,g₁,g₂,g₃⟩ := a₃ j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨a,b,by rw [show i+(j+1) = i+1+j by ring]; exact g₁,by rw [show i+(j+1)+1 = i+1+j+1 by ring]; exact g₂,g₃⟩
/-- a price is never the number 0 -/
theorem price_ne {u : ℕ} (hu : PN u) (h : |val u 0| < 2^19) : u ≠ 0 := by
  rintro rfl
  have : val 0 0 = -2^20 := by
    unfold val
    rw [sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb,mul_zero]) (fun h => absurd (mem_range.mpr (by norm_num)) h)]
    unfold dig; norm_num
  rw [this] at h; norm_num at h
/-- the test of a difference of two prices -/
theorem jump_norm {a b e : ℕ} (ha : PN a) (hb : PN b) {v : ℝ} (hv : |v| ≤ 1) (hd : |val a v-val b v| ≤ 2^20) (h : norm1 e (Nat.sub (Nat.add a N0) b) = true) :
    |val a v-val b v| ≤ e/2^104 := by
  have l := (Lin.of ha).add ((Lin.of hb).smul (-1))
  have key := norm1_lin (a:=a+N0) (b:=b) (f:=fun v => 2^104*(val a v-val b v)) h ((l.mono (by norm_num)).cast (by push_cast; ring : (a:ℤ)-b = _) |>.of_eq fun v => by push_cast; ring) (by push_cast; ring) hv
    (by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104)]; exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (by norm_num))
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104)] at key
  rw [le_div_iff₀ (by positivity)]; linarith
end PanD
end

/- Source module: DK -/
@[expose] public section

/-! Lane D, part K: the free cut. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 4000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 norm1 SC K5)

theorem Has.val {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : ∀ v : ℝ, |v| ≤ 1 → |PanD.val U v-f v| ≤ r := (has_val h).2
theorem At.has {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : At U f r) : Has U f r := by
  obtain ⟨⟨p,hp⟩,h⟩ := h
  exact ⟨p,hp,fun v hv => by rw [←hp.valD,abs_sub_comm]; exact h v hv⟩

/-- product with a constant -/
theorem mc_ok {q U : ℕ} {κ A B : ℝ} {f : ℝ → ℝ} {r : ℝ} (hq : |(q:ℝ)/2^104-κ| ≤ 1/2^104) (hq' : q ≤ 2^105) (hU : At U f r) (hκ : |κ| ≤ A) (hB : ∀ v : ℝ, |v| ≤ 1 → |val U v| ≤ B)
    (k : ℕ → Bool) : Pan.mc false q U k = false ∨ ∃ V, Pan.mc false q U k = k V ∧ At V (fun v => κ*f v) (A*r+B/2^104+24/2^104) := by
  have hq0 : |(q:ℤ)| ≤ 2^105 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hq'
  rcases red_lin Pan.rc4 false k (((Lin.of hU.1).smul q).mono ((mul_le_mul_of_nonneg_right hq0 (by positivity)).trans (by norm_num)))
    (a:=U*q+B4) (b:=N0*q) (by push_cast; ring) with h | ⟨V,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨V,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have g₁ := hU.2 v hv
  have g₂ := hB v hv
  (try dsimp only at g ⊢)
  rw [Int.cast_natCast] at g
  have e : val V v-κ*f v = (val V v-(q:ℝ)*(2^104*val U v)/2^(104+104))+(q/2^104-κ)*val U v+κ*(val U v-f v) := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g (b:=_) (d:=1/2^104*B) ?_)) (d:=A*r) ?_).trans (le_of_eq (by ring)))
  · rw [abs_mul]; exact mul_le_mul hq g₂ (abs_nonneg _) (by positivity)
  · rw [abs_mul]; exact mul_le_mul hκ g₁ (abs_nonneg _) ((abs_nonneg _).trans hκ)

set_option maxRecDepth 20000 in
theorem CA_eq : ((Pan.CA:ℕ):ℤ) = 2*(N0*N0)+Pan.B15 := by decide +kernel
set_option maxRecDepth 20000 in
theorem arg0_eq (p : ℕ) (k : ℕ → Bool) : Pan.arg false 0 p N0 k = red Pan.T15 Pan.M15 115 false (Nat.sub (p*p+N0*N0+Pan.CA) (N0*((p+N0)*2))) k := by
  unfold Pan.arg; rw [show Nat.shiftLeft (Nat.add p N0) 1 = (p+N0)*2 from Nat.shiftLeft_eq _ _]
  generalize red Pan.T15 Pan.M15 115 false = R; generalize Pan.CA = A; generalize N0 = n; exact congrArg (fun E => R E k) (Nat.sub_zero _)
theorem arg0_ok {p : ℕ} {ζ : ℝ → ℝ} (hp' : At p ζ (1/2^72)) (hζ : ∀ v : ℝ, |v| ≤ 1 → |ζ v| ≤ 2.2) (k : ℕ → Bool) : Pan.arg false 0 p N0 k = false ∨
    ∃ a, Pan.arg false 0 p N0 k = k a ∧ At a (fun v => (ζ v)^2/2048) (1/2^80) := by
  rw [arg0_eq]
  have hE : ((p*p+N0*N0+Pan.CA:ℕ):ℤ)-(N0*((p+N0)*2):ℕ) = ((p:ℤ)-N0)*((p:ℤ)-N0)+Pan.B15 := by
    rw [Nat.cast_add _ Pan.CA,CA_eq]; generalize (Pan.B15:ℤ) = B; push_cast; ring
  rcases red_mul Pan.rc15 false k (((Lin.of hp'.1).mul (Lin.of hp'.1)).mono (by norm_num)) (a:=p*p+N0*N0+Pan.CA) (b:=N0*((p+N0)*2)) hE with h | ⟨a,h,ha,ha'⟩
  · exact Or.inl h
  refine Or.inr ⟨a,h,ha,fun v hv => ?_⟩
  have g := (ha' v hv).trans (show ep 115 128 ≤ 1/2^84 by unfold ep; norm_num)
  have g₁ := hp'.2 v hv
  (try dsimp only at g g₁ ⊢)
  have g₂ := hζ v hv
  have g₃ : |val p v+ζ v| ≤ 5 := by
    have := abs_add_le (val p v-ζ v) (2*(ζ v))
    rw [show val p v-ζ v+2*(ζ v) = val p v+ζ v by ring,abs_mul,abs_two] at this
    have h₁ := g₁.trans (show (1:ℝ)/2^72 ≤ 1/2 by norm_num)
    linarith
  have e : val a v-(ζ v)^2/2048 = (val a v-2^104*val p v*(2^104*val p v)/2^(115+104))+(val p v-ζ v)*(val p v+ζ v)/2048 := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add g (d:=1/2^72*5/2048) ?_).trans (by norm_num))
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2048)]
  exact div_le_div_of_nonneg_right (mul_le_mul g₁ g₃ (abs_nonneg _) (by positivity)) (by norm_num)
theorem exp12_near {a : ℝ} (ha : |a| ≤ 1/2^8) : |Pan.hr a Pan.expW (1/479001600)-Real.exp (-a)| ≤ 1/2^100 := by
  have h := Real.exp_bound (x := -a) (n := 13) (by rw [abs_neg]; linarith [show (1:ℝ)/2^8 ≤ 1 by norm_num]) (by norm_num)
  have e : Pan.hr a Pan.expW (1/479001600) = ∑ m ∈ range 13, (-a)^m / (Nat.factorial m) := by
    simp [Pan.hr, Pan.expW, sum_range_succ, Nat.factorial]; ring
  rw [e,abs_sub_comm]; refine h.trans ?_
  have h2 : |(-a)|^13 ≤ (1/2^8)^13 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg]; exact ha) 13
  calc _ ≤ (1/2^8:ℝ)^13 * ((Nat.succ 13:ℕ) / ((Nat.factorial 13 : ℕ) * (13:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
/-- the exponential and the squarings -/
theorem sq10_ok {a : ℕ} {ζ : ℝ → ℝ} (ha : At a (fun v => (ζ v)^2/2048) (1/2^80)) (hζ : ∀ v : ℝ, |v| ≤ 1 → |ζ v| ≤ 2.2) (k : ℕ → Bool) :
    (Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = false ∨
    ∃ d, (Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60) := by
  have u := ep_n
  have u0 := ep_pos 104 120
  have hq0 : ∀ v : ℝ, |v| ≤ 1 → |(ζ v)^2/2048| ≤ 1/2^8 := fun v hv => by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2048)]
    have : (|ζ v|)^2 ≤ (11/5)^2 := pow_le_pow_left₀ (by positivity) (by linarith [hζ v hv]) 2
    linarith [show ((11:ℝ)/5)^2/2048 ≤ 1/2^8 by norm_num,div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2048)]
  refine Pan.hexp_ok false (Q:=fun b => b = false ∨ ∃ d, b = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60)) (Or.inl rfl) (ρ:=1/2^78) (δ:=1/2^104)
    ha.has (by positivity) (by norm_num) (fun v hv => (hq0 v hv).trans (by norm_num)) (by norm_num at u ⊢; linarith) (by positivity) Pan.expL_ok
    (Pan.exp12_ok.mono (by norm_num)) (fun v _ => by rw [abs_of_nonneg] <;> norm_num) fun Y hY _ => ?_
  have hY' : Has Y (fun v => Real.exp (-((ζ v)^2/2048))) (1/2^77) := by
    have := hY.at
    refine At.has ⟨this.1,fun v hv => ?_⟩
    exact (abs_sub_le _ _ _).trans ((add_le_add (this.2 v hv) (exp12_near (hq0 v hv))).trans (by norm_num))
  refine Pan.sqs_ok false (Q:=fun b => b = false ∨ ∃ d, b = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60)) (Or.inl rfl) (δ:=1/2^83) u 10 hY' (by positivity)
    (by norm_num) (fun v _ => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (ζ v); linarith)) fun Z hZ => ?_
  refine Or.inr ⟨Z,rfl,hZ.at.1,fun v hv => ?_⟩
  have := hZ.at.2 v hv
  (try dsimp only at this ⊢)
  rw [←Real.exp_nat_mul,show ((2^10:ℕ):ℝ)*-((ζ v)^2/2048) = -((ζ v)^2/2) by push_cast; ring] at this
  exact this.trans (by norm_num)
theorem K5_near : |(K5:ℝ)/2^104-1/5| ≤ 1/2^104 := by
  have c₁ : |(K5:ℝ)-2^104/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K5) (a:=2^104) (b:=5) (by decide +kernel) (by norm_num)
  rw [show (K5:ℝ)/2^104-1/5 = (K5-2^104/5)/2^104 by ring,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104)]
  exact div_le_div_of_nonneg_right c₁ (by positivity)
/-- the density by ten squarings -/
theorem dens_ok {P : ℕ} {ξ : ℝ → ℝ} (hP : Has P ξ (1/2^70)) (hξ : ∀ v : ℝ, |v| ≤ 1 → |ξ v| ≤ 11) (k : ℕ → Bool) :
    (Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = false ∨
    ∃ d, (Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = k d ∧
      At d (fun v => Real.exp (-((ξ v/5)^2/2))) (1/2^60) := by
  have hPv := Has.val hP
  have hPb : ∀ v : ℝ, |v| ≤ 1 → |val P v| ≤ 12 := fun v hv => by
    have := abs_sub_abs_le_abs_sub (val P v) (ξ v)
    have h₁ := (hPv v hv).trans (show (1:ℝ)/2^70 ≤ 1 by norm_num)
    linarith [hξ v hv]
  have hK : K5 ≤ 2^105 := by decide +kernel
  have hA : |(1/5:ℝ)| ≤ 1/5 := le_of_eq (abs_of_pos (by norm_num))
  have hζ : ∀ v : ℝ, |v| ≤ 1 → |ξ v/5| ≤ 2.2 := fun v hv => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]; linarith [hξ v hv]
  rcases mc_ok (A:=1/5) K5_near hK hP.at hA hPb
    (fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) with h | ⟨p,h,hp⟩
  · exact Or.inl h
  rw [h]
  have hp' : At p (fun v => ξ v/5) (1/2^72) := ⟨hp.1,fun v hv => by
    have := hp.2 v hv; (try dsimp only at this ⊢); rw [show 1/5*ξ v = ξ v/5 by ring] at this; exact this.trans (by norm_num)⟩
  rcases arg0_ok hp' hζ (fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) with h₁ | ⟨a,h₁,ha⟩
  · exact Or.inl h₁
  rw [h₁]
  exact sq10_ok ha hζ k

/-! ### The velocity of a straight cut -/
theorem dotI_zeros (d : ℕ) : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ) (k : ℕ → ℕ → Bool), (∀ c ∈ cs, c = 0) → Pan.dotI d cs Us P N k = k P N
  | [], _, _, _, _, _ => rfl
  | _::_, [], _, _, _, _ => rfl
  | c::cs, U::Us, P, N, k, h => by
    have hc : c = Int.ofNat 0 := h c List.mem_cons_self
    subst hc
    have e : Pan.dotI d (Int.ofNat 0::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft 0 104) d) fun c =>
          fc (Nat.add P (Nat.mul U c)) fun P => fc (Nat.add N (Nat.mul N0 c)) fun N => Pan.dotI d cs Us P N k := rfl
    rw [e,fc_eq,fc_eq,fc_eq]
    have z : Nat.div (Nat.shiftLeft 0 104) d = 0 := by rw [show Nat.shiftLeft 0 104 = 0 from by rw [show Nat.shiftLeft 0 104 = 0*2^104 from Nat.shiftLeft_eq _ _,zero_mul]]; exact Nat.zero_div d
    rw [z]
    exact dotI_zeros d cs Us P N k fun c hc => h c (List.mem_cons_of_mem _ hc)
theorem dotI_two (d : ℕ) (c₀ c₁ : ℤ) (cs : List ℤ) (U₀ U₁ : ℕ) (Us : List ℕ) (P N : ℕ) (k : ℕ → ℕ → Bool) (h : ∀ c ∈ cs, c = 0) :
    Pan.dotI d (c₀::c₁::cs) (U₀::U₁::Us) P N k = Pan.dotI d [c₀,c₁] [U₀,U₁] P N k := by
  have e : ∀ (c : ℤ) (cs : List ℤ) (U : ℕ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (cs : List ℤ) (Us : List ℕ), Pan.dotI d (c::cs) (U::Us) P N k = Pan.dotI d cs Us P' N' k := by
    intro c _ U _ P N
    cases c with
    | ofNat c => 
      refine ⟨Nat.add P (Nat.mul U (Nat.div (Nat.shiftLeft c 104) d)),Nat.add N (Nat.mul N0 (Nat.div (Nat.shiftLeft c 104) d)),fun cs Us => ?_⟩
      have e : Pan.dotI d (Int.ofNat c::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft c 104) d) fun c =>
          fc (Nat.add P (Nat.mul U c)) fun P => fc (Nat.add N (Nat.mul N0 c)) fun N => Pan.dotI d cs Us P N k := rfl
      rw [e,fc_eq,fc_eq,fc_eq]
    | negSucc c => 
      refine ⟨Nat.add P (Nat.mul N0 (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d)),Nat.add N (Nat.mul U (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d)),fun cs Us => ?_⟩
      have e : Pan.dotI d (Int.negSucc c::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d) fun c =>
          fc (Nat.add P (Nat.mul N0 c)) fun P => fc (Nat.add N (Nat.mul U c)) fun N => Pan.dotI d cs Us P N k := rfl
      rw [e,fc_eq,fc_eq,fc_eq]
  obtain ⟨P₁,N₁,h₁⟩ := e c₀ [] U₀ [] P N
  obtain ⟨P₂,N₂,h₂⟩ := e c₁ [] U₁ [] P₁ N₁
  rw [h₁,h₁,h₂,h₂,dotI_zeros d cs Us _ _ k h]; rfl
theorem vel_ok {c₀ c₁ : ℤ} {cs : List ℤ} (h : ∀ c ∈ cs, c = 0) (h₀ : |c₀| ≤ 8*SC) (h₁ : |c₁| ≤ 2*SC) (Us : List ℕ) (k : ℕ → Bool) :
    Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = false ∨ ∃ w, Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = k w ∧ At w (fun _ => (c₁:ℝ)/SC) (1/2^82) := by
  have E : Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = Pan.comb false [N0,Pan.one] 0 0 [c₀,c₁] k := dotI_two _ _ _ _ _ _ _ _ _ _ h
  rw [E]
  have hN : Has N0 (fun _ => 0) 0 := (pn_N0.has).congr fun v _ => (val_N0 v).symm
  have hs : (0:ℝ) < SC := by norm_num [show SC = 800000000000000000000 from rfl]
  have ic1 : ∀ c : ℤ, ∀ n : ℕ, |c| ≤ n*SC → |Pan.ic SC c| ≤ (n+1)*2^104 := by
    intro c n hc
    have a := Pan.ic_err SC (by decide +kernel) c
    have b : |(c:ℝ)/SC| ≤ n := by
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; exact_mod_cast hc
    have c' : |((Pan.ic SC c:ℤ):ℝ)/2^104| ≤ (n:ℝ)+1 := by
      have := abs_sub_abs_le_abs_sub (((Pan.ic SC c:ℤ):ℝ)/2^104) ((c:ℝ)/SC)
      rw [abs_sub_comm] at a
      have := a.trans (show (1:ℝ)/2^104 ≤ 1 by norm_num)
      linarith
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),div_le_iff₀ (by positivity)] at c'
    exact_mod_cast c'
  rcases Pan.comb_ok false (r:=0) le_rfl [c₀,c₁] (Us:=[N0,Pan.one]) (fs:=[fun _ => 0,fun _ => 1]) (.cons ⟨hN,fun v _ => by simp⟩ (.cons ⟨Pan.one_ok,fun v _ => by simp⟩ .nil)) (by
      have a := ic1 c₀ 8 (by exact_mod_cast h₀)
      have b := ic1 c₁ 2 (by exact_mod_cast h₁)
      show ([c₀,c₁].map fun c => |Pan.ic SC c|).sum ≤ _
      rw [List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,List.sum_nil]
      push_cast at a b; linarith [show ((8:ℤ)+1)*2^104+((2+1)*2^104+0) ≤ 2^129 by norm_num]) k with h | ⟨w,h,hw⟩
  · exact Or.inl h
  refine Or.inr ⟨w,h,hw.at.1,fun v hv => ?_⟩
  have := hw.at.2 v hv
  simp only [Pan.lc] at this
  rw [show (c₀:ℝ)/SC*0+((c₁:ℝ)/SC*1+0) = c₁/SC by ring] at this
  refine this.trans ?_
  have u := ep_n
  norm_num at u ⊢; linarith

/-! ### The difference of the prices: no truncation -/
/-- if the difference were truncated, the product test would force the first factor to be nearly constant -/
theorem no_trunc {f : ℕ} (hf : PN f) (hv : 1/2^50 ≤ |val f 1-val f 0|) (k : ℕ → Bool) : Pan.mrw false f 0 k = false := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨ν,n₀,n₁,n₂,-⟩ := lin_N0
  have hν : ∀ j < 24, ν.coeff j = 2^124 := by
    -- the coefficients are determined by the number
    have hz : ∑ i ∈ range 24, (ν.coeff i-2^124)*(2^256)^i = 0 := by
      simp only [sub_mul,sum_sub_distrib]
      rw [←N0_sum,n₂,pkz,Pan.eval_eq (n:=24) (by norm_num) n₀]; ring
    intro j hj
    have := digits_zero (B:=2^256) (by positivity) 24 _ (fun i _ => lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (n₁ i) (le_of_eq (abs_of_pos (by positivity))))) (by norm_num)) hz j hj
    linarith
  have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
  have hE : ((Nat.sub (Nat.add (Nat.mul f 0) Pan.C4w) (Nat.mul N0 (Nat.add f 0)):ℕ):ℤ) = pkz (-(p*ν))+Pan.B4w := by
    have h₁ : pkz (-(p*ν))+Pan.B4w = ((f*0+Pan.C4w:ℕ):ℤ)-(N0*(f+0):ℕ) := by
      rw [Nat.cast_add,e₁]; simp only [pkz,eval_neg,eval_mul]
      have a : eval (2^256) p = (f:ℤ)-N0 := by have := hp.eq; rw [pkz] at this; linarith
      have b : eval (2^256) ν = (N0:ℤ) := n₂.symm
      rw [a,b]; push_cast; ring
    have h₂ := Pan.bias_pos Pan.rc4w.hB (q:=-(p*ν)) (fun k hk => by rw [coeff_neg,Pan.mul_coeff_zero hp.deg n₀ k hk,neg_zero])
      (fun k => by rw [coeff_neg,abs_neg]; exact (Pan.mul_coeff_abs hp.deg hp.coeff_abs n₁ k).trans (by norm_num))
    rw [h₁] at h₂ ⊢
    exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp h₂)
  rcases Pan.red_ok Pan.rc4w.hT Pan.rc4w.hM Pan.rc4w.hB Pan.rc4w.hs Pan.rc4w.ht (z:=false) (k:=k) (fun k hk => by rw [coeff_neg,Pan.mul_coeff_zero hp.deg n₀ k hk,neg_zero])
      (fun k => by rw [coeff_neg,abs_neg]; exact (Pan.mul_coeff_abs hp.deg hp.coeff_abs n₁ k).trans (by norm_num)) hE with h | ⟨U,q,-,-,-,h⟩
  · exact h
  exfalso
  have h₁ := h 24 le_rfl
  have h₂ : (p*ν).coeff 24 = 2^124*∑ i ∈ range 23, p.coeff (i+1) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*ν.coeff j),sum_range_succ,hp.deg 24 le_rfl,zero_mul,add_zero,
      show 24 = 23+1 from rfl,sum_range_succ',Nat.sub_zero,n₀ (23+1) le_rfl,mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; rw [hν _ (by omega)]; ring
  rw [coeff_neg,abs_neg,h₂,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^124)] at h₁
  have h₃ : |∑ i ∈ range 23, p.coeff (i+1)| ≤ 2^12 := by
    have : (2:ℤ)^136 = 2^124*2^12 := by norm_num
    rw [this] at h₁; exact le_of_mul_le_mul_left h₁ (by positivity)
  have h₄ : val f 1-val f 0 = (∑ i ∈ range 23, p.coeff (i+1):ℤ)/2^104 := by
    rw [hp.valD,hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,sum_range_succ',sum_range_succ' _ 23]
    push_cast; simp; ring
  rw [h₄,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),le_div_iff₀ (by positivity)] at hv
  have h₅ : |((∑ i ∈ range 23, p.coeff (i+1):ℤ):ℝ)| ≤ 2^12 := by exact_mod_cast h₃
  have := hv.trans h₅
  norm_num at this
/-- a product with a difference of two packed numbers -/
theorem mrw_diff {f a b : ℕ} (hf : PN f) (ha : PN a) (hb : PN b) (hv : 1/2^50 ≤ |val f 1-val f 0|) (k : ℕ → Bool) :
    Pan.mrw false f (Nat.sub (Nat.add a N0) b) k = false ∨ ∃ U, Pan.mrw false f (Nat.sub (Nat.add a N0) b) k = k U ∧ At U (fun v => val f v*(val a v-val b v)) (1/2^67) := by
  by_cases hab : b ≤ a+N0
  · have hU : ((Nat.sub (Nat.add a N0) b:ℕ):ℤ) = a+N0-b := by rw [show Nat.sub (Nat.add a N0) b = a+N0-b from rfl,Nat.cast_sub hab]; push_cast; ring
    generalize Nat.sub (Nat.add a N0) b = J at *
    have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
    have l := (Lin.of hf).mul ((Lin.of ha).add ((Lin.of hb).smul (-1)))
    rcases red_mul Pan.rc4w false k (l.mono (by norm_num)) (a:=f*J+Pan.C4w) (b:=N0*(f+J)) (by
      rw [Nat.cast_add,e₁]; push_cast; rw [hU]; ring) with h | ⟨U,h,h',h₀⟩
    · exact Or.inl h
    refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
    refine le_of_eq_of_le (congrArg abs ?_) ((h₀ v hv).trans ep_v)
    push_cast; field_simp; (try ring)
  · left
    rw [show Nat.sub (Nat.add a N0) b = 0 from Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)]
    exact no_trunc hf hv k
/-- a number with small digits is packed -/
theorem pn_small {G : ℕ} (h : G < 2^6144) (hd : ∀ n < 24, |dig G n| ≤ 1) : PN G := by
  set d : ℕ → ℤ := fun i => ((G/2^(256*i)%2^256:ℕ):ℤ)-2^124 with hd'
  have hb : ∀ i < 24, |d i| ≤ 2^104 := fun i hi => by
    have := hd i hi
    unfold dig at this
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),div_le_iff₀ (by positivity),one_mul] at this
    simp only [hd']; exact_mod_cast this
  have hc : ∀ k, (∑ i ∈ range 24, C (d i)*X^i:ℤ[X]).coeff k = if k < 24 then d k else 0 := by
    intro k; simp [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine ⟨∑ i ∈ range 24, C (d i)*X^i,fun k hk => by rw [hc,if_neg (by omega)],fun k => ?_,fun k => ?_,?_⟩
  · rw [hc]; split_ifs with hk
    · have := (abs_le.mp (hb k hk)).1; linarith [show (2:ℤ)^104 ≤ 2^124 by norm_num]
    · norm_num
  · rw [hc]; split_ifs with hk
    · have := (abs_le.mp (hb k hk)).2; linarith [show (2:ℤ)^104 < 2^124 by norm_num]
    · norm_num
  · rw [N0_sum]
    simp only [pkz,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [←sum_add_distrib]
    have := digits_sum (B:=2^256) (by positivity) 24 G (by rw [←pow_mul]; exact h)
    conv_lhs => rw [this]
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => by simp only [hd']; rw [Nat.cast_mul,Nat.cast_pow,←pow_mul 2 256 i]; push_cast; ring

/-- the chain of tests of the free cut -/
noncomputable def chW (P kr e G J : ℕ) (w : ℕ) : Bool :=
  Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h fun d =>
    Pan.mrw false d w fun f => Pan.mrw false f J fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)
theorem freeG_eq (x : ℕ) (Ts : List ℕ) (cut : List ℤ) (p kr e G J : ℕ) : ∃ Us, Pan.freeG x Ts cut p kr e G J = Pan.comb false (N0::Pan.one::Us) 0 0 cut (chW p kr e G J) := by
  refine ⟨Pan.ders x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) Pan.one N0 [],?_⟩
  unfold Pan.freeG
  exact fL_eq _ _ _
/-- **the free cut** -/
theorem freeG_ok {x P kr e G a b : ℕ} {Ts : List ℕ} {c₀ c₁ : ℤ} {cs : List ℤ} {ξ : ℝ → ℝ} {κ : ℝ} (h : ∀ c ∈ cs, c = 0) (h₀ : |c₀| ≤ 8*SC) (h₁ : |c₁| ≤ 2*SC)
    (hP : Has P ξ (1/2^70)) (hξ : ∀ v : ℝ, |v| ≤ 1 → |ξ v| ≤ 11) (hkr : |(kr:ℝ)/2^104-κ| ≤ 1/2^104) (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (ha : PN a) (hb : PN b) (hJ : ∀ v : ℝ, |v| ≤ 1 → |val a v-val b v| ≤ 2^9)
    (hv : 1/2^40 ≤ |Real.exp (-((ξ 1/5)^2/2))*(c₁/SC)-Real.exp (-((ξ 0/5)^2/2))*(c₁/SC)|) (hG : G < 2^6144) (hG' : ∀ n < 24, |dig G n| ≤ 1e-6)
    (ht : Pan.freeG x Ts (c₀::c₁::cs) P kr e G (Nat.sub (Nat.add a N0) b) = true) {v : ℝ} (hv' : |v| ≤ 1) :
    |κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))-val G v| ≤ e/2^104+1/2^47 := by
  obtain ⟨Us,hU⟩ := freeG_eq x Ts (c₀::c₁::cs) P kr e G (Nat.sub (Nat.add a N0) b)
  rw [hU] at ht
  rcases vel_ok h h₀ h₁ Us (chW P kr e G (Nat.sub (Nat.add a N0) b)) with h₂ | ⟨w,h₂,hw⟩
  · rw [h₂] at ht; exact absurd ht Bool.false_ne_true
  rw [h₂] at ht
  unfold chW at ht
  rcases dens_ok hP hξ (fun d => Pan.mrw false d w fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₃ | ⟨d,h₃,hd⟩
  · exact absurd (h₃.symm.trans ht) Bool.false_ne_true
  replace ht := h₃.symm.trans ht
  have hω : |(c₁:ℝ)/SC| ≤ 2 := by
    have hs : (0:ℝ) < SC := by norm_num [show SC = 800000000000000000000 from rfl]
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; exact_mod_cast h₁
  have hE : ∀ u : ℝ, |Real.exp (-((ξ u/5)^2/2))| ≤ 1 := fun u => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (ξ u/5); linarith)
  have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
  -- density times velocity
  have hf : ∃ f, At f (fun v => Real.exp (-((ξ v/5)^2/2))*(c₁/SC)) (1/2^58) ∧ (Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) = true := by
    rcases red_mul Pan.rc4w false (fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G))
      (((Lin.of hd.1).mul (Lin.of hw.1)).mono (by norm_num)) (a:=d*w+Pan.C4w) (b:=N0*(d+w)) (by rw [Nat.cast_add,e₁]; push_cast; ring) with h₄ | ⟨f,h₄,hf,hf'⟩
    · have : Pan.mrw false d w (fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) = false := h₄
      rw [this] at ht; exact absurd ht Bool.false_ne_true
    refine ⟨f,⟨hf,fun u hu => ?_⟩,h₄.symm.trans ht⟩
    have g := (hf' u hu).trans ep_v
    have g₁ := hd.2 u hu
    have g₂ := hw.2 u hu
    (try dsimp only at g g₁ g₂ ⊢)
    have g₃ : |val w u| ≤ 3 := by
      have := abs_sub_abs_le_abs_sub (val w u) ((c₁:ℝ)/SC)
      have := g₂.trans (show (1:ℝ)/2^82 ≤ 1 by norm_num)
      linarith
    have ee : val f u-Real.exp (-((ξ u/5)^2/2))*(c₁/SC) = (val f u-2^104*val d u*(2^104*val w u)/2^(104+104))+(val d u-Real.exp (-((ξ u/5)^2/2)))*val w u
        +Real.exp (-((ξ u/5)^2/2))*(val w u-c₁/SC) := by field_simp; (try ring)
    rw [ee]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g (d:=1/2^60*3) ?_)) (d:=1*(1/2^82)) ?_).trans (by norm_num))
    · rw [abs_mul]; exact mul_le_mul g₁ g₃ (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul (hE u) g₂ (abs_nonneg _) (by norm_num)
  obtain ⟨f,hf,ht⟩ := hf
  have hvar : 1/2^50 ≤ |val f 1-val f 0| := by
    have g₁ := hf.2 1 (by norm_num)
    have g₂ := hf.2 0 (by norm_num)
    (try dsimp only at g₁ g₂)
    generalize Real.exp (-((ξ 1/5)^2/2))*((c₁:ℝ)/SC) = A at *
    generalize Real.exp (-((ξ 0/5)^2/2))*((c₁:ℝ)/SC) = B at *
    have : |A-B| ≤ |val f 1-val f 0|+(1/2^58+1/2^58) := by
      rw [show A-B = (val f 1-val f 0)+(-(val f 1-A)+(val f 0-B)) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ?_ g₂)))
      rw [abs_neg]; exact g₁
    have h' := hv.trans this
    norm_num at h' ⊢; linarith
  rcases mrw_diff hf.1 ha hb hvar (fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₅ | ⟨U,h₅,hU⟩
  · exact absurd (h₅.symm.trans ht) Bool.false_ne_true
  replace ht := h₅.symm.trans ht
  have hfb : ∀ u : ℝ, |u| ≤ 1 → |val f u| ≤ 3 := fun u hu => by
    have g₁ := hf.2 u hu
    (try dsimp only at g₁)
    have := abs_sub_abs_le_abs_sub (val f u) (Real.exp (-((ξ u/5)^2/2))*(c₁/SC))
    have g₂ : |Real.exp (-((ξ u/5)^2/2))*((c₁:ℝ)/SC)| ≤ 1*2 := by rw [abs_mul]; exact mul_le_mul (hE u) hω (abs_nonneg _) (by norm_num)
    have := g₁.trans (show (1:ℝ)/2^58 ≤ 1 by norm_num)
    linarith
  have hUb : ∀ u : ℝ, |u| ≤ 1 → |val U u| ≤ 2^11 := fun u hu => by
    have g₁ := hU.2 u hu
    (try dsimp only at g₁)
    have := abs_sub_abs_le_abs_sub (val U u) (val f u*(val a u-val b u))
    have g₂ : |val f u*(val a u-val b u)| ≤ 3*2^9 := by rw [abs_mul]; exact mul_le_mul (hfb u hu) (hJ u hu) (abs_nonneg _) (by norm_num)
    have := g₁.trans (show (1:ℝ)/2^67 ≤ 1 by norm_num)
    first | linarith | (norm_num only at g₂ ⊢; linarith)
  have hkr' : kr ≤ 2^105 := by
    have a₁ := (abs_le.mp hkr).2
    have a₂ : (kr:ℝ)/2^104 ≤ 1+1/2^104 := by linarith [hκ.2]
    rw [div_le_iff₀ (by positivity)] at a₂
    have : (kr:ℝ) ≤ 2^105 := a₂.trans (by norm_num)
    exact_mod_cast this
  rcases mc_ok (A:=1) (B:=2^11) hkr hkr' hU (by rw [abs_of_nonneg hκ.1]; exact hκ.2) hUb (fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₆ | ⟨F,h₆,hF⟩
  · exact absurd (h₆.symm.trans ht) Bool.false_ne_true
  replace ht := h₆.symm.trans ht
  have hGp := pn_small hG fun n hn => (hG' n hn).trans (by norm_num)
  have g₁ := hF.2 v hv'
  have g₂ := hf.2 v hv'
  have g₃ := hJ v hv'
  (try dsimp only at g₁ g₂)
  -- main estimate for the last value
  have m₁ : |val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))| ≤ 1/2^47 := by
    have ee : val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v)) = (val F v-κ*(val f v*(val a v-val b v)))
        +κ*((val f v-Real.exp (-((ξ v/5)^2/2))*(c₁/SC))*(val a v-val b v)) := by ring
    rw [ee]
    refine (abs_add_le _ _).trans ((add_le_add g₁ (d:=1*(1/2^58*2^9)) ?_).trans (by norm_num))
    rw [abs_mul,abs_mul,abs_of_nonneg hκ.1]
    exact mul_le_mul hκ.2 (mul_le_mul g₂ g₃ (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
  have m₂ : |val F v-val G v| ≤ e/2^104 := by
    refine jump_norm hF.1 hGp hv' ?_ ht
    have q₁ : |val F v| ≤ 2^12 := by
      have t := abs_sub_abs_le_abs_sub (val F v) (κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v)))
      have t₁ := m₁.trans (show (1:ℝ)/2^47 ≤ 1 by norm_num)
      have t₂ : |κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))| ≤ 1*(1*2*2^9) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hκ.1]
        exact mul_le_mul hκ.2 (mul_le_mul (mul_le_mul (hE v) hω (abs_nonneg _) (by norm_num)) g₃ (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      first | linarith | (norm_num only at t₂ ⊢; linarith)
    have q₂ : |val G v| ≤ 1 := by
      unfold val
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1e-6:ℝ)) fun n hn => ?_).trans (by rw [sum_const,card_range]; norm_num))
      rw [abs_mul]
      exact (mul_le_mul (hG' n (mem_range.mp hn)) (ev_bound hv' n) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    exact (abs_sub _ _).trans ((add_le_add q₁ q₂).trans (by norm_num))
  rw [show κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))-val G v = (val F v-val G v)-(val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))) by ring]
  exact (abs_sub _ _).trans (add_le_add m₂ m₁)
end PanD
end

/- Source module: GB -/
@[expose] public section

/-! Lane D, glue B: the exact rows of the family. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0)
open PanD (yc no be be2 Th Rl Ll zt FX PX TabOk RowF)
open PanD.R (Win uf φF φP Nr Rw fj pj)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff StripData rowPart retained135 grid135 forceFactor lossFactor)
open Wits.Gaussian.V13.Flow (gauss)

theorem gauss_uf (z : ℝ) : gauss z = uf*exp (-(z^2/2)) := by
  unfold gauss uf Wits.Gaussian.unitFactor; rw [one_div]
theorem part_true (h : ℝ → ℝ) (y₀ o t : ℝ) : rowPart true h (y₀+o) (y₀+t) = uf*φF t o (h (y₀+t)-y₀) := by
  unfold rowPart φF; rw [if_pos rfl,gauss_uf,show y₀+t-(y₀+o) = t-o by ring]; unfold forceFactor; ring_nf
theorem part_false (h : ℝ → ℝ) (y₀ o t : ℝ) : rowPart false h (y₀+o) (y₀+t) = uf*φP t o (h (y₀+t)-y₀) := by
  unfold rowPart φP; rw [if_neg (by simp),gauss_uf,show y₀+t-(y₀+o) = t-o by ring]; unfold lossFactor; ring

theorem yc_abs {c : ℕ} (hc : 2000 ≤ c ∧ c ≤ 14200) : |yc c| ≤ 45.2 := by
  have h₁ : (2000:ℝ) ≤ c := by exact_mod_cast hc.1
  have h₂ : (c:ℝ) ≤ 14200 := by exact_mod_cast hc.2
  unfold PanD.yc
  rw [abs_le]; constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
/-- **the integral against the sum over the window** -/
theorem row_int {m : ℕ} {g : Family (m+1)} (cl : StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2) (fun p => g.r p.1 (ruleNode p.2)))
    (hg : ∀ y, |g.grid y| ≤ 45) {u o : ℝ} {c : ℕ} (hc : 2000 ≤ c ∧ c ≤ 14200) (hu : |u| ≤ 45) (ho : |o| ≤ 0.2701) (e : u = yc c+o) :
    |∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) o (g.grid (yc c+(j:ℝ)/135)-yc c))-∫ y, rowPart true g.grid u y| ≤ 1.1e-15 ∧
    |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) o (g.grid (yc c+(j:ℝ)/135)-yc c))-∫ y, rowPart false g.grid u y| ≤ 1.1e-15 := by
  classical
  have key : ∀ q : Bool, (∑ k ∈ retained135, rowPart q g.grid u (grid135 k))/135 = ∑ j ∈ Icc (-(c:ℤ)) (16200-c), 1/135*rowPart q g.grid u (yc c+(j:ℝ)/135) := fun q => by
    rw [sum_div]
    refine sum_bij' (fun k _ => k-((c:ℤ)-8100)) (fun j _ => j+((c:ℤ)-8100)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := mem_Icc.mp hk; refine mem_Icc.mpr ?_; (try dsimp only); omega
    · intro k hk; have := mem_Icc.mp hk; refine mem_Icc.mpr ?_; (try dsimp only); omega
    · intro k _; ring
    · intro k _; ring
    · intro k _
      have : grid135 k = yc c+((k-((c:ℤ)-8100):ℤ):ℝ)/135 := by unfold PanD.yc grid135; push_cast; ring
      rw [this]; ring
  have hsub : Win ⊆ Icc (-(c:ℤ)) (16200-c) := fun j hj => by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have out := PanD.R.outside (S:=Icc (-(c:ℤ)) (16200-c) \ Win) (g:=fun j => g.grid (yc c+(j:ℝ)/135)-yc c) (fun j hj => (mem_sdiff.mp hj).2) ho (fun j _ =>
    (abs_sub _ _).trans ((add_le_add (hg _) (yc_abs hc)).trans (by norm_num)))
  have fin : ∀ {q : Bool} {f : ℤ → ℝ}, (∀ j : ℤ, rowPart q g.grid u (yc c+(j:ℝ)/135) = f j) → |∑ j ∈ Icc (-(c:ℤ)) (16200-c) \ Win, 1/135*f j| ≤ 1e-15 →
      |∑ j ∈ Win, 1/135*f j-∫ y, rowPart q g.grid u y| ≤ 1.1e-15 := fun {q f} hf ho => by
    have a := g.grid_mesh cl hu q
    rw [key q,←sum_sdiff hsub] at a
    simp only [hf] at a
    generalize ∑ j ∈ Icc (-(c:ℤ)) (16200-c) \ Win, 1/135*f j = A at *
    generalize ∑ j ∈ Win, 1/135*f j = B at *
    generalize ∫ y, rowPart q g.grid u y = C at *
    rw [show B-C = (A+B-C)-A by ring]
    exact (abs_sub _ _).trans ((add_le_add a.le ho).trans (by norm_num))
  exact ⟨fin (fun j => by rw [e]; exact part_true _ _ _ _) out.1,fin (fun j => by rw [e]; exact part_false _ _ _ _) out.2⟩

/-! ### The receiver on the whole mesh of a panel -/
variable {m : ℕ} {D : Desc m}
structure Pts (D : Desc m) (pt : ℕ → ℕ × ℕ) (B : ℕ → ℝ → ℝ) : Prop where
  first : ∀ k, D.K 0 ≤ k → k < D.K (m+2) → Has (pt k).1 (fun v => 540*(B k v+60)) 0
  second : ∀ k, D.K 0 ≤ k → k < D.K (m+2) → Has (pt k).2 (fun v => (540*(B k v+60))^2/2^16) 6e-15
  range : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → |B k v| ≤ 64
  close : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → |(D.F v).grid (mesh k)-mesh k| ≤ 12
  near : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
    gauss (mesh k-(D.F v).r i z)*|B k v-(D.F v).grid (mesh k)| ≤ 1.6e-15*exp (-|mesh k-(D.F v).r i z|)+D.κ
/-- positions of the centres -/
structure Pos (D : Desc m) : Prop where
  left : 2000 ≤ D.c 0
  right : D.c m ≤ 14200
  gaps : ∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
theorem Pos.mono (h : Pos D) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : D.c a ≤ D.c b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h' | h'
    · exact (ih (by omega) (by omega)).trans (by have := (h.gaps b (by omega)).1; omega)
    · rw [show a = b+1 by omega]
theorem c_val (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem Pos.C (h : Pos D) (i : Fin (m+1)) : D.c 0 ≤ D.C i ∧ D.C i ≤ D.c m := by
  rw [←c_val]; exact ⟨h.mono (Nat.zero_le _) (by omega),h.mono (by omega) le_rfl⟩
theorem Pos.rng (h : Pos D) (i : Fin (m+1)) : 2000 ≤ D.C i ∧ D.C i ≤ 14200 := ⟨h.left.trans (h.C i).1,(h.C i).2.trans h.right⟩
theorem Pos.win (h : Pos D) (i : Fin (m+1)) {k : ℕ} (h₁ : D.C i-1361 ≤ k) (h₂ : k ≤ D.C i+1361) : D.K 0 ≤ k ∧ k < D.K (m+2) := by
  have a := h.C i
  have b := h.left
  unfold Desc.K; rw [if_pos rfl,if_neg (by omega),if_neg (by omega)]; omega
theorem no_win {c : ℕ} (hc : 2000 ≤ c) {j : ℤ} (hj : j ∈ Win) : c-1361 ≤ no c j ∧ no c j ≤ c+1361 ∧ mesh (no c j) = yc c+(j:ℝ)/135 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  unfold PanD.no
  refine ⟨by omega,by omega,?_⟩
  have : ((((c:ℤ)+j).toNat:ℕ):ℝ) = (c:ℝ)+j := by
    have h : ((((c:ℤ)+j).toNat:ℕ):ℤ) = (c:ℤ)+j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  unfold mesh PanD.yc; rw [this]; ring
theorem p1_eq (p : ℕ × ℕ) : p1 p = p.1 := by cases p; rfl
theorem p2_eq (p : ℕ × ℕ) : p2 p = p.2 := by cases p; rfl

/-- receiver minus centre at the mesh -/
def ga (D : Desc m) (i : Fin (m+1)) (v : ℝ) (j : ℤ) : ℝ := (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)
variable {pt : ℕ → ℕ × ℕ} {B : ℕ → ℝ → ℝ} {t : List ℕ} {v : ℝ}
theorem sig_eq (D : Desc m) (i : Fin (m+1)) (z v : ℝ) : (D.F v).r i z = yc (D.C i)+D.off i z v := by unfold Desc.off PanD.yc; ring
theorem nr_at (hP : Pts D pt B) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) :
    ∀ j ∈ Win, Nr ((j:ℝ)/135) (D.off i z v) (be (fun k => B k v) (D.C i) j) (ga D i v j) D.κ := fun j hj => by
  obtain ⟨a₁,a₂,a₃⟩ := no_win (hp.rng i).1 hj
  obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
  have := hP.near _ v hv b₁ b₂ i z hz
  rw [gauss_uf,a₃,sig_eq,show yc (D.C i)+(j:ℝ)/135-(yc (D.C i)+D.off i z v) = (j:ℝ)/135-D.off i z v by ring] at this
  unfold Nr ga PanD.be
  rw [show B (no (D.C i) j) v-yc (D.C i)-((D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)) = B (no (D.C i) j) v-(D.F v).grid (yc (D.C i)+(j:ℝ)/135) by ring]
  exact this
theorem kap (hD : D.Good) : 0 ≤ D.κ ∧ D.κ ≤ 2e-15 := by
  rcases hD.tol with h | h <;> rw [h.2.2] <;> norm_num
theorem val_first (hP : Pts D pt B) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) : ∀ j ∈ Win, PanD.val (p1 (pt (no (D.C i) j))) v = 540*(B (no (D.C i) j) v+60) := fun j hj => by
  obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
  obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
  have := PanD.Has.val (hP.first _ b₁ b₂) v hv
  rw [p1_eq]; exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
theorem rw_at (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) :
    Rw (Th t) (be (fun k => B k v) (D.C i)) (be2 pt (fun k => B k v) (D.C i) v) (ga D i v) := by
  have hy := yc_abs (hp.rng i)
  have hx := hD.range v hv
  obtain ⟨n,E,B',hok⟩ := hD.ok _ hx
  have hg : ∀ y, |(D.F v).grid y| ≤ 45 := hok.grid_range
  have cl : ∀ j ∈ Win, |ga D i v j-(j:ℝ)/135| ≤ 12 := fun j hj => by
    obtain ⟨a₁,a₂,a₃⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    have := hP.close _ v hv b₁ b₂
    rw [a₃] at this; unfold ga
    rwa [show (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)-(j:ℝ)/135 = (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-(yc (D.C i)+(j:ℝ)/135) by ring]
  have hB : ∀ j ∈ Win, |B (no (D.C i) j) v| ≤ 64 := fun j hj => by
    obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    exact hP.range _ v hv b₁ b₂
  refine ⟨fun j hj => PanD.Jd_of hT hj ?_ (fun ht => ?_) ?_,cl,fun j hj => ?_⟩
  · unfold PanD.be; exact (abs_sub _ _).trans ((add_le_add (hB j hj) hy).trans (by norm_num))
  · exact PanD.R.nr_beta (kap hD) (nr_at hP hp hv i (show |(0:ℝ)| ≤ 1.15 by norm_num) j hj) ((hS.off i 0 v (by norm_num) hv).1) (cl j hj) ht
  · obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    have := PanD.Has.val (hP.second _ b₁ b₂) v hv
    unfold PanD.be2 PanD.be; rw [p2_eq]
    have e : 2^16/540^2*PanD.val (pt (no (D.C i) j)).2 v-2*(yc (D.C i)+60)*(B (no (D.C i) j) v+60)+(yc (D.C i)+60)^2-(B (no (D.C i) j) v-yc (D.C i))^2 =
      2^16/540^2*(PanD.val (pt (no (D.C i) j)).2 v-(540*(B (no (D.C i) j) v+60))^2/2^16) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^16/540^2)]
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  · unfold PanD.be ga
    rw [show B (no (D.C i) j) v-yc (D.C i)-((D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)) = B (no (D.C i) j) v-(D.F v).grid (yc (D.C i)+(j:ℝ)/135) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hB j hj) (hg _)).trans (by norm_num))

/-! ### Forces and prices at a point -/
def f₀ : ℝ := uf/(128*135)
def c₀ : ℝ := uf/(16*135)
/-- the two row polynomials of cell `i` -/
def FF (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : ℝ :=
  FX (Rl t pt (D.C i)) (Ll t pt (D.C i)) (p1 (pt (D.C i))) (p2 (pt (D.C i))) (4*D.C i) (zt t) n v*f₀
def PP (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : ℝ :=
  PX (Rl t pt (D.C i)) (Ll t pt (D.C i)) (p1 (pt (D.C i))) (p2 (pt (D.C i))) (4*D.C i) (zt t) n v*c₀
theorem polys_win (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) (ξ : ℝ) :
    ∑ n ∈ range 20, FF D pt t i n v*ξ^n = f₀*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) ξ ∧
    ∑ n ∈ range 20, PP D pt t i n v*ξ^n = c₀*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) ξ := by
  obtain ⟨hl,ht⟩ := PanD.tab_rowF hT
  have h := fun f => PanD.rows_win (B:=fun k => B k v) ht hl (by have := (hp.rng i).1; omega) (val_first hP hp hv i) f ξ
  exact ⟨(h f₀).1,(h c₀).2⟩
theorem size_F (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) :
    (∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ n ∈ range 20, FF D pt t i n v*(4*s)^n| ≤ 2^14) ∧
    (∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ n ∈ range 20, PP D pt t i n v*(4*s)^n| ≤ 2^14) :=
  ⟨fun v s hv hs => by rw [(polys_win hP hp hT hv i _).1]; exact (rw_at hD hS hP hp hT hv i).sizeF hs,
    fun v s hv hs => by rw [(polys_win hP hp hT hv i _).2]; exact (rw_at hD hS hP hp hT hv i).sizeP hs⟩
theorem int_at (hD : D.Good) (hS : Sizes D) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) :
    |∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) (D.off i z v) (ga D i v j))-∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y| ≤ 1.1e-15 ∧
    |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j))-∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y| ≤ 1.1e-15 :=
  row_int (hD.cloud _ (hD.range v hv)) (by obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv); exact hok.grid_range) (hp.rng i)
    (by obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv); exact Family.extended hok (hD.center _ (hD.range v hv)) hz i) ((hS.off i z v hz hv).1) (sig_eq D i z v)
/-- **force** -/
theorem force_at (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15)
    {s : ℝ} (hs : |s-D.off i z v| ≤ 1/2^66) :
    |PanD.Rv (fun n => FF D pt t i n v) s+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5)-(D.F v).pointG (D.F v).grid i z| ≤ 8.2e-14+2e4*D.κ := by
  have a := (rw_at hD hS hP hp hT hv i).force (kap hD) (hS.off i z v hz hv).1 hs (nr_at hP hp hv i hz)
  have b := (int_at hD hS hp hv i hz).1
  have e₁ : PanD.Rv (fun n => FF D pt t i n v) s = exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) := by
    unfold PanD.Rv; rw [(polys_win hP hp hT hv i _).1]; rfl
  have e₂ : (D.F v).pointG (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))+∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.pointG; rw [Wits.Gaussian.V13.FixedPath.real_row,if_pos rfl]
  rw [e₁,e₂]
  generalize exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) = A at *
  generalize ∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) (D.off i z v) (ga D i v j)) = M at *
  have e₃ : (D.F v).r i z = ((D.C i:ℝ)-8100)/135+D.off i z v := sig_eq D i z v
  generalize ∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y = I at *
  rw [e₃]
  have : A+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5)-(0.04*(((D.C i:ℝ)-8100)/135+D.off i z v-((D.F v).input i z-(D.F v).shift))+I) = (A-M)+(M-I) := by ring
  rw [this]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by linarith))
/-- **price** -/
theorem price_at' (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15)
    {s : ℝ} (hs : |s-D.off i z v| ≤ 1/2^66) :
    |PanD.Rv (fun n => PP D pt t i n v) s+((D.off i z v+(D.F v).shift)/5+(D.C i:ℝ)/675-12-(D.F v).input i z/5)^2-(D.F v).cutCost (D.F v).grid i z| ≤ 9.2e-14+2e4*D.κ := by
  have a := (rw_at hD hS hP hp hT hv i).price (kap hD) (hS.off i z v hz hv).1 hs (nr_at hP hp hv i hz)
  have b := (int_at hD hS hp hv i hz).2
  have e₁ : PanD.Rv (fun n => PP D pt t i n v) s = exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) := by
    unfold PanD.Rv; rw [(polys_win hP hp hT hv i _).2]; rfl
  have e₂ : (D.F v).cutCost (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))^2+∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.cutCost; rw [Wits.Gaussian.V13.FixedPath.real_row,if_neg (by simp)]
  rw [e₁,e₂]
  generalize exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) = A at *
  generalize ∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j)) = M at *
  have e₃ : (D.F v).r i z = ((D.C i:ℝ)-8100)/135+D.off i z v := sig_eq D i z v
  generalize ∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y = I at *
  rw [e₃]
  have : A+((D.off i z v+(D.F v).shift)/5+(D.C i:ℝ)/675-12-(D.F v).input i z/5)^2-(0.04*(((D.C i:ℝ)-8100)/135+D.off i z v-((D.F v).input i z-(D.F v).shift))^2+I) = (A-M)+(M-I) := by ring
  rw [this]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by linarith))
end PanPlan
end
end
