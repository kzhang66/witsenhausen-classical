/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PT
public import WitsBenchmark.PRowF

public import WitsBenchmark.B4_M
public import WitsBenchmark.PanA9
public import WitsBenchmark.LEWeight
public import WitsBenchmark.LEFits3
public import WitsBenchmark.LETrace
public import WitsBenchmark.E_d10_7_M

public import WitsBenchmark.E_d1_8_M
public import WitsBenchmark.E_d1_0_M
public import WitsBenchmark.E_d0_0_M
public import WitsBenchmark.CS1
public import WitsBenchmark.GF
public import WitsBenchmark.F_d9

/- Source module: E_d0_8_M -/
@[expose] public section

/-! ### E_d0_8 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_d0_8 9 24 6144 (segZ gda hsA hrA 10 pd_d0 as_d0 sg_d0_8)
theorem _root_.Pan.tE_d0_8 : segD gda hsA hrA 10 pd_d0 as_d0 sg_d0_8 sd_d0_8 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_d0_9 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_d0_9 9 24 6144 (segZ gda hsA hrA 10 pd_d0 as_d0 sg_d0_9)
theorem _root_.Pan.tE_d0_9 : segD gda hsA hrA 10 pd_d0 as_d0 sg_d0_9 sd_d0_9 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_d0_10 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_d0_10 9 24 6144 (segZ gda hsA hrA 10 pd_d0 as_d0 sg_d0_10)
theorem _root_.Pan.tE_d0_10 : segD gda hsA hrA 10 pd_d0 as_d0 sg_d0_10 sd_d0_10 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_d0_11 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_d0_11 9 24 6144 (segZ gda hsA hrA 10 pd_d0 as_d0 sg_d0_11)
theorem _root_.Pan.tE_d0_11 : segD gda hsA hrA 10 pd_d0 as_d0 sg_d0_11 sd_d0_11 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_d0_12 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_d0_12 9 24 6144 (segZ gda hsA hrA 11 pd_d0 as_d0 sg_d0_12)
theorem _root_.Pan.tE_d0_12 : segD gda hsA hrA 11 pd_d0 as_d0 sg_d0_12 sd_d0_12 = true := Fs.ok gda hsA hrA 6 _ _ _ _ (by decide +kernel)
end Pan
end
end

/- Source module: CSb -/
@[expose] public section

/-! Lane C, packed part: the residual test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 2000000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

theorem small_t {E t : ℕ} (h : E &&& (RF - (R48 <<< t) <<< 1) = PP) : t ≤ 253 := by
  by_contra hh
  rw [← Nat.shiftLeft_add] at h
  rcases Nat.lt_or_ge 254 t with ht | ht
  · have : RF - R48 <<< (t+1) = 0 := by
      refine Nat.sub_eq_zero_of_le ?_
      calc RF = R48 <<< 256 := by decide +kernel
        _ ≤ _ := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [this, Nat.and_zero] at h; exact absurd h (by decide +kernel)
  · have ht' : t = 254 := by omega
    subst ht'
    have h1 := congrArg (Nat.testBit · 254) h
    beta_reduce at h1
    rw [Nat.testBit_and, show Nat.testBit (RF - R48 <<< (254+1)) 254 = false by decide +kernel, show Nat.testBit PP 254 = true by decide +kernel, Bool.and_false] at h1
    exact absurd h1 (by decide)

/-- **the residual test** -/
theorem small_ok {T N b t : ℕ} {pT pN B : ℤ[X]} (hT : Pol T pT) (hN : Pol N pN) (hB : Pol b B) (h : small T N b t = true) :
    ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t := by
  rw [small, fc_eq] at h
  replace h := Nat.eq_of_beq_eq_true h
  replace h : (T*b+Nsq+(R48 <<< t+N8) - (N0*(T+b)+N <<< 104)) &&& (RF - (R48 <<< t) <<< 1) = PP := h
  have ht := small_t h
  have ht1 : (2:ℕ)^t ≤ 2^253 := Nat.pow_le_pow_right (by norm_num) ht
  have ht0 : (0:ℕ) < 2^t := by positivity
  set q : ℤ[X] := pT*B-C (2^104)*pN with hq
  have hq0 : ∀ k, 48 ≤ k → q.coeff k = 0 := fun k hk => by
    rw [hq, coeff_sub, coeff_C_mul, mul_coeff_zero hT.deg hB.deg k hk, hN.deg k (by omega), mul_zero, sub_zero]
  have hqb : ∀ k, |q.coeff k| ≤ 2^253 := fun k => by
    rw [hq, coeff_sub, coeff_C_mul]
    refine (abs_sub _ _).trans ((add_le_add (mul_coeff_abs hT.deg hT.coeff_abs hB.coeff_abs k) ?_).trans (show (24*(2^124*2^124)+2^104*2^124:ℤ) ≤ 2^253 by norm_num))
    rw [abs_mul, abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hN.coeff_abs k) (by positivity)
  have ht1' : (2:ℤ)^t ≤ 2^253 := by exact_mod_cast ht1
  set bb : ℕ → ℕ := fun _ => 2^254+2^t with hbb
  set e : ℕ → ℕ := fun k => (q.coeff k + bb k).toNat with he
  have hnn : ∀ k, 0 ≤ q.coeff k + bb k := fun k => by
    have h1 := (abs_le.mp (hqb k)).1; simp only [hbb]; push_cast
    have h2 : (0:ℤ) ≤ 2^t := by positivity
    linarith
  have hee : ∀ k, (e k : ℤ) = q.coeff k + 2^254+2^t := fun k => by
    rw [he]; beta_reduce; rw [Int.toNat_of_nonneg (hnn k)]; simp only [hbb]; push_cast; ring
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hee k; have h2 := (abs_le.mp (hqb k)).2
    have : (e k : ℤ) < 2^256 := by rw [h1]; linarith
    exact_mod_cast this
  have hbbe : ((pf 256 48 bb : ℕ):ℤ) = PP + (R48 <<< t : ℕ) := by
    have h1 : R48 <<< t = pf 256 48 (fun _ => 2^t) := by
      rw [Nat.shiftLeft_eq, R48_eq, mul_comm, ← pf_mul]; exact pf_congr fun _ _ => mul_one _
    rw [h1, PP_eq, ← Nat.cast_add, c_pf_add]
  have hE : T*b+Nsq+(R48 <<< t+N8) - (N0*(T+b)+N <<< 104) = pf 256 48 e := by
    have h1 := pk_eq (n := 48) (by norm_num) hq0 (b := bb) (fun k _ => hnn k)
    rw [hbbe] at h1
    have h2 : pkz q = pkz pT*pkz B-2^104*pkz pN := by simp only [pkz, hq, eval_sub, eval_mul, eval_C]
    refine Nat.sub_eq_of_eq_add ?_
    have h3 := hT.eq; have h4 := hB.eq; have h5 := hN.eq
    rw [Nat.shiftLeft_eq N]   -- first: zify moves the cast through `<<<` in 4.36
    zify; rw [show ((pf 256 48 e:ℕ):ℤ) = _ from h1, h2, Nsq_eq, N8_eq]; push_cast; rw [h3, h4, h5]; ring
  have hM : RF - (R48 <<< t) <<< 1 = pf 256 48 (fun _ => 2^256-2^(t+1)) := by
    rw [← Nat.shiftLeft_add, Nat.shiftLeft_eq, R48_eq, mul_comm, ← pf_mul]
    refine Nat.sub_eq_of_eq_add ?_
    rw [c_pf_add, RF_eq]; refine pf_congr fun _ _ => ?_
    have : (2:ℕ)^(t+1) ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hE, hM, PP_eq, pf_land (fun k _ => hlt k) (fun _ _ => Nat.sub_lt (by positivity) (by positivity))] at h
  have hdig := pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) h
  intro k
  by_cases hk : k < 48
  · have h1 := digit_test (by omega) (hlt k) (hdig k hk)
    have h2 := hee k
    have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
    have h4 : (e k:ℤ) < 2^254+2^(t+1) := by exact_mod_cast h1.2
    have h5 : (2:ℤ)^(t+1) = 2*2^t := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hq0 k (by omega)]; simp

theorem small_val {pT pN B : ℤ[X]} {t : ℕ} (hT : ∀ k, 24 ≤ k → pT.coeff k = 0) (hN : ∀ k, 24 ≤ k → pN.coeff k = 0) (hB : ∀ k, 24 ≤ k → B.coeff k = 0)
    (h : ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t) {v : ℝ} (hv : |v| ≤ 1) : |aeval v pT*aeval v B-2^104*aeval v pN| ≤ 48*2^t := by
  have h1 : aeval v pT*aeval v B-2^104*aeval v pN = aeval v (pT*B-C (2^104)*pN) := by
    have h2 : aeval v (C (2^104:ℤ)) = (2:ℝ)^104 := by rw [aeval_C, eq_intCast, Int.cast_pow, Int.cast_ofNat]
    rw [map_sub, map_mul, map_mul, h2]
  rw [h1, aeval_eq (n := 48) (by norm_num) fun k hk => by
    rw [coeff_sub, coeff_C_mul, mul_coeff_zero hT hB k hk, hN k (by omega), mul_zero, sub_zero]]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2^t) fun k _ => ?_).trans (by simp))
  rw [abs_mul, abs_pow, ← mul_one ((2:ℝ)^t)]
  exact mul_le_mul (by exact_mod_cast h k) (pow_le_one₀ (abs_nonneg _) hv) (by positivity) (by positivity)

end Pan
end

/- Source module: PanA10 -/
@[expose] public section

/-! Lane A, file 10: `Front`, the moments and the sizes. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Has Gd Pd Cd Cel Nd Is Runs N0 one combs comb nrm low TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos blend density)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd} {shift : ℕ} {Ts : List ℕ} {As : List (List ℕ)}

/-! ### Entries of the lists of the panel -/
theorem cells_get (hF : Fits D g p) (i : Fin (m+1)) : p.cells.getD i.val [] = D.cells i ∧ p.cells.length = m+1 := by
  rw [hF.cells]; refine ⟨?_,List.length_ofFn⟩
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2),List.getElem_ofFn]
theorem cuts_get (hF : Fits D g p) (i : Fin (m+2)) : p.cuts.getD i.val [] = D.cuts i ∧ p.cuts.length = m+2 := by
  rw [hF.cuts]; refine ⟨?_,List.length_ofFn⟩
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2),List.getElem_ofFn]
theorem cd_get (hF : Fits D g p) (d0 : Cd) (i : Fin (m+1)) : (p.cd.getD i.val d0).c = D.C i ∧ |((p.cd.getD i.val d0).L:ℝ)/2^209-D.sh i*Real.log 2| ≤ 1/2^209 := by
  have h := f2_get hF.cd d0 (i := i.val) (by rw [List.length_finRange]; exact i.2)
  rw [List.getElem_finRange] at h
  exact ⟨h.1,h.2.2⟩
theorem C_le (hF : Fits D g p) (i : Fin (m+1)) : D.C i ≤ 2^20 := by
  have h : ∀ k ≤ m, D.c (m-k) ≤ 14200 := by
    intro k
    induction k with
    | zero => intro _; exact hF.right
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hF.gaps (m-(k+1)) (by omega)).1
      rw [show m-(k+1)+1 = m-k by omega] at h2; omega
  have h1 := h (m-i.val) (by omega)
  rw [show m-(m-i.val) = i.val by omega] at h1
  have e : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.2]
  rw [e] at h1; exact h1.trans (by norm_num)

/-! ### Values of the cuts and of the trial -/
def fc (D : Desc m) (i : Fin (m+2)) (v : ℝ) : ℝ := cutPos (D.X v) (D.cuts i)
theorem cut_ok (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (i : Fin (m+2)) : CutOk ((combs Ts p.cuts).getD i.val 0) (fc D i) := by
  obtain ⟨h1,h2⟩ := cuts_get hF i
  refine ⟨?_,fun v hv => cut50 hD i (hD.range v hv)⟩
  have h := (combs_all Ts p.cuts).2 (dt.len.trans h2.symm) i.val (by rw [h2]; exact i.2)
  rw [h1] at h
  obtain ⟨c,h3,h4⟩ := Runs.val (comb_near hD.range dt.ts (hF.widths.1 i) (C := 100) (by norm_num) (by norm_num) (cutC hD i)) h
  exact ⟨c,h3,fun v hv => (h4 v hv).trans (by norm_num)⟩
def y0 (D : Desc m) (i : Fin (m+1)) : ℝ := ((D.C i:ℝ)-8100)/135
def ff (D : Desc m) (i : Fin (m+1)) : ℕ → ℝ → ℝ := cf D.X (fun v => (D.F v).shift) (y0 D i) (D.cells i)
/-- what is known about the values of the trial of a cell -/
structure VAt (D : Desc m) (shift : ℕ) (Ts : List ℕ) (i : Fin (m+1)) (A V : List ℕ) : Prop where
  form : ∃ c0 cs v0, D.cells i = c0::cs ∧ V = v0::combs Ts cs ∧ ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift (D.C i)) c0 k = k v0
  ok : VOk V (ff D i)
  off : ∀ z v : ℝ, Sg V (ff D i) z v = D.off i z v
  size : ∃ f : Bool, (f = true → End i) ∧ SizeOk f A V
  le : ∀ z v : ℝ, |z| ≤ 1.15 → |v| ≤ 1 → |D.off i z v| ≤ 0.2701 ∧ (¬End i → |D.off i z v| ≤ 0.2001)
theorem v_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (i : Fin (m+1)) : ∃ V, VAt D shift Ts i (As.getD i.val []) V := by
  obtain ⟨h1,h2⟩ := cells_get hF i
  obtain ⟨-,c0,cs,v0,h3,h4,h5,f,h6,h7⟩ := dt.gate.2 i.val (by rw [h2]; exact i.2) ⟨0,0,0⟩ As hG
  rw [h1] at h3; rw [(cd_get hF _ i).1] at h4; rw [h2] at h6
  have h6 : f = true → End i := fun h => (h6 h).imp id fun h => by omega
  have hw := hF.widths.2 i
  have hC := cellC hD i
  have V := fun (W : ℕ) (hW : W ≤ 2^114) (h : Pan.offN (v0::combs Ts cs) TW15 0 ≤ W) => V_ok (X := D.X) hD.range dt.ts dt.sh (C_le hF i) (c0 := c0) (cs := cs) (by rw [← h3]; exact hw.2.1)
    (by rw [← h3]; exact hw.2.2) (by rw [← h3]; exact hC) h4 h5 hW h
  rw [← h3] at V
  obtain ⟨k1,k2,k3⟩ := V 5607680607217613838812936035557703 (by norm_num) (h7.off.trans (by split_ifs <;> norm_num))
  have ho : ∀ z v : ℝ, Sg (v0::combs Ts cs) (ff D i) z v = D.off i z v := fun z v => by
    have : D.off i z v = Wits.Gaussian.V14.Outer.trial (D.cells i) (D.X v) z-(D.F v).shift-y0 D i := by
      unfold Desc.off Desc.F Family.r y0; rw [hD.phase,hD.cells]
    rw [this]; exact Sg_eq k2 hw.1 z v
  refine ⟨_,⟨c0,cs,v0,h3,rfl,h4⟩,k1,ho,⟨f,h6,h7⟩,fun z v hz hv => ⟨?_,fun hE => ?_⟩⟩
  · rw [← ho]; exact (k3 z v hz hv).trans (by norm_num)
  · have hf : ¬f = true := fun h => hE (h6 h)
    obtain ⟨_,_,k4⟩ := V 4153837486827862102824397063376076 (by norm_num) (h7.off.trans (by rw [if_neg hf]))
    rw [← ho]; exact (k4 z v hz hv).trans (by norm_num)

/-! ### Front -/
theorem cheb1 {z : ℝ} (hz : |z| ≤ 1) (k : ℕ) : |cheb k z| ≤ 1 := by
  have h := abs_le.mp hz
  rw [← cos_arccos h.1 h.2,cheb_cos]; exact abs_cos_le_one _
theorem node15 {n : Nd} {z w : ℝ} (h : NodeOk n z w) (hz : |z| ≤ 1.15) : NodeN n z w (fun k => (TW15.getD k 0:ℕ)/1024) :=
  ⟨h.len,h.t,h.a,h.b,h.q,hz,fun k hk => ⟨cheb15 hz hk,by unfold TW15; interval_cases k <;> norm_num⟩⟩
theorem node1 {n : Nd} {z w : ℝ} (h : NodeOk n z w) (hz : |z| ≤ 1) : NodeN n z w (fun _ => 1) :=
  ⟨h.len,h.t,h.a,h.b,h.q,hz.trans (by norm_num),fun k _ => ⟨cheb1 hz k,by norm_num⟩⟩

theorem ders_all (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) {n : ℕ} (hn : n < 21) :
    Has ((N0::one::Pan.ders p.x Ts.tail one N0 []).getD n 0) (fun v => deriv (cheb n) (D.X v)) (1/2^50) := by
  have h0 : DT D.X N0 0 := ⟨_,zero_is,fun v _ => by
    have e0 : cheb 0 = fun _ => (1:ℝ) := rfl
    rw [e0]; simp; positivity⟩
  have h1 : DT D.X one 1 := ⟨_,one_is,fun v _ => by
    have e1 : cheb 1 = fun x => (x:ℝ) := rfl
    rw [e1]; simp; positivity⟩
  have hl : Ts.tail.length = 20 := by rw [List.length_tail,dt.ts.1]
  have key : DT D.X ((N0::one::Pan.ders p.x Ts.tail one N0 []).getD n 0) n := by
    rcases ders_ok hD.range (ct_x hD hF) Ts.tail 0 one N0 [] (by rw [hl]) (fun j hj => by
      have := dt.ts.2 (j+1) (by omega)
      rw [show 0+1+j = j+1 by omega]
      have e : Ts.tail.getD j 0 = Ts.getD (j+1) 0 := by cases Ts <;> simp
      rw [e]; exact this) h1 h0 with h | ⟨M,h,h2,h3⟩
    · have := dt.ders; rw [h] at this; exact absurd this (by simp)
    · rw [h,List.reverse_nil,List.nil_append]
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | n+2 => have := h3 n (by omega); rwa [show 0+2+n = n+2 by omega] at this
  obtain ⟨c,h2,h3⟩ := key
  refine h2.has fun v hv => (h3 v hv).trans ?_
  have : (3:ℝ)^n ≤ 3^20 := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)).trans (by norm_num)

theorem front (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) {V : Fin (m+1) → List ℕ} (hV : ∀ i, VAt D shift Ts i (As.getD i.val []) (V i)) :
    Front D p shift Ts (combs Ts p.cuts) (N0::one::Pan.ders p.x Ts.tail one N0 []) V where
  goT := dt.goT
  goS := dt.goS
  goP := fun z k => fL_eq z _ k
  goD := fun z k => fL_eq z _ k
  goV := fun i k => by
    obtain ⟨c0,cs,v0,h1,h2,h3⟩ := (hV i).form
    rw [h1,h2]
    exact (h3 Bool false _).trans (fL_eq _ _ _)
  move := Near.has dt.sh (by norm_num) fun v _ => rfl
  chebs := ⟨dt.ts.1,fun n hn => by
    obtain ⟨c,h1,h2⟩ := dt.ts.2 n hn
    refine h1.has fun v hv => (h2 v hv).trans ?_
    have : E5 n ≤ 2^32 := by interval_cases n <;> norm_num [E5]
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)⟩
  ders := fun n hn => ders_all hD hF dt hn
  cut := ⟨dt.len,fun i => Near.has (cut_ok hD hF dt i).near (by norm_num) fun v _ => rfl⟩
  site := fun i n z w hz hn β bad k => by
    have c0 := cut_ok hD hF dt i.castSucc
    have c1 := cut_ok hD hF dt i.succ
    rcases site_near (node15 hn hz) (hV i).ok.1 (by norm_num) (hV i).ok.2 (by norm_num) (by norm_num) c0.near c1.near c0.size c1.size with h | ⟨s,X,h,h1,h2⟩
    · exact Or.inl (h β bad k)
    · refine Or.inr ⟨s,X,h β bad k,Near.has h1 ?_ fun v _ => ((hV i).off z v).symm,Near.has h2 (by norm_num) fun v _ => ?_⟩
      · norm_num [sum_range_succ,TW15]
      · unfold Family.input Desc.F; rw [hD.phase,hD.cuts]; rfl

/-! ### The moments -/
theorem amp_eq (hD : D.Good) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : D.amp i n v = (fc D i.succ v-fc D i.castSucc v)/2*
    (∑ j, ruleCoeff j*(nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v*(4*D.off i (ruleNode j) v)^n))/2^16 := by
  have hs : √(2*π) ≠ 0 := by positivity
  unfold Desc.amp; rw [mul_sum,mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have e : (D.F v).nodeMass i j = ruleCoeff j*((fc D i.succ v-fc D i.castSucc v)/10*(1/√(2*π)*exp (-(Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v)*(Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v)/2))) := by
    unfold Family.nodeMass Desc.F; rw [hD.phase,hD.cuts]; rfl
  rw [e,nE]
  generalize Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v = t
  generalize D.off i (ruleNode j) v = o
  rw [show -(t^2+o^2)/2 = -t*t/2+-(o^2/2) by ring,exp_add]
  field_simp; (try ring)

theorem weights : (∀ j, 0.002 ≤ ruleCoeff j ∧ |ruleNode j| ≤ 1) ∧ 0 ≤ ∑ j, ruleCoeff j ∧ ∑ j, ruleCoeff j ≤ 2.001 := by
  have h := fun j => Wits.Gaussian.V13.FixedPath.nodes_checked j
  refine ⟨fun j => ⟨(h j).1.le,(h j).2.le⟩,sum_nonneg fun j _ => by linarith [(h j).1],(sum_le_sum fun j _ => le_abs_self _).trans Wits.Gaussian.V14.Phase.Ellipse.Motion.weights⟩

theorem cellsT_eq (g : Gd) (p : Pd) (As : List (List ℕ)) : Pan.cellsT g p As = Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift =>
    Pan.fL false (combs Ts p.cuts) fun ps => Pan.eqCs (Pan.cells g.nds g.QN Ts shift p.cells ps p.cd) As := by cases g; cases p; rfl

theorem mom_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (hT : Pan.cellsT g p As = true) (i : Fin (m+1)) {V : List ℕ}
    (hV : VAt D shift Ts i (As.getD i.val []) V) : ∀ n < 21, ∃ c, Is ((As.getD i.val []).getD n 0) 23 c ∧
      ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-c v| ≤ momErr' n ∧ D.amp i 0 v ≤ 8.001/2^16 := by
  obtain ⟨h1,h2⟩ := cells_get hF i
  rw [cellsT_eq,dt.goT,dt.goS,fL_eq] at hT
  obtain ⟨A,V',q0,q1,sx,h3,h4⟩ := cells_ok _ _ _ _ ⟨0,0,0⟩ _ _ _ _ hT (dt.gate.2 i.val (by rw [h2]; exact i.2) ⟨0,0,0⟩ As hG).1 i.val (by rw [h2]; exact i.2)
  obtain ⟨c0,cs,v0,f1,f2,f3⟩ := hV.form
  obtain ⟨f,-,hS⟩ := hV.size
  obtain ⟨d1,d2⟩ := cd_get hF ⟨0,0,0⟩ i
  obtain ⟨w1,w2,w3⟩ := weights
  rw [h1,f1,hF.common.QN] at h3
  have hc0 := cut_ok hD hF dt i.castSucc
  have hc1 := cut_ok hD hF dt i.succ
  have hoff : ∀ z : ℝ, Sg V (ff D i) z = D.off i z := fun z => funext fun v => hV.off z v
  let jf : Fin 48 → ℝ × (ℝ → ℝ) × (ℝ → ℝ) := fun j => (ruleCoeff j,nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)),fun v => 4*D.off i (ruleNode j) v)
  have hj : List.Forall₂ (fun n j => NodeV (v0::combs Ts cs) ((combs Ts p.cuts).getD i.val 0) ((combs Ts p.cuts).getD (i.val+1) 0) (p.cd.getD i.val ⟨0,0,0⟩).L n j.1 j.2.1 j.2.2) g.nds ((List.finRange 48).map jf) := by
    rw [List.forall₂_map_right_iff]
    refine hF.common.nds.imp fun n j hn => ?_
    have := node_ok (node1 hn (w1 j).2) (w1 j).2 (w1 j).1 hV.ok hc0 hc1 (fun v hv => by rw [hoff]; exact (hV.le _ v ((w1 j).2.trans (by norm_num)) hv).1) (hF.exponents i) d2
    rw [hoff,f2] at this; exact this
  have hQ : (g.nds.map Nd.q).sum ≤ 2^120 := by
    have := sum_q g.nds ((List.finRange 48).map jf) (by
      rw [List.forall₂_map_right_iff]; exact hF.common.nds.imp fun n j hn => hn.q)
    rw [List.map_map] at this
    have e : ((List.finRange 48).map ((fun j : ℝ × (ℝ → ℝ) × (ℝ → ℝ) => j.1+1/2^104) ∘ jf)).sum = ∑ j, (ruleCoeff j+1/2^104) := fsum _
    rw [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    have h5 : (((g.nds.map Nd.q).sum:ℕ):ℝ)/2^104 ≤ 2^16 := by refine this.trans ((add_le_add_left w3 _).trans ?_); norm_num
    rw [div_le_iff₀ (by positivity),← pow_add] at h5; exact_mod_cast h5
  obtain ⟨lam,l1,l2⟩ := cell_ok hc0 hc1 (by rw [d1]; exact f3) hj hQ h3 h4 hS.len
  have W : ((List.map jf (List.finRange 48)).map fun j => j.1).sum = ∑ j, ruleCoeff j := by rw [List.map_map]; exact fsum _
  have M : ∀ v, ((List.map jf (List.finRange 48)).map fun j => j.1*j.2.1 v).sum = ∑ j, ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v :=
    fun v => by rw [List.map_map]; exact fsum _
  have S : ∀ v n, ((List.map jf (List.finRange 48)).map fun j => j.1*(j.2.1 v*j.2.2 v^n)).sum =
      ∑ j, ruleCoeff j*(nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v*(4*D.off i (ruleNode j) v)^n) :=
    fun v n => by rw [List.map_map]; exact fsum _
  simp only [W,M,S] at l2
  -- the estimate at one point
  have key : ∀ n < 21, ∃ c, Is ((As.getD i.val []).getD n 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-c v| ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*(D.amp i 0 v*2^16)+
      (4*(D.amp i 0 v*2^16)+2)/2^77+6.2*Pan.ep 104 (t2 n))+Pan.ep 120 (tm n) := by
    intro n hn
    obtain ⟨f',c,c1,c2⟩ := l2 n hn
    refine ⟨c,c1,fun v hv => ?_⟩
    obtain ⟨c3,c4⟩ := c2 v hv
    have G := geo hD i (hD.range v hv)
    have nn : ∀ j, 0 ≤ ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v := fun j =>
      mul_nonneg (by linarith [(w1 j).1]) (by unfold nE; positivity)
    have a0 : D.amp i 0 v*2^16 = (fc D i.succ v-fc D i.castSucc v)/2*∑ j, ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v := by
      rw [amp_eq hD]; simp only [pow_zero,mul_one]; exact div_mul_cancel₀ _ (by positivity)
    rw [a0,amp_eq hD]
    refine mom_num hn ⟨?_,?_⟩ (l1 v hv) ⟨w2,w3⟩ (sum_nonneg fun j _ => nn j) ?_ c3 c4
    · have := G.lo; unfold fc; linarith
    · have := G.hi; unfold fc; linarith
    · rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← mul_assoc,abs_mul,abs_of_nonneg (nn j),mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (nn j)
      have ho := (hV.le (ruleNode j) v ((w1 j).2.trans (by norm_num)) hv).1
      rw [abs_pow]
      have h4 : |4*D.off i (ruleNode j) v| ≤ 1.0804 := by rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]; linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) h4 n).trans ((pow_le_pow_right₀ (by norm_num) (show n ≤ 20 by omega)).trans (by norm_num))
  have mass : ∀ v : ℝ, |v| ≤ 1 → D.amp i 0 v*2^16 ≤ 8.001 := fun v hv => by
    obtain ⟨c,c1,c2⟩ := key 0 (by norm_num)
    refine mass_num (c := c v) ?_ (by rw [mul_div_assoc,div_self (by positivity),mul_one]; exact c2 v hv)
    refine (le_abs_self _).trans ((PanPlan.A.Is.le_nrm c1 hv).trans ?_)
    have : (nrm ((As.getD i.val []).getD 0 0):ℝ) ≤ 2475880078570760549798248448 := by exact_mod_cast hS.top
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  intro n hn
  obtain ⟨c,c1,c2⟩ := key n hn
  refine ⟨c,c1,fun v hv => ⟨mom_fin hn (mass v hv) (c2 v hv),?_⟩⟩
  rw [le_div_iff₀ (by positivity)]; exact mass v hv

theorem sizes_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (hT : Pan.cellsT g p As = true) (i : Fin (m+1)) {V : List ℕ}
    (hV : VAt D shift Ts i (As.getD i.val []) V) {v : ℝ} (hv : |v| ≤ 1) : 0.187/2^16 ≤ D.amp i 0 v ∧ D.amp i 0 v ≤ 8.001/2^16 ∧
      D.amp i 20 v ≤ 1.001/24*D.amp i 0 v ∧ (¬End i → D.amp i 20 v ≤ 1.001/2^12*D.amp i 0 v) := by
  obtain ⟨c,c1,c2⟩ := mom_at hD hF dt hG hT i hV 0 (by norm_num)
  obtain ⟨d,d1,d2⟩ := mom_at hD hF dt hG hT i hV 20 (by norm_num)
  obtain ⟨f,hf,hS⟩ := hV.size
  obtain ⟨c3,c4⟩ := c2 v hv
  have d3 := (d2 v hv).1
  have e1 := PanPlan.A.Is.low_le c1 hv (lt_of_lt_of_le (by norm_num) hS.bot)
  have e2 := (le_abs_self _).trans (PanPlan.A.Is.le_nrm d1 hv)
  have b : (58028439341502200385896448:ℝ) ≤ low ((As.getD i.val []).getD 0 0) := by exact_mod_cast hS.bot
  have t := hS.tail
  generalize low ((As.getD i.val []).getD 0 0) = lo at *
  generalize nrm ((As.getD i.val []).getD 20 0) = hi at *
  have b1 : (3:ℝ)/2^20 ≤ lo/2^104 := le_trans (by norm_num) (div_le_div_of_nonneg_right b (by positivity))
  have m0 : momErr' 0 = 4/2^80 := by norm_num [momErr']
  have m1 : momErr' 20 = 12/2^61 := by norm_num [momErr']
  rw [m0] at c3; rw [m1] at d3
  have k1 := abs_le.mp c3; have k2 := abs_le.mp d3
  have t1 : (hi:ℝ)/2^104*24 ≤ lo/2^104 := by
    have : hi*24 ≤ lo := by
      split_ifs at t
      · exact t
      · exact (Nat.mul_le_mul_left _ (by norm_num)).trans t
    have : (hi:ℝ)*24 ≤ lo := by exact_mod_cast this
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this (by positivity)
  have low0 : 0.187/2^16 ≤ D.amp i 0 v := by norm_num at b1 k1 ⊢; linarith [k1.1]
  refine ⟨low0,c4,?_,fun hE => ?_⟩
  · generalize (hi:ℝ)/2^104 = h at *
    generalize (lo:ℝ)/2^104 = l at *
    norm_num at b1 k1 k2 low0 ⊢; linarith [k1.1,k2.2]
  · have hf : ¬f = true := fun h => hE (hf h)
    rw [if_neg hf] at t
    have t2 : (hi:ℝ)/2^104*2^12 ≤ (lo:ℝ)/2^104 := by
      have : (hi:ℝ)*2^12 ≤ lo := by exact_mod_cast t
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this (by positivity)
    generalize (hi:ℝ)/2^104 = h at *
    generalize (lo:ℝ)/2^104 = l at *
    norm_num at b1 k1 k2 low0 t2 ⊢; linarith [k1.1,k2.2]

/-- **Lane A**, with the errors `momErr'` -/
def CellLayer' : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (As : List (List ℕ)), D.Good → Fits D g p →
  Pan.gate p As = true → Pan.cellsT g p As = true → (∃ shift Ts ps Ds V, Front D p shift Ts ps Ds V) ∧ Mom' D As ∧ Sizes D
theorem cell_layer : CellLayer' := by
  intro m D g p As hD hF hG hT
  obtain ⟨shift,Ts,dt⟩ := data hD hF hG
  choose V hV using v_at hD hF dt hG
  refine ⟨⟨shift,Ts,_,_,V,front hD hF dt hV⟩,⟨?_,fun i => ?_⟩,⟨fun i z v hz hv => (hV i).le z v hz hv,fun i v hv => ?_,fun i v hv => ?_⟩⟩
  · obtain ⟨-,h2⟩ := cells_get hF (0:Fin (m+1))
    rw [← h2]; exact (dt.gate.2 0 (by omega) ⟨0,0,0⟩ As hG).1
  · obtain ⟨f,-,hS⟩ := (hV i).size
    refine ⟨hS.len,fun n hn => ?_⟩
    obtain ⟨c,c1,c2⟩ := mom_at hD hF dt hG hT i (hV i) n (by omega)
    exact c1.has fun v hv => (c2 v hv).1
  · have h := sizes_at hD hF dt hG hT i (hV i) hv; exact ⟨h.1,h.2.1⟩
  · have h := sizes_at hD hF dt hG hT i (hV i) hv; exact h.2.2
end PanPlan.A
end
end

/- Source module: LEAll -/
@[expose] public section

/-! Lane E, summary: all facts on the literals together, in the form used by `Panels`. The thresholds and end segments are those of lane C. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.Static
open Real
open Pan (Gd Pd Sg)
variable {m : ℕ}
/-- the tests of one panel, without the facts on its data -/
def Ran (Hs Hr : List ℕ) (m : ℕ) (g : Gd) (p : Pd) (sg : ℕ → Sg) (G : ℕ) : Prop :=
  ∃ (As : List (List ℕ)) (Ss : List (List (List ℕ))), Pan.gate p As = true ∧ Pan.cellsT g p As = true ∧ Ss.length = m+2 ∧
    (∀ j ≤ m+1, Ss.getD j [] ≠ [] ∧ Pan.segD g Hs Hr (dep m j) p As (sg j) (Ss.getD j []) = true) ∧ Pan.rowsD g p G Ss = true ∧
    Pan.extraT m p As ((List.range (m+2)).map sg) = true
theorem accepted_of {D : Desc m} {g : Gd} {p : Pd} {sg : ℕ → Sg} {Hs Hr : List ℕ} (hF : Fits D g p) (hS : ∀ j ≤ m+1, SegFits D j (sg j))
    (hT : Pan.tabT g Hs Hr = true) (h : Ran Hs Hr m g p sg D.G) : Accepted Hs Hr D := by
  obtain ⟨As,Ss,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨g,p,As,sg,Ss,hF,hT,h₁,h₂,h₃,fun j hj => ⟨hS j hj,h₄ j hj⟩,h₅⟩
/-- **All panels from the runs of the tests alone** -/
theorem panels_of {Hs Hr : List ℕ} (ha : Pan.tabT Pan.gda Hs Hr = true) (hw : Pan.tabT Pan.gdw Hs Hr = true)
    (hd0 : Ran Hs Hr 11 Pan.gda Pan.pd_d0 sgf_d0 Pan.gp_d0) (hd1 : Ran Hs Hr 11 Pan.gda Pan.pd_d1 sgf_d1 Pan.gp_d1) (hd2 : Ran Hs Hr 11 Pan.gda Pan.pd_d2 sgf_d2 Pan.gp_d2) (hd3 : Ran Hs Hr 11 Pan.gda Pan.pd_d3 sgf_d3 Pan.gp_d3) (hd4 : Ran Hs Hr 11 Pan.gda Pan.pd_d4 sgf_d4 Pan.gp_d4) (hd5 : Ran Hs Hr 11 Pan.gda Pan.pd_d5 sgf_d5 Pan.gp_d5) (hd6 : Ran Hs Hr 11 Pan.gda Pan.pd_d6 sgf_d6 Pan.gp_d6) (hd7 : Ran Hs Hr 11 Pan.gda Pan.pd_d7 sgf_d7 Pan.gp_d7) (hd8 : Ran Hs Hr 11 Pan.gda Pan.pd_d8 sgf_d8 Pan.gp_d8) (hd9 : Ran Hs Hr 11 Pan.gda Pan.pd_d9 sgf_d9 Pan.gp_d9) (hd10 : Ran Hs Hr 11 Pan.gda Pan.pd_d10 sgf_d10 Pan.gp_d10) (hd11 : Ran Hs Hr 11 Pan.gda Pan.pd_d11 sgf_d11 Pan.gp_d11) (hs12 : Ran Hs Hr 11 Pan.gda Pan.pd_s12 sgf_s12 Pan.gp_s12) (hq13 : Ran Hs Hr 11 Pan.gda Pan.pd_q13 sgf_q13 Pan.gp_q13) (hx0 : Ran Hs Hr 12 Pan.gdw Pan.pd_x0 sgf_x0 Pan.gp_x0) : Panels Hs Hr where
  coarse := by
    intro j hj
    interval_cases j
    · exact ⟨_,_,_,follows_d0,accepted_of fits_d0 segs_d0 ha hd0⟩
    · exact ⟨_,_,_,follows_d1,accepted_of fits_d1 segs_d1 ha hd1⟩
    · exact ⟨_,_,_,follows_d2,accepted_of fits_d2 segs_d2 ha hd2⟩
    · exact ⟨_,_,_,follows_d3,accepted_of fits_d3 segs_d3 ha hd3⟩
    · exact ⟨_,_,_,follows_d4,accepted_of fits_d4 segs_d4 ha hd4⟩
    · exact ⟨_,_,_,follows_d5,accepted_of fits_d5 segs_d5 ha hd5⟩
    · exact ⟨_,_,_,follows_d6,accepted_of fits_d6 segs_d6 ha hd6⟩
    · exact ⟨_,_,_,follows_d7,accepted_of fits_d7 segs_d7 ha hd7⟩
    · exact ⟨_,_,_,follows_d8,accepted_of fits_d8 segs_d8 ha hd8⟩
    · exact ⟨_,_,_,follows_d9,accepted_of fits_d9 segs_d9 ha hd9⟩
    · exact ⟨_,_,_,follows_d10,accepted_of fits_d10 segs_d10 ha hd10⟩
    · exact ⟨_,_,_,follows_d11,accepted_of fits_d11 segs_d11 ha hd11⟩
  first := ⟨_,_,_,follows_s12,slopes_s12,accepted_of fits_s12 segs_s12 ha hs12⟩
  next := ⟨_,_,_,slopes_q13,accepted_of fits_q13 segs_q13 ha hq13⟩
  near := ⟨_,_,_,slope_x0,accepted_of fits_x0 segs_x0 hw hx0⟩
/-- the three layers of this lane -/
theorem layersE : WeightLayer ∧ CurveLayer ∧ ScoreLayer := ⟨weightLayer,curveLayer,scoreLayer⟩
end PanPlan.Static
end
end

/- Source module: F_d10 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_d10 (rowsD gda pd_d10 gp_d10 [sd_d10_0,sd_d10_1,sd_d10_2,sd_d10_3,sd_d10_4,sd_d10_5,sd_d10_6,sd_d10_7,sd_d10_8,sd_d10_9,sd_d10_10,sd_d10_11,sd_d10_12])
end Pan
end

/- Source module: F_d1 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_d1 (rowsD gda pd_d1 gp_d1 [sd_d1_0,sd_d1_1,sd_d1_2,sd_d1_3,sd_d1_4,sd_d1_5,sd_d1_6,sd_d1_7,sd_d1_8,sd_d1_9,sd_d1_10,sd_d1_11,sd_d1_12])
end Pan
end

/- Source module: F_d0 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_d0 (rowsD gda pd_d0 gp_d0 [sd_d0_0,sd_d0_1,sd_d0_2,sd_d0_3,sd_d0_4,sd_d0_5,sd_d0_6,sd_d0_7,sd_d0_8,sd_d0_9,sd_d0_10,sd_d0_11,sd_d0_12])
end Pan
end

/- Source module: CS0 -/
@[expose] public section

/-! Lane C, packed part: one step of the solver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 2000000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

theorem red_cases (T M s E : ℕ) (k : ℕ → St) : red T M s .bad E k = .bad ∨ ∃ U, red T M s .bad E k = k U := by
  rw [red, fc_eq, gd_eq]; split_ifs
  · right; exact ⟨_, fc_eq _ _⟩
  · left; rfl

theorem gd_cases (b : Bool) (x : St) : gd b .bad x = .bad ∨ b = true ∧ gd b .bad x = x := by cases b; exact .inl rfl; exact .inr ⟨rfl, rfl⟩

/-- value of the exponent -/
theorem expo_ok {a m : ℕ} {T : ℤ[X]} (hT : Wide a T) (h0 : 0 ≤ T.coeff 0) :
    min 1 (16*((T.coeff 0:ℝ)*2^m/2^228)) ≤ (T.coeff 0:ℝ)*2^(expo a m)/2^228 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hd : Nat.land a X1 = n+2^255 := by
    show a &&& X1 = _
    rw [show X1 = 2^256-1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod, wide_digits hT]
    simp only [pf]; rw [Nat.add_mul_mod_self_left, hn]
    have h1 := (abs_le.mp (hT.2.1 0)).2; rw [hn] at h1
    have h2 : n ≤ 2^254 := by exact_mod_cast h1
    have h3 : (((n:ℕ):ℤ)+2^255).toNat = n+2^255 := by omega
    rw [h3]; exact Nat.mod_eq_of_lt (by norm_num at *; omega)
  have hx : Nat.shiftRight (Nat.shiftLeft (Nat.sub (Nat.land a X1) (Nat.shiftLeft 1 255)) m) 228 = n*2^m/2^228 := by
    rw [hd]; show ((n+2^255-1 <<< 255) <<< m) >>> 228 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.add_sub_cancel]
  rw [expo, fc_eq, hx, hn]
  set x := n*2^m/2^228 with hxd
  have hx1 : x*2^228 ≤ n*2^m := Nat.div_mul_le_self _ _
  have hp : (0:ℝ) < 2^228 := by positivity
  push_cast
  by_cases hz : x = 0
  · have : Nat.beq x 0 = true := by rw [hz]; rfl
    rw [gd_eq, if_pos this]; refine (min_le_right _ _).trans (le_of_eq ?_)
    show _ = (n:ℝ)*2^(m+4)/2^228
    rw [pow_add]; ring
  · have : ¬ Nat.beq x 0 = true := fun h => hz (Nat.eq_of_beq_eq_true h)
    rw [gd_eq, if_neg this, gd_eq]
    refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hp, one_mul]
    split_ifs with h16
    · have h2 : 16 ≤ x := Nat.le_of_ble_eq_true h16
      have h3 : 16*2^228 ≤ n*2^m := (Nat.mul_le_mul_right _ h2).trans hx1
      have h4 : (16:ℝ)*2^228 ≤ n*2^m := by exact_mod_cast h3
      show _ ≤ (n:ℝ)*2^(m-4)
      have h5 : (2:ℝ)^m ≤ 2^(m-4)*16 := by
        rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h6 : (n:ℝ)*2^m ≤ n*(2^(m-4)*16) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      linarith
    · have h2 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hz
      have h3 : 1*2^228 ≤ n*2^m := (Nat.mul_le_mul_right _ h2).trans hx1
      have h4 : (1:ℝ)*2^228 ≤ n*2^m := by exact_mod_cast h3
      linarith

/-- what is known about the output of one mesh point -/
structure Out (t m : ℕ) (T N : ℤ[X]) (b d : ℕ) (B : ℤ[X]) : Prop where
  pol : Pol b B
  zero : 0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120
  rest : ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k)
  sq : Has d (fun v => (aeval v B/2^104)^2/2^16) 6e-15
  res : ∀ v : ℝ, |v| ≤ 1 → |aeval v T*2^m/2^228*(aeval v B/2^104)-aeval v N*2^m/2^228| ≤ 48*2^t/2^208+24/2^104*(|aeval v B/2^104|+1)

theorem sq_const : N0*N0+B20 = N0*N0+pf 256 48 (bd 120 172) := by rw [← rc20.hB]

theorem finish_ok {T N t e' qs bs e₁ q₁ b₁ : ℕ} {out out' : List (ℕ × ℕ)} {pT pN : ℤ[X]} (hT : Pol T pT) (hN : Pol N pN)
    (h : finish T N t e' qs bs out = .ok e₁ q₁ b₁ out') :
    e₁ = e' ∧ ∃ b d B, out' = (b,d)::out ∧ Pol b B ∧ (0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) ∧ (∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k)) ∧
      Has d (fun v => (aeval v B/2^104)^2/2^16) 6e-15 ∧ ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t := by
  rw [finish, newQ, fc_eq, mrr] at h
  obtain h1 | ⟨U, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul T (ex7 qs)) C4r) (Nat.mul N0 (Nat.add T (ex7 qs)))) (fun t_1 => mrr .bad (ex7 qs) (Nat.sub TW t_1) fun q => newB T N q bs fun b => gd (small T N b t) .bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))))
  · rw [h1] at h; cases h
  rw [h1, mrr] at h; clear h1
  obtain h1 | ⟨q, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul (ex7 qs) (Nat.sub TW U)) C4r) (Nat.mul N0 (Nat.add (ex7 qs) (Nat.sub TW U)))) (fun q => newB T N q bs fun b => gd (small T N b t) .bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))))
  · rw [h1] at h; cases h
  rw [h1, newB, fc_eq, mrr] at h; clear h1 U
  generalize hk : (fun b => gd (small T N b t) St.bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)))) = K at h
  obtain h1 | ⟨U, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul T (ex9 bs)) C4r) (Nat.mul N0 (Nat.add T (ex9 bs)))) (fun t => mrr .bad q (Nat.sub (Nat.add t N0) N) fun d => fc (Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0) K)
  · rw [h1] at h; cases h
  rw [h1, mrr] at h; clear h1
  obtain h1 | ⟨d, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul q (Nat.sub (Nat.add U N0) N)) C4r) (Nat.mul N0 (Nat.add q (Nat.sub (Nat.add U N0) N)))) (fun d => fc (Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0) K)
  · rw [h1] at h; cases h
  rw [h1, fc_eq] at h; clear h1
  obtain ⟨B, hB⟩ := pol_mask (Nat.sub (Nat.add (ex9 bs) N0) d)
  set b := Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0
  clear_value b
  rw [← hk] at h; clear hk
  beta_reduce at h
  obtain h1 | ⟨hs, h1⟩ := gd_cases (small T N b t) (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)))
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain h1 | ⟨hr, h1⟩ := gd_cases (range b) (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))
  · rw [h1] at h; cases h
  rw [h1, sq16] at h; clear h1
  obtain ⟨hr1, hr2⟩ := range_ok hB hr
  obtain h1 | ⟨d, h1, hd⟩ := red_has rc20 (z := St.bad) (a := Nat.add (Nat.mul b b) (Nat.add (Nat.mul N0 N0) B20)) (b := Nat.mul N0 (Nat.shiftLeft b 1))
    (k := fun d => fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)) (q := B*B)
    (f := fun v => (aeval v B/2^104)^2/2^16) (r := 0)
    (mul_coeff_zero hB.deg hB.deg) (fun k => (mul_coeff_abs hB.deg hB.coeff_abs hB.coeff_abs k).trans (by norm_num))
    (by show ((b*b+(N0*N0+B20):ℕ):ℤ)-((N0*b <<< 1:ℕ):ℤ) = _
        rw [Nat.shiftLeft_eq]; have h2 := hB.eq; push_cast; rw [h2, show pkz (B*B) = pkz B*pkz B from eval_mul]; ring)
    (fun v _ => by rw [map_mul, show (2:ℝ)^(120+104) = 2^104*2^104*2^16 by norm_num, abs_nonpos_iff]; field_simp; (try ring))
  · rw [h1] at h; cases h
  rw [h1, fc_eq, fc_eq] at h
  injection h with h1 h2 h3 h4
  exact ⟨h1.symm, b, d, B, h4.symm, hB, hr1, hr2, hd.mono (by rw [ep]; norm_num), small_ok hT hN hB hs⟩

/-- **one mesh point** -/
theorem solve_ok {hm t0 a n e qs bs e₁ q₁ b₁ : ℕ} {out out' : List (ℕ × ℕ)} {T N : ℤ[X]} (hT : Wide a T) (hN : Wide n N)
    (h : solve hm t0 a n (.ok e qs bs out) = .ok e₁ q₁ b₁ out') :
    e₁ = hm+expo a (e-hm) ∧ ∃ b d B, out' = (b,d)::out ∧ Out (t0+expo a (e-hm)) (expo a (e-hm)) T N b d B := by
  replace h : fc (expo a (Nat.sub e hm)) (fun m => gd (Nat.ble m 124) St.bad (fc (Nat.sub 124 m) fun s => fc (Nat.shiftLeft R24 (Nat.add s 124)) fun r =>
    fc (Nat.sub RF24 (Nat.shiftLeft r 1)) fun Mk => fc (Nat.shiftLeft M0 s) fun Me => lift s r Mk Me a fun T => lift s r Mk Me n fun N => fc (Nat.add hm m) fun e' => fc (rsc e e' qs) fun qs =>
      finish T N (Nat.add t0 m) e' qs bs out)) = .ok e₁ q₁ b₁ out' := h
  show e₁ = hm+expo a (Nat.sub e hm) ∧ ∃ b d B, out' = (b,d)::out ∧ Out (t0+expo a (Nat.sub e hm)) (expo a (Nat.sub e hm)) T N b d B
  generalize expo a (Nat.sub e hm) = m at h ⊢
  rw [fc_eq] at h
  obtain h1 | ⟨hm1, h1⟩ := gd_cases (Nat.ble m 124) (fc (Nat.sub 124 m) fun s => fc (Nat.shiftLeft R24 (Nat.add s 124)) fun r =>
    fc (Nat.sub RF24 (Nat.shiftLeft r 1)) fun Mk => fc (Nat.shiftLeft M0 s) fun Me => lift s r Mk Me a fun T => lift s r Mk Me n fun N => fc (Nat.add hm m) fun e' => fc (rsc e e' qs) fun qs =>
      finish T N (Nat.add t0 m) e' qs bs out)
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  simp only [fc_eq] at h
  have hm2 : m ≤ 124 := Nat.le_of_ble_eq_true hm1
  have hs : Nat.sub 124 m ≤ 124 := Nat.sub_le _ _
  have hsm : (2:ℝ)^(Nat.sub 124 m) = 2^124/2^m := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; show 124-m+m = 124; omega
  set s := Nat.sub 124 m
  clear_value s
  obtain h1 | ⟨U, pT, h1, hU, hU'⟩ := lift_ok (k := fun T => lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) n fun N =>
    finish T N (Nat.add t0 m) (Nat.add hm m) (rsc e (Nat.add hm m) qs) bs out) hs hT
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain h1 | ⟨V, pN, h1, hV, hV'⟩ := lift_ok (k := fun N => finish U N (Nat.add t0 m) (Nat.add hm m) (rsc e (Nat.add hm m) qs) bs out) hs hN
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain ⟨h1, b, d, B, h2, h3, h4, h5, h6, h7⟩ := finish_ok hU hV h
  refine ⟨h1, b, d, B, h2, h3, h4, h5, h6, fun v hv => ?_⟩
  have k1 := small_val hU.deg hV.deg h3.deg h7 hv
  have k2 := lift_val hT.1 hU.deg hU' hv
  have k3 := lift_val hN.1 hV.deg hV' hv
  rw [hsm] at k2 k3
  set x := aeval v B
  set y := aeval v T
  set z := aeval v N
  set y' := aeval v pT
  set z' := aeval v pN
  have e1 : y*2^m/2^228*(x/2^104)-z*2^m/2^228 = (y'*x-2^104*z')/2^208+((y/(2^124/2^m)-y')*(x/2^104)-(z/(2^124/2^m)-z'))/2^104 := by
    field_simp; (try ring)
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2^208 by positivity)]; exact div_le_div_of_nonneg_right k1 (by positivity)
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2^104 by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_mul, mul_add, mul_one]; exact add_le_add (mul_le_mul_of_nonneg_right k2 (abs_nonneg _)) k3
end Pan
end

/- Source module: CS3 -/
@[expose] public section

/-! Lane C, assembly: `SolveLayer`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Pan (Has Pol St c_stp run Out)
open Wits.Gaussian.V13.Flow (gauss)
variable {m : ℕ} {D : Desc m}

/-! ### Geometry of the mesh in whole numbers -/
/-- distance of two numbers -/
def nd (a b : ℕ) : ℕ := (a-b)+(b-a)
theorem nd_cast (a b : ℕ) : (nd a b:ℝ) = |(a:ℝ)-b| := by
  unfold nd; rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
theorem dist_eq (k : ℕ) (i : Fin (m+1)) : |mesh k-ctr D i| = nd k (D.C i)/135 := by
  rw [nd_cast, mesh, ctr, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 135 by norm_num)]; congr 2; ring
theorem near_mk {k : ℕ} {n : Fin (m+1)} (h1 : nd k (D.C n) ≤ 1361) (h2 : ∀ i, nd k (D.C n) ≤ nd k (D.C i)+1 ∧ (nd k (D.C n)+850 ≤ nd k (D.C i) ∨ nd k (D.C i) ≤ 1566))
    (h3 : D.sh n ≤ 48) : Near D (mesh k) n := by
  refine ⟨?_, fun i => ⟨?_, fun hi => ?_⟩, h3⟩
  · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)
  · rw [dist_eq, dist_eq]
    have : (nd k (D.C n):ℝ) ≤ nd k (D.C i)+1 := by exact_mod_cast (h2 i).1
    linarith
  · rw [dist_eq] at hi ⊢; rw [dist_eq]
    rcases (h2 i).2 with h | h
    · have : (nd k (D.C n):ℝ)+850 ≤ nd k (D.C i) := by exact_mod_cast h
      linarith
    · have : (nd k (D.C i):ℝ) ≤ 1566 := by exact_mod_cast h
      linarith

/-- the part of `Fits` that is used -/
structure Geo (D : Desc m) : Prop where
  left : 2000 ≤ D.c 0
  right : D.c m ≤ 14200
  gaps : ∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
  exponents : ∀ i, D.sh i ≤ 48
theorem c_eq (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem c_eq' {n : ℕ} (h : n < m+1) : D.c n = D.C ⟨n,h⟩ := c_eq ⟨n,h⟩
theorem ex_eq {n : ℕ} (h : n < m+1) : D.ex n = D.sh ⟨n,h⟩ := by unfold Desc.ex; rw [dif_pos h]
theorem c_mono (hg : Geo D) {a : ℕ} : ∀ t, a+t ≤ m → D.c a+850*t ≤ D.c (a+t) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih => intro h; have h1 := ih (by omega); have h2 := (hg.gaps (a+t) (by omega)).1; show D.c a+850*(t+1) ≤ D.c (a+t+1); linarith only [h1,h2]
theorem c_le (hg : Geo D) {a b : ℕ} (h : a ≤ b) (hb : b ≤ m) : D.c a+850*(b-a) ≤ D.c b := by
  have := c_mono hg (a := a) (b-a) (by omega); rwa [Nat.add_sub_cancel' h] at this

theorem c_K_zero : D.K 0 = D.c 0-1361 := by simp [Desc.K]
theorem K_mid {j : ℕ} (h : 1 ≤ j) (h' : j ≤ m+1) : D.K j = D.c (j-1) := by unfold Desc.K; rw [if_neg (by omega), if_pos h']
theorem K_end : D.K (m+1+1) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega), if_neg (by omega)]

/-- what is needed at one mesh point of a block -/
def Place (D : Desc m) (hm t0 k : ℕ) : Prop := |mesh k| ≤ 56 ∧ ∃ (n : Fin (m+1)) (τ : ℕ), Near D (mesh k) n ∧ t0+D.sh n ≤ hm+τ ∧ Tol |mesh k-ctr D n| τ D.κ

theorem mesh_abs {k : ℕ} (h1 : 639 ≤ k) (h2 : k ≤ 15562) : |mesh k| ≤ 56 := by
  have h3 : (639:ℝ) ≤ k := by exact_mod_cast h1
  have h4 : (k:ℝ) ≤ 15562 := by exact_mod_cast h2
  unfold mesh; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tol_end (h : D.Good) {x : ℝ} (hx : x ≤ 1361/135) : Tol x D.tE D.κ := by
  rcases h.tol with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · exact .endC hx h1 h3
  · exact .endF hx h1 h3
theorem tol_in (h : D.Good) {x : ℝ} (hx : x ≤ 40/9) : Tol x D.tM D.κ := by
  rcases h.tol with ⟨_, h1, h3⟩ | ⟨_, h1, h3⟩
  · exact .inC hx h1 h3
  · exact .inF hx h1 h3

/-- every point of a segment lies near the cell its block belongs to -/
theorem places (h : D.Good) (hg : Geo D) {j : ℕ} {s : Pan.Sg} (hj : j ≤ m+1) (hs : SegFits D j s) :
    (∀ l < s.b.n, Place D s.b.hm s.b.t0 (s.b.k0+l)) ∧ ∀ l < s.b'.n, Place D s.b'.hm s.b'.t0 (s.b'.k0+l) := by
  have g1 := hg.left; have g2 := hg.right
  have g3 := c_le hg (Nat.zero_le m) le_rfl
  have hst := hs.start; have hsp := hs.stop; have hmi := hs.mid
  have inner : 1 ≤ j → j ≤ m → ∀ i : Fin (m+1), (D.C i ≤ D.c (j-1)) ∨ (D.c j ≤ D.C i) := by
    intro h1 h2 i
    rw [← c_eq i]
    rcases Nat.lt_or_ge i.val j with hi | hi
    · left; have := c_le hg (a := i.val) (b := j-1) (by omega) (by omega); omega
    · right; have := c_le hg hi (by omega); omega
  constructor
  · intro l hl
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · -- in front of the first centre
      subst h0
      have hn := hs.ends (Or.inl rfl)
      rw [K_mid (by omega) (by omega)] at hsp; rw [c_K_zero] at hst
      simp only [Nat.zero_add, Nat.sub_self] at hsp
      have hc : D.C 0 = D.c 0 := (c_eq (D := D) 0).symm
      have hd : nd (s.b.k0+l) (D.C 0) ≤ 1361 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), 0, D.tE, near_mk hd (fun i => ?_) (hg.exponents 0), ?_, tol_end h ?_⟩
      · rcases Nat.eq_zero_or_pos i.val with hi | hi
        · have : i = 0 := Fin.ext hi
          subst this; exact ⟨by omega, Or.inr (by omega)⟩
        · have h1 := c_le hg (show 1 ≤ i.val from hi) (by omega : i.val ≤ m)
          have h2 := c_le hg (Nat.zero_le 1) (by omega : 1 ≤ m)
          rw [c_eq i] at h1
          unfold nd; omega
      · have := hs.first rfl; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num)
    rcases Nat.lt_or_ge m j with h1 | h1
    · -- behind the last centre
      have h2 : j = m+1 := by omega
      subst h2
      have hn := hs.ends (Or.inr rfl)
      rw [K_end] at hsp; rw [K_mid (by omega) (by omega)] at hst
      simp only [Nat.add_sub_cancel] at hst
      have hc : D.C (Fin.last m) = D.c m := (c_eq (D := D) (Fin.last m)).symm
      have hd : nd (s.b.k0+l) (D.C (Fin.last m)) ≤ 1361 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), Fin.last m, D.tE, near_mk hd (fun i => ?_) (hg.exponents _), ?_, tol_end h ?_⟩
      · rcases Nat.lt_or_ge i.val m with hi | hi
        · have h1 := c_le hg hi.le le_rfl
          rw [c_eq i] at h1
          unfold nd; omega
        · have : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst this; exact ⟨by omega, Or.inr (by omega)⟩
      · have := hs.last rfl; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num)
    · -- between two centres, left half
      have hh := hs.half h0 h1
      have hgap := hg.gaps (j-1) (by omega)
      rw [Nat.sub_add_cancel h0] at hgap
      rw [K_mid h0 (by omega)] at hst
      have h2 := c_le hg (Nat.zero_le (j-1)) (by omega : j-1 ≤ m)
      have h3 := c_le hg (show j ≤ m from h1) le_rfl
      have hc : D.C ⟨j-1, by omega⟩ = D.c (j-1) := (c_eq' _).symm
      have hd : nd (s.b.k0+l) (D.C ⟨j-1, by omega⟩) ≤ 600 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), ⟨j-1, by omega⟩, D.tM, near_mk (by omega) (fun i => ?_) (hg.exponents _), ?_, tol_in h ?_⟩
      · have := inner h0 h1 i; unfold nd; omega
      · have := (hs.inner h0 h1).1; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; refine (div_le_div_of_nonneg_right (show (nd (s.b.k0+l) (D.C ⟨j-1, by omega⟩):ℝ) ≤ 600 by exact_mod_cast hd) (by norm_num)).trans (by norm_num)
  · intro l hl
    have h0 : 1 ≤ j := by
      by_contra hh; have h9 : j = 0 := by omega
      have := hs.ends (Or.inl h9); omega
    have h1 : j ≤ m := by
      by_contra hh; have h9 : j = m+1 := by omega
      have := hs.ends (Or.inr h9); omega
    have hh := hs.half h0 h1
    have hgap := hg.gaps (j-1) (by omega)
    rw [Nat.sub_add_cancel h0] at hgap
    rw [K_mid h0 (by omega)] at hst
    rw [K_mid (by omega) (by omega), Nat.add_sub_cancel] at hsp
    have hk : s.b'.k0 = s.b.k0+s.b.n := by rcases hmi with h | h; · omega
                                           · exact h
    have h2 := c_le hg (Nat.zero_le (j-1)) (by omega : j-1 ≤ m)
    have h3 := c_le hg (show j ≤ m from h1) le_rfl
    have hc : D.C ⟨j, by omega⟩ = D.c j := (c_eq' _).symm
    have hd : nd (s.b'.k0+l) (D.C ⟨j, by omega⟩) ≤ 600 := by unfold nd; omega
    refine ⟨mesh_abs (by omega) (by omega), ⟨j, by omega⟩, D.tM, near_mk (by omega) (fun i => ?_) (hg.exponents _), ?_, tol_in h ?_⟩
    · have := inner h0 h1 i; unfold nd; omega
    · have := (hs.inner h0 h1).2; rwa [ex_eq (by omega)] at this
    · rw [dist_eq]; refine (div_le_div_of_nonneg_right (show (nd (s.b'.k0+l) (D.C ⟨j, by omega⟩):ℝ) ≤ 600 by exact_mod_cast hd) (by norm_num)).trans (by norm_num)

/-! ### One point -/
/-- the exponent is large enough in front of the point `k` -/
def Big (D : Desc m) (k e : ℕ) : Prop := 1/32 ≤ (2:ℝ)^e/2^20*massAt D 0 (mesh k) 0
/-- the claim on one result: `B` is the polynomial of the receiver value -/
structure Val (D : Desc m) (k : ℕ) (x : ℕ × ℕ) (B : ℤ[X]) : Prop where
  pol : Pol x.1 B
  sq : Has x.2 (fun v => (aeval v B/2^104)^2/2^16) 6e-15
  range : ∀ v : ℝ, |v| ≤ 1 → |aeval v B/2^104/540-60| ≤ 64
  close : ∀ v : ℝ, |v| ≤ 1 → |(D.F v).grid (mesh k)-mesh k| ≤ 12
  near : ∀ v : ℝ, |v| ≤ 1 → ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
    gauss (mesh k-(D.F v).r i z)*|(aeval v B/2^104/540-60)-(D.F v).grid (mesh k)| ≤ 1.6e-15*exp (-|mesh k-(D.F v).r i z|)+D.κ

theorem val_range {B : ℤ[X]} (h0 : ∀ k, 24 ≤ k → B.coeff k = 0) (h1 : 0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) (h2 : ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k))
    {v : ℝ} (hv : |v| ≤ 1) : -1024 ≤ aeval v B/2^104 ∧ aeval v B/2^104 ≤ 66560 := by
  have h3 : |aeval v B-B.coeff 0| ≤ 2^114 := by
    rw [Pan.aeval_eq (n := 23+1) (by norm_num) h0, sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => (2:ℝ)^(113-k)) fun k hk => ?_).trans (by simp only [sum_range_succ, sum_range_zero]; norm_num))
    have hk' := Finset.mem_range.mp hk
    beta_reduce
    rw [abs_mul, abs_pow, ← mul_one ((2:ℝ)^(113-k))]
    refine mul_le_mul ?_ (pow_le_one₀ (abs_nonneg _) hv) (by positivity) (by positivity)
    have := h2 (k+1) (by omega) (by omega)
    rw [show 114-(k+1) = 113-k by omega] at this; exact_mod_cast this
  have h4 : (0:ℝ) ≤ B.coeff 0 := by exact_mod_cast h1.1
  have h5 : (B.coeff 0:ℝ) ≤ 2^120 := by exact_mod_cast h1.2
  have h6 := abs_le.mp h3
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [h6.1, h6.2]

theorem c_step_ok (h : D.Good) (hs : Sizes D) {d k0 n hm t0 a b : ℕ} (hS : Sums D d k0 n hm a b) (hP : ∀ l < n, Place D hm t0 (k0+l)) :
    ∀ l < n, ∀ e qs bs out e₁ q₁ b₁ out₁, Big D (k0+l) e → c_stp hm t0 6144 a b l (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁ →
      Big D (k0+(l+1)) e₁ ∧ ∃ x, out₁ = x::out ∧ ∃ B, Val D (k0+l) x B := by
  intro l hl e qs bs out e₁ q₁ b₁ out₁ hI hstp
  obtain ⟨T, N, hT, hN, hv⟩ := hS.2.2.2 l hl
  obtain ⟨hy, c, τ, hnr, ht, hc⟩ := hP l hl
  have h00 : |(0:ℝ)| ≤ 1 := by norm_num
  have hA0 := at_of h h00
  have hW : 0 < massAt D 0 (mesh (k0+l)) 0 := by rw [massAt_eq]; exact mul_pos (mul_pos (by positivity) K5_pos) (tot_pos hA0 _)
  have hm0 : massAt D hm (mesh (k0+l)) 0 = 2^hm*massAt D 0 (mesh (k0+l)) 0 := by rw [massAt_eq, massAt_eq]; ring
  have hT0 := (hv 0 h00).1
  have hz : aeval (0:ℝ) T = (T.coeff 0:ℝ) := by
    rw [Pan.aeval_eq (n := 23+1) (by norm_num) hT.1, sum_range_succ', pow_zero, mul_one]; simp
  rw [hz, hm0] at hT0
  have hT1 := abs_le.mp hT0
  set W := massAt D 0 (mesh (k0+l)) 0 with hWd
  have hMp : (0:ℝ) < 2^hm*W := by positivity
  have hc0 : 0 ≤ T.coeff 0 := by
    have : (0:ℝ) ≤ T.coeff 0/2^208 := by nlinarith [hT1.1]
    have h2 : (0:ℝ) ≤ T.coeff 0 := by rwa [le_div_iff₀ (by positivity), zero_mul] at this
    exact_mod_cast h2
  obtain ⟨he, b, dd, B, ho, hO⟩ := Pan.solve_ok hT hN hstp
  have hex := Pan.expo_ok (m := e-hm) hT hc0
  change e₁ = hm+Pan.expo (a/2^(6144*l)%2^6144) (e-hm) at he
  change Out (t0+Pan.expo (a/2^(6144*l)%2^6144) (e-hm)) (Pan.expo (a/2^(6144*l)%2^6144) (e-hm)) T N b dd B at hO
  set μ := Pan.expo (a/2^(6144*l)%2^6144) (e-hm) with hμ
  change min 1 (16*((T.coeff 0:ℝ)*2^(e-hm)/2^228)) ≤ (T.coeff 0:ℝ)*2^μ/2^228 at hex
  -- the exponent
  have hbig : 0.49 ≤ (2:ℝ)^(hm+μ)/2^20*W := by
    have e1 : ∀ q : ℕ, (T.coeff 0:ℝ)*2^q/2^228 = T.coeff 0/2^208*(2^q/2^20) := fun q => by rw [show (2:ℝ)^228 = 2^208*2^20 by norm_num]; field_simp
    rw [e1, e1] at hex
    have p1 : (T.coeff 0:ℝ)/2^208*(2^μ/2^20) ≤ (1+1e-3)*(2^hm*W*(2^μ/2^20)) := by
      refine (mul_le_mul_of_nonneg_right (show (T.coeff 0:ℝ)/2^208 ≤ (1+1e-3)*(2^hm*W) by linarith [hT1.2]) (by positivity)).trans (le_of_eq (by ring))
    have p2 : (1:ℝ)/32 ≤ 2^hm*W*(2^(e-hm)/2^20) := by
      have p3 : (2:ℝ)^e ≤ 2^hm*2^(e-hm) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have p4 : (1:ℝ)/32 ≤ 2^hm*2^(e-hm)/2^20*W := hI.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right p3 (by positivity)) hW.le)
      exact p4.trans (le_of_eq (by ring))
    have p5 := big_of (by positivity) (by positivity) hT0 hMp p1 p2 hex
    exact p5.trans (le_of_eq (by rw [pow_add]; ring))
  refine ⟨?_, (b,dd), ho, B, hO.pol, hO.sq, fun v hv1 => ?_, fun v hv1 => grid_close hs hv1 (at_of h hv1) hnr, fun v hv1 i z hz1 => ?_⟩
  · rw [Big, he]
    have e2 : mesh (k0+(l+1)) = mesh (k0+l)+1/135 := by unfold mesh; push_cast; ring
    have e3 : 1/4*W ≤ massAt D 0 (mesh (k0+(l+1))) 0 := by
      rw [e2, hWd, massAt_eq, massAt_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tot_step hA0 hy) (mul_nonneg (by positivity) K5_pos.le)
    have e4 := mul_le_mul_of_nonneg_left e3 (show (0:ℝ) ≤ 2^(hm+μ)/2^20 by positivity)
    linarith
  · have := val_range hO.pol.deg hO.zero hO.rest hv1
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hb := val_range hO.pol.deg hO.zero hO.rest hv1
    have hr := hO.res v hv1
    refine point_near hs hv1 hz1 (at_of h hv1) hA0 hnr (hm := hm) (t0 := t0) (μ := μ) (θ := aeval v T/2^208) (ν := aeval v N/2^208) ht hc (hv v hv1).1
      ((hv v hv1).2 i z hz1) ?_ hbig (abs_le.mpr ⟨by linarith [hb.1], hb.2⟩)
    refine le_trans (le_of_eq ?_) hr
    congr 1; rw [show (2:ℝ)^228 = 2^208*2^20 by norm_num]; field_simp

/-- **one block** -/
theorem block_ok (h : D.Good) (hs : Sizes D) {d k0 n hm t0 a b : ℕ} (hS : Sums D d k0 n hm a b) (hP : ∀ l < n, Place D hm t0 (k0+l))
    {e qs bs e₁ q₁ b₁ : ℕ} {out out₁ : List (ℕ × ℕ)} (hI : Big D k0 e)
    (hw : Pan.walk hm t0 d n (Nat.shiftLeft 6144 d) a b 0 0 (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁) :
    Big D (k0+n) e₁ ∧ ∃ L : List (ℕ × ℕ), out₁ = L++out ∧ L.length = n ∧ ∀ l < n, ∃ B, Val D (k0+(n-1-l)) (L.getD l (0,0)) B := by
  have e1 : Nat.shiftLeft 6144 d = 6144*2^d := by show 6144 <<< d = _; rw [Nat.shiftLeft_eq]
  rw [e1, Pan.walk_eq _ _ _ _ _ _ _ _ hS.2.1 hS.2.2.1, min_eq_left hS.1] at hw
  exact Pan.run_ok (I := fun l e => Big D (k0+l) e) (Q := fun l x => ∃ B, Val D (k0+l) x B) (c_step_ok h hs hS hP) hI n le_rfl hw

/-- the state in front of a segment -/
theorem start_ok (h : D.Good) (hs : Sizes D) (hg : Geo D) {j e : ℕ} (hj : j ≤ m+1) (he : (if j = 0 then D.ex 0+112 else D.ex (j-1)+36) ≤ e) : Big D (D.K j) e := by
  have h00 : |(0:ℝ)| ≤ 1 := by norm_num
  have hA := at_of h h00
  have g1 := hg.left
  rw [Big]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; rw [if_pos rfl, ex_eq (by omega)] at he
    have hx : mesh (D.K 0)-ctr D 0 = -(1361/135) := by
      have e2 : D.C 0 = D.c 0 := (c_eq (D := D) 0).symm
      rw [c_K_zero, mesh, ctr, e2, Nat.cast_sub (by omega)]; push_cast; ring
    have h1 := mass_lo hs h00 hA 0 0 (y := mesh (D.K 0))
    rw [hx] at h1
    have h2 : (1:ℝ)/2^76*(1/5) ≤ exp (-((-(1361/135))^2/2)-0.2701*|(-(1361/135):ℝ)|) := by
      refine e53.trans (exp_le_exp.mpr ?_); rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
    have h3 : (2:ℝ)^(D.sh 0)*2^112 ≤ 2^e := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he
    have h4 : (0:ℝ) < 2^(D.sh 0) := by positivity
    calc (1:ℝ)/32 ≤ 2^112/2^20*(1/2^16*0.187*(1/2^76*(1/5))) := by norm_num
      _ = 2^(D.sh 0)*2^112/2^20*(2^0/2^16*0.187/2^(D.sh 0)*(1/2^76*(1/5))) := by field_simp; (try ring)
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1) (by positivity) (by positivity)
  · rw [if_neg (by omega), ex_eq (by omega)] at he
    have hx : mesh (D.K j)-ctr D ⟨j-1, by omega⟩ = 0 := by
      have e2 : D.C ⟨j-1, by omega⟩ = D.c (j-1) := (c_eq' _).symm
      rw [K_mid h0 hj, mesh, ctr, e2]; ring
    have h1 := mass_lo hs h00 hA ⟨j-1, by omega⟩ 0 (y := mesh (D.K j))
    rw [hx] at h1
    simp only [abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    set q := D.sh ⟨j-1, by omega⟩
    have h3 : (2:ℝ)^q*2^36 ≤ 2^e := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he
    have h4 : (0:ℝ) < 2^q := by positivity
    calc (1:ℝ)/32 ≤ 2^36/2^20*(1/2^16*0.187) := by norm_num
      _ = 2^q*2^36/2^20*(1/2^16*0.187/2^q) := by field_simp; (try ring)
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) (by simpa using h1) (by positivity) (by positivity)

/-- **Layer 4** -/
theorem solve_layer : SolveLayer := by
  intro m D g p j s a b a' b' e qs bs out h hf hs hj hsf hS hS' hw
  have hg : Geo D := ⟨hf.left, hf.right, hf.gaps, hf.exponents⟩
  obtain ⟨hP, hP'⟩ := places h hg hj hsf
  obtain ⟨e₀, q₀, b₀, hst, he⟩ := hsf.st
  have hI := start_ok h hs hg hj he
  rw [hst] at hw
  rcases h1 : Pan.walk s.b.hm s.b.t0 (dep m j) s.b.n (Nat.shiftLeft 6144 (dep m j)) a b 0 0 (.ok e₀ q₀ b₀ []) with _ | ⟨e₁, q₁, b₁, out₁⟩
  · rw [h1] at hw; cases hw
  rw [h1] at hw
  replace hw : Pan.walk s.b'.hm s.b'.t0 (dep m j) s.b'.n (Nat.shiftLeft 6144 (dep m j)) a' b' 0 0 (.ok e₁ q₁ b₁ out₁) = .ok e qs bs out := hw
  obtain ⟨hI1, L, hL, hLn, hLv⟩ := block_ok h hs hS hP (by rw [hsf.start]; exact hI) h1
  rw [List.append_nil] at hL; subst hL
  have hstop := hsf.stop; have hstart := hsf.start
  -- all results in one list
  have key : out.length = D.K (j+1)-D.K j ∧ ∀ l < out.length, ∃ B, Val D (D.K (j+1)-1-l) (out.getD l (0,0)) B := by
    rcases Nat.eq_zero_or_pos s.b'.n with hn | hn
    · rw [hn] at hw
      have h2 := Pan.walk_eq s.b'.hm s.b'.t0 6144 (dep m j) 0 a' b' (.ok e₁ q₁ b₁ out₁) hS'.2.1 hS'.2.2.1
      rw [show 6144*2^(dep m j) = Nat.shiftLeft 6144 (dep m j) from (Nat.shiftLeft_eq _ _).symm, hw, Nat.zero_min] at h2
      injection h2 with _ _ _ h3
      rw [h3]; refine ⟨by omega, fun l hl => ?_⟩
      have := hLv l (by omega); rwa [show s.b.k0+(s.b.n-1-l) = D.K (j+1)-1-l by omega] at this
    · have hk : s.b'.k0 = s.b.k0+s.b.n := by rcases hsf.mid with h | h; · omega
                                             · exact h
      obtain ⟨_, L', hL', hLn', hLv'⟩ := block_ok h hs hS' hP' (by rw [hk]; exact hI1) hw
      have hlen : out.length = s.b'.n+s.b.n := by rw [hL', List.length_append, hLn, hLn']
      refine ⟨by omega, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l s.b'.n with h2 | h2
      · have := hLv' l h2
        rw [hL', List.getD_append _ _ _ _ (by omega)]
        rwa [show s.b'.k0+(s.b'.n-1-l) = D.K (j+1)-1-l by omega] at this
      · have := hLv (l-s.b'.n) (by omega)
        rw [hL', List.getD_append_right _ _ _ _ (by omega), hLn']
        rwa [show s.b.k0+(s.b.n-1-(l-s.b'.n)) = D.K (j+1)-1-l by omega] at this
  obtain ⟨hlen, hall⟩ := key
  have hall' : ∀ k, ∃ B, D.K j ≤ k → k < D.K (j+1) → Val D k (out.getD (D.K (j+1)-1-k) (0,0)) B := by
    intro k
    by_cases hk : D.K j ≤ k ∧ k < D.K (j+1)
    · obtain ⟨B, hB⟩ := hall (D.K (j+1)-1-k) (by omega)
      rw [show D.K (j+1)-1-(D.K (j+1)-1-k) = k by omega] at hB
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose B hB using hall'
  have hB' : ∀ n < out.length, Val D (D.K (j+1)-1-n) (out.getD n (0,0)) (B (D.K (j+1)-1-n)) := by
    intro n hn
    have := hB (D.K (j+1)-1-n) (by omega) (by omega)
    rwa [show D.K (j+1)-1-(D.K (j+1)-1-n) = n by omega] at this
  have e1 : ∀ x : ℝ, 540*(x/540-60+60) = x := fun x => by ring
  refine ⟨fun k v => aeval v (B k)/2^104/540-60, hlen, fun n hn => ?_, fun n hn => ?_, fun k v hv h1 h2 => (hB k h1 h2).range v hv,
    fun k v hv h1 h2 => (hB k h1 h2).close v hv, fun k v hv h1 h2 => (hB k h1 h2).near v hv⟩
  · exact ⟨_, (hB' n hn).pol, fun v _ => by beta_reduce; rw [e1, sub_self, abs_zero]⟩
  · exact (hB' n hn).sq.congr fun v _ => by beta_reduce; rw [e1]
end PanPlan
end
end

/- Source module: PanJoin_T -/
@[expose] public section

/-! The premises of E.18 (`ArcPrice`, `LateRows 3.1838`, `EarlyLoose 3.1838`, `WideNear`) of `all_nine` and `theorem61_split_nine` from the 15 panels, without
further premises. No node statement of E.18 is used. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
/-- all layers -/
theorem layers : Layers := ⟨table_layer,A.cell_layer,sum_layer,solve_layer,row_layer,force_layer,weightLayer,curveLayer,scoreLayer⟩
namespace Static
theorem ran_d0 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d0 sgf_d0 Pan.gp_d0 := by
  refine ⟨Pan.as_d0,[Pan.sd_d0_0,Pan.sd_d0_1,Pan.sd_d0_2,Pan.sd_d0_3,Pan.sd_d0_4,Pan.sd_d0_5,Pan.sd_d0_6,Pan.sd_d0_7,Pan.sd_d0_8,Pan.sd_d0_9,Pan.sd_d0_10,Pan.sd_d0_11,Pan.sd_d0_12],Pan.tG_d0,Pan.tA_d0,rfl,fun j hj => ?_,Pan.tF_d0,Pan.tX_d0⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d1 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d1 sgf_d1 Pan.gp_d1 := by
  refine ⟨Pan.as_d1,[Pan.sd_d1_0,Pan.sd_d1_1,Pan.sd_d1_2,Pan.sd_d1_3,Pan.sd_d1_4,Pan.sd_d1_5,Pan.sd_d1_6,Pan.sd_d1_7,Pan.sd_d1_8,Pan.sd_d1_9,Pan.sd_d1_10,Pan.sd_d1_11,Pan.sd_d1_12],Pan.tG_d1,Pan.tA_d1,rfl,fun j hj => ?_,Pan.tF_d1,Pan.tX_d1⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d2 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d2 sgf_d2 Pan.gp_d2 := by
  refine ⟨Pan.as_d2,[Pan.sd_d2_0,Pan.sd_d2_1,Pan.sd_d2_2,Pan.sd_d2_3,Pan.sd_d2_4,Pan.sd_d2_5,Pan.sd_d2_6,Pan.sd_d2_7,Pan.sd_d2_8,Pan.sd_d2_9,Pan.sd_d2_10,Pan.sd_d2_11,Pan.sd_d2_12],Pan.tG_d2,Pan.tA_d2,rfl,fun j hj => ?_,Pan.tF_d2,Pan.tX_d2⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d3 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d3 sgf_d3 Pan.gp_d3 := by
  refine ⟨Pan.as_d3,[Pan.sd_d3_0,Pan.sd_d3_1,Pan.sd_d3_2,Pan.sd_d3_3,Pan.sd_d3_4,Pan.sd_d3_5,Pan.sd_d3_6,Pan.sd_d3_7,Pan.sd_d3_8,Pan.sd_d3_9,Pan.sd_d3_10,Pan.sd_d3_11,Pan.sd_d3_12],Pan.tG_d3,Pan.tA_d3,rfl,fun j hj => ?_,Pan.tF_d3,Pan.tX_d3⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d4 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d4 sgf_d4 Pan.gp_d4 := by
  refine ⟨Pan.as_d4,[Pan.sd_d4_0,Pan.sd_d4_1,Pan.sd_d4_2,Pan.sd_d4_3,Pan.sd_d4_4,Pan.sd_d4_5,Pan.sd_d4_6,Pan.sd_d4_7,Pan.sd_d4_8,Pan.sd_d4_9,Pan.sd_d4_10,Pan.sd_d4_11,Pan.sd_d4_12],Pan.tG_d4,Pan.tA_d4,rfl,fun j hj => ?_,Pan.tF_d4,Pan.tX_d4⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d5 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d5 sgf_d5 Pan.gp_d5 := by
  refine ⟨Pan.as_d5,[Pan.sd_d5_0,Pan.sd_d5_1,Pan.sd_d5_2,Pan.sd_d5_3,Pan.sd_d5_4,Pan.sd_d5_5,Pan.sd_d5_6,Pan.sd_d5_7,Pan.sd_d5_8,Pan.sd_d5_9,Pan.sd_d5_10,Pan.sd_d5_11,Pan.sd_d5_12],Pan.tG_d5,Pan.tA_d5,rfl,fun j hj => ?_,Pan.tF_d5,Pan.tX_d5⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d6 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d6 sgf_d6 Pan.gp_d6 := by
  refine ⟨Pan.as_d6,[Pan.sd_d6_0,Pan.sd_d6_1,Pan.sd_d6_2,Pan.sd_d6_3,Pan.sd_d6_4,Pan.sd_d6_5,Pan.sd_d6_6,Pan.sd_d6_7,Pan.sd_d6_8,Pan.sd_d6_9,Pan.sd_d6_10,Pan.sd_d6_11,Pan.sd_d6_12],Pan.tG_d6,Pan.tA_d6,rfl,fun j hj => ?_,Pan.tF_d6,Pan.tX_d6⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d7 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d7 sgf_d7 Pan.gp_d7 := by
  refine ⟨Pan.as_d7,[Pan.sd_d7_0,Pan.sd_d7_1,Pan.sd_d7_2,Pan.sd_d7_3,Pan.sd_d7_4,Pan.sd_d7_5,Pan.sd_d7_6,Pan.sd_d7_7,Pan.sd_d7_8,Pan.sd_d7_9,Pan.sd_d7_10,Pan.sd_d7_11,Pan.sd_d7_12],Pan.tG_d7,Pan.tA_d7,rfl,fun j hj => ?_,Pan.tF_d7,Pan.tX_d7⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d8 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d8 sgf_d8 Pan.gp_d8 := by
  refine ⟨Pan.as_d8,[Pan.sd_d8_0,Pan.sd_d8_1,Pan.sd_d8_2,Pan.sd_d8_3,Pan.sd_d8_4,Pan.sd_d8_5,Pan.sd_d8_6,Pan.sd_d8_7,Pan.sd_d8_8,Pan.sd_d8_9,Pan.sd_d8_10,Pan.sd_d8_11,Pan.sd_d8_12],Pan.tG_d8,Pan.tA_d8,rfl,fun j hj => ?_,Pan.tF_d8,Pan.tX_d8⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d9 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d9 sgf_d9 Pan.gp_d9 := by
  refine ⟨Pan.as_d9,[Pan.sd_d9_0,Pan.sd_d9_1,Pan.sd_d9_2,Pan.sd_d9_3,Pan.sd_d9_4,Pan.sd_d9_5,Pan.sd_d9_6,Pan.sd_d9_7,Pan.sd_d9_8,Pan.sd_d9_9,Pan.sd_d9_10,Pan.sd_d9_11,Pan.sd_d9_12],Pan.tG_d9,Pan.tA_d9,rfl,fun j hj => ?_,Pan.tF_d9,Pan.tX_d9⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d10 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d10 sgf_d10 Pan.gp_d10 := by
  refine ⟨Pan.as_d10,[Pan.sd_d10_0,Pan.sd_d10_1,Pan.sd_d10_2,Pan.sd_d10_3,Pan.sd_d10_4,Pan.sd_d10_5,Pan.sd_d10_6,Pan.sd_d10_7,Pan.sd_d10_8,Pan.sd_d10_9,Pan.sd_d10_10,Pan.sd_d10_11,Pan.sd_d10_12],Pan.tG_d10,Pan.tA_d10,rfl,fun j hj => ?_,Pan.tF_d10,Pan.tX_d10⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d11 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d11 sgf_d11 Pan.gp_d11 := by
  refine ⟨Pan.as_d11,[Pan.sd_d11_0,Pan.sd_d11_1,Pan.sd_d11_2,Pan.sd_d11_3,Pan.sd_d11_4,Pan.sd_d11_5,Pan.sd_d11_6,Pan.sd_d11_7,Pan.sd_d11_8,Pan.sd_d11_9,Pan.sd_d11_10,Pan.sd_d11_11,Pan.sd_d11_12],Pan.tG_d11,Pan.tA_d11,rfl,fun j hj => ?_,Pan.tF_d11,Pan.tX_d11⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_s12 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_s12 sgf_s12 Pan.gp_s12 := by
  refine ⟨Pan.as_s12,[Pan.sd_s12_0,Pan.sd_s12_1,Pan.sd_s12_2,Pan.sd_s12_3,Pan.sd_s12_4,Pan.sd_s12_5,Pan.sd_s12_6,Pan.sd_s12_7,Pan.sd_s12_8,Pan.sd_s12_9,Pan.sd_s12_10,Pan.sd_s12_11,Pan.sd_s12_12],Pan.tG_s12,Pan.tA_s12,rfl,fun j hj => ?_,Pan.tF_s12,Pan.tX_s12⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_q13 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_q13 sgf_q13 Pan.gp_q13 := by
  refine ⟨Pan.as_q13,[Pan.sd_q13_0,Pan.sd_q13_1,Pan.sd_q13_2,Pan.sd_q13_3,Pan.sd_q13_4,Pan.sd_q13_5,Pan.sd_q13_6,Pan.sd_q13_7,Pan.sd_q13_8,Pan.sd_q13_9,Pan.sd_q13_10,Pan.sd_q13_11,Pan.sd_q13_12],Pan.tG_q13,Pan.tA_q13,rfl,fun j hj => ?_,Pan.tF_q13,Pan.tX_q13⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_x0 : Ran Pan.hsA Pan.hrA 12 Pan.gdw Pan.pd_x0 sgf_x0 Pan.gp_x0 := by
  refine ⟨Pan.as_x0,[Pan.sd_x0_0,Pan.sd_x0_1,Pan.sd_x0_2,Pan.sd_x0_3,Pan.sd_x0_4,Pan.sd_x0_5,Pan.sd_x0_6,Pan.sd_x0_7,Pan.sd_x0_8,Pan.sd_x0_9,Pan.sd_x0_10,Pan.sd_x0_11,Pan.sd_x0_12,Pan.sd_x0_13],Pan.tG_x0,Pan.tA_x0,rfl,fun j hj => ?_,Pan.tF_x0,Pan.tX_x0⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_12⟩
  | 13,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_13⟩
  | n+14,h => exact absurd h (by omega)
/-- **the 15 panels** -/
theorem panels : Panels Pan.hsA Pan.hrA := panels_of Pan.tab_a Pan.tab_w ran_d0 ran_d1 ran_d2 ran_d3 ran_d4 ran_d5 ran_d6 ran_d7 ran_d8 ran_d9 ran_d10 ran_d11 ran_s12 ran_q13 ran_x0
end Static
end PanPlan
namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Need (WideNear)
open Reference (benchmark)
/-- the new part of E.18 alone, from the two reads of the base -/
theorem premises_core (b₁ : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Set.Ioo (2.60e-16:ℝ) 2.602e-16)
    (b₂ : ∃ d, HasDerivAt wideCost d phase ∧ |d| < 1e-24) : ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear :=
  premises_of_panels b₁ b₂ PanPlan.layers PanPlan.Static.panels
end Wits.Gaussian.V14.Split
end
end
