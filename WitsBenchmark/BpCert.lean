/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BpChk
public import WitsBenchmark.BpSide

public import WitsBenchmark.CP52Strip



/- Source module: BpFin -/
@[expose] public section

/-! From the windowed sums with computed receivers to the full lattice sums with the true receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- a term of the slope row under small changes -/
theorem f1_change {c : ℝ} (hc : CC c) {w w' v v' a η B : ℝ} (hη : |v-v'| ≤ η) (hη1 : η ≤ 1e-60) (hw : |w| ≤ 110) (hw' : |w'| ≤ 110) (hv : |v'| ≤ 12)
    (ha : |w-w'| ≤ a) (hB : G c v'*a ≤ B) : |G c v*f1 w v-G c v'*f1 w' v'| ≤ 2650*B+1e-50 ∧ |G c v*w^2-G c v'*w'^2| ≤ 220*B+1e-50 := by
  have g0 := G_pos hc v'
  have g1 := G_le hc v'
  have lip := (G_lip hc v v').trans (mul_le_mul_of_nonneg_left (hη.trans hη1) (by norm_num))
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have w2 : w^2 ≤ 12100 := by rw [←sq_abs];have := pow_le_pow_left₀ (abs_nonneg w) hw 2;linarith
  have w20 : 0 ≤ w^2 := sq_nonneg w
  have sm : |w+w'| ≤ 220 := (abs_add_le _ _).trans (by linarith)
  have dsq : |w^2-w'^2| ≤ 220*a := by
    rw [show w^2-w'^2 = (w+w')*(w-w') by ring,abs_mul]
    exact mul_le_mul sm ha (abs_nonneg _) (by norm_num)
  have hv1 : |v| ≤ 13 := by
    have := abs_add_le (v-v') v'
    rw [sub_add_cancel] at this
    linarith
  constructor
  · have e : G c v*f1 w v-G c v'*f1 w' v' = (G c v-G c v')*(2*w+w^2*v)+G c v'*(w^2*(v-v'))+G c v'*(2*(w-w')+(w^2-w'^2)*v') := by
      rw [f1,f1];ring
    have t1 : |(G c v-G c v')*(2*w+w^2*v)| ≤ 0.4*1e-60*160000 := by
      rw [abs_mul]
      refine mul_le_mul lip ?_ (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg w20]
      have := mul_le_mul w2 hv1 (abs_nonneg _) (by norm_num)
      linarith
    have t2 : |G c v'*(w^2*(v-v'))| ≤ 0.4*(12100*1e-60) := by
      rw [abs_mul,abs_mul,abs_of_pos g0,abs_of_nonneg w20]
      exact mul_le_mul g1 (mul_le_mul w2 (hη.trans hη1) (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    have t3 : |G c v'*(2*(w-w')+(w^2-w'^2)*v')| ≤ 2650*B := by
      rw [abs_mul,abs_of_pos g0]
      have h1 : |2*(w-w')+(w^2-w'^2)*v'| ≤ 2650*a := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have := mul_le_mul dsq hv (abs_nonneg _) (by positivity)
        linarith
      refine (mul_le_mul_of_nonneg_left h1 g0.le).trans ?_
      linarith
    rw [e]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
    norm_num
    linarith
  · have e : G c v*w^2-G c v'*w'^2 = (G c v-G c v')*w^2+G c v'*(w^2-w'^2) := by ring
    have t1 : |(G c v-G c v')*w^2| ≤ 0.4*1e-60*12100 := by
      rw [abs_mul,abs_of_nonneg w20]
      exact mul_le_mul lip w2 w20 (by norm_num)
    have t3 : |G c v'*(w^2-w'^2)| ≤ 220*B := by
      rw [abs_mul,abs_of_pos g0]
      refine (mul_le_mul_of_nonneg_left dsq g0.le).trans ?_
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 t3).trans ?_)
    norm_num
    linarith
/-- a term far from the point -/
theorem far_term {c : ℝ} (hc : CC c) {w v : ℝ} (hw : |w| ≤ 110) (m : ℕ) (hv : 11.5+(m:ℝ)/135 ≤ |v|) :
    |G c v*f1 w v| ≤ 1.3e-24*0.923^m ∧ |G c v*w^2| ≤ 1.3e-24*0.923^m := by
  have g0 := G_pos hc v
  have w2 : w^2 ≤ 12100 := by rw [←sq_abs];have := pow_le_pow_left₀ (abs_nonneg w) hw 2;linarith
  have w20 : 0 ≤ w^2 := sq_nonneg w
  set V := |v| with hV
  have hm : (0:ℝ) ≤ (m:ℝ)/135 := by positivity
  have main : G c v*(220+12100*V) ≤ 1.3e-24*0.923^m := by
    have h1 : G c v ≤ 0.4*Real.exp (-(66.125+11.5*(V-11.5))) := by
      rw [G,←sq_abs,←hV]
      refine mul_le_mul hc.2.1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      nlinarith [sq_nonneg (V-11.5)]
    have h2 : 220+12100*V ≤ 139370*Real.exp (0.1*(V-11.5)) := by
      have := Real.add_one_le_exp (0.1*(V-11.5))
      have : 0 ≤ V-11.5 := by linarith
      linarith
    have h3 : Real.exp (-(66.125+11.5*(V-11.5)))*Real.exp (0.1*(V-11.5)) ≤ (2.718:ℝ)⁻¹^66*0.923^m := by
      rw [←Real.exp_add]
      have h4 : -(66.125+11.5*(V-11.5))+0.1*(V-11.5) ≤ -((66:ℕ):ℝ)+m*(-(11.4/135)) := by
        push_cast
        linarith
      refine (Real.exp_le_exp.mpr h4).trans ?_
      rw [Real.exp_add,Real.exp_nat_mul]
      refine mul_le_mul (exp_neg_nat 66) (pow_le_pow_left₀ (Real.exp_pos _).le ?_ m) (by positivity) (by positivity)
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      refine le_trans ?_ (Real.add_one_le_exp _)
      norm_num
    calc G c v*(220+12100*V) ≤ (0.4*Real.exp (-(66.125+11.5*(V-11.5))))*(139370*Real.exp (0.1*(V-11.5))) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 0.4*139370*(Real.exp (-(66.125+11.5*(V-11.5)))*Real.exp (0.1*(V-11.5))) := by ring
      _ ≤ 0.4*139370*((2.718:ℝ)⁻¹^66*0.923^m) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 0.4*139370*(2.718:ℝ)⁻¹^66*0.923^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [abs_mul,abs_mul,abs_of_pos g0,abs_of_nonneg w20]
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ g0.le).trans main
    rw [f1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg w20,←hV]
    have := mul_le_mul_of_nonneg_right w2 (abs_nonneg v)
    linarith
  · refine (mul_le_mul_of_nonneg_left ?_ g0.le).trans main
    have : 11.5 ≤ V := by linarith
    linarith
theorem geo_sum (n : ℕ) : ∑ m ∈ range n, (0.923:ℝ)^m ≤ 13 := by
  rw [geom_sum_eq (by norm_num),show ((0.923:ℝ)^n-1)/(0.923-1) = (1-0.923^n)/0.077 by ring_nf,div_le_iff₀ (by norm_num)]
  have : (0:ℝ) ≤ 0.923^n := by positivity
  linarith
/-- the window against the whole lattice -/
theorem window {F E : ℕ → ℝ} {a b A B : ℕ} (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B) {e : ℝ} (he : 0 ≤ e) (hn : b-a ≤ 3200) (hin : ∀ n ∈ Ico a b, |E n-F n| ≤ e)
    (hr : ∀ m, b+m < B → |F (b+m)| ≤ 1.3e-24*0.923^m) (hl : ∀ m, m < a-A → |F (a-1-m)| ≤ 1.3e-24*0.923^m) :
    |∑ n ∈ Ico a b, E n-∑ n ∈ Ico A B, F n| ≤ 3200*e+3.4e-23 := by
  have h1 : ∑ n ∈ Ico A B, F n = ∑ n ∈ Ico A a, F n+∑ n ∈ Ico a b, F n+∑ n ∈ Ico b B, F n := by
    rw [sum_Ico_consecutive _ hAa hab,sum_Ico_consecutive _ (hAa.trans hab) hbB]
  have h2 : |∑ n ∈ Ico a b, E n-∑ n ∈ Ico a b, F n| ≤ 3200*e := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ e hin).trans ?_)
    rw [Nat.card_Ico,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he
  have h3 : |∑ n ∈ Ico b B, F n| ≤ 1.3e-24*13 := by
    rw [sum_Ico_eq_sum_range]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm => hr m (by have := mem_range.mp hm;omega)).trans ?_)
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (geo_sum _) (by norm_num)
  have h4 : |∑ n ∈ Ico A a, F n| ≤ 1.3e-24*13 := by
    rw [sum_Ico_eq_sum_range,←sum_range_reflect]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun m => 1.3e-24*0.923^m) fun m hm => ?_).trans ?_)
    · have hm := mem_range.mp hm
      rw [show A+(a-A-1-m) = a-1-m by omega]
      exact hl m hm
    · rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (geo_sum _) (by norm_num)
  rw [h1,abs_le]
  rw [abs_le] at h2 h3 h4
  constructor <;> linarith [h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
/-- the kernel at a row point against the mass -/
theorem near_mass {c : ℝ} (hc : CC c) {D g y U Ur : ℝ} (hD : 9e-26*G c (y-U) ≤ D) (hg : |Ur-U| ≤ 0.038) (hy : |y-Ur| ≤ 11.86) (hgg : g = G c (y-Ur)) :
    g ≤ 1.8e25*D ∧ 5e-57 ≤ D := by
  have h1 : G c (y-Ur) ≤ 1.6*G c (y-U) := by
    have e : G c (y-Ur) = G c (y-U)*Real.exp ((Ur-U)*(2*y-Ur-U)/2) := by
      rw [G,G,mul_assoc,←Real.exp_add]
      congr 2
      ring
    have h2 : (Ur-U)*(2*y-Ur-U)/2 ≤ 0.46 := by
      have h3 : |2*y-Ur-U| ≤ 23.8 := by
        have : 2*y-Ur-U = 2*(y-Ur)+(Ur-U) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith
      have h4 := le_abs_self ((Ur-U)*(2*y-Ur-U))
      rw [abs_mul] at h4
      have h5 := mul_le_mul hg h3 (abs_nonneg _) (by norm_num)
      linarith
    have h6 : Real.exp 0.46 ≤ 1.6 := by
      have h7 : Real.exp 0.46^2 = Real.exp 0.92 := by rw [←Real.exp_nat_mul];norm_num
      have h8 : Real.exp 0.92*Real.exp 0.08 = Real.exp 1 := by rw [←Real.exp_add];norm_num
      have h9 := Real.add_one_le_exp (0.08:ℝ)
      have h10 := Real.exp_one_lt_d9
      have h11 := Real.exp_pos (0.92:ℝ)
      have h12 := Real.exp_pos (0.46:ℝ)
      have : Real.exp 0.92 ≤ 2.52 := by nlinarith
      nlinarith
    rw [e,mul_comm 1.6]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h2).trans h6) (G_pos hc _).le
  have h2 : 6e-32 ≤ G c (y-U) := by
    have h3 : |y-U| ≤ 11.9 := by
      have := abs_add_le (y-Ur) (Ur-U)
      rw [sub_add_sub_cancel] at this
      linarith
    have h4 : (y-U)^2/2 ≤ 70.81 := by
      rw [←sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) h3 2
      linarith
    have h5 : (2.7183:ℝ)⁻¹^70*0.4 ≤ Real.exp (-((y-U)^2/2)) := by
      have h6 : Real.exp (-(((70:ℕ):ℝ))+-0.81) ≤ Real.exp (-((y-U)^2/2)) := Real.exp_le_exp.mpr (by push_cast;linarith)
      refine le_trans ?_ h6
      rw [Real.exp_add]
      refine mul_le_mul ?_ ?_ (by norm_num) (Real.exp_pos _).le
      · rw [Real.exp_neg,inv_pow]
        exact inv_anti₀ (Real.exp_pos _) (exp_nat 70)
      · have h7 : Real.exp (-0.81)*Real.exp 0.81 = 1 := by rw [←Real.exp_add];norm_num
        have h8 : Real.exp 0.81 ≤ 2.5 := by
          have h9 : Real.exp 0.81*Real.exp 0.19 = Real.exp 1 := by rw [←Real.exp_add];norm_num
          have := Real.add_one_le_exp (0.19:ℝ)
          have := Real.exp_one_lt_d9
          have := Real.exp_pos (0.81:ℝ)
          nlinarith
        have := Real.exp_pos (-0.81:ℝ)
        nlinarith
    rw [G]
    refine le_trans ?_ (mul_le_mul hc.2.2.1 h5 (by positivity) hc.1.le)
    norm_num
  constructor
  · rw [hgg]
    linarith
  · linarith
end Bp
end

/- Source module: BpAll -/
@[expose] public section

/-! The receiver of all thirteen cells at one lattice point. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- the nodes of a phase: `X`, `U` true coordinates and signals, `l` lengths, `k` half the coefficients of the rule;
`x u L q` the shifted integers, `kl kr` lattice points around each cell -/
structure PF (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) : Prop where
  hc : CC c
  hX : ∀ i < 13, ∀ j < 48, |X i j| ≤ 50
  hU : ∀ i < 13, ∀ j < 48, |U i j| ≤ 45
  hl : ∀ i < 13, 0 ≤ l i ∧ l i ≤ 10
  hk : ∀ j < 48, 0 ≤ k j ∧ k j ≤ 1.01
  hw : ∀ i < 13, ∀ j < 48, 9e-26 ≤ wR c (X i j) (l i) (k j) ∧ wR c (X i j) (l i) (k j) ≤ 1
  ix : ∀ i < 13, ∀ j < 48, |(x i j:ℝ)-(X i j+64)*2^224| ≤ 2000
  iu : ∀ i < 13, ∀ j < 48, |(u i j:ℝ)-(U i j+64)*2^224| ≤ 20000
  iL : ∀ i < 13, |(L i:ℝ)-l i*2^224| ≤ 3
  iq : ∀ j < 48, |(q j:ℝ)-k j*2^224| ≤ 2
  hlat : ∀ i < 13, ∀ j < 48, lat (kl i) ≤ u i j ∧ u i j ≤ lat (kr i)
  hkl : ∀ i < 13, kl i ≤ kr i ∧ kr i ≤ kl i+47
theorem lat_eq (k : ℕ) : lat k = k*2^224/135 := by rw [lat,shl,divE]
theorem lat_err (k : ℕ) : (k:ℝ)/135*2^224-1 ≤ lat k ∧ (lat k:ℝ) ≤ (k:ℝ)/135*2^224 := by
  have h := fdiv (k*2^224) (b:=135) (by norm_num)
  rw [←lat_eq,Nat.cast_mul,castQ] at h
  push_cast at h
  constructor <;> linarith [h.1,h.2]
section
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ} {x u : ℕ → ℕ → ℕ} {L q kl kr : ℕ → ℕ}
noncomputable def dL (u : ℕ → ℕ → ℕ) (kl : ℕ → ℕ) (i j : ℕ) : ℕ := u i j-lat (kl i)
noncomputable def dR (u : ℕ → ℕ → ℕ) (kr : ℕ → ℕ) (i j : ℕ) : ℕ := lat (kr i)-u i j
/-- weight of a node times `exp (-d²/2)` -/
noncomputable def bE (x : ℕ → ℕ → ℕ) (L q : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := mu (wei (x i j) (L i) (q j)) (bex (dvec 52 (d i j) one 0))
noncomputable def cD (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if kl i ≤ n then KD (bE x L q (dL u kl) i) (dL u kl i) (n-kl i) else KD (bE x L q (dR u kr) i) (dR u kr i) (kr i-n)
noncomputable def cN (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if kl i ≤ n then KD (fun j => mu (bE x L q (dL u kl) i j) (u i j)) (dL u kl i) (n-kl i)
  else KD (fun j => mu (bE x L q (dR u kr) i j) (u i j)) (dR u kr i) (kr i-n)
noncomputable def Wy (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) (i j : ℕ) : ℝ := wR c (X i j) (l i) (k j)*G c (y-U i j)
noncomputable def Dn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := ∑ i ∈ range 13, ∑ j ∈ range 48, Wy c X U l k y i j
noncomputable def Nn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := ∑ i ∈ range 13, ∑ j ∈ range 48, Wy c X U l k y i j*(U i j+64)
/-- receiver plus 64 -/
noncomputable def Hn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := Nn c X U l k y/Dn c X U l k y
theorem PF.gap (h : PF c X U l k x u L q kl kr) {i : ℕ} (hi : i < 13) {v : ℕ} (h1 : lat (kl i) ≤ v) (h2 : v ≤ lat (kr i)) :
    ((v-lat (kl i):ℕ):ℝ) ≤ 0.35*2^224 ∧ ((lat (kr i)-v:ℕ):ℝ) ≤ 0.35*2^224 := by
  have a1 := lat_err (kl i)
  have a2 := lat_err (kr i)
  have a3 : (kr i:ℝ) ≤ kl i+47 := by exact_mod_cast (h.hkl i hi).2
  have b1 : (lat (kl i):ℝ) ≤ v := by exact_mod_cast h1
  have b2 : (v:ℝ) ≤ lat (kr i) := by exact_mod_cast h2
  have a4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a3 (by norm_num : (0:ℝ) ≤ 135)) (by positivity : (0:ℝ) ≤ 2^224)
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
theorem bE_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) {d : ℕ → ℕ → ℕ} (hd : (d i j:ℝ) ≤ 0.35*2^224) : bE x L q d i j ≤ 2^226 := by
  have h1 := wei_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj)
  have h2 := bex_err hd
  have h3 : Real.exp (-(((d i j:ℝ)/2^224)^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h4 := (h.hw i hi j hj).2
  have a1 : (wei (x i j) (L i) (q j):ℝ) ≤ 2^225 := by
    have := (abs_le.mp h1).2
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have a2 : (bex (dvec 52 (d i j) one 0):ℝ) ≤ 2^225 := by
    have := (abs_le.mp h2).2
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have b1 : wei (x i j) (L i) (q j) ≤ 2^225 := by exact_mod_cast a1
  have b2 : bex (dvec 52 (d i j) one 0) ≤ 2^225 := by exact_mod_cast a2
  rw [bE,mu_eq]
  refine Nat.div_le_of_le_mul ((Nat.mul_le_mul b1 b2).trans ?_)
  norm_num
theorem PF.u_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) : (u i j:ℝ) ≤ 110*2^224 := by
  have h1 := (abs_le.mp (h.iu i hi j hj)).2
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (h.hU i hi j hj)).2 (by positivity : (0:ℝ) ≤ 2^224)
  linarith
theorem bu_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) {d : ℕ → ℕ → ℕ} (hd : (d i j:ℝ) ≤ 0.35*2^224) : mu (bE x L q d i j) (u i j) ≤ 2^233 := by
  have h1 : u i j ≤ 110*2^224 := by exact_mod_cast h.u_le hi hj
  rw [mu_eq]
  refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (bE_le h hi hj hd) h1).trans ?_)
  norm_num
theorem Wy_range (h : PF c X U l k x u L q kl kr) (y : ℝ) {i j : ℕ} (hi : i < 13) (hj : j < 48) : 0 ≤ Wy c X U l k y i j ∧ Wy c X U l k y i j ≤ 1 := by
  have h1 := h.hw i hi j hj
  have h2 := G_pos h.hc (y-U i j)
  have h3 := G_le h.hc (y-U i j)
  have h4 : 0 ≤ wR c (X i j) (l i) (k j) := (by norm_num : (0:ℝ) ≤ 9e-26).trans h1.1
  exact ⟨mul_nonneg h4 h2.le,(mul_le_mul h1.2 h3 h2.le (by norm_num)).trans (by norm_num)⟩
/-- one cell at the lattice point `n` -/
theorem cell_real (h : PF c X U l k x u L q kl kr) {i : ℕ} (hi : i < 13) (n : ℕ) :
    |(cD x u L q kl kr i n:ℝ)/2^224-(∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224| ≤
      4e-32*((∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224)+1500000 ∧
    |(cN x u L q kl kr i n:ℝ)/2^224-(∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j*(U i j+64))*2^224| ≤
      110*(4e-32*((∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224)+1500000) := by
  have small {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  have hS : (0:ℝ) < 2^224 := by positivity
  rw [cD,cN]
  split
  · next hh =>
    have gp (j) (hj : j < 48) : (dL u kl i j:ℝ) ≤ 0.35*2^224 := (h.gap hi (h.hlat i hi j hj).1 (h.hlat i hi j hj).2).1
    refine cell_err h.hc (fun j hj => small (gp j hj)) (fun j hj => h.u_le hi hj) (n-kl i) (fun j hj => Wy_range h _ hi hj) (fun j hj => h.iu i hi j hj) fun j hj => ?_
    refine node_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj) (gp j hj) (h.hw i hi j hj).2 _ ?_
    have a1 := lat_err (kl i)
    have a2 := abs_le.mp (h.iu i hi j hj)
    rw [dL,Nat.cast_sub hh,Nat.cast_sub (h.hlat i hi j hj).1,abs_le,←neg_div]
    have e : ((n:ℝ)-kl i)/135-((u i j:ℝ)-lat (kl i))/2^224-((n:ℝ)/135-64-U i j) = (((U i j+64)*2^224-u i j)+(lat (kl i)-(kl i:ℝ)/135*2^224))/2^224 := by
      field_simp
      (try ring)
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
  · next hh =>
    have hk := (h.hkl i hi).1
    have gp (j) (hj : j < 48) : (dR u kr i j:ℝ) ≤ 0.35*2^224 := (h.gap hi (h.hlat i hi j hj).1 (h.hlat i hi j hj).2).2
    refine cell_err h.hc (fun j hj => small (gp j hj)) (fun j hj => h.u_le hi hj) (kr i-n) (fun j hj => Wy_range h _ hi hj) (fun j hj => h.iu i hi j hj) fun j hj => ?_
    rw [Wy,←G_even]
    refine node_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj) (gp j hj) (h.hw i hi j hj).2 _ ?_
    have a1 := lat_err (kr i)
    have a2 := abs_le.mp (h.iu i hi j hj)
    rw [dR,Nat.cast_sub (by omega : n ≤ kr i),Nat.cast_sub (h.hlat i hi j hj).2,abs_le,←neg_div]
    have e : ((kr i:ℝ)-n)/135-((lat (kr i):ℝ)-u i j)/2^224- -((n:ℝ)/135-64-U i j) = (((u i j:ℝ)-(U i j+64)*2^224)-(lat (kr i)-(kr i:ℝ)/135*2^224))/2^224 := by
      field_simp
      (try ring)
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
theorem sum13 {W f g : ℕ → ℝ} {η E S K : ℝ} (hh : ∀ i < 13, |f i-g i*S| ≤ K*(η*(W i*S)+E)) :
    |(∑ i ∈ range 13, f i)-(∑ i ∈ range 13, g i)*S| ≤ K*(η*((∑ i ∈ range 13, W i)*S)+13*E) := by
  rw [sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hh j (mem_range.mp hj)).trans (le_of_eq ?_))
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_mul,mul_sum]
  norm_num
noncomputable def Ds (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range 13, cD x u L q kl kr i n
noncomputable def Ns (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range 13, cN x u L q kl kr i n
/-- the receiver of the evaluator, scale `2^96` -/
noncomputable def Lr (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := Ns x u L q kl kr n*2^96/Ds x u L q kl kr n
theorem Dn_pos (h : PF c X U l k x u L q kl kr) (y : ℝ) : 0 < Dn c X U l k y := by
  refine sum_pos (fun i hi => sum_pos (fun j hj => ?_) (by simp)) (by simp)
  have h1 := h.hw i (mem_range.mp hi) j (mem_range.mp hj)
  exact mul_pos ((by norm_num : (0:ℝ) < 9e-26).trans_le h1.1) (G_pos h.hc _)
theorem Dn_ge (h : PF c X U l k x u L q kl kr) (y : ℝ) {i j : ℕ} (hi : i < 13) (hj : j < 48) : Wy c X U l k y i j ≤ Dn c X U l k y := by
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ range 48, Wy c X U l k y i j) (fun i hi => sum_nonneg fun j hj => (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1) (mem_range.mpr hi))
  exact single_le_sum (f:=fun j => Wy c X U l k y i j) (fun j hj => (Wy_range h y hi (mem_range.mp hj)).1) (mem_range.mpr hj)
theorem Hn_range (h : PF c X U l k x u L q kl kr) (y : ℝ) : 0 ≤ Hn c X U l k y ∧ Hn c X U l k y ≤ 109 := by
  have hp := Dn_pos h y
  rw [Hn]
  constructor
  · refine div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1 ?_) hp.le
    linarith [(abs_le.mp (h.hU i (mem_range.mp hi) j (mem_range.mp hj))).1]
  · rw [div_le_iff₀ hp,Dn,Nn,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h.hU i (mem_range.mp hi) j (mem_range.mp hj))).2]) (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1
theorem Lr_err (h : PF c X U l k x u L q kl kr) (n : ℕ) (hn : 2e10 ≤ Dn c X U l k ((n:ℝ)/135-64)*2^224) :
    |(Lr x u L q kl kr n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)| ≤ 1/2^96+440*(4e-32+19500000/(Dn c X U l k ((n:ℝ)/135-64)*2^224)) := by
  have hp := Dn_pos h ((n:ℝ)/135-64)
  have hr := Hn_range h ((n:ℝ)/135-64)
  have hD := sum13 (K:=1) (η:=4e-32) (E:=1500000) (S:=2^224) (f:=fun i => (cD x u L q kl kr i n:ℝ)/2^224) (g:=fun i => ∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j) fun i hi => by
    rw [one_mul]
    exact (cell_real h hi n).1
  have hN := sum13 (K:=110) (η:=4e-32) (E:=1500000) (S:=2^224) (f:=fun i => (cN x u L q kl kr i n:ℝ)/2^224) (g:=fun i => ∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j*(U i j+64)) fun i hi =>
    (cell_real h hi n).2
  rw [←sum_div,←Nat.cast_sum] at hD hN
  rw [one_mul] at hD
  refine quot_err (A:=Ds x u L q kl kr n) (B:=Ns x u L q kl kr n) (a:=Dn c X U l k ((n:ℝ)/135-64)*2^224) (b:=Nn c X U l k ((n:ℝ)/135-64)*2^224) (E:=19500000)
    (hD.trans (le_of_eq (by norm_num [Dn]))) (hN.trans (le_of_eq (by norm_num [Dn]))) ?_ hr.1 hr.2 (by norm_num) (by linarith) (by positivity)
  rw [Hn,←mul_assoc,div_mul_cancel₀ _ hp.ne']
end
end Bp
end

/- Source module: BpMain -/
@[expose] public section

/-! The rows certified by one successful `check`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ)
noncomputable def xF (i j : ℕ) : ℕ := coor (cs.getD i 0) (cs.getD (i+1) 0) (Zs.getD j [])
noncomputable def uF (i j : ℕ) : ℕ := sig (Cs.getD i []) (Zs.getD j [])
noncomputable def LF (i : ℕ) : ℕ := cs.getD (i+1) 0-cs.getD i 0
noncomputable def qF (j : ℕ) : ℕ := qs.getD j 0
/-- data against the real quantities of a phase; rows beyond 47 are not nodes -/
structure Inp (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) : Prop where
  hc : CC c
  h48 : 48 ≤ Zs.length
  hqs : qs.length = 48
  hCs : Cs.length = 13
  hX : ∀ i < 13, ∀ j < 48, |X i j| ≤ 50
  hU : ∀ i < 13, ∀ j < Zs.length, |U i j| ≤ 45
  hl : ∀ i < 13, 0 ≤ l i ∧ l i ≤ 10
  hk : ∀ j < 48, 0 ≤ k j ∧ k j ≤ 1.01
  hw : ∀ i < 13, ∀ j < 48, 9e-26 ≤ wR c (X i j) (l i) (k j) ∧ wR c (X i j) (l i) (k j) ≤ 1
  near : ∀ i < 13, ∀ r < Zs.length, ∃ j < 48, |U i r-U i j| ≤ 0.038
  ix : ∀ i < 13, ∀ j < Zs.length, |(xF Zs cs i j:ℝ)-(X i j+64)*2^224| ≤ 2000
  iu : ∀ i < 13, ∀ j < Zs.length, |(uF Zs Cs i j:ℝ)-(U i j+64)*2^224| ≤ 20000
  iL : ∀ i < 13, |(LF cs i:ℝ)-l i*2^224| ≤ 3
  iq : ∀ j < 48, |(qF qs j:ℝ)-k j*2^224| ≤ 2
variable {Zs qs Cs cs ks}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
noncomputable def ptsF (Zs : List (List ℕ)) (Cs : List (List ℕ)) (cs ks : List ℕ) (i : ℕ) : Pts :=
  points (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) Zs
theorem CF_p (i : ℕ) : (CF Zs qs Cs cs ks i).p = if qs.length ≤ (ptsF Zs Cs cs ks i).toL.length then ptsF Zs Cs cs ks i else .nil := by
  rw [CF,cel,moms_eq]
  split
  · next h => exact (if_pos h).symm
  · next h => exact (if_neg h).symm
/-- the row conditions of a cell -/
theorem cell_facts (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) {gs es : List (List ℕ)} (h : check table Zs qs Cs cs ks gs es = true)
    (hgs : ∀ i < 13, (gs.getD i []).length = Zs.length) {i : ℕ} (hi : i < 13) :
    (CF Zs qs Cs cs ks i).p = ptsF Zs Cs cs ks i ∧ (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i)) ∧
    ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i) := by
  have h1 := check_cell Zs qs Cs cs ks hI.hCs hK h hi
  rw [cellOk_eq] at h1
  (try dsimp only at h1)
  rw [gd_iff] at h1
  have h48 := hI.h48
  have h2 := (gRows_get _ _ _ _ _ _ h1.1 (Zs.length-1) (by rw [hgs i hi];omega)).1
  rw [CF_p] at h2 ⊢
  split at h2
  · next hq =>
    rw [if_pos hq]
    obtain ⟨a1,a2⟩ := points_spec (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) Zs (by unfold ptsF at h2;omega)
    refine ⟨rfl,a1,fun j hj => ?_⟩
    have := a2 (Zs.getD j []) (by rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem hj)
    exact this
  · simp [Pts.toL] at h2
theorem mkPF (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) (hlat : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i)) :
    PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) := by
  have t {j : ℕ} (hj : j < 48) : j < Zs.length := hj.trans_le hI.h48
  exact ⟨hI.hc,hI.hX,fun i hi j hj => hI.hU i hi j (t hj),hI.hl,hI.hk,hI.hw,fun i hi j hj => hI.ix i hi j (t hj),fun i hi j hj => hI.iu i hi j (t hj),hI.iL,hI.iq,
    fun i hi j hj => hlat i hi j (t hj),hK.2.1⟩
theorem zs_sum (g : ℕ → PR → ℕ) (q : List ℕ) (p : List PR) (h : q.length ≤ p.length) : zs g q p = ∑ j ∈ range q.length, g (q.getD j 0) (p.getD j default) := by
  induction q generalizing p with
  | nil => cases p <;> rfl
  | cons a q ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [List.length_cons,sum_range_succ',zs,ih p (by simpa using h),add_comm]
      rfl
theorem map_getD {α β : Type*} (f : α → β) (L : List α) (j : ℕ) (hj : j < L.length) (a : α) (b : β) : (L.map f).getD j b = f (L.getD j a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ hj,List.getElem_map]
/-- the packed contribution of a cell -/
theorem cS_eq (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)) {i : ℕ} (hi : i < 13)
    (hp : (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i))) (n : ℕ) :
    cS table (CF Zs qs Cs cs ks i) n = cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^51+cN (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^103 := by
  have hlen : (ptsF Zs Cs cs ks i).toL.length = Zs.length := by rw [hp,List.length_map]
  have hq : qs.length ≤ (ptsF Zs Cs cs ks i).toL.length := by rw [hlen,hI.hqs];exact hI.h48
  have e1 : CF Zs qs Cs cs ks i = cr0 (momC (klF ks i) (krF ks i) (LF cs i) (ptsF Zs Cs cs ks i) qs (ptsF Zs Cs cs ks i).toL 0 0 0 0) := by
    rw [CF,cel,moms_eq]
    exact congrArg cr0 (if_pos hq)
  have gt (j) (hj : j < 48) : (ptsF Zs Cs cs ks i).toL.getD j default = ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD j []) := by
    rw [hp]
    exact map_getD _ _ _ (hj.trans_le hI.h48) _ _
  have hz (g : ℕ → PR → ℕ) (f : ℕ → ℕ) (hf : ∀ j < 48, g (qF qs j) (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD j [])) = f j) :
      0+zs g qs (ptsF Zs Cs cs ks i).toL = ∑ j ∈ range 48, f j := by
    rw [zero_add,zs_sum _ _ _ hq,hI.hqs]
    refine sum_congr rfl fun j hj => ?_
    rw [gt j (mem_range.mp hj)]
    exact hf j (mem_range.mp hj)
  have gp (j) (hj : j < 48) := hP.gap hi (hP.hlat i hi j hj).1 (hP.hlat i hi j hj).2
  have e2 : CF Zs qs Cs cs ks i = CR.mk (klF ks i) (krF ks i)
      (pk2 (∑ j ∈ range 48, bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0)
        (∑ j ∈ range 48, mu (bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j) (uF Zs Cs i j)*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0))
      (pk2 (∑ j ∈ range 48, bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0)
        (∑ j ∈ range 48, mu (bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j) (uF Zs Cs i j)*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0))
      (ptsF Zs Cs cs ks i) := by
    have z1 := hz (fun q r => beL (LF cs i) q r*r.DL) (fun j => bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0) fun j _ => rfl
    have z2 := hz (fun q r => mu (beL (LF cs i) q r) r.u*r.DL) (fun j => mu (bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j) (uF Zs Cs i j)*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0) fun j _ => rfl
    have z3 := hz (fun q r => beR (LF cs i) q r*r.DR) (fun j => bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0) fun j _ => rfl
    have z4 := hz (fun q r => mu (beR (LF cs i) q r) r.u*r.DR) (fun j => mu (bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j) (uF Zs Cs i j)*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0) fun j _ => rfl
    rw [e1,momC,cr0,z1,z2,z3,z4]
  rw [e2,cS,cD,cN]
  (try dsimp only)
  split
  · exact con_eq hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).1).trans (by norm_num)) (fun j hj => bu_le hP hi hj (gp j hj).1) (fun j hj => small_d (gp j hj).1) _
  · exact con_eq hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).2).trans (by norm_num)) (fun j hj => bu_le hP hi hj (gp j hj).2) (fun j hj => small_d (gp j hj).2) _
theorem list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.sum_range_succ,sum_range_succ,ih]
theorem Lq_eq (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks))
    (hp : ∀ i < 13, (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i))) (n : ℕ) :
    Lq Zs qs Cs cs ks n = Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n := by
  have e : ∑ i ∈ range 13, ((fun c => cS table c n) ∘ CF Zs qs Cs cs ks) i = ∑ i ∈ range 13, (cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^51
      +cN (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^103) := sum_congr rfl fun i hi => cS_eq hI hP (mem_range.mp hi) (hp i (mem_range.mp hi)) n
  rw [Lq,CL,List.map_map,list_sum,e,sum_add_distrib,←sum_mul,←sum_mul]
  refine quo_eq ?_
  have : ∑ i ∈ range 13, cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n ≤ 13*2^469 := by
    refine (sum_le_card_nsmul _ _ (2^469) fun i hi => ?_).trans (by rw [card_range,smul_eq_mul])
    have hi := mem_range.mp hi
    have gp (j) (hj : j < 48) := hP.gap hi (hP.hlat i hi j hj).1 (hP.hlat i hi j hj).2
    rw [cD]
    split
    · exact KD_le hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).1).trans (by norm_num)) (fun j hj => small_d (gp j hj).1) _
    · exact KD_le hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).2).trans (by norm_num)) (fun j hj => small_d (gp j hj).2) _
  refine lt_of_le_of_lt this ?_
  rw [Xb_eq]
  norm_num
/-! ### Receivers near a row point -/
theorem rec_near (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length)
    (n : ℕ) (hn : |(n:ℝ)/135-64-U i r| ≤ 11.86) :
    Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n ≤ 110*2^96 ∧
    G c ((n:ℝ)/135-64-U i r)*(|(Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)|+1e-60) ≤ 1.25e-29 := by
  obtain ⟨j,hj,hd⟩ := hI.near i hi r hr
  have hW : 9e-26*G c ((n:ℝ)/135-64-U i j) ≤ Dn c X U l k ((n:ℝ)/135-64) :=
    (mul_le_mul_of_nonneg_right (hI.hw i hi j hj).1 (G_pos hI.hc _).le).trans (Dn_ge hP _ hi hj)
  obtain ⟨h1,h2⟩ := near_mass hI.hc hW hd hn rfl
  have hs : (0:ℝ) < 2^224 := by positivity
  have h3 := Lr_err hP n (by
    have := mul_le_mul_of_nonneg_right h2 hs.le
    refine le_trans ?_ this
    norm_num)
  have hH := Hn_range hP ((n:ℝ)/135-64)
  set D := Dn c X U l k ((n:ℝ)/135-64)
  set g := G c ((n:ℝ)/135-64-U i r)
  set H := Hn c X U l k ((n:ℝ)/135-64)
  set Lk := Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n
  have hD0 : 0 < D := (by norm_num : (0:ℝ) < 5e-57).trans_le h2
  have hg0 : 0 < g := G_pos hI.hc _
  have hg1 : g ≤ 0.4 := G_le hI.hc _
  have e1 : 19500000/(D*2^224) ≤ 7.24e-61/D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    have : (19500000:ℝ) ≤ 7.24e-61*2^224 := by norm_num
    nlinarith
  have e2 : 7.24e-61/D ≤ 1.5e-4 := by
    rw [div_le_iff₀ hD0]
    linarith
  have h4 : (1:ℝ)/2^96 ≤ 1.27e-29 := by norm_num
  constructor
  · have : (Lk:ℝ)/2^96 ≤ 110 := by
      have := (abs_le.mp h3).2
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    exact_mod_cast this
  · have h5 : g*(7.24e-61/D) ≤ 1.4e-35 := by
      rw [←mul_div_assoc,div_le_iff₀ hD0]
      nlinarith
    have h6 : g*(|(Lk:ℝ)/2^96-H|+1e-60) ≤ g*(1.27e-29+440*4e-32+1e-60)+440*(g*(7.24e-61/D)) := by
      have : |(Lk:ℝ)/2^96-H|+1e-60 ≤ (1.27e-29+440*4e-32+1e-60)+440*(7.24e-61/D) := by linarith
      refine (mul_le_mul_of_nonneg_left this hg0.le).trans (le_of_eq ?_)
      ring
    have h7 := mul_le_mul_of_nonneg_right hg1 (by norm_num : (0:ℝ) ≤ 1.27e-29+440*4e-32+1e-60)
    refine h6.trans ?_
    norm_num at h5 h7 ⊢
    linarith
end
end Bp
end

/- Source module: BpLink -/
@[expose] public section

/-! The check against the definitions of the project. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit gridDensity singleDensity mesh135 grid135 rowPart retained135 pinned nodes_checked shortRow val430 row430 arcColumns atIndex initial)
abbrev uF' := Wits.Gaussian.unitFactor
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
/-- table of Chebyshev values at the points `zr` -/
structure ZOk (Zs : List (List ℕ)) (qs : List ℕ) (zr : ℕ → ℝ) : Prop where
  h48 : 48 ≤ Zs.length
  hqs : qs.length = 48
  hz : ∀ r < Zs.length, |zr r| ≤ 1.15
  node : ∀ j : Fin 48, zr j = ruleNode j
  len : ∀ r < Zs.length, (Zs.getD r []).length = 11
  hZ : ∀ r < Zs.length, ∀ k < 11, |((Zs.getD r []).getD k 0:ℝ)-(cheb k (zr r)+128)*2^224| ≤ 1 ∧ |cheb k (zr r)| ≤ 128
  hq : ∀ j : Fin 48, |(qF qs j:ℝ)-ruleCoeff j/2*2^224| ≤ 2
/-- coefficients of a phase -/
structure COk (θ : ℝ) (Cs : List (List ℕ)) (cs : List ℕ) : Prop where
  hCs : Cs.length = 13
  hc : ∀ i : Fin 14, |(cs.getD i 0:ℝ)-(phaseCut θ i+64)*2^224| ≤ 1
  len : ∀ i : Fin 13, (Cs.getD i []).length = 11
  hC : ∀ i : Fin 13, ∀ k : Fin 11, |((Cs.getD i []).getD k 0:ℝ)-(arcSeries (coeffRow i k) (phaseVar θ)+64)*2^224| ≤ 1 ∧ |arcSeries (coeffRow i k) (phaseVar θ)| ≤ 64
def XR (θ : ℝ) (zr : ℕ → ℝ) (i r : ℕ) : ℝ := if h : i < 13 then pointW (phaseCut θ) ⟨i,h⟩ (zr r) else 0
def UR (θ : ℝ) (zr : ℕ → ℝ) (i r : ℕ) : ℝ := if h : i < 13 then cellSeries θ ⟨i,h⟩ (zr r) else 0
def lR (θ : ℝ) (i : ℕ) : ℝ := if h : i < 13 then phaseLength θ ⟨i,h⟩ else 0
def kR (j : ℕ) : ℝ := if h : j < 48 then ruleCoeff ⟨j,h⟩/2 else 0
theorem dotL_sum (a b : List ℕ) (h : b.length = a.length) : dotL a b = ∑ k ∈ range a.length, a.getD k 0*b.getD k 0 := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.length_cons,sum_range_succ',show dotL (x::a) (y::b) = dotL a b+x*y from rfl,ih b (by simpa using h)]
      rfl
theorem sumL_sum (a : List ℕ) : sumL a = ∑ k ∈ range a.length, a.getD k 0 := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons,sum_range_succ',show sumL (x::a) = sumL a+x from rfl,ih];rfl
theorem fin_div {W D : ℕ} {S v B : ℝ} (hS : 0 < S) (hD : 0 < D) {m : ℝ} (hm : (D:ℝ) = m*S) (hm1 : 1 ≤ m) (h : |(W:ℝ)-m*S*(v*S)| ≤ B*S) : |((W/D:ℕ):ℝ)-v*S| ≤ B+1 := by
  have h1 := fdiv W hD
  have hp : 0 < m*S := by positivity
  rw [hm] at h1
  have h2 : |(W:ℝ)/(m*S)-v*S| ≤ B := by
    rw [show (W:ℝ)/(m*S)-v*S = (W-m*S*(v*S))/(m*S) by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    refine h.trans ?_
    have hB : 0 ≤ B*S := (abs_nonneg _).trans h
    nlinarith
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
theorem coor_nat (c0 c1 : ℕ) (Z : List ℕ) : coor c0 c1 Z = (c1*Z.getD 1 0+c0*(2^232-Z.getD 1 0)-127*((c0+c1)*2^224))/2^225 := by
  have e : hd (tl Z) = Z.getD 1 0 := by
    cases Z with
    | nil => rfl
    | cons a Z => cases Z <;> rfl
  have e2 : two = 2^232 := by decide +kernel
  rw [coor,e,e2]
  rw [shr,shl]
  rfl
set_option maxHeartbeats 1000000 in
theorem coor_err {c0 c1 : ℕ} {Z : List ℕ} {t0 t1 z : ℝ} (h0 : |(c0:ℝ)-(t0+64)*2^224| ≤ 1) (h1 : |(c1:ℝ)-(t1+64)*2^224| ≤ 1) (hZ : |(Z.getD 1 0:ℝ)-(z+128)*2^224| ≤ 1)
    (hz : |z| ≤ 1.15) (b0 : |t0| ≤ 50) (b1 : |t1| ≤ 50) : |(coor c0 c1 Z:ℝ)-(t1*(1+z)/2+t0*(1-z)/2+64)*2^224| ≤ 1000 := by
  rw [coor_nat]
  set ζ := Z.getD 1 0
  have hS : (0:ℝ) < 2^224 := by positivity
  have big : (1000000:ℝ) ≤ 2^224 := by norm_num
  have c232 : ((2^232:ℕ):ℝ) = 256*2^224 := by rw [castQ];norm_num
  have c225 : ((2^225:ℕ):ℝ) = 2*2^224 := by rw [castQ];norm_num
  have c224 := castQ 224
  obtain ⟨z1,z2⟩ := abs_le.mp hz
  have hZ' := abs_le.mp hZ
  have t00 := abs_le.mp b0
  have t10 := abs_le.mp b1
  have hle : ζ ≤ 2^232 := by
    have : (ζ:ℝ) ≤ ((2^232:ℕ):ℝ) := by
      rw [c232]
      have := mul_le_mul_of_nonneg_right z2 hS.le
      linarith [hZ'.2]
    exact_mod_cast this
  generalize hP : (2:ℝ)^224 = S at *
  have key : |((c1:ℝ)*ζ+c0*(256*S-ζ)-127*((c0+c1)*S))-2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S)| ≤ 200*S := by
    set e0 := (c0:ℝ)-(t0+64)*S with he0
    set e1 := (c1:ℝ)-(t1+64)*S with he1
    set f := (ζ:ℝ)-(z+128)*S with hf
    have e : ((c1:ℝ)*ζ+c0*(256*S-ζ)-127*((c0+c1)*S))-2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S) = e1*((1+z)*S+f)+e0*((1-z)*S-f)+(t1-t0)*S*f := by
      rw [show (c0:ℝ) = (t0+64)*S+e0 by rw [he0];ring,show (c1:ℝ) = (t1+64)*S+e1 by rw [he1];ring,show (ζ:ℝ) = (z+128)*S+f by rw [hf];ring]
      ring
    have zS1 := mul_le_mul_of_nonneg_right z1 hS.le
    have zS2 := mul_le_mul_of_nonneg_right z2 hS.le
    have q1 : |(1+z)*S+f| ≤ 3*S := by rw [abs_le];constructor <;> linarith [hZ'.1,hZ'.2]
    have q2 : |(1-z)*S-f| ≤ 3*S := by rw [abs_le];constructor <;> linarith [hZ'.1,hZ'.2]
    have q3 : |(t1-t0)*S| ≤ 100*S := by
      rw [abs_mul,abs_of_pos hS]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hS.le
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul e1,abs_mul e0,abs_mul ((t1-t0)*S)]
    have r1 := mul_le_mul h1 q1 (abs_nonneg _) (by norm_num)
    have r2 := mul_le_mul h0 q2 (abs_nonneg _) (by norm_num)
    have r3 := mul_le_mul q3 hZ (abs_nonneg _) (by positivity)
    linarith
  have hv : 6 ≤ t1*(1+z)/2+t0*(1-z)/2+64 := by
    rcases le_total z (-1) with h|h
    · have p1 := mul_nonneg (sub_nonneg.mpr t10.2) (by linarith : 0 ≤ -(1+z))
      have p2 := mul_nonneg (by linarith [t00.1] : 0 ≤ t0+50) (by linarith : 0 ≤ 1-z)
      linarith
    · have p1 := mul_nonneg (by linarith [t10.1] : 0 ≤ t1+50) (by linarith : 0 ≤ 1+z)
      rcases le_total z 1 with h'|h'
      · have p2 := mul_nonneg (by linarith [t00.1] : 0 ≤ t0+50) (by linarith : 0 ≤ 1-z)
        linarith
      · have p2 := mul_nonneg (sub_nonneg.mpr t00.2) (by linarith : 0 ≤ z-1)
        linarith
  have hsub : 127*((c0+c1)*2^224) ≤ c1*ζ+c0*(2^232-ζ) := by
    have : ((127*((c0+c1)*2^224):ℕ):ℝ) ≤ ((c1*ζ+c0*(2^232-ζ):ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_mul c0,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,c224,c232]
      push_cast
      have := (abs_le.mp key).1
      have h3 : 200*S ≤ 2*S*(6*S) := by
        have := mul_le_mul_of_nonneg_left big hS.le
        linarith
      have h4 : 2*S*(6*S) ≤ 2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hS.le) (by positivity)
      linarith
    exact_mod_cast this
  refine (fin_div (B:=200) hS (by positivity) c225 (by norm_num) ?_).trans (by norm_num)
  rw [Nat.cast_sub hsub,Nat.cast_add,Nat.cast_mul c0,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,c224,c232]
  push_cast
  exact key
theorem sig_nat {C Z : List ℕ} (hC : C.length = 11) (hZ : Z.length = 11) : sig C Z = (∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224)-((∑ k ∈ range 11, C.getD k 0)*(128*2^224)+
    (∑ k ∈ range 11, Z.getD k 0)*(64*2^224)))/2^224 := by
  have e : K1 = 90176*(2^224*2^224) := by decide +kernel
  have e1 : (2:ℕ)^231 = 128*2^224 := by norm_num
  have e2 : (2:ℕ)^230 = 64*2^224 := by norm_num
  rw [sig,dotL_sum C Z (by rw [hC,hZ]),sumL_sum,sumL_sum,hC,hZ,e,shr,shl,shl,e1,e2]
  rfl
theorem sig_err {C Z : List ℕ} {a t : ℕ → ℝ} (hC : C.length = 11) (hZ : Z.length = 11) (h1 : ∀ k < 11, |(C.getD k 0:ℝ)-(a k+64)*2^224| ≤ 1 ∧ |a k| ≤ 64)
    (h2 : ∀ k < 11, |(Z.getD k 0:ℝ)-(t k+128)*2^224| ≤ 1 ∧ |t k| ≤ 128) (h : |∑ k ∈ range 11, a k*t k| ≤ 45) :
    |(sig C Z:ℝ)-(∑ k ∈ range 11, a k*t k+64)*2^224| ≤ 20000 := by
  rw [sig_nat hC hZ]
  have hS : (0:ℝ) < 2^224 := by positivity
  have big : (1000000:ℝ) ≤ 2^224 := by norm_num
  have c224 := castQ 224
  generalize hP : (2:ℝ)^224 = S at *
  set A := ∑ k ∈ range 11, a k*t k
  have key : |(∑ k ∈ range 11, (C.getD k 0:ℝ)*Z.getD k 0+90176*(S*S)-((∑ k ∈ range 11, (C.getD k 0:ℝ))*(128*S)+(∑ k ∈ range 11, (Z.getD k 0:ℝ))*(64*S)))-1*S*((A+64)*S)| ≤ 2200*S := by
    have e : (∑ k ∈ range 11, (C.getD k 0:ℝ)*Z.getD k 0+90176*(S*S)-((∑ k ∈ range 11, (C.getD k 0:ℝ))*(128*S)+(∑ k ∈ range 11, (Z.getD k 0:ℝ))*(64*S)))-1*S*((A+64)*S) =
        ∑ k ∈ range 11, (((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k)) := by
      have e3 : ∑ k ∈ range 11, (((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k)) = ∑ k ∈ range 11, ((C.getD k 0:ℝ)*Z.getD k 0-(C.getD k 0:ℝ)*(128*S)-(Z.getD k 0:ℝ)*(64*S)+8192*(S*S)-S*S*(a k*t k)) :=
        sum_congr rfl fun k _ => by ring
      have e4 : ∑ k ∈ range 11, S*S*(a k*t k) = S*S*A := (mul_sum _ _ _).symm
      rw [e3,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,e4,sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (200*S) fun k hk => ?_).trans ?_)
    · obtain ⟨c1,c2⟩ := h1 k (mem_range.mp hk)
      obtain ⟨d1,d2⟩ := h2 k (mem_range.mp hk)
      set u := (C.getD k 0:ℝ)-(a k+64)*S with hu
      set v := (Z.getD k 0:ℝ)-(t k+128)*S with hv
      rw [show ((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k) = u*(t k*S)+a k*S*v+u*v by rw [hu,hv];ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul u,abs_mul (a k*S),abs_mul u,abs_mul (t k),abs_mul (a k),abs_of_pos hS]
      have r1 := mul_le_mul c1 (mul_le_mul_of_nonneg_right d2 hS.le) (by positivity) (by norm_num)
      have r2 := mul_le_mul (mul_le_mul_of_nonneg_right c2 hS.le) d1 (abs_nonneg _) (by positivity)
      have r3 := mul_le_mul c1 d1 (abs_nonneg _) (by norm_num)
      linarith
    · rw [card_range,nsmul_eq_mul]
      push_cast
      linarith
  have hsub : (∑ k ∈ range 11, C.getD k 0)*(128*2^224)+(∑ k ∈ range 11, Z.getD k 0)*(64*2^224) ≤ ∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224) := by
    have : (((∑ k ∈ range 11, C.getD k 0)*(128*2^224)+(∑ k ∈ range 11, Z.getD k 0)*(64*2^224):ℕ):ℝ) ≤ ((∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224):ℕ):ℝ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,c224]
      have := (abs_le.mp key).1
      have h5 := (abs_le.mp h).1
      have h3 : 2200*S ≤ 1*S*((A+64)*S) := by
        have h6 : 1*S*(19*S) ≤ 1*S*((A+64)*S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hS.le) (by positivity)
        have := mul_le_mul_of_nonneg_left big hS.le
        linarith
      push_cast
      linarith
    exact_mod_cast this
  refine (fin_div (B:=2200) (m:=1) hS (by positivity) (by rw [c224,one_mul]) le_rfl ?_).trans (by norm_num)
  rw [Nat.cast_sub hsub]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,c224]
  push_cast
  exact key
theorem CC_unit : CC uF' := by
  have h := Wits.Gaussian.V13.FixedPath.phase_constant.2
  rw [Wits.Gaussian.V13.FixedPath.normalizer430_eq] at h
  have h2 := Wits.Gaussian.V13.FixedPath.normal_hull
  refine ⟨by linarith [h2.1],by linarith [h2.2],by linarith [h2.1],?_⟩
  have h3 := fdiv (Wits.Gaussian.V13.FixedPath.c430*2^264) (b:=2^430) (by positivity)
  have e : F0 = Wits.Gaussian.V13.FixedPath.c430*2^264/2^430 := F0_eq
  rw [←e,Nat.cast_mul,castQ,castQ] at h3
  rw [val430,Wits.Gaussian.V13.FixedPath.eps430,Wits.Gaussian.V13.FixedPath.d430,castQ] at h
  change |(((Wits.Gaussian.V13.FixedPath.c430:ℕ):ℤ):ℝ)/2^430-_| ≤ _ at h
  rw [Int.cast_natCast] at h
  generalize (Wits.Gaussian.V13.FixedPath.c430:ℝ) = C at h h3
  have h4 := abs_le.mp h
  rw [mul_div_right_comm] at h3
  have hq : 0 < (2:ℝ)^264 := by positivity
  have h5 : (2:ℝ)*(1/2^430)*2^264 ≤ 1 := by norm_num
  rw [abs_le]
  constructor <;> nlinarith [h3.1,h3.2,h4.1,h4.2]
/-! ### The structures -/
open Wits.Gaussian.V13.FixedPath.WideSample in
theorem inp_of (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (C : COk θ Cs cs) : Inp Zs qs Cs cs uF' (XR θ zr) (UR θ zr) (lR θ) kR := by
  have near (i : Fin 13) {z : ℝ} (hz : |z| ≤ 1.15) := Wits.Gaussian.V14.Outer.Debit.Common.Shell.extended_node_near ht i hz
  have cut (k : Fin 14) : |phaseCut θ k| ≤ 50 := by
    have h := wide_phase_switch_motion ht k
    rw [Wits.Gaussian.V13.FixedPath.switch_zero] at h
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (Wits.Gaussian.V13.FixedPath.cutRef k)).trans h,Wits.Gaussian.V13.FixedPath.cut_radius k]
  have t (j : ℕ) (hj : j < 48) : j < Zs.length := hj.trans_le Z.h48
  have nx (i : Fin 13) (j : Fin 48) : XR θ zr i j = nodePoint θ i j := by rw [XR,dif_pos i.2,Z.node];rfl
  have nu (i : Fin 13) (j : Fin 48) : UR θ zr i j = nodeSignal θ i j := by
    rw [UR,dif_pos i.2,Z.node,nodeSignal,nodePoint,wide_from_cell ht]
  have nw (i : Fin 13) (j : Fin 48) : wR uF' (XR θ zr i j) (lR θ i) (kR j) = nodeWeight θ i j := by
    rw [nx,lR,dif_pos i.2,kR,dif_pos j.2,wR,nodeWeight,Wits.Gaussian.V13.FixedPath.sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
    ring
  refine ⟨CC_unit,Z.h48,Z.hqs,C.hCs,fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,fun j hj => ?_,fun i hi j hj => ?_,fun i hi r hr => ?_,fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,fun j hj => ?_⟩
  · rw [nx ⟨i,hi⟩ ⟨j,hj⟩]
    exact (wide_cell_radius ht (wide_phase_point ht _ (nodes_checked _).2.le)).le
  · rw [UR,dif_pos hi]
    exact (near _ (Z.hz j hj)).1
  · rw [lR,dif_pos hi]
    have := Wits.Gaussian.V13.FixedPath.length_full ht ⟨i,hi⟩
    constructor <;> linarith [this.1,this.2]
  · rw [kR,dif_pos hj]
    have h1 := (nodes_checked ⟨j,hj⟩).1
    have h2 : ruleCoeff ⟨j,hj⟩ ≤ 2.01 := (le_abs_self _).trans ((single_le_sum (f:=fun k => |ruleCoeff k|) (fun k _ => abs_nonneg _) (mem_univ _)).trans Wits.Gaussian.V13.FixedPath.weights_norm)
    constructor <;> linarith
  · rw [nw ⟨i,hi⟩ ⟨j,hj⟩]
    exact ⟨Wits.Gaussian.V14.Outer.Debit.Common.Shell.weight_floor ht _ _,(wide_small_weight ht _ _).2⟩
  · obtain ⟨j,hj⟩ := (near ⟨i,hi⟩ (Z.hz r hr)).2
    refine ⟨j,j.2,?_⟩
    rw [nu ⟨i,hi⟩ j,UR,dif_pos hi]
    exact hj
  · rw [XR,dif_pos hi,xF]
    have h := coor_err (C.hc (Fin.castSucc ⟨i,hi⟩)) (C.hc (Fin.succ ⟨i,hi⟩)) (Z.hZ j hj 1 (by norm_num)).1 (Z.hz j hj) (cut _) (cut _)
    have e : pointW (phaseCut θ) ⟨i,hi⟩ (zr j) = phaseCut θ (Fin.succ ⟨i,hi⟩)*(1+zr j)/2+phaseCut θ (Fin.castSucc ⟨i,hi⟩)*(1-zr j)/2 := by
      rw [pointW,spanW]
      ring
    rw [e]
    exact h.trans (by norm_num)
  · rw [UR,dif_pos hi,uF]
    have n0 := (near ⟨i,hi⟩ (Z.hz j hj)).1
    have e : cellSeries θ ⟨i,hi⟩ (zr j) = ∑ k ∈ range 11, (if h : k < 11 then arcSeries (coeffRow ⟨i,hi⟩ ⟨k,h⟩) (phaseVar θ) else 0)*cheb k (zr j) := by
      rw [cellSeries,←Fin.sum_univ_eq_sum_range (fun k => (if h : k < 11 then arcSeries (coeffRow ⟨i,hi⟩ ⟨k,h⟩) (phaseVar θ) else 0)*cheb k (zr j)) 11]
      exact sum_congr rfl fun k _ => by rw [dif_pos k.2]
    rw [e] at n0 ⊢
    refine sig_err (C.len ⟨i,hi⟩) (Z.len j hj) (fun k hk => ?_) (fun k hk => Z.hZ j hj k hk) n0
    rw [dif_pos hk]
    exact C.hC ⟨i,hi⟩ ⟨k,hk⟩
  · rw [lR,dif_pos hi,LF]
    have h := sub_err (C.hc (Fin.succ ⟨i,hi⟩)) (C.hc (Fin.castSucc ⟨i,hi⟩)) (by
      have := (Wits.Gaussian.V13.FixedPath.length_full ht ⟨i,hi⟩).1
      rw [phaseLength] at this
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [←sub_mul,add_sub_add_right_eq_sub] at h
    exact h.trans (by norm_num)
  · rw [kR,dif_pos hj]
    exact Z.hq ⟨j,hj⟩
end Bp
end
end

/- Source module: BpSums -/
@[expose] public section

/-! The row sums of the evaluator are the six digit vectors of `SX`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem mT_eq : mT = vs 32 fun _ => 2^224-2^116 := by
  have : mT = rep (2^224-2^116) 32 := by decide +kernel
  rw [this,rep_eq]
theorem mA_eq : mA = vs 32 fun _ => 2^232-2^96 := by
  have : mA = rep (2^232-2^96) 32 := by decide +kernel
  rw [this,rep_eq]
theorem mB_eq : mB = vs 32 fun _ => 2^512-2^328 := by
  have : mB = rep (2^512-2^328) 32 := by decide +kernel
  rw [this,rep_eq]
theorem getD_mapped (l : List ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? with
  | none => exact h0.symm
  | some a => rfl
theorem fl_zero (m b : ℕ) : fl m b 0 = 0 := by
  rw [fl,shr]
  change (0&&&m)/2^b = 0
  rw [Nat.zero_and,Nat.zero_div]
theorem tabS_get {c : ℝ} (hc : CC c) (i : ℕ) : (tabS table 1600).getD i 0 = if i < 1600 then vs 32 (t2 i) else 0 := by
  rw [tabS_eq,getD_mapped _ _ (fl_zero _ _)]
  split
  · next h =>
    have e : (table.take 1600).getD i 0 = table.getD i 0 := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]
    rw [e,table_get,mT_eq]
    refine (fl_vs (by norm_num : 32 ≤ 52) (by norm_num) (by norm_num) fun r _ => (tau_lt hc i r).trans (by rw [Xb_eq];norm_num)).trans (vs_congr fun r _ => ?_)
    rw [Nat.mod_eq_of_lt (tau_lt hc i r),t2]
  · next h =>
    have e : (table.take 1600).getD i 0 = 0 := by
      refine List.getD_eq_default _ _ ?_
      rw [List.length_take]
      omega
    rw [e,fl_zero]
theorem table_len : table.length = 2350 := by rw [table_eq,List.length_map,List.length_range]
theorem tabS_len : (tabS table 1600).length = 1600 := by
  rw [tabS_eq,List.length_map,List.length_take,table_len]
  rfl
theorem sq2_eq (L : ℕ) : sq2 L = L+L*L/2^96*2^232 := by unfold sq2; rw [shl,shr,addE,mulE]
set_option maxRecDepth 20000 in
/-- the two fields of a sum of packed receivers -/
theorem fields {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : J ⊆ range 1600) {L g : ℕ → ℕ} (hL : ∀ j ∈ J, L j ≤ 110*2^96) (hg : ∑ j ∈ J, g j ≤ 1279200) :
    fl mA 96 (∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j) = vs 32 (fR J 96 fun j => g j*L j) ∧
    fl mB 328 (∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j) = vs 32 (fR J 96 fun j => g j*(L j*L j/2^96)) := by
  have e1 : ∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j = vs 32 fun r => (∑ j ∈ J, t2 j r*(g j*L j))+2^232*∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) := by
    have : ∀ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j = vs 32 fun r => t2 j r*(g j*L j)+2^232*(t2 j r*(g j*(L j*L j/2^96))) := by
      intro j _
      rw [mul_assoc,mul_comm,vs_mul]
      refine vs_congr fun r _ => ?_
      rw [sq2_eq]
      ring
    rw [sum_congr rfl this,vs_sum]
    refine vs_congr fun r _ => ?_
    rw [sum_add_distrib,mul_sum]
  have b1 (r : ℕ) : ∑ j ∈ J, t2 j r*(g j*L j) < 2^232 := by
    have : ∑ j ∈ J, t2 j r*(g j*L j) ≤ ∑ j ∈ J, g j*(2^108*(110*2^96)) := sum_le_sum fun j hj => by
      calc t2 j r*(g j*L j) = g j*(t2 j r*L j) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (t2_le hc j r) (hL j hj))
    rw [←sum_mul] at this
    refine lt_of_le_of_lt (this.trans (Nat.mul_le_mul_right _ hg)) (by norm_num)
  have b2 (r : ℕ) : ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) < 2^240 := by
    have : ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) ≤ ∑ j ∈ J, g j*(2^108*(12100*2^96)) := sum_le_sum fun j hj => by
      have h1 : L j*L j/2^96 ≤ 12100*2^96 := by
        refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (hL j hj) (hL j hj)).trans ?_)
        norm_num
      calc t2 j r*(g j*(L j*L j/2^96)) = g j*(t2 j r*(L j*L j/2^96)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (t2_le hc j r) h1)
    rw [←sum_mul] at this
    refine lt_of_le_of_lt (this.trans (Nat.mul_le_mul_right _ hg)) (by norm_num)
  have b3 (r : ℕ) (_ : r < 32) : (∑ j ∈ J, t2 j r*(g j*L j))+2^232*(∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96))) < Xb := by
    have h1 := b1 r
    have h2 := b2 r
    generalize ∑ j ∈ J, t2 j r*(g j*L j) = a at *
    generalize ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) = b at *
    rw [Xb_eq]
    omega
  rw [e1,mA_eq,mB_eq]
  constructor
  · refine (fl_vs le_rfl (by norm_num) (by norm_num) b3).trans (vs_congr fun r _ => ?_)
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (b1 r),fR]
  · refine (fl_vs le_rfl (by norm_num) (by norm_num) b3).trans (vs_congr fun r hr => ?_)
    have h3 := b3 r hr
    rw [Xb_eq] at h3
    rw [Nat.mod_eq_of_lt h3,fR,show (2:ℕ)^328 = 2^232*2^96 by norm_num,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (b1 r),zero_add]
theorem sum_getD (T : List ℕ) (j0 n : ℕ) (hn : T.length = n-j0) (f : ℕ → ℕ → ℕ) : ∑ i ∈ range T.length, f (T.getD i 0) (j0+i) = ∑ j ∈ Ico j0 n, f (T.getD (j-j0) 0) j := by
  rw [sum_Ico_eq_sum_range,hn]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
set_option maxRecDepth 20000 in
theorem sums_eq {c : ℝ} (hc : CC c) {T H1 H2 : List ℕ} {j0 : ℕ} {L : ℕ → ℕ} (hT : ∀ i < 1600-j0, T.getD i 0 = vs 32 (t2 (j0+i))) (hlen : T.length = 1600-j0)
    (h1 : ∀ i < H1.length, H1.getD i 0 = sq2 (L (j0+i))) (h2 : ∀ i < H2.length, H2.getD i 0 = sq2 (L (j0+(H1.length+i))))
    (hcov : 1600 ≤ j0+H1.length+H2.length) (hL : ∀ j ∈ Ico j0 1600, L j ≤ 110*2^96) :
    sums H1 H2 T j0 (sumL T) (zC T j0) = SX (Ico j0 1600) L := by
  have hJ : Ico j0 1600 ⊆ range 1600 := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have w0 (i) (hi : T.length ≤ i) : T.getD i 0 = 0 := List.getD_eq_default _ _ hi
  have hz : zA (fun _ => nat_lit 0) [] H2 = 0 := rfl
  have hz' (j : ℕ) : zB (fun _ _ => nat_lit 0) [] H2 j = 0 := rfl
  have eA : zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1 = ∑ i ∈ range T.length, T.getD i 0*sq2 (L (j0+i)) := by
    rw [zA_eq _ hz,zA_eq _ rfl]
    change _+(_+0) = _
    have e2 : ∑ i ∈ range H2.length, (T.drop H1.length).getD i 0*H2.getD i 0 = ∑ i ∈ range H2.length, T.getD (H1.length+i) 0*H2.getD i 0 :=
      sum_congr rfl fun i _ => by rw [getD_drop]
    rw [add_zero,e2]
    exact two_windows (fun i => T.getD i 0) H1.length H2.length _ _ (fun i hi => w0 i (by omega)) T.length _ h1 h2 w0
  have eB : zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0 = ∑ i ∈ range T.length, T.getD i 0*sq2 (L (j0+i))*(j0+i) := by
    rw [zB_eq _ hz',zB_eq _ fun _ => rfl]
    change _+(_+0) = _
    have e2 : ∑ i ∈ range H2.length, (T.drop H1.length).getD i 0*H2.getD i 0*(j0+H1.length+i) = ∑ i ∈ range H2.length, T.getD (H1.length+i) 0*(H2.getD i 0*(j0+(H1.length+i))) :=
      sum_congr rfl fun i _ => by rw [getD_drop,mul_assoc,add_assoc]
    have e3 : ∑ i ∈ range H1.length, T.getD i 0*H1.getD i 0*(j0+i) = ∑ i ∈ range H1.length, T.getD i 0*(H1.getD i 0*(j0+i)) :=
      sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [add_zero,e2,e3]
    refine (two_windows (fun i => T.getD i 0) H1.length H2.length _ _ (fun i hi => w0 i (by omega)) T.length (fun i => sq2 (L (j0+i))*(j0+i)) (fun i hi => by rw [h1 i hi])
      (fun i hi => by rw [h2 i hi]) w0).trans (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm)
  have hT' (j) (hj : j ∈ Ico j0 1600) : T.getD (j-j0) 0 = vs 32 (t2 j) := by
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    rw [hT _ (by omega),Nat.add_sub_cancel' a]
  have eA' : zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1 = ∑ j ∈ Ico j0 1600, vs 32 (t2 j)*sq2 (L j)*1 := by
    rw [eA,sum_getD T j0 1600 hlen fun a j => a*sq2 (L j)]
    exact sum_congr rfl fun j hj => by rw [hT' j hj,mul_one]
  have eB' : zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0 = ∑ j ∈ Ico j0 1600, vs 32 (t2 j)*sq2 (L j)*j := by
    rw [eB,sum_getD T j0 1600 hlen fun a j => a*sq2 (L j)*j]
    exact sum_congr rfl fun j hj => by rw [hT' j hj]
  have ea : sumL T = vs 32 (fR (Ico j0 1600) 0 fun _ => 1) := by
    rw [sumL_eq,sum_getD T j0 1600 hlen fun a _ => a,sum_congr rfl hT',vs_sum]
    exact vs_congr fun r _ => by rw [fR,pow_zero,Nat.div_one];exact sum_congr rfl fun j _ => (mul_one _).symm
  have eb : zC T j0 = vs 32 (fR (Ico j0 1600) 0 fun j => j) := by
    rw [zC_eq,sum_getD T j0 1600 hlen fun a j => a*j,sum_congr rfl fun j hj => by rw [hT' j hj,mul_comm,vs_mul],vs_sum]
    exact vs_congr fun r _ => by rw [fR,pow_zero,Nat.div_one];exact sum_congr rfl fun j _ => mul_comm _ _
  have g1 : ∑ j ∈ Ico j0 1600, 1 ≤ 1279200 := by
    rw [sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
    omega
  have g2 : ∑ j ∈ Ico j0 1600, j ≤ 1279200 := (sum_le_sum_of_subset hJ).trans (by rw [sum_range_id])
  obtain ⟨a1,a2⟩ := fields hc hJ hL g1
  obtain ⟨b1,b2⟩ := fields hc hJ hL g2
  have e : sums H1 H2 T j0 (sumL T) (zC T j0) = S6.mk (sumL T) (fl mA 96 (zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1)) (fl mB 328 (zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1))
      (zC T j0) (fl mA 96 (zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0)) (fl mB 328 (zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0)) := by
    simp only [sums,seqN_eq]
  rw [e,eA',eB',a1,a2,b1,b2,ea,eb,SX]
  simp only [one_mul]
end Bp
end

/- Source module: BpRows -/
@[expose] public section

/-! Final statement of one check: slope and cost rows against lattice sums with the true receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
theorem mapd (f : ℕ → ℕ) (n p : ℕ) (hp : p < n) : ((List.range n).map f).getD p 0 = f p := by rw [getD_map,if_pos hp]
noncomputable def wd (ks : List ℕ) (g : ℕ) : ℕ := if g < 13 then klF ks g-st ks g else 1600
theorem revL_SG {g : ℕ} (hg : g ≤ 13) : revL (SG Zs qs Cs cs ks g) [] = (List.range (wd ks g)).map fun p => sq2 (Lq Zs qs Cs cs ks (st ks g+p)) := by
  rw [revL_eq,List.append_nil,SG,if_pos hg,List.reverse_reverse];rfl
theorem SG_up {g : ℕ} (hg : g ≤ 13) : SG Zs qs Cs cs ks g = (List.range (wd ks g)).map fun p => sq2 (Lq Zs qs Cs cs ks (st ks g+(wd ks g-1-p))) := by
  rw [SG,if_pos hg,rev_range];rfl
set_option maxRecDepth 20000 in
/-- the right row sums -/
theorem right_sums (hc : CC c) (hK : KOk ks) {i : ℕ} (hi : i < 13) (hL : ∀ j < 1600, Lq Zs qs Cs cs ks (klF ks i+j) ≤ 110*2^96) :
    sums (revL (SG Zs qs Cs cs ks (i+1)) []) (revL (SG Zs qs Cs cs ks (i+2)) []) (tabS table 1600) 0 (sumL (tabS table 1600)) (zC (tabS table 1600) 0) =
      SX (Ico 0 1600) fun j => Lq Zs qs Cs cs ks (klF ks i+j) := by
  obtain ⟨k0,k1,k2,k3⟩ := hK
  have s1 : st ks (i+1) = klF ks i := rfl
  have s2 : st ks (i+2) = klF ks (i+1) := rfl
  have l1 : (revL (SG Zs qs Cs cs ks (i+1)) []).length = wd ks (i+1) := by rw [revL_SG (by omega),List.length_map,List.length_range]
  refine sums_eq hc (fun j hj => ?_) tabS_len (fun j hj => ?_) (fun j hj => ?_) ?_ fun j hj => hL j (mem_Ico.mp hj).2
  · rw [tabS_get hc,if_pos (by omega),zero_add]
  · rw [l1] at hj
    rw [revL_SG (by omega),mapd _ _ _ hj,s1,zero_add]
  · rw [l1]
    by_cases h13 : i+2 ≤ 13
    · rw [revL_SG h13] at hj ⊢
      rw [List.length_map,List.length_range] at hj
      have := k2 i (by omega)
      rw [mapd _ _ _ hj,s2,wd,if_pos (by omega),s1,zero_add,show klF ks (i+1)+j = klF ks i+(klF ks (i+1)-klF ks i+j) by omega]
    · rw [SG,if_neg h13] at hj
      exact absurd hj (by simp [revL])
  · rw [l1]
    by_cases h13 : i+2 ≤ 13
    · rw [revL_SG h13,List.length_map,List.length_range]
      unfold wd
      rw [if_pos (by omega),s1,s2]
      split
      · have a := k2 i (by omega)
        have b := k2 (i+1) (by omega)
        have := k3 i (by omega)
        rw [show i+1+1 = i+2 by ring] at b
        omega
      · omega
    · unfold wd
      rw [if_neg (by omega)]
      omega
set_option maxRecDepth 20000 in
/-- the left row sums -/
theorem left_sums (hc : CC c) (hK : KOk ks) {i : ℕ} (hi : i < 13) (hL : ∀ j, krF ks i-klF ks i+1 ≤ j → j < 1600 → Lq Zs qs Cs cs ks (krF ks i-j) ≤ 110*2^96) :
    sums (SG Zs qs Cs cs ks i) (if i = 0 then [] else SG Zs qs Cs cs ks (i-1)) (dropL (tabS table 1600) (krF ks i-klF ks i+1)) (krF ks i-klF ks i+1)
      (sumL (dropL (tabS table 1600) (krF ks i-klF ks i+1))) (zC (dropL (tabS table 1600) (krF ks i-klF ks i+1)) (krF ks i-klF ks i+1)) =
      SX (Ico (krF ks i-klF ks i+1) 1600) fun j => Lq Zs qs Cs cs ks (krF ks i-j) := by
  obtain ⟨k0,k1,k2,k3⟩ := hK
  obtain ⟨c1,c2⟩ := k1 i hi
  have wi : wd ks i = klF ks i-st ks i := by rw [wd,if_pos hi]
  have l1 : (SG Zs qs Cs cs ks i).length = wd ks i := by rw [SG_up (by omega),List.length_map,List.length_range]
  have si : st ks i ≤ klF ks i := by
    rw [st]
    split
    · next h => rw [h];exact Nat.sub_le _ _
    · next h => have := k2 (i-1) (by omega);rwa [Nat.sub_add_cancel (by omega)] at this
  refine sums_eq hc (fun j hj => ?_) (by rw [dropL_eq,List.length_drop,tabS_len]) (fun j hj => ?_) (fun j hj => ?_) ?_ fun j hj => hL j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  · rw [dropL_eq,getD_drop,tabS_get hc,if_pos (by omega)]
  · rw [l1] at hj
    rw [SG_up (by omega),mapd _ _ _ hj]
    congr 2
    omega
  · split at hj
    · exact absurd hj (by simp)
    · next h0 =>
      rw [if_neg h0,l1]
      rw [SG_up (by omega),List.length_map,List.length_range] at hj
      rw [SG_up (by omega),mapd _ _ _ hj]
      have e : wd ks (i-1) = klF ks (i-1)-st ks (i-1) := by rw [wd,if_pos (by omega)]
      have e2 : st ks i = klF ks (i-1) := by rw [st,if_neg h0]
      congr 2
      omega
  · rw [l1]
    split
    · next h0 =>
      subst h0
      have : st ks 0 = klF ks 0-1600 := rfl
      simp only [List.length_nil]
      omega
    · next h0 =>
      rw [SG_up (by omega),List.length_map,List.length_range]
      have e : wd ks (i-1) = klF ks (i-1)-st ks (i-1) := by rw [wd,if_pos (by omega)]
      have e2 : st ks i = klF ks (i-1) := by rw [st,if_neg h0]
      have e4 : st ks (i-1) ≤ klF ks (i-1) := by
        rw [st]
        split
        · next h => rw [h];exact Nat.sub_le _ _
        · next h => have := k2 (i-1-1) (by omega);rwa [Nat.sub_add_cancel (by omega)] at this
      have e3 : st ks (i-1)+1600 ≤ klF ks i := by
        rcases Nat.eq_zero_or_pos (i-1) with h | h   -- `split` with 1600 in the goal runs into the recursion limit in 4.36
        · have h1 : i = 1 := by omega
          have h2 : klF ks 0 ≤ klF ks 1 := k2 0 (by norm_num)
          have h4 : st ks (1-1) = klF ks 0-1600 := rfl
          subst h1
          rw [h4]
          omega
        · rw [st,if_neg h.ne']
          have := k3 (i-1-1) (by omega)
          rwa [show i-1-1+2 = i by omega] at this
      omega
/-- positions of the lattice points -/
theorem shift_R {i r : ℕ} (hu : |(uF Zs Cs i r:ℝ)-(U i r+64)*2^224| ≤ 20000) {kl j : ℕ} (h : lat kl ≤ uF Zs Cs i r) :
    |(j:ℝ)/135-((uF Zs Cs i r-lat kl:ℕ):ℝ)/2^224-(((kl+j:ℕ):ℝ)/135-64-U i r)| ≤ 1e-60 := by
  have hS : (0:ℝ) < 2^224 := by positivity
  have a1 := lat_err kl
  have a2 := abs_le.mp hu
  have e : (j:ℝ)/135-((uF Zs Cs i r:ℝ)-lat kl)/2^224-(((kl:ℝ)+j)/135-64-U i r) = (((U i r+64)*2^224-uF Zs Cs i r)+(lat kl-(kl:ℝ)/135*2^224))/2^224 := by
    field_simp
    (try ring)
  rw [Nat.cast_sub h,Nat.cast_add,e,abs_div,abs_of_pos hS,div_le_iff₀ hS,abs_le]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
theorem shift_L {i r : ℕ} (hu : |(uF Zs Cs i r:ℝ)-(U i r+64)*2^224| ≤ 20000) {kr j : ℕ} (h : uF Zs Cs i r ≤ lat kr) (hj : j ≤ kr) :
    |-((j:ℝ)/135-((lat kr-uF Zs Cs i r:ℕ):ℝ)/2^224)-(((kr-j:ℕ):ℝ)/135-64-U i r)| ≤ 1e-60 := by
  have hS : (0:ℝ) < 2^224 := by positivity
  have a1 := lat_err kr
  have a2 := abs_le.mp hu
  have e : -((j:ℝ)/135-((lat kr:ℝ)-uF Zs Cs i r)/2^224)-(((kr:ℝ)-j)/135-64-U i r) = (((U i r+64)*2^224-uF Zs Cs i r)+(lat kr-(kr:ℝ)/135*2^224))/2^224 := by
    field_simp
    (try ring)
  rw [Nat.cast_sub h,Nat.cast_sub hj,e,abs_div,abs_of_pos hS,div_le_iff₀ hS,abs_le]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
/-- term of the slope sum (doubled) or of the cost sum -/
noncomputable def tv (q : Bool) (w v : ℝ) : ℝ := if q then f1 w v else w^2
/-- true term at the lattice point `n` -/
noncomputable def Fn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (q : Bool) (u : ℝ) (n : ℕ) : ℝ :=
  G c ((n:ℝ)/135-64-u)*tv q (u+64-Hn c X U l k ((n:ℝ)/135-64)) ((n:ℝ)/135-64-u)
set_option maxHeartbeats 1000000 in
/-- the sums of the evaluator over both sides against the full sum -/
theorem both_sides (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) (hK2 : 2200 ≤ klF ks 0 ∧ klF ks 12 ≤ 15100)
    (hlat : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i)) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length) (q : Bool) :
    let Lk := Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)
    let ν := (uF Zs Cs i r:ℝ)/2^224
    let dl := ((uF Zs Cs i r-lat (klF ks i):ℕ):ℝ)/2^224
    let dr := ((lat (krF ks i)-uF Zs Cs i r:ℕ):ℝ)/2^224
    |∑ j ∈ Ico 0 1600, G c ((j:ℕ)/135-dl)*tv q (ν-(Lk (klF ks i+j):ℝ)/2^96) (1*((j:ℕ)/135-dl))+
      ∑ j ∈ Ico (krF ks i-klF ks i+1) 1600, G c ((j:ℕ)/135-dr)*tv q (ν-(Lk (krF ks i-j):ℝ)/2^96) (-1*((j:ℕ)/135-dr))-
      ∑ n ∈ Ico 540 16741, Fn c X U l k q (U i r) n| ≤ if q then 1.41e-22 else 4.3e-23 := by
  intro Lk ν dl dr
  have hS : (0:ℝ) < 2^224 := by positivity
  have hP := mkPF hI hK hlat
  have hu := hI.iu i hi r hr
  obtain ⟨b1,b2⟩ := hlat i hi r hr
  obtain ⟨g1,g2⟩ := hP.gap hi b1 b2
  have dl1 : dl ≤ 0.35 := (div_le_iff₀ hS).mpr g1
  have dr1 : dr ≤ 0.35 := (div_le_iff₀ hS).mpr g2
  have dl0 : 0 ≤ dl := div_nonneg (Nat.cast_nonneg _) hS.le
  have dr0 : 0 ≤ dr := div_nonneg (Nat.cast_nonneg _) hS.le
  obtain ⟨k0,k1,k2,k3⟩ := hK
  obtain ⟨c1,c2⟩ := k1 i hi
  have mono : ∀ m, i+m < 13 → klF ks i ≤ klF ks (i+m) := by
    intro m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (k2 (i+m) (by omega))
  have mono0 : ∀ m, m < 13 → klF ks 0 ≤ klF ks m := by
    intro m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (k2 m (by omega))
  have hl0 : 2200 ≤ klF ks i := hK2.1.trans (mono0 i hi)
  have hl1 : klF ks i ≤ 15100 := by
    have := mono (12-i) (by omega)
    rw [show i+(12-i) = 12 by omega] at this
    exact this.trans hK2.2
  set kl := klF ks i
  set kr := krF ks i
  -- the terms of the evaluator by lattice point
  set E : ℕ → ℝ := fun n => if kl ≤ n then G c (((n-kl:ℕ):ℝ)/135-dl)*tv q (ν-(Lk n:ℝ)/2^96) (1*(((n-kl:ℕ):ℝ)/135-dl))
    else G c (((kr-n:ℕ):ℝ)/135-dr)*tv q (ν-(Lk n:ℝ)/2^96) (-1*(((kr-n:ℕ):ℝ)/135-dr)) with hE
  have s1 : ∑ j ∈ Ico 0 1600, G c ((j:ℕ)/135-dl)*tv q (ν-(Lk (kl+j):ℝ)/2^96) (1*((j:ℕ)/135-dl)) = ∑ n ∈ Ico kl (kl+1600), E n := by
    rw [sum_Ico_eq_sum_range E,Nat.add_sub_cancel_left,←range_eq_Ico]
    refine sum_congr rfl fun j _ => ?_
    rw [hE]
    (try dsimp only)
    rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have s2 : ∑ j ∈ Ico (kr-kl+1) 1600, G c ((j:ℕ)/135-dr)*tv q (ν-(Lk (kr-j):ℝ)/2^96) (-1*((j:ℕ)/135-dr)) = ∑ n ∈ Ico (kr-1599) kl, E n := by
    have h := sum_Ico_reflect E (kr-kl+1) (m:=1600) (n:=kr) (by omega)
    rw [show kr+1-1600 = kr-1599 by omega,show kr+1-(kr-kl+1) = kl by omega] at h
    rw [←h]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    rw [hE]
    (try dsimp only)
    rw [if_neg (by omega),Nat.sub_sub_self (by omega)]
  rw [s1,s2,add_comm,sum_Ico_consecutive _ (by omega) (by omega)]
  have hν : |ν-(U i r+64)| ≤ 1e-60 := by
    have e : ν-(U i r+64) = ((uF Zs Cs i r:ℝ)-(U i r+64)*2^224)/2^224 := by rw [sub_div,mul_div_cancel_right₀ _ hS.ne']
    rw [e,abs_div,abs_of_pos hS,div_le_iff₀ hS]
    exact hu.trans (by norm_num)
  have hUr := abs_le.mp (hI.hU i hi r hr)
  have hνr := abs_le.mp hν
  have wr {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 109) : |U i r+64-h| ≤ 110 := by rw [abs_le];constructor <;> linarith
  -- one term
  have term {n : ℕ} {v : ℝ} (hv : |v-((n:ℝ)/135-64-U i r)| ≤ 1e-60) (hv1 : |(n:ℝ)/135-64-U i r| ≤ 11.86) :
      |G c v*tv q (ν-(Lk n:ℝ)/2^96) v-Fn c X U l k q (U i r) n| ≤ if q then 3.32e-26 else 2.76e-27 := by
    obtain ⟨r1,r2⟩ := rec_near hI hP hi hr n hv1
    have hH := Hn_range hP ((n:ℝ)/135-64)
    have h0 : (0:ℝ) ≤ (Lk n:ℝ)/2^96 := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have h1 : (Lk n:ℝ)/2^96 ≤ 110 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast r1)
    have hw : |ν-(Lk n:ℝ)/2^96| ≤ 110 := by rw [abs_le];constructor <;> linarith
    have ha : |ν-(Lk n:ℝ)/2^96-(U i r+64-Hn c X U l k ((n:ℝ)/135-64))| ≤ |(Lk n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)|+1e-60 := by
      rw [show ν-(Lk n:ℝ)/2^96-(U i r+64-Hn c X U l k ((n:ℝ)/135-64)) = (ν-(U i r+64))-((Lk n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)) by ring]
      refine (abs_sub _ _).trans ?_
      linarith
    obtain ⟨t1,t2⟩ := f1_change hI.hc hv le_rfl hw (wr hH.1 hH.2) (hv1.trans (by norm_num)) ha r2
    rw [Fn]
    cases q with
    | true => exact t1.trans (by norm_num)
    | false => exact t2.trans (by norm_num)
  have yR (j : ℕ) := shift_R (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=r) hu (kl:=kl) (j:=j) b1
  have yL (j : ℕ) (hj : j ≤ kr) := shift_L (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=r) hu (kr:=kr) (j:=j) b2 hj
  have hin : ∀ n ∈ Ico (kr-1599) (kl+1600), |E n-Fn c X U l k q (U i r) n| ≤ if q then 3.32e-26 else 2.76e-27 := by
    intro n hn
    obtain ⟨n1,n2⟩ := mem_Ico.mp hn
    rw [hE]
    (try dsimp only)
    split
    · next h =>
      have h1 := yR (n-kl)
      rw [Nat.add_sub_cancel' h] at h1
      have h2 : ((n-kl:ℕ):ℝ) ≤ 1599 := by exact_mod_cast (by omega : n-kl ≤ 1599)
      have h3 : (0:ℝ) ≤ ((n-kl:ℕ):ℝ) := Nat.cast_nonneg _
      rw [one_mul]
      refine term h1 ?_
      have := abs_le.mp h1
      change _ ≤ ((n-kl:ℕ):ℝ)/135-dl-_ ∧ ((n-kl:ℕ):ℝ)/135-dl-_ ≤ _ at this
      rw [abs_le]
      constructor <;> linarith [this.1,this.2]
    · next h =>
      have h1 := yL (kr-n) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self (by omega)] at h1
      have h2 : ((kr-n:ℕ):ℝ) ≤ 1599 := by exact_mod_cast (by omega : kr-n ≤ 1599)
      have h3 : (0:ℝ) ≤ ((kr-n:ℕ):ℝ) := Nat.cast_nonneg _
      rw [neg_one_mul,←G_even]
      refine term h1 ?_
      have := abs_le.mp h1
      change _ ≤ -(((kr-n:ℕ):ℝ)/135-dr)-_ ∧ -(((kr-n:ℕ):ℝ)/135-dr)-_ ≤ _ at this
      rw [abs_le]
      constructor <;> linarith [this.1,this.2]
  have far (n m : ℕ) (h : 11.5+(m:ℝ)/135 ≤ |(n:ℝ)/135-64-U i r|) : |Fn c X U l k q (U i r) n| ≤ 1.3e-24*0.923^m := by
    have hH := Hn_range hP ((n:ℝ)/135-64)
    obtain ⟨t1,t2⟩ := far_term hI.hc (wr hH.1 hH.2) m h
    rw [Fn]
    cases q with
    | true => exact t1
    | false => exact t2
  have hw := window (F:=Fn c X U l k q (U i r)) (E:=E) (a:=kr-1599) (b:=kl+1600) (A:=540) (B:=16741) (e:=if q then 3.32e-26 else 2.76e-27)
    (by omega) (by omega) (by omega) (by split <;> norm_num) (by omega) hin
    (fun m _ => by
      refine far _ m ?_
      have h1 := abs_le.mp (yR (1600+m))
      change _ ≤ ((1600+m:ℕ):ℝ)/135-dl-_ ∧ ((1600+m:ℕ):ℝ)/135-dl-_ ≤ _ at h1
      rw [←add_assoc,Nat.cast_add 1600 m] at h1
      refine le_trans ?_ (le_abs_self _)
      push_cast at h1 ⊢
      linarith [h1.2])
    (fun m hm => by
      refine far _ m ?_
      have h1 := abs_le.mp (yL (1600+m) (by omega))
      change _ ≤ -(((1600+m:ℕ):ℝ)/135-dr)-_ ∧ -(((1600+m:ℕ):ℝ)/135-dr)-_ ≤ _ at h1
      rw [show kr-(1600+m) = kr-1599-1-m by omega,Nat.cast_add 1600 m] at h1
      refine le_trans ?_ (neg_le_abs _)
      rw [Nat.cast_ofNat] at h1
      linarith [h1.1])
  refine hw.trans ?_
  split <;> norm_num
end
end Bp
end

/- Source module: BpCert -/
@[expose] public section

/-! Final statement of one check. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
/-- slope row and cost row with lattice step 1/135 -/
noncomputable def RG (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (i r : ℕ) : ℝ := (∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n)/270+(U i r-X i r)/25
noncomputable def RJ (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (i r : ℕ) : ℝ := (∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n)/135+(X i r-U i r)^2/25
theorem getD_dropG {α : Type*} (l : List α) (n k : ℕ) (a : α) : (l.drop n).getD k a = l.getD (n+k) a := by
  simp [List.getD_eq_getElem?_getD]
theorem mem_getD {α : Type*} (L : List α) (j : ℕ) (a : α) (h : j < L.length) : L.getD j a ∈ L := by
  rw [List.getD_eq_getElem _ _ h];exact List.getElem_mem h
theorem shift_g {v g : ℕ} {R e : ℝ} (hv : |(v:ℝ)/2^224-R| ≤ e) (h : Nat.shiftRight v (nat_lit 128) = g) : |(g:ℝ)/2^96-R| ≤ e+1.3e-29 := by
  have h1 := fdiv v (b:=2^128) (by positivity)
  have e1 : v/2^128 = g := by rw [←h];exact (Nat.shiftRight_eq_div_pow _ _).symm
  rw [e1,castQ] at h1
  have h2 : (v:ℝ)/2^128/2^96 = v/2^224 := by rw [div_div,←pow_add]
  have h3 : (0:ℝ) < 2^96 := by positivity
  have a1 : (v:ℝ)/2^224-1/2^96 ≤ (g:ℝ)/2^96 := by
    rw [←h2,←sub_div]
    exact div_le_div_of_nonneg_right h1.1 h3.le
  have a2 : (g:ℝ)/2^96 ≤ (v:ℝ)/2^224 := by
    rw [←h2]
    exact div_le_div_of_nonneg_right h1.2 h3.le
  have a3 : (1:ℝ)/2^96 ≤ 1.3e-29 := by norm_num
  have := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith [this.1,this.2]
/-- hypotheses of a check together with the check -/
structure Ok (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) : Prop where
  hI : Inp Zs qs Cs cs c X U l k
  hK : KOk ks
  hK2 : 2200 ≤ klF ks 0 ∧ klF ks 12 ≤ 15100
  h : check table Zs qs Cs cs ks gs es = true
  hgs : ∀ i < 13, (gs.getD i []).length = Zs.length
variable {gs es : List (List ℕ)}
theorem Ok.lat (O : Ok Zs qs Cs cs ks gs es c X U l k) : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i) :=
  fun _ hi => (cell_facts O.hI O.hK O.h O.hgs hi).2.2
theorem Ok.PF (O : Ok Zs qs Cs cs ks gs es c X U l k) : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) := mkPF O.hI O.hK O.lat
theorem Ok.Lq (O : Ok Zs qs Cs cs ks gs es c X U l k) (n : ℕ) : Lq Zs qs Cs cs ks n = Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n :=
  Lq_eq O.hI O.PF (fun _ hi => (cell_facts O.hI O.hK O.h O.hgs hi).2.1) n
/-- integer results of the two sides at one point -/
theorem Ok.sides (O : Ok Zs qs Cs cs ks gs es c X U l k) {i : ℕ} (hi : i < 13) :
    ∃ p n z p' n' z' : ℕ → ℕ, (∀ r < Zs.length, |((p r:ℝ)/2^224-n r/2^224)+((p' r:ℝ)/2^224-n' r/2^224)-∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n| ≤ 1.96e-22 ∧
      |(z r:ℝ)/2^224+(z' r:ℝ)/2^224-∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n| ≤ 4.8e-23) ∧
      (∀ r < Zs.length, Nat.shiftRight (gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r)) (nat_lit 128) = (gs.getD i []).getD r 0) ∧
      ∀ j < (es.getD i []).length, 48+j < Zs.length ∧ Nat.shiftRight (cval (uF Zs Cs i (48+j)) (xF Zs cs i (48+j)) (z (48+j)) (z' (48+j))) (nat_lit 128) = (es.getD i []).getD j 0 := by
  have hc := O.hI.hc
  have hS : (0:ℝ) < 2^224 := by positivity
  obtain ⟨f1',f2,f3⟩ := cell_facts O.hI O.hK O.h O.hgs hi
  have h1 := check_cell Zs qs Cs cs ks O.hI.hCs O.hK O.h hi
  obtain ⟨c1,c2⟩ := O.hK.2.1 i hi
  have len0 : 48 ≤ Zs.length := O.hI.h48
  -- receivers in both windows
  have ring0 (n : ℕ) (hn : |(n:ℝ)/135-64-U i 0| ≤ 11.86) : Bp.Lq Zs qs Cs cs ks n ≤ 110*2^96 := by
    rw [O.Lq]
    exact (rec_near O.hI O.PF hi (by omega) n hn).1
  have gp (r) (hr : r < Zs.length) : ((uF Zs Cs i r-Bp.lat (klF ks i):ℕ):ℝ) ≤ 0.35*2^224 ∧ ((Bp.lat (krF ks i)-uF Zs Cs i r:ℕ):ℝ) ≤ 0.35*2^224 :=
    O.PF.gap hi (f3 r hr).1 (f3 r hr).2
  have g0 := gp 0 (by omega)
  have hLR : ∀ j < 1600, Bp.Lq Zs qs Cs cs ks (klF ks i+j) ≤ 110*2^96 := by
    intro j hj
    refine ring0 _ ?_
    have h1 := abs_le.mp (shift_R (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=0) (O.hI.iu i hi 0 (by omega)) (j:=j) (f3 0 (by omega)).1)
    have h2 := (div_le_iff₀ hS).mpr g0.1
    have h3 : (0:ℝ) ≤ ((uF Zs Cs i 0-Bp.lat (klF ks i):ℕ):ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) hS.le
    have h4 : (j:ℝ) ≤ 1599 := by exact_mod_cast Nat.le_of_lt_succ hj
    have h5 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2]
  have hLL : ∀ j, krF ks i-klF ks i+1 ≤ j → j < 1600 → Bp.Lq Zs qs Cs cs ks (krF ks i-j) ≤ 110*2^96 := by
    intro j _ hj
    refine ring0 _ ?_
    have := O.hK2.1
    have kl0 : 1600 ≤ krF ks i := by
      have mono0 : ∀ m, m < 13 → klF ks 0 ≤ klF ks m := by
        intro m
        induction m with
        | zero => exact fun _ => le_rfl
        | succ m ih => exact fun h => (ih (by omega)).trans (O.hK.2.2.1 m (by omega))
      have := mono0 i hi
      omega
    have h1 := abs_le.mp (shift_L (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=0) (O.hI.iu i hi 0 (by omega)) (j:=j) (f3 0 (by omega)).2 (by omega))
    have h2 := (div_le_iff₀ hS).mpr g0.2
    have h3 : (0:ℝ) ≤ ((Bp.lat (krF ks i)-uF Zs Cs i 0:ℕ):ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) hS.le
    have h4 : (j:ℝ) ≤ 1599 := by exact_mod_cast Nat.le_of_lt_succ hj
    have h5 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2]
  rw [cellOk_eq] at h1
  (try dsimp only at h1)
  rw [right_sums hc O.hK hi hLR,left_sums hc O.hK hi hLL,gd_iff,f1'] at h1
  have hU (r) (hr : r < Zs.length) : (uF Zs Cs i r:ℝ) ≤ 110*2^224 := by
    have a := (abs_le.mp (O.hI.iu i hi r hr)).2
    have b := (abs_le.mp (O.hI.hU i hi r hr)).2
    have d : (U i r+64)*2^224 ≤ 109*2^224 := mul_le_mul_of_nonneg_right (by linarith) hS.le
    have e : (20000:ℝ) ≤ 1*2^224 := by norm_num
    linarith
  have sR (r : ℕ) (hr : r < Zs.length) := side_val hc (J:=Ico 0 1600) (L:=fun j => Bp.Lq Zs qs Cs cs ks (klF ks i+j)) (fun j hj => (mem_Ico.mp hj).2) (gp r hr).1
    (fun j hj => hLR j (mem_Ico.mp hj).2) (hU r hr) true
  have sL (r : ℕ) (hr : r < Zs.length) := side_val hc (J:=Ico (krF ks i-klF ks i+1) 1600) (L:=fun j => Bp.Lq Zs qs Cs cs ks (krF ks i-j)) (fun j hj => (mem_Ico.mp hj).2) (gp r hr).2
    (fun j hj => hLL j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2) (hU r hr) false
  choose! p n z hk h2 h3 using sR
  choose! p' n' z' hk' h2' h3' using sL
  have pt (r) (hr : r < Zs.length) : (ptsF Zs Cs cs ks i).toL.getD r default = ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD r []) := by
    rw [f2]
    exact map_getD _ _ _ hr _ _
  refine ⟨p,n,z,p',n',z',fun r hr => ?_,fun r hr => ?_,fun j hj => ?_⟩
  · have a1 := abs_le.mp (h2 r hr)
    have a2 := abs_le.mp (h2' r hr)
    have a3 := abs_le.mp (h3 r hr)
    have a4 := abs_le.mp (h3' r hr)
    have b1 := both_sides O.hI O.hK O.hK2 O.lat hi hr true
    have b2 := both_sides O.hI O.hK O.hK2 O.lat hi hr false
    (try dsimp only at b1 b2)
    rw [if_pos rfl] at b1
    rw [if_neg (by decide)] at b2
    simp only [←O.Lq,tv,if_true] at b1
    simp only [←O.Lq,tv,Bool.false_eq_true,if_false] at b2
    simp only [if_true] at a1
    simp only [Bool.false_eq_true,if_false] at a2
    have b1 := abs_le.mp b1
    have b2 := abs_le.mp b2
    constructor
    · rw [abs_le]
      constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,b1.1,b1.2]
    · rw [abs_le]
      constructor <;> linarith [a3.1,a3.2,a4.1,a4.2,b2.1,b2.2]
  · obtain ⟨_,q⟩ := gRows_get _ _ _ _ _ _ h1.1 r (by rw [O.hgs i hi];exact hr)
    rw [pt r hr] at q
    have q2 := (hk r hr _).symm.trans q
    have q3 := (hk' r hr _).symm.trans q2
    exact Nat.eq_of_beq_eq_true q3
  · obtain ⟨q0,q⟩ := cRows_get _ _ _ _ _ _ h1.2 j hj
    rw [dropP_eq,List.length_drop,f2,List.length_map] at q0
    have hr : 48+j < Zs.length := by omega
    rw [dropP_eq,getD_dropG,pt _ hr] at q
    have q2 := (hk _ hr _).symm.trans q
    have q3 := (hk' _ hr _).symm.trans q2
    exact ⟨hr,Nat.eq_of_beq_eq_true q3⟩
/-- slope rows -/
theorem Ok.slope (O : Ok Zs qs Cs cs ks gs es c X U l k) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length) (hg : 1 ≤ (gs.getD i []).getD r 0) :
    |((gs.getD i []).getD r 0:ℝ)/2^96-1-RG c X U l k i r| ≤ 8e-25 := by
  obtain ⟨p,n,z,p',n',z',h1,h2,-⟩ := O.sides hi
  have e := h2 r hr
  have hS : (0:ℝ) < 2^224 := by positivity
  set g := (gs.getD i []).getD r 0
  have a := abs_le.mp (h1 r hr).1
  have ix := abs_le.mp (O.hI.ix i hi r hr)
  have iu := abs_le.mp (O.hI.iu i hi r hr)
  have pos : gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r) ≠ 0 := by
    intro h0
    rw [h0,shr,Nat.zero_div] at e
    omega
  have v : gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r) = (one+((p r+p' r)/270+uF Zs Cs i r/25))-((n r+n' r)/270+xF Zs cs i r/25) := rfl
  have w : ((gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r):ℕ):ℝ) = (2^224+((((p r+p' r)/270:ℕ):ℝ)+((uF Zs Cs i r/25:ℕ):ℝ)))-((((n r+n' r)/270:ℕ):ℝ)+((xF Zs cs i r/25:ℕ):ℝ)) := by
    rw [v] at pos ⊢
    rw [Nat.cast_sub (by omega),Nat.cast_add,one_real]
    simp only [Nat.cast_add]
  have d1 := fdiv (p r+p' r) (b:=270) (by norm_num)
  have d2 := fdiv (n r+n' r) (b:=270) (by norm_num)
  have d3 := fdiv (uF Zs Cs i r) (b:=25) (by norm_num)
  have d4 := fdiv (xF Zs cs i r) (b:=25) (by norm_num)
  have key : |((gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r):ℕ):ℝ)/2^224-(1+RG c X U l k i r)| ≤ 7.3e-25 := by
    rw [w,RG]
    set S := ∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n
    have a' : -(1.96e-22*2^224) ≤ ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 ∧ ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 ≤ 1.96e-22*2^224 := by
      have e : ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 = (((p r:ℝ)/2^224-n r/2^224)+((p' r:ℝ)/2^224-n' r/2^224)-S)*2^224 := by field_simp;(try ring)
      rw [e,←neg_mul]
      exact ⟨mul_le_mul_of_nonneg_right a.1 hS.le,mul_le_mul_of_nonneg_right a.2 hS.le⟩
    push_cast at d1 d2 d3 d4
    have tiny : (3000:ℝ) ≤ 1e-40*2^224 := by norm_num
    generalize (2:ℝ)^224 = T at *
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hS,div_le_iff₀ hS]
    constructor <;> linarith [a'.1,a'.2,d1.1,d1.2,d2.1,d2.2,d3.1,d3.2,d4.1,d4.2,ix.1,ix.2,iu.1,iu.2]
  have := shift_g key e
  rw [sub_sub]
  exact this.trans (by norm_num)
/-- cost rows -/
theorem Ok.cost (O : Ok Zs qs Cs cs ks gs es c X U l k) {i j : ℕ} (hi : i < 13) (hj : j < (es.getD i []).length) (hX : |X i (48+j)| ≤ 50) :
    |((es.getD i []).getD j 0:ℝ)/2^96-RJ c X U l k i (48+j)| ≤ 4e-25 := by
  obtain ⟨p,n,z,p',n',z',h1,-,h2⟩ := O.sides hi
  obtain ⟨hr,e⟩ := h2 j hj
  set r := 48+j
  have hS : (0:ℝ) < 2^224 := by positivity
  have a := abs_le.mp (h1 r hr).2
  have hU := O.hI.hU i hi r hr
  have ad := abs_diff (O.hI.ix i hi r hr) (O.hI.iu i hi r hr)
  set D := xF Zs cs i r-uF Zs Cs i r+(uF Zs Cs i r-xF Zs cs i r)
  have eD : |(X i r+64)*2^224-(U i r+64)*2^224| = |X i r-U i r| * 2^224 := by
    rw [←sub_mul,abs_mul,abs_of_pos hS]
    congr 2
    ring
  rw [eD] at ad
  have hd : |X i r-U i r| ≤ 95 := (abs_sub _ _).trans (by linarith)
  have hD : (D:ℝ) ≤ 96*2^224 := by
    have := (abs_le.mp ad).2
    have b := mul_le_mul_of_nonneg_right hd hS.le
    have : (22000:ℝ) ≤ 1*2^224 := by norm_num
    linarith
  have m := abs_le.mp (mu_err ad ad ((abs_abs _).le.trans hd) hD)
  rw [show |X i r-U i r| * |X i r-U i r| = (X i r-U i r)^2 by rw [abs_mul_abs_self];ring] at m
  have v : cval (uF Zs Cs i r) (xF Zs cs i r) (z r) (z' r) = (z r+z' r)/135+mu D D/25 := rfl
  have d1 := fdiv (z r+z' r) (b:=135) (by norm_num)
  have d2 := fdiv (mu D D) (b:=25) (by norm_num)
  have key : |((cval (uF Zs Cs i r) (xF Zs cs i r) (z r) (z' r):ℕ):ℝ)/2^224-RJ c X U l k i r| ≤ 3.6e-25 := by
    rw [v,RJ,Nat.cast_add]
    set S := ∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n
    have a' : -(4.8e-23*2^224) ≤ ((z r:ℝ)+z' r)-S*2^224 ∧ ((z r:ℝ)+z' r)-S*2^224 ≤ 4.8e-23*2^224 := by
      have e : ((z r:ℝ)+z' r)-S*2^224 = ((z r:ℝ)/2^224+(z' r:ℝ)/2^224-S)*2^224 := by field_simp;(try ring)
      rw [e,←neg_mul]
      exact ⟨mul_le_mul_of_nonneg_right a.1 hS.le,mul_le_mul_of_nonneg_right a.2 hS.le⟩
    push_cast at d1 d2
    have tiny : (5000000:ℝ) ≤ 1e-40*2^224 := by norm_num
    generalize (X i r-U i r)^2 = Q at *
    generalize (2:ℝ)^224 = T at *
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hS,div_le_iff₀ hS]
    constructor <;> linarith [a'.1,a'.2,d1.1,d1.2,d2.1,d2.2,m.1,m.2]
  exact (shift_g key e).trans (by norm_num)
end
end Bp
end
