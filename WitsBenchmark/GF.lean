/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.A_x0
public import WitsBenchmark.PRowF
public import WitsBenchmark.PT

public import WitsBenchmark.E_q13_7_M
public import WitsBenchmark.E_x0_0_M
public import WitsBenchmark.E_s12_0_M
public import WitsBenchmark.E_x0_7_M

public import WitsBenchmark.GB
public import WitsBenchmark.B4_M

/- Source module: E_q13_0_M -/
@[expose] public section

/-! ### E_q13_0 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_0 9 24 6144 (segZ gda hsA hrA 11 pd_q13 as_q13 sg_q13_0)
theorem _root_.Pan.tE_q13_0 : segD gda hsA hrA 11 pd_q13 as_q13 sg_q13_0 sd_q13_0 = true := Fs.ok gda hsA hrA 6 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_1 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_1 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_1)
theorem _root_.Pan.tE_q13_1 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_1 sd_q13_1 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_2 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_2 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_2)
theorem _root_.Pan.tE_q13_2 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_2 sd_q13_2 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_3 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_3 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_3)
theorem _root_.Pan.tE_q13_3 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_3 sd_q13_3 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_4 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_4 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_4)
theorem _root_.Pan.tE_q13_4 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_4 sd_q13_4 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_5 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_5 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_5)
theorem _root_.Pan.tE_q13_5 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_5 sd_q13_5 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end

/-! ### E_q13_6 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_q13_6 9 24 6144 (segZ gda hsA hrA 10 pd_q13 as_q13 sg_q13_6)
theorem _root_.Pan.tE_q13_6 : segD gda hsA hrA 10 pd_q13 as_q13 sg_q13_6 sd_q13_6 = true := Fs.ok gda hsA hrA 5 _ _ _ _ (by decide +kernel)
end Pan
end
end

/- Source module: F_q13 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_q13 (rowsD gda pd_q13 gp_q13 [sd_q13_0,sd_q13_1,sd_q13_2,sd_q13_3,sd_q13_4,sd_q13_5,sd_q13_6,sd_q13_7,sd_q13_8,sd_q13_9,sd_q13_10,sd_q13_11,sd_q13_12])
end Pan
end

/- Source module: F_s12 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_s12 (rowsD gda pd_s12 gp_s12 [sd_s12_0,sd_s12_1,sd_s12_2,sd_s12_3,sd_s12_4,sd_s12_5,sd_s12_6,sd_s12_7,sd_s12_8,sd_s12_9,sd_s12_10,sd_s12_11,sd_s12_12])
end Pan
end

/- Source module: F_x0 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
ktm Pan.tF_x0 (rowsD gdw pd_x0 gp_x0 [sd_x0_0,sd_x0_1,sd_x0_2,sd_x0_3,sd_x0_4,sd_x0_5,sd_x0_6,sd_x0_7,sd_x0_8,sd_x0_9,sd_x0_10,sd_x0_11,sd_x0_12,sd_x0_13])
end Pan
end

/- Source module: GD -/
@[expose] public section

/-! Lane D, glue D: all tests of `rowsD` give `RowsOk`. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0 Nd Gd Pd Cr Rs SC)
open PanD (yc no be be2 Th Rl Ll zt TabOk RowF PN Sp Mv Fo Pr CellOk StepOk KOk)
open PanD.R (Win uf φF φP Nr Rw)
open Wits.Gaussian.V14.Interpolation (node)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos cutVel blend exactDot)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rowPart lossFactor)
open Wits.Gaussian.V13.Flow (gauss)
variable {m : ℕ} {D : Desc m} {pt : ℕ → ℕ × ℕ} {B : ℕ → ℝ → ℝ} {t : List ℕ}

/-- **the free cut is straight**: only two coefficients, the usual size, and it is not centred at the phase; true for all 15 panels -/
def Desc.StraightCut (D : Desc m) : Prop := ∃ (c₀ c₁ : ℤ) (l : List ℤ), D.cuts D.k.castSucc.succ = c₀::c₁::l ∧ (∀ c ∈ l, c = 0) ∧ |c₀| ≤ 8*SC ∧
  (SC:ℤ) ≤ 10*c₁ ∧ c₁ ≤ 2*SC ∧ 1/100 ≤ D.h ∧ 0.1 ≤ (c₀:ℝ)/SC+(c₁:ℝ)/SC*D.x₀

/-! ### Lists -/
theorem f2_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hr⟩ := ih a ha; exact ⟨b,List.mem_cons_of_mem _ hb,hr⟩
theorem f2_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hr⟩ := ih a ha; exact ⟨b,List.mem_cons_of_mem _ hb,hr⟩
theorem f2_fin {α : Type} {n : ℕ} {R : α → Fin n → Prop} {l : List α} (h : List.Forall₂ R l (List.finRange n)) (d : α) (i : Fin n) : R (l.getD i.val d) i := by
  obtain ⟨h₁,h₂⟩ := List.forall₂_iff_get.mp h
  have hl : l.length = n := by rw [h₁,List.length_finRange]
  have := h₂ i.val (by omega) (by rw [List.length_finRange]; exact i.isLt)
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using this

/-! ### Points -/
def ds (m : ℕ) : Fin (m+1) → ℕ := fun i => i.val
theorem blend_abs {a b z : ℝ} (ha : |a| ≤ 50) (hb : |b| ≤ 50) (hz : |z| ≤ 1.15) : |blend a b z| ≤ 110 := by
  have h₁ : |1-z| ≤ 2.15 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have h₂ : |1+z| ≤ 2.15 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  unfold blend
  rw [abs_div,abs_two,div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a₁ := mul_le_mul h₁ ha (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul h₂ hb (abs_nonneg _) (by norm_num)
  linarith
theorem input_abs (hD : D.Good) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) : |(D.F v).input i z| ≤ 110 := by
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  exact blend_abs (hok i).facts.x₀ (hok i).facts.x₁ hz
theorem mv_ok {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} (hD : D.Good) (hV : Front D p shift Ts ps Ds V) : Mv shift fun v => (D.F v).shift := by
  refine ⟨hV.move,fun v hv => ?_⟩
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  exact (hok 0).shift.trans (by norm_num)
theorem sp_ok {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} (hD : D.Good) (hS : Sizes D) (hV : Front D p shift Ts ps Ds V) (i : Fin (m+1))
    {n : Nd} {z w : ℝ} (hz : |z| ≤ 1.15) (hn : NodeOk n z w) : Sp (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) n (D.off i z) (fun v => (D.F v).input i z/5) := by
  refine ⟨fun k => hV.site i n z w hz hn false k,fun v hv => ⟨(hS.off i z v hz hv).1,?_⟩⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]
  have := input_abs hD hv i hz
  norm_num; linarith
theorem kok {q : ℝ} {g : Gd} (h : Common q g) : KOk g.kc.f g.kc.c f₀ c₀ := by
  have e₁ : 1/(128*135*√(2*π)) = f₀ := by unfold f₀ uf; field_simp; (try ring)
  have e₂ : 1/(16*135*√(2*π)) = c₀ := by unfold c₀ uf; field_simp; (try ring)
  have h₁ := h.f
  have h₂ := h.c
  rw [e₁] at h₁; rw [e₂] at h₂
  have u := PanD.R.uf_pos
  have u' := PanD.R.uf_le
  have f0 : 0 ≤ f₀ ∧ f₀ ≤ 1/40000 := ⟨by unfold f₀; positivity,by unfold f₀; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩
  have c0 : 0 ≤ c₀ ∧ c₀ ≤ 1/5000 := ⟨by unfold c₀; positivity,by unfold c₀; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩
  have big : ∀ {k : ℕ} {a A : ℝ} {N : ℕ}, |(k:ℝ)/2^104-a| ≤ 1/2^104 → a ≤ A → (A+1/2^104)*2^104 ≤ (N:ℝ) → k ≤ N := fun {k a A N} h h' hN => by
    have := (abs_le.mp h).2
    have h₂ : (k:ℝ)/2^104 ≤ A+1/2^104 := by linarith
    rw [div_le_iff₀ (by positivity)] at h₂
    exact_mod_cast h₂.trans hN
  exact ⟨h₁,big h₁ f0.2 (by norm_num),h₂,big h₂ c0.2 (by norm_num),f0,c0⟩

/-! ### Conclusions at a point -/
theorem fo_concl (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) {E A : ℝ}
    (h : Fo (FF D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) E) (hE : E ≤ A) {v : ℝ} (hv : |v| ≤ 1) :
    |(D.F v).pointG (D.F v).grid i z| ≤ A+D.δ := by
  obtain ⟨s,hs,h₁⟩ := h v hv
  have h₂ := force_at hD hS hP hp hT hv i hz hs
  have k := (kap hD).1
  generalize PanD.Rv (fun n => FF D pt t i n v) s+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5) = Y at *
  have := abs_sub_abs_le_abs_sub ((D.F v).pointG (D.F v).grid i z) Y
  rw [abs_sub_comm] at this
  unfold Desc.δ
  norm_num at h₁ h₂ ⊢; linarith
/-- a packed price near the exact one -/
def Near' (D : Desc m) (i : Fin (m+1)) (z : ℝ) (u : ℕ) : Prop := PN u ∧ ∀ v : ℝ, |v| ≤ 1 → |PanD.val u v-(D.F v).cutCost (D.F v).grid i z| ≤ 9.4e-14+2e4*D.κ
theorem pr_concl (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) {u : ℕ}
    (h : Pr (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) u) : Near' D i z u := by
  refine ⟨h.1,fun v hv => ?_⟩
  obtain ⟨s,hs,h₁⟩ := h.2 v hv
  have h₂ := price_at' hD hS hP hp hT hv i hz hs
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  norm_num; linarith
/-- size of the exact prices at the ends -/
theorem cost_size (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1) :
    0 ≤ (D.F v).cutCost (D.F v).grid i z ∧ (D.F v).cutCost (D.F v).grid i z ≤ 240 := by
  have e₂ : (D.F v).cutCost (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))^2+∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.cutCost; rw [Wits.Gaussian.V13.FixedPath.real_row,if_neg (by simp)]
  obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
  have h₁ := ((hok i).facts.effort z hz).le
  have h₁' : |(D.F v).r i z-((D.F v).input i z-(D.F v).shift)| ≤ 8.05 := by
    unfold Family.r Family.input
    change |Wits.Gaussian.V14.Outer.trial ((D.F v).cells i) (D.F v).phase z-blend (cutPos (D.F v).phase ((D.F v).cuts i.castSucc)) (cutPos (D.F v).phase ((D.F v).cuts i.succ)) z| ≤ 8.05 at h₁
    refine le_of_eq_of_le ?_ h₁
    congr 1; ring
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁' 2
  rw [sq_abs] at h₂
  have h₃ : 0 ≤ ∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := MeasureTheory.integral_nonneg fun y => by
    unfold rowPart; rw [if_neg (by simp)]; unfold lossFactor
    exact mul_nonneg (sq_nonneg _) (by rw [gauss_uf]; exact mul_nonneg PanD.R.uf_pos.le (exp_pos _).le)
  have h₄ := (int_at hD hS hp hv i (hz.trans (by norm_num))).2
  have cl := (rw_at hD hS hP hp hT hv i).cl
  have h₅ : |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j))| ≤ 230 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun j : ℤ => 0.4*1.6488*(1/135*(exp (-|(j:ℝ)/135-D.off i z v|)*(144+24* |(j:ℝ)/135-D.off i z v|+1* |(j:ℝ)/135-D.off i z v|^2)))) fun j hj => ?_).trans ?_)
    · have c := cl j hj
      rw [abs_mul,abs_mul,abs_of_pos PanD.R.uf_pos,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
      unfold PanD.R.φP
      rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
      have c₂ : |D.off i z v-ga D i v j| ≤ |(j:ℝ)/135-D.off i z v|+12 := by
        rw [show D.off i z v-ga D i v j = -((j:ℝ)/135-D.off i z v)-(ga D i v j-(j:ℝ)/135) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]; linarith
      have c₃ := pow_le_pow_left₀ (abs_nonneg _) c₂ 2
      have c₄ := mul_le_mul (PanD.R.bell_3 ((j:ℝ)/135-D.off i z v)) c₃ (by positivity) (by positivity)
      have c₅ := mul_le_mul PanD.R.uf_le c₄ (by positivity) (by norm_num)
      refine (mul_le_mul_of_nonneg_left c₅ (by norm_num : (0:ℝ) ≤ 1/135)).trans (le_of_eq (by ring))
    · rw [←mul_sum]
      have := PanD.R.exp_sum Win (D.off i z v) (P0:=144) (P1:=24) (P2:=1) (by norm_num) (by norm_num) (by norm_num)
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  rw [e₂]
  have h₆ := (abs_le.mp h₄).1
  have h₇ := (abs_le.mp h₅).2
  constructor
  · positivity
  · norm_num at h₂ h₆ ⊢; linarith

/-! ### One cell of the test -/
theorem rowsD_eq (g : Gd) (p : Pd) (G : ℕ) (Ss : List (List (List ℕ))) : Pan.rowsD g p G Ss = Pan.rowsG false g fun rows => Pan.prep g rows fun r =>
    Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift => Pan.fL false (Pan.combs Ts p.cuts) fun ps =>
      Pan.rowsAllD r g.nds Ts shift (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF G) p.cr p.cells ps ([]::Ss) 0 := by cases g; cases p; rfl
def d0 : Cr := ⟨0,0,0,0,false,0⟩
section
variable {g : Gd} {p : Pd} {shift : ℕ} {Ts ps Ds : List ℕ} {V : Fin (m+1) → List ℕ} {Ss : List (List (List ℕ))} {ke ko : ℕ} {L : List (ℕ × ℕ)}
/-- conclusions for cell `n` -/
def Cc (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (g : Gd) (p : Pd) (ps : List ℕ) (V : Fin (m+1) → List ℕ) (n : ℕ) : Prop := ∀ i : Fin (m+1), i.val = n →
  CellOk (FF D pt t i) (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) (p.cr.getD i.val d0).eN (p.cr.getD i.val d0).eS (p.cr.getD i.val d0).st g.nds g.sp
def Pp (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (z : ℝ) (n u : ℕ) : Prop := ∃ i : Fin (m+1), i.val = n ∧
  Pr (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (D.off i z) (fun v => (D.F v).input i z/5) u
theorem strip_abs (hD : D.Good) (k : ℕ) : |D.q*cos (node 24 k)| ≤ 1.15 := by
  rw [abs_mul,abs_of_nonneg (by linarith [hD.strip.1])]
  exact (mul_le_mul hD.strip.2 (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem step_ok (hD : D.Good) (hF : Fits D g p) (hT : TabOk (2^104::t)) (hV : Front D p shift Ts ps Ds V) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D)
    (hL : ∀ i ≤ m, PanD.Lists (Ss.getD (i+1) []) (Ss.getD (i+2) []) (Ss.getD i []) (([]::Ss).getD i []) (Rl t pt (D.c i)) (Ll t pt (D.c i)) (p1 (pt (D.c i))) (p2 (pt (D.c i))))
    (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Pan.Y1 = N0*PanD.zw t (2*i)) (j : ℕ) (hj : j < p.cr.length) :
    StepOk ⟨L,2^104,ke,ko,PanD.desc 0 20 (zt t),Pan.pcs (PanD.asc 0 20 (zt t)) 0 0 0 0,g.kc,g.sp,g.le,g.ri⟩ g.nds Ts shift (Cc D pt t g p ps V) (Pp D pt t (-1)) (Pp D pt t 1) (0+j)
      (p.cr.getD j d0) (p.cells.getD j []) (ps.getD j 0) (ps.getD (j+1) 0) (([]::Ss).getD j []) (([]::Ss).getD (j+1) []) (([]::Ss).getD (j+2) []) (([]::Ss).getD (j+3) []) := by
  intro k hh
  have hl : p.cr.length = m+1 := by rw [hF.cr.length_eq,List.length_finRange]
  set i : Fin (m+1) := ⟨j,by omega⟩ with hi
  have hij : i.val = j := rfl
  have hc := f2_fin hF.cr d0 i
  have hce : p.cells.getD j [] = D.cells i := by
    rw [hF.cells,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  rw [hij] at hc
  rw [hce,hc.1,hV.goV i] at hh
  have cm := hF.common
  obtain ⟨htl,htr⟩ := PanD.tab_rowF hT
  have hcv : D.c j = D.C i := c_val i
  have hso := PanD.sums_ok (t:=t) (pt:=pt) (c:=D.C i) (ke:=ke) htr htl (fun n h₁ h₂ => by
    obtain ⟨b₁,b₂⟩ := hp.win i h₁ h₂
    rw [p1_eq,p2_eq]
    exact ⟨(PanD.has_val (hP.first _ b₁ b₂)).1,(PanD.has_val (hP.second _ b₁ b₂)).1⟩) hk
  have hli := hL j (by omega)
  rw [hcv] at hli
  have sz := size_F hD hS hP hp hT i
  have key := PanD.rowD_ok (f:=g.kc.f) (c':=g.kc.c) (f₀:=f₀) (c₀:=c₀) (nds:=g.nds) (sp:=g.sp) hli hso (kok cm) (mv_ok hD hV) (by have := (hp.rng i).2; omega) sz.1 sz.2
    (fun n hn => by
      obtain ⟨b,_,hb⟩ := f2_left cm.nds n hn
      exact ⟨_,_,sp_ok hD hS hV i ((Wits.Gaussian.V14.Phase.Ellipse.Motion.nodes b).2.le.trans (by norm_num)) hb⟩)
    (fun n hn => by
      obtain ⟨b,_,hb⟩ := f2_left cm.sp n hn
      exact ⟨_,_,sp_ok hD hS hV i (strip_abs hD b) hb⟩)
    (sp_ok hD hS hV i (z:=-1) (by norm_num) cm.le) (sp_ok hD hS hV i (z:=1) (by norm_num) cm.ri) hh
  obtain ⟨h₁,u,w,h₂,h₃,h₄⟩ := key
  rw [zero_add]
  exact ⟨fun i' hi' => by rw [show i' = i from Fin.ext hi']; exact h₁,u,w,h₂,⟨i,rfl,h₃⟩,⟨i,rfl,h₄⟩⟩
end
end PanPlan
end
end

/- Source module: GC -/
@[expose] public section

/-! Lane D, glue C: the lists of the segments give the sums of a cell. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0)
open PanD (Rl Ll Prs DL Lists cut20)

theorem dropL_eq {α : Type} : ∀ (n : ℕ) (l : List α), Pan.dropL n l = l.drop n
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, _::l => dropL_eq n l
theorem segR_eq (rs : List ℕ) (rn rf ln lf : ℕ) {out asc : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : out.reverse = p::asc) :
    Pan.segR rs rn rf ln lf out = [[p1 p,p2 p],DL p1 ((rs.drop rn).zip asc),DL p2 ((rs.drop rn).zip asc),DL p1 ((rs.drop rf).zip (p::asc)),
      DL p2 ((rs.drop rf).zip (p::asc)),DL p1 ((rs.drop ln).zip out),DL p2 ((rs.drop ln).zip out),DL p1 ((rs.drop lf).zip out),DL p2 ((rs.drop lf).zip out)] := by
  unfold Pan.segR
  rw [PanD.revL_eq,List.append_nil,h]
  simp only [←PanD.dots_eq,←dropL_eq]
variable {r : ℕ → ℕ} {F : ℕ → ℕ × ℕ}
theorem zip_two {a b : ℕ} (ha : a ≤ 1361) (hb : 1361 ≤ a+b) {F' : ℕ → ℕ × ℕ} (hF : ∀ n < b, F' n = F (a+n)) :
    ((List.range 1361).map r).zip ((List.range a).map F)++(((List.range 1361).map r).drop a).zip ((List.range b).map F') = (List.range 1361).map fun l => (r l,F l) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_append,List.length_zip,List.length_map,List.length_range,List.length_drop]; omega
  · have hi : i < 1361 := by simpa using h₂
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp only [List.length_zip,List.length_map,List.length_range]; omega)]
      simp
    · have hl : (((List.range 1361).map r).zip ((List.range a).map F)).length = a := by simp only [List.length_zip,List.length_map,List.length_range]; omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_zip,List.getElem_drop,List.getElem_map,List.getElem_range,hl]
      rw [hF _ (by omega),show a+(i-a) = i by omega]
theorem zip_one {a : ℕ} (ha : 1361 ≤ a) : ((List.range 1361).map r).zip ((List.range a).map F) = (List.range 1361).map fun l => (r l,F l) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_zip,List.length_map,List.length_range]; omega
  · simp

variable {m : ℕ} {D : Desc m}
/-! ### Segments of the mesh -/
theorem K_succ (j : ℕ) (hj : j ≤ m) : D.K (j+1) = D.c j := by unfold Desc.K; rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
theorem K_last : D.K (m+2) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega),if_neg (by omega)]
theorem K_zero : D.K 0 = D.c 0-1361 := by unfold Desc.K; rw [if_pos rfl]
theorem Pos.Kstep (h : Pos D) {j : ℕ} (hj : j ≤ m+1) : D.K j+850 ≤ D.K (j+1) := by
  rcases Nat.lt_or_ge j (m+1) with h' | h'
  · rw [K_succ j (by omega)]
    cases j with
    | zero => rw [K_zero]; have := h.left; omega
    | succ j => rw [K_succ j (by omega)]; exact (h.gaps j (by omega)).1
  · rw [show j = m+1 by omega,K_last,K_succ m le_rfl]; omega
theorem Pos.Kmono (h : Pos D) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m+2) : D.K a ≤ D.K b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h' | h'
    · exact (ih (by omega) (by omega)).trans (by have := h.Kstep (j:=b) (by omega); omega)
    · rw [show a = b+1 by omega]
/-- segment of a mesh number -/
def J (D : Desc m) (k : ℕ) : ℕ := Nat.findGreatest (fun j => D.K j ≤ k) (m+1)
theorem J_eq (h : Pos D) {j k : ℕ} (hj : j ≤ m+1) (h₁ : D.K j ≤ k) (h₂ : k < D.K (j+1)) : J D k = j := by
  unfold J
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hj,fun _ => h₁,fun n hn hn' hc => by have := h.Kmono (show j+1 ≤ n by omega) (by omega); omega⟩
theorem J_spec {k : ℕ} (h₁ : D.K 0 ≤ k) (h₂ : k < D.K (m+2)) : J D k ≤ m+1 ∧ D.K (J D k) ≤ k ∧ k < D.K (J D k+1) := by
  have a : J D k ≤ m+1 := Nat.findGreatest_le _
  refine ⟨a,Nat.findGreatest_spec (P:=fun j => D.K j ≤ k) (Nat.zero_le _) h₁,?_⟩
  by_contra hc
  push_neg at hc
  rcases Nat.lt_or_ge (J D k) (m+1) with h' | h'
  · have : J D k+1 ≤ J D k := Nat.le_findGreatest (P:=fun j => D.K j ≤ k) (by omega) hc
    omega
  · rw [show J D k+1 = m+2 by omega] at hc; omega

/-- **the points of all segments** -/
theorem segs_ok (hp : Pos D) {rows : List ℕ} {Ss : List (List (List ℕ))} (h : ∀ j ≤ m+1, SegOk D rows j (Ss.getD j [])) :
    ∃ pt B, Pts D pt B ∧ ∀ j ≤ m+1, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)), Ss.getD j [] = Pan.segR (Pan.rowsM rows) rn rf ln lf out ∧
      out = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) ∧ out.reverse = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K j+n)) ∧
      (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
      (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf) := by
  have h' : ∀ j, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)) (b : ℕ → ℝ → ℝ), j ≤ m+1 → (OutOk D j out b ∧ Ss.getD j [] = Pan.segR (Pan.rowsM rows) rn rf ln lf out ∧
    (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
    (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf)) := fun j => by
    by_cases hj : j ≤ m+1
    · obtain ⟨rn,rf,ln,lf,out,b,hh⟩ := h j hj
      exact ⟨rn,rf,ln,lf,out,b,fun _ => hh⟩
    · exact ⟨0,0,0,0,[],fun _ _ => 0,fun hc => absurd hc hj⟩
  choose rn rf ln lf out b hh using h'
  set pt : ℕ → ℕ × ℕ := fun k => (out (J D k)).getD (D.K (J D k+1)-1-k) (0,0) with hpt
  refine ⟨pt,fun k => b (J D k) k,⟨?_,?_,?_,?_,?_⟩,fun j hj => ?_⟩
  · intro k h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    have o := (hh _ a₁).1
    have := o.first (D.K (J D k+1)-1-k) (by rw [o.len]; omega)
    rwa [show D.K (J D k+1)-1-(D.K (J D k+1)-1-k) = k by omega] at this
  · intro k h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    have o := (hh _ a₁).1
    have := o.second (D.K (J D k+1)-1-k) (by rw [o.len]; omega)
    rwa [show D.K (J D k+1)-1-(D.K (J D k+1)-1-k) = k by omega] at this
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.range k v hv a₂ a₃
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.close k v hv a₂ a₃
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.near k v hv a₂ a₃
  · obtain ⟨o,e,c₁,c₂,c₃,c₄⟩ := hh j hj
    have e₁ : out j = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) := by
      refine List.ext_getElem (by simp [o.len]) fun i h₁ h₂ => ?_
      have hi := h₁; rw [o.len] at hi
      rw [List.getElem_map,List.getElem_range]
      simp only [hpt]
      rw [J_eq hp hj (by omega : D.K j ≤ D.K (j+1)-1-i) (by omega),show D.K (j+1)-1-(D.K (j+1)-1-i) = i by omega,List.getD_eq_getElem _ _ h₁]
    refine ⟨_,_,_,_,_,e,e₁,?_,c₁,c₂,c₃,c₄⟩
    rw [e₁]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < D.K (j+1)-D.K j := by simpa using h₂
    simp only [List.getElem_reverse,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    congr 1; omega
theorem range_cons_map {α : Type} (f : ℕ → α) {n : ℕ} (hn : 0 < n) : (List.range n).map f = f 0::(List.range (n-1)).map fun k => f (k+1) := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]; rfl

theorem sub_shift {a b : ℕ} (h : a = b) (l : ℕ) : a-1-l = b-(l+1) := by omega
variable {pt : ℕ → ℕ × ℕ} {t : List ℕ}
/-- **the nine lists around a cell** -/
theorem lists_ok (hp : Pos D) (hl : 1361 ≤ t.length) {Ss : List (List (List ℕ))} (hS : Ss.length = m+2)
    (h : ∀ j ≤ m+1, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)), Ss.getD j [] = Pan.segR (Pan.rowsM (2^104::t)) rn rf ln lf out ∧
      out = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) ∧ out.reverse = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K j+n)) ∧
      (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
      (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf)) (i : ℕ) (hi : i ≤ m) :
    Lists (Ss.getD (i+1) []) (Ss.getD (i+2) []) (Ss.getD i []) (([]::Ss).getD i []) (Rl t pt (D.c i)) (Ll t pt (D.c i)) (p1 (pt (D.c i))) (p2 (pt (D.c i))) := by
  have hrs : Pan.rowsM (2^104::t) = (List.range 1361).map fun l => cut20 (t.getD l 0) := by
    rw [PanD.rowsM_eq,PanD.take_map hl,List.map_map]; rfl
  rw [hrs] at h
  have hc := hp.left
  have hci := hp.mono (Nat.zero_le i) hi
  -- right side
  have right : ∃ R0 : List (List ℕ), Ss.getD (i+1) [] = R0 ∧ Pan.nthD [] R0 0 = [p1 (pt (D.c i)),p2 (pt (D.c i))] ∧
      Pan.addZ (Pan.nthD [] R0 1) (Pan.nthD [] (Ss.getD (i+2) []) 3) = DL p1 (Rl t pt (D.c i)) ∧
      Pan.addZ (Pan.nthD [] R0 2) (Pan.nthD [] (Ss.getD (i+2) []) 4) = DL p2 (Rl t pt (D.c i)) := by
    obtain ⟨rn,rf,ln,lf,out,e,-,e₂,c₁,-,-,-⟩ := h (i+1) (by omega)
    have k₁ : D.K (i+1) = D.c i := K_succ i hi
    have st := hp.Kstep (j:=i+1) (by omega)
    rw [if_neg (by omega)] at c₁; subst c₁
    rw [range_cons_map _ (by omega)] at e₂
    rw [segR_eq _ _ _ _ _ e₂] at e
    refine ⟨_,e,by rw [add_zero,k₁]; rfl,?_⟩
    rcases Nat.lt_or_ge i m with him | him
    · obtain ⟨rn',rf',ln',lf',out',e',-,e₂',-,c₂,-,-⟩ := h (i+2) (by omega)
      have k₂ : D.K (i+2) = D.c (i+1) := K_succ (i+1) (by omega)
      have st' := hp.Kstep (j:=i+2) (by omega)
      have gp := hp.gaps i him
      rw [if_neg (by omega),show i+2-1 = i+1 by omega,show i+2-2 = i by omega] at c₂
      have e₃ := e₂'
      rw [range_cons_map _ (by omega)] at e₃
      rw [segR_eq _ _ _ _ _ e₃,←e₃,e₂'] at e'
      rw [e']
      have z := zip_two (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c i+(l+1))) (a:=rf') (b:=D.K (i+2+1)-D.K (i+2)) (F':=fun n => pt (D.K (i+2)+n)) (by omega) (by omega)
        (fun n _ => congrArg pt (by omega : D.K (i+2)+n = D.c i+(rf'+n+1)))
      have z₁ : (List.range (D.K (i+1+1)-D.K (i+1)-1)).map (fun k => pt (D.K (i+1)+(k+1))) = (List.range rf').map fun l => pt (D.c i+(l+1)) := by
        rw [k₁,show D.K (i+1+1)-D.c i-1 = rf' by rw [show i+1+1 = i+2 from rfl]; omega]
      constructor
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
    · have him : i = m := by omega
      subst him
      have e₀ : Ss.getD (i+2) [] = [] := by rw [List.getD_eq_default]; omega
      rw [e₀]
      have z := zip_one (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c i+(l+1))) (a:=D.K (i+1+1)-D.K (i+1)-1) (by rw [show i+1+1 = i+2 from rfl,K_last,k₁]; omega)
      constructor
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [k₁] at z ⊢; exact z
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [k₁] at z ⊢; exact z
  have left : Pan.addZ (Pan.nthD [] (Ss.getD i []) 5) (Pan.nthD [] (([]::Ss).getD i []) 7) = DL p1 (Ll t pt (D.c i)) ∧
      Pan.addZ (Pan.nthD [] (Ss.getD i []) 6) (Pan.nthD [] (([]::Ss).getD i []) 8) = DL p2 (Ll t pt (D.c i)) := by
    obtain ⟨rn,rf,ln,lf,out,e,e₁,e₂,-,-,c₃,-⟩ := h i (by omega)
    have k₁ : D.K (i+1) = D.c i := K_succ i hi
    have st := hp.Kstep (j:=i) (by omega)
    rw [if_pos hi] at c₃; subst c₃
    rw [range_cons_map _ (by omega)] at e₂
    rw [segR_eq _ _ _ _ _ e₂,e₁] at e
    rw [e]
    cases i with
    | zero =>
      have z := zip_one (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c 0-(l+1))) (a:=D.K (0+1)-D.K 0) (by rw [k₁,K_zero]; omega)
      have w : (fun n => pt (D.K (0+1)-1-n)) = fun l => pt (D.c 0-(l+1)) := funext fun l => congrArg pt (sub_shift k₁ l)
      constructor
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [w]; exact z
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [w]; exact z
    | succ i =>
      rw [List.getD_cons_succ]
      obtain ⟨rn',rf',ln',lf',out',e',e₁',e₂',-,-,-,c₄⟩ := h i (by omega)
      have k₂ : D.K (i+1) = D.c i := K_succ i (by omega)
      have st' := hp.Kstep (j:=i) (by omega)
      have gp := hp.gaps i (by omega)
      rw [if_pos hi] at c₄
      rw [range_cons_map _ (by omega)] at e₂'
      rw [segR_eq _ _ _ _ _ e₂',e₁'] at e'
      rw [e']
      have z := zip_two (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c (i+1)-(l+1))) (a:=lf') (b:=D.K (i+1)-D.K i) (F':=fun n => pt (D.K (i+1)-1-n)) (by omega) (by omega)
        (fun n _ => congrArg pt (by omega : D.K (i+1)-1-n = D.c (i+1)-(lf'+n+1)))
      have z₁ : (List.range (D.K (i+1+1)-D.K (i+1))).map (fun n => pt (D.K (i+1+1)-1-n)) = (List.range lf').map fun l => pt (D.c (i+1)-(l+1)) := by
        rw [k₁,k₂,show D.c (i+1)-D.c i = lf' by omega]
        refine List.map_congr_left fun n _ => ?_
        congr 1; omega
      constructor
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
  obtain ⟨R0,eR,h₀,h₁,h₂⟩ := right
  rw [eR]
  exact ⟨by rw [h₀]; rfl,by rw [h₀]; rfl,h₁,h₂,left.1,left.2⟩
end PanPlan
end
end

/- Source module: GE -/
@[expose] public section

/-! Lane D, the layer of the rows. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0 Nd Gd Pd Cr Rs SC)
open PanD (yc no be be2 Th Rl Ll zt TabOk RowF PN Sp Mv Fo Pr CellOk StepOk KOk)
open PanD.R (Win uf φF φP Nr Rw)
open Wits.Gaussian.V14.Interpolation (node)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos cutVel blend exactDot)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rowPart lossFactor)
open Wits.Gaussian.V13.Flow (gauss)
variable {m : ℕ} {D : Desc m}

/-! ### The free cut -/
theorem eval_zero (x : ℝ) : ∀ (l : List ℤ) (k : ℕ), (∀ c ∈ l, c = 0) → Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate k l = 0
  | [], _, _ => rfl
  | a::l, k, h => by
    show Wits.Gaussian.V14.Outer.cheb k x*Wits.Gaussian.V14.Outer.ordinate a+Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate (k+1) l = 0
    rw [eval_zero x l (k+1) fun c hc => h c (List.mem_cons_of_mem _ hc),h a List.mem_cons_self]
    unfold Wits.Gaussian.V14.Outer.ordinate; norm_num
theorem dot_zero (F : ℕ → ℝ) : ∀ (l : List ℤ) (k : ℕ), (∀ c ∈ l, c = 0) → exactDot F k l = 0
  | [], _, _ => rfl
  | a::l, k, h => by
    show F k*Wits.Gaussian.V14.Outer.ordinate a+exactDot F (k+1) l = 0
    rw [dot_zero F l (k+1) fun c hc => h c (List.mem_cons_of_mem _ hc),h a List.mem_cons_self]
    unfold Wits.Gaussian.V14.Outer.ordinate; norm_num
theorem sc_eq (c : ℤ) : Wits.Gaussian.V14.Outer.ordinate c = (c:ℝ)/SC := rfl
theorem pos_straight {c₀ c₁ : ℤ} {l : List ℤ} (h : ∀ c ∈ l, c = 0) (x : ℝ) : cutPos x (c₀::c₁::l) = (c₀:ℝ)/SC+(c₁:ℝ)/SC*x := by
  show 1*Wits.Gaussian.V14.Outer.ordinate c₀+(x*Wits.Gaussian.V14.Outer.ordinate c₁+Wits.Gaussian.V14.Outer.evaluate x Wits.Gaussian.V14.Outer.ordinate 2 l) = _
  rw [eval_zero x l 2 h,sc_eq,sc_eq]; ring
theorem vel_straight {c₀ c₁ : ℤ} {l : List ℤ} (h : ∀ c ∈ l, c = 0) (x d : ℝ) : cutVel x d (c₀::c₁::l) = d*((c₁:ℝ)/SC) := by
  show 0*Wits.Gaussian.V14.Outer.ordinate c₀+(d*Wits.Gaussian.V14.Outer.ordinate c₁+exactDot (Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence.tangent x d) 2 l) = _
  rw [dot_zero _ l 2 h,sc_eq,sc_eq]; ring
/-- the weight of the free cut changes along the panel -/
theorem varies {a b w : ℝ} (ha : 0.1 ≤ a) (hb : a+0.001 ≤ b) (hb' : b ≤ 11) (hw : 0.1 ≤ w) :
    1/2^40 ≤ |exp (-((b/5)^2/2))*w-exp (-((a/5)^2/2))*w| := by
  have h₁ : 4e-6 ≤ (b/5)^2/2-(a/5)^2/2 := by nlinarith
  have h₂ : (b/5)^2/2 ≤ 3 := by nlinarith
  have h₃ : exp (-((a/5)^2/2)) = exp (-((b/5)^2/2))*exp ((b/5)^2/2-(a/5)^2/2) := by rw [←exp_add]; congr 1; ring
  have h₄ := add_one_le_exp ((b/5)^2/2-(a/5)^2/2)
  have h₅ : 1/27 ≤ exp (-((b/5)^2/2)) := by
    refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg h₂))
    have e : exp (-3) = (exp 1)⁻¹^3 := by rw [←exp_neg,←exp_nat_mul]; norm_num
    rw [e]
    have : (1:ℝ)/3 ≤ (exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (exp_pos _) (exp_one_lt_d9.le.trans (by norm_num))
    exact (by norm_num : (1:ℝ)/27 = (1/3)^3).trans_le (pow_le_pow_left₀ (by norm_num) this 3)
  rw [h₃,abs_sub_comm,show ∀ E F : ℝ, E*F*w-E*w = E*((F-1)*w) by intros; ring]
  refine le_trans ?_ (le_abs_self _)
  have h₆ := mul_le_mul h₅ (mul_le_mul (show (4e-6:ℝ) ≤ exp ((b/5)^2/2-(a/5)^2/2)-1 by linarith) hw (by norm_num) (by linarith)) (by norm_num) (exp_pos _).le
  exact le_trans (by norm_num) h₆

/-- `RowsOk` with the 25 strip points only: in `RowsOk` the binder `k ≤ 24` of the strip runs over the REAL numbers (`node n (x : ℝ)`), which
no test at 25 points can give -/
structure RowsN {m : ℕ} (D : Desc m) : Prop where
  nodes : ∀ v, |v| ≤ 1 → ∀ i j, |(D.F v).pointG (D.F v).grid i (ruleNode j)| ≤ D.eN i+D.δ
  strip : ∀ v, |v| ≤ 1 → ∀ i, D.track i → ∀ k : ℕ, k ≤ 24 → |(D.F v).pointG (D.F v).grid i (D.q*cos (node 24 k))| ≤ D.eS+D.δ
  jump : ∀ v, |v| ≤ 1 → ∀ i, i ≠ D.k → |(D.F v).jump (D.F v).grid i| ≤ D.eJ i+2*D.δ
  free : ∀ v, |v| ≤ 1 → |(D.F v).edgeTerm false (D.F v).grid D.k-val D.G v| ≤ D.eF+D.δ/3
/-- **Layer 5** for a panel with a straight free cut -/
def RowLayerN : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (rows : List ℕ) (Ss : List (List (List ℕ))) (shift : ℕ) (Ts ps Ds : List ℕ)
  (V : Fin (m+1) → List ℕ), D.StraightCut → D.Good → Fits D g p → TableOk rows → (∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows) →
  Front D p shift Ts ps Ds V → Sizes D → Ss.length = m+2 → (∀ j ≤ m+1, SegOk D rows j (Ss.getD j [])) →
  Pan.rowsD g p D.G Ss = true → RowsN D
set_option maxHeartbeats 2000000 in
theorem row_layerN : RowLayerN := by
  intro m D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hseg hh
  obtain ⟨t,rfl⟩ := PanD.rows_head (g:=g) hG
  have hT : TabOk (2^104::t) := hR
  obtain ⟨htl,htr⟩ := PanD.tab_rowF hT
  have hp : Pos D := ⟨hF.left,hF.right,hF.gaps⟩
  obtain ⟨pt,B,hP,hsg⟩ := segs_ok hp hseg
  have hL := lists_ok hp htl hl hsg
  rw [rowsD_eq,hG] at hh
  obtain ⟨L,ke,ko,hpr,hk⟩ := PanD.prep_ok (g:=g) htr htl (fun r => Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift => Pan.fL false (Pan.combs Ts p.cuts) fun ps =>
      Pan.rowsAllD r g.nds Ts shift (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF D.G) p.cr p.cells ps ([]::Ss) 0)
  rw [hpr,hV.goT,hV.goS,hV.goP] at hh
  have hcl : p.cr.length = m+1 := by rw [hF.cr.length_eq,List.length_finRange]
  have n1 : |(-1:ℝ)| ≤ 1 := by norm_num
  have p1' : |(1:ℝ)| ≤ 1 := by norm_num
  have wide : ∀ {z : ℝ}, |z| ≤ 1 → |z| ≤ 1.15 := fun h => h.trans (by norm_num)
  have size : ∀ {i : Fin (m+1)} {z : ℝ} {u : ℕ}, |z| ≤ 1 → Near' D i z u → ∀ v : ℝ, |v| ≤ 1 → -1 ≤ PanD.val u v ∧ PanD.val u v ≤ 241 := fun {i z u} hz h v hv => by
    have a := cost_size hD hS hP hp hT hv i hz
    have b := abs_le.mp (h.2 v hv)
    have k := (kap hD).2
    constructor <;> norm_num at b k ⊢ <;> linarith
  obtain ⟨hC,-,hJ⟩ := PanD.rowsAllD_ok (C:=Cc D pt t g p ps V) (P:=Pp D pt t (-1)) (Q:=Pp D pt t 1) (fun n u hu => by
      obtain ⟨i,-,h⟩ := hu
      have nr := pr_concl hD hS hP hp hT i (wide p1') h
      have := size p1' nr 0 (by norm_num)
      exact PanD.price_ne nr.1 (by rw [abs_lt]; constructor <;> norm_num <;> linarith)) d0 p.cr p.cells ps ([]::Ss) 0 0
    (fun j hj => step_ok hD hF hT hV hS hP hp hL hk j hj) hh
  have cell : ∀ i : Fin (m+1), CellOk (FF D pt t i) (PP D pt t i) (fun v => (D.F v).shift) (D.C i) (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) (p.cr.getD i.val d0).eN
      (p.cr.getD i.val d0).eS (p.cr.getD i.val d0).st g.nds g.sp := fun i => hC i.val (by rw [hcl]; exact i.isLt) i (zero_add _).symm
  have hcr := fun i => f2_fin hF.cr d0 i
  have cm := hF.common
  -- the two prices at a cut
  have cut : ∀ i : Fin m, ∃ a b, Near' D i.castSucc 1 a ∧ Near' D i.succ (-1) b ∧
      PanD.jt (Pan.freeG p.x Ts p.free (Pan.nthL ps p.fi) p.kr p.eF D.G) (p.cr.getD (i.val+1) d0).eJ (Nat.sub (Nat.add a N0) b) = true := fun i => by
    obtain ⟨a,b,⟨i₁,e₁,h₁⟩,⟨i₂,e₂,h₂⟩,h₃⟩ := hJ i.val (by rw [hcl]; omega)
    rw [show i₁ = i.castSucc from Fin.ext (by rw [e₁]; simp)] at h₁
    rw [show i₂ = i.succ from Fin.ext (by rw [e₂]; simp)] at h₂
    exact ⟨a,b,pr_concl hD hS hP hp hT _ (wide p1') h₁,pr_concl hD hS hP hp hT _ (wide n1) h₂,h₃⟩
  refine ⟨fun v hv i j => ?_,fun v hv i hi k hk => ?_,fun v hv i hi => ?_,fun v hv => ?_⟩
  · obtain ⟨n,hn,hb⟩ := f2_right cm.nds j (List.mem_finRange j)
    have hz : |ruleNode j| ≤ 1.15 := wide (Wits.Gaussian.V14.Phase.Ellipse.Motion.nodes j).2.le
    exact fo_concl hD hS hP hp hT i hz ((cell i).nds n hn _ _ (sp_ok hD hS hV i hz hb)) (hcr i).2.1 hv
  · obtain ⟨n,hn,hb⟩ := f2_right cm.sp k (List.mem_range.mpr (by omega))
    have hz := strip_abs hD k
    have tr := (hcr i).2.2.1 hi
    exact fo_concl hD hS hP hp hT i hz ((cell i).sp tr.1 n hn _ _ (sp_ok hD hS hV i hz hb)) tr.2 hv
  · obtain ⟨a,b,ha,hb,h⟩ := cut i
    have e := (hcr i.succ).2.2.2 i rfl
    rw [Fin.val_succ] at e
    have he : ¬ (p.cr.getD (i.val+1) d0).eJ = 0 := fun hc => hi (e.2.mp hc)
    unfold PanD.jt at h
    rw [Pan.gd_eq,if_neg (by intro hc; exact he (Nat.eq_of_beq_eq_true hc))] at h
    have s₁ := size p1' ha v hv
    have s₂ := size n1 hb v hv
    have j := PanD.jump_norm ha.1 hb.1 hv (by rw [abs_le]; constructor <;> norm_num <;> linarith) h
    have q₁ := ha.2 v hv
    have q₂ := hb.2 v hv
    have k := (kap hD).1
    unfold Family.jump Desc.δ
    rw [abs_le] at j q₁ q₂ ⊢
    have := e.1
    constructor <;> norm_num at q₁ q₂ ⊢ <;> linarith
  · obtain ⟨a,b,ha,hb,h⟩ := cut D.k
    have e := (hcr D.k.succ).2.2.2 D.k rfl
    rw [Fin.val_succ] at e
    have he : (p.cr.getD (D.k.val+1) d0).eJ = 0 := e.2.mpr rfl
    unfold PanD.jt at h
    rw [Pan.gd_eq,if_pos (by rw [he]; rfl)] at h
    obtain ⟨c₀,c₁,l,hc,hl0,b₀,b₁,b₂,hh',hx⟩ := hst
    rw [hF.free,hc,PanD.nthL_getD,hF.fi] at h
    have SCr : ((SC:ℕ):ℝ) = 8e20 := by unfold Pan.SC; norm_num
    have SCp : (0:ℝ) < SC := by rw [SCr]; norm_num
    have w₁ : 0.1 ≤ (c₁:ℝ)/SC := by
      have : ((SC:ℤ):ℝ) ≤ ((10*c₁:ℤ):ℝ) := by exact_mod_cast b₁
      push_cast at this
      rw [le_div_iff₀ SCp]; linarith
    have w₂ : (c₁:ℝ)/SC ≤ 2 := by
      have : ((c₁:ℤ):ℝ) ≤ ((2*SC:ℤ):ℝ) := by exact_mod_cast b₂
      push_cast at this
      rw [div_le_iff₀ SCp]; linarith
    have w₀ : |(c₀:ℝ)/SC| ≤ 8 := by
      have : ((|c₀|:ℤ):ℝ) ≤ ((8*SC:ℤ):ℝ) := by exact_mod_cast b₀
      push_cast at this
      rw [abs_div,abs_of_pos SCp,div_le_iff₀ SCp]; linarith
    set w := (c₁:ℝ)/SC with hw
    set ξ : ℝ → ℝ := fun v => cutPos (D.X v) (D.cuts D.k.castSucc.succ) with hξ
    have eξ : ∀ v, ξ v = (c₀:ℝ)/SC+w*D.X v := fun v => by rw [hξ]; (try dsimp only); rw [hc,pos_straight hl0]
    have bξ : ∀ v, |v| ≤ 1 → |ξ v| ≤ 11 := fun v hv => by
      rw [eξ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w)]
      have := mul_le_mul w₂ (hD.range v hv) (abs_nonneg _) (by norm_num)
      norm_num at this ⊢; linarith
    have hP' := hV.cut.2 D.k.castSucc.succ
    rw [show D.k.castSucc.succ.val = D.k.val+1 by simp] at hP'
    have sq : 0 < √(2*π) := by positivity
    have ku : uf = 1/√(2*π) := rfl
    have ek : D.rate/5/√(2*π) = D.rate/5*uf := by rw [ku]; ring
    have kr := hF.kr
    rw [ek] at kr
    have sp := hD.speed
    have up := PanD.R.uf_pos
    have ul := PanD.R.uf_le
    have hκ : 0 ≤ D.rate/5*uf ∧ D.rate/5*uf ≤ 1 := by
      refine ⟨mul_nonneg (by linarith) up.le,?_⟩
      have := mul_le_mul (show D.rate/5 ≤ 1.25 by linarith) ul up.le (by norm_num)
      exact this.trans (by norm_num)
    have key := PanD.freeG_ok (κ:=D.rate/5*uf) hl0 (by exact_mod_cast b₀) (abs_le.mpr ⟨by
        have : (0:ℤ) ≤ SC := by positivity
        linarith,b₂⟩) hP' bξ kr hκ ha.1 hb.1
      (fun v hv => by
        have s₁ := size p1' ha v hv
        have s₂ := size n1 hb v hv
        rw [abs_le]; constructor <;> norm_num <;> linarith)
      (by
        have e₀ : ξ 0 = (c₀:ℝ)/SC+w*D.x₀ := by rw [eξ]; unfold Desc.X; ring
        have e₁ : ξ 1 = ξ 0+w*D.h := by rw [eξ,eξ]; unfold Desc.X; ring
        have q := mul_le_mul w₁ hh' (by norm_num) (by linarith)
        have v₀ : 0.1 ≤ ξ 0 := by rw [e₀]; exact hx
        have v₁ : ξ 0+0.001 ≤ ξ 1 := by rw [e₁]; norm_num at q ⊢; linarith
        exact varies v₀ v₁ ((abs_le.mp (bξ 1 p1')).2) w₁)
      hF.G.1 hF.G.2 h hv
    change |D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*(PanD.val a v-PanD.val b v))-val D.G v| ≤ _ at key
    have q₁ := ha.2 v hv
    have q₂ := hb.2 v hv
    have hE : exp (-((ξ v/5)^2/2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hE' := exp_pos (-((ξ v/5)^2/2))
    have ed : (D.F v).edgeTerm false (D.F v).grid D.k = D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*((D.F v).jump (D.F v).grid D.k)) := by
      have ph : (D.F v).phase = D.X v := hD.phase _
      have ra : (D.F v).rate = D.rate := hD.rate _
      have cu : (D.F v).cuts = D.cuts := hD.cuts _
      unfold Family.edgeTerm Family.cutWeight Family.cutSpeed
      rw [if_neg (by simp),ph,ra,cu]
      have e₁ : cutVel (D.X v) D.rate (D.cuts D.k.castSucc.succ) = D.rate*w := by rw [hc,vel_straight hl0]
      have e₂ : cutPos (D.X v) (D.cuts D.k.castSucc.succ) = ξ v := rfl
      rw [e₁,e₂]
      have e₃ : Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.normal (ξ v/5) = uf*exp (-((ξ v/5)^2/2)) := by
        show uf*exp (-(ξ v/5)*(ξ v/5)/2) = _
        congr 2; ring
      rw [e₃]; ring
    rw [ed]
    -- the weight times the velocity is at most 1.25*0.4*... ; the sharp value comes from the family
    obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv)
    have vv : |D.rate*w| ≤ 1.34 := by
      have := (hok D.k.castSucc).facts.v₁
      have ph : (D.fam (D.X v)).phase = D.X v := hD.phase _
      have ra : (D.fam (D.X v)).rate = D.rate := hD.rate _
      have cu : (D.fam (D.X v)).cuts = D.cuts := hD.cuts _
      rw [ph,ra,cu,hc,vel_straight hl0] at this
      exact this
    have cc : |D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w)| ≤ 0.1072 := by
      rw [show D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w) = (uf*exp (-((ξ v/5)^2/2)))/5*(D.rate*w) by ring,abs_mul,abs_of_nonneg (by positivity)]
      have := mul_le_mul ul hE hE'.le (by norm_num)
      refine (mul_le_mul (show uf*exp (-((ξ v/5)^2/2))/5 ≤ 0.08 by linarith) vv (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have k := (kap hD).1
    have q : |(D.F v).jump (D.F v).grid D.k-(PanD.val a v-PanD.val b v)| ≤ 2*(9.4e-14+2e4*D.κ) := by
      unfold Family.jump
      rw [abs_le] at q₁ q₂ ⊢
      constructor <;> linarith
    rw [show D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*((D.F v).jump (D.F v).grid D.k))-val D.G v = D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w)*((D.F v).jump (D.F v).grid D.k-(PanD.val a v-PanD.val b v))
      +(D.rate/5*uf*(exp (-((ξ v/5)^2/2))*w*(PanD.val a v-PanD.val b v))-val D.G v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have f := mul_le_mul cc q (abs_nonneg _) (by norm_num)
    have g₁ := hF.eF
    unfold Desc.δ
    norm_num at f key ⊢; linarith
end PanPlan
end
end

/- Source module: GF -/
@[expose] public section

/-! Lane D: the final statements. -/
namespace PanPlan
theorem row_layer : RowLayer := fun D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hs hh =>
  have h := row_layerN D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hs hh
  ⟨h.nodes,h.strip,h.jump,h.free⟩
theorem force_layer_ok : ForceLayer := force_layer
end PanPlan
end
