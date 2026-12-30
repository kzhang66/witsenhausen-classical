/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.CanonicalPoints
public import Wits.GainGaps
public import Wits.RemoteLog
public import Wits.RemoteTheorem
import WitsBenchmark.V14Names
public import WitsBenchmark.ENL
public import WitsBenchmark.EQo
public import WitsBenchmark.V14BridgeQuadCode
public import WitsBenchmark.V14PhaseNodeCap_T



public import WitsBenchmark.CP48Prior_T

public import WitsBenchmark.EQc_M





/- Source module: EZa -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 23: the certificate inputs read back from the reference data. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
def rawZ (a : ℤ) : ℤ := decode64 (word64 a)
theorem rounded_eq (a : ℤ) : rounded64 a = (rawZ a:ℝ)/2^430 := by unfold rounded64 val430 rawZ d430; norm_num
def zP (z : ℤ) : P2 := ⟨z.toNat,(-z).toNat⟩
theorem zP_v (z : ℤ) : (zP z).v = z := by
  have : (z.toNat:ℤ)-(-z).toNat = z := by omega
  unfold zP P2.v; exact_mod_cast this
def posN (a : ℤ) (c : ℕ) (d : P2) : ℕ :=
  nearN (psc (125*S) (zP (rawZ a))) (psc (2^430) (pad2 ⟨S*Pn c,S*7125⟩ (psc 125 d))) (125*2^430)
theorem posN_ok {a : ℤ} {c : ℕ} {d : P2} (h : posN a c d = 0) : |rounded64 a-yN (Pn c)-d.v/S| ≤ 1/S := by
  have := nearN_ok h
  rw [psc_v,psc_v,pad2_v,psc_v,zP_v] at this
  have v₁ : (⟨S*Pn c,S*7125⟩:P2).v = S*((Pn c:ℝ)-7125) := by unfold P2.v; push_cast; ring
  rw [v₁] at this
  have hS := S_pos
  rw [rounded_eq]; unfold yN
  have hp : (0:ℝ) < 125*S*2^430 := by positivity
  rw [show (rawZ a:ℝ)/2^430-((Pn c:ℝ)-7125)/125-d.v/S = (((125*S:ℕ):ℝ)*rawZ a-((2^430:ℕ):ℝ)*(S*((Pn c:ℝ)-7125)+((125:ℕ):ℝ)*d.v))/(125*S*2^430) by push_cast; field_simp; (try ring),abs_div,abs_of_pos hp,div_le_div_iff₀ hp hS]
  refine (mul_le_mul_of_nonneg_right this hS.le).trans (le_of_eq ?_)
  push_cast; ring
def atField (l : List Fields7) (j : Fin 48) := (l[j.val]?.map Fields7.u).getD 0
theorem srcU (i : Fin 13) (j : Fin 48) : sourceU i (ruleNode j) = atField (boardPanel7 3 i) j := by
  rw [show atField (boardPanel7 3 i) j = nodeS7 3 i j by fin_cases j <;> rfl]
  rw [← nodeS_eq,anchor3,nodeSignal,nodePoint,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)]; rfl
theorem edgU (i : Fin 13) (t : ℤ) : sourceU i t = edgeU7 3 i t := by
  have hh := edgeU_eq 3 i t
  rw [anchor3,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)] at hh
  exact hh
def chkP (l : List Fields7) (i : ℕ) : ℕ := runN (fun j => posN ((l[j]?.map Fields7.u).getD 0) i (dP2 i j)) 48
theorem chkP_all (i : Fin 13) : chkP (boardPanel7 3 i) i = 0 := by
  fin_cases i
  · change chkP (boardPanel7 3 0) 0 = 0
    rw [← checked3_000.1]
    decide +kernel
  · change chkP (boardPanel7 3 1) 1 = 0
    rw [← checked3_001.1]
    decide +kernel
  · change chkP (boardPanel7 3 2) 2 = 0
    rw [← checked3_002.1]
    decide +kernel
  · change chkP (boardPanel7 3 3) 3 = 0
    rw [← checked3_003.1]
    decide +kernel
  · change chkP (boardPanel7 3 4) 4 = 0
    rw [← checked3_004.1]
    decide +kernel
  · change chkP (boardPanel7 3 5) 5 = 0
    rw [← checked3_005.1]
    decide +kernel
  · change chkP (boardPanel7 3 6) 6 = 0
    rw [← checked3_006.1]
    decide +kernel
  · change chkP (boardPanel7 3 7) 7 = 0
    rw [← checked3_007.1]
    decide +kernel
  · change chkP (boardPanel7 3 8) 8 = 0
    rw [← checked3_008.1]
    decide +kernel
  · change chkP (boardPanel7 3 9) 9 = 0
    rw [← checked3_009.1]
    decide +kernel
  · change chkP (boardPanel7 3 10) 10 = 0
    rw [← checked3_010.1]
    decide +kernel
  · change chkP (boardPanel7 3 11) 11 = 0
    rw [← checked3_011.1]
    decide +kernel
  · change chkP (boardPanel7 3 12) 12 = 0
    rw [← checked3_012.1]
    decide +kernel
theorem u_ok (i : Fin 13) (j : Fin 48) : |rounded64 (sourceU i (ruleNode j))-Cr i-dr i j| ≤ 1/S := by
  rw [srcU]; exact posN_ok (runN_zero (chkP_all i) j j.2)
theorem eL_chk : ∀ i : Fin 13, posN (edgeU7 3 i (-1)) i (eLt i) = 0 := by decide +kernel
theorem eR_chk : ∀ i : Fin 13, posN (edgeU7 3 i 1) i (eRt i) = 0 := by decide +kernel
theorem eL_ok (i : Fin 13) : |rounded64 (sourceU i (-1))-Cr i-eLr i| ≤ 1/S := by
  have := edgU i (-1); rw [Int.cast_neg,Int.cast_one] at this; rw [this]; exact posN_ok (eL_chk i)
theorem eR_ok (i : Fin 13) : |rounded64 (sourceU i 1)-Cr i-eRr i| ≤ 1/S := by
  have := edgU i 1; rw [Int.cast_one] at this; rw [this]; exact posN_ok (eR_chk i)
def masN (a : ℤ) (c j : ℕ) : ℕ := bnd (Nat.mul (Mn c) (mu (48*c+j))) fun p => bnd (rawZ a).toNat fun r =>
  nearN ⟨Nat.mul (Nat.mul r (2^230)) 1000000,0⟩ ⟨Nat.mul (Nat.mul p (2^430)) 1000000,0⟩ (Nat.mul p (2^430))+(Nat.sub 1 (mu (48*c+j))+(Nat.sub 1 (Mn c)))+(-(rawZ a)).toNat
theorem mas_chk : ∀ i : Fin 13, runN (fun j => masN (lineMass ((phaseRows7 i).getD j [])) i j) 48 = 0 := by decide +kernel
theorem m_ok (i : Fin 13) (j : Fin 48) : 0 < μr i j ∧ 0 < Mr i ∧ |rounded64 (weight430 pinned i j)-Mr i*μr i j| ≤ Mr i*μr i j/10^6 := by
  have h := runN_zero (mas_chk i) j j.2
  have e : rounded64 (weight430 pinned i j) = (rawZ (lineMass (phaseLine i j)):ℝ)/2^430 := by
    simp only [rounded64,val430,panelM,rawZ,d430]; norm_num
  rw [e]
  change masN (lineMass (phaseLine i j)) i j = 0 at h
  unfold masN at h; rw [bnd_eq,bnd_eq] at h
  generalize rawZ (lineMass (phaseLine i j)) = z at h ⊢
  have h₁ := nearN_ok (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero h).1).1
  have h₂ : 1 ≤ mu (48*i+j) := by simp only [Nat.sub_eq] at h; omega
  have h₃ : 1 ≤ Mn i := by simp only [Nat.sub_eq] at h; omega
  have h₄ : (z.toNat:ℤ) = z := by simp only [Nat.sub_eq] at h; omega
  have h₄ : (z.toNat:ℝ) = z := by exact_mod_cast h₄
  have g₂ : (0:ℝ) < mu (48*i+j) := by exact_mod_cast h₂
  have g₃ : (0:ℝ) < Mn i := by exact_mod_cast h₃
  refine ⟨by unfold μr; positivity,by unfold Mr; positivity,?_⟩
  unfold P2.v at h₁; push_cast [Nat.mul_eq] at h₁; rw [h₄] at h₁
  unfold Mr μr
  have hp : (0:ℝ) < 2^430*2^230*1000000 := by positivity
  rw [show (z:ℝ)/2^430-(Mn i:ℝ)/2^160*((mu (48*i+j):ℝ)/2^70) = ((z*2^230*1000000-0)-(Mn i*mu (48*i+j)*2^430*1000000-0))/(2^430*2^230*1000000) by field_simp; (try ring),abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (le_of_eq ?_).trans (h₁.trans (le_of_eq ?_))
  · norm_num
  · norm_num; ring
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EZ -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 23: the certificate inputs read back from the reference data. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
section fit
variable {θ : ℝ} {v w : Fin 14 → ℝ}
def mR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) (j : Fin 48) : ℝ := moveM θ w (c,j)
def uR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) (j : Fin 48) : ℝ := moveU θ w (c,j)
def UL (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) : ℝ := raised θ w c (pointW (displaced θ w) c (-1))
def UR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) : ℝ := raised θ w c (pointW (displaced θ w) c 1)
/-- the allowed motion, in units of 1/S -/
def sigN (c : ℕ) : ℕ := Nat.add (Nat.mul 1000 (sgt c)) 0
theorem sig_chk : ∀ c : Fin 13, (if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098)*S+1000000000 ≤ 1000000000*sgt c ∧ 1000000*sgt c ≤ 880*S ∧
    runN (fun j => Nat.add (Nat.sub (Nat.add (adN (du (Nat.add (Nat.mul 48 c) j)) H39) (sgt c)) 151182848819) 0) 48 = 0 ∧ eLp c+eLn c+sgt c ≤ 151182848819 ∧ eRp c+eRn c+sgt c ≤ 151182848819 ∧ 1532 ≤ Pn c ∧ Pn c ≤ 12718 := by decide +kernel
theorem cap_le (c : Fin 13) : signalCap c+1/S ≤ σr c := by
  have h := (sig_chk c).1
  have hS := S_pos
  have h : ((if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098:ℕ):ℝ)*S+1000000000 ≤ 1000000000*sgt c := by exact_mod_cast h
  have hc : signalCap c ≤ ((if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098:ℕ):ℝ)/1000000000 := by
    unfold signalCap reachCap liftCap
    by_cases h₀ : c = 0 ∨ c = 12
    · have h₁ : c.val < 2 ∨ 10 < c.val := by rcases h₀ with rfl|rfl <;> decide
      rw [if_pos h₀,if_pos h₁,if_pos h₀]; norm_num
    · by_cases h₁ : c.val < 2 ∨ 10 < c.val
      · rw [if_neg h₀,if_pos h₁,if_neg h₀,if_pos h₁]; norm_num
      · rw [if_neg h₀,if_neg h₁,if_neg h₀,if_neg h₁]; norm_num
  unfold σr
  rw [le_div_iff₀ hS,add_mul,div_mul_cancel₀ _ hS.ne']
  have := mul_le_mul_of_nonneg_right hc hS.le
  linarith
theorem σ_pos (c : Fin 13) : 0 ≤ σr c := div_nonneg (Nat.cast_nonneg _) S_pos.le
theorem σ_small (c : Fin 13) : σr c ≤ 0.00088 := by
  have h : (1000000*sgt c:ℝ) ≤ 880*S := by exact_mod_cast (sig_chk c).2.1
  unfold σr; rw [div_le_iff₀ S_pos]; linarith
theorem sub_aux {x y z : ℕ} (h : Nat.add (Nat.sub (Nat.add x y) z) 0 = 0) : x+y ≤ z := Nat.sub_eq_zero_iff_le.mp h
theorem d_ok (c : Fin 13) (j : Fin 48) : |dr c j|+σr c ≤ 0.1375 := by
  have h := runN_zero (sig_chk c).2.2.1 j j.2
  have h : adN (du (48*c+j)) H39+sgt c ≤ 151182848819 := sub_aux h
  have h : ((adN (du (48*c+j)) H39:ℕ):ℝ)+sgt c ≤ 151182848819 := by exact_mod_cast h
  rw [adN_real] at h
  have hS := S_pos
  unfold dr σr dP2 P2.v; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]
  refine h.trans ?_; norm_num [S]
theorem e_ok (c : Fin 13) : |eLr c|+σr c ≤ 0.1375 ∧ |eRr c|+σr c ≤ 0.1375 := by
  have hS := S_pos
  have aux (a : P2) (h : a.p+a.n+sgt c ≤ 151182848819) : |a.v/S|+σr c ≤ 0.1375 := by
    have h : (a.p:ℝ)+a.n+sgt c ≤ 151182848819 := by exact_mod_cast h
    have := abs_v a
    unfold σr; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]; norm_num [S]; linarith
  exact ⟨aux (eLt c) (sig_chk c).2.2.2.1,aux (eRt c) (sig_chk c).2.2.2.2.1⟩
theorem near_tri {x a b c s e : ℝ} (h₁ : |x-a| < s) (h₂ : |a-b-c| ≤ e) (h : s+e ≤ σr 0 ∨ True) : |x-b-c| ≤ s+e := by
  rw [show x-b-c = (x-a)+(a-b-c) by ring]; exact (abs_add_le _ _).trans (add_le_add h₁.le h₂)
theorem test_ok (fit : Inputs θ v w) (c : Fin 13) (j : Fin 48) : |raised θ w c (moveX θ v c j)-Cr c-dr c j| ≤ σr c :=
  (near_tri (fit.point c _ (.inr (.inr ⟨j,rfl⟩))).2 (u_ok c j) (.inr trivial)).trans (cap_le c)
theorem UL_ok (fit : Inputs θ w w) (c : Fin 13) : |UL θ w c-Cr c-eLr c| ≤ σr c :=
  (near_tri (fit.point c _ (.inl rfl)).2 (eL_ok c) (.inr trivial)).trans (cap_le c)
theorem UR_ok (fit : Inputs θ w w) (c : Fin 13) : |UR θ w c-Cr c-eRr c| ≤ σr c :=
  (near_tri (fit.point c _ (.inr (.inl rfl))).2 (eR_ok c) (.inr trivial)).trans (cap_le c)
theorem env_ok (fit : Inputs θ w w) (sμ : ∀ c, |∑ j, μr c j-1| ≤ 1/10^6) : EnvR (mR θ w) (uR θ w) (UL θ w) (UR θ w) := by
  refine ⟨⟨fun c j => ?_,fun c j => (m_ok c j).1,fun c => (m_ok c 0).2.1,fun c j => test_ok fit c j,fun c j => ?_,d_ok,σ_pos,σ_small,fun c => ?_⟩,sμ,fun _ => rfl,fun _ => rfl,fun c => ?_,fun c => ?_⟩
  · have := (fit.mass c j).1; obtain ⟨h₁,h₂,h₃⟩ := m_ok c j
    have hp := mul_pos h₂ h₁
    unfold mR; linarith [(abs_le.mp h₃).1]
  · obtain ⟨h₁,h₂⟩ := fit.mass c j; obtain ⟨h₃,h₄,h₅⟩ := m_ok c j
    have hp := mul_pos h₄ h₃
    unfold mR; rw [abs_le]; constructor <;> linarith [(abs_le.mp h₅).1,(abs_le.mp h₅).2]
  · have h := (sig_chk c).2.2.2.2.2
    have h₁ : (1532:ℝ) ≤ Pn c := by exact_mod_cast h.1
    have h₂ : (Pn c:ℝ) ≤ 12718 := by exact_mod_cast h.2
    unfold Cr yN; rw [abs_le]; constructor <;> linarith
  · have h₁ := UL_ok fit c; have h₂ := (e_ok c).1
    calc _ = |(UL θ w c-Cr c-eLr c)+eLr c| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · have h₁ := UR_ok fit c; have h₂ := (e_ok c).2
    calc _ = |(UR θ w c-Cr c-eRr c)+eRr c| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
def musN (c : ℕ) : ℕ := nearN ⟨Nat.mul 1000000 (runN (fun j => mu (Nat.add (Nat.mul 48 c) j)) 48),0⟩ ⟨Nat.mul 1000000 1180591620717411303424,0⟩ 1180591620717411303424
theorem mus_chk : ∀ c : Fin 13, musN c = 0 := by decide +kernel
theorem mus_ok (c : Fin 13) : |∑ j, μr c j-1| ≤ 1/10^6 := by
  have h := nearN_ok (mus_chk c)
  unfold P2.v at h
  rw [runN_sum] at h
  have e : ∑ j, μr c j = ((∑ i ∈ range 48, mu (Nat.add (Nat.mul 48 c) i):ℕ):ℝ)/2^70 := by
    unfold μr
    rw [← sum_div,Nat.cast_sum,← Fin.sum_univ_eq_sum_range (fun i => ((mu (Nat.add (Nat.mul 48 c) i):ℕ):ℝ)) 48]; rfl
  rw [e]
  generalize (∑ i ∈ range 48, mu (Nat.add (Nat.mul 48 c) i)) = x at h ⊢
  rw [abs_le] at h ⊢
  push_cast [Nat.mul_eq] at h
  constructor <;> norm_num <;> linarith [h.1,h.2]
theorem envR (fit : Inputs θ w w) : EnvR (mR θ w) (uR θ w) (UL θ w) (UR θ w) := env_ok fit mus_ok
end fit
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EQr -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 28: the raw columns in terms of the grid sums. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t x : ℝ} {v w : Fin 14 → ℝ}
theorem uf_pos : 0 < unitFactor := by unfold unitFactor; positivity
theorem gauss_gg (z : ℝ) : gauss z = unitFactor*gg z := rfl
theorem dens_eq (y : ℝ) : rDensity (moveM θ w) (moveU θ w) y = unitFactor*Dt (mR θ w) (uR θ w) y := by
  unfold rDensity rWeight Dt Wt mR uR
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [gauss_gg]; ring
theorem fit_eq (y : ℝ) : meshFitted θ w y = Mu (mR θ w) (uR θ w) y := by
  have h : meshMoment θ w y = unitFactor*∑ c, ∑ j, mR θ w c j*gg (y-uR θ w c j)*uR θ w c j := by
    unfold meshMoment meshFiltered mR uR; rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [gauss_gg]; simp only [id]; ring
  unfold meshFitted Mu; rw [h,dens_eq,mul_div_mul_left _ _ uf_pos.ne']
theorem bulk_term (F f x y q : ℝ) (g : ℝ) : f*(F*g*drow y q x) = F*(f*(g*(1+(x-q)*(y-x)))) := by unfold drow; ring
theorem bulk_aux (y : ℝ) (c : Fin 13) : meshFiltered θ w c y (drow y (meshFitted θ w y)) = unitFactor*∑ j, mR θ w c j*(gg (y-uR θ w c j)*(1+(uR θ w c j-Mu (mR θ w) (uR θ w) y)*(y-uR θ w c j))) := by
  rw [fit_eq,mul_sum]
  exact sum_congr rfl fun j _ => by rw [gauss_gg]; exact bulk_term _ _ _ _ _ _
theorem bulk_eq (y : ℝ) (c : Fin 13) : meshBulk θ w y c = Jt (mR θ w) (uR θ w) y c := by
  have e : meshBulk θ w y c = meshFiltered θ w c y (drow y (meshFitted θ w y))/rDensity (moveM θ w) (moveU θ w) y := by unfold meshBulk; rfl
  rw [e,bulk_aux,dens_eq,mul_div_mul_left _ _ uf_pos.ne']; unfold Jt; rfl
theorem edge_eq' (y z : ℝ) (c : Fin 13) : meshEdge θ w y z c = sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*gg (y-raised θ w c z))/Dt (mR θ w) (uR θ w) y := by
  unfold meshEdge; rw [dens_eq,fit_eq]; unfold V13.Flow.E; rw [gauss_gg]
  rw [show sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*(unitFactor*gg (y-raised θ w c z))) = unitFactor*(sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*gg (y-raised θ w c z))) by ring,
    mul_div_mul_left _ _ uf_pos.ne']
def spd (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) : ℝ := sourcePdf (displaced θ w (freeIndex l))
def xr (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (l : Fin 11) (c : Fin 13) : Fin 3 → ℝ :=
  ![qLift c l-qLift i l,if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0,if c = (adjacent l).castSucc then spd θ w l/Mr c else 0]
theorem free_eq (l : Fin 11) : displaced θ w (freeIndex l) = seamPoint θ w (adjacent l) := by rw [← (free_cover l).2.2]; rfl
theorem end_L (j : Fin 12) : pointW (displaced θ w) j.succ (-1) = seamPoint θ w j := by norm_num [point_combo,seamPoint]
theorem end_R (j : Fin 12) : pointW (displaced θ w) j.castSucc 1 = seamPoint θ w j := by norm_num [point_combo,seamPoint]; (try rfl)
theorem cancel_M {s z D M : ℝ} (h : M ≠ 0) : s*z/D = s/M*(M*z/D) := by
  rw [div_mul_div_comm,mul_left_comm s M,mul_div_mul_left _ _ h]
theorem fnc_0 (m u : Fin 13 → Fin 48 → ℝ) (M A B : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) : fnc m u M A B y c 0 = Jt m u y c := rfl
theorem fnc_1 (m u : Fin 13 → Fin 48 → ℝ) (M A B : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) : fnc m u M A B y c 1 = M c*((A c-Mu m u y)*gg (y-A c))/Dt m u y := rfl
theorem fnc_2 (m u : Fin 13 → Fin 48 → ℝ) (M A B : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) : fnc m u M A B y c 2 = M c*((B c-Mu m u y)*gg (y-B c))/Dt m u y := rfl
theorem ite_cell (P Q : Prop) [Decidable P] [Decidable Q] (a b c J f g : ℝ) : a*J+(if P then b else 0)*f+(if Q then c else 0)*g = a*J+((if Q then c*g else 0)+(if P then b*f else 0)) := by
  rw [ite_mul,ite_mul,zero_mul,zero_mul]; ring
theorem xr_0 (i : Fin 13) (l : Fin 11) (c : Fin 13) : xr θ w i l c 0 = qLift c l-qLift i l := rfl
theorem xr_1 (i : Fin 13) (l : Fin 11) (c : Fin 13) : xr θ w i l c 1 = if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0 := rfl
theorem xr_2 (i : Fin 13) (l : Fin 11) (c : Fin 13) : xr θ w i l c 2 = if c = (adjacent l).castSucc then spd θ w l/Mr c else 0 := rfl
theorem H_one (y : ℝ) (i : Fin 13) (l : Fin 11) : lam l*meshH θ w y i l = (∑ c, (qLift c l-qLift i l)*Jt (mR θ w) (uR θ w) y c)+
      (meshEdge θ w y (displaced θ w (freeIndex l)) (adjacent l).castSucc-meshEdge θ w y (displaced θ w (freeIndex l)) (adjacent l).succ) := by
    have hl := (lam_pos l).ne'
    unfold meshH Ellipse.column
    simp only [bulk_eq]
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hl,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun c _ => by field_simp
theorem H_two (y : ℝ) (i : Fin 13) (l : Fin 11) : ∑ c, ∑ k, xr θ w i l c k*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c k = (∑ c, (qLift c l-qLift i l)*Jt (mR θ w) (uR θ w) y c)+
      ((∑ c, if c = (adjacent l).castSucc then spd θ w l/Mr c*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c 2 else 0)+
       (∑ c, if c = (adjacent l).succ then -(spd θ w l/Mr c)*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c 1 else 0)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_three]
    rw [xr_0,xr_1,xr_2,fnc_0]; exact ite_cell _ _ _ _ _ _ _ _
theorem H_eq (hM : ∀ c, Mr c ≠ 0) (y : ℝ) (i : Fin 13) (l : Fin 11) : lam l*meshH θ w y i l = ∑ c, ∑ k, xr θ w i l c k*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c k := by
  have hl := (lam_pos l).ne'
  have e₁ := H_one (θ := θ) (w := w) y i l
  have e₂ := H_two (θ := θ) (w := w) y i l
  rw [e₁,e₂,sum_ite_eq' univ,sum_ite_eq' univ,if_pos (mem_univ _),if_pos (mem_univ _)]
  congr 1
  rw [sub_eq_add_neg]
  congr 1
  · rw [fnc_2,edge_eq',free_eq]; unfold UR spd; rw [end_R,free_eq]
    exact cancel_M (hM _)
  · rw [fnc_1,edge_eq',free_eq]; unfold UL spd; rw [end_L,free_eq]
    rw [neg_mul]; congr 1; exact cancel_M (hM _)
theorem obs_eq (f : ℝ → ℝ) : observe f = (∑ ν ∈ range 14251, f (yN ν))/125 := by
  unfold observe retained125
  congr 1
  refine sum_nbij' (fun k => (k+7125).toNat) (fun ν => (ν:ℤ)-7125) (fun k hk => ?_) (fun ν hν => ?_) (fun k hk => ?_) (fun ν hν => ?_) (fun k hk => ?_)
  · have := mem_Icc.mp hk; exact mem_range.mpr (by beta_reduce; omega)
  · have := mem_range.mp hν; exact mem_Icc.mpr (by beta_reduce; omega)
  · have := mem_Icc.mp hk; beta_reduce; omega
  · beta_reduce; omega
  · have := mem_Icc.mp hk
    have h : (((k+7125).toNat:ℕ):ℤ) = k+7125 := by omega
    have h : (((k+7125).toNat:ℕ):ℝ) = (k:ℝ)+7125 := by exact_mod_cast h
    congr 1; unfold grid125 yN; rw [h]; ring
/-- weighted combination of the grid sums -/
def WN (θ : ℝ) (w : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (l : Fin 11) : ℝ := ∑ c, ∑ k, xr θ w i l c k*SN (mR θ w) (uR θ w) (UL θ w) (UR θ w) t c k
def WE (θ : ℝ) (w : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (l : Fin 11) : ℝ := ∑ c, ∑ k, xr θ w i l c k*SE (mR θ w) (uR θ w) (UL θ w) (UR θ w) t c k
theorem swap_sum (x : Fin 13 → Fin 3 → ℝ) (g : ℕ → ℝ) (F : ℕ → Fin 13 → Fin 3 → ℝ) (R : Finset ℕ) :
    ∑ ν ∈ R, g ν*∑ c, ∑ k, x c k*F ν c k = ∑ c, ∑ k, x c k*∑ ν ∈ R, g ν*F ν c k := by
  simp only [mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun ν _ => by ring
theorem node_rel (hM : ∀ c, Mr c ≠ 0) (i : Fin 13) (l : Fin 11) : lam l*rawG θ w i l t = 0.04*qLift i l-unitFactor/125*WN θ w t i l := by
  have hl := (lam_pos l).ne'
  have h : lam l*observe (meshTest θ w t i l true) = unitFactor/125*WN θ w t i l := by
    rw [obs_eq]; unfold WN SN
    rw [← swap_sum,mul_div_assoc',mul_sum,div_mul_eq_mul_div,mul_sum]
    congr 1; refine sum_congr rfl fun ν _ => ?_
    rw [← H_eq hM]
    have : meshTest θ w t i l true (yN ν) = unitFactor*ker (yN ν) (Mu (mR θ w) (uR θ w) (yN ν)) t*meshH θ w (yN ν) i l := by
      unfold meshTest kernelReal; rw [if_pos rfl,fit_eq]; unfold V13.Flow.D ker; rw [gauss_gg]; ring
    rw [this]; ring
  unfold rawG unitLift; rw [mul_sub,h]; congr 1; field_simp
theorem edge_rel (hM : ∀ c, Mr c ≠ 0) (i : Fin 13) (l : Fin 11) : lam l*rawB θ w i l x t = 0.04*(t-x)*qLift i l-unitFactor/125*WE θ w t i l := by
  have hl := (lam_pos l).ne'
  have h : lam l*observe (meshTest θ w t i l false) = unitFactor/125*WE θ w t i l := by
    rw [obs_eq]; unfold WE SE
    rw [← swap_sum,mul_div_assoc',mul_sum,div_mul_eq_mul_div,mul_sum]
    congr 1; refine sum_congr rfl fun ν _ => ?_
    rw [← H_eq hM]
    have : meshTest θ w t i l false (yN ν) = unitFactor*edg (yN ν) (Mu (mR θ w) (uR θ w) (yN ν)) t*meshH θ w (yN ν) i l := by
      unfold meshTest kernelReal; rw [if_neg (by decide),fit_eq]; unfold V13.Flow.E edg; rw [gauss_gg]; ring
    rw [this]; ring
  unfold rawB unitLift; rw [mul_sub,h]; congr 1; field_simp
theorem slope_rel : rawSlope θ w x t = 0.04*(t-x)+unitFactor/125*SS (mR θ w) (uR θ w) t := by
  unfold rawSlope; congr 1
  rw [obs_eq]; unfold SS; rw [div_mul_eq_mul_div,mul_sum]; congr 1
  refine sum_congr rfl fun ν _ => ?_
  unfold rowPart; rw [if_pos rfl,fit_eq]; unfold forceFactor slo; rw [gauss_gg]; ring
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EQn -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 32: combinations of grid sums against the integer tables. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
theorem mot_ok (fit : Inputs θ w w) : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w) := ⟨envR fit,UL_ok fit,UR_ok fit⟩
theorem QT_chk : ∀ c : Fin 13, ∀ k : Fin 11, atIndex (liftRows c) k.val+(O120:ℤ) = QT (Nat.add (Nat.mul 11 c) k) := by decide +kernel
theorem LN_chk : ∀ k : Fin 11, lambdaN k = LNt k ∧ 0 < LNt k := by decide +kernel
theorem Ad_chk : ∀ l : Fin 11, ((adjacent l).castSucc:Fin 13).val = Ad l ∧ ((adjacent l).succ:Fin 13).val = Nat.add (Ad l) 1 := by decide +kernel
theorem q_real (c : Fin 13) (k : Fin 11) : qLift c k = ((QT (Nat.add (Nat.mul 11 c) k):ℝ)-O120)/2^105 := by
  have h : (atIndex (liftRows c) k.val:ℝ)+(O120:ℝ) = QT (Nat.add (Nat.mul 11 c) k) := by exact_mod_cast QT_chk c k
  unfold qLift; rw [← h,show (liftScale:ℝ) = 2^105 by norm_num [liftScale]]; ring
theorem lam_real (k : Fin 11) : lam k = (LNt k:ℝ)/2^80 := by
  unfold lam; rw [(LN_chk k).1]; norm_num [lambdaUnit]
theorem LN_pos (k : Fin 11) : (0:ℝ) < LNt k := by exact_mod_cast (LN_chk k).2
theorem Mn_pos (c : Fin 13) : (0:ℝ) < Mn c := by
  have := (m_ok c 0).2.1; unfold Mr at this
  by_contra h; exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)))
theorem T105_r : (T105:ℝ) = 2^105 := by norm_num [T105]
theorem absN_r (a : P2) : (absN a:ℝ) = |a.v| := by unfold absN P2.v; exact adN_real _ _
theorem eqN_r (a b : ℕ) : (eqN a b:ℝ) = if a = b then 1 else 0 := by
  unfold eqN
  split
  · rename_i h; rw [h]; simp [adN]
  · rename_i h
    have : Nat.sub 1 (adN a b) = 0 := by unfold adN; simp only [Nat.sub_eq,Nat.add_eq]; omega
    rw [this]; simp
def Dr (l : Fin 11) : ℝ := (DD l:ℝ)
theorem Dr_eq (l : Fin 11) : Dr l = 2^105*(Mn (adjacent l).castSucc*Mn (adjacent l).succ) := by
  unfold Dr DD MM; rw [(Ad_chk l).1,(Ad_chk l).2]; push_cast [Nat.mul_eq,T105_r]; ring
theorem Dr_pos (l : Fin 11) : 0 < Dr l := by rw [Dr_eq]; have := Mn_pos (adjacent l).castSucc; have := Mn_pos (adjacent l).succ; positivity
/-- relative motion of the source density at a cut -/
def eta1 (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) : ℝ := spd θ w l/lam l^2-1
def ep (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) (k : Fin 3) : ℝ := if k = 0 then 0 else eta1 θ w l
theorem eta_le (fit : Inputs θ w w) (l : Fin 11) : |eta1 θ w l| ≤ 0.0042 := by
  have h := (fit.cut l).2.2
  have hl := sq_pos_of_pos (lam_pos l)
  unfold eta1 spd; rw [abs_le]
  constructor
  · have : 0.9958 ≤ sourcePdf (displaced θ w (freeIndex l))/lam l^2 := by rw [le_div_iff₀ hl]; exact h.1
    linarith
  · have : sourcePdf (displaced θ w (freeIndex l))/lam l^2 ≤ 1.0042 := by rw [div_le_iff₀ hl]; exact h.2
    linarith
theorem kap_ok (fit : Inputs θ w w) (l : Fin 11) (k : Fin 3) : |1+ep θ w l k| ≤ (kapN k:ℝ)/10000 ∧ |ep θ w l k| ≤ (muN k:ℝ)/10000 := by
  have h := eta_le fit l
  have h' : |1+eta1 θ w l| ≤ 1.0042 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  unfold ep
  fin_cases k
  · have a : kapN 0 = 10000 := rfl; have b : muN 0 = 0 := rfl
    simp only [Fin.zero_eta,if_true,Fin.val_zero,a,b]; norm_num
  · have a : kapN 1 = 10042 := rfl; have b : muN 1 = 42 := rfl
    rw [if_neg (by decide)]
    exact ⟨h'.trans (by change _ ≤ ((kapN 1:ℕ):ℝ)/10000; rw [a]; norm_num),h.trans (by change _ ≤ ((muN 1:ℕ):ℝ)/10000; rw [b]; norm_num)⟩
  · have a : kapN 2 = 10042 := rfl; have b : muN 2 = 42 := rfl
    rw [if_neg (by decide)]
    exact ⟨h'.trans (by change _ ≤ ((kapN 2:ℕ):ℝ)/10000; rw [a]; norm_num),h.trans (by change _ ≤ ((muN 2:ℕ):ℝ)/10000; rw [b]; norm_num)⟩
def x0 (i : Fin 13) (l : Fin 11) (c : Fin 13) (k : Fin 3) : ℝ := (Xc i l c k).v/Dr l
theorem xr_eq (i : Fin 13) (l : Fin 11) (c : Fin 13) (k : Fin 3) : xr θ w i l c k = x0 i l c k*(1+ep θ w l k) := by
  have hl := (LN_pos l).ne'
  have h₁ := (Mn_pos (adjacent l).castSucc).ne'
  have h₂ := (Mn_pos (adjacent l).succ).ne'
  have h₁' : (Mn (adjacent l):ℝ) ≠ 0 := h₁
  have h₂' : (Mn ((adjacent l:ℕ)+1):ℝ) ≠ 0 := h₂
  have hs : spd θ w l = lam l^2*(1+eta1 θ w l) := by unfold eta1; have := (lam_pos l).ne'; field_simp; ring
  obtain ⟨a₁,a₂⟩ := Ad_chk l
  unfold x0; rw [Dr_eq]
  fin_cases k
  · change qLift c l-qLift i l = (psc (MM l) ⟨QT (Nat.add (Nat.mul 11 c) l),QT (Nat.add (Nat.mul 11 i) l)⟩:P2).v/_*(1+0)
    rw [psc_v,q_real,q_real]; unfold MM; rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq]; field_simp; (try ring)
  · change (if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0) = (⟨0,Nat.mul (eqN c (Nat.add (Ad l) 1)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Ad l))))⟩:P2).v/_*(1+eta1 θ w l)
    rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq,eqN_r,T105_r]
    by_cases hc : c = (adjacent l).succ
    · rw [if_pos hc,if_pos (by rw [hc]),hs,lam_real,hc]; unfold Mr; field_simp; (try ring)
    · rw [if_neg hc,if_neg (fun h => hc (Fin.ext h))]; simp
  · change (if c = (adjacent l).castSucc then spd θ w l/Mr c else 0) = (⟨Nat.mul (eqN c (Ad l)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Nat.add (Ad l) 1)))),0⟩:P2).v/_*(1+eta1 θ w l)
    rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq,eqN_r,T105_r]
    by_cases hc : c = (adjacent l).castSucc
    · rw [if_pos hc,if_pos (by rw [hc]),hs,lam_real,hc]; unfold Mr; field_simp; (try ring)
    · rw [if_neg hc,if_neg (fun h => hc (Fin.ext h))]; simp
def mi (e p : Fin 2) (k : Fin 3) : ℕ := 6*e+3*p+k
theorem mi_eq (e p : Fin 2) (k : Fin 3) : mi e p k/6 = e ∧ mi e p k/3%2 = p ∧ mi e p k%3 = k := by unfold mi; omega
theorem cem_eq (i : Fin 13) (e p : Fin 2) (k : Fin 3) : cem i (mi e p k) = cel (2*i+e) p := by
  obtain ⟨h₁,h₂,_⟩ := mi_eq e p k
  change cel (2*i+mi e p k/6) (mi e p k/3%2) = _; rw [h₁,h₂]
theorem Xh_eq (i : Fin 13) (l : Fin 11) (e p : Fin 2) (k : Fin 3) : (Xh i l (mi e p k)).v/Dr l = exX (x0 i l) (cel (2*i+e) p) k := by
  have h₃ : Nat.mod (mi e p k) 3 = k := (mi_eq e p k).2.2
  unfold Xh exX; rw [cem_eq,h₃,psc_v]
  split
  · rename_i h
    have : cin (cel (2*i+e) p) = 1 := by unfold cin; simp only [Nat.sub_eq]; omega
    rw [this,Nat.cast_one,one_mul]; rfl
  · rename_i h
    have : cin (cel (2*i+e) p) = 0 := by unfold cin; simp only [Nat.sub_eq]; omega
    rw [this,Nat.cast_zero,zero_mul,zero_div]
theorem flatN (g : ℕ → ℝ) : ∑ m ∈ range 12, g m = ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, g (mi e p k) := by
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,sum_range_succ,range_zero,sum_empty]
  norm_num [mi]; ring
/-- the general combination -/
theorem comb_ok (fit : Inputs θ w w) (i : Fin 13) (l : Fin 11) {SS' : Fin 13 → Fin 3 → ℝ} {N A : Fin 2 → Fin 2 → Fin 3 → ℝ} {ρ L : ℕ → ℕ}
    (h₁ : ∀ c k, |SS' c k-∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then N e p k else 0| ≤ (FTt (39*i+(3*c+k)):ℝ)/2^100)
    (h₂ : ∀ e p k, |N e p k-A e p k| ≤ (ρ (mi e p k):ℝ)/2^64 ∧ |A e p k| ≤ (L (mi e p k):ℝ)/2^64) :
    |∑ c, ∑ k, xr θ w i l c k*SS' c k-(∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*A e p k)| ≤ (rrN i l ρ L:ℝ)/(Dr l*(2^64*2^36)*10000) ∧
    |∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*A e p k| ≤ (wwN i l L:ℝ)/(Dr l*2^64) := by
  have hD := Dr_pos l
  have C := combo (n:=fun e p => cel (2*i+e) p) (x:=x0 i l) (ε:=ep θ w l) (κ:=fun k => (kapN k:ℝ)/10000) (μ:=fun k => (muN k:ℝ)/10000) (S:=SS')
    (φ:=fun c k => (FTt (39*i+(3*c+k)):ℝ)/2^100) (N:=N) (A:=A) (ρ:=fun e p k => (ρ (mi e p k):ℝ)/2^64) (L:=fun e p k => (L (mi e p k):ℝ)/2^64)
    (fun k => (kap_ok fit l k).1) (fun k => (kap_ok fit l k).2) h₁ (fun e p k _ => h₂ e p k)
  simp only [← xr_eq,← Xh_eq] at C
  refine ⟨C.1.trans (le_of_eq ?_),C.2.trans (le_of_eq ?_)⟩
  · have e₁ : (rrN i l ρ L:ℝ) = (∑ c : Fin 13, ∑ k : Fin 3, |(Xc i l c k).v| *((kapN k:ℝ)*(FTt (39*i+(3*c+k)):ℝ)))+
        ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, |(Xh i l (mi e p k)).v| *(((kapN k:ℝ)*ρ (mi e p k)+(muN k:ℝ)*L (mi e p k))*2^36) := by
      unfold rrN farN
      rw [Nat.add_eq,Nat.cast_add,runN_sum,runN_sum,Nat.cast_sum,Nat.cast_sum,sum_range,flatN]
      congr 1
      · refine sum_congr rfl fun c _ => ?_
        rw [runN_sum,Nat.cast_sum,sum_range]
        exact sum_congr rfl fun k _ => by push_cast [Nat.mul_eq,absN_r]; rfl
      · refine sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
        have h₃ : Nat.mod (mi e p k) 3 = k := (mi_eq e p k).2.2
        rw [h₃]; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [show (T36:ℝ) = 2^36 by norm_num [T36]]
    rw [e₁,add_div]
    congr 1
    · rw [sum_div]; refine sum_congr rfl fun c _ => ?_
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      unfold x0; rw [abs_div,abs_of_pos hD,div_mul_div_comm,div_mul_div_comm,show (2:ℝ)^100 = 2^64*2^36 by norm_num]; congr 1; ring
    · rw [sum_div]; refine sum_congr rfl fun e _ => ?_
      rw [sum_div]; refine sum_congr rfl fun p _ => ?_
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      rw [abs_div,abs_of_pos hD]; field_simp; (try ring)
  · unfold wwN; rw [runN_sum,Nat.cast_sum,flatN,sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_div]; refine sum_congr rfl fun p _ => ?_
    rw [sum_div]; refine sum_congr rfl fun k _ => ?_
    rw [abs_div,abs_of_pos hD]; push_cast [Nat.mul_eq,absN_r]; field_simp
end Wits.Gaussian.V14.Red.EP
end
end
