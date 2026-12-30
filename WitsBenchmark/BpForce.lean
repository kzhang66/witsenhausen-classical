/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BpUse


/- Source module: BpGot -/
@[expose] public section

/-! Node rows, cut rows and the numeric force of a phase. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit mesh135 rowPart pinned nodes_checked shortRow val430 row430 sf430 arcColumns atIndex initial g430 jump430 force430 weight430 source430 nodeEll cutSpeed seam realSignal eps430 d430 eps430_tiny eps430_pos d430_pos phase_width sourcePdf)
open Wits.Gaussian.V13.FixedPath.WideSample
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
theorem mesh_x (θ x u : ℝ) : mesh135 true θ x u = mesh135 true θ 0 u-0.04*x := by
  rw [mesh135,mesh135,if_pos rfl,if_pos rfl]
  ring
def γ (gs : List (List ℕ)) (i j : ℕ) : ℝ := ((gs.getD i []).getD j 0:ℝ)/2^96-1
/-- all results of a phase which later arguments use; the weights are the integers of the evaluator -/
structure Got (θ : ℝ) (qs : List ℕ) (Zs : List (List ℕ)) (cs : List ℕ) (zr : ℕ → ℝ) (gs es : List (List ℕ)) : Prop where
  ht : |θ-pinned| ≤ 0.004
  node : ∀ (i : Fin 13) (j : Fin 48), |γ gs i j-val430 (g430 θ i j)| ≤ 1.4e-24
  strip : ∀ i : Fin 13, ∀ r < Zs.length, |γ gs i r-(val430 (row430 true θ 0 (cellSeries θ i (zr r)))-0.04*pointW (phaseCut θ) i (zr r))| ≤ 1.4e-24
  right : ∀ i : Fin 13, |((es.getD i []).getD 1 0:ℝ)/2^96-val430 (row430 false θ (phaseCut θ i.succ) (realSignal θ i (phaseCut θ i.succ)))| ≤ 1e-24
  left : ∀ i : Fin 13, |((es.getD i []).getD 0 0:ℝ)/2^96-val430 (row430 false θ (phaseCut θ i.castSucc) (realSignal θ i (phaseCut θ i.castSucc)))| ≤ 1e-24
  wt : ∀ (i : Fin 13) (j : Fin 48), |(wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-val430 (weight430 θ i j)| ≤ 1e-60
  src : ∀ i : Fin 14, |(wei (cs.getD i 0) one one:ℝ)/2^224-val430 (source430 (phaseCut θ i))| ≤ 1e-60
  small : ∀ i : Fin 13, (∀ j : Fin 48, |γ gs i j| ≤ 1) ∧ ∀ j, ((es.getD i []).getD j 0:ℝ)/2^96 ≤ 1
theorem got_of (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (z48 : zr 48 = -1) (z49 : zr 49 = 1) (C : COk θ Cs cs) (K : KShape ks) (S : Shape Zs.length gs es) (h50 : 50 ≤ Zs.length)
    (h : check table Zs qs Cs cs ks gs es = true) : Got θ qs Zs cs zr gs es := by
  have R := rows_of ht Z C K S h50 h
  have I := inp_of ht Z C
  have hS : (0:ℝ) < 2^224 := by positivity
  have ends := Wits.Gaussian.V13.FixedPath.phase_endpoints θ
  have ep := eps430_tiny
  refine ⟨ht,fun i j => ?_,R.slope,fun i => ?_,fun i => ?_,fun i j => ?_,fun i => ?_,fun i => ⟨fun j => ?_,fun j => ?_⟩⟩
  · have hx : |nodePoint θ i j| ≤ 50 := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
    have hj : (j:ℕ) < Zs.length := j.2.trans_le Z.h48
    have O : Ok Zs qs Cs cs ks gs es uF' (XR θ zr) (UR θ zr) (lR θ) kR := ⟨I,K.1,K.2,h,fun i hi => (S i hi).1⟩
    have h1 := O.slope i.2 hj ((S i i.2).2.1 _ (mem_getD _ _ _ (by rw [(S i i.2).1];exact hj))).1
    rw [RG_mesh ht Z,Z.node,show pointW (phaseCut θ) i (ruleNode j) = nodePoint θ i j from rfl,←mesh_x] at h1
    have eu : cellSeries θ i (ruleNode j) = nodeSignal θ i j := by rw [nodeSignal,nodePoint,wide_from_cell ht]
    rw [eu] at h1
    have hu : |nodeSignal θ i j| ≤ 45 := (wide_grid_amplitude ht i j).le
    have h2 := abs_le.mp (full_phase_grid_exact ht true _ _ hx hu)
    have h3 := abs_le.mp (full_row430 ht true hx hu)
    have h1 := abs_le.mp h1
    rw [γ,g430,abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  · have := R.cost i 1 (by norm_num) (by rw [z49];norm_num)
    rw [z49,←wide_from_cell ht,(ends i).1] at this
    exact this
  · have := R.cost i 0 (by norm_num) (by rw [z48];norm_num)
    rw [z48,←wide_from_cell ht,(ends i).2] at this
    exact this
  · have h1 := (mkPF I K.1 (Ok.lat ⟨I,K.1,K.2,h,fun i hi => (S i hi).1⟩)).hw i i.2 j j.2
    have h2 := wei_err I.hc (I.hX i i.2 j j.2) (I.hl i i.2).1 (I.hl i i.2).2 (I.hk j j.2).1 (I.hk j j.2).2 (I.ix i i.2 j (j.2.trans_le Z.h48)) (I.iL i i.2) (I.iq j j.2)
    have e : wR uF' (XR θ zr i j) (lR θ i) (kR j) = nodeWeight θ i j := by
      rw [XR,dif_pos i.2,Z.node,lR,dif_pos i.2,kR,dif_pos j.2,wR,nodeWeight,sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
      change ruleCoeff j/2*phaseLength θ i*(uF'/5)*Real.exp (-(nodePoint θ i j^2/50)) = _
      ring
    rw [e] at h2
    have h3 := wide_node_weight_error ht i j
    have h4 : |(wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-nodeWeight θ i j| ≤ 5000/2^224 := by
      rw [show (wei (xF Zs cs i j) (LF cs i) (qF qs j):ℝ)/2^224-nodeWeight θ i j = (wei (xF Zs cs i j) (LF cs i) (qF qs j)-nodeWeight θ i j*2^224)/2^224 by field_simp;(try ring),abs_div,abs_of_pos hS]
      exact div_le_div_of_nonneg_right h2 hS.le
    have h5 : (5000:ℝ)/2^224 ≤ 5e-61 := by norm_num
    have h6 : 10261*eps430 ≤ 5e-61 := by linarith
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (nodeWeight θ i j) _).trans ?_
    linarith
  · have hc : |phaseCut θ i| ≤ 50 := by
      have h := wide_phase_switch_motion ht i
      rw [Wits.Gaussian.V13.FixedPath.switch_zero] at h
      linarith [(abs_sub_abs_le_abs_sub (phaseCut θ i) (Wits.Gaussian.V13.FixedPath.cutRef i)).trans h,Wits.Gaussian.V13.FixedPath.cut_radius i]
    have h1 : |(one:ℝ)-1*2^224| ≤ 2 := by rw [one_real,one_mul,sub_self,abs_zero];norm_num
    have h2 := wei_err (l:=1) (k:=1) I.hc hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((C.hc i).trans (by norm_num)) (h1.trans (by norm_num)) h1
    have e : wR uF' (phaseCut θ i) 1 1 = sourcePdf (phaseCut θ i) := by
      rw [wR,sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
      ring
    rw [e] at h2
    have h3 := Wits.Gaussian.V13.FixedPath.phase_source hc
    have h4 : |(wei (cs.getD i 0) one one:ℝ)/2^224-sourcePdf (phaseCut θ i)| ≤ 5000/2^224 := by
      rw [show (wei (cs.getD i 0) one one:ℝ)/2^224-sourcePdf (phaseCut θ i) = (wei (cs.getD i 0) one one-sourcePdf (phaseCut θ i)*2^224)/2^224 by field_simp;(try ring),abs_div,abs_of_pos hS]
      exact div_le_div_of_nonneg_right h2 hS.le
    have h5 : (5000:ℝ)/2^224 ≤ 5e-61 := by norm_num
    have h6 : 1026*eps430 ≤ 5e-61 := by linarith
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (sourcePdf (phaseCut θ i)) _).trans ?_
    linarith
  · have hj : (j:ℕ) < Zs.length := j.2.trans_le Z.h48
    have h1 := (S i i.2).2.1 _ (mem_getD _ j 0 (by rw [(S i i.2).1];exact hj))
    have h2 : ((gs.getD i []).getD j 0:ℝ) ≤ 2^97 := by rw [←castQ];exact_mod_cast h1.2
    have h3 : ((gs.getD i []).getD j 0:ℝ)/2^96 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (h2.trans (by norm_num))
    have h4 : (0:ℝ) ≤ ((gs.getD i []).getD j 0:ℝ)/2^96 := by positivity
    rw [γ,abs_le]
    constructor <;> linarith
  · rw [div_le_one (by positivity),←castQ]
    rcases lt_or_ge j (es.getD i []).length with hj|hj
    · exact_mod_cast (S i i.2).2.2.2 _ (mem_getD _ j 0 hj)
    · rw [List.getD_eq_default _ _ hj]
      exact_mod_cast Nat.zero_le _
end Bp
end
end

/- Source module: BpForce -/
@[expose] public section

/-! The force of a phase from the numeric rows. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit mesh135 rowPart pinned nodes_checked shortRow val430 row430 sf430 arcColumns atIndex initial g430 jump430 force430 weight430 source430 nodeEll cutSpeed seam realSignal eps430 d430 eps430_tiny eps430_pos d430_pos phase_width sourcePdf reducedForce reducedBody reducedSeam force_exact)
open Wits.Gaussian.V13.FixedPath.WideSample
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {cs : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec (motive := fun _ => ℤ) 0 (fun k ih => ih+f k) n
theorem sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ,←ih];rfl
/-- weight of a node, source at a cut -/
def Wn (Zs : List (List ℕ)) (qs cs : List ℕ) (i j : ℕ) : ℕ := wei (coor (cs.getD i 0) (cs.getD (i+1) 0) (Zs.getD j [])) (Nat.sub (cs.getD (i+1) 0) (cs.getD i 0)) (qs.getD j 0)
def Sn (cs : List ℕ) (i : ℕ) : ℕ := wei (cs.getD i 0) one one
def gZ (gs : List (List ℕ)) (i j : ℕ) : ℤ := ((gs.getD i []).getD j 0:ℤ)-79228162514264337593543950336
def eZ (es : List (List ℕ)) (k : ℕ) : ℤ := ((es.getD k []).getD 1 0:ℤ)-((es.getD (k+1) []).getD 0 0:ℤ)
def FZ (Zs : List (List ℕ)) (qs cs : List ℕ) (gs es : List (List ℕ)) (L : ℕ → ℕ → ℤ) (R : ℕ → ℤ) : ℤ :=
  2*sumZ 13 (fun i => sumZ 48 fun j => gZ gs i j*((Wn Zs qs cs i j:ℤ)*L i j))+sumZ 12 (fun k => eZ es k*((Sn cs (k+1):ℤ)*R (k+1)))
def WT (Zs : List (List ℕ)) (qs cs : List ℕ) : ℤ := sumZ 13 (fun i => sumZ 48 fun j => (Wn Zs qs cs i j:ℤ))
theorem ell_le (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) : |nodeEll θ i j| ≤ 4 := by
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  exact ((Complex.abs_re_le_norm _).trans_lt (Wits.Gaussian.V13.FixedPath.ell_limit ht hz i)).le
theorem three {a a' b b' l l' α β L A B M : ℝ} (ha : |a-a'| ≤ α) (hb : |b-b'| ≤ β) (hl : |l-l'| ≤ L) (hA : |a| ≤ A) (hB : |b'| ≤ B) (hB2 : |b| ≤ B) (hM : |l'| ≤ M) :
    |a*b*l-a'*b'*l'| ≤ A*B*L+A*β*M+α*B*M := by
  have e : a*b*l-a'*b'*l' = a*b*(l-l')+a*(b-b')*l'+(a-a')*b'*l' := by ring
  have a0 := (abs_nonneg _).trans hA
  have b0 := (abs_nonneg _).trans hB
  have α0 := (abs_nonneg _).trans ha
  have β0 := (abs_nonneg _).trans hb
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul _ l',abs_mul a,abs_mul _ l',abs_mul _ b']
  gcongr
theorem Got.jump (G : Got θ qs Zs cs zr gs es) (k : Fin 12) : |(eZ es k:ℝ)/2^96-val430 (jump430 θ k)| ≤ 2e-24 := by
  have ek : seam θ k = phaseCut θ k.castSucc.succ := rfl
  have ek2 : seam θ k = phaseCut θ k.succ.castSucc := rfl
  have r1 := G.right k.castSucc
  have r2 := G.left k.succ
  rw [←ek] at r1
  rw [←ek2] at r2
  rw [jump430,Wits.Gaussian.V13.FixedPath.phase_sub]
  have e : (eZ es k:ℝ)/2^96 = ((es.getD (k:ℕ) []).getD 1 0:ℝ)/2^96-((es.getD ((k:ℕ)+1) []).getD 0 0:ℝ)/2^96 := by
    rw [eZ,Int.cast_sub,sub_div,Int.cast_natCast,Int.cast_natCast]
  rw [e]
  have r1 := abs_le.mp r1
  have r2 := abs_le.mp r2
  simp only [Fin.coe_castSucc,Fin.val_succ] at r1 r2
  rw [abs_le]
  constructor <;> linarith [r1.1,r1.2,r2.1,r2.2]
variable {L : ℕ → ℕ → ℤ} {R : ℕ → ℤ}
theorem force_err (G : Got θ qs Zs cs zr gs es) (hL : ∀ (i : Fin 13) (j : Fin 48), |(L i j:ℝ)/2^100-nodeEll θ i j| ≤ 1/2^100)
    (hR : ∀ k : Fin 12, |(R (k+1):ℝ)/2^100-cutSpeed θ k| ≤ 1/2^100 ∧ |R (k+1)| ≤ 2^102) (hW : 100*WT Zs qs cs ≤ 101*2^224) :
    |val430 (force430 θ)-(FZ Zs qs cs gs es L R:ℝ)/2^420| ≤ 2.45e-23 := by
  have t100 : (1:ℝ)/2^100 ≤ 7.9e-31 := by norm_num
  have ep := eps430_tiny
  have ep1 : eps430 ≤ 1e-60 := ep.le.trans (by norm_num)
  set w : Fin 13 → Fin 48 → ℝ := fun i j => (Wn Zs qs cs i j:ℝ)/2^224 with hw
  have w0 (i j) : 0 ≤ w i j := by rw [hw];positivity
  have wt (i : Fin 13) (j : Fin 48) : |w i j-val430 (weight430 θ i j)| ≤ 1e-60 := G.wt i j
  have wsum : ∑ i, ∑ j, w i j ≤ 1.01 := by
    have h1 : ((WT Zs qs cs:ℤ):ℝ) = (∑ i, ∑ j, w i j)*2^224 := by
      rw [WT,sumZ_eq,Int.cast_sum,←Fin.sum_univ_eq_sum_range (fun i => ((sumZ 48 fun j => (Wn Zs qs cs i j:ℤ):ℤ):ℝ)) 13,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sumZ_eq,Int.cast_sum,←Fin.sum_univ_eq_sum_range (fun j => (((Wn Zs qs cs i j:ℕ):ℤ):ℝ)) 48,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [hw,Int.cast_natCast]
      field_simp
    have h2 : 100*((WT Zs qs cs:ℤ):ℝ) ≤ 101*2^224 := by exact_mod_cast hW
    rw [h1] at h2
    have h3 : (0:ℝ) < 2^224 := by positivity
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.mp h) h3
    linarith
  have body (i : Fin 13) (j : Fin 48) : |γ gs i j*w i j*((L i j:ℝ)/2^100)-val430 (g430 θ i j)*val430 (weight430 θ i j)*val430 (sf430 (nodeEll θ i j))| ≤ 6e-24*w i j+2e-58 := by
    have h1 := phase_width (nodeEll θ i j)
    have h2 : |(L i j:ℝ)/2^100-val430 (sf430 (nodeEll θ i j))| ≤ 8e-31 := by
      rw [abs_sub_comm] at h1
      refine (abs_sub_le _ (nodeEll θ i j) _).trans ?_
      linarith [hL i j]
    have h3 : |val430 (sf430 (nodeEll θ i j))| ≤ 4.1 := by
      have h4 := ell_le G.ht i j
      have h5 := phase_width (nodeEll θ i j)
      have := abs_sub_abs_le_abs_sub (val430 (sf430 (nodeEll θ i j))) (nodeEll θ i j)
      linarith
    have h4 : |val430 (weight430 θ i j)| ≤ w i j+1e-60 := by
      have h5 := wt i j
      rw [abs_sub_comm] at h5
      have := abs_sub_abs_le_abs_sub (val430 (weight430 θ i j)) (w i j)
      rw [abs_of_nonneg (w0 i j)] at this
      linarith
    refine (three (G.node i j) (wt i j) h2 ((G.small i).1 j) h4 (by rw [abs_of_nonneg (w0 i j)];linarith) h3).trans ?_
    have := w0 i j
    linarith
  have edge (k : Fin 12) : |((eZ es k:ℝ)/2^96)*((Sn cs (k+1):ℝ)/2^224)*((R (k+1):ℝ)/2^100)-reducedSeam θ k| ≤ 1e-24 := by
    have ek : seam θ k = phaseCut θ k.castSucc.succ := rfl
    have ek2 : seam θ k = phaseCut θ k.succ.castSucc := rfl
    have r1 := G.right k.castSucc
    have r2 := G.left k.succ
    rw [←ek] at r1
    rw [←ek2] at r2
    have a1 : |(eZ es k:ℝ)/2^96-val430 (jump430 θ k)| ≤ 2e-24 := by
      rw [jump430,Wits.Gaussian.V13.FixedPath.phase_sub]
      have e : (eZ es k:ℝ)/2^96 = ((es.getD (k:ℕ) []).getD 1 0:ℝ)/2^96-((es.getD ((k:ℕ)+1) []).getD 0 0:ℝ)/2^96 := by
        rw [eZ,Int.cast_sub,sub_div,Int.cast_natCast,Int.cast_natCast]
      rw [e]
      have r1 := abs_le.mp r1
      have r2 := abs_le.mp r2
      simp only [Fin.coe_castSucc,Fin.val_succ] at r1 r2
      rw [abs_le]
      constructor <;> linarith [r1.1,r1.2,r2.1,r2.2]
    have a2 : |(eZ es k:ℝ)/2^96| ≤ 1 := by
      have e : (eZ es k:ℝ)/2^96 = ((es.getD (k:ℕ) []).getD 1 0:ℝ)/2^96-((es.getD ((k:ℕ)+1) []).getD 0 0:ℝ)/2^96 := by
        rw [eZ,Int.cast_sub,sub_div,Int.cast_natCast,Int.cast_natCast]
      have h1 := (G.small k.castSucc).2 1
      have h2 := (G.small k.succ).2 0
      simp only [Fin.coe_castSucc,Fin.val_succ] at h1 h2
      have h3 : (0:ℝ) ≤ ((es.getD (k:ℕ) []).getD 1 0:ℝ)/2^96 := by positivity
      have h4 : (0:ℝ) ≤ ((es.getD ((k:ℕ)+1) []).getD 0 0:ℝ)/2^96 := by positivity
      rw [e,abs_le]
      constructor <;> linarith
    have s1 : |(Sn cs (k+1):ℝ)/2^224-val430 (source430 (seam θ k))| ≤ 1e-60 := G.src k.succ.castSucc
    have s2 : |val430 (source430 (seam θ k))| ≤ 0.081 := by
      have hc : |phaseCut θ k.succ.castSucc| ≤ 50 := by
        have h := wide_phase_switch_motion G.ht k.succ.castSucc
        rw [Wits.Gaussian.V13.FixedPath.switch_zero] at h
        linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k.succ.castSucc) (Wits.Gaussian.V13.FixedPath.cutRef k.succ.castSucc)).trans h,Wits.Gaussian.V13.FixedPath.cut_radius k.succ.castSucc]
      have h1 := Wits.Gaussian.V13.FixedPath.phase_source hc
      rw [←ek2] at h1
      have h2 := abs_sub_abs_le_abs_sub (val430 (source430 (seam θ k))) (sourcePdf (seam θ k))
      have h3 : |sourcePdf (seam θ k)| ≤ 0.08 := by
        have h4 := CC_unit
        have h5 : Real.exp (-(seam θ k^2/50)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        rw [sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape,abs_of_nonneg (mul_nonneg (by linarith [h4.1]) (Real.exp_pos _).le)]
        exact (mul_le_mul (by linarith [h4.2.1] : uF'/5 ≤ 0.08) h5 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
      linarith
    have s3 : |(Sn cs (k+1):ℝ)/2^224| ≤ 0.0811 := by
      have := abs_sub_abs_le_abs_sub ((Sn cs (k+1):ℝ)/2^224) (val430 (source430 (seam θ k)))
      linarith
    obtain ⟨c1,c2⟩ := hR k
    have c3 : |(R (k+1):ℝ)/2^100| ≤ 4 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100),div_le_iff₀ (by positivity)]
      have : ((|R (k+1)|:ℤ):ℝ) ≤ 2^102 := by exact_mod_cast c2
      rw [Int.cast_abs] at this
      exact this.trans (by norm_num)
    have h1 := phase_width (cutSpeed θ k)
    have c4 : |(R (k+1):ℝ)/2^100-val430 (sf430 (cutSpeed θ k))| ≤ 8e-31 := by
      rw [abs_sub_comm] at h1
      refine (abs_sub_le _ (cutSpeed θ k) _).trans ?_
      linarith
    have c5 : |val430 (sf430 (cutSpeed θ k))| ≤ 4.1 := by
      rw [abs_sub_comm] at c4
      have := abs_sub_abs_le_abs_sub (val430 (sf430 (cutSpeed θ k))) ((R (k+1):ℝ)/2^100)
      linarith
    rw [reducedSeam]
    exact (three a1 s1 c4 a2 (s2.trans (by norm_num)) s3 c5).trans (by norm_num)
  have e : (FZ Zs qs cs gs es L R:ℝ)/2^420 = ∑ i : Fin 13, ∑ j : Fin 48, 2*(γ gs i j*w i j*((L i j:ℝ)/2^100))+∑ k : Fin 12, ((eZ es k:ℝ)/2^96)*((Sn cs (k+1):ℝ)/2^224)*((R (k+1):ℝ)/2^100) := by
    have g1 (i j : ℕ) : (gZ gs i j:ℝ) = γ gs i j*2^96 := by
      rw [gZ,γ,sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^96 ≠ 0),Int.cast_sub,Int.cast_natCast]
      norm_num
    rw [FZ,Int.cast_add,add_div,Int.cast_mul,sumZ_eq,sumZ_eq,Int.cast_sum,Int.cast_sum,←Fin.sum_univ_eq_sum_range (fun i => ((sumZ 48 fun j => gZ gs i j*((Wn Zs qs cs i j:ℤ)*L i j):ℤ):ℝ)) 13,
      ←Fin.sum_univ_eq_sum_range (fun k => ((eZ es k*((Sn cs (k+1):ℤ)*R (k+1)):ℤ):ℝ)) 12,sum_div,mul_sum,sum_div]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [sumZ_eq,Int.cast_sum,←Fin.sum_univ_eq_sum_range (fun j => ((gZ gs i j*((Wn Zs qs cs i j:ℤ)*L i j):ℤ):ℝ)) 48,mul_sum,sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul,Int.cast_mul,g1,Int.cast_natCast,hw,show (2:ℝ)^420 = 2^96*2^224*2^100 by norm_num]
      field_simp
      try ring
    · refine sum_congr rfl fun k _ => ?_
      rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,show (2:ℝ)^420 = 2^96*2^224*2^100 by norm_num]
      field_simp
      try ring
  have hB : |∑ i : Fin 13, ∑ j : Fin 48, 2*(γ gs i j*w i j*((L i j:ℝ)/2^100))-∑ i, ∑ j, reducedBody θ i j| ≤ 1.22e-23 := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 (i : Fin 13) : |∑ j : Fin 48, 2*(γ gs i j*w i j*((L i j:ℝ)/2^100))-∑ j, reducedBody θ i j| ≤ ∑ j, (1.2e-23*w i j+4e-58) := by
      rw [←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [reducedBody,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [body i j]
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num at wsum ⊢
    linarith
  have hE : |∑ k : Fin 12, ((eZ es k:ℝ)/2^96)*((Sn cs (k+1):ℝ)/2^224)*((R (k+1):ℝ)/2^100)-∑ k, reducedSeam θ k| ≤ 12*1e-24 := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1e-24) fun k _ => edge k).trans ?_)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  rw [force_exact,e]
  have hf := phase_width (reducedForce θ)
  rw [reducedForce] at hf ⊢
  have hf := abs_le.mp hf
  have hB := abs_le.mp hB
  have hE := abs_le.mp hE
  rw [abs_le]
  constructor <;> linarith [hf.1,hf.2,hB.1,hB.2,hE.1,hE.2]
end Bp
end
end
