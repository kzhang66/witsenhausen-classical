/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BpPure
public import WitsBenchmark.RWBpW
@[expose] public section

/-! The energy test of a nominal phase in natural numbers, in one pass over the nodes. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.P
open Finset
open Bp.W (Nd ND unc unc_eq wF wN we_eq nd_ok nd_len grow hd_g tl_g)
open Bp.N (PTest)
def G : ℕ := nat_lit 79228162514264337593543950336
def dG (h : ℕ) : ℕ := Nat.add (Nat.sub h G) (Nat.sub G h)
theorem dG_eq (h : ℕ) : ((dG h:ℕ):ℤ) = |(h:ℤ)-79228162514264337593543950336| := by
  have e : dG h = (h-79228162514264337593543950336)+(79228162514264337593543950336-h) := rfl
  rw [e]
  rcases abs_cases ((h:ℤ)-79228162514264337593543950336) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1] <;> omega
theorem wF_eq (c0 c1 L : ℕ) (n : Nd) : wF c0 c1 L n = wN c0 c1 L n := by unfold wF wN; rw [seqN_eq,we_eq]
def trm (w y : ℕ) : ℕ := (w+100000000)*(y+200000)^2
def row (N : List Nd) (c0 c1 L : ℕ) : List ℕ → ℕ → (List ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → (List ℕ → ℕ → Bool) → Bool) (fun g E k => k g E) (fun n _ ih g E k => unc g fun h t => seqN (Nat.add (dG h) (nat_lit 200000)) fun y =>
    seqN (Nat.add E (Nat.mul (Nat.add (wF c0 c1 L n) (nat_lit 100000000)) (Nat.mul y y))) fun E => ih t E k) N
theorem row_eq (N : List Nd) (c0 c1 L : ℕ) (g : List ℕ) (E : ℕ) (k : List ℕ → ℕ → Bool) :
    ∃ g' : List ℕ, row N c0 c1 L g E k = k g' (E+∑ j ∈ range N.length, trm (wN c0 c1 L (N.getD j default)) (dG (g.getD j 0))) ∧ ∀ i, g'.getD i 0 = g.getD (N.length+i) 0 := by
  induction N generalizing g E with
  | nil => exact ⟨g,by simp only [List.length_nil,range_zero,sum_empty,add_zero]; rfl,fun i => by rw [List.length_nil,Nat.zero_add]⟩
  | cons n N ih =>
    have h : row (n::N) c0 c1 L g E k = unc g fun h t => seqN (Nat.add (dG h) (nat_lit 200000)) fun y =>
      seqN (Nat.add E (Nat.mul (Nat.add (wF c0 c1 L n) (nat_lit 100000000)) (Nat.mul y y))) fun E => row N c0 c1 L t E k := rfl
    rw [h,unc_eq,seqN_eq,seqN_eq]
    obtain ⟨g',h1,h2⟩ := ih (tl g) (Nat.add E (Nat.mul (Nat.add (wF c0 c1 L n) (nat_lit 100000000)) (Nat.mul (Nat.add (dG (hd g)) (nat_lit 200000)) (Nat.add (dG (hd g)) (nat_lit 200000)))))
    refine ⟨g',?_,fun i => ?_⟩
    · rw [h1,List.length_cons,sum_range_succ',hd_g,wF_eq]
      simp only [List.getD_cons_succ,List.getD_cons_zero,tl_g]
      refine congrArg (k g') ?_
      show E+(wN c0 c1 L n+100000000)*((dG (g.getD 0 0)+200000)*(dG (g.getD 0 0)+200000))+_ = _
      rw [trm.eq_def (wN c0 c1 L n)]
      ring
    · rw [h2,tl_g,List.length_cons,show N.length+i+1 = N.length+1+i by omega]
def stp (b : Bool) (n : ℕ) : List ℕ → Bool := Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => b)
  (fun _ ih g => unc g fun h t => gd (Nat.ble (Nat.mul (dG h) (lit% 10^15)) (lit% 1139*2^96)) (ih t)) n
theorem stp_ok {b : Bool} {n : ℕ} {g : List ℕ} (h : stp b n g = true) : b = true ∧ ∀ i < n, dG (g.getD i 0)*10^15 ≤ 1139*2^96 := by
  induction n generalizing g with
  | zero => exact ⟨h,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    have e : stp b (n+1) g = unc g fun h t => gd (Nat.ble (Nat.mul (dG h) (lit% 10^15)) (lit% 1139*2^96)) (stp b n t) := rfl
    rw [e,unc_eq,gd_iff] at h
    obtain ⟨h1,h2⟩ := ih h.2
    refine ⟨h1,fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [←hd_g]
      have h3 := Nat.le_of_ble_eq_true h.1
      exact h3.trans (le_of_eq (by norm_num))
    | succ i => rw [←tl_g]; exact h2 i (by omega)
section
variable (cs : List ℕ) (gs : List (List ℕ))
def rowI (i E : ℕ) (k : ℕ → Bool) : Bool := seqN (cs.getD i 0) fun c0 => seqN (cs.getD (Nat.succ i) 0) fun c1 => seqN (Nat.sub c1 c0) fun L =>
  row ND c0 c1 L (gs.getD i []) E fun t E => stp (k E) (nat_lit 25) (tl (tl t))
def rows (n : ℕ) : ℕ → (ℕ → Bool) → Bool := Nat.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun E k => k E) (fun i ih E k => rowI cs gs i E fun E => ih E k) n
theorem nd75 : ∀ j : Fin 48, hd (tl (zs75.getD j [])) = (ND.getD j default).z := by decide +kernel
theorem rowI_ok {i E : ℕ} {k : ℕ → Bool} (h : rowI cs gs i E k = true) :
    k (E+∑ j ∈ range 48, trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0))) = true ∧ ∀ r < 25, dG ((gs.getD i []).getD (50+r) 0)*10^15 ≤ 1139*2^96 := by
  unfold rowI at h
  rw [seqN_eq,seqN_eq,seqN_eq] at h
  obtain ⟨g',h1,h2⟩ := row_eq ND (cs.getD i 0) (cs.getD (Nat.succ i) 0) (Nat.sub (cs.getD (Nat.succ i) 0) (cs.getD i 0)) (gs.getD i []) E fun t E => stp (k E) (nat_lit 25) (tl (tl t))
  rw [h1,nd_len] at h
  obtain ⟨h3,h4⟩ := stp_ok h
  rw [nd_len] at h2
  have hw : ∀ j ∈ range 48, trm (wN (cs.getD i 0) (cs.getD (Nat.succ i) 0) (Nat.sub (cs.getD (Nat.succ i) 0) (cs.getD i 0)) (ND.getD j default)) (dG ((gs.getD i []).getD j 0)) =
      trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0)) := fun j hj => by
    have h5 := nd75 ⟨j,mem_range.mp hj⟩
    have h6 := (nd_ok j (mem_range.mp hj)).2.1
    refine congrArg (trm · _) ?_
    unfold wN Wn
    rw [h6]
    show _ = wei (coor _ _ (zs75.getD j [])) _ _
    unfold coor
    rw [show hd (tl (zs75.getD j [])) = (ND.getD j default).z from h5]; rfl
  rw [sum_congr rfl hw] at h3
  refine ⟨h3,fun r hr => ?_⟩
  have h7 := h4 r hr
  rw [tl_g,tl_g,h2] at h7
  rw [show 50+r = 48+(r+1+1) by omega]; exact h7
theorem rows_ok (n : ℕ) {E : ℕ} {k : ℕ → Bool} (h : rows cs gs n E k = true) :
    k (E+∑ i ∈ range n, ∑ j ∈ range 48, trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0))) = true ∧ ∀ i < n, ∀ r < 25, dG ((gs.getD i []).getD (50+r) 0)*10^15 ≤ 1139*2^96 := by
  induction n generalizing E k with
  | zero => rw [range_zero,sum_empty,add_zero]; exact ⟨h,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    have h1 : rowI cs gs n E (fun E => rows cs gs n E k) = true := h
    obtain ⟨h2,h3⟩ := rowI_ok cs gs h1
    obtain ⟨h4,h5⟩ := ih h2
    rw [grow (fun i => ∑ j ∈ range 48, trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0)))]
    refine ⟨h4,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h6 | h6
    · exact h5 i h6
    · rw [h6]; exact h3
def test (es : List (List ℕ)) : Bool := rows cs gs 13 (nat_lit 0) fun E => gd (Nat.ble (Nat.mul E (lit% 10^32)) (lit% 299*2^416)) (decide (Bp.N.ED cs es*10^33 ≤ 147*2^416))
theorem test_ok {es : List (List ℕ)} (h : test cs gs es = true) : PTest cs gs es := by
  obtain ⟨h1,h2⟩ := rows_ok cs gs 13 h
  rw [gd_iff,decide_eq_true_eq,Nat.zero_add] at h1
  refine ⟨?_,h1.2,fun i k => ?_⟩
  · have h3 : (∑ i ∈ range 13, ∑ j ∈ range 48, trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0)))*10^32 ≤ 299*2^416 :=
      (le_of_eq (by norm_num)).trans ((Nat.le_of_ble_eq_true h1.1).trans (le_of_eq (by norm_num)))
    have h4 : Bp.N.EN zs75 cs gs = ((∑ i ∈ range 13, ∑ j ∈ range 48, trm (Wn zs75 qs48 cs i j) (dG ((gs.getD i []).getD j 0)):ℕ):ℤ) := by
      unfold Bp.N.EN
      simp only [sumZ_eq]
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold trm gZ
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_add,dG_eq]
      norm_num
    rw [h4]; exact_mod_cast h3
  · have h3 := h2 i i.2 k k.2
    unfold gZ
    rw [←dG_eq]; exact_mod_cast h3
end
end Bp.P
end
