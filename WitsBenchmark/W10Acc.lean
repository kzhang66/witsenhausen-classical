/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V21Seg
public import WitsBenchmark.E19RunAcc
@[expose] public section

/-! The accumulated entries of one cell in one pass over the compact totals, for all columns at once. The fields of the
stored packs are summed as natural numbers; the offsets of the digits are taken off at the end. -/
namespace W10.Acc
open W19 W19.Cube
set_option autoImplicit false
set_option Elab.async false

/-- Sums over packs `2^s*(a-2^23,u-offb,w,r)`: of `2^s*a`, `2^s*u`, `2^s`, `2^s*w`, `2^s*r`. -/
inductive S5 where
  | mk (a u t w r : ℕ) : S5
def S5.q (o : ℕ) : S5 → Q
  | .mk a u t w r => ⟨(a:ℤ)-8388608*t,(u:ℤ)-o*t,0,w,0,r⟩
/-- Add the lowest stored pack of `n`. -/
noncomputable def step (C : LayP) (n : ℕ) (A : S5) : S5 :=
  S5.rec (motive := fun _ => S5) (fun a u t w r => Bool.rec (motive := fun _ => S5)
    (S5.mk a u t w (Nat.add (Nat.mul (Nat.pow 2 (Nat.sub (Nat.land n 255) 128)) (Nat.land (Nat.shiftRight n 8) 255)) r))
    (S5.mk (Nat.add (Nat.mul (Nat.pow 2 (Nat.land n 255)) (Nat.land (Nat.shiftRight n 8) 16777215)) a)
      (Nat.add (Nat.mul (Nat.pow 2 (Nat.land n 255)) (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u => u)) u)
      (Nat.add (Nat.pow 2 (Nat.land n 255)) t)
      (Nat.add (Nat.mul (Nat.pow 2 (Nat.land n 255)) (Nat.land (Nat.shiftRight n 32) 65535)) w)
      (Nat.add (Nat.mul (Nat.pow 2 (Nat.land n 255)) (Nat.land (Nat.shiftRight n 48) 16777215)) r))
    (Nat.blt (Nat.land n 255) 128)) A
theorem step_q (C : LayP) (n : ℕ) (A : S5) : (step C n A).q C.offb = (packAt C n).add (A.q C.offb) := by
  obtain ⟨a,u,t,w,r⟩ := A
  cases h : Nat.blt (Nat.land n 255) 128
  · rw [W21.pack_drop C n h]
    unfold step
    simp only [h]
    simp [S5.q,Q.add]
  · rw [W21.pack_keep C n h]
    unfold step
    simp only [h]
    simp only [S5.q,Q.add,subZ_eq,mulZ_eq,Nat.add_eq,Nat.mul_eq,Q.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | rfl | (push_cast [Int.ofNat_eq_natCast]; ring)

/-- One stored number, a pack for every power. -/
noncomputable def addL (C : LayP) (l : List S5) : ℕ → List S5 :=
  List.rec (motive := fun _ => ℕ → List S5) (fun _ => []) (fun A _ ih n => step C n A :: sN (restAt C n) ih) l
theorem addL_q (C : LayP) : ∀ (l : List S5) (k n : ℕ), l.length ≤ k → (addL C l n).length = l.length ∧
    (addL C l n).map (S5.q C.offb) = List.zipWith Q.add (packs C k n) (l.map (S5.q C.offb))
  | [],k,n,_ => ⟨rfl,by simp [addL]⟩
  | A::l,0,n,h => absurd h (by simp)
  | A::l,k+1,n,h => by
    obtain ⟨h₁,h₂⟩ := addL_q C l k (restAt C n) (by simpa using h)
    have e : addL C (A::l) n = step C n A :: addL C l (restAt C n) := by
      show step C n A :: sN (restAt C n) (addL C l) = _
      rw [sN_eq]
    have e' : packs C (k+1) n = packAt C n :: packs C k (restAt C n) := rfl
    rw [e,e']
    exact ⟨by simp [h₁],by simp [h₂,step_q]⟩

/-- The sums of a column and its remainder. -/
inductive Co where
  | mk (s : List S5) (x : ℕ) : Co
noncomputable def hd {α : Type} (d : α) (l : List α) : α := List.rec (motive := fun _ => α) d (fun a _ _ => a) l
noncomputable def tl {α : Type} (l : List α) : List α := List.rec (motive := fun _ => List α) [] (fun _ l _ => l) l
theorem hd_eq {α : Type} (d : α) (l : List α) : hd d l = l.getD 0 d := by cases l <;> rfl
theorem tl_get {α : Type} (l : List α) (c : ℕ) : (tl l)[c]? = l[c+1]? := by cases l <;> simp [tl]
/-- What a segment adds to a column: the stored number `r` if there is one. -/
noncomputable def addO (C : LayP) (s : List S5) (r : Option ℕ) : List S5 := match r with
  | none => []
  | some n => addL C s n
/-- All columns. -/
noncomputable def addC (C : LayP) (st : List Co) : List ℕ → List ℕ → List Co :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List Co) (fun _ _ => []) (fun A _ ih r R =>
    Co.rec (motive := fun _ => Co) (fun s x => Co.mk (List.rec (motive := fun _ => List S5) [] (fun n _ _ => addL C s n) r) (Nat.add (hd 0 R) x)) A ::
      ih (tl r) (tl R)) st
theorem addC_get (C : LayP) : ∀ (st : List Co) (r R : List ℕ) (c : ℕ) (s : List S5) (x : ℕ), st[c]? = some ⟨s,x⟩ →
    (addC C st r R)[c]? = some ⟨addO C s r[c]?,R.getD c 0+x⟩
  | [],_,_,_,_,_,h => by simp at h
  | A::st,r,R,0,s,x,h => by
    have : A = ⟨s,x⟩ := by simpa using h
    subst this
    show some (Co.mk (List.rec (motive := fun _ => List S5) [] (fun n _ _ => addL C s n) r) (Nat.add (hd 0 R) x)) = _
    rw [hd_eq]
    cases r <;> rfl
  | A::st,r,R,c+1,s,x,h => by
    have h' : st[c]? = some ⟨s,x⟩ := by simpa using h
    have := addC_get C st (tl r) (tl R) c s x h'
    rw [tl_get,List.getD_eq_getElem?_getD,tl_get] at this
    rw [List.getD_eq_getElem?_getD,←this]
    rfl
theorem addC_len (C : LayP) : ∀ (st : List Co) (r R : List ℕ), (addC C st r R).length = st.length
  | [],_,_ => rfl
  | A::st,r,R => congrArg Nat.succ (addC_len C st (tl r) (tl R))

/-- The entries of cell `i`, if it is observed. -/
noncomputable def look {α : Type} (i : ℕ) (e : α) (k : List ℕ → List ℕ → α) (l : List ℕ) : List (List ℕ) → List (List ℕ) → α :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → α) (fun _ _ => e)
    (fun j _ ih T R => Bool.rec (motive := fun _ => α) (ih (tl T) (tl R)) (k (hd [] T) (hd [] R)) (Nat.beq j i)) l
theorem look_eq {α : Type} (i : ℕ) (e : α) (k : List ℕ → List ℕ → α) : ∀ (l : List ℕ) (T R : List (List ℕ)),
    look i e k l T R = bif l.contains i then k (T.getD (l.idxOf i) []) (R.getD (l.idxOf i) []) else e
  | [],_,_ => rfl
  | j::l,T,R => by
    show Bool.rec (motive := fun _ => α) (look i e k l (tl T) (tl R)) (k (hd [] T) (hd [] R)) (Nat.beq j i) = _
    by_cases h : j = i
    · subst h
      have : Nat.beq j j = true := Nat.beq_refl j
      rw [this,hd_eq,hd_eq]
      simp [List.idxOf_cons]
    · have : Nat.beq j i = false := by
        cases h' : Nat.beq j i
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h') h
      rw [this]
      show look i e k l (tl T) (tl R) = _
      rw [look_eq i e k l]
      have h₁ : (j::l).contains i = l.contains i := by
        rw [List.contains_cons]
        have : (i == j) = false := by simpa using fun h' => h h'.symm
        rw [this,Bool.false_or]
      have h₂ : (j::l).idxOf i = l.idxOf i+1 := by
        rw [List.idxOf_cons]
        have : (j == i) = false := by simpa using h
        rw [this]; rfl
      rw [h₁,h₂]
      simp only [List.getD_eq_getElem?_getD,tl_get]

/-- All segments, the last one first. -/
noncomputable def run {α : Type} (C : LayP) (i : ℕ) (st₀ : List Co) (l : List Seg) : List Lit → (List Co → ℕ → α) → α :=
  List.rec (motive := fun _ => List Lit → (List Co → ℕ → α) → α) (fun _ k => k st₀ 0) (fun g _ ih T k =>
    List.rec (motive := fun _ => α) (k st₀ 0) (fun t T _ => ih T fun st y =>
      look i (k st (Nat.add g.n y)) (fun r R => k (addC C st r R) y) g.site t.site t.rem) T) l
def init (U M : ℕ) : List Co := List.replicate U ⟨List.replicate M ⟨0,0,0,0,0⟩,0⟩

/-- The columns `F` are the ones of the state. -/
def Rel (o U M : ℕ) (st : List Co) (y : ℕ) (F : ℕ → List Q × ℕ × ℕ) : Prop :=
  ∀ c < U, ∃ s x, st[c]? = some ⟨s,x⟩ ∧ s.length ≤ M ∧ F c = (s.map (S5.q o),x,y)
theorem rel_init (o U M : ℕ) : Rel o U M (init U M) 0 (fun _ => (zeros M,0,0)) := by
  intro c hc
  refine ⟨_,_,by unfold init; rw [List.getElem?_replicate,if_pos hc],by simp,?_⟩
  have : zeros M = (List.replicate M (S5.mk 0 0 0 0 0)).map (S5.q o) := by
    rw [List.map_replicate]
    unfold zeros
    rw [List.map_const']
    simp [S5.q,zeroQ]
  rw [this]
theorem run_ok {α : Type} (C : LayP) (P : Panel) (i U : ℕ) : ∀ (l : List Seg) (T : List Lit), ∃ st y,
    (∀ k : List Co → ℕ → α, run C i (init U (P.MT+1)) l T k = k st y) ∧ st.length = U ∧
      Rel C.offb U (P.MT+1) st y (fun c => siteAcc P.MT i c l (T.map fun t => t.tot C P))
  | [],T => ⟨_,_,fun k => rfl,by simp [init],by cases T <;> exact rel_init _ _ _⟩
  | g::l,[] => ⟨_,_,fun k => rfl,by simp [init],rel_init _ _ _⟩
  | g::l,t::T => by
    obtain ⟨st,y,h₁,h₀,h₂⟩ := run_ok C P i U l T
    have e : ∀ k : List Co → ℕ → α, run C i (init U (P.MT+1)) (g::l) (t::T) k =
        look i (k st (Nat.add g.n y)) (fun r R => k (addC C st r R) y) g.site t.site t.rem := fun k =>
      (h₁ fun st y => look i (k st (Nat.add g.n y)) (fun r R => k (addC C st r R) y) g.site t.site t.rem)
    cases hc : g.site.contains i
    · refine ⟨st,g.n+y,fun k => by rw [e,look_eq,hc]; rfl,h₀,fun c hU => ?_⟩
      obtain ⟨s,x,a₁,a₂,a₃⟩ := h₂ c hU
      refine ⟨s,x,a₁,a₂,?_⟩
      beta_reduce at a₃ ⊢
      rw [List.map_cons,siteAcc,a₃,hc]
      rfl
    · refine ⟨addC C st (t.site.getD (g.site.idxOf i) []) (t.rem.getD (g.site.idxOf i) []),y,fun k => by rw [e,look_eq,hc]; rfl,
        (addC_len _ _ _ _).trans h₀,fun c hU => ?_⟩
      obtain ⟨s,x,a₁,a₂,a₃⟩ := h₂ c hU
      have b := addC_get C st (t.site.getD (g.site.idxOf i) []) (t.rem.getD (g.site.idxOf i) []) c s x a₁
      set r := t.site.getD (g.site.idxOf i) [] with hr
      have hq : (siteEntry (t.tot C P) g i c).1 = ((r[c]?).map fun n => packs C (P.MT+1) n).getD [] := by
        unfold siteEntry Lit.tot
        simp only [hr,List.getD_eq_getElem?_getD,List.getElem?_map]
        cases t.site[g.site.idxOf i]? with
        | none => simp
        | some v => simp
      have hx : (siteEntry (t.tot C P) g i c).2 = (t.rem.getD (g.site.idxOf i) []).getD c 0 := rfl
      refine ⟨_,_,b,?_,?_⟩
      · cases r[c]? with
        | none => exact Nat.zero_le _
        | some n => exact (addL_q C s _ n a₂).1.trans_le a₂
      · beta_reduce at a₃ ⊢
        rw [List.map_cons,siteAcc,a₃,hc]
        show (List.zipWith Q.add (siteEntry (t.tot C P) g i c).1 _,(siteEntry (t.tot C P) g i c).2+x,y) = _
        rw [hq,hx]
        cases r[c]? with
        | none => simp [addO]
        | some n =>
          show (List.zipWith Q.add (packs C (P.MT+1) n) _,_,_) = _
          rw [←(addL_q C s _ n a₂).2]
          rfl

/-! ### The test -/
noncomputable def eqS (o : ℕ) (A : S5) (q : Q) : Bool :=
  S5.rec (motive := fun _ => Bool) (fun a u t w r => Q.rec (motive := fun _ => Bool) (fun a' b' c' w' z' r' =>
    sN a fun a => sN u fun u => sN t fun t =>
    and (beqZ (subZ a (Nat.mul 8388608 t)) a') (and (beqZ (subZ u (Nat.mul o t)) b') (and (beqZ (Int.ofNat 0) c')
      (and (Nat.beq w w') (and (Nat.beq 0 z') (Nat.beq r r')))))) q) A
theorem eqS_ok {o : ℕ} {A : S5} {q : Q} (h : eqS o A q = true) : A.q o = q := by
  obtain ⟨a,u,t,w,r⟩ := A
  obtain ⟨a',b',c',w',z',r'⟩ := q
  have h' : (sN a fun a => sN u fun u => sN t fun t =>
    and (beqZ (subZ a (Nat.mul 8388608 t)) a') (and (beqZ (subZ u (Nat.mul o t)) b') (and (beqZ (Int.ofNat 0) c')
      (and (Nat.beq w w') (and (Nat.beq 0 z') (Nat.beq r r')))))) = true := h
  simp only [sN_eq,Bool.and_eq_true] at h'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h'
  have h₁ := beqZ_ok h₁
  have h₂ := beqZ_ok h₂
  have h₃ := beqZ_ok h₃
  rw [subZ_eq] at h₁ h₂
  have h₄ := Nat.eq_of_beq_eq_true h₄
  have h₅ := Nat.eq_of_beq_eq_true h₅
  have h₆ := Nat.eq_of_beq_eq_true h₆
  subst h₁ h₂ h₃ h₄ h₅ h₆
  simp [S5.q]
noncomputable def eqC (o y : ℕ) (A : Co) (B : List Q × ℕ × ℕ) : Bool :=
  Co.rec (motive := fun _ => Bool) (fun s x => Prod.rec (motive := fun _ => Bool) (fun l p => Prod.rec (motive := fun _ => Bool)
    (fun e f => and (allZ (eqS o) s l) (and (Nat.beq x e) (Nat.beq y f))) p) B) A
noncomputable def chkC (o y : ℕ) (B : ℕ → List Q × ℕ × ℕ) (st : List Co) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun A _ ih c => and (eqC o y A (B c)) (sN (Nat.succ c) ih)) st
theorem chkC_ok {o y : ℕ} {B : ℕ → List Q × ℕ × ℕ} : ∀ {st : List Co} {c₀ : ℕ}, chkC o y B st c₀ = true → ∀ c s x, st[c]? = some ⟨s,x⟩ →
    B (c₀+c) = (s.map (S5.q o),x,y)
  | [],_,_,_,_,_,h => by simp at h
  | A::st,c₀,h,c,s,x,hs => by
    have h' : (eqC o y A (B c₀) && sN (Nat.succ c₀) (chkC o y B st)) = true := h
    rw [Bool.and_eq_true,sN_eq] at h'
    cases c with
    | zero =>
      have : A = ⟨s,x⟩ := by simpa using hs
      subst this
      have h₁ : eqC o y ⟨s,x⟩ (B c₀) = true := h'.1
      rw [Nat.add_zero]
      revert h₁
      obtain ⟨l,e,f⟩ := B c₀
      intro h₁
      have h₁ : (allZ (eqS o) s l && (Nat.beq x e && Nat.beq y f)) = true := h₁
      rw [Bool.and_eq_true,Bool.and_eq_true] at h₁
      have h₂ := allZ_ok (R:=fun A q => S5.q o A = q) (fun _ _ => eqS_ok) h₁.1
      have h₃ : s.map (S5.q o) = l := forall₂_eq (List.forall₂_map_left_iff.mpr h₂)
      rw [h₃,Nat.eq_of_beq_eq_true h₁.2.1,Nat.eq_of_beq_eq_true h₁.2.2]
    | succ c =>
      have := chkC_ok h'.2 c s x (by simpa using hs)
      rw [←this]
      congr 1
      omega
/-- All columns of cell `i`, from the compact totals. -/
noncomputable def siteF (C : LayP) (MT U : ℕ) (segs : List Seg) (T : List Lit) (B : ℕ → List Q × ℕ × ℕ) (i : ℕ) : Bool :=
  run C i (init U (Nat.succ MT)) segs T fun st y => chkC C.offb y B st 0

theorem beqZ_rfl (a : ℤ) : beqZ a a = true := by cases a <;> exact Nat.beq_refl _
theorem beqQ_rfl (q : Q) : beqQ q q = true := by
  unfold beqQ
  simp only [beqZ_rfl,Bool.and_eq_true]
  exact ⟨trivial,trivial,trivial,Nat.beq_refl _,Nat.beq_refl _,Nat.beq_refl _⟩
theorem allZ_rfl {α : Type} {F : α → α → Bool} (hF : ∀ a, F a a = true) : ∀ l : List α, allZ F l l = true
  | [] => rfl
  | a::l => by
    show (F a a && allZ F l l) = true
    rw [hF,allZ_rfl hF l]; rfl
theorem allB_in {F : ℕ → Bool} : ∀ {n : ℕ}, (∀ c < n, F c = true) → allB F n = true
  | 0,_ => rfl
  | n+1,h => by
    show (F n && allB F n) = true
    rw [h n (Nat.lt_succ_self n),allB_in fun c hc => h c (Nat.lt_succ_of_lt hc)]; rfl
/-- **Soundness**: the fast test gives the test of `E19RunAcc`. -/
theorem siteF_ok {C : LayP} {P : Panel} {segs : List Seg} {T : List Lit} {Ts : List Total} {B : ℕ → List Q × ℕ × ℕ} {i : ℕ}
    (hT : Ts = T.map fun t => t.tot C P) (h : siteF C P.MT P.U segs T B i = true) : siteT P.MT P.U segs Ts B i = true := by
  subst hT
  obtain ⟨st,y,h₁,_,h₂⟩ := run_ok (α:=Bool) C P i P.U segs T
  have h' : chkC C.offb y B st 0 = true := (h₁ _).symm.trans h
  refine allB_in fun c hc => ?_
  obtain ⟨s,x,a₁,_,a₃⟩ := h₂ c hc
  have h₃ := chkC_ok h' c s x a₁
  rw [Nat.zero_add] at h₃
  beta_reduce at a₃ ⊢
  rw [siteK_eq,a₃,h₃,allZ_rfl beqQ_rfl,Nat.beq_refl,Nat.beq_refl]
  rfl
end W10.Acc
