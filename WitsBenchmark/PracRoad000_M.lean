/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCover



/- Source module: PracPanelVec -/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Wits.Gaussian.Local.Low.Probe.PV
/-- value at `X` and bound for the sum of the absolute values of the coefficients -/
structure R where
  v : Int
  m : Nat
structure FQ where
  n : List R
  d : Nat
def rz : R := ⟨Int.ofNat (nat_lit 0),nat_lit 0⟩
noncomputable def radd (a b : R) : R := R.rec (motive := fun _ => R) (fun v m => R.rec (motive := fun _ => R) (fun v' m' => ⟨Int.add v v',Nat.add m m'⟩) b) a
noncomputable def rmul (a b : R) : R := R.rec (motive := fun _ => R) (fun v m => R.rec (motive := fun _ => R) (fun v' m' => ⟨Int.mul v v',Nat.mul m m'⟩) b) a
noncomputable def rsc (c : Nat) (a : R) : R := R.rec (motive := fun _ => R) (fun v m => ⟨Int.mul (Int.ofNat c) v,Nat.mul c m⟩) a
noncomputable def rneg (a : R) : R := R.rec (motive := fun _ => R) (fun v m => ⟨Int.neg v,m⟩) a
noncomputable def addL (l : List R) : List R → List R :=
  List.rec (motive := fun _ => List R → List R) (fun q => q) (fun a p ih q => List.rec (motive := fun _ => List R) (a::p) (fun b q _ => radd a b::ih q) q) l
noncomputable def mapL (f : R → R) (l : List R) : List R := List.rec (motive := fun _ => List R) [] (fun a _ ih => f a::ih) l
noncomputable def prodL (p q : List R) : List R := List.rec (motive := fun _ => List R) [] (fun a _ ih => addL (mapL (rmul a) q) (rz::ih)) p
noncomputable def len (l : List R) : Nat := List.rec (motive := fun _ => Nat) (nat_lit 0) (fun _ _ n => Nat.succ n) l
noncomputable def addF (x y : FQ) : FQ := FQ.rec (motive := fun _ => FQ) (fun n d => FQ.rec (motive := fun _ => FQ) (fun n' d' =>
  Bool.rec (motive := fun _ => FQ) ⟨addL (mapL (rsc d') n) (mapL (rsc d) n'),Nat.mul d d'⟩ ⟨addL n n',d⟩ (Nat.beq d d')) y) x
noncomputable def mulF (x y : FQ) : FQ := FQ.rec (motive := fun _ => FQ) (fun n d => FQ.rec (motive := fun _ => FQ) (fun n' d' => ⟨prodL n n',Nat.mul d d'⟩) y) x
noncomputable def negF (x : FQ) : FQ := FQ.rec (motive := fun _ => FQ) (fun n d => ⟨mapL rneg n,d⟩) x
noncomputable def subF (x y : FQ) : FQ := addF x (negF y)
noncomputable def divF (x : FQ) (s : Nat) : FQ := FQ.rec (motive := fun _ => FQ) (fun n d => ⟨n,Nat.mul d s⟩) x
def cstF (n : Nat) : FQ := ⟨[⟨Int.ofNat n,n⟩],nat_lit 1⟩
def valF (n : Nat) : FQ := ⟨[⟨Int.ofNat n,n⟩],nat_lit 1000000⟩
def zF : FQ := ⟨[rz,⟨Int.ofNat (nat_lit 1),nat_lit 1⟩],nat_lit 1⟩
def oneF : FQ := cstF (nat_lit 1)
noncomputable def rawF (D : R) (s : Nat) (l : List R) : Nat → R → R → R :=
  List.rec (motive := fun _ => Nat → R → R → R) (fun _ _ _ => rz) (fun p t ih n u v =>
    radd (rsc (Nat.pow s (len t)) (rmul p u)) (ih (Nat.succ n) v (radd (rmul D v) (rsc (Nat.mul (Nat.mul (Nat.succ n) s) s) u)))) l
noncomputable def momF (x : FQ) (a : R) (s : Nat) : FQ := FQ.rec (motive := fun _ => FQ) (fun n d =>
  ⟨[rawF a s n (nat_lit 0) ⟨Int.ofNat (nat_lit 1),nat_lit 1⟩ a],Nat.mul d (Nat.pow s (Nat.pred (len n)))⟩) x

/-! ### Relation to the lists -/
def pE (X : Int) : P → Int
  | [] => 0
  | a::p => a+X*pE X p
def RR (X : Int) (p : P) (r : R) : Prop := pE X p = r.v ∧ absMass p ≤ r.m
inductive LL (X : Int) : B → List R → Prop
  | nil : LL X [] []
  | cons {p : P} {r : R} {b : B} {l : List R} (h : RR X p r) (t : LL X b l) : LL X (p::b) (r::l)
def Rep (X : Int) (q : Q) (f : FQ) : Prop := LL X q.num f.n ∧ den q = f.d
variable {X : Int}
theorem pE_plus : ∀ p q, pE X (plus p q) = pE X p+pE X q
  | [],q => by simp [plus,pE]
  | a::p,[] => by simp [plus,pE]
  | a::p,b::q => by simp only [plus,pE,pE_plus p q]; grind
theorem pE_scale (a : Int) : ∀ p, pE X (scale a p) = a*pE X p
  | [] => by simp [scale,pE]
  | b::p => by simp only [scale,pE,pE_scale a p]; grind
theorem pE_times : ∀ p q, pE X (times p q) = pE X p*pE X q
  | [],q => by simp [times,pE]
  | a::p,q => by simp only [times,pE,pE_plus,pE_scale,pE_times p q]; grind
theorem am_plus : ∀ p q, absMass (plus p q) ≤ absMass p+absMass q
  | [],q => by simp [plus,absMass]
  | a::p,[] => by simp [plus,absMass]
  | a::p,b::q => by simp only [plus,absMass]; have := am_plus p q; omega
theorem am_scale (a : Int) : ∀ p, absMass (scale a p) = a.natAbs*absMass p
  | [] => by simp [scale,absMass]
  | b::p => by simp only [scale,absMass,am_scale a p,Int.natAbs_mul,Nat.mul_add]
theorem am_times : ∀ p q, absMass (times p q) ≤ absMass p*absMass q
  | [],q => by simp [times,absMass]
  | a::p,q => by
    simp only [times,absMass,Nat.add_mul]
    have h₁ := am_plus (scale a q) (0::times p q)
    have h₂ := am_times p q
    rw [am_scale] at h₁
    simp only [absMass] at h₁
    omega
theorem rr_nil : RR X [] rz := ⟨rfl,Nat.le_refl _⟩
theorem rr_add {p q : P} {a b : R} (h : RR X p a) (h' : RR X q b) : RR X (plus p q) (radd a b) :=
  ⟨(pE_plus p q).trans (by rw [h.1,h'.1]; rfl),Nat.le_trans (am_plus p q) (Nat.add_le_add h.2 h'.2)⟩
theorem rr_mul {p q : P} {a b : R} (h : RR X p a) (h' : RR X q b) : RR X (times p q) (rmul a b) :=
  ⟨(pE_times p q).trans (by rw [h.1,h'.1]; rfl),Nat.le_trans (am_times p q) (Nat.mul_le_mul h.2 h'.2)⟩
theorem rr_sc {p : P} {a : R} (c : Nat) (h : RR X p a) : RR X (scale (Int.ofNat c) p) (rsc c a) :=
  ⟨(pE_scale _ p).trans (by rw [h.1]; rfl),by rw [am_scale]; exact Nat.mul_le_mul_left c h.2⟩
theorem rr_neg {p : P} {a : R} (h : RR X p a) : RR X (scale (-1) p) (rneg a) :=
  ⟨(pE_scale _ p).trans (by rw [h.1]; show -1*a.v = -a.v; omega),by rw [am_scale]; show 1*absMass p ≤ a.m; have := h.2; omega⟩
theorem ll_add {b : B} {l : List R} (h : LL X b l) : ∀ {b' l'}, LL X b' l' → LL X (bplus b b') (addL l l') := by
  induction h with
  | nil => intro b' l' h'; cases b' <;> exact h'
  | cons h t ih =>
    intro b' l' h'
    cases h' with
    | nil => exact .cons h t
    | cons k s => exact .cons (rr_add h k) (ih s)
theorem ll_map {b : B} {l : List R} {f : P → P} {g : R → R} {F : B → B} (hF : F [] = []) (hF' : ∀ p b, F (p::b) = f p::F b) (hf : ∀ p r, RR X p r → RR X (f p) (g r))
    (h : LL X b l) : LL X (F b) (mapL g l) := by
  induction h with
  | nil => rw [hF]; exact .nil
  | cons h t ih => rw [hF']; exact .cons (hf _ _ h) ih
theorem ll_stretch {b : B} {l : List R} (c : Nat) (h : LL X b l) : LL X (stretch (Int.ofNat c) b) (mapL (rsc c) l) :=
  ll_map (f := scale (Int.ofNat c)) rfl (fun _ _ => rfl) (fun _ _ => rr_sc c) h
theorem ll_neg {b : B} {l : List R} (h : LL X b l) : LL X (stretch (-1) b) (mapL rneg l) := ll_map (f := scale (-1)) rfl (fun _ _ => rfl) (fun _ _ => rr_neg) h
theorem ll_lift {a : P} {r : R} {b : B} {l : List R} (ha : RR X a r) (h : LL X b l) : LL X (liftP a b) (mapL (rmul r) l) :=
  ll_map (f := times a) rfl (fun _ _ => rfl) (fun _ _ => rr_mul ha) h
theorem ll_prod {b b' : B} {l l' : List R} (h : LL X b l) (h' : LL X b' l') : LL X (prodB b b') (prodL l l') := by
  induction h with
  | nil => exact .nil
  | cons h t ih => exact ll_add (ll_lift h h') (.cons rr_nil ih)
theorem ll_len {b : B} {l : List R} (h : LL X b l) : b.length = len l := by
  induction h with
  | nil => rfl
  | cons h t ih => exact congrArg Nat.succ ih
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem den_pred {a : Nat} (n : B) (h : 0 < a) : den ⟨n,a-1⟩ = a := by show a-1+1 = a; omega
theorem den_pos (x : Q) : 0 < den x := Nat.succ_pos _
theorem rep_add {x y : Q} {a b : FQ} (h : Rep X x a) (h' : Rep X y b) : Rep X (x+y) (addF a b) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := h'
  show Rep X (plusQ x y) (Bool.rec (motive := fun _ => FQ) ⟨addL (mapL (rsc b.d) a.n) (mapL (rsc a.d) b.n),Nat.mul a.d b.d⟩ ⟨addL a.n b.n,a.d⟩ (Nat.beq a.d b.d))
  rw [← h₂,← k₂]
  unfold plusQ
  by_cases e : den x = den y
  · rw [if_pos e,show Nat.beq (den x) (den y) = true from beq_iff.mpr e]
    exact ⟨ll_add h₁ k₁,rfl⟩
  · rw [if_neg e,show Nat.beq (den x) (den y) = false from by rw [Bool.eq_false_iff]; exact fun h => e (beq_iff.mp h)]
    exact ⟨ll_add (ll_stretch _ h₁) (ll_stretch _ k₁),den_pred _ (Nat.mul_pos (den_pos x) (den_pos y))⟩
theorem rep_mul {x y : Q} {a b : FQ} (h : Rep X x a) (h' : Rep X y b) : Rep X (x*y) (mulF a b) := by
  refine ⟨ll_prod h.1 h'.1,(den_pred _ (Nat.mul_pos (den_pos x) (den_pos y))).trans ?_⟩
  rw [h.2,h'.2]; rfl
theorem rep_neg {x : Q} {a : FQ} (h : Rep X x a) : Rep X (-x) (negF a) := ⟨ll_neg h.1,h.2⟩
theorem rep_sub {x y : Q} {a b : FQ} (h : Rep X x a) (h' : Rep X y b) : Rep X (x-y) (subF a b) := rep_add h (rep_neg h')
theorem rep_dbl {x : Q} {a : FQ} (h : Rep X x a) : Rep X (dbl x) (addF a a) := rep_add h h
theorem rep_sqr {x : Q} {a : FQ} (h : Rep X x a) : Rep X (sqr x) (mulF a a) := rep_mul h h
theorem rep_div {x : Q} {a : FQ} (s : Nat) (h : Rep X x a) : Rep X (divideQ x s) (divF a (Nat.succ s)) :=
  ⟨h.1,(den_pred _ (Nat.mul_pos (den_pos x) (Nat.succ_pos s))).trans (by rw [h.2]; rfl)⟩
theorem rr_one (a : Int) : RR X [a] ⟨a,a.natAbs⟩ := ⟨by show a+X*0 = a; rw [Int.mul_zero,Int.add_zero],Nat.le_refl _⟩
theorem rep_cst (n : Nat) : Rep X (constQ (Int.ofNat n)) (cstF n) := ⟨.cons (rr_one _) .nil,rfl⟩
theorem rep_one : Rep X unity oneF := rep_cst 1
theorem lit_den {x : Q} {s D : Nat} (hx : x.pred = 0) (h : s+1 = D) : den (divideQ x s) = D := by
  rw [← h]; unfold divideQ den; rw [hx]; simp only [Nat.zero_add,Nat.one_mul,Nat.add_sub_cancel]
theorem S1 : S-1+1 = 2000000 := by decide +kernel
theorem rep_val (n : Nat) : Rep X (val n) (valF n) := ⟨.cons (rr_one _) .nil,lit_den (D := 1000000) rfl (by decide +kernel)⟩
theorem rep_z : Rep X varZ zF := ⟨.cons rr_nil (.cons (rr_one _) .nil),rfl⟩
theorem rr_raw {D : P} {D' : R} (hD : RR X D D') (s : Nat) {b : B} {l : List R} (h : LL X b l) : ∀ n {u v : P} {u' v' : R}, RR X u u' → RR X v v' →
    RR X (raw D s b n u v) (rawF D' s l n u' v') := by
  induction h with
  | nil => intro n u v u' v' _ _; exact rr_nil
  | @cons p r b l h t ih =>
    intro n u v u' v' hu hv
    show RR X (plus (scale (Int.ofNat (s^b.length)) (times p u)) (raw D s b (n+1) v (plus (times D v) (scale (Int.ofNat ((n+1)*s*s)) u)))) _
    rw [ll_len t]
    exact rr_add (rr_sc _ (rr_mul h hu)) (ih _ hv (rr_add (rr_mul hD hv) (rr_sc _ hu)))
theorem rep_mom {x : Q} {a : FQ} {p : P} {r : R} {s t : Nat} (hs : s+1 = t) (h : Rep X x a) (hp : RR X p r) : Rep X (fastMoment x p s) (momF a r t) := by
  subst hs
  refine ⟨.cons (rr_raw hp (s+1) h.1 0 (rr_one 1) hp) .nil,(den_pred _ (Nat.mul_pos (den_pos x) (Nat.pow_pos (Nat.succ_pos s)))).trans ?_⟩
  rw [h.2,ll_len h.1]; rfl

/-! ### The certificate -/
noncomputable def deltaF (X : Nat) (v : Data) : R := Data.rec (motive := fun _ => R) (fun l r _ _ _ _ _ _ _ =>
  ⟨Int.ofNat (Nat.add (Nat.add l r) (Nat.mul X (Nat.sub r l))),Nat.add (Nat.add l r) (Nat.sub r l)⟩) v
noncomputable def polF (p : P) : List R := List.rec (motive := fun _ => List R) [] (fun a _ ih => ⟨a,Int.natAbs a⟩::ih) p
noncomputable def totF (_u gap p em : FQ) (w : R) (c a b g h dem : FQ) : FQ :=
  (fun b' h' => subF (mulF (addF (addF
      (momF (subF (mulF c (subF (mulF a (mulF p p)) ((fun x => addF x x) (mulF b p)))) (mulF b' b')) rz (nat_lit 1))
      (momF (subF (mulF c (subF (mulF g (mulF p p)) ((fun x => addF x x) (mulF h p)))) ((fun x => addF x x) (mulF b' h'))) w (nat_lit 2000000))) dem) gap)
    (mulF (momF (mulF h' h') (rsc (nat_lit 2) w) (nat_lit 2000000)) em)) (subF b (mulF a p)) (subF h (mulF g p))
noncomputable def markF (v : Data) : FQ := ⟨polF v.pol,nat_lit 100000000000000000000000000000000000000⟩
def wideF (n : Nat) : FQ := ⟨[⟨Int.ofNat n,n⟩],nat_lit 1000000000⟩
def midF (v : Data) : FQ := ⟨[⟨Int.ofNat (Nat.add v.left v.right),Nat.add v.left v.right⟩],nat_lit 2000000⟩
noncomputable def argF (X : Nat) (v : Data) : FQ := ⟨[deltaF X v],nat_lit 2000000⟩
noncomputable def gapF (X : Nat) (v : Data) : FQ := subF (addF oneF (mulF (midF v) (midF v))) (mulF (argF X v) (argF X v))
noncomputable def curveF (X : Nat) (v : Data) (rho src : Nat) : FQ :=
  (fun d t l c => totF oneF (gapF X v) (markF v) (wideF v.expMid) (rneg (deltaF X v)) c
    (addF (divF (subF (mulF zF zF) oneF) (nat_lit 2)) (mulF t zF)) (addF zF t) l (negF (mulF l d))
    (mulF c (subF (subF (addF oneF (mulF l (subF (mulF d d) (valF rho)))) (mulF (mulF (valF (nat_lit 80000)) t) (subF (valF src) d))) (valF (nat_lit 31600)))))
    (argF X v) (valF v.tilt) (valF v.ell) (valF v.base)
noncomputable def shiftF (X : Nat) (v : Data) (rho : Nat) (goal : FQ) : FQ :=
  (fun d t l m c => (fun k r => totF oneF (gapF X v) (markF v) (wideF v.expMid) (deltaF X v) (mulF d c)
    (mulF d (subF l (mulF t zF))) (negF (mulF t d)) (addF k r) (mulF d (addF oneF r))
    (mulF c (subF (mulF (mulF d d) (subF (subF (mulF (mulF (valF (nat_lit 1040000)) d) (addF oneF m)) (mulF l (valF rho))) (mulF (valF (nat_lit 80000)) goal)))
      (mulF (mulF d k) (valF rho))))) (subF oneF m) (mulF (mulF d m) (subF zF d)))
    (argF X v) (valF v.tilt) (valF v.ell) (valF v.mix) (valF v.base)
theorem rep_arg (X : Nat) (v : Data) : Rep (Int.ofNat X) (arg v) (argF X v) := by
  refine ⟨.cons ⟨?_,?_⟩ .nil,lit_den rfl S1⟩
  · show Int.ofNat (v.left+v.right)+Int.ofNat X*(Int.ofNat (v.right-v.left)+Int.ofNat X*0) = Int.ofNat ((v.left+v.right)+X*(v.right-v.left))
    rw [Int.mul_zero,Int.add_zero]; exact ((Int.natCast_add _ _).trans (congrArg (fun z => ((v.left+v.right:Nat):Int)+z) (Int.natCast_mul _ _))).symm
  · exact Nat.le_refl _
theorem rr_delta (X : Nat) (v : Data) : RR (Int.ofNat X) (delta v) (deltaF X v) := by
  have := (rep_arg X v).1
  cases this with | cons h _ => exact h
theorem rep_mark (v : Data) : Rep X (marker v) (markF v) := by
  refine ⟨?_,lit_den (D := 100000000000000000000000000000000000000) rfl (by decide +kernel)⟩
  show LL X (v.pol.map fun x => [x]) (polF v.pol)
  induction v.pol with
  | nil => exact .nil
  | cons a p ih => exact .cons (rr_one a) ih
theorem rep_wide (n : Nat) : Rep X (wide n) (wideF n) := ⟨.cons (rr_one _) .nil,lit_den (D := 1000000000) rfl (by decide +kernel)⟩
theorem rep_mid (v : Data) : Rep X (mid v) (midF v) := ⟨.cons (rr_one _) .nil,lit_den rfl S1⟩
theorem rep_gap (X : Nat) (v : Data) : Rep (Int.ofNat X) (unitGap v) (gapF X v) :=
  rep_sub (rep_add rep_one (rep_sqr (rep_mid v))) (rep_sqr (rep_arg X v))
theorem rep_tot {Y : Nat} {v : Data} {rev : Bool} {c a b g h dem : Q} {c' a' b' g' h' dem' : FQ} {w : R} (hw : RR (Int.ofNat Y) (offset v rev) w)
    (hc : Rep (Int.ofNat Y) c c') (ha : Rep (Int.ofNat Y) a a') (hb : Rep (Int.ofNat Y) b b') (hg : Rep (Int.ofNat Y) g g') (hh : Rep (Int.ofNat Y) h h') (hd : Rep (Int.ofNat Y) dem dem') :
    Rep (Int.ofNat Y) (fastTotal v rev c a b g h dem) (totF oneF (gapF Y v) (markF v) (wideF v.expMid) w c' a' b' g' h' dem') := by
  have p := rep_mark (X := Int.ofNat Y) v
  have b₁ := rep_sub hb (rep_mul ha p)
  have h₁ := rep_sub hh (rep_mul hg p)
  exact rep_sub (rep_mul (rep_add (rep_add
    (rep_mom (Nat.zero_add 1) (rep_sub (rep_mul hc (rep_sub (rep_mul ha (rep_sqr p)) (rep_dbl (rep_mul hb p)))) (rep_sqr b₁)) rr_nil)
    (rep_mom S1 (rep_sub (rep_mul hc (rep_sub (rep_mul hg (rep_sqr p)) (rep_dbl (rep_mul hh p)))) (rep_dbl (rep_mul b₁ h₁))) hw)) hd) (rep_gap Y v))
    (rep_mul (rep_mom S1 (rep_sqr h₁) (rr_sc 2 hw)) (rep_wide _))
theorem rep_curve (Y : Nat) (v : Data) (rho src : Nat) : Rep (Int.ofNat Y) (fastCurve v rho src) (curveF Y v rho src) := by
  have d := rep_arg Y v
  have t := rep_val (X := Int.ofNat Y) v.tilt
  have l := rep_val (X := Int.ofNat Y) v.ell
  have c := rep_val (X := Int.ofNat Y) v.base
  exact rep_tot (rev := true) (rr_neg (rr_delta Y v)) c (rep_add (rep_div 1 (rep_sub (rep_sqr rep_z) rep_one)) (rep_mul t rep_z)) (rep_add rep_z t) l (rep_neg (rep_mul l d))
    (rep_mul c (rep_sub (rep_sub (rep_add rep_one (rep_mul l (rep_sub (rep_sqr d) (rep_val rho)))) (rep_mul (rep_mul (rep_val 80000) t) (rep_sub (rep_val src) d))) (rep_val 31600)))
theorem rep_shift (Y : Nat) (v : Data) (rho : Nat) {goal : Q} {g : FQ} (hg : Rep (Int.ofNat Y) goal g) : Rep (Int.ofNat Y) (fastShift v rho goal) (shiftF Y v rho g) := by
  have d := rep_arg Y v
  have t := rep_val (X := Int.ofNat Y) v.tilt
  have l := rep_val (X := Int.ofNat Y) v.ell
  have m := rep_val (X := Int.ofNat Y) v.mix
  have c := rep_val (X := Int.ofNat Y) v.base
  have k := rep_sub rep_one m
  have r := rep_mul (rep_mul d m) (rep_sub rep_z d)
  exact rep_tot (rev := false) (rr_delta Y v) (rep_mul d c) (rep_mul d (rep_sub l (rep_mul t rep_z))) (rep_neg (rep_mul t d)) (rep_add k r) (rep_mul d (rep_add rep_one r))
    (rep_mul c (rep_sub (rep_mul (rep_sqr d) (rep_sub (rep_sub (rep_mul (rep_mul (rep_val 1040000) d) (rep_add rep_one m)) (rep_mul l (rep_val rho))) (rep_mul (rep_val 80000) hg)))
      (rep_mul (rep_mul d k) (rep_val rho))))

/-! ### The sign -/
/-- `h (1+X+...+X^(n-1))` -/
noncomputable def hsum (X h n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun _ ih => Nat.add h (Nat.mul X ih)) n
/-- the first digits of `N` minus `h`: the sum of the absolute values plus `a` is below `t` -/
noncomputable def digT (W M h n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun N a t => Bool.rec false (Nat.blt a t) (Nat.beq N 0))
    (fun _ ih N a t => (fun d => ih (Nat.shiftRight N W) (Nat.add a (Nat.add (Nat.sub d h) (Nat.sub h d))) t) (Nat.land N M)) n
noncomputable def posR (W n : Nat) (r : R) : Bool := R.rec (motive := fun _ => Bool) (fun v m => (fun X h =>
  Bool.rec false (Int.rec (motive := fun _ => Bool) (fun N => (fun M => digT W M h n (Nat.shiftRight N W) (nat_lit 0) (Nat.sub (Nat.land N M) h)) (Nat.pred X)) (fun _ => false)
    (Int.add v (Int.ofNat (hsum X h (Nat.succ n))))) (Nat.blt m h)) (Nat.pow 2 W) (Nat.pow 2 (Nat.pred W))) r
noncomputable def posF (W n : Nat) (f : FQ) : Bool := FQ.rec (motive := fun _ => Bool) (fun l _ => List.rec (motive := fun _ => Bool) false (fun r t _ =>
  List.rec (motive := fun _ => Bool) (posR W n r) (fun _ _ _ => false) t) l) f
theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by unfold Nat.blt; rw [Nat.ble_eq]; exact Iff.rfl
theorem pE_zero (h : Nat) (hX : (h:Int) < X) : ∀ p, absMass p < h → pE X p = 0 → absMass p = 0
  | [],_,_ => rfl
  | a::p,hm,e => by
    simp only [absMass] at hm ⊢
    simp only [pE] at e
    have hz : pE X p = 0 := by
      apply Classical.byContradiction; intro hn
      have : X ≤ (X*pE X p).natAbs := by
        rw [Int.natAbs_mul]
        have h₁ : 1 ≤ (pE X p).natAbs := by omega
        have := Nat.mul_le_mul_left X.natAbs h₁
        omega
      omega
    rw [hz,Int.mul_zero] at e
    have := pE_zero h hX p (by omega) hz
    omega
theorem dig_step {X h N : Nat} {a V : Int} (hX : X = 2*h) (ha : a.natAbs < h) (e : (N:Int) = a+X*V+h) : ((N%X:Nat):Int) = a+h ∧ ((N/X:Nat):Int) = V := by
  have hp : (0:Int) < X := by omega
  have e' : (N:Int) = (a+h)+X*V := by omega
  constructor
  · rw [Int.natCast_emod,e',Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [Int.natCast_ediv,e',Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]
theorem digT_ok {W h : Nat} (hW : 2^W = 2*h) (h0 : 0 < h) (n : Nat) : ∀ (p : P) (N a t : Nat), absMass p < h → (N:Int) = pE (2^W:Nat) p+hsum (2^W) h n →
    digT W (2^W-1) h n N a t = true → a+absMass p < t := by
  induction n with
  | zero =>
    intro p N a t hm e hd
    replace hd : (Bool.rec false (Nat.blt a t) (Nat.beq N 0) : Bool) = true := hd
    cases hN : Nat.beq N 0 with
    | false => rw [hN] at hd; cases hd
    | true =>
      rw [hN] at hd
      rw [beq_iff] at hN
      have := pE_zero (X := ((2^W:Nat):Int)) h (by omega) p hm (by rw [hN] at e; replace e : ((0:Nat):Int) = pE ((2^W:Nat):Int) p+((0:Nat):Int) := e; omega)
      rw [this]; exact blt_iff.mp hd
  | succ n ih =>
    intro p N a t hm e hd
    replace hd : digT W (2^W-1) h n (N >>> W) (a+((N &&& (2^W-1))-h+(h-(N &&& (2^W-1))))) t = true := hd
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at hd
    replace e : (N:Int) = pE (2^W:Nat) p+((h+2^W*hsum (2^W) h n:Nat):Int) := e
    rw [Int.natCast_add,Int.natCast_mul] at e
    match p,hm,e with
    | [],hm,e =>
      have ⟨h₁,h₂⟩ := dig_step (N := N) (a := 0) (V := hsum (2^W) h n) hW (by omega) (by rw [e]; simp only [pE]; omega)
      have := ih [] (N/2^W) _ t hm (by rw [h₂]; simp only [pE]; omega) hd
      simp only [absMass] at this ⊢; omega
    | x::p,hm,e =>
      simp only [absMass] at hm
      simp only [pE] at e
      have ⟨h₁,h₂⟩ := dig_step (N := N) (a := x) (V := pE (2^W:Nat) p+hsum (2^W) h n) hW (by omega) (by rw [e,Int.mul_add]; omega)
      have := ih p (N/2^W) _ t (by omega) h₂ hd
      simp only [absMass]; omega
theorem posR_ok {W n : Nat} (hW : 0 < W) {p : P} {r : R} (hr : RR (Int.ofNat (2^W)) p r) (h : posR W n r = true) : ∃ x xs, p = x::xs ∧ Int.ofNat (absMass xs) < x := by
  obtain ⟨v,m⟩ := r
  obtain ⟨e,hm⟩ := hr
  simp only at e hm
  replace h : (Bool.rec false (Int.rec (motive := fun _ => Bool) (fun N => digT W (2^W-1) (2^(W-1)) n (N >>> W) 0 ((N &&& (2^W-1))-2^(W-1))) (fun _ => false)
    (Int.add v (Int.ofNat (hsum (2^W) (2^(W-1)) (n+1))))) (Nat.blt m (2^(W-1))) : Bool) = true := h
  have h2 : 2^W = 2*2^(W-1) := by obtain ⟨U,rfl⟩ : ∃ U, W = U+1 := ⟨W-1,by omega⟩; rw [Nat.add_sub_cancel,Nat.pow_succ,Nat.mul_comm]
  have h0 : 0 < 2^(W-1) := Nat.pow_pos (by decide)
  cases hb : Nat.blt m (2^(W-1)) with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    rw [blt_iff] at hb
    generalize hN : Int.add v (Int.ofNat (hsum (2^W) (2^(W-1)) (n+1))) = N at h
    cases N with
    | negSucc _ => cases h
    | ofNat N =>
      replace h : digT W (2^W-1) (2^(W-1)) n (N >>> W) 0 ((N &&& (2^W-1))-2^(W-1)) = true := h
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h
      replace hN : v+((2^(W-1)+2^W*hsum (2^W) (2^(W-1)) n:Nat):Int) = (N:Int) := hN
      rw [Int.natCast_add,Int.natCast_mul] at hN
      replace e : pE ((2^W:Nat):Int) p = v := e
      match p,hm,e with
      | [],_,e =>
        simp only [pE] at e
        have ⟨h₁,h₂⟩ := dig_step (N := N) (a := 0) (V := hsum (2^W) (2^(W-1)) n) h2 (by omega) (by rw [← hN]; omega)
        have := digT_ok h2 h0 n [] (N/2^W) 0 _ (by simp only [absMass]; exact h0) (by rw [h₂]; simp only [pE]; omega) h
        omega
      | x::xs,hm,e =>
        simp only [absMass] at hm
        simp only [pE] at e
        have ⟨h₁,h₂⟩ := dig_step (N := N) (a := x) (V := pE (2^W:Nat) xs+hsum (2^W) (2^(W-1)) n) h2 (by omega) (by rw [← hN,← e,Int.mul_add]; omega)
        have := digT_ok h2 h0 n xs (N/2^W) 0 _ (by omega) h₂ h
        refine ⟨x,xs,rfl,?_⟩
        show ((absMass xs:Nat):Int) < x
        omega
theorem posF_ok {W n : Nat} (hW : 0 < W) {q : Q} {f : FQ} (hq : Rep (Int.ofNat (2^W)) q f) (h : posF W n f = true) : pos q = true := by
  obtain ⟨num,pr⟩ := q
  obtain ⟨l,d⟩ := f
  have hl : LL _ num l := hq.1
  cases hl with
  | nil => cases h
  | @cons p r b l hp t =>
    cases t with
    | cons _ _ => cases h
    | nil =>
      obtain ⟨x,xs,rfl,hx⟩ := posR_ok hW hp h
      exact decide_eq_true hx
noncomputable def lineF (X : Nat) (v : Data) (mode src : Nat) : FQ :=
  match mode with
  | 1 => divF (mulF (cstF (nat_lit 50)) (argF X v)) (nat_lit 9)
  | 2 => cstF (nat_lit 3)
  | 3 => mulF (cstF (nat_lit 5)) (argF X v)
  | _ => valF src
theorem rep_line (Y : Nat) (v : Data) (mode src : Nat) : Rep (Int.ofNat Y) (line v mode src) (lineF Y v mode src) := by
  unfold line lineF
  split
  · exact rep_div 8 (rep_mul (rep_cst 50) (rep_arg Y v))
  · exact rep_cst 3
  · exact rep_mul (rep_cst 5) (rep_arg Y v)
  · split
    · exact absurd rfl ‹_›
    · exact absurd rfl ‹_›
    · exact absurd rfl ‹_›
    · exact rep_val src
noncomputable def triF (W n : Nat) (v : Data) (mode rho src : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (posF W n (curveF (Nat.pow 2 W) v rho src)) (fun _ _ => posF W n (shiftF (Nat.pow 2 W) v rho (lineF (Nat.pow 2 W) v mode src))) mode
theorem tri_ok {W n : Nat} (hW : 0 < W) {v : Data} {mode rho src : Nat} (h : triF W n v mode rho src = true) : trial v mode rho src = true := by
  cases mode with
  | zero =>
    replace h : posF W n (curveF (2^W) v rho src) = true := h
    have := posF_ok hW (rep_curve (2^W) v rho src) h
    unfold trial; rw [if_pos rfl]; exact this
  | succ k =>
    replace h : posF W n (shiftF (2^W) v rho (lineF (2^W) v (k+1) src)) = true := h
    have := posF_ok hW (rep_shift (2^W) v rho (rep_line (2^W) v (k+1) src)) h
    unfold trial; rw [if_neg (Nat.succ_ne_zero k)]; exact this
/-- the certificate from the fast tests -/
theorem cert {v : Data} {mode : Nat} (W n : Nat) (hW : 0 < W) (h : dataOk v mode = true) (h₁ : triF W n v mode 220000 4550000 = true)
    (h₂ : triF W n v mode 200000 4950000 = true) (h₃ : triF W n v mode 160000 5450000 = true) : certified v mode = true := by
  unfold certified trials
  rw [h,tri_ok hW h₁,tri_ok hW h₂,tri_ok hW h₃]; rfl
end Wits.Gaussian.Local.Low.Probe.PV
end

/- Source module: PracPanel043_M -/
@[expose] public section

/-! ### PracPanel043 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum43 : Data := ⟨1620000,1670000,1370000,100000,200000,1041622,[-3180901459893137049610247572052508672, 34324123475631055661786499972813815808, 37671777197506894953600543516144959488, 297258480416458425718309536346931200, -6227163603088669683471751026149687296, 323561806978402611092096159682920448, 413221321080297426658446385308762112, -54473985212714920332377354097655808, -7166180587236953118738381696663552, 1714306694857314396154993569693696, -85359074257537138270872507777024],14969682259,4032756531⟩
theorem checked43 : certified datum43 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel044 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum44 : Data := ⟨1670000,1720000,1370000,100000,200000,1025648,[-4961396155854888222327708461645692928, 26516876141971060077388049943114022912, 40253458773437944894063240557241565184, 6222396471965109365883661435543748608, -7887298603599148181389017484294619136, -674711571019842358878554378878320640, 778690699851499036197956122203652096, -18400246294231147636293036157173760, -33153449743461437325829507387490304, 3449026619710643120830001490952192, 388731309718810586711306671226880, -78099877835494673153935491989504, 3344166130150508544554579263488],17690495093,4389433532⟩
theorem checked44 : certified datum44 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel045 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum45 : Data := ⟨1720000,1770000,1370000,100000,200000,1008441,[-6793332708191765519249522737719279616, 25548685338718108512506426870326099968, 41953615612614257995999918978567766016, 6815654893137734876920203980021170176, -8147565896013872799285777158761349120, -714150762879067169100273542148128768, 792293305034951218831455960273256448, -18181832820602297268977757172269056, -33022439535366531421998054725648384, 3403920016739618848380421882773504, 376331769515090557983638478127104, -75042801613799347543904184434688, 3182047669470000527111257849856],21010622279,4789615943⟩
theorem checked45 : certified datum45 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel047 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum47 : Data := ⟨1820000,1872500,1290000,100000,100000,1005718,[-3548155347930423410028478540688654336, 34647092570173387377897769418583179264, 37283527672634413205636360983237623808, 309144920785459052011359438586773504, -5728191274213410280390573113238093824, 297268514849322675909418410483646464, 352149504046079566747172066998353920, -45512560733993262983993339798355968, -5584161919483736173399842119221248, 1311682986516401845055655338049536, -63410175549184110620657514971136],30224230284,5772634040⟩
theorem checked47 : certified datum47 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel048 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum48 : Data := ⟨1872500,1925000,1290000,100000,100000,991232,[-5505286242210477843357968520741650432, 26831618791525773133312395547043168256, 40204220614174202914255540881119510528, 5608730832444118431164763143843872768, -7359877568259197406273200397194625024, -484003749607281798997753478336479232, 661286941520185939768365070057209856, -24576812489972380872843946358734848, -24695798151783609870831359608487936, 2759558024136107424604084255064064, 232347079435623939683753671000064, -50499406149890822258687354077184, 2138806055829793150191716532224],36791160753,6377734528⟩
theorem checked48 : certified datum48 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracPanel046 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum46 : Data := ⟨1770000,1820000,1370000,100000,200000,989852,[-6911224238561011172516676454511017984, 12987059677890501608093771401447604224, 39136119005060599687859449068764790784, 19091125388290611959586310307765551104, -8156734504562222949515966299966013440, -4071037892993583499239897337910263808, 1231965104191959910012382714483703808, 329938392341301865210621749215887360, -110448370931756670732561745168039936, -9254742181401696993956649280471040, 5010397089523907882282038337732608, -101392561760212727191015272742912, -99566013711093812917178986397696, 8407423735441980496772300013568, 519958987056426278558810243072, -91692915639916116768169394176, 3145754887342717698817654784],25078951457,5239364884⟩
theorem checked46 : certified datum46 4 = true := PV.cert 4376 39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/- Source module: PracPanel049_M -/
@[expose] public section

/-! ### PracPanel049 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum49 : Data := ⟨1925000,1977500,1290000,100000,100000,975657,[-6772781672923502377221972268752568320, 19257069696421197942773495348989001728, 41228871672879671295929345792431620096, 11728290725517626992387824265228976128, -8411741287658983279659029409329840128, -1720461645947721641672399041014530048, 984281310777769018624254794631479296, 53569080053855125562461184646447104, -55975912653470727606258732829245440, 2611442939290155170263922223611904, 1272880371796637312751737887522816, -145141090083143148948339189350400, -5445478648922705918309913591808, 1470592209494643820716137381888, -57701089986571888988830826496],45032482026,7065711189⟩
theorem checked49 : certified datum49 4 = true := PV.cert 4208 35 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel050 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum50 : Data := ⟨1977500,2003750,1290000,100000,100000,969035,[-7833710998609249655185396890026901504, 35937901610553134050678579715492544512, 40860218068361712370097475196460990464, -152641499814413353736165115291500544, -5871770551603606934779376079405580288, 399735063269331630110855202693185536, 317178569618791796773798590235541504, -44841969443344829423224375587373056, -3826083488856455640154801459691520, 1011601732994888421908970595155968, -48717925434513957871894036217856],52593715679,7444739244⟩
theorem checked50 : certified datum50 4 = true := PV.cert 3872 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel051 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum51 : Data := ⟨2003750,2030000,1290000,100000,100000,960516,[-9667956631540880723853728639006801920, 25927374410763070230598247243713609728, 44403079119246909204699401334196011008, 5724354942770445264753140618418454528, -7969113861692326405926182342518374400, -307961028390334561343230287777103872, 660332073597888282362608643089629184, -41450046822909762145044640946978816, -20574792635600424204492469845360640, 2795134509679121498664124622569472, 104523314990439493900251997143040, -34380838675676364676662632120320, 1512373014717795954111797002240],58427954647,7849506596⟩
theorem checked51 : certified datum51 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel052 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum52 : Data := ⟨2030000,2072500,1260000,131500,0,987461,[-5166941512429445700703069440030277632, 37515911199690581884132551296519503872, 36981219836414725974572463971306045440, -605792332247956958165825238494871552, -5311657861734481155602558357476474880, 363919933388658788553053452145524736, 298609176156400506584444475587690496, -41507650549261624808017445546622976, -4097389816601581735424662316253184, 1035673862191093121579358598725632, -50076106021641364196410049691648],67197604843,8564527129⟩
theorem checked52 : certified datum52 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel053 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum53 : Data := ⟨2072500,2115000,1260000,114500,0,1017827,[-5556755948931743357636759688161787904, 37569483860317385642024405335273373696, 37753768453542678879003698470391382016, -845744539665924738577817103901917184, -5287386417783710296657869414328172544, 410067608030310529629204689734074368, 280001103835644209132624331940036608, -41194690682039599360168293889474560, -3300157839759581514537185654603776, 909473436759845770112604202598400, -44259966699668590496435283165184],80142155914,9361573950⟩
theorem checked53 : certified datum53 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel054 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum54 : Data := ⟨2115000,2157500,1260000,97500,0,1049638,[-6224353022121186646112414294584852480, 37821321430461019760334954821448630272, 38809837525648216796035859657416245248, -1284151732875611099357340813047627776, -5282808568509792559220155500466274304, 488660609674229491654602953563570176, 256773505889372046337379110341312512, -41760177463733386319409934239793152, -2215877404911796809883530446241792, 757140343931958487263670916087808, -37657697975112493085497994772480],95926203725,10251296819⟩
theorem checked54 : certified datum54 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel055 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum55 : Data := ⟨2157500,2200000,1260000,80500,0,1082895,[-7355557504655182241133818606186921984, 38250111447218536222500920458511122432, 40336466845364458774005244534793961472, -1962144109418622281376184377257492480, -5326551443668282907784333138073747456, 610665850104215491349774611850985472, 228832021364966237112851605810577408, -43668435708574369870675521440841728, -764939994894042225483850251763712, 573520015029526726461071692922880, -30155258064492047674216070250496],115234498690,11245873625⟩
theorem checked55 : certified datum55 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel056 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum56 : Data := ⟨2200000,2242500,1260000,63500,0,1117596,[-9951572275682080163560779713817346048, 25865654844966406250902120134483116032, 47091730376701435437659312779658526720, 3616629129074317443512653790304010240, -8428329083795382821409224619364188160, 313829188937186797343948833143390208, 603204319630450867799006125387415552, -86326089184213551760475081085550592, -10385027184320979901822435602726912, 3045848166619405955951919563276288, -178639511866608758762784019185664, -3644983050615784433753790611456, 449130337739099389713906139136],138930249078,12359247940⟩
theorem checked56 : certified datum56 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel057 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum57 : Data := ⟨2242500,2285000,1260000,46500,0,1153742,[-12368333008161604276196565498441236480, 23500334345471623086377561562506330112, 51267604390381389521446080620521324544, 3562750159883761199581578172225814528, -9453570337416572602091155301030952960, 597982077082338634274141786746126336, 649377583983130909676081040286810112, -117612055704413240617245174713548800, -6991631659364942065834042402537472, 3592196231706142234772985343901696, -340905561463502002264638100602880, 10603128830738730169326148517888, 9100733994565600783909257216],168104820386,13607406143⟩
theorem checked57 : certified datum57 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracPanel058_M -/
@[expose] public section

/-! ### PracPanel058 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum58 : Data := ⟨2285000,2327500,1260000,29500,0,1191333,[-15870793684341324428775271587834232832, 19252655067555806997853533128374616064, 57349132248285752010998062118737018880, 3912170250577230827344908462363508736, -11105944527230254882932393832496496640, 963667965289186867577276591257944064, 743587877677197042465922492921806848, -163638743325318374791219711381078016, -3238120306103909219559266611888128, 4534135009283738294894618499612672, -569633428671163656593635704569856, 29187862022796198248782151811072, -534549593470559029283008806912],204142107043,15008701088⟩
theorem checked58 : certified datum58 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel059 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum59 : Data := ⟨2327500,2370000,1260000,12500,0,1230370,[-11295093607140138630163368232230060032, -5671272934777204563374742542477164544, 57875406655571739482491532764690513920, 21422595442601260131647511008810893312, -16148664465869974182750053636887281664, -1563216381822022023501647226301579264, 2023248752121385788687593058343059456, -187343828235937144670765225022062592, -83123833415228696207785866240720896, 19475418032499069916153054010277888, -353408255575077352735150989901824, -344897258471166801430493727293440, 48653863371301061305096277590016, -2755353750979715388603078017024, 59014697114218364366718238720],248802140452,16584230639⟩
theorem checked59 : certified datum59 4 = true := PV.cert 4216 35 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel060 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum60 : Data := ⟨2370000,2392500,1190000,0,0,1189995,[-50717337834986241440641785794205319168, 44898407406944476001340638911541542912, 110262682418918151567823667960041439232, -58459945927856806175250482849032175616, 12040469733162885415264494658615508992, -1135161435140394027844721154868641792, 40736372144231339631182732050038784],290146641228,17497020036⟩
theorem checked60 : certified datum60 4 = true := PV.cert 3536 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel061 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum61 : Data := ⟨2392500,2415000,1190000,0,0,1189995,[-28967447882032348125007719900695756800, 2556194055105226308348441018845102080, 107349120164304685946922466439814184960, -24237380576674293049929914159401533440, -9779270781438956381515032436823556096, 5118853271526166357505222275365863424, -897001219436253269794784072521744384, 71547060639556766004426606437728256, -2192675927401008739083587248193536],323128979755,18469396974⟩
theorem checked61 : certified datum61 4 = true := PV.cert 3704 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel062 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum62 : Data := ⟨2415000,2437500,1190000,0,0,1189995,[-32210550221996928009659759563934531584, 3624754298936903988860997278267080704, 111167398283173923485228513333130297344, -27879818312036791114437981045327396864, -8166387633009828903340456360007434240, 4716752006954529202428146604356665344, -839995591993903822893507792324263936, 67284014661015503429792531147128832, -2062555774409173996412793090211840],360225179287,19505685144⟩
theorem checked62 : certified datum62 4 = true := PV.cert 3704 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel063 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum63 : Data := ⟨2437500,2460000,1190000,0,0,1189995,[-35760014595200944601924957227343413248, 4749443243353571077595206622919000064, 115567164371308582539955990543277752320, -32101933483535425488458840323632660480, -6312168148605322786285196206919385088, 4261916898270541048610223750182338560, -776684361747181427475958751419170816, 62632407512817063827064180443185152, -1922849609253376743630050158444544],401987012139,20610549492⟩
theorem checked63 : certified datum63 4 = true := PV.cert 3704 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel064 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum64 : Data := ⟨2460000,2482500,1190000,0,0,1189995,[-19346584534131122756853626116977459200, -47803142631044216772826516163582230528, 134887732985384092462768719211274436608, -6244666756605571715059297893933383680, -30415883963844214426917284098577793024, 12672912135735331847604560828104179712, -2214802607961813669363567072838156288, 168541410897159351656009328851156992, -602415045353500121924746442964992, -649250917642815865850345604251648, 26935037184268685584114414256128],449044911661,21789025086⟩
theorem checked64 : certified datum64 4 = true := PV.cert 3872 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel065 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum65 : Data := ⟨2482500,2505000,1190000,0,0,1189995,[-20624722644454147824695184036720541696, -54261722054161108898631492199249870848, 143670358801065662730143424066401337344, -8232920602938642833157852368449044480, -32084545625629064424750723938746630144, 13963473280915789465851383341356417024, -2624146856133392016355894956302270464, 241091592765589739761549796165287936, -8068109858889745555176571071889408, -232202275607886536410434791014400, 17149888082156689535477020098560],502119796331,23046548568⟩
theorem checked65 : certified datum65 4 = true := PV.cert 3880 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel066 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum66 : Data := ⟨2505000,2527500,1190000,0,0,1189995,[1350138424087801558639136931324100608, -83115174717314195439040146745587662848, 102699930749786483556980289416523153408, 59750207533024263771583010728952463360, -59481787470522561949241645643186831360, 11595893091136787215342990314835017728, 2825810651601486515913370529062453248, -1790274298262072961521592049810276352, 388690697903273691938803167308808192, -46239570198489976500466042227654656, 3188293609910435542339842761293824, -119506715300109534843867219623936, 1881473880288799735431561216000],562036756871,24388992451⟩
theorem checked66 : certified datum66 4 = true := PV.cert 4048 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel067 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum67 : Data := ⟨2527500,2538750,1190000,0,0,1189995,[-22586179667472541481085600738133934080, -66814351920149806937882523193560793088, 159805153816438253847065904679489634304, -11492427626508320175012953066217406464, -35359154374879643321948547262613291008, 16355553383517908458549424712352530432, -3362664691108893464185322233397248000, 369243282921244792446576360305983488, -21014368509128480984957422776877056, 479093370374520683725945699303424, 711542173514927799038237474816],612028123167,25094023020⟩
theorem checked67 : certified datum67 4 = true := PV.cert 3880 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel068 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum68 : Data := ⟨2538750,2550000,1190000,0,0,1189995,[-23074754060173078743984010313559179264, -70673953194531269796441511890207637504, 164553850545104102085632285899296342016, -12360235302371776539221924194168078336, -36367095008450776836690236456864579584, 17061355904382691513592511368968273920, -3575980089118711755182223729184735232, 405637899054585735885733937366958080, -24636891913735849567841380122755072, 675470690641526273986714113409024, -3771449113626549749648728260608],648007344720,25822702510⟩
theorem checked68 : certified datum68 4 = true := PV.cert 3880 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracWayCalc -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def waySum (v : Data) (mode rho k r : Nat) : Q :=
  let d := arg v
  let c := val v.base
  let l := val v.ell
  let t := val v.tilt
  let A := l-t*varZ
  let E := val 1500000
  let z := val 80000
  if mode = 2 then
    let q := l*sqr d+dbl (d*t)-(l+unity)*val rho+
      z*(divideQ (sqr d) 1+E*(d-t)-d*val r)
    fastTotal v false c A (d*A+t) unity (constQ 0) (c*q)
  else
    let w := if mode = 0 then val k*d else val r
    let q := dbl d-l*val rho+z*(d+E*(unity-t)-w)
    fastTotal v false c A (-t) (varZ-d) (unity+d*(varZ-d)) (c*q)

def wayFloor (v : Data) (mode : Nat) :=
  let t := val v.tilt
  let H := wide v.expTop
  let c := val v.ell-t*val v.right-val v.base
  if mode = 2 then pos c && pos (val 350000*val v.left-t)
  else
    powerTest (v.right^2) (128*1000000000000) v.expTop &&
    (if v.mix = 0 then pos c && pos (val v.left*c-val 370000*(H-t))
      else pos c && pos (t*(unity+val v.left)-H) && pos (c-(H-t))) &&
    (if mode = 0 then pos (unity-t-val 280000*val v.right) else pos (unity-t-val 650000))

def wayGuard (v : Data) (mode : Nat) :=
  decide (v.left < v.right ∧ 0 < v.ell ∧ 0 < v.base ∧
    4*v.right^2 < 4000000000000+(v.left+v.right)^2) &&
  powerTest ((v.left+v.right)^2) (64*4000000000000) v.expMid &&
  (decide (0 < v.left ∧ v.tilt ≤ 1000000) && wayFloor v mode)

def wayTest (v : Data) (mode : Nat) :=
  wayGuard v mode && pos (waySum v mode 240000 4800000 4350000)
    && pos (waySum v mode 270000 3550000 3320000)

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracRoad000_M -/
@[expose] public section

/-! ### PracRoad000 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData0 : Data := ⟨60000,70000,210168,977120,1000000,116432,[9163714991160131544000623887614214144, 58150845840577075198034178258530992128, -2103276302015491875835017473233518592, -6726918294855063526511744423997472768, 124039059865010717249717349675696128, 229983218313655774304624893977690112],1004233940,1002453005⟩
theorem roadChecked0 : wayTest roadData0 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad001 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData1 : Data := ⟨70000,80000,241949,973000,1000000,133899,[9208747399236449552156131049867313152, 58176065011142286702580582704341843968, -1944670221018301137486894430135779328, -6723418112437871314950100128293191680, 115150021865233833721164905670770688, 229511024843628536638666398878400512],1005640852,1003205127⟩
theorem roadChecked1 : wayTest roadData1 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad002 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData2 : Data := ⟨80000,100000,289333,966520,1000000,154184,[12236503415874706267278615906965520384, 59442869473974265770295127666742788096, -4805514868599102367050408276606844928, -7092072750669526783835397510899171328, 675099983763595526614029858538258432, 250425210686614571571249418069868544, -24825476071784129658433190659883008],1008132895,1005012523⟩
theorem roadChecked2 : wayTest roadData2 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad003 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData3 : Data := ⟨100000,125000,359756,956125,1000000,188518,[12299073559995986110640369732587356160, 59754917702312866665034378547841466368, -4478805533452409772936463072754663424, -7167222899095399398415365947091058688, 666711658952305191816375706006323200, 254472344733677132219881470105223168, -25501169718399746970199148726321152],1012736681,1007843099⟩
theorem roadChecked3 : wayTest roadData3 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad004 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData4 : Data := ⟨125000,150000,437064,943625,1000000,227827,[9401796772275983135941413882933805056, 58574074698679158868081951703824334848, -933369757327370382955755110381125632, -6758157165613761351490153012560658432, 59206930707781825599773755020673024, 229493001938431101007986857097560064],1019086107,1011313521⟩
theorem roadChecked4 : wayTest roadData4 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad005 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData5 : Data := ⟨150000,182500,524712,928014,1000000,266566,[9476989872859324871084164733137321984, 58693076589331926804459790942391500800, -461139748384541889169194353017487360, -6758308617341071181593364602376159232, 33245470498061907279159171190095872, 228868616584998200725640792611225600],1028024567,1016792563⟩
theorem roadChecked5 : wayTest roadData5 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad006 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData6 : Data := ⟨182500,215000,622129,908774,1000000,312130,[9599543563430935605528907780242538496, 58702777401042615881460633760941735936, 61013127996987452839006426848296960, -6727825466161664786768434588337307648, 4802815376827663479197488732176384, 226791223772274618967083416243142656],1040292126,1023381665⟩
theorem roadChecked6 : wayTest roadData6 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad007 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData7 : Data := ⟨215000,280000,764827,876745,1000000,356100,[8735613094016434555788232980432945152, 67188457187380146330685480235975049216, 1662414886036089255933979382505275392, -10817309171281466823434258111776423936, -153432476318380823559798783328911360, 710029153513276910954893084247195648, 3649583580170617606497813819031552, -14968745302414832078153565108961280],1063171319,1039978460⟩
theorem roadChecked7 : wayTest roadData7 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad008 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData8 : Data := ⟨280000,365000,975939,820045,0,347799,[8002331615876835965325636293703499776, 67401872185739666451636464381098721280, 3907881852631833127309014265535397888, -10838593940118461396760768179192463360, -395089983826230428378474337294876672, 713976585134178832967562590651678720, 10584019521981066546375403440701440, -15059329830145399851019397626855424],1109607392,1068881208⟩
theorem roadChecked8 : wayTest roadData8 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad009 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData9 : Data := ⟨365000,450000,1202090,744905,0,500276,[10251200002580467939562448341277081600, 58282343325820307590169232089204916224, 3433776300159745760851267943961460736, -6429196504377732486242791760209117184, -171075663343614853868701463923916800, 211275239682093917017495202540027904],1180639513,1106553247⟩
theorem roadChecked9 : wayTest roadData9 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad010 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData10 : Data := ⟨450000,550000,1431250,650000,0,651709,[11517563294236217884727527983439413248, 57036883989049787294972912379409465344, 4491798750011130387405700720115056640, -6035763998249010458750080643619618816, -213415666410459162657964743580450816, 192088020021527843388083401494888448],1284025419,1163287445⟩
theorem roadChecked10 : wayTest roadData10 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad011 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData11 : Data := ⟨550000,650000,1657680,532000,0,838799,[22660524988508165800965211567641591808, 52684752096436222424941581327346434048, -1508617625470386544855891111447625728, -3767438244334353120560265963405049856, 453428562733518469918035092856373248],1433329417,1235221124⟩
theorem roadChecked11 : wayTest roadData11 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad012 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData12 : Data := ⟨650000,775000,1883980,380125,0,1037136,[25211239533917427698585260825811877888, 53758926216233096344082341845121630208, -739190598668503540656823176452374528, -3979470221972072679293559182152695808, 483772752739504476378211376395452416],1661392745,1350280707⟩
theorem roadChecked12 : wayTest roadData12 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad013 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData13 : Data := ⟨775000,900000,2097410,161250,0,1313468,[35785979602669265771959556129974910976, 41719331647913936240583671542030794752, 411888168771872841946350279261683712, -1465065625506586775869924914466127872],2016586560,1499302503⟩
theorem roadChecked13 : wayTest roadData13 0 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad014 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData14 : Data := ⟨900000,1100000,2310000,0,0,1557147,[12381057141374573911260349290084564992, 59999359829181320442257722256415260672, 15429904405786064515170270676690927616, -8895131157881046545045017873833000960, -486779160699942371170375747135078400, 495667979623451887068621684787380224, -45089206185054580827089263201878016],2718281935,1831252220⟩
theorem roadChecked14 : wayTest roadData14 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad015 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData15 : Data := ⟨1100000,1260000,2364000,0,0,1620031,[-8509443653218292810638218571529846784, 51082875641561195852474951720775974912, 45297585139802068100630951487189549056, -6855749761803424289947741529757974528, -7951219839034436164531826915853467648, 1268326108558753312041241082817675264, 505483528781045667799186483315736576, -109572650675413932163877659159298048, -6722695325146451663039301777620992, 2852958469777813392799358892638208, -169427758578805197427741204414464],4024497845,2211785297⟩
theorem roadChecked15 : wayTest roadData15 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end
end
