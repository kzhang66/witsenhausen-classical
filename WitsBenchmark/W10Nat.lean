/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W10Base
public meta import WitsBenchmark.BWInl
@[expose] public section

/-! **Packs in raised natural numbers.** `QN` holds the entries of a `Q` as natural numbers: the constant term raised by `2^k`, the two digit
packs raised as the cut leaves them. A product needs no case distinction on signs. Every operation is a test in continuation form: it
returns `false` if a number does not fit, and otherwise hands the exact value of the corresponding operation of `Q` to the continuation. -/
namespace W10
open W19
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

structure QN where
  A : ℕ
  X : ℕ
  Y : ℕ
  w : ℕ
  z : ℕ
  r : ℕ
/-- Constants of the products. -/
structure CN where
  al : ℕ
  ca : ℕ
  cb : ℕ
  cc : ℕ
  k : ℕ
  one : ℕ
  low : ℕ
  top : ℕ
  off : ℕ
  pad : ℕ
  mask : ℕ
  oq : ℕ
  dif : ℕ
  s : ℕ
/-- `offq` of a shape for the shift of the products. -/
noncomputable def oQ (S : Shape) : ℕ := FR.offq S S.s
noncomputable def cn (S : Shape) : CN :=
  ⟨S.lim,S.lim*S.lim+S.lim*2^S.s,2*(S.lim*oQ S)+S.F.off,2*(S.lim*oQ S)+oQ S*oQ S+S.F.off,S.F.k,S.F.one,S.F.low,S.F.top,S.F.off,S.pad,
    (pre S).mask,oQ S,S.F.off-oQ S,S.s⟩
noncomputable def cnK {γ : Type} (S : Shape) (g : CN → γ) : γ :=
  BW.force S.lim fun al => BW.force S.F.off fun off => BW.force (oQ S) fun oq =>
  BW.force (al*al+al*2^S.s) fun ca => BW.force (2*(al*oq)+off) fun cb => BW.force (2*(al*oq)+oq*oq+off) fun cc =>
  BW.force S.F.k fun k => BW.force S.F.one fun one => BW.force S.F.low fun low => BW.force S.F.top fun top => BW.force S.pad fun pad =>
  BW.force (pre S).mask fun mask => BW.force (off-oq) fun dif => BW.force S.s fun s => g ⟨al,ca,cb,cc,k,one,low,top,off,pad,mask,oq,dif,s⟩
theorem qext {P R : Q} (a : P.a = R.a) (b : P.b = R.b) (c : P.c = R.c) (w : P.w = R.w) (z : P.z = R.z) (r : P.r = R.r) : P = R := by
  cases P; cases R; simp only at a b c w z r; subst a b c w z r; rfl
theorem cnK_eq {γ : Type} (S : Shape) (g : CN → γ) : cnK S g = g (cn S) := rfl
/-- The value. -/
noncomputable def toQ (S : Shape) (p : QN) : Q := ⟨(p.A:ℤ)-S.lim,(p.X:ℤ)-oQ S,(p.Y:ℤ)-oQ S,p.w,p.z,p.r⟩
noncomputable def fQ {γ : Type} (A X Y w z r : ℕ) (g : QN → γ) : γ :=
  g ⟨A,X,Y,w,z,r⟩
theorem fQ_eq {γ : Type} (A X Y w z r : ℕ) (g : QN → γ) : fQ A X Y w z r g = g ⟨A,X,Y,w,z,r⟩ := rfl
theorem pick_false {c x : Bool} : BW.pick c false x = true ↔ c = false ∧ x = true := by cases c <;> cases x <;> decide
theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff,Ne,Nat.ble_eq,not_le]

/-! ### Product -/
noncomputable def mulN (C : CN) (P R : QN) (g : QN → Bool) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al ca cb cc k one low top off pad mask oq dif s =>
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => QN.rec (motive := fun _ => Bool) (fun A' X' Y' w' z' r' => inl% (
    let S₁ := A+A'
    let T := X+X'
    let n := (A-al)+(al-A)
    let n' := (A'-al)+(al-A')
    let h := w+z
    let h' := w'+z'
    let N := n*n'+((n*h'+n'*h)+w*w')
    let V := (A*A'+ca)-al*S₁
    let X₁ := (((A*X'+A'*X)+cb-(al*T+oq*S₁)) >>> s) &&& mask
    let Y₁ := (((A*Y'+A'*Y)+(X*X'+cc)-((al*(Y+Y')+oq*S₁)+oq*T)) >>> s) &&& mask
    let u := X₁+dif
    let v := Y₁+dif
    let p := u &&& (((u >>> k) &&& one)*low)
    let q := v &&& (((v >>> k) &&& one)*low)
    BW.pick (Nat.ble al N) false (fQ (V >>> s) X₁ Y₁ (p%top+((p+off)-u)%top) (q%top+((q+off)-v)%top)
      ((((n+h)+r)*((n'+h')+r')-N) >>> s + pad) g))) R) P) C
theorem natAbs_two (A l : ℕ) : ((A:ℤ)-l).natAbs = (A-l)+(l-A) := by omega
theorem szN_of (S : Shape) (u : ℕ) : szN (pre S) u =
    (u &&& (((u >>> S.F.k) &&& S.F.one)*S.F.low))%S.F.top+(((u &&& (((u >>> S.F.k) &&& S.F.one)*S.F.low))+S.F.off)-u)%S.F.top := rfl
theorem toNat_diff {x : ℤ} {a b : ℕ} (h : x = (a:ℤ)-b) : x.toNat = a-b := by omega
theorem mulN_ok {S : Shape} (hS : S.Fits) {P R : QN} {g : QN → Bool} (h : mulN (cn S) P R g = true) :
    ∃ q, g q = true ∧ toQ S q = S.mul (toQ S P) (toQ S R) := by
  obtain ⟨A,X,Y,w,z,r⟩ := P
  obtain ⟨A',X',Y',w',z',r'⟩ := R
  replace h := pick_false.mp h
  obtain ⟨h₁,h₂⟩ := h
  rw [ble_false] at h₁
  rw [fQ_eq] at h₂
  refine ⟨_,h₂,?_⟩
  have hr : S.mul (toQ S ⟨A,X,Y,w,z,r⟩) (toQ S ⟨A',X',Y',w',z',r'⟩) = downQ (pre S) ((toQ S ⟨A,X,Y,w,z,r⟩).raw (toQ S ⟨A',X',Y',w',z',r'⟩)) :=
    (downQ_eq hS _).symm
  rw [hr]
  clear hr h₂
  change (((A-S.lim)+(S.lim-A))*((A'-S.lim)+(S.lim-A'))+((((A-S.lim)+(S.lim-A))*(w'+z')+((A'-S.lim)+(S.lim-A'))*(w+z))+w*w')) < S.lim at h₁
  simp only [toQ,Q.raw,Q.mag,natAbs_two]
  generalize hn : (A-S.lim)+(S.lim-A) = n at h₁ ⊢
  generalize hn' : (A'-S.lim)+(S.lim-A') = n' at h₁ ⊢
  have hw : n*w'+n'*w < S.lim := by nlinarith [Nat.zero_le (n*n'),Nat.zero_le (n*z'),Nat.zero_le (n'*z),Nat.zero_le (w*w')]
  have hz : n*z'+n'*z+w*w' < S.lim := by nlinarith [Nat.zero_le (n*n'),Nat.zero_le (n*w'),Nat.zero_le (n'*w)]
  have hb : cutQ (pre S) (((A:ℤ)-S.lim)*((X':ℤ)-oQ S)+((A':ℤ)-S.lim)*((X:ℤ)-oQ S)) =
      (((A*X'+A'*X)+(2*(S.lim*oQ S)+S.F.off)-(S.lim*(X+X')+oQ S*(A+A'))) >>> S.s) &&& (pre S).mask := by
    unfold cutQ
    rw [FR.toN_eq,FR.add_eq]
    congr 2
    refine toNat_diff ?_
    show _+((S.F.off:ℕ):ℤ) = _
    push_cast
    ring
  have hc : cutQ (pre S) (((A:ℤ)-S.lim)*((Y':ℤ)-oQ S)+((A':ℤ)-S.lim)*((Y:ℤ)-oQ S)+((X:ℤ)-oQ S)*((X':ℤ)-oQ S)) =
      (((A*Y'+A'*Y)+(X*X'+(2*(S.lim*oQ S)+oQ S*oQ S+S.F.off))-((S.lim*(Y+Y')+oQ S*(A+A'))+oQ S*(X+X'))) >>> S.s) &&& (pre S).mask := by
    unfold cutQ
    rw [FR.toN_eq,FR.add_eq]
    congr 2
    refine toNat_diff ?_
    show _+((S.F.off:ℕ):ℤ) = _
    push_cast
    ring
  have ha : (((((A*A'+(S.lim*S.lim+S.lim*2^S.s))-S.lim*(A+A')) >>> S.s : ℕ):ℤ)-S.lim) = FR.shr (((A:ℤ)-S.lim)*((A':ℤ)-S.lim)) S.s := by
    have e : (((A:ℤ)-S.lim)*((A':ℤ)-S.lim)).natAbs = n*n' := by rw [Int.natAbs_mul,natAbs_two,natAbs_two,hn,hn']
    have hlt : n*n' < S.lim := by nlinarith [Nat.zero_le (n*(w'+z')),Nat.zero_le (n'*(w+z)),Nat.zero_le (w*w')]
    have hp : 0 < 2^S.s := Nat.two_pow_pos _
    have hle : S.lim ≤ S.lim*2^S.s := Nat.le_mul_of_pos_right _ hp
    generalize ht : ((A:ℤ)-S.lim)*((A':ℤ)-S.lim) = t at e ⊢
    have h₃ : (((A*A'+(S.lim*S.lim+S.lim*2^S.s))-S.lim*(A+A') : ℕ):ℤ) = t+(S.lim:ℤ)*2^S.s := by
      have h₄ : t+(S.lim:ℤ)*2^S.s = ((A*A'+(S.lim*S.lim+S.lim*2^S.s) : ℕ):ℤ)-((S.lim*(A+A'):ℕ):ℤ) := by rw [←ht]; push_cast; ring
      have h₅ : (0:ℤ) ≤ t+(S.lim:ℤ)*2^S.s := by
        have : ((S.lim*2^S.s:ℕ):ℤ) = (S.lim:ℤ)*2^S.s := by push_cast; rfl
        rw [←this]
        omega
      rw [←Int.toNat_of_nonneg h₅,toNat_diff h₄]
    rw [FR.shr_eq,Nat.shiftRight_eq_div_pow,Int.natCast_div,h₃]
    have h₆ : Int.shiftRight t S.s = t/((2^S.s:ℕ):ℤ) := Int.shiftRight_eq_div_pow t S.s
    rw [h₆]
    push_cast
    rw [Int.add_mul_ediv_right _ _ (by positivity)]
    ring
  unfold downQ
  have ht : Bool.and (Nat.blt (n*w'+n'*w) (pre S).lim) (Nat.blt (n*z'+n'*z+w*w') (pre S).lim) = true := by
    rw [Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq]
    exact ⟨hw,hz⟩
  simp only [ht,hb,hc,FR.zsub_eq]
  refine qext ?_ ?_ ?_ ?_ ?_ ?_
  · exact ha
  · rfl
  · rfl
  · rfl
  · rfl
  · show ((((((A-S.lim)+(S.lim-A))+(w+z))+r)*((((A'-S.lim)+(S.lim-A'))+(w'+z'))+r')-
        (((A-S.lim)+(S.lim-A))*((A'-S.lim)+(S.lim-A'))+((((A-S.lim)+(S.lim-A))*(w'+z')+((A'-S.lim)+(S.lim-A'))*(w+z))+w*w'))) >>> S.s + S.pad) =
      (r*(n'+(w'+z')+r')+(n+(w+z))*r'+w*z'+z*(w'+z')) >>> S.s + S.pad
    rw [hn,hn']
    congr 2
    have : (n+(w+z)+r)*(n'+(w'+z')+r') = (r*(n'+(w'+z')+r')+(n+(w+z))*r'+w*z'+z*(w'+z'))+(n*n'+((n*(w'+z')+n'*(w+z))+w*w')) := by ring
    rw [this,Nat.add_sub_cancel]

/-! ### Sums with a new count of the norms -/
/-- `S.tidy` of the pack with raised entries `A₁-A₂`, `X₁-X₂`, `Y₁-Y₂`. -/
noncomputable def tidyR (C : CN) (A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ) (g : QN → Bool) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al ca cb cc k one low top off pad mask oq dif s => inl% (
    let X := X₁-X₂
    let Y := Y₁-Y₂
    let u := X+dif
    let v := Y+dif
    let p := u &&& (((u >>> k) &&& one)*low)
    let q := v &&& (((v >>> k) &&& one)*low)
    BW.pick (Nat.ble al (w+z)) false (BW.pick (Nat.ble A₂ A₁) (BW.pick (Nat.ble X₂ X₁) (BW.pick (Nat.ble Y₂ Y₁)
      (fQ (A₁-A₂) X Y (p%top+((p+off)-u)%top) (q%top+((q+off)-v)%top) r g) false) false) false))) C
theorem pick_true {c x : Bool} : BW.pick c x false = true ↔ c = true ∧ x = true := by cases c <;> cases x <;> decide
theorem size_up {S : Shape} (hS : S.Fits) {X : ℕ} {N : ℤ} (h : N = (X:ℤ)-oQ S) : S.F.size N = szN (pre S) (X+(S.F.off-oQ S)) := by
  rw [←FR.size_eq,FR.size_of S (u:=X+(S.F.off-oQ S))]
  · rfl
  · rw [h]
    have : oQ S ≤ S.F.off := offq_le hS _
    push_cast [Nat.cast_sub this]
    ring
theorem tidyR_ok {S : Shape} (hS : S.Fits) {A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ} {g : QN → Bool} (h : tidyR (cn S) A₁ A₂ X₁ X₂ Y₁ Y₂ w z r g = true) :
    ∃ q, g q = true ∧ toQ S q = S.tidy ⟨(A₁:ℤ)-A₂-S.lim,(X₁:ℤ)-X₂-oQ S,(Y₁:ℤ)-Y₂-oQ S,w,z,r⟩ := by
  obtain ⟨h₁,h₂⟩ := pick_false.mp h
  obtain ⟨h₃,h₂⟩ := pick_true.mp h₂
  obtain ⟨h₄,h₂⟩ := pick_true.mp h₂
  obtain ⟨h₅,h₂⟩ := pick_true.mp h₂
  rw [ble_false] at h₁
  rw [Nat.ble_eq] at h₃ h₄ h₅
  change w+z < S.lim at h₁
  rw [fQ_eq] at h₂
  refine ⟨_,h₂,?_⟩
  unfold Shape.tidy
  have ht : (Nat.blt w S.lim && Nat.blt z S.lim) = true := by
    rw [Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq]
    omega
  simp only [ht,Bool.cond_true]
  have hx : (X₁:ℤ)-X₂ = ((X₁-X₂:ℕ):ℤ) := (Nat.cast_sub h₄).symm
  have hy : (Y₁:ℤ)-Y₂ = ((Y₁-Y₂:ℕ):ℤ) := (Nat.cast_sub h₅).symm
  have ha : (A₁:ℤ)-A₂ = ((A₁-A₂:ℕ):ℤ) := (Nat.cast_sub h₃).symm
  rw [ha,hx,hy,size_up hS rfl,size_up hS rfl]
  rfl

/-- The pack with raised entries `A₁-A₂`, `X₁-X₂`, `Y₁-Y₂`. -/
noncomputable def subR (A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ) (g : QN → Bool) : Bool :=
  BW.pick (Nat.ble A₂ A₁) (BW.pick (Nat.ble X₂ X₁) (BW.pick (Nat.ble Y₂ Y₁)
    (fQ (Nat.sub A₁ A₂) (Nat.sub X₁ X₂) (Nat.sub Y₁ Y₂) w z r g) false) false) false
theorem subR_ok (S : Shape) {A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ} {g : QN → Bool} (h : subR A₁ A₂ X₁ X₂ Y₁ Y₂ w z r g = true) :
    ∃ q, g q = true ∧ toQ S q = ⟨(A₁:ℤ)-A₂-S.lim,(X₁:ℤ)-X₂-oQ S,(Y₁:ℤ)-Y₂-oQ S,w,z,r⟩ := by
  obtain ⟨h₃,h₂⟩ := pick_true.mp h
  obtain ⟨h₄,h₂⟩ := pick_true.mp h₂
  obtain ⟨h₅,h₂⟩ := pick_true.mp h₂
  rw [Nat.ble_eq] at h₃ h₄ h₅
  rw [fQ_eq] at h₂
  refine ⟨_,h₂,?_⟩
  rw [←Nat.cast_sub h₃,←Nat.cast_sub h₄,←Nat.cast_sub h₅]
  rfl

/-! ### From and to `Q` -/
noncomputable def iN (z : ℤ) (k : ℕ → Bool) : Bool := Int.rec (motive := fun _ => Bool) k (fun _ => false) z
theorem iN_ok {z : ℤ} {k : ℕ → Bool} (h : iN z k = true) : ∃ n : ℕ, z = n ∧ k n = true := by
  cases z with
  | ofNat n => exact ⟨n,rfl,h⟩
  | negSucc n => exact absurd h Bool.noConfusion
noncomputable def cvN (C : CN) (P : Q) (g : QN → Bool) : Bool :=
  Q.rec (motive := fun _ => Bool) (fun a b c w z r => iN (FR.add a (Int.ofNat (CN.al C))) fun A => iN (FR.add b (Int.ofNat (CN.oq C))) fun X =>
    iN (FR.add c (Int.ofNat (CN.oq C))) fun Y => fQ A X Y w z r g) P
theorem cvN_ok {S : Shape} {P : Q} {g : QN → Bool} (h : cvN (cn S) P g = true) : ∃ q, g q = true ∧ toQ S q = P := by
  obtain ⟨a,b,c,w,z,r⟩ := P
  obtain ⟨A,hA,h⟩ := iN_ok h
  obtain ⟨X,hX,h⟩ := iN_ok h
  obtain ⟨Y,hY,h⟩ := iN_ok h
  rw [FR.add_eq] at hA hX hY
  rw [fQ_eq] at h
  refine ⟨_,h,qext ?_ ?_ ?_ rfl rfl rfl⟩
  · show (A:ℤ)-S.lim = a
    rw [←hA]
    show a+(S.lim:ℤ)-S.lim = a
    ring
  · show (X:ℤ)-oQ S = b
    rw [←hX]
    show b+(oQ S:ℤ)-oQ S = b
    ring
  · show (Y:ℤ)-oQ S = c
    rw [←hY]
    show c+(oQ S:ℤ)-oQ S = c
    ring
noncomputable def cvL (C : CN) (l : List Q) : (List QN → Bool) → Bool :=
  List.rec (motive := fun _ => (List QN → Bool) → Bool) (fun g => g []) (fun P _ ih g => cvN C P fun q => ih fun t => g (q::t)) l
theorem cvL_ok {S : Shape} : ∀ {l : List Q} {g : List QN → Bool}, cvL (cn S) l g = true → ∃ m, g m = true ∧ m.map (toQ S) = l
  | [],_,h => ⟨[],h,rfl⟩
  | P::l,g,h => by
    obtain ⟨q,h₁,h₂⟩ := cvN_ok (P:=P) (g:=fun q => cvL (cn S) l fun t => g (q::t)) h
    obtain ⟨m,h₃,h₄⟩ := cvL_ok h₁
    exact ⟨q::m,h₃,by rw [List.map_cons,h₂,h₄]⟩
/-- The value for the plain operations. -/
noncomputable def bkQ (C : CN) (p : QN) : Q :=
  QN.rec (motive := fun _ => Q) (fun A X Y w z r => ⟨FR.zsub A (CN.al C),FR.zsub X (CN.oq C),FR.zsub Y (CN.oq C),w,z,r⟩) p
theorem bkQ_eq (S : Shape) (p : QN) : bkQ (cn S) p = toQ S p := by
  obtain ⟨A,X,Y,w,z,r⟩ := p
  exact qext (FR.zsub_eq _ _) (FR.zsub_eq _ _) (FR.zsub_eq _ _) rfl rfl rfl
/-- `toQ p = P`. -/
noncomputable def eqN (C : CN) (p : QN) (P : Q) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => Q.rec (motive := fun _ => Bool) (fun a b c w' z' r' =>
    iN (FR.add a (Int.ofNat (CN.al C))) fun a => iN (FR.add b (Int.ofNat (CN.oq C))) fun b => iN (FR.add c (Int.ofNat (CN.oq C))) fun c =>
    BW.both (Nat.beq A a) (BW.both (Nat.beq X b) (BW.both (Nat.beq Y c) (BW.both (Nat.beq w w') (BW.both (Nat.beq z z') (Nat.beq r r')))))) P) p
theorem eqN_ok {S : Shape} {p : QN} {P : Q} (h : eqN (cn S) p P = true) : toQ S p = P := by
  obtain ⟨A,X,Y,w,z,r⟩ := p
  obtain ⟨a,b,c,w',z',r'⟩ := P
  obtain ⟨A',hA,h⟩ := iN_ok h
  obtain ⟨X',hX,h⟩ := iN_ok h
  obtain ⟨Y',hY,h⟩ := iN_ok h
  rw [FR.add_eq] at hA hX hY
  simp only [BW.both_iff,Nat.beq_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  refine qext ?_ ?_ ?_ rfl rfl rfl
  · show (A:ℤ)-S.lim = a
    rw [←hA]
    show a+(S.lim:ℤ)-S.lim = a
    ring
  · show (X:ℤ)-oQ S = b
    rw [←hX]
    show b+(oQ S:ℤ)-oQ S = b
    ring
  · show (Y:ℤ)-oQ S = c
    rw [←hY]
    show c+(oQ S:ℤ)-oQ S = c
    ring

/-! ### Polynomials -/
/-- Sum of `e` packs, not brought back: the raised parts are counted by `e`. -/
noncomputable def toO (S : Shape) (e A X Y w z r : ℕ) : Q := ⟨(A:ℤ)-e*S.lim,(X:ℤ)-e*oQ S,(Y:ℤ)-e*oQ S,w,z,r⟩
/-- `S.tidy (2*y-A)`. -/
noncomputable def chebN (C : CN) (y D : QN) (g : QN → Bool) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => QN.rec (motive := fun _ => Bool) (fun A' X' Y' w' z' r' =>
    tidyR C (Nat.mul 2 A) A' (Nat.mul 2 X) X' (Nat.mul 2 Y) Y' (Nat.add (Nat.mul 2 w) w') (Nat.add (Nat.mul 2 z) z') (Nat.add (Nat.mul 2 r) r') g) D) y
theorem chebN_ok {S : Shape} (hS : S.Fits) {y D : QN} {g : QN → Bool} (h : chebN (cn S) y D g = true) :
    ∃ q, g q = true ∧ toQ S q = S.tidy (((toQ S y).times 2).sub (toQ S D)) := by
  obtain ⟨A,X,Y,w,z,r⟩ := y
  obtain ⟨A',X',Y',w',z',r'⟩ := D
  obtain ⟨q,h₁,h₂⟩ := tidyR_ok hS h
  refine ⟨q,h₁,h₂.trans (congrArg S.tidy (qext ?_ ?_ ?_ rfl rfl rfl))⟩
  · show ((Nat.mul 2 A:ℕ):ℤ)-A'-S.lim = 2*((A:ℤ)-S.lim)-((A':ℤ)-S.lim)
    rw [FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 X:ℕ):ℤ)-X'-oQ S = 2*((X:ℤ)-oQ S)-((X':ℤ)-oQ S)
    rw [FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 Y:ℕ):ℤ)-Y'-oQ S = 2*((Y:ℤ)-oQ S)-((Y':ℤ)-oQ S)
    rw [FR.nmul]; push_cast; ring
noncomputable def polyN (C : CN) (v : QN) (l : List QN) : QN → QN → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => QN → QN → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ _ e a x y w z r k => k e a x y w z r)
    (fun c t ih A B e a x y w z r k => mulN C c A fun p => QN.rec (motive := fun _ => Bool) (fun a' x' y' w' z' r' =>
      List.rec (motive := fun _ => Bool) (k (Nat.succ e) (Nat.add a a') (Nat.add x x') (Nat.add y y') (Nat.add w w') (Nat.add z z') (Nat.add r r'))
        (fun _ _ _ => mulN C v B fun D => chebN C D A fun D =>
          ih B D (Nat.succ e) (Nat.add a a') (Nat.add x x') (Nat.add y y') (Nat.add w w') (Nat.add z z') (Nat.add r r') k) t) p) l
theorem toO_add (S : Shape) (e a x y w z r : ℕ) (p : QN) :
    toO S (Nat.succ e) (Nat.add a p.A) (Nat.add x p.X) (Nat.add y p.Y) (Nat.add w p.w) (Nat.add z p.z) (Nat.add r p.r) = (toO S e a x y w z r).add (toQ S p) := by
  refine qext ?_ ?_ ?_ rfl rfl rfl
  · show ((Nat.add a p.A:ℕ):ℤ)-(Nat.succ e:ℕ)*S.lim = ((a:ℤ)-e*S.lim)+((p.A:ℤ)-S.lim)
    rw [FR.nadd]; push_cast; ring
  · show ((Nat.add x p.X:ℕ):ℤ)-(Nat.succ e:ℕ)*oQ S = ((x:ℤ)-e*oQ S)+((p.X:ℤ)-oQ S)
    rw [FR.nadd]; push_cast; ring
  · show ((Nat.add y p.Y:ℕ):ℤ)-(Nat.succ e:ℕ)*oQ S = ((y:ℤ)-e*oQ S)+((p.Y:ℤ)-oQ S)
    rw [FR.nadd]; push_cast; ring
theorem polyN_ok {S : Shape} (hS : S.Fits) (v : QN) : ∀ (l : List QN) (A B : QN) (e a x y w z r : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
    polyN (cn S) v l A B e a x y w z r k = true → ∃ e' a' x' y' w' z' r', k e' a' x' y' w' z' r' = true ∧
      toO S e' a' x' y' w' z' r' = S.poly (toQ S v) (l.map (toQ S)) (toQ S A) (toQ S B) (toO S e a x y w z r)
  | [],_,_,e,a,x,y,w,z,r,_,h => ⟨e,a,x,y,w,z,r,h,rfl⟩
  | c::t,A,B,e,a,x,y,w,z,r,k,h => by
    obtain ⟨p,h₁,h₂⟩ := mulN_ok hS (P:=c) (R:=A) h
    rw [List.map_cons,Shape.poly,Q.force_eq,Q.force_eq,←h₂,←toO_add]
    cases t with
    | nil => exact ⟨_,_,_,_,_,_,_,h₁,rfl⟩
    | cons c' t =>
      obtain ⟨D,h₃,h₄⟩ := mulN_ok hS (P:=v) (R:=B) h₁
      obtain ⟨D',h₅,h₆⟩ := chebN_ok hS h₃
      rw [←h₄,←h₆]
      exact polyN_ok hS v (c'::t) B D' _ _ _ _ _ _ _ k h₅
noncomputable def unN (C : CN) : QN := ⟨Nat.add 72057594037927936 (CN.al C),CN.oq C,CN.oq C,0,0,0⟩
theorem unN_eq (S : Shape) : toQ S (unN (cn S)) = unitQ := by
  refine qext ?_ ?_ ?_ rfl rfl rfl
  · show ((Nat.add 72057594037927936 S.lim:ℕ):ℤ)-S.lim = ((ONE:ℕ):ℤ)
    rw [FR.nadd]; push_cast; simp [ONE]
  · exact sub_self _
  · exact sub_self _
/-- `Geo.sig`; `gi`, `sh`, `co` the packs of the geometry, `u₁-u₂` the node. -/
noncomputable def sigN (C : CN) (gi sh : QN) (co : List QN) (u₁ u₂ : ℕ) (m : QN) (g : QN → Bool) : Bool :=
  mulN C m gi fun t => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    subR (Nat.add (Nat.mul 2 A) u₁) (Nat.add (CN.al C) u₂) (Nat.mul 2 X) (CN.oq C) (Nat.mul 2 Y) (CN.oq C) (Nat.mul 2 w) (Nat.mul 2 z) (Nat.succ (Nat.mul 2 r)) fun v =>
    polyN C v co (unN C) v 0 0 0 0 0 0 0 fun e a x y w z r => QN.rec (motive := fun _ => Bool) (fun A X Y w' z' r' =>
      tidyR C (Nat.add a A) (Nat.mul e (CN.al C)) (Nat.add x X) (Nat.mul e (CN.oq C)) (Nat.add y Y) (Nat.mul e (CN.oq C)) (Nat.add w w') (Nat.add z z') (Nat.add r r') g) sh) t
theorem sigN_ok {S : Shape} (hS : S.Fits) {G : Geo} {N : Node} {gi sh m : QN} {co : List QN} {u₁ u₂ : ℕ} {g : QN → Bool}
    (h₁ : toQ S gi = G.ginv) (h₂ : toQ S sh = G.shift) (h₃ : co.map (toQ S) = G.coef) (h₄ : N.u = (u₁:ℤ)-u₂)
    (h : sigN (cn S) gi sh co u₁ u₂ m g = true) : ∃ q, g q = true ∧ toQ S q = G.sig S N (toQ S m) := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₅,h₆⟩ := mulN_ok hS h
  obtain ⟨v,h₇,h₈⟩ := subR_ok S h₅
  obtain ⟨e',a',x',y',w',z',r',h₉,hp⟩ := polyN_ok hS v co _ _ _ _ _ _ _ _ _ _ h₇
  obtain ⟨Ash,Xsh,Ysh,wsh,zsh,rsh⟩ := sh
  obtain ⟨q,h₁₀,h₁₁⟩ := tidyR_ok hS h₉
  refine ⟨q,h₁₀,h₁₁.trans ?_⟩
  have hv : toQ S v = G.arg S N (toQ S m) := by
    rw [h₈,Geo.arg,←h₁,←h₆]
    refine qext ?_ ?_ ?_ ?_ ?_ ?_
    · show ((Nat.add (Nat.mul 2 A) u₁:ℕ):ℤ)-(Nat.add S.lim u₂:ℕ)-S.lim = 2*((A:ℤ)-S.lim)+N.u
      rw [h₄,FR.nadd,FR.nmul,FR.nadd]; push_cast; ring
    · show ((Nat.mul 2 X:ℕ):ℤ)-(oQ S:ℕ)-oQ S = 2*((X:ℤ)-oQ S)+0
      rw [FR.nmul]; push_cast; ring
    · show ((Nat.mul 2 Y:ℕ):ℤ)-(oQ S:ℕ)-oQ S = 2*((Y:ℤ)-oQ S)+0
      rw [FR.nmul]; push_cast; ring
    · rfl
    · rfl
    · rfl
  have hz : toO S 0 0 0 0 0 0 0 = zeroQ := by
    refine qext ?_ ?_ ?_ rfl rfl rfl <;> simp [toO,zeroQ]
  unfold Geo.sig
  rw [Q.force_eq,←hv,←h₃,←h₂,←unN_eq S,←hz,←hp]
  refine congrArg S.tidy (qext ?_ ?_ ?_ rfl rfl rfl)
  · show ((Nat.add a' Ash:ℕ):ℤ)-(Nat.mul e' S.lim:ℕ)-S.lim = ((a':ℤ)-e'*S.lim)+((Ash:ℤ)-S.lim)
    rw [FR.nadd,FR.nmul]; push_cast; ring
  · show ((Nat.add x' Xsh:ℕ):ℤ)-(Nat.mul e' (oQ S):ℕ)-oQ S = ((x':ℤ)-e'*oQ S)+((Xsh:ℤ)-oQ S)
    rw [FR.nadd,FR.nmul]; push_cast; ring
  · show ((Nat.add y' Ysh:ℕ):ℤ)-(Nat.mul e' (oQ S):ℕ)-oQ S = ((y':ℤ)-e'*oQ S)+((Ysh:ℤ)-oQ S)
    rw [FR.nadd,FR.nmul]; push_cast; ring
/-- `S.tidy (s-U)`. -/
noncomputable def relN (C : CN) (U s : QN) (g : QN → Bool) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => QN.rec (motive := fun _ => Bool) (fun A' X' Y' w' z' r' =>
    tidyR C (Nat.add A (CN.al C)) A' (Nat.add X (CN.oq C)) X' (Nat.add Y (CN.oq C)) Y' (Nat.add w w') (Nat.add z z') (Nat.add r r') g) U) s
theorem relN_ok {S : Shape} (hS : S.Fits) {U s : QN} {g : QN → Bool} (h : relN (cn S) U s g = true) :
    ∃ q, g q = true ∧ toQ S q = S.tidy ((toQ S s).sub (toQ S U)) := by
  obtain ⟨A,X,Y,w,z,r⟩ := s
  obtain ⟨A',X',Y',w',z',r'⟩ := U
  obtain ⟨q,h₁,h₂⟩ := tidyR_ok hS h
  refine ⟨q,h₁,h₂.trans (congrArg S.tidy (qext ?_ ?_ ?_ rfl rfl rfl))⟩
  · show ((Nat.add A S.lim:ℕ):ℤ)-A'-S.lim = ((A:ℤ)-S.lim)-((A':ℤ)-S.lim)
    rw [FR.nadd]; push_cast; ring
  · show ((Nat.add X (oQ S):ℕ):ℤ)-X'-oQ S = ((X:ℤ)-oQ S)-((X':ℤ)-oQ S)
    rw [FR.nadd]; push_cast; ring
  · show ((Nat.add Y (oQ S):ℕ):ℤ)-Y'-oQ S = ((Y:ℤ)-oQ S)-((Y':ℤ)-oQ S)
    rw [FR.nadd]; push_cast; ring
end W10
