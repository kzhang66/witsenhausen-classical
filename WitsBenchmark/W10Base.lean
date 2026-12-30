/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.E19Pk_T

public import WitsBenchmark.V21Use


public import WitsBenchmark.E19ProdDefs

/- Source module: W10Fast -/
@[expose] public section

/-! **Products of packs with stored constants and forced intermediate values.** Same numbers as `Shape.mul`, `Shape.tidy`;
only the work of the kernel is smaller. -/
namespace W10
open W19
set_option autoImplicit false
set_option maxRecDepth 4000

/-- The constants of a shape that a product needs; `q` is the shift of the product. -/
structure Pre where
  off : ℕ
  k : ℕ
  one : ℕ
  low : ℕ
  top : ℕ
  lim : ℕ
  pad : ℕ
  mask : ℕ
  oq : ℕ
  dif : ℕ
  s : ℕ
noncomputable def pre (S : Shape) : Pre :=
  ⟨S.F.off,S.F.k,S.F.one,S.F.low,S.F.top,S.lim,S.pad,
    Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) S.s)) 1),FR.offq S S.s,Nat.sub S.F.off (FR.offq S S.s),S.s⟩
noncomputable def preK {α : Type} (S : Shape) (g : Pre → α) : α :=
  Shape.rec (motive := fun _ => α) (fun F _ s lim pad _ =>
    Fmt.rec (motive := fun _ => α) (fun k one off low top =>
    sN off fun off => sN k fun k => sN one fun one => sN low fun low => sN top fun top => sN lim fun lim =>
    sN pad fun pad => sN s fun s => sN (Nat.mul one (Nat.pow 2 (Nat.sub k s))) fun oq =>
    sN (Nat.mul one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ k) s)) 1)) fun mask => sN (Nat.sub off oq) fun dif =>
    g ⟨off,k,one,low,top,lim,pad,mask,oq,dif,s⟩) F) S
theorem preK_eq {α : Type} (S : Shape) (g : Pre → α) : preK S g = g (pre S) := by
  obtain ⟨⟨k,one,off,low,top⟩,L,s,lim,pad,unit⟩ := S
  simp only [preK,sN_eq]
  rfl

/-- Sum of the absolute digits from the raised value. -/
noncomputable def szN (K : Pre) (u : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u K.k) K.one) K.low)) K.top)
    (Nat.mod (Nat.sub (Nat.add (Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u K.k) K.one) K.low)) K.off) u) K.top)
noncomputable def cutQ (K : Pre) (N : ℤ) : ℕ := Nat.land (Nat.shiftRight (FR.toN (FR.add N (Int.ofNat K.off))) K.s) K.mask
/-- `Shape.down` for the shift of the products. -/
noncomputable def downQ (K : Pre) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (FR.mag P) K.s)⟩
    (⟨FR.shr P.a K.s,FR.zsub (cutQ K P.b) K.oq,FR.zsub (cutQ K P.c) K.oq,szN K (Nat.add (cutQ K P.b) K.dif),szN K (Nat.add (cutQ K P.c) K.dif),
      Nat.add (Nat.shiftRight P.r K.s) K.pad⟩) (Bool.and (Nat.blt P.w K.lim) (Nat.blt P.z K.lim))
theorem offq_le {S : Shape} (hS : S.Fits) (q : ℕ) : FR.offq S q ≤ S.F.off := by
  rw [hS.fmt.off]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
theorem downQ_eq {S : Shape} (hS : S.Fits) (P : Q) : downQ (pre S) P = S.down S.s P := by
  rw [←FR.downA_eq,←FR.downB_eq S (offq_le hS _)]
  rfl
noncomputable def qK {α : Type} (P : Q) (g : ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → α) : α := Q.rec (motive := fun _ => α) g P
theorem qK_eq {α : Type} (P : Q) (g : ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → α) : qK P g = g P.a P.b P.c P.w P.z P.r := rfl
/-- **The product.** Only the entries of the result are forced: the kernel keeps the values of equal terms itself, and
forcing a long number costs about as much as an operation. -/
noncomputable def mulK {α : Type} (K : Pre) (P R : Q) (g : Q → α) : α := (downQ K (FR.raw P R)).fc g
theorem mulK_eq {α : Type} {S : Shape} (hS : S.Fits) (P R : Q) (g : Q → α) :
    mulK (pre S) P R g = g (S.mul P R) := by
  rw [mulK,Q.fc_eq,downQ_eq hS,FR.raw_eq]
  rfl
noncomputable def szK {α : Type} (K : Pre) (u : ℕ) (g : ℕ → α) : α := sN (szN K u) g
theorem szK_eq {α : Type} (S : Shape) (u : ℕ) (g : ℕ → α) : szK (pre S) u g = g (FR.sizeU S u) := by
  rw [szK,sN_eq]; rfl
/-- Sum of the absolute digits. -/
noncomputable def sizK {α : Type} (K : Pre) (N : ℤ) (g : ℕ → α) : α :=
  Int.rec (motive := fun _ => α) (fun u => szK K u g)
    (fun _ => sN (Nat.add (Nat.mod (Nat.land 0 (Nat.mul (Nat.land (Nat.shiftRight 0 K.k) K.one) K.low)) K.top)
      (Nat.mod (FR.abs N) K.top)) g) (FR.add N (Int.ofNat K.off))
theorem sizK_eq {α : Type} (S : Shape) (N : ℤ) (g : ℕ → α) : sizK (pre S) N g = g (S.F.size N) := by
  rw [←FR.size_eq]
  unfold sizK FR.size
  rw [show (pre S).off = S.F.off from rfl]
  generalize FR.add N (Int.ofNat S.F.off) = t
  cases t with
  | ofNat u => exact szK_eq S u g
  | negSucc u => exact sN_eq _ g
/-- `Shape.tidy`; the argument must be a literal. -/
noncomputable def tidyK {α : Type} (K : Pre) (A : Q) (g : Q → α) : α :=
  qK A fun a b c w z r => Bool.rec (motive := fun _ => α) (g ⟨a,b,c,w,z,r⟩)
    (sizK K b fun w => sizK K c fun z => g ⟨a,b,c,w,z,r⟩) (Bool.and (Nat.blt w K.lim) (Nat.blt z K.lim))
theorem tidyK_eq {α : Type} (S : Shape) (A : Q) (g : Q → α) : tidyK (pre S) A g = g (S.tidy A) := by
  unfold tidyK Shape.tidy
  rw [qK_eq]
  rw [show (pre S).lim = S.lim from rfl]
  change _ = g (bif Bool.and (Nat.blt A.w S.lim) (Nat.blt A.z S.lim) then _ else _)
  generalize Bool.and (Nat.blt A.w S.lim) (Nat.blt A.z S.lim) = t
  cases t
  · rfl
  · simp only [sizK_eq]; rfl
end W10
end

/- Source module: W10Site -/
@[expose] public section

/-! **The site test with one rounding for each column.** At a site with signal `β` the packs `V m` of `exp(-β^2/2) (4β)^m` are
computed once; the entry of a column is the sum of the unrounded products with the accumulated coefficients. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option maxHeartbeats 100000

/-! ### Sum of products -/
/-- `A + ∑ P_m V_m`, unrounded. -/
def dotR : List Q → List Q → Q → Q
  | P::l,V::m,A => dotR l m (A.add (P.raw V))
  | _,_,A => A
theorem dotR_ok {S : Shape} {M : Marks S.L} {e e' : ℕ} : ∀ {l m : List Q} {x v : ℕ → ℝ} {a : ℝ} {A : Q}, HasL S M e x l →
    HasL S M e' v m → l.length = m.length → Mem S M (e+e') a A →
    Mem S M (e+e') (a+∑ i ∈ range l.length, x i*v i) (dotR l m A)
  | [],[],_,_,_,_,_,_,_,h => by simpa [dotR] using h
  | P::l,V::m,x,v,a,A,hx,hv,hl,h => by
    have h₁ := dotR_ok (a:=a+x 0*v 0) hx.2 hv.2 (by simpa using hl) (h.add (hx.1.mulRaw hv.1))
    rw [List.length_cons,sum_range_succ']
    have e₁ : a+(∑ i ∈ range l.length, x (i+1)*v (i+1)+x 0*v 0) = a+x 0*v 0+∑ i ∈ range l.length, x (i+1)*v (i+1) := by ring
    rw [e₁]
    exact h₁
  | [],_::_,_,_,_,_,_,_,hl,_ => by simp at hl
  | _::_,[],_,_,_,_,_,_,hl,_ => by simp at hl

/-- Value at scale `2^112` of a column; `r` the accumulated entry, `V` the packs of `E y^m`. -/
def colQ (S : Shape) (r : List Q × ℕ × ℕ) (V : List Q) (E : ℕ) : Q :=
  (S.tidy (dotR r.1 V zeroQ)).pad (r.2.1*E+r.2.2*2^56)
theorem colQ_ok {S : Shape} {M : Marks S.L} (hS : S.Fits) (hs : S.s = 56) {β : ℝ} {B : Q} (hB : Mem S M 56 β B)
    {r : List Q × ℕ × ℕ} {x : ℕ → ℝ} {err far : ℝ} (hx : HasL S M 56 x r.1) (h₁ : |err| *2^56 ≤ r.2.1) (h₂ : |far| *2^56 ≤ r.2.2) :
    Mem S M 112 (Real.exp (-(β^2/2))*(∑ m ∈ range r.1.length, x m*(4*β)^m+err)+far)
      (colQ S r (S.pows (B.times 4) r.1.length (S.gexp (S.sq B))) (S.gexp (S.sq B)).mag) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h4 : Mem S M 56 (4*β) (B.times 4) := by
    have := hB.times 4
    push_cast at this
    exact this
  have hE := (hB.sq hS hs).gexp hS hs
  obtain ⟨hV,hl⟩ := pows_ok hS hs h4 r.1.length hE
  have h := (dotR_ok hx hV hl.symm (zeroQ_ok S M (56+56))).tidy hS
  refine h.weaken ?_
  have hm := hE.mag
  rw [abs_mul,abs_of_pos hp] at hm
  have e : (Real.exp (-(β^2/2))*(∑ m ∈ range r.1.length, x m*(4*β)^m+err)+far)*2^(56+56)-
      (0+∑ i ∈ range r.1.length, x i*(Real.exp (-(β^2/2))*(4*β)^i))*2^(56+56) =
      (err*2^56)*(Real.exp (-(β^2/2))*2^56)+(far*2^56)*2^56 := by
    have : ∑ i ∈ range r.1.length, x i*(Real.exp (-(β^2/2))*(4*β)^i) =
        Real.exp (-(β^2/2))*∑ m ∈ range r.1.length, x m*(4*β)^m := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this,pow_add]
    ring
  rw [e]
  have ha : |err*2^56| ≤ (r.2.1:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  have hb : |far*2^56| ≤ (r.2.2:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  have hc : |Real.exp (-(β^2/2))*2^56| ≤ ((S.gexp (S.sq B)).mag:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (far*2^56),abs_of_pos hp]
  push_cast
  exact add_le_add (mul_le_mul ha hc (abs_nonneg _) (Nat.cast_nonneg _)) ((mul_le_mul_of_nonneg_right hb hp.le).trans_eq (by norm_num))

/-- From scale `2^112` to `2^56`. -/
theorem lower {V : ℝ} {a : ℤ} {d : ℕ} (h : |V*2^112-(a:ℝ)| ≤ (d:ℝ)) : |V*2^56-((Int.shiftRight a 56:ℤ):ℝ)| ≤ ((d >>> 56+2:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₁ : Int.shiftRight a 56 = a/2^56 := by
    have := Int.shiftRight_eq_div_pow a 56
    push_cast at this
    exact this
  rw [h₁]
  have h₂ : (((a/2^56:ℤ):ℝ))*2^56 ≤ a := by exact_mod_cast Int.ediv_mul_le a (by norm_num : (2^56:ℤ) ≠ 0)
  have h₃ : (a:ℝ) < (((a/2^56:ℤ):ℝ)+1)*2^56 := by exact_mod_cast Int.lt_ediv_add_one_mul_self a (by norm_num : (0:ℤ) < 2^56)
  have h₄ : (d:ℝ) < ((d >>> 56:ℕ):ℝ)*2^56+2^56 := by
    rw [Nat.shiftRight_eq_div_pow]
    have := Nat.lt_div_mul_add (a:=d) (b:=2^56) (by positivity)
    exact_mod_cast this
  have h₅ : V*2^112 = V*2^56*2^56 := by ring
  rw [h₅,abs_le] at h
  generalize a/2^56 = q at h₂ h₃ ⊢
  push_cast
  rw [abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Column test at a site. -/
def colT (S : Shape) (H : ℕ) (r : List Q × ℕ × ℕ) (V : List Q) (E : ℕ) (L : ℤ) (lam : ℕ) (mid rad : ℤ) : Bool :=
  bulkOK Dk H lam L (Int.shiftRight (colQ S r V E).a 56) ((colQ S r V E).dev >>> 56+2) mid rad
/-- All columns of a site with signal pack `B`; every column has `N` coefficients. -/
def siteN (P : Panel) (N n : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (B : Q) (z : Rec.Site) : Bool :=
  (List.range n).all fun c => Nat.beq (acc c).1.length N &&
    colT P.S P.H (acc c) (P.S.pows (B.times 4) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag (LI c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}
/-- **The sample inequality from the new test** (statement of `W21.site_real`). -/
theorem site_real (hP : PanelOK P M D) {segs : List Seg} {Ts : List Total} (hS : W21.SegsFar P M D Y J segs Ts)
    (hch : chainOK (-(57*P.H)) segs (57*P.H+1) = true) (hH : 0 < P.H) {N n i c : ℕ} (hi : i < D.C)
    (hc : c < P.U) (hn : c < n) {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B)
    (hβ : |β| * 2^56 ≤ (cellAt P i).bz) {LI : ℕ → ℤ} {lam : ℕ → ℕ} (hl : 0 < lam c)
    {acc : ℕ → List Q × ℕ × ℕ} (ha : siteAcc P.MT i c segs Ts = acc c) {z : Rec.Site}
    (h : siteN P N n LI lam acc B z = true) :
    |(0.04*((LI c:ℝ)/Dk)-Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
        siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i)/P.H)/((lam c:ℝ)/Dk)-
          (Rec.atD z.u c:ℝ)/2^36|+6e-7 ≤ (Rec.atD z.ρ c:ℝ)/2^36 := by
  unfold siteN at h
  rw [List.all_eq_true] at h
  have hb := h c (List.mem_range.mpr hn)
  rw [Bool.and_eq_true,Nat.beq_eq] at hb
  obtain ⟨hN,hb⟩ := hb
  subst hN
  obtain ⟨x,err,far,h₁,h₂,h₃,h₄,h₅⟩ := W21.siteAcc_ok hP hi hc hβ segs Ts hS
  rw [ha] at h₁ h₂ h₃ h₄
  have hV := (colQ_ok hP.fits hP.s56 hB h₁ h₃ h₄).dev
  rw [h₂,←h₅,←mesh_segs P.H _ segs hch,←h₂] at hV
  have e : Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
      siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i) =
      ∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), siteTerm P D Y J i c β j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold siteTerm sP
    ring
  rw [e]
  exact bulk_entry Dk_pos' (lower hV) hH hl hb

/-! ### Forms for the kernel -/
/-- `A.add (P.raw V)` with every entry forced; `G` is the size of `V`. -/
noncomputable def stepK {α : Type} (P V A : Q) (g : Q → α) : α := (FR.qadd A (FR.raw P V)).fc g
theorem stepK_eq {α : Type} (P V A : Q) (g : Q → α) : stepK P V A g = g (A.add (P.raw V)) := by
  rw [stepK,Q.fc_eq,FR.qadd_eq,FR.raw_eq]
noncomputable def dotK {α : Type} (l : List Q) : List Q → Q → (Q → α) → α :=
  List.rec (motive := fun _ => List Q → Q → (Q → α) → α) (fun _ A g => g A)
    (fun P _ ih m A g => List.rec (motive := fun _ => α) (g A) (fun V m _ => stepK P V A fun A => ih m A g) m) l
theorem dotK_eq {α : Type} (l m : List Q) (A : Q) (g : Q → α) : dotK l m A g = g (dotR l m A) := by
  induction l generalizing m A with
  | nil => rfl
  | cons P l ih =>
    cases m with
    | nil => rfl
    | cons V m =>
      show stepK P V A (fun A => dotK l m A g) = _
      rw [stepK_eq,ih]
      rfl
/-- `Shape.pows`. -/
noncomputable def powsK {α : Type} (K : Pre) (y : Q) (n : ℕ) : Q → (List Q → α) → α :=
  Nat.rec (motive := fun _ => Q → (List Q → α) → α) (fun _ g => g []) (fun _ ih z g => mulK K z y fun t => ih t fun l => g (z::l)) n
theorem powsK_eq {α : Type} {S : Shape} (hS : S.Fits) (y : Q) (n : ℕ) (z : Q) (g : List Q → α) :
    powsK (pre S) y n z g = g (S.pows y n z) := by
  induction n generalizing z g with
  | zero => rfl
  | succ n ih =>
    show mulK (pre S) z y (fun t => powsK (pre S) y n t fun l => g (z::l)) = _
    rw [mulK_eq hS,ih,Shape.pows,Q.force_eq]

/-- `bulkOK` with the constant products given: `h₁ = 10^7*H*2^56*L`, `h₂ = 25*10^7*Dk`, `h₃ = 25*10^7*H*lam*2^20`, `h₄ = 150*H*lam*2^56`. -/
noncomputable def bulkK (h₁ : ℤ) (h₂ h₃ h₄ : ℕ) (a : ℤ) (dv : ℕ) (mid rad : ℤ) : Bool :=
  FR.le (Int.ofNat (Nat.add (Nat.add (FR.abs (FR.sub (FR.sub h₁ (FR.mul (Int.ofNat h₂) a)) (FR.mul mid (Int.ofNat h₃)))) (Nat.mul h₂ dv)) h₄))
    (FR.mul rad (Int.ofNat h₃))
theorem bulkK_eq {D : ℕ} {D' : ℤ} (hD : (D:ℤ) = 25*10^7*D') (H lam : ℕ) (L a : ℤ) (dv : ℕ) (mid rad : ℤ) :
    bulkK (10^7*(H:ℤ)*2^56*L) D (25*10^7*H*lam*2^20) (150*H*lam*2^56) a dv mid rad = bulkOK D' H lam L a dv mid rad := by
  have e₃ : ((25*10^7*H*lam*2^20:ℕ):ℤ) = 25*10^7*(H:ℤ)*(lam:ℤ)*2^20 := by push_cast; rfl
  have e₄ : ((150*H*lam*2^56:ℕ):ℤ) = 150*(H:ℤ)*(lam:ℤ)*2^56 := by push_cast; rfl
  unfold bulkK bulkOK
  rw [FR.le_eq]
  simp only [FR.sub_eq,FR.mul_eq,FR.abs_eq,FR.nadd,FR.nmul,FR.iofn,Nat.cast_add,Nat.cast_mul D dv,Int.natCast_natAbs,e₃,e₄,hD]
theorem Dk_lit : ((332306998946228968225951765070086144000000000000000000000:ℕ):ℤ) = 25*10^7*Dk := by norm_num [Dk]
/-- Data of a column at a cell: number, accumulated entry, constants of the test. -/
structure Col where
  c : ℕ
  P : List Q
  r₁ : ℕ
  r₂ : ℕ
  h₁ : ℤ
  h₃ : ℕ
  h₄ : ℕ
noncomputable def listK {α : Type} (l : List Q) : (List Q → α) → α :=
  List.rec (motive := fun _ => (List Q → α) → α) (fun g => g []) (fun x _ ih g => x.fc fun y => ih fun t => g (y::t)) l
theorem listK_eq {α : Type} (l : List Q) (g : List Q → α) : listK l g = g l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    show x.fc (fun y => listK l fun t => g (y::t)) = _
    rw [Q.fc_eq,ih]
def mkCol (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (c : ℕ) : Col :=
  ⟨c,(acc c).1,(acc c).2.1,(acc c).2.2*2^56,10^7*(H:ℤ)*2^56*LI c,25*10^7*H*lam c*2^20,150*H*lam c*2^56⟩
/-- The columns `c, c+1, ..., c+n-1`. -/
noncomputable def colsK {α : Type} (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (n : ℕ) : ℕ → (List Col → α) → α :=
  Nat.rec (motive := fun _ => ℕ → (List Col → α) → α) (fun _ g => g [])
    (fun _ ih c g => Prod.rec (motive := fun _ => α) (fun P r => Prod.rec (motive := fun _ => α) (fun r₁ r₂ =>
      listK P fun P => sN r₁ fun r₁ => sN (Nat.mul r₂ 72057594037927936) fun r₂ => sZ (LI c) fun L => sN (lam c) fun l =>
      sZ (FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) L) fun h₁ =>
      sN (Nat.mul (Nat.mul (Nat.mul 250000000 H) l) 1048576) fun h₃ => sN (Nat.mul (Nat.mul (Nat.mul 150 H) l) 72057594037927936) fun h₄ =>
      sN (Nat.succ c) fun c' => ih c' fun t => g (⟨c,P,r₁,r₂,h₁,h₃,h₄⟩::t)) r) (acc c)) n
theorem colsK_eq {α : Type} (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (n c : ℕ) (g : List Col → α) :
    colsK H LI lam acc n c g = g ((List.range' c n).map (mkCol H LI lam acc)) := by
  induction n generalizing c g with
  | zero => rfl
  | succ n ih =>
    have e : mkCol H LI lam acc c = ⟨c,(acc c).1,(acc c).2.1,Nat.mul (acc c).2.2 72057594037927936,
        FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) (LI c),
        Nat.mul (Nat.mul (Nat.mul 250000000 H) (lam c)) 1048576,Nat.mul (Nat.mul (Nat.mul 150 H) (lam c)) 72057594037927936⟩ := by
      unfold mkCol
      rw [FR.mul_eq]
      norm_num [FR.nmul]
    rw [List.range'_succ,List.map_cons,e]
    show (listK (acc c).1 fun P => sN (acc c).2.1 fun r₁ => sN (Nat.mul (acc c).2.2 72057594037927936) fun r₂ => sZ (LI c) fun L => sN (lam c) fun l =>
      sZ (FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) L) fun h₁ =>
      sN (Nat.mul (Nat.mul (Nat.mul 250000000 H) l) 1048576) fun h₃ => sN (Nat.mul (Nat.mul (Nat.mul 150 H) l) 72057594037927936) fun h₄ =>
      sN (Nat.succ c) fun c' => colsK H LI lam acc n c' fun t => g (⟨c,P,r₁,r₂,h₁,h₃,h₄⟩::t)) = _
    simp only [listK_eq,sN_eq,sZ_eq,ih]
    try rfl
theorem pad_dev (A : Q) (n : ℕ) : (A.pad n).dev = A.w+A.z+(A.r+n) := rfl
theorem pad_a (A : Q) (n : ℕ) : (A.pad n).a = A.a := rfl
/-- One column at a site. -/
noncomputable def colK (h₂ : ℕ) (K : Pre) (N : ℕ) (V : List Q) (E : ℕ) (u ρ : List ℤ) (C : Col) : Bool :=
  Col.rec (motive := fun _ => Bool) (fun c P r₁ r₂ h₁ h₃ h₄ => Bool.and (Nat.beq P.length N)
    (dotK P V zeroQ fun A => tidyK K A fun A => qK A fun a _ _ w z r =>
      sZ (FR.shr a 56) fun a => sN (Nat.add (Nat.shiftRight (Nat.add (Nat.add w z) (Nat.add r (Nat.add (Nat.mul r₁ E) r₂))) 56) 2) fun d =>
      bulkK h₁ h₂ h₃ h₄ a d (Rec.atD u c) (Rec.atD ρ c))) C
set_option maxRecDepth 20000 in
theorem colK_eq {h₂ : ℕ} (hD : (h₂:ℤ) = 25*10^7*Dk) (P : Panel) (N : ℕ) (V : List Q) (E : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (z : Rec.Site) (c : ℕ) :
    colK h₂ (pre P.S) N V E z.u z.ρ (mkCol P.H LI lam acc c) =
      (Nat.beq (acc c).1.length N && colT P.S P.H (acc c) V E (LI c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)) := by
  unfold mkCol colT colQ
  obtain ⟨r₂,h_r₂⟩ : ∃ z, z = (acc c).2.2*2^56 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_r₂]
  rw [pad_dev,pad_a]
  obtain ⟨h₃,h_h₃⟩ : ∃ z, z = 25*10^7*P.H*lam c*2^20 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₃]
  have hd := h_h₃.symm
  obtain ⟨h₄,h_h₄⟩ : ∃ z, z = 150*P.H*lam c*2^56 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₄]
  have he := h_h₄.symm
  obtain ⟨h₁,h_h₁⟩ : ∃ z, z = 10^7*(P.H:ℤ)*2^56*LI c := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₁]
  have hf := h_h₁.symm
  unfold colK
  simp only [dotK_eq,tidyK_eq,qK_eq,sN_eq,sZ_eq]
  rw [←bulkK_eq hD,FR.shr_eq,hd,he,hf]
  simp only [FR.nadd,FR.nmul,FR.nshr]
  try rfl
/-- All columns at a site; `B` a literal. -/
noncomputable def siteK (h₂ : ℕ) (K : Pre) (S : Shape) (N : ℕ) (Cs : List Col) (B : Q) (z : Rec.Site) : Bool :=
  (FR.times (Int.ofNat 4) B).fc fun y => (FR.gexp S (FR.sq S B)).fc fun E => sN (FR.mag E) fun e =>
  powsK K y N E fun V => Rec.Site.rec (motive := fun _ => Bool) (fun _ _ u ρ =>
    List.rec (motive := fun _ => Bool) true (fun C _ ih => Bool.and (colK h₂ K N V e u ρ C) ih) Cs) z
theorem siteK_eq {h₂ : ℕ} (hD : (h₂:ℤ) = 25*10^7*Dk) {P : Panel} (hS : P.S.Fits) (N n : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (B : Q) (z : Rec.Site) :
    siteK h₂ (pre P.S) P.S N ((List.range' 0 n).map (mkCol P.H LI lam acc)) B z = siteN P N n LI lam acc B z := by
  obtain ⟨zm,zd,u,ρ⟩ := z
  unfold siteK siteN
  simp only [Q.fc_eq,sN_eq,powsK_eq hS,FR.times_eq,FR.gexp_eq,FR.sq_eq,FR.mag_eq]
  rw [List.range_eq_range']
  have key : ∀ l : List ℕ, List.rec (motive := fun _ => Bool) true (fun C _ ih => Bool.and (colK h₂ (pre P.S) N
      (P.S.pows (B.times (Int.ofNat 4)) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag u ρ C) ih) (l.map (mkCol P.H LI lam acc)) =
      l.all fun c => Nat.beq (acc c).1.length N &&
        colT P.S P.H (acc c) (P.S.pows (B.times 4) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag (LI c) (lam c) (Rec.atD u c) (Rec.atD ρ c) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.all_cons,←ih,←colK_eq hD P N _ _ LI lam acc ⟨zm,zd,u,ρ⟩ c]
      rfl
  exact key _
end W10
end

/- Source module: W10Geo -/
@[expose] public section

/-! **Geometry of the sites in the fast form**, and the kernel test of all sites of a cell. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000

/-- `Shape.poly`; the last recurrence step is left out. -/
noncomputable def polyK {α : Type} (K : Pre) (v : Q) (l : List Q) : Q → Q → Q → (Q → α) → α :=
  List.rec (motive := fun _ => Q → Q → Q → (Q → α) → α) (fun _ _ o g => g o)
    (fun c t ih A B o g => mulK K c A fun y => (FR.qadd o y).fc fun o => List.rec (motive := fun _ => α) (g o)
      (fun _ _ _ => mulK K v B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK K y fun y => ih B y o g) t) l
theorem polyK_eq {α : Type} {S : Shape} (hS : S.Fits) (v : Q) (l : List Q) (A B o : Q) (g : Q → α) :
    polyK (pre S) v l A B o g = g (S.poly v l A B o) := by
  induction l generalizing A B o g with
  | nil => rfl
  | cons c t ih =>
    show mulK (pre S) c A (fun y => (FR.qadd o y).fc fun o => List.rec (motive := fun _ => α) (g o)
      (fun _ _ _ => mulK (pre S) v B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK (pre S) y fun y =>
        polyK (pre S) v t B y o g) t) = _
    rw [mulK_eq hS,Q.fc_eq,FR.qadd_eq,Shape.poly,Q.force_eq,Q.force_eq]
    cases t with
    | nil => rfl
    | cons c' t =>
      show mulK (pre S) v B _ = _
      rw [mulK_eq hS,Q.fc_eq,tidyK_eq,ih,FR.qsub_eq,FR.times_eq]
      rfl
/-- `Geo.sig`. -/
noncomputable def sigK {α : Type} (K : Pre) (G : Geo) (N : Node) (m : Q) (g : Q → α) : α :=
  mulK K m G.ginv fun t => (FR.qadd (FR.times (Int.ofNat 2) t) ⟨N.u,Int.ofNat 0,Int.ofNat 0,0,0,1⟩).fc fun v =>
  polyK K v G.coef unitQ v zeroQ fun p => (FR.qadd p G.shift).fc fun q => tidyK K q g
theorem sigK_eq {α : Type} {S : Shape} (hS : S.Fits) (G : Geo) (N : Node) (m : Q) (g : Q → α) :
    sigK (pre S) G N m g = g (G.sig S N m) := by
  unfold sigK Geo.sig Geo.arg
  rw [mulK_eq hS,Q.fc_eq,polyK_eq hS,Q.fc_eq,tidyK_eq,Q.force_eq]
  simp only [FR.qadd_eq,FR.times_eq]
  rfl

variable (T : Table)
/-- `Table.axis` from the power `X` of its slot. -/
noncomputable def axQ (X : ℤ) (k : ℤ) : Q := ⟨Int.ofNat 0,FR.mul k X,Int.ofNat 0,FR.abs k,0,1⟩
def axP (S : Shape) (j : ℕ) : ℤ := (2^(S.F.k+1):ℤ)^(T.at_ j)
theorem axQ_eq (S : Shape) (j : ℕ) (k : ℤ) : axQ (axP T S j) k = T.axis S j k := by
  unfold axQ axP Table.axis Shape.axis
  rw [FR.mul_eq,FR.abs_eq]
  rfl
/-- `Table.travel` from the two reaches. -/
noncomputable def travK (r₀ r₁ : ℕ) (N : Node) : ℕ :=
  Nat.add (Nat.succ (Nat.div (Nat.add (Nat.mul (FR.toN (FR.add N.p (Int.ofNat 1))) r₀) (Nat.mul (FR.toN (FR.add N.q (Int.ofNat 1))) r₁)) 72057594037927936)) T.skew
theorem travK_eq (i : ℕ) (N : Node) : travK T (T.reach i) (T.reach (i+1)) N = T.travel i N := by
  unfold travK Table.travel
  simp only [FR.toN_eq,FR.add_eq]
  norm_num [FR.nadd,FR.nmul,FR.ndiv,FR.nsucc]
/-- `Table.site`: `X` the power of the slot of the site, `A` the share of the window axis. -/
noncomputable def geomK {α : Type} (K : Pre) (X : ℤ) (A : Q) (r₀ r₁ : ℕ) (G : Geo) (U : Q) (N : Node) (g : Q → α) : α :=
  sN (travK T r₀ r₁ N) fun t => (FR.qadd (axQ X (Int.ofNat t)) A).fc fun m => sigK K G N m fun s => (FR.qsub s U).fc fun q => tidyK K q g
theorem geomK_eq {α : Type} {S : Shape} (hS : S.Fits) (G : Geo) (i : ℕ) (U : Q) (N : Node) (g : Q → α) :
    geomK T (pre S) (axP T S (T.n+1)) (T.axis S T.n T.skew) (T.reach i) (T.reach (i+1)) G U N g = g (T.site S G i U N) := by
  unfold geomK Table.site
  rw [sN_eq,Q.fc_eq,sigK_eq hS,Q.fc_eq,tidyK_eq,Q.force_eq,travK_eq,axQ_eq,FR.qadd_eq,FR.qsub_eq]
  rfl

/-! ### All sites of a cell -/
/-- `F` holds for the pairs of the two lists; the first list must not be shorter. -/
noncomputable def pairsK {α β : Type} (F : α → β → Bool) (l : List α) : List β → Bool :=
  fun m => List.rec (motive := fun _ => List α → Bool) (fun _ => true)
    (fun z _ ih l => List.rec (motive := fun _ => Bool) false (fun N l _ => Bool.and (F N z) (ih l)) l) m l
theorem pairsK_ok {α β : Type} {F : α → β → Bool} (d : α) (e : β) : ∀ {m : List β} {l : List α}, pairsK F l m = true →
    ∀ k < m.length, F (l.getD k d) (m.getD k e) = true
  | [],_,_,k,hk => absurd hk (Nat.not_lt_zero _)
  | _::_,[],h,_,_ => absurd h Bool.noConfusion
  | z::m,N::l,h,k,hk => by
    have h' : (F N z && pairsK F l m) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact h'.1
    | succ k => exact pairsK_ok d e h'.2 k (by simpa using hk)
/-- **Test of all sites of cell `i`** with `n` columns and `MT+1` coefficients. -/
noncomputable def cellN (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i : ℕ) (Z : List Rec.Site) : Bool :=
  Bool.and (Nat.beq Z.length 48) (preK P.S fun K => forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G => (cellAt P i).U.fc fun U =>
    sZ (axP T P.S (T.n+1)) fun X => (T.axis P.S T.n T.skew).fc fun A => sN (T.reach i) fun r₀ => sN (T.reach (i+1)) fun r₁ =>
    sN (Nat.succ P.MT) fun N => colsK P.H (LI i) lam (sacc i) n 0 fun Cs =>
    pairsK (fun N' z => geomK T K X A r₀ r₁ G U N' fun B => siteK 332306998946228968225951765070086144000000000000000000000 K P.S N Cs B z) T.nodes Z)
/-- The records `Z` of the 48 sites of cell `i` pass the new test. -/
def SitesN (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i : ℕ) (Z : List Rec.Site) : Prop :=
  Z.length = 48 ∧ ∀ k < 48, siteN P (P.MT+1) n (LI i) lam (sacc i) (T.siteQ P i k) (Z.getD k Rec.zeroSite) = true
theorem cellN_ok {T : Table} {P : Panel} (hS : P.S.Fits) {n : ℕ} {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
    {i : ℕ} {Z : List Rec.Site} (h : cellN T P n LI lam sacc i Z = true) : SitesN T P n LI lam sacc i Z := by
  unfold cellN at h
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h
  have hl : Z.length = 48 := Nat.eq_of_beq_eq_true h₁
  refine ⟨hl,fun k hk => ?_⟩
  rw [preK_eq,forceL_eq,Table.geoK_eq,Q.fc_eq,sZ_eq,Q.fc_eq,sN_eq,sN_eq,sN_eq,colsK_eq] at h₂
  have h₃ := pairsK_ok ⟨0,0,0,0⟩ Rec.zeroSite h₂ k (hl ▸ hk)
  rw [geomK_eq T hS,siteK_eq Dk_lit hS] at h₃
  exact h₃
end W10
end

/- Source module: W10Base -/
@[expose] public section

/-! **The tests of the base cells and of the site masses in the fast form.** `cellF`, `sideF` have the same values as `Table.cellOK`,
`Table.sideOK`. -/
namespace W10
open W19 W19.Cube W19.Table Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option maxHeartbeats 400000

section lists
variable {α β : Type}
/-- A list computed entry by entry in continuation form. -/
noncomputable def mapK {γ : Type} (f : β → (α → γ) → γ) (l : List β) : (List α → γ) → γ :=
  List.rec (motive := fun _ => (List α → γ) → γ) (fun g => g []) (fun x _ ih g => f x fun y => ih fun t => g (y::t)) l
theorem mapK_eq {γ : Type} {f : β → (α → γ) → γ} {h : β → α} (hf : ∀ x g, f x g = g (h x)) (l : List β) (g : List α → γ) :
    mapK f l g = g (l.map h) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    show f x (fun y => mapK f l fun t => g (y::t)) = _
    rw [hf,ih]
    rfl
/-- Largest value of a list computed in continuation form. -/
noncomputable def maxK {γ : Type} (f : β → (ℕ → γ) → γ) (l : List β) : ℕ → (ℕ → γ) → γ :=
  List.rec (motive := fun _ => ℕ → (ℕ → γ) → γ) (fun n g => g n)
    (fun x _ ih n g => f x fun y => sN (Bool.rec (motive := fun _ => ℕ) n y (Nat.ble n y)) fun n => ih n g) l
theorem maxK_eq {γ : Type} {f : β → (ℕ → γ) → γ} {h : β → ℕ} (hf : ∀ x g, f x g = g (h x)) (l : List β) (n : ℕ) (g : ℕ → γ) :
    maxK f l n g = g (maxN h l n) := by
  induction l generalizing n g with
  | nil => rfl
  | cons x l ih =>
    show f x (fun y => sN (Bool.rec (motive := fun _ => ℕ) n y (Nat.ble n y)) fun n => maxK f l n g) = _
    rw [hf,sN_eq,ih]
    have e : (Bool.rec (motive := fun _ => ℕ) n (h x) (Nat.ble n (h x))) = max n (h x) := by
      cases hb : Nat.ble n (h x)
      · have : ¬ n ≤ h x := fun hc => by rw [Nat.ble_eq_true_of_le hc] at hb; exact Bool.noConfusion hb
        show n = max n (h x)
        exact (max_eq_left (by omega)).symm
      · show h x = max n (h x)
        exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm
    rw [e]
    rfl
end lists

variable (S : Shape)
/-! ### One node -/
noncomputable def mixF (G : Geo) (N : Node) : Q :=
  FR.down S 56 (FR.qadd (FR.pad (FR.times N.p G.d0) (FR.mag G.d0)) (FR.pad (FR.times N.q G.d1) (FR.mag G.d1)))
theorem mixF_eq (G : Geo) (N : Node) : mixF S G N = G.mix S N := by
  simp only [mixF,Geo.mix,lin2,FR.down_eq,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq,Nat.one_mul]
noncomputable def posF (G : Geo) (N : Node) (m : Q) : Q :=
  FR.qadd (FR.qadd G.l (FR.down S 56 (FR.pad (FR.times N.q G.gap) (FR.mag G.gap)))) m
theorem posF_eq (G : Geo) (N : Node) (m : Q) : posF S G N m = G.pos S N m := by
  simp only [posF,Geo.pos,FR.down_eq,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq,Nat.one_mul]
noncomputable def weightF (G : Geo) (N : Node) : Q := FR.near S N.w 62 (FR.qsub (FR.qadd G.gap G.d1) G.d0)
theorem weightF_eq (G : Geo) (N : Node) : weightF S G N = G.weight S N := by
  simp only [weightF,Geo.weight,FR.near_eq,FR.qadd_eq,FR.qsub_eq]
variable {S}
/-- Logarithm at the node; `m` the displacement. -/
noncomputable def logK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (N : Node) (m : Q) (g : Q → γ) : γ :=
  (posF S G N m).fc fun p => mulK K p p fun p => (FR.near S twoPct 62 p).fc fun x => tidyK K x g
theorem logK_eq {γ : Type} (hS : S.Fits) (G : Geo) (N : Node) (m : Q) (g : Q → γ) :
    logK (pre S) S G N m g = g (S.tidy (S.logW (G.pos S N m))) := by
  unfold logK Shape.logW
  rw [Q.fc_eq,mulK_eq hS,Q.fc_eq,tidyK_eq,FR.near_eq,posF_eq]
/-- `Geo.nodes`. -/
noncomputable def nodesK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (ns : List Node) : (List (Q × Q × Q) → γ) → γ :=
  mapK (fun N g => (mixF S G N).fc fun m => (weightF S G N).fc fun w => logK K S G N m fun x => sigK K G N m fun s => g (w,x,s)) ns
theorem nodesK_eq {γ : Type} (hS : S.Fits) (G : Geo) (ns : List Node) (g : List (Q × Q × Q) → γ) :
    nodesK (pre S) S G ns g = g (G.nodes S ns) := by
  unfold nodesK Geo.nodes
  refine mapK_eq (fun N g => ?_) ns g
  rw [Q.fc_eq,Q.fc_eq,logK_eq hS,sigK_eq hS]
  simp only [Q.force_eq,mixF_eq,weightF_eq]

/-! ### The cell -/
noncomputable def tauF (ws : List ℕ) : List (Q × Q × Q) → (Q → Q) → Q → Q := fun P _ o =>
  List.rec (motive := fun _ => List (Q × Q × Q) → Q) (fun _ => o)
    (fun w _ ih P => List.rec (motive := fun _ => Q) o (fun n P _ => FR.qadd (FR.times (Int.ofNat w) (FR.straight n.2.1)) (ih P)) P) ws P
theorem tauF_eq (ws : List ℕ) (P : List (Q × Q × Q)) (f : Q → Q) : tauF ws P f zeroQ = tauSum ws P := by
  induction ws generalizing P with
  | nil => rfl
  | cons w ws ih =>
    cases P with
    | nil => rfl
    | cons n P =>
      show FR.qadd (FR.times (Int.ofNat w) (FR.straight n.2.1)) (tauF ws P f zeroQ) = _
      rw [ih,FR.qadd_eq,FR.times_eq,FR.straight_eq]
      rfl
noncomputable def addL {γ : Type} (a : List Q) : List Q → (List Q → γ) → γ :=
  List.rec (motive := fun _ => List Q → (List Q → γ) → γ) (fun _ g => g [])
    (fun x _ ih l g => List.rec (motive := fun _ => γ) (g []) (fun y l _ => (FR.qadd x y).fc fun q => ih l fun t => g (q::t)) l) a
theorem addL_eq {γ : Type} (a l : List Q) (g : List Q → γ) : addL a l g = g (List.zipWith Q.add a l) := by
  induction a generalizing l g with
  | nil => rfl
  | cons x a ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      show (FR.qadd x y).fc (fun q => addL a l fun t => g (q::t)) = _
      rw [Q.fc_eq,ih,FR.qadd_eq]
      rfl
/-- One node of the moments: `n` the node, `p` its signal relative to the centre. -/
noncomputable def oneK {γ : Type} (K : Pre) (S : Shape) (tau : Q) (n : ℕ) (N : Q × Q × Q) (p : Q) (g : List Q → γ) : γ :=
  mulK K p p fun y => (FR.gexp S (FR.qadd (FR.qsub N.2.1 tau) (FR.qneg (FR.scale S 1 1 y)))).fc fun e =>
  mulK K N.1 e fun z => (FR.times (Int.ofNat 4) p).fc fun p => powsK K p n z g
theorem oneK_eq {γ : Type} (hS : S.Fits) (tau : Q) (n : ℕ) (N : Q × Q × Q) (p : Q) (g : List Q → γ) :
    oneK (pre S) S tau n N p g = g (S.pows (p.times 4) n (S.mul N.1 (S.gexp ((N.2.1.sub tau).add (S.sq p))))) := by
  unfold oneK Shape.sq
  rw [mulK_eq hS,Q.fc_eq,mulK_eq hS,Q.fc_eq,powsK_eq hS,FR.gexp_eq,FR.qadd_eq,FR.qsub_eq,FR.qneg_eq,FR.scale_eq,FR.times_eq]
  rfl
/-- The sums over the nodes. -/
noncomputable def sumsK {γ : Type} (K : Pre) (S : Shape) (tau : Q) (n : ℕ) (P : List (Q × Q × Q)) : List Q → List Q → (List Q → γ) → γ :=
  List.rec (motive := fun _ => List Q → List Q → (List Q → γ) → γ) (fun _ a g => g a)
    (fun N _ ih be a g => List.rec (motive := fun _ => γ) (g a) (fun p be _ => oneK K S tau n N p fun l => addL a l fun a => ih be a g) be) P
theorem sumsK_eq {γ : Type} (hS : S.Fits) (tau : Q) (n : ℕ) (P : List (Q × Q × Q)) (be a : List Q) (g : List Q → γ) :
    sumsK (pre S) S tau n P be a g = g (sumLists (List.zipWith (fun (N : Q × Q × Q) (p : Q) =>
      S.pows (p.times 4) n (S.mul N.1 (S.gexp ((N.2.1.sub tau).add (S.sq p))))) P be) a) := by
  induction P generalizing be a with
  | nil => rfl
  | cons N P ih =>
    cases be with
    | nil => rfl
    | cons p be =>
      show oneK (pre S) S tau n N p (fun l => addL a l fun a => sumsK (pre S) S tau n P be a g) = _
      rw [oneK_eq hS,addL_eq,ih,List.zipWith_cons_cons,sumLists,forceL_eq]
/-- `mkCell`. -/
noncomputable def mkCellK {γ : Type} (K : Pre) (S : Shape) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) : γ :=
  let c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2
  (⟨um,c.b,0,c.w,0,0⟩ : Q).fc fun U =>
  (FR.down S 56 (tauF ws P id zeroQ)).fc fun t =>
  (⟨m₀,t.b,0,t.w,0,0⟩ : Q).fc fun tau =>
  mapK (fun n g => (FR.qsub n.2.2 U).fc fun q => tidyK K q g) P fun be =>
  sumsK K S tau (MS+5) P be (List.replicate (MS+5) zeroQ) fun mu => mapK (fun q g => tidyK K q g) mu fun mu =>
  maxK (fun q g => sN (FR.mag q) g) be 0 fun b =>
  g ⟨U,tau,mu,b,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩
theorem mkCellK_eq {γ : Type} (hS : S.Fits) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) :
    mkCellK (pre S) S MS um m₀ ws bz P g = g (mkCell S MS um m₀ ws bz P) := by
  unfold mkCellK mkCell
  simp only [Q.fc_eq,Q.force_eq,forceL_eq,FR.down_eq,tauF_eq]
  generalize (⟨um,(P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2.b,0,(P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2.w,0,0⟩ : Q) = U
  rw [mapK_eq (h:=fun n : Q × Q × Q => S.tidy (n.2.2.sub U)) (fun n g => by rw [tidyK_eq,FR.qsub_eq]),sumsK_eq hS,
    mapK_eq (h:=S.tidy) (fun q g => tidyK_eq S q g),maxK_eq (h:=Q.mag) (fun q g => by rw [sN_eq,FR.mag_eq])]

variable (T : Table)
noncomputable def weightsF (P : List (Q × Q × Q)) (m₀ : ℤ) : List ℕ :=
  forceN (P.map fun n => Nat.mul (FR.toN n.1.a) (FR.expI (FR.sub n.2.1.a m₀)).hi) fun l =>
  seqN (l.foldl (fun s n => s+n) 0) fun s => l.map fun n => n*2^56/s
theorem weightsF_eq (P : List (Q × Q × Q)) (m₀ : ℤ) : weightsF P m₀ = Table.weights P m₀ := by
  simp only [weightsF,Table.weights,FR.toN_eq,FR.expI_eq,FR.sub_eq,FR.nmul]
/-- `Table.siteMax`. -/
noncomputable def siteMaxK {γ : Type} (K : Pre) (S : Shape) (G : Geo) (i : ℕ) (U : Q) (g : ℕ → γ) : γ :=
  sZ (axP T S (T.n+1)) fun X => (T.axis S T.n T.skew).fc fun A => sN (T.reach i) fun r₀ => sN (T.reach (i+1)) fun r₁ =>
  maxK (fun N g => geomK T K X A r₀ r₁ G U N fun B => sN (FR.mag B) g) T.nodes 0 g
theorem siteMaxK_eq {γ : Type} (hS : S.Fits) (G : Geo) (i : ℕ) (U : Q) (g : ℕ → γ) :
    siteMaxK T (pre S) S G i U g = g (T.siteMax S G i U) := by
  unfold siteMaxK Table.siteMax
  rw [sZ_eq,Q.fc_eq,sN_eq,sN_eq]
  exact maxK_eq (fun N g => by rw [geomK_eq T hS,sN_eq,FR.mag_eq]) _ _ g
/-- `Table.cell`. -/
noncomputable def baseK {γ : Type} (K : Pre) (S : Shape) (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) : γ :=
  sZ (Table.midZ P) fun um => sZ (Table.topZ P) fun m₀ => forceN (weightsF P m₀) fun ws =>
  (Table.centre um P).fc fun U => siteMaxK T K S G i U fun bz => mkCellK K S MS um m₀ ws bz P g
theorem baseK_eq {γ : Type} (hS : S.Fits) (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) (g : Cell → γ) :
    baseK T (pre S) S MS G i P g = g (T.cell S MS G i P) := by
  have hN : ∀ {δ : Type} (l : List ℕ) (k : List ℕ → δ), forceN l k = k l := by
    intro δ l
    induction l with
    | nil => exact fun k => rfl
    | cons n l ih => exact fun k => by rw [forceN,seqN_eq,ih]
  unfold baseK Table.cell
  rw [sZ_eq,sZ_eq,hN,Q.fc_eq,siteMaxK_eq T hS,mkCellK_eq hS,seqZ_eq,seqZ_eq,hN,Q.force_eq,seqN_eq,weightsF_eq]

/-! ### Geometry of a cell -/
noncomputable def lcombF (c : List ℤ) : List Q → Q :=
  List.rec (motive := fun _ => List Q → Q) (fun _ => zeroQ)
    (fun c _ ih l => List.rec (motive := fun _ => Q) zeroQ (fun P l _ => FR.qadd (FR.pad (FR.times c P) (FR.mag P)) (ih l)) l) c
theorem lcombF_eq (c : List ℤ) (l : List Q) : lcombF c l = lcomb c l := by
  induction c generalizing l with
  | nil => cases l <;> rfl
  | cons c cs ih =>
    cases l with
    | nil => rfl
    | cons P l =>
      show FR.qadd (FR.pad (FR.times c P) (FR.mag P)) (lcombF cs l) = _
      rw [ih,FR.qadd_eq,FR.pad_eq,FR.times_eq,FR.mag_eq]
      rfl
noncomputable def curveF (S : Shape) (Ts : List Q) (c : List ℤ) : Q := FR.down S 60 (lcombF c Ts)
theorem curveF_eq (S : Shape) (Ts : List Q) (c : List ℤ) : curveF S Ts c = S.curve Ts c := by
  rw [curveF,FR.down_eq,lcombF_eq]; rfl
noncomputable def chebsK {γ : Type} (K : Pre) (x : Q) (n : ℕ) : Q → Q → (List Q → γ) → γ :=
  Nat.rec (motive := fun _ => Q → Q → (List Q → γ) → γ) (fun _ _ g => g [])
    (fun _ ih A B g => mulK K x B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK K y fun y => ih B y fun t => g (A::t)) n
theorem chebsK_eq {γ : Type} (hS : S.Fits) (x : Q) (n : ℕ) (A B : Q) (g : List Q → γ) :
    chebsK (pre S) x n A B g = g (S.chebs x n A B) := by
  induction n generalizing A B g with
  | zero => rfl
  | succ n ih =>
    show mulK (pre S) x B (fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK (pre S) y fun y => chebsK (pre S) x n B y fun t => g (A::t)) = _
    rw [mulK_eq hS,Q.fc_eq,tidyK_eq,ih,Shape.chebs,Q.force_eq,FR.qsub_eq,FR.times_eq]
    rfl
/-- The geometry of cell `i`. -/
noncomputable def geoF {γ : Type} (K : Pre) (S : Shape) (i : ℕ) (g : Geo → γ) : γ :=
  (T.arg S).fc fun x => chebsK K x T.deg unitQ x fun Ts =>
  (curveF S Ts (Table.nums (T.cutOf i))).fc fun l => (FR.qsub (curveF S Ts (Table.nums (T.cutOf (i+1)))) l).fc fun gap =>
  (FR.inv S gap).fc fun ginv => (T.vel S i).fc fun d0 => (T.vel S (i+1)).fc fun d1 => (T.shift S i).fc fun sh =>
  mapK (fun c g => (curveF S Ts (Table.nums c)).fc g) (T.cellOf i) fun co => g ⟨l,gap,ginv,d0,d1,sh,co⟩
theorem geoF_eq {γ : Type} (hS : S.Fits) (i : ℕ) (g : Geo → γ) : geoF T (pre S) S i g = g (T.geo S (T.chebs S) i) := by
  unfold geoF Table.geo Table.chebs
  simp only [Q.fc_eq,Q.force_eq,chebsK_eq hS,curveF_eq,FR.qsub_eq,FR.inv_eq]
  rw [mapK_eq (h:=fun c => S.curve (S.chebs (T.arg S) T.deg unitQ (T.arg S)) (Table.nums c)) (fun c g => rfl)]

/-- **The test of base cell `i`.** -/
noncomputable def cellF (P : Panel) (i : ℕ) : Bool :=
  preK P.S fun K => geoF T K P.S i fun G =>
    FR.invOK P.S G.gap &&
    ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (G.knot P.S loNode).same (P.lo.getD i ⟨zeroQ,zeroQ,0⟩) &&
    (G.knot P.S hiNode).same (P.hi.getD i ⟨zeroQ,zeroQ,0⟩) &&
    Nat.ble (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Nat.ble (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Table.boundOK (cellAt P i) &&
    nodesK K P.S G T.nodes fun p =>
      (p.all fun n => Nat.ble n.2.2.mag (46*ONE)) && baseK T K P.S P.MS G i p fun C => C.same (cellAt P i)
theorem cellF_eq {P : Panel} (hS : P.S.Fits) (i : ℕ) : cellF T P i = T.cellOK P i := by
  unfold cellF Table.cellOK
  rw [preK_eq,geoF_eq T hS,forceL_eq,Table.geoK_eq,forceP_eq,nodesK_eq hS,baseK_eq T hS,FR.invOK_eq]
theorem cellF_ok {T : Table} {P : Panel} (hS : P.S.Fits) {i : ℕ} (h : cellF T P i = true) : T.cellOK P i = true := by
  rwa [cellF_eq T hS] at h

/-! ### Masses and slopes -/
/-- `Geo.massTest`. -/
noncomputable def massK (K : Pre) (S : Shape) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) (l : List Node) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun N _ ih k => Bool.and
    ((mixF S G N).fc fun v => logK K S G N v fun x => sZ (ciOf x.a) fun c => (weightF S G N).fc fun w =>
      (FR.gexp S (FR.qsub x ⟨FR.mul c 72057594037927936,Int.ofNat 0,Int.ofNat 0,0,0,0⟩)).fc fun e => mulK K w e fun A => massFit B A c (m k) (d k))
    (ih (Nat.succ k))) l
theorem massK_eq (hS : S.Fits) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) (l : List Node) (k : ℕ) :
    massK (pre S) S G B m d l k = G.massTest S B m d k l := by
  induction l generalizing k with
  | nil => rfl
  | cons N l ih =>
    show Bool.and _ (massK (pre S) S G B m d l (k+1)) = _
    rw [ih,Q.fc_eq,logK_eq hS,sZ_eq,Q.fc_eq,Q.fc_eq,mulK_eq hS,Geo.massTest,Geo.logN]
    simp only [Geo.massAt,Q.force_eq,seqZ_eq,mixF_eq,weightF_eq,FR.gexp_eq,FR.qsub_eq,FR.mul_eq]
    rfl
noncomputable def sideF (P : Panel) (B i : ℕ) (m d : ℕ → ℤ) : Bool :=
  preK P.S fun K => geoF T K P.S i fun G =>
    P.S.invOK G.gap && ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (Nat.beq i 0 || slopeTest (G.slope P.S loNode G.d0)) &&
    (Nat.beq i T.m || slopeTest (G.slope P.S hiNode G.d1)) && massK K P.S G B m d T.nodes 0
theorem sideF_ok {T : Table} {P : Panel} (hS : P.S.Fits) {B i : ℕ} {m d : ℕ → ℤ} (h : sideF T P B i m d = true) : T.sideOK P B i m d = true := by
  unfold sideF at h
  rw [preK_eq,geoF_eq T hS,massK_eq hS] at h
  unfold Table.sideOK
  rw [forceL_eq,Table.geoK_eq]
  exact h
end W10
end
