/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W19FastA_M
public import WitsBenchmark.W19Eval




/- Source module: W19FastF_T -/
@[expose] public section

/-! The end of a segment in the form that the kernel runs, and the packed segment evaluator. -/
namespace W19
set_option autoImplicit false

/-! ### Rounding -/
noncomputable def raiseL (f : Fmt) (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => Nat.add n f.off) (fun n => Nat.sub f.off (Nat.succ n)) N
theorem raiseL_eq (f : Fmt) (N : ℤ) : raiseL f N = f.raise N := by
  cases N with
  | ofNat n =>
    show n+f.off = (((n:ℕ):ℤ)+f.off).toNat
    rw [←Nat.cast_add,Int.toNat_natCast]
  | negSucc n =>
    show f.off-(n+1) = (Int.negSucc n+f.off).toNat
    rw [Int.negSucc_eq]
    omega
noncomputable def cutQ (f : Fmt) (q : ℕ) (N : ℤ) : ℤ :=
  subZ (Nat.land (Nat.shiftRight (raiseL f N) q) (Nat.mul f.one (Nat.pred (Nat.pow 2 (Nat.sub (Nat.succ f.k) q)))))
    (Nat.mul f.one (Nat.pow 2 (Nat.sub f.k q)))
theorem cutQ_eq (f : Fmt) (q : ℕ) (N : ℤ) : cutQ f q N = f.cut q N := by
  unfold cutQ
  rw [subZ_eq,raiseL_eq]
  rfl
noncomputable def subT (p : ℕ) (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => Nat.sub p n) (fun n => Nat.add p (Nat.succ n)) N
theorem subT_eq (p : ℕ) (N : ℤ) : subT p N = ((p:ℤ)-N).toNat := by
  cases N with
  | ofNat n =>
    show p-n = ((p:ℤ)-((n:ℕ):ℤ)).toNat
    omega
  | negSucc n =>
    show p+(n+1) = ((p:ℤ)-Int.negSucc n).toNat
    rw [Int.negSucc_eq]
    omega
noncomputable def posL (f : Fmt) (U : ℕ) : ℕ := Nat.land U (Nat.mul (Nat.land (Nat.shiftRight U f.k) f.one) f.low)
noncomputable def sizeL (f : Fmt) (N : ℤ) : ℕ :=
  Nat.add (Nat.mod (posL f (raiseL f N)) f.top) (Nat.mod (subT (posL f (raiseL f N)) N) f.top)
theorem sizeL_eq (f : Fmt) (N : ℤ) : sizeL f N = f.size N := by
  unfold sizeL
  rw [subT_eq,raiseL_eq]
  rfl
noncomputable def shrL (q : ℕ) (a : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight n q)) (fun n => Int.negSucc (Nat.shiftRight n q)) a
theorem shrL_eq (q : ℕ) (a : ℤ) : shrL q a = Int.shiftRight a q := by cases a <;> rfl

noncomputable def downL (S : Shape) (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨0,0,0,0,0,Nat.succ (Nat.shiftRight P.magL q)⟩
    ⟨shrL q P.a,cutQ S.F q P.b,cutQ S.F q P.c,sizeL S.F (cutQ S.F q P.b),sizeL S.F (cutQ S.F q P.c),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩ (and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem downL_eq (S : Shape) (q : ℕ) (P : Q) : downL S q P = S.down q P := by
  unfold downL Shape.down
  simp only [shrL_eq,cutQ_eq,sizeL_eq,Q.magL_eq]
  cases (Nat.blt P.w S.lim && Nat.blt P.z S.lim) <;> rfl
noncomputable def tidyL (S : Shape) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) P ⟨P.a,P.b,P.c,sizeL S.F P.b,sizeL S.F P.c,P.r⟩
    (and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem tidyL_eq (S : Shape) (P : Q) : tidyL S P = S.tidy P := by
  unfold tidyL Shape.tidy
  simp only [sizeL_eq]
  cases (Nat.blt P.w S.lim && Nat.blt P.z S.lim) <;> rfl

/-! ### Columns -/
/-- `A + k*q` with `p` more units of remainder. -/
noncomputable def accL (A q : Q) (k : ℤ) (p : ℕ) : Q :=
  ⟨addZ A.a (mulZ k q.a),addZ A.b (mulZ k q.b),addZ A.c (mulZ k q.c),Nat.add A.w (Nat.mul (absN k) q.w),
    Nat.add A.z (Nat.mul (absN k) q.z),Nat.add (Nat.add A.r (Nat.mul (absN k) q.r)) p⟩
theorem accL_eq (A q : Q) (k : ℤ) (p : ℕ) : accL A q k p = (A.add (q.times k)).pad p := by
  unfold accL
  simp only [addZ_eq,mulZ_eq,absN_eq]
  rfl
def two60 : ℤ := Int.ofNat (Nat.pow 2 60)
theorem two60_eq : two60 = 2^60 := by unfold two60; norm_num
noncomputable def foldL {β : Type} (f : Q → β → Q) (l : List β) (A : Q) : Q :=
  List.rec (motive := fun _ => Q → Q) (fun A => A) (fun b _ ih A => ih (f A b)) l A
theorem foldL_eq {β : Type} (f g : Q → β → Q) (h : ∀ A b, f A b = g A b) (l : List β) (A : Q) :
    foldL f l A = l.foldl g A := by
  induction l generalizing A with
  | nil => rfl
  | cons b l ih =>
    show foldL f l (f A b) = _
    rw [ih,h]
    rfl
noncomputable def mapL {β γ : Type} (f : β → γ) (l : List β) : List γ :=
  List.rec (motive := fun _ => List γ) [] (fun b _ ih => f b :: ih) l
theorem mapL_eq {β γ : Type} (f : β → γ) (l : List β) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show f b :: mapL f l = _
    rw [ih]
    rfl
noncomputable def getL {β : Type} (d : β) (l : List β) (i : ℕ) : β :=
  Nat.rec (motive := fun _ => List β → β) (fun l => List.rec (motive := fun _ => β) d (fun b _ _ => b) l)
    (fun _ ih l => List.rec (motive := fun _ => β) d (fun _ t _ => ih t) l) i l
theorem getL_eq {β : Type} (d : β) (l : List β) (i : ℕ) : getL d l i = l.getD i d := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons b t => exact ih t

section close
variable (P : Panel) (g : Seg)
/-- One entry of `lineS`. -/
noncomputable def cellL (row : List (List ℤ)) (d jump : List (ℕ × Q)) (e c : ℕ) : Q :=
  ((downL P.S 60 (foldL (fun A x => accL A x.2 (getL 0 (getL [] row x.1) c) x.2.magL) d
    (foldL (fun A x => Bool.rec (motive := fun _ => Q) A (accL A x.2 two60 0) (Nat.beq x.1 c)) jump zeroQ))).pad 16).pad e
theorem cellL_eq (d jump : List (ℕ × Q)) (e i c : ℕ) :
    cellL P (P.diff.getD i []) d jump e c = ((P.S.down 60 (d.foldl (fun (A : Q) (e : ℕ × Q) =>
      (A.add (e.2.times (((P.diff.getD i []).getD e.1 []).getD c 0))).pad e.2.mag)
        (jump.foldl (fun (A : Q) (e : ℕ × Q) => bif Nat.beq e.1 c then A.add (e.2.times (2^60)) else A) zeroQ))).pad 16).pad e := by
  unfold cellL
  have h₁ : ∀ (A : Q) (x : ℕ × Q), accL A x.2 (getL 0 (getL [] (P.diff.getD i []) x.1) c) x.2.magL =
      (A.add (x.2.times (((P.diff.getD i []).getD x.1 []).getD c 0))).pad x.2.mag := fun A x => by
    rw [accL_eq,getL_eq,getL_eq,Q.magL_eq]
  have h₂ : ∀ (A : Q) (x : ℕ × Q), Bool.rec (motive := fun _ => Q) A (accL A x.2 two60 0) (Nat.beq x.1 c) =
      bif Nat.beq x.1 c then A.add (x.2.times (2^60)) else A := fun A x => by
    cases Nat.beq x.1 c
    · rfl
    · show accL A x.2 two60 0 = _
      rw [accL_eq,two60_eq]
      rfl
  rw [downL_eq,foldL_eq _ _ h₁,foldL_eq _ _ h₂]
noncomputable def lineL (x : List (List Q)) (l cell : ℕ) : List Q :=
  mapL (cellL P (getL [] P.diff cell)
    (List.zipWith (fun (k : ℕ) (s : List Q) => (k,getL zeroQ s l)) g.near x)
    (List.zipWith (fun (e : ℕ × Bool) (s : List Q) => (e.1,getL zeroQ s l)) g.src (x.drop g.near.length))
    (getL zeroQ (getL [] x (g.near.length+g.src.length)) l).magL) (List.range P.U)


end close
end W19
end

/- Source module: W19FastX -/
@[expose] public section

/-! Fast forms of the exponential, the inverse, the logistic and the small operations of `Q`. -/
namespace W19
namespace FR
set_option autoImplicit false
open Lean in
set_option maxRecDepth 4000

noncomputable def ivsq (I : Iv) : Iv :=
  ⟨Nat.shiftRight (Nat.mul I.lo I.lo) 80,Nat.succ (Nat.shiftRight (Nat.mul I.hi I.hi) 80)⟩
theorem ivsq_eq (I : Iv) : ivsq I = I.sq := rfl
noncomputable def poly (a : ℤ) : ℤ :=
  add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add a 295147905179352825856) a) 81667768061025231231209905783624370749440) a) 21091061830899247366488252461977759158103914293399155963330560) a) 5057798457885971416101580625179487815030832930195179837243507269465645502672404480) a) 1119598964748304228788174577505832436390153602438463115895441329156094691465180550700035807488675676160) a) 227182511246923432462989998247804042732776557496078853780189552178463812761227757054867919801765251205137223401391427420160) a) 41907776429946383852536692385683410239948512117965109792486049308277627818327052103972193125633894157676221165765452780820564646862012389785600) a) 6957558238513124578755593733628980543117788544636491823738906146677787835663316879526865727805892459651427027799158243131348598862562814962091434848398749361766400) a) 1026754369630248382779371771227853507340210427723538288234093908534691835333770768488264914659668343337040322400912107201226139051347235576595384821853009917329735357060540141876019200) a) 132581925581925195451315908850303859015458561237685422802894876662094740931948922789222472528945486502818031601549120357074209590916960932779738533235239830537401336900742783842492756821546402065049190400) a) 14674229100056276368019850386751288047962077810863015450610208590947996971587655783045139865577695041114333393804301938652243395070886237014510130524657628242083199877208594425095035407914425016353666320013339336206870118400) a) 1353458743438596815148596492280110880429289000054075615479334422629885431393303864695026174766563935566219985687416717045361436422499501352512808646399945813455137122368346703375535233080426651444439108602951795230010368630189801230064156672000) a) 99867628218145249111500938900791462242284331028877603292226531019929090033619753502763775722913506425798545132967321686774570207657839811750347665993724009030506273990800409447919175218629670177364389615731099370746909551732215173856163885393880860825179127808000) a) 5526697736965498986266881868495694289528306857302201252959032282442301525343670118104779178089491137446604720308719040053217190329832133633814712130567120981246895607184117488553062341913614198420021746055438942455385611809360139822787853749826755229011233779096531276828910813184000) a) 203899157453104617481627048491632283796896919715682839482435721534704987529830619026566822768136578052831468415043204350664426848116545619184054913606682844652617638760369191949525279750462298158333463190937501035642101857564685667921886565266505194101891936515495401271629127131232118562893162610688000) a) 3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000
theorem poly_eq (a : ℤ) : poly a = W19.poly a := by
  simp only [poly,W19.poly,add_eq,mul_eq]
noncomputable def start (a : ℤ) : Iv :=
  let n := div (poly a) 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000
  ⟨toN (sub n 16),toN (add n 17)⟩
theorem start_eq (a : ℤ) : start a = W19.start a := by
  simp only [start,W19.start,poly_eq,div_eq,toN_eq,sub_eq,add_eq]
noncomputable def expI (a : ℤ) : Iv :=
  let I := ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (start a))))))))
  ⟨Nat.shiftRight I.lo 20,Nat.succ (Nat.shiftRight I.hi 20)⟩
theorem expI_eq (a : ℤ) : expI a = W19.expI a := by
  simp only [expI,W19.expI,start_eq,ivsq_eq]
  rfl

noncomputable def one : Q := ⟨Int.ofNat 72057594037927936,Int.ofNat 0,Int.ofNat 0,0,0,0⟩
theorem one_eq : one = W19.one := by simp [one,W19.one]
noncomputable def vary (P : Q) : Q := ⟨Int.ofNat 0,P.b,P.c,P.w,P.z,P.r⟩
theorem vary_eq (P : Q) : vary P = P.vary := rfl
noncomputable def straight (P : Q) : Q := ⟨P.a,P.b,Int.ofNat 0,P.w,0,0⟩
theorem straight_eq (P : Q) : straight P = P.straight := rfl

noncomputable def cube (d : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul d d) d) (expI (Int.ofNat d)).hi)
    35917864239044270117773758448835371491064198176178176)
theorem cube_eq (d : ℕ) : cube d = W19.cube d := by
  simp only [cube,W19.cube,expI_eq]
  rfl

section shape
variable (S : Shape)
noncomputable def half (P : Q) : Q := scale S 1 1 P
theorem half_eq (P : Q) : half S P = W19.half S P := scale_eq S 1 1 P
noncomputable def quarter (P : Q) : Q := scale S 1 2 P
theorem quarter_eq (P : Q) : quarter S P = W19.quarter S P := scale_eq S 1 2 P
noncomputable def near (k : ℤ) (q : ℕ) (P : Q) : Q := pad (scale S k q P) (Nat.succ (Nat.shiftRight (mag P) q))
theorem near_eq (k : ℤ) (q : ℕ) (P : Q) : near S k q P = S.near k q P := by
  simp only [near,Shape.near,scale_eq,mag_eq,pad_eq]
  rfl
noncomputable def sq (P : Q) : Q := qneg (scale S 1 1 (qmul S P P))
theorem sq_eq (P : Q) : sq S P = S.sq P := by
  simp only [sq,Shape.sq,qneg_eq,scale_eq,qmul_eq]
noncomputable def jet (P : Q) : Q :=
  pad (qadd (qadd one (vary P)) (scale S 1 1 (qmul S (vary P) (vary P)))) (cube (dev P))
theorem jet_eq (P : Q) : jet S P = S.jet P := by
  simp only [jet,Shape.jet,one_eq,vary_eq,qadd_eq,scale_eq,qmul_eq,cube_eq,dev_eq,pad_eq]
noncomputable def gexpAt (P : Q) : Q :=
  bif le (add P.a (Int.ofNat (dev P))) (-4035225266123964416) then ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,1⟩
  else bif le P.a 4611686018427387904 && (le (-4611686018427387904) P.a &&
      Nat.ble (dev P) 4611686018427387904) then
    pad (scale S (Int.ofNat (expI P.a).hi) 60 (jet S P))
      (Nat.succ (Nat.shiftRight (Nat.mul (mag (jet S P)) (Nat.sub (expI P.a).hi (expI P.a).lo)) 60))
  else ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,
    Nat.pow 2 (Nat.add (Nat.mul 2 (toN (add (div (add P.a (Int.ofNat (dev P))) 72057594037927936) 1))) 56)⟩
theorem gexpAt_eq (P : Q) : gexpAt S P = S.gexpAt P := by
  simp only [gexpAt,Shape.gexpAt,le_eq,add_eq,div_eq,toN_eq,dev_eq,expI_eq,jet_eq,mag_eq,scale_eq,pad_eq]
  rfl
noncomputable def gexp (P : Q) : Q := gexpAt S (tidy S P)
theorem gexp_eq (P : Q) : gexp S P = S.gexp P := by
  rw [gexp,tidy_eq,gexpAt_eq]
  rfl
noncomputable def first (P : Q) : ℕ := Nat.div 5192296858534827628530496329220096 (toN P.a)
theorem first_eq (P : Q) : first P = Shape.first P := by
  simp only [first,Shape.first,toN_eq]
  rfl
noncomputable def delta (P : Q) : Q := qsub (scale S (Int.ofNat (first P)) 56 P) one
theorem delta_eq (P : Q) : delta S P = S.delta P := by
  simp only [delta,Shape.delta,first_eq,scale_eq,one_eq,qsub_eq]
  rfl
noncomputable def invOK (P : Q) : Bool :=
  Nat.blt 0 (first P) && Nat.blt (mag (delta S P)) 72057594037927936
theorem invOK_eq (P : Q) : invOK S P = S.invOK P := by
  simp only [invOK,Shape.invOK,first_eq,mag_eq,delta_eq]
  rfl
noncomputable def inv (P : Q) : Q :=
  scale S (Int.ofNat (first P)) 56 (pad (qadd (qsub one (delta S P)) (qmul S (delta S P) (delta S P)))
    (Nat.succ (Nat.div (Nat.mul (Nat.mul (mag (delta S P)) (mag (delta S P))) (mag (delta S P)))
      (Nat.mul 72057594037927936 (Nat.sub 72057594037927936 (mag (delta S P)))))))
theorem inv_eq (P : Q) : inv S P = S.inv P := by
  simp only [inv,Shape.inv,first_eq,mag_eq,delta_eq,scale_eq,one_eq,qsub_eq,qadd_eq,qmul_eq,pad_eq]
  rfl
end shape

/-- `decide (t < 0)`. -/
noncomputable def isNeg (t : ℤ) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) t
theorem isNeg_eq (t : ℤ) : isNeg t = decide (t < 0) := by
  cases t with
  | ofNat n =>
    show false = _
    rw [eq_comm,decide_eq_false_iff_not,not_lt]
    exact Int.natCast_nonneg n
  | negSucc n =>
    show true = _
    rw [eq_comm,decide_eq_true_iff]
    exact Int.negSucc_lt_zero n
noncomputable def sig (t : ℤ) : ℤ × ℕ :=
  let I : Iv := bif Nat.ble 4035225266123964416 (abs t) then ⟨0,16⟩ else expI (zneg (abs t))
  let q : ℕ := Nat.div (Nat.mul I.hi 72057594037927936) (Nat.add 1152921504606846976 I.hi)
  (bif isNeg t then Int.ofNat q else zsub 72057594037927936 q,
    Nat.add (Nat.shiftRight (Nat.sub I.hi I.lo) 4) 4)
theorem sig_eq (t : ℤ) : sig t = W19.sig t := by
  simp only [sig,W19.sig,abs_eq,expI_eq,zneg_eq,isNeg_eq,zsub_eq]
  rfl
end FR
end W19
end
