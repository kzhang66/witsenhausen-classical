/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W10Nat





/- Source module: W10GexpN -/
@[expose] public section

/-! **The exponential of a pack in raised natural numbers.** -/
namespace W10
open W19
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-! ### Enclosure of the exponential at an integer -/
def evP (t : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (t) 81667768061025231231209905783624370749440) t) 5057798457885971416101580625179487815030832930195179837243507269465645502672404480) t) 227182511246923432462989998247804042732776557496078853780189552178463812761227757054867919801765251205137223401391427420160) t) 6957558238513124578755593733628980543117788544636491823738906146677787835663316879526865727805892459651427027799158243131348598862562814962091434848398749361766400) t) 132581925581925195451315908850303859015458561237685422802894876662094740931948922789222472528945486502818031601549120357074209590916960932779738533235239830537401336900742783842492756821546402065049190400) t) 1353458743438596815148596492280110880429289000054075615479334422629885431393303864695026174766563935566219985687416717045361436422499501352512808646399945813455137122368346703375535233080426651444439108602951795230010368630189801230064156672000) t) 5526697736965498986266881868495694289528306857302201252959032282442301525343670118104779178089491137446604720308719040053217190329832133633814712130567120981246895607184117488553062341913614198420021746055438942455385611809360139822787853749826755229011233779096531276828910813184000) t) 3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000
def odP (t : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (295147905179352825856) t) 21091061830899247366488252461977759158103914293399155963330560) t) 1119598964748304228788174577505832436390153602438463115895441329156094691465180550700035807488675676160) t) 41907776429946383852536692385683410239948512117965109792486049308277627818327052103972193125633894157676221165765452780820564646862012389785600) t) 1026754369630248382779371771227853507340210427723538288234093908534691835333770768488264914659668343337040322400912107201226139051347235576595384821853009917329735357060540141876019200) t) 14674229100056276368019850386751288047962077810863015450610208590947996971587655783045139865577695041114333393804301938652243395070886237014510130524657628242083199877208594425095035407914425016353666320013339336206870118400) t) 99867628218145249111500938900791462242284331028877603292226531019929090033619753502763775722913506425798545132967321686774570207657839811750347665993724009030506273990800409447919175218629670177364389615731099370746909551732215173856163885393880860825179127808000) t) 203899157453104617481627048491632283796896919715682839482435721534704987529830619026566822768136578052831468415043204350664426848116545619184054913606682844652617638760369191949525279750462298158333463190937501035642101857564685667921886565266505194101891936515495401271629127131232118562893162610688000
theorem poly_pos (n : ℕ) : W19.poly (n:ℤ) = ((evP (n*n)+n*odP (n*n) : ℕ):ℤ) := by
  unfold W19.poly evP odP
  simp only [FR.nadd,FR.nmul]
  push_cast
  ring
theorem poly_neg (n : ℕ) : W19.poly (-(n:ℤ)) = ((evP (n*n):ℕ):ℤ)-((n*odP (n*n) : ℕ):ℤ) := by
  unfold W19.poly evP odP
  simp only [FR.nadd,FR.nmul]
  push_cast
  ring
/-- `expI` from the quotient of the polynomial. -/
def sqLo (x : ℕ) : ℕ := Nat.shiftRight (Nat.mul x x) 80
def sqHi (x : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul x x) 80)
def loE (q : ℕ) : ℕ := Nat.shiftRight (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo (Nat.sub q 16))))))))) 20
def hiE (q : ℕ) : ℕ := Nat.succ (Nat.shiftRight (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi (Nat.add q 17))))))))) 20)
/-- `expI (-n)` for `neg = true`, `expI n` otherwise. -/
def dnm : ℕ := 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000
def qP (n : ℕ) : ℕ := Nat.div (Nat.add (evP (Nat.mul n n)) (Nat.mul n (odP (Nat.mul n n)))) dnm
def qM (n : ℕ) : ℕ := Nat.div (Nat.sub (evP (Nat.mul n n)) (Nat.mul n (odP (Nat.mul n n)))) dnm
noncomputable def expN (neg : Bool) (n : ℕ) (g : ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (BW.force (qP n) fun q => g (loE q) (hiE q))
    (BW.pick (Nat.ble (Nat.mul n (odP (Nat.mul n n))) (evP (Nat.mul n n))) (BW.force (qM n) fun q => g (loE q) (hiE q)) false) neg
def sgZ (neg : Bool) (n : ℕ) : ℤ := bif neg then -(n:ℤ) else n
theorem sq_mk (x y : ℕ) : (⟨x,y⟩ : Iv).sq = ⟨sqLo x,sqHi y⟩ := rfl
theorem expI_st {a : ℤ} {x y : ℕ} (h : start a = ⟨x,y⟩) : (expI a).lo = Nat.shiftRight (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo (sqLo x)))))))) 20 ∧
    (expI a).hi = Nat.succ (Nat.shiftRight (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi (sqHi y)))))))) 20) := by
  unfold expI
  rw [h]
  simp only [sq_mk]
  exact ⟨rfl,rfl⟩
theorem expI_of {a : ℤ} {q : ℕ} (h : W19.poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 = (q:ℤ)) : (expI a).lo = loE q ∧ (expI a).hi = hiE q := by
  have e₁ : ((q:ℤ)-16).toNat = q-16 := by omega
  have e₂ : ((q:ℤ)+17).toNat = q+17 := by omega
  refine expI_st ?_
  unfold start
  simp only [h,e₁,e₂,FR.nsub,FR.nadd]
theorem div_cast (x D : ℕ) : ((x:ℕ):ℤ)/((D:ℕ):ℤ) = ((Nat.div x D : ℕ):ℤ) := (Int.natCast_div x D).symm
theorem dnm_cast : (3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ) = ((dnm:ℕ):ℤ) := by unfold dnm; exact (Nat.cast_ofNat).symm
theorem poly_qP (n : ℕ) : W19.poly (n:ℤ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 = ((qP n:ℕ):ℤ) := by
  rw [poly_pos,dnm_cast,div_cast]; rfl
theorem poly_qM {n : ℕ} (h : n*odP (n*n) ≤ evP (n*n)) : W19.poly (-(n:ℤ))/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 = ((qM n:ℕ):ℤ) := by
  rw [poly_neg,←Nat.cast_sub h,dnm_cast,div_cast]; rfl
theorem expN_ok {neg : Bool} {n : ℕ} {g : ℕ → ℕ → Bool} (h : expN neg n g = true) : g (expI (sgZ neg n)).lo (expI (sgZ neg n)).hi = true := by
  cases neg with
  | false =>
    have e := expI_of (poly_qP n)
    unfold sgZ
    rw [Bool.cond_false,e.1,e.2]
    exact (BW.force_eq (qP n) fun q => g (loE q) (hiE q)).symm.trans h
  | true =>
    obtain ⟨h₁,h₂⟩ := pick_true.mp h
    rw [Nat.ble_eq] at h₁
    have e := expI_of (poly_qM h₁)
    unfold sgZ
    rw [Bool.cond_true,e.1,e.2]
    exact (BW.force_eq (qM n) fun q => g (loE q) (hiE q)).symm.trans h₂

/-! ### Shift by any number of digits -/
structure DN where
  q : ℕ
  m : ℕ
  o : ℕ
  d : ℕ
  l : ℕ
noncomputable def dn (S : Shape) (q : ℕ) : DN :=
  ⟨q,Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1),FR.offq S q,Nat.sub S.F.off (FR.offq S q),S.lim/2^q⟩
noncomputable def dnK (S : Shape) (q : ℕ) (g : DN → Bool) : Bool :=
  BW.force (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1)) fun m => BW.force (Nat.mul S.F.one (Nat.pow 2 (Nat.sub S.F.k q))) fun o =>
  BW.force (Nat.sub S.F.off o) fun d => BW.force (Nat.div S.lim (Nat.pow 2 q)) fun l => g ⟨q,m,o,d,l⟩
theorem dnK_eq (S : Shape) (q : ℕ) (g : DN → Bool) : dnK S q g = g (dn S q) := rfl
/-- `S.down q` of the pack with constant term `A-o*2^q` and digit parts `ub-off`, `uc-off`. -/
noncomputable def dnN (C : CN) (D : DN) (A o ub uc w z r : ℕ) (g : QN → Bool) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al _ _ _ k one low top off pad _ oq _ _ => DN.rec (motive := fun _ => Bool) (fun q m oo dd _ => inl% (
    let x := (ub >>> q) &&& m
    let y := (uc >>> q) &&& m
    let u := x+dd
    let v := y+dd
    let p := u &&& (((u >>> k) &&& one)*low)
    let q' := v &&& (((v >>> k) &&& one)*low)
    BW.pick (Nat.ble al (w+z)) false (BW.pick (Nat.ble o ((A >>> q)+al)) (BW.pick (Nat.ble oo (x+oq)) (BW.pick (Nat.ble oo (y+oq))
      (fQ ((A >>> q)+al-o) (x+oq-oo) (y+oq-oo) (p%top+((p+off)-u)%top) (q'%top+((q'+off)-v)%top) (r >>> q+pad) g) false) false) false))) D) C
theorem shr_offq {x : ℤ} {n l q : ℕ} (h : (n:ℤ) = x+l*2^q) : (((n >>> q:ℕ):ℤ)-l) = Int.shiftRight x q := by
  have h₁ : Int.shiftRight x q = x/((2^q:ℕ):ℤ) := Int.shiftRight_eq_div_pow x q
  rw [h₁,Nat.shiftRight_eq_div_pow,Int.natCast_div,h]
  push_cast
  rw [Int.add_mul_ediv_right _ _ (by positivity)]
  ring
theorem dnN_ok {S : Shape} (hS : S.Fits) {q A o ub uc w z r : ℕ} {g : QN → Bool} (h : dnN (cn S) (dn S q) A o ub uc w z r g = true) :
    ∃ p, g p = true ∧ toQ S p = S.down q ⟨(A:ℤ)-o*2^q,(ub:ℤ)-S.F.off,(uc:ℤ)-S.F.off,w,z,r⟩ := by
  obtain ⟨h₁,h⟩ := pick_false.mp h
  obtain ⟨h₂,h⟩ := pick_true.mp h
  obtain ⟨h₃,h⟩ := pick_true.mp h
  obtain ⟨h₄,h⟩ := pick_true.mp h
  rw [ble_false] at h₁
  rw [Nat.ble_eq] at h₂ h₃ h₄
  change w+z < S.lim at h₁
  rw [fQ_eq] at h
  refine ⟨_,h,?_⟩
  have ho := offq_le hS q
  have hc : ∀ u : ℕ, FR.cutN S q ((u:ℤ)-S.F.off) = Nat.land (Nat.shiftRight u q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1)) := by
    intro u
    unfold FR.cutN FR.raise
    rw [FR.toN_eq,FR.add_eq,show (u:ℤ)-S.F.off+Int.ofNat S.F.off = u from sub_add_cancel _ _,Int.toNat_natCast]
  have hcut : ∀ u : ℕ, S.F.cut q ((u:ℤ)-S.F.off) = ((Nat.land (Nat.shiftRight u q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1)):ℕ):ℤ)-FR.offq S q := by
    intro u
    rw [←FR.cut_eq,FR.cut_N,FR.zsub_eq,hc]
  have hsz : ∀ u : ℕ, S.F.size (S.F.cut q ((u:ℤ)-S.F.off)) = szN (pre S) (Nat.land (Nat.shiftRight u q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1))+(S.F.off-FR.offq S q)) := by
    intro u
    rw [←FR.size_eq,←FR.cut_eq,FR.size_cut S ho,hc]
    rfl
  unfold Shape.down
  have ht : (Nat.blt w S.lim && Nat.blt z S.lim) = true := by
    rw [Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq]
    omega
  simp only [ht,Bool.cond_true,hsz]
  refine qext ?_ ?_ ?_ rfl rfl rfl
  · rw [←shr_offq (x:=(A:ℤ)-o*2^q) (n:=A) (l:=o) (by ring)]
    change o ≤ A >>> q+S.lim at h₂
    show ((A >>> q+S.lim-o:ℕ):ℤ)-S.lim = _
    rw [Nat.cast_sub h₂]
    push_cast; ring
  · refine Eq.trans ?_ (hcut ub).symm
    show ((Nat.sub (Nat.add _ (oQ S)) _:ℕ):ℤ)-oQ S = _
    rw [FR.nsub,Nat.cast_sub h₃,FR.nadd]
    push_cast
    ring
  · refine Eq.trans ?_ (hcut uc).symm
    show ((Nat.sub (Nat.add _ (oQ S)) _:ℕ):ℤ)-oQ S = _
    rw [FR.nsub,Nat.cast_sub h₄,FR.nadd]
    push_cast
    ring

/-! ### The exponential of a pack -/
noncomputable def gexpAtN (C : CN) (D₁ D₂ : DN) (p : QN) (g : QN → Bool) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al _ _ _ k one low top off pad _ oq dif _ => QN.rec (motive := fun _ => Bool) (fun A X Y w z r => inl% (
    let dev := w+z+r
    BW.pick (Nat.ble (A+dev+4035225266123964416) al) (g ⟨al,oq,oq,0,0,1⟩)
    (BW.pick (Nat.ble al (A+4611686018427387904)) (BW.pick (Nat.ble A (al+4611686018427387904)) (BW.pick (Nat.ble dev 4611686018427387904)
      (expN (Nat.ble A al) ((A-al)+(al-A)) fun lo hi => expN false dev fun _ h₂ =>
        mulN C ⟨al,X,Y,w,z,r⟩ ⟨al,X,Y,w,z,r⟩ fun M => QN.rec (motive := fun _ => Bool) (fun A₂ X₂ Y₂ w₂ z₂ r₂ =>
        dnN C D₁ A₂ (DN.l D₁) (X₂+dif) (Y₂+dif) w₂ z₂ r₂ fun M => QN.rec (motive := fun _ => Bool) (fun A₃ X₃ Y₃ w₃ z₃ r₃ => 
        let J := A₃+72057594037927936
        let W := w+w₃
        let Z := z+z₃
        let R := (r+r₃)+Nat.succ ((((dev*dev)*dev)*h₂)/35917864239044270117773758448835371491064198176178176)
        BW.pick (Nat.ble (hi*(2*oq)) (hi*(X+X₃)+off)) (BW.pick (Nat.ble (hi*(2*oq)) (hi*(Y+Y₃)+off))
        (dnN C D₂ (hi*J) (hi*(DN.l D₂)) ((hi*(X+X₃)+off)-hi*(2*oq)) ((hi*(Y+Y₃)+off)-hi*(2*oq)) (hi*W) (hi*Z) (hi*R) fun q =>
          QN.rec (motive := fun _ => Bool) (fun A X Y w z r => g ⟨A,X,Y,w,z,r+Nat.succ (((((((J-al)+(al-J))+(W+Z))+R)*(hi-lo)) >>> 60))⟩) q) false) false) M) M)
      false) false) false))) p) C
theorem mk_down {S : Shape} (hS : S.Fits) (q : ℕ) (hq : q ≤ S.F.k) (c A : ℕ) : ((A:ℕ):ℤ)-((c*(S.lim/2^q):ℕ):ℤ)*2^q = (A:ℤ)-c*S.lim := by
  have h : S.lim/2^q*2^q = S.lim := by rw [hS.lim]; exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hq)
  have h' : ((S.lim/2^q:ℕ):ℤ)*2^q = S.lim := by exact_mod_cast h
  push_cast at h' ⊢
  rw [mul_assoc,h']
theorem raise_off {S : Shape} (hS : S.Fits) (X : ℕ) : ((X+(S.F.off-oQ S):ℕ):ℤ)-S.F.off = (X:ℤ)-oQ S := by
  have : oQ S ≤ S.F.off := offq_le hS _
  push_cast [Nat.cast_sub this]
  ring
theorem gexpAtN_ok {S : Shape} (hS : S.Fits) {p : QN} {g : QN → Bool} (h : gexpAtN (cn S) (dn S 1) (dn S 60) p g = true) :
    ∃ q, g q = true ∧ toQ S q = S.gexpAt (toQ S p) := by
  obtain ⟨A,X,Y,w,z,r⟩ := p
  have hk := hS.wide
  have hd : (toQ S ⟨A,X,Y,w,z,r⟩).dev = w+z+r := rfl
  have ha : (toQ S ⟨A,X,Y,w,z,r⟩).a = (A:ℤ)-S.lim := rfl
  unfold Shape.gexpAt
  rw [hd,ha]
  by_cases c₁ : A+(w+z+r)+4035225266123964416 ≤ S.lim
  · have e : Nat.ble (A+(w+z+r)+4035225266123964416) S.lim = true := Nat.ble_eq.mpr c₁
    replace h : BW.pick (Nat.ble (A+(w+z+r)+4035225266123964416) S.lim) (g ⟨S.lim,oQ S,oQ S,0,0,1⟩) _ = true := h
    rw [e] at h
    refine ⟨_,h,?_⟩
    rw [decide_eq_true (by push_cast; omega),Bool.cond_true]
    exact qext (sub_self _) (sub_self _) (sub_self _) rfl rfl rfl
  · have e : Nat.ble (A+(w+z+r)+4035225266123964416) S.lim = false := by rw [ble_false]; omega
    replace h : BW.pick (Nat.ble (A+(w+z+r)+4035225266123964416) S.lim) (g ⟨S.lim,oQ S,oQ S,0,0,1⟩) _ = true := h
    rw [e] at h
    obtain ⟨c₂,h⟩ := pick_true.mp h
    obtain ⟨c₃,h⟩ := pick_true.mp h
    obtain ⟨c₄,h⟩ := pick_true.mp h
    rw [Nat.ble_eq] at c₂ c₃ c₄
    change S.lim ≤ A+4611686018427387904 at c₂
    change A ≤ S.lim+4611686018427387904 at c₃
    change w+z+r ≤ 4611686018427387904 at c₄
    rw [decide_eq_false (by push_cast; omega),Bool.cond_false,decide_eq_true (by omega),decide_eq_true (by omega),Nat.ble_eq.mpr c₄]
    simp only [Bool.and_true,Bool.cond_true]
    have h := expN_ok h
    have es : sgZ (Nat.ble A S.lim) ((A-S.lim)+(S.lim-A)) = (A:ℤ)-S.lim := by
      unfold sgZ
      by_cases c : A ≤ S.lim
      · rw [Nat.ble_eq.mpr c,Bool.cond_true]; omega
      · rw [ble_false.mpr (by omega),Bool.cond_false]; omega
    rw [show sgZ (Nat.ble A S.lim) (Nat.add (Nat.sub A S.lim) (Nat.sub S.lim A)) = (A:ℤ)-S.lim from es] at h
    generalize (expI ((A:ℤ)-S.lim)).lo = lo at h ⊢
    generalize (expI ((A:ℤ)-S.lim)).hi = hi at h ⊢
    have h := expN_ok h
    rw [show sgZ false (Nat.add (Nat.add w z) r) = ((w+z+r:ℕ):ℤ) from rfl] at h
    have hcu : W19.cube (w+z+r) = Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul (w+z+r) (w+z+r)) (w+z+r)) (expI ((w+z+r:ℕ):ℤ)).hi) 35917864239044270117773758448835371491064198176178176) := by
      rw [←FR.cube_eq,FR.cube,FR.expI_eq]; rfl
    generalize (expI ((w+z+r:ℕ):ℤ)).hi = h₂ at h hcu
    obtain ⟨M,h,hM⟩ := mulN_ok hS h
    obtain ⟨A₂,X₂,Y₂,w₂,z₂,r₂⟩ := M
    obtain ⟨M,h,hM'⟩ := dnN_ok hS h
    obtain ⟨A₃,X₃,Y₃,w₃,z₃,r₃⟩ := M
    obtain ⟨g₁,h⟩ := pick_true.mp h
    obtain ⟨g₂,h⟩ := pick_true.mp h
    rw [Nat.ble_eq] at g₁ g₂
    obtain ⟨q,h,hq⟩ := dnN_ok hS h
    obtain ⟨A₄,X₄,Y₄,w₄,z₄,r₄⟩ := q
    refine ⟨_,h,?_⟩
    have hu : (toQ S ⟨A,X,Y,w,z,r⟩).vary = toQ S ⟨S.lim,X,Y,w,z,r⟩ := qext (sub_self _).symm rfl rfl rfl rfl rfl
    have hs1 : S.scale 1 1 (toQ S ⟨A₂,X₂,Y₂,w₂,z₂,r₂⟩) = toQ S ⟨A₃,X₃,Y₃,w₃,z₃,r₃⟩ := by
      rw [hM']
      unfold Shape.scale
      congr 1
      refine qext ?_ ?_ ?_ (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _)
      · show 1*((A₂:ℤ)-S.lim) = (A₂:ℤ)-((S.lim/2^1:ℕ):ℤ)*2^1
        have := mk_down hS 1 (by omega) 1 A₂
        rw [Nat.one_mul] at this
        rw [this]; push_cast; ring
      · show 1*((X₂:ℤ)-oQ S) = ((X₂+(S.F.off-oQ S):ℕ):ℤ)-S.F.off
        rw [raise_off hS]; ring
      · show 1*((Y₂:ℤ)-oQ S) = ((Y₂+(S.F.off-oQ S):ℕ):ℤ)-S.F.off
        rw [raise_off hS]; ring
    have hJ : S.jet (toQ S ⟨A,X,Y,w,z,r⟩) = ⟨(A₃:ℤ)+72057594037927936-S.lim,(X:ℤ)+X₃-2*oQ S,(Y:ℤ)+Y₃-2*oQ S,w+w₃,z+z₃,(r+r₃)+W19.cube (w+z+r)⟩ := by
      unfold Shape.jet
      rw [hu]
      simp only [←hM,hs1]
      refine qext ?_ ?_ ?_ ?_ ?_ ?_
      · show (2^56:ℤ)+((S.lim:ℤ)-S.lim)+((A₃:ℤ)-S.lim) = _
        ring
      · show (0:ℤ)+((X:ℤ)-oQ S)+((X₃:ℤ)-oQ S) = _
        ring
      · show (0:ℤ)+((Y:ℤ)-oQ S)+((Y₃:ℤ)-oQ S) = _
        ring
      · show 0+w+w₃ = w+w₃
        ring
      · show 0+z+z₃ = z+z₃
        ring
      · show 0+r+r₃+W19.cube (w+z+r) = _
        ring
    rw [hJ,hcu]
    generalize Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul (w+z+r) (w+z+r)) (w+z+r)) h₂) 35917864239044270117773758448835371491064198176178176) = cu at *
    have hs2 : S.scale (hi:ℤ) 60 ⟨(A₃:ℤ)+72057594037927936-S.lim,(X:ℤ)+X₃-2*oQ S,(Y:ℤ)+Y₃-2*oQ S,w+w₃,z+z₃,(r+r₃)+cu⟩ = toQ S ⟨A₄,X₄,Y₄,w₄,z₄,r₄⟩ := by
      rw [hq]
      unfold Shape.scale
      congr 1
      change hi*(2*oQ S) ≤ hi*(X+X₃)+S.F.off at g₁
      change hi*(2*oQ S) ≤ hi*(Y+Y₃)+S.F.off at g₂
      refine qext ?_ ?_ ?_ ?_ ?_ ?_
      · show (hi:ℤ)*((A₃:ℤ)+72057594037927936-S.lim) = ((hi*(A₃+72057594037927936):ℕ):ℤ)-((hi*(S.lim/2^60):ℕ):ℤ)*2^60
        rw [mk_down hS 60 (by omega) hi]; push_cast; ring
      · show (hi:ℤ)*((X:ℤ)+X₃-2*oQ S) = ((hi*(X+X₃)+S.F.off-hi*(2*oQ S):ℕ):ℤ)-S.F.off
        rw [Nat.cast_sub g₁]; push_cast; ring
      · show (hi:ℤ)*((Y:ℤ)+Y₃-2*oQ S) = ((hi*(Y+Y₃)+S.F.off-hi*(2*oQ S):ℕ):ℤ)-S.F.off
        rw [Nat.cast_sub g₂]; push_cast; ring
      · show (hi:ℤ).natAbs*(w+w₃) = hi*(w+w₃)
        rw [Int.natAbs_natCast]
      · show (hi:ℤ).natAbs*(z+z₃) = hi*(z+z₃)
        rw [Int.natAbs_natCast]
      · show (hi:ℤ).natAbs*((r+r₃)+cu) = hi*((r+r₃)+cu)
        rw [Int.natAbs_natCast]
    rw [hs2]
    refine qext rfl rfl rfl rfl rfl ?_
    show r₄+(((((((A₃+72057594037927936-S.lim)+(S.lim-(A₃+72057594037927936)))+((w+w₃)+(z+z₃)))+((r+r₃)+cu))*(hi-lo)) >>> 60)+1) =
      r₄+((((((A₃:ℤ)+72057594037927936-S.lim).natAbs+((w+w₃)+(z+z₃))+((r+r₃)+cu))*(hi-lo)) >>> 60)+1)
    have e₉ : ((A₃:ℤ)+72057594037927936-S.lim).natAbs = (A₃+72057594037927936-S.lim)+(S.lim-(A₃+72057594037927936)) := by omega
    rw [e₉]
end W10
end

/- Source module: W10OpsN -/
@[expose] public section

/-! **Exponentials, logarithms and masses of the nodes in raised natural numbers.** -/
namespace W10
open W19 W19.Cube W19.Table
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-- The constants of the shifts by 1, 56, 60, 62. -/
structure SN where
  d₁ : DN
  d₅₆ : DN
  d₆₀ : DN
  d₆₂ : DN
noncomputable def sn (S : Shape) : SN := ⟨dn S 1,dn S 56,dn S 60,dn S 62⟩
noncomputable def snK (S : Shape) (g : SN → Bool) : Bool :=
  dnK S 1 fun a => dnK S 56 fun b => dnK S 60 fun c => dnK S 62 fun d => g ⟨a,b,c,d⟩
theorem snK_eq (S : Shape) (g : SN → Bool) : snK S g = g (sn S) := rfl
/-- `S.gexp` of the pack with raised entries `A₁-A₂`, … -/
noncomputable def gexpN (C : CN) (D : SN) (A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ) (g : QN → Bool) : Bool :=
  SN.rec (motive := fun _ => Bool) (fun d₁ _ d₆₀ _ => tidyR C A₁ A₂ X₁ X₂ Y₁ Y₂ w z r fun p => gexpAtN C d₁ d₆₀ p g) D
theorem gexpN_ok {S : Shape} (hS : S.Fits) {A₁ A₂ X₁ X₂ Y₁ Y₂ w z r : ℕ} {g : QN → Bool} (h : gexpN (cn S) (sn S) A₁ A₂ X₁ X₂ Y₁ Y₂ w z r g = true) :
    ∃ q, g q = true ∧ toQ S q = S.gexp ⟨(A₁:ℤ)-A₂-S.lim,(X₁:ℤ)-X₂-oQ S,(Y₁:ℤ)-Y₂-oQ S,w,z,r⟩ := by
  obtain ⟨p,h₁,h₂⟩ := tidyR_ok hS h
  obtain ⟨q,h₃,h₄⟩ := gexpAtN_ok hS h₁
  exact ⟨q,h₃,by rw [h₄,h₂]; rfl⟩
/-- Half of the square. -/
noncomputable def hsqN (C : CN) (D : SN) (B : QN) (g : QN → Bool) : Bool :=
  mulN C B B fun M => CN.rec (motive := fun _ => Bool) (fun _ _ _ _ _ _ _ _ _ _ _ _ dif _ => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    SN.rec (motive := fun _ => Bool) (fun d₁ _ _ _ => dnN C d₁ A (DN.l d₁) (Nat.add X dif) (Nat.add Y dif) w z r g) D) M) C
theorem hsqN_ok {S : Shape} (hS : S.Fits) {B : QN} {g : QN → Bool} (h : hsqN (cn S) (sn S) B g = true) :
    ∃ q, g q = true ∧ toQ S q = S.scale 1 1 (S.mul (toQ S B) (toQ S B)) := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₁,h₂⟩ := mulN_ok hS h
  obtain ⟨q,h₃,h₄⟩ := dnN_ok hS h₁
  refine ⟨q,h₃,?_⟩
  have hk := hS.wide
  rw [h₄,←h₂]
  unfold Shape.scale
  congr 1
  refine qext ?_ ?_ ?_ (Nat.one_mul _).symm (Nat.one_mul _).symm (Nat.one_mul _).symm
  · show (A:ℤ)-((S.lim/2^1:ℕ):ℤ)*2^1 = 1*((A:ℤ)-S.lim)
    have := mk_down hS 1 (by omega) 1 A
    rw [Nat.one_mul] at this
    rw [this]; push_cast; ring
  · show ((X+(S.F.off-oQ S):ℕ):ℤ)-S.F.off = 1*((X:ℤ)-oQ S)
    rw [raise_off hS]; ring
  · show ((Y+(S.F.off-oQ S):ℕ):ℤ)-S.F.off = 1*((Y:ℤ)-oQ S)
    rw [raise_off hS]; ring
/-- `S.gexp (S.sq B)`. -/
noncomputable def gsqN (C : CN) (D : SN) (B : QN) (g : QN → Bool) : Bool :=
  hsqN C D B fun s => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    gexpN C D (Nat.mul 2 (CN.al C)) A (Nat.mul 2 (CN.oq C)) X (Nat.mul 2 (CN.oq C)) Y w z r g) s
theorem gsqN_ok {S : Shape} (hS : S.Fits) {B : QN} {g : QN → Bool} (h : gsqN (cn S) (sn S) B g = true) :
    ∃ q, g q = true ∧ toQ S q = S.gexp (S.sq (toQ S B)) := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₁,h₂⟩ := hsqN_ok hS h
  obtain ⟨q,h₃,h₄⟩ := gexpN_ok hS h₁
  refine ⟨q,h₃,?_⟩
  rw [h₄,Shape.sq,←h₂]
  refine congrArg S.gexp (qext ?_ ?_ ?_ rfl rfl rfl)
  · show ((Nat.mul 2 S.lim:ℕ):ℤ)-A-S.lim = -((A:ℤ)-S.lim)
    rw [FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 (oQ S):ℕ):ℤ)-X-oQ S = -((X:ℤ)-oQ S)
    rw [FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 (oQ S):ℕ):ℤ)-Y-oQ S = -((Y:ℤ)-oQ S)
    rw [FR.nmul]; push_cast; ring
/-- `S.gexp ((x-t)-B^2/2)`. -/
noncomputable def gmoN (C : CN) (D : SN) (x t B : QN) (g : QN → Bool) : Bool :=
  hsqN C D B fun s => QN.rec (motive := fun _ => Bool) (fun A X Y w z r => QN.rec (motive := fun _ => Bool) (fun A₁ X₁ Y₁ w₁ z₁ r₁ =>
    QN.rec (motive := fun _ => Bool) (fun A₂ X₂ Y₂ w₂ z₂ r₂ =>
    gexpN C D (Nat.add A₁ (Nat.mul 2 (CN.al C))) (Nat.add A₂ A) (Nat.add X₁ (Nat.mul 2 (CN.oq C))) (Nat.add X₂ X) (Nat.add Y₁ (Nat.mul 2 (CN.oq C))) (Nat.add Y₂ Y)
      (Nat.add (Nat.add w₁ w₂) w) (Nat.add (Nat.add z₁ z₂) z) (Nat.add (Nat.add r₁ r₂) r) g) t) x) s
theorem gmoN_ok {S : Shape} (hS : S.Fits) {x t B : QN} {g : QN → Bool} (h : gmoN (cn S) (sn S) x t B g = true) :
    ∃ q, g q = true ∧ toQ S q = S.gexp (((toQ S x).sub (toQ S t)).add (S.sq (toQ S B))) := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₁,h₂⟩ := hsqN_ok hS h
  obtain ⟨A₁,X₁,Y₁,w₁,z₁,r₁⟩ := x
  obtain ⟨A₂,X₂,Y₂,w₂,z₂,r₂⟩ := t
  obtain ⟨q,h₃,h₄⟩ := gexpN_ok hS h₁
  refine ⟨q,h₃,?_⟩
  rw [h₄,Shape.sq,←h₂]
  refine congrArg S.gexp (qext ?_ ?_ ?_ rfl rfl rfl)
  · show ((Nat.add A₁ (Nat.mul 2 S.lim):ℕ):ℤ)-(Nat.add A₂ A:ℕ)-S.lim = ((A₁:ℤ)-S.lim)-((A₂:ℤ)-S.lim)+-((A:ℤ)-S.lim)
    rw [FR.nmul,FR.nadd,FR.nadd]; push_cast; ring
  · show ((Nat.add X₁ (Nat.mul 2 (oQ S)):ℕ):ℤ)-(Nat.add X₂ X:ℕ)-oQ S = ((X₁:ℤ)-oQ S)-((X₂:ℤ)-oQ S)+-((X:ℤ)-oQ S)
    rw [FR.nmul,FR.nadd,FR.nadd]; push_cast; ring
  · show ((Nat.add Y₁ (Nat.mul 2 (oQ S)):ℕ):ℤ)-(Nat.add Y₂ Y:ℕ)-oQ S = ((Y₁:ℤ)-oQ S)-((Y₂:ℤ)-oQ S)+-((Y:ℤ)-oQ S)
    rw [FR.nmul,FR.nadd,FR.nadd]; push_cast; ring

/-! ### Logarithm at a node -/
theorem magN_eq' (S : Shape) (p : QN) : ((((p.A-S.lim)+(S.lim-p.A))+(p.w+p.z))+p.r) = (toQ S p).mag := by
  obtain ⟨A,X,Y,w,z,r⟩ := p
  show ((A-S.lim)+(S.lim-A))+(w+z)+r = ((A:ℤ)-S.lim).natAbs+(w+z)+r
  rw [natAbs_two]
theorem size_zero {S : Shape} (hS : S.Fits) : S.F.size 0 = 0 := by
  have h := hS.fmt.size_eq (N:=0) (δ:=fun _ => 0) (w:=0) (by simp [enc]) (by simp) (by positivity)
  simpa using h
theorem down_tidy {S : Shape} (hS : S.Fits) (q n : ℕ) (P : Q) : S.tidy ((S.down q P).pad n) = (S.down q P).pad n := by
  have key : ∀ R : Q, R.w = S.F.size R.b → R.z = S.F.size R.c → S.tidy R = R := by
    intro R h₁ h₂
    unfold Shape.tidy
    cases Nat.blt R.w S.lim && Nat.blt R.z S.lim
    · rfl
    · exact qext rfl rfl rfl h₁.symm h₂.symm rfl
  refine key _ ?_ ?_ <;>
  · unfold Shape.down
    cases Nat.blt P.w S.lim && Nat.blt P.z S.lim
    · exact (size_zero hS).symm
    · rfl
/-- `S.tidy (S.logW p)`. -/
noncomputable def logN (C : CN) (D : SN) (p : QN) (g : QN → Bool) : Bool :=
  mulN C p p fun M => CN.rec (motive := fun _ => Bool) (fun al _ _ _ _ _ _ _ off _ _ oq _ _ => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    SN.rec (motive := fun _ => Bool) (fun _ _ _ d => inl% (
      BW.pick (Nat.ble (92233720368547758*A) (2*(92233720368547758*al))) (BW.pick (Nat.ble (92233720368547758*X) (off+92233720368547758*oq))
      (BW.pick (Nat.ble (92233720368547758*Y) (off+92233720368547758*oq))
      (dnN C d (2*(92233720368547758*al)-92233720368547758*A) (92233720368547758*(DN.l d)) ((off+92233720368547758*oq)-92233720368547758*X)
        ((off+92233720368547758*oq)-92233720368547758*Y) (92233720368547758*w) (92233720368547758*z) (92233720368547758*r) fun q =>
        QN.rec (motive := fun _ => Bool) (fun A₁ X₁ Y₁ w₁ z₁ r₁ => g ⟨A₁,X₁,Y₁,w₁,z₁,r₁+Nat.succ (((((A-al)+(al-A))+(w+z))+r) >>> 62)⟩) q) false) false) false)) D) M) C
theorem logN_ok {S : Shape} (hS : S.Fits) {p : QN} {g : QN → Bool} (h : logN (cn S) (sn S) p g = true) :
    ∃ q, g q = true ∧ toQ S q = S.tidy (S.logW (toQ S p)) := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₁,h₂⟩ := mulN_ok hS h
  obtain ⟨g₁,h₁⟩ := pick_true.mp h₁
  obtain ⟨g₂,h₁⟩ := pick_true.mp h₁
  obtain ⟨g₃,h₁⟩ := pick_true.mp h₁
  rw [Nat.ble_eq] at g₁ g₂ g₃
  change 92233720368547758*A ≤ 2*(92233720368547758*S.lim) at g₁
  change 92233720368547758*X ≤ S.F.off+92233720368547758*oQ S at g₂
  change 92233720368547758*Y ≤ S.F.off+92233720368547758*oQ S at g₃
  obtain ⟨⟨A₁,X₁,Y₁,w₁,z₁,r₁⟩,h₃,h₄⟩ := dnN_ok hS h₁
  refine ⟨_,h₃,?_⟩
  have hk := hS.wide
  unfold Shape.logW Shape.near
  rw [Shape.scale,down_tidy hS,←h₂]
  have e : (toQ S ⟨A,X,Y,w,z,r⟩).times twoPct = ⟨((2*(92233720368547758*S.lim)-92233720368547758*A:ℕ):ℤ)-((92233720368547758*(S.lim/2^62):ℕ):ℤ)*2^62,
      ((S.F.off+92233720368547758*oQ S-92233720368547758*X:ℕ):ℤ)-S.F.off,((S.F.off+92233720368547758*oQ S-92233720368547758*Y:ℕ):ℤ)-S.F.off,
      92233720368547758*w,92233720368547758*z,92233720368547758*r⟩ := by
    refine qext ?_ ?_ ?_ rfl rfl rfl
    · rw [mk_down hS 62 (by omega),Nat.cast_sub g₁]
      show (-92233720368547758:ℤ)*((A:ℤ)-S.lim) = _
      push_cast; ring
    · rw [Nat.cast_sub g₂]
      show (-92233720368547758:ℤ)*((X:ℤ)-oQ S) = _
      push_cast; ring
    · rw [Nat.cast_sub g₃]
      show (-92233720368547758:ℤ)*((Y:ℤ)-oQ S) = _
      push_cast; ring
  rw [e]
  replace h₄ : toQ S ⟨A₁,X₁,Y₁,w₁,z₁,r₁⟩ = S.down 62 ⟨((2*(92233720368547758*S.lim)-92233720368547758*A:ℕ):ℤ)-((92233720368547758*(S.lim/2^62):ℕ):ℤ)*2^62,
      ((S.F.off+92233720368547758*oQ S-92233720368547758*X:ℕ):ℤ)-S.F.off,((S.F.off+92233720368547758*oQ S-92233720368547758*Y:ℕ):ℤ)-S.F.off,
      92233720368547758*w,92233720368547758*z,92233720368547758*r⟩ := h₄
  rw [←h₄]
  refine qext rfl rfl rfl rfl rfl ?_
  have hm := magN_eq' S ⟨A,X,Y,w,z,r⟩
  show _ = r₁+((toQ S ⟨A,X,Y,w,z,r⟩).mag >>> 62+1)
  rw [←hm]
  rfl

/-! ### Test of a mass -/
/-- `ciOf` of the raised number, raised by 64. -/
noncomputable def ciN (l A : ℕ) : ℕ :=
  BW.pick (Nat.ble (Nat.add (Nat.div (Nat.add (Nat.mul 2 A) 72057594037927936) 144115188075855872) 64) l) 0
    (BW.pick (Nat.ble (Nat.add l 64) (Nat.div (Nat.add (Nat.mul 2 A) 72057594037927936) 144115188075855872)) 128
      (Nat.sub (Nat.add (Nat.div (Nat.add (Nat.mul 2 A) 72057594037927936) 144115188075855872) 64) l))
theorem ciN_eq (l A : ℕ) : ((ciN l A:ℕ):ℤ)-64 = ciOf ((A:ℤ)-((l*2^56:ℕ):ℤ)) := by
  unfold ciN ciOf
  rw [seqZ_eq]
  simp only [FR.nadd,FR.nmul,FR.ndiv,FR.nsub]
  have h : (2*((A:ℤ)-((l*2^56:ℕ):ℤ))+2^56)/2^57 = (((2*A+72057594037927936)/144115188075855872:ℕ):ℤ)-l := by
    push_cast
    omega
  rw [h]
  generalize (2*A+72057594037927936)/144115188075855872 = t
  by_cases c₁ : t+64 ≤ l
  · rw [Nat.ble_eq.mpr c₁,decide_eq_true (by omega)]; rfl
  · rw [ble_false.mpr (by omega),decide_eq_false (by omega)]
    by_cases c₂ : l+64 ≤ t
    · rw [Nat.ble_eq.mpr c₂,decide_eq_true (by omega)]; rfl
    · rw [ble_false.mpr (by omega),decide_eq_false (by omega)]
      show ((t+64-l:ℕ):ℤ)-64 = (t:ℤ)-l
      omega
def fit₁ (al B lo A v m d : ℕ) : Bool :=
  Nat.ble (Nat.mul m 383123885216472214589586756787577295904684780545900544) (Nat.add (Nat.mul (Nat.mul (Nat.mul 1839796536686825612 (Nat.sub A (Nat.add al v))) lo) (Nat.pow 2 B)) (Nat.mul d 383123885216472214589586756787577295904684780545900544))
def fit₂ (al B hi A v m d : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.mul 1839796536686825614 (Nat.add A v)) hi) (Nat.pow 2 B))
    (Nat.add (Nat.mul (Nat.add m d) 383123885216472214589586756787577295904684780545900544) (Nat.mul (Nat.mul (Nat.mul 1839796536686825614 al) hi) (Nat.pow 2 B)))
theorem fit₁_le {al B lo A v m d : ℕ} (h : fit₁ al B lo A v m d = true) :
    m*383123885216472214589586756787577295904684780545900544 ≤ 1839796536686825612*(A-(al+v))*lo*2^B+d*383123885216472214589586756787577295904684780545900544 := by
  unfold fit₁ at h
  rw [Nat.ble_eq] at h
  simpa only [FR.nadd,FR.nmul,FR.nsub,FR.npow] using h
theorem fit₂_le {al B hi A v m d : ℕ} (h : fit₂ al B hi A v m d = true) :
    1839796536686825614*(A+v)*hi*2^B ≤ (m+d)*383123885216472214589586756787577295904684780545900544+1839796536686825614*al*hi*2^B := by
  unfold fit₂ at h
  rw [Nat.ble_eq] at h
  simpa only [FR.nadd,FR.nmul,FR.nsub,FR.npow] using h
noncomputable def fitN (al B lo hi : ℕ) (A : QN) (m d : ℤ) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A _ _ w z r => iN m fun m => iN d fun d =>
    BW.both (fit₁ al B lo A (Nat.add (Nat.add w z) r) m d) (fit₂ al B hi A (Nat.add (Nat.add w z) r) m d)) A
theorem fitN_eq {al B lo hi A X Y w z r : ℕ} {m d : ℤ} : fitN al B lo hi ⟨A,X,Y,w,z,r⟩ m d = iN m (fun m => iN d fun d =>
    BW.both (fit₁ al B lo A (Nat.add (Nat.add w z) r) m d) (fit₂ al B hi A (Nat.add (Nat.add w z) r) m d)) := rfl
theorem fitN_ok {S : Shape} {B lo hi : ℕ} {A : QN} {m₀ d₀ c : ℤ} (hl : (expI (c*2^56)).lo = lo) (hh : (expI (c*2^56)).hi = hi)
    (h : fitN S.lim B lo hi A m₀ d₀ = true) : massFit B (toQ S A) c m₀ d₀ = true := by
  obtain ⟨A,X,Y,w,z,r⟩ := A
  rw [fitN_eq] at h
  obtain ⟨m,hm,h⟩ := iN_ok h
  obtain ⟨d,hd,h⟩ := iN_ok h
  rw [hm,hd]
  obtain ⟨h₁,h₂⟩ := BW.both_iff.mp h
  have h₁ := fit₁_le h₁
  have h₂ := fit₂_le h₂
  simp only [FR.nadd] at h₁ h₂
  unfold massFit
  rw [hl,hh]
  have e₁ : ((toQ S ⟨A,X,Y,w,z,r⟩).a-(toQ S ⟨A,X,Y,w,z,r⟩).dev).toNat = A-(S.lim+((w+z)+r)) := by
    show ((A:ℤ)-S.lim-((w+z+r:ℕ):ℤ)).toNat = _
    omega
  have e₂ : (toQ S ⟨A,X,Y,w,z,r⟩).a+(toQ S ⟨A,X,Y,w,z,r⟩).dev = (A:ℤ)-S.lim+((w+z+r:ℕ):ℤ) := rfl
  rw [e₁,e₂]
  generalize A-(S.lim+((w+z)+r)) = t at h₁ ⊢
  generalize w+z+r = v at h₂ ⊢
  have u₁ : unitN-1 = 1839796536686825612 := by norm_num [unitN]
  have u₂ : unitN+1 = 1839796536686825614 := by norm_num [unitN]
  rw [u₁,u₂]
  generalize S.lim = al at h₂ ⊢
  have p : (2:ℤ)^178 = 383123885216472214589586756787577295904684780545900544 := by norm_num
  rw [p]
  have pB : ((2^B:ℕ):ℤ) = 2^B := by push_cast; rfl
  generalize 2^B = b at h₁ h₂ pB
  rw [←pB]
  have k₁ : (m:ℤ)*383123885216472214589586756787577295904684780545900544 ≤ 1839796536686825612*(t:ℤ)*lo*b+d*383123885216472214589586756787577295904684780545900544 := by exact_mod_cast h₁
  have k₂ : 1839796536686825614*((A:ℤ)+v)*hi*b ≤ ((m:ℤ)+d)*383123885216472214589586756787577295904684780545900544+1839796536686825614*(al:ℤ)*hi*b := by exact_mod_cast h₂
  clear h₁ h₂
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨Int.natCast_nonneg _,?_⟩,?_⟩
  · linear_combination k₁
  · linear_combination k₂
def sh₆₂ (A : ℕ) : ℕ := Nat.add A 4611686018427387904
def sh₅₆ (c : ℕ) : ℕ := Nat.mul c 72057594037927936
def ds₅₆ (c : ℕ) : ℕ := Nat.mul (Nat.add (Nat.sub c 64) (Nat.sub 64 c)) 72057594037927936
theorem sh₆₂_eq (A : ℕ) : ((sh₆₂ A:ℕ):ℤ) = A+2^62 := by unfold sh₆₂; rw [FR.nadd]; push_cast; ring
theorem sh₅₆_eq (A : ℕ) : ((sh₅₆ A:ℕ):ℤ) = A*2^56 := by unfold sh₅₆; rw [FR.nmul]; push_cast; ring
theorem ds₅₆_eq (c : ℕ) : sgZ (Nat.ble c 64) (ds₅₆ c) = ((c:ℤ)-64)*2^56 := by
  unfold sgZ ds₅₆
  simp only [FR.nadd,FR.nmul,FR.nsub]
  by_cases q : c ≤ 64
  · rw [Nat.ble_eq.mpr q,Bool.cond_true]; push_cast; omega
  · rw [ble_false.mpr (by omega),Bool.cond_false]; push_cast; omega
/-- The test of a mass; `W` the weight, `x` the logarithm. -/
noncomputable def massN (C : CN) (D : SN) (B : ℕ) (W x : QN) (m d : ℤ) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => SN.rec (motive := fun _ => Bool) (fun _ d₅₆ _ _ => 
    BW.force (ciN (DN.l d₅₆) A) fun c => gexpN C D (sh₆₂ A) (sh₅₆ c) X 0 Y 0 w z r fun e =>
    mulN C W e fun M => expN (Nat.ble c 64) (ds₅₆ c) fun lo hi => fitN (CN.al C) B lo hi M m d) D) x
theorem massN_ok {S : Shape} (hS : S.Fits) {B : ℕ} {W x : QN} {m d : ℤ} (h : massN (cn S) (sn S) B W x m d = true) :
    massFit B (S.mul (toQ S W) (S.gexp ((toQ S x).sub ⟨ciOf (toQ S x).a*2^56,0,0,0,0,0⟩))) (ciOf (toQ S x).a) m d = true := by
  obtain ⟨A,X,Y,w,z,r⟩ := x
  have hk := hS.wide
  have hl : S.lim/2^56*2^56 = S.lim := by rw [hS.lim]; exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (by omega))
  replace h : BW.force (ciN (S.lim/2^56) A) (fun c => gexpN (cn S) (sn S) (sh₆₂ A) (sh₅₆ c) X 0 Y 0 w z r fun e =>
    mulN (cn S) W e fun M => expN (Nat.ble c 64) (ds₅₆ c) fun lo hi => fitN S.lim B lo hi M m d) = true := h
  rw [BW.force_eq] at h
  have hc := ciN_eq (S.lim/2^56) A
  rw [hl] at hc
  have ha : (toQ S ⟨A,X,Y,w,z,r⟩).a = (A:ℤ)-S.lim := rfl
  rw [ha,←hc]
  generalize ciN (S.lim/2^56) A = c at h
  obtain ⟨e,h₁,h₂⟩ := gexpN_ok hS h
  obtain ⟨M,h₃,h₄⟩ := mulN_ok hS h₁
  have h₅ := expN_ok h₃
  rw [ds₅₆_eq] at h₅
  have h₆ := fitN_ok rfl rfl h₅
  have e₃ : (⟨((sh₆₂ A:ℕ):ℤ)-(sh₅₆ c:ℕ)-S.lim,(X:ℤ)-(0:ℕ)-oQ S,(Y:ℤ)-(0:ℕ)-oQ S,w,z,r⟩ : Q) =
      (toQ S ⟨A,X,Y,w,z,r⟩).sub ⟨((c:ℤ)-64)*2^56,0,0,0,0,0⟩ := by
    refine qext ?_ ?_ ?_ rfl rfl rfl
    · show _ = ((A:ℤ)-S.lim)-((c:ℤ)-64)*2^56
      rw [sh₆₂_eq,sh₅₆_eq]; ring
    · show _ = ((X:ℤ)-oQ S)-0
      push_cast; ring
    · show _ = ((Y:ℤ)-oQ S)-0
      push_cast; ring
  rw [h₄,h₂,e₃] at h₆
  exact h₆
end W10
end

/- Source module: W10Joint -/
@[expose] public section

/-! **One test for a cell.** The base cell, its masses and slopes, and the site records use the same geometry, nodes and logarithms. `cellJ` runs
through the nodes once and gives the three tests `cellF`, `sideF`, `cellN`. -/
namespace W10
open W19 W19.Cube W19.Table
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-! ### Moments -/
/-- A node: weight, logarithm, signal. -/
structure ND where
  w : QN
  x : QN
  s : QN
noncomputable def ND.val (S : Shape) (n : ND) : Q × Q × Q := (toQ S n.w,toQ S n.x,toQ S n.s)
noncomputable def toA (S : Shape) (e : ℕ) (p : QN) : Q := toO S e p.A p.X p.Y p.w p.z p.r
noncomputable def powA (C : CN) (y : QN) (n : ℕ) : QN → List QN → (List QN → Bool) → Bool :=
  Nat.rec (motive := fun _ => QN → List QN → (List QN → Bool) → Bool) (fun _ _ g => g [])
    (fun n ih z l g => List.rec (motive := fun _ => Bool) false (fun a l _ =>
      QN.rec (motive := fun _ => Bool) (fun A X Y w z' r => QN.rec (motive := fun _ => Bool) (fun A' X' Y' w' z'' r' =>
        Nat.rec (motive := fun _ => Bool) (g [⟨Nat.add A A',Nat.add X X',Nat.add Y Y',Nat.add w w',Nat.add z' z'',Nat.add r r'⟩])
          (fun _ _ => mulN C z y fun t => ih t l fun m => g (⟨Nat.add A A',Nat.add X X',Nat.add Y Y',Nat.add w w',Nat.add z' z'',Nat.add r r'⟩::m)) n) z) a) l) n
theorem powA_ok {S : Shape} (hS : S.Fits) (y : QN) (e : ℕ) : ∀ (n : ℕ) (z : QN) (l : List QN) (g : List QN → Bool), powA (cn S) y n z l g = true →
    ∃ m, g m = true ∧ m.map (toA S (Nat.succ e)) = List.zipWith Q.add (l.map (toA S e)) (S.pows (toQ S y) n (toQ S z))
  | 0,_,l,g,h => ⟨[],h,by simp [Shape.pows]⟩
  | n+1,z,[],g,h => absurd h Bool.noConfusion
  | n+1,⟨A',X',Y',w',z',r'⟩,⟨A,X,Y,w,z,r⟩::l,g,h => by
    have ha := toO_add S e A X Y w z r ⟨A',X',Y',w',z',r'⟩
    cases n with
    | zero =>
      refine ⟨_,h,?_⟩
      rw [Shape.pows,Q.force_eq,Shape.pows,List.map_cons,List.map_cons,List.zipWith_cons_cons]
      exact congrArg₂ List.cons ha (by simp)
    | succ n =>
      obtain ⟨t,h₁,h₂⟩ := mulN_ok hS (P:=⟨A',X',Y',w',z',r'⟩) (R:=y) h
      obtain ⟨m,h₃,h₄⟩ := powA_ok hS y e (n+1) t l (fun m => g (⟨Nat.add A A',Nat.add X X',Nat.add Y Y',Nat.add w w',Nat.add z z',Nat.add r r'⟩::m)) h₁
      refine ⟨_,h₃,?_⟩
      rw [Shape.pows,Q.force_eq,List.map_cons,List.map_cons,List.zipWith_cons_cons,←h₂,←h₄]
      exact congrArg₂ List.cons ha rfl
noncomputable def magN (C : CN) (p : QN) : ℕ :=
  QN.rec (motive := fun _ => ℕ) (fun A X Y w z r => Nat.add (Nat.add (Nat.add (Nat.sub A (CN.al C)) (Nat.sub (CN.al C) A)) (Nat.add w z)) r) p
theorem magN_eq (S : Shape) (p : QN) : magN (cn S) p = (toQ S p).mag := by
  obtain ⟨A,X,Y,w,z,r⟩ := p
  show ((A-S.lim)+(S.lim-A))+(w+z)+r = ((A:ℤ)-S.lim).natAbs+(w+z)+r
  rw [natAbs_two]
noncomputable def mxN {γ : Type} (a b : ℕ) (g : ℕ → γ) : γ := BW.force (Nat.add a (Nat.sub b a)) g
theorem mxN_eq {γ : Type} (a b : ℕ) (g : ℕ → γ) : mxN a b g = g (max a b) := by
  show g (a+(b-a)) = _
  congr 1
  omega
/-- `4p`. -/
noncomputable def fourN (C : CN) (p : QN) (g : QN → Bool) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    subR (Nat.mul 4 A) (Nat.mul 3 (CN.al C)) (Nat.mul 4 X) (Nat.mul 3 (CN.oq C)) (Nat.mul 4 Y) (Nat.mul 3 (CN.oq C)) (Nat.mul 4 w) (Nat.mul 4 z) (Nat.mul 4 r) g) p
theorem fourN_ok {S : Shape} {p : QN} {g : QN → Bool} (h : fourN (cn S) p g = true) : ∃ q, g q = true ∧ toQ S q = (toQ S p).times 4 := by
  obtain ⟨A,X,Y,w₀,z₀,r⟩ := p
  obtain ⟨y',h₉,h₁₀⟩ := subR_ok S h
  refine ⟨y',h₉,?_⟩
  rw [h₁₀]
  refine qext ?_ ?_ ?_ rfl rfl rfl
  · show ((Nat.mul 4 A:ℕ):ℤ)-(Nat.mul 3 S.lim:ℕ)-S.lim = 4*((A:ℤ)-S.lim)
    rw [FR.nmul,FR.nmul]; push_cast; ring
  · show ((Nat.mul 4 X:ℕ):ℤ)-(Nat.mul 3 (oQ S):ℕ)-oQ S = 4*((X:ℤ)-oQ S)
    rw [FR.nmul,FR.nmul]; push_cast; ring
  · show ((Nat.mul 4 Y:ℕ):ℤ)-(Nat.mul 3 (oQ S):ℕ)-oQ S = 4*((Y:ℤ)-oQ S)
    rw [FR.nmul,FR.nmul]; push_cast; ring
/-- The moments of one node; `p` its relative signal. -/
noncomputable def momK (C : CN) (D : SN) (MS : ℕ) (tau w x p : QN) (l : List QN) (g : List QN → Bool) : Bool :=
  gmoN C D x tau p fun E => mulN C w E fun z => fourN C p fun y => powA C y (Nat.add MS 5) z l g
theorem momK_ok {S : Shape} (hS : S.Fits) {MS : ℕ} {tau w x p : QN} {l : List QN} {g : List QN → Bool} (e : ℕ)
    (h : momK (cn S) (sn S) MS tau w x p l g = true) : ∃ m, g m = true ∧ m.map (toA S (Nat.succ e)) = List.zipWith Q.add (l.map (toA S e))
      (S.pows ((toQ S p).times 4) (MS+5) (S.mul (toQ S w) (S.gexp (((toQ S x).sub (toQ S tau)).add (S.sq (toQ S p)))))) := by
  obtain ⟨E,h₁,h₂⟩ := gmoN_ok hS h
  obtain ⟨z,h₃,h₄⟩ := mulN_ok hS h₁
  obtain ⟨y,h₅,h₆⟩ := fourN_ok h₃
  obtain ⟨m,h₇,h₈⟩ := powA_ok hS y e _ _ _ _ h₅
  exact ⟨m,h₇,by rw [h₈,h₆,h₄,h₂]⟩
noncomputable def momL (C : CN) (D : SN) (MS : ℕ) (U tau : QN) (L : List ND) : ℕ → List QN → (ℕ → List QN → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → List QN → (ℕ → List QN → Bool) → Bool) (fun b l g => g b l)
    (fun n _ ih b l g => ND.rec (motive := fun _ => Bool) (fun w x s => relN C U s fun p => mxN b (magN C p) fun b =>
      momK C D MS tau w x p l fun l => ih b l g) n) L
theorem momL_ok {S : Shape} (hS : S.Fits) {MS : ℕ} {U tau : QN} : ∀ (L : List ND) (b e : ℕ) (l : List QN) (g : ℕ → List QN → Bool),
    momL (cn S) (sn S) MS U tau L b l g = true → ∃ m, g (maxN Q.mag ((L.map (ND.val S)).map fun n => S.tidy (n.2.2.sub (toQ S U))) b) m = true ∧
      m.map (toA S (e+L.length)) = sumLists (List.zipWith (fun (N : Q × Q × Q) (p : Q) => S.pows (p.times 4) (MS+5) (S.mul N.1 (S.gexp ((N.2.1.sub (toQ S tau)).add (S.sq p)))))
        (L.map (ND.val S)) ((L.map (ND.val S)).map fun n => S.tidy (n.2.2.sub (toQ S U)))) (l.map (toA S e))
  | [],b,e,l,g,h => ⟨l,h,rfl⟩
  | ⟨w,x,s⟩::L,b,e,l,g,h => by
    obtain ⟨p,h₁,h₂⟩ := relN_ok hS h
    rw [mxN_eq,magN_eq] at h₁
    obtain ⟨m,h₃,h₄⟩ := momK_ok hS e h₁
    obtain ⟨m',h₅,h₆⟩ := momL_ok hS L _ (Nat.succ e) m g h₃
    refine ⟨m',?_,?_⟩
    · rw [h₂] at h₅
      exact h₅
    · rw [List.length_cons,show e+(L.length+1) = Nat.succ e+L.length by omega,h₆,h₄,h₂]
      simp only [List.map_cons,List.zipWith_cons_cons,sumLists,forceL_eq]
      rfl
/-- The sums of `e` nodes are the stored moments. -/
noncomputable def cmpL (C : CN) (e : ℕ) (l : List QN) : List Q → Bool :=
  List.rec (motive := fun _ => List Q → Bool) (fun M => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) M)
    (fun p _ ih M => List.rec (motive := fun _ => Bool) false (fun q M _ => BW.both (QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
      tidyR C (Nat.add A (CN.al C)) (Nat.mul e (CN.al C)) (Nat.add X (CN.oq C)) (Nat.mul e (CN.oq C)) (Nat.add Y (CN.oq C)) (Nat.mul e (CN.oq C)) w z r fun t => eqN C t q) p) (ih M)) M) l
theorem cmpL_ok {S : Shape} (hS : S.Fits) {e : ℕ} : ∀ {l : List QN} {M : List Q}, cmpL (cn S) e l M = true → (l.map (toA S e)).map S.tidy = M
  | [],[],_ => rfl
  | [],_::_,h => absurd h Bool.noConfusion
  | _::_,[],h => absurd h Bool.noConfusion
  | ⟨A,X,Y,w,z,r⟩::l,q::M,h => by
    obtain ⟨h₁,h₂⟩ := BW.both_iff.mp h
    obtain ⟨t,h₃,h₄⟩ := tidyR_ok hS h₁
    rw [List.map_cons,List.map_cons,cmpL_ok hS h₂,←eqN_ok h₃,h₄]
    refine congrArg (fun a => S.tidy a::M) (qext ?_ ?_ ?_ rfl rfl rfl)
    · show (A:ℤ)-e*S.lim = ((Nat.add A S.lim:ℕ):ℤ)-(Nat.mul e S.lim:ℕ)-S.lim
      rw [FR.nadd,FR.nmul]; push_cast; ring
    · show (X:ℤ)-e*oQ S = ((Nat.add X (oQ S):ℕ):ℤ)-(Nat.mul e (oQ S):ℕ)-oQ S
      rw [FR.nadd,FR.nmul]; push_cast; ring
    · show (Y:ℤ)-e*oQ S = ((Nat.add Y (oQ S):ℕ):ℤ)-(Nat.mul e (oQ S):ℕ)-oQ S
      rw [FR.nadd,FR.nmul]; push_cast; ring
end W10
end

/- Source module: W10Head -/
@[expose] public section

/-! **Knots and slopes at the ends of a cell in raised natural numbers.** -/
namespace W10
open W19 W19.Cube W19.Table
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-- `S.tidy (2*(B+y)-D)`. -/
noncomputable def cheb₂ (C : CN) (B y D : QN) (g : QN → Bool) : Bool :=
  QN.rec (motive := fun _ => Bool) (fun A X Y w z r => QN.rec (motive := fun _ => Bool) (fun A₁ X₁ Y₁ w₁ z₁ r₁ => QN.rec (motive := fun _ => Bool) (fun A₂ X₂ Y₂ w₂ z₂ r₂ =>
    tidyR C (Nat.mul 2 (Nat.add A A₁)) (Nat.add A₂ (Nat.mul 2 (CN.al C))) (Nat.mul 2 (Nat.add X X₁)) (Nat.add X₂ (Nat.mul 2 (CN.oq C)))
      (Nat.mul 2 (Nat.add Y Y₁)) (Nat.add Y₂ (Nat.mul 2 (CN.oq C)))
      (Nat.add (Nat.mul 2 (Nat.add w w₁)) w₂) (Nat.add (Nat.mul 2 (Nat.add z z₁)) z₂) (Nat.add (Nat.mul 2 (Nat.add r r₁)) r₂) g) D) y) B
theorem cheb₂_ok {S : Shape} (hS : S.Fits) {B y D : QN} {g : QN → Bool} (h : cheb₂ (cn S) B y D g = true) :
    ∃ q, g q = true ∧ toQ S q = S.tidy ((((toQ S B).add (toQ S y)).times 2).sub (toQ S D)) := by
  obtain ⟨A,X,Y,w,z,r⟩ := B
  obtain ⟨A₁,X₁,Y₁,w₁,z₁,r₁⟩ := y
  obtain ⟨A₂,X₂,Y₂,w₂,z₂,r₂⟩ := D
  obtain ⟨q,h₁,h₂⟩ := tidyR_ok hS h
  refine ⟨q,h₁,h₂.trans (congrArg S.tidy (qext ?_ ?_ ?_ rfl rfl rfl))⟩
  · show ((Nat.mul 2 (Nat.add A A₁):ℕ):ℤ)-(Nat.add A₂ (Nat.mul 2 S.lim):ℕ)-S.lim = 2*(((A:ℤ)-S.lim)+((A₁:ℤ)-S.lim))-((A₂:ℤ)-S.lim)
    rw [FR.nmul,FR.nadd,FR.nadd,FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 (Nat.add X X₁):ℕ):ℤ)-(Nat.add X₂ (Nat.mul 2 (oQ S)):ℕ)-oQ S = 2*(((X:ℤ)-oQ S)+((X₁:ℤ)-oQ S))-((X₂:ℤ)-oQ S)
    rw [FR.nmul,FR.nadd,FR.nadd,FR.nmul]; push_cast; ring
  · show ((Nat.mul 2 (Nat.add Y Y₁):ℕ):ℤ)-(Nat.add Y₂ (Nat.mul 2 (oQ S)):ℕ)-oQ S = 2*(((Y:ℤ)-oQ S)+((Y₁:ℤ)-oQ S))-((Y₂:ℤ)-oQ S)
    rw [FR.nmul,FR.nadd,FR.nadd,FR.nmul]; push_cast; ring
/-- `Shape.slope`. -/
noncomputable def slopeN (C : CN) (v : QN) (l : List QN) : QN → QN → QN → QN → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => QN → QN → QN → QN → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ _ _ _ e a x y w z r k => k e a x y w z r)
    (fun c t ih A B D E e a x y w z r k => mulN C c D fun p => QN.rec (motive := fun _ => Bool) (fun a' x' y' w' z' r' =>
      List.rec (motive := fun _ => Bool) (k (Nat.succ e) (Nat.add a a') (Nat.add x x') (Nat.add y y') (Nat.add w w') (Nat.add z z') (Nat.add r r'))
        (fun _ _ _ => mulN C v B fun P => chebN C P A fun P => mulN C v E fun R => cheb₂ C B R D fun R =>
          ih B P E R (Nat.succ e) (Nat.add a a') (Nat.add x x') (Nat.add y y') (Nat.add w w') (Nat.add z z') (Nat.add r r') k) t) p) l
theorem slopeN_ok {S : Shape} (hS : S.Fits) (v : QN) : ∀ (l : List QN) (A B D E : QN) (e a x y w z r : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
    slopeN (cn S) v l A B D E e a x y w z r k = true → ∃ e' a' x' y' w' z' r', k e' a' x' y' w' z' r' = true ∧
      toO S e' a' x' y' w' z' r' = S.slope (toQ S v) (l.map (toQ S)) (toQ S A) (toQ S B) (toQ S D) (toQ S E) (toO S e a x y w z r)
  | [],_,_,_,_,e,a,x,y,w,z,r,_,h => ⟨e,a,x,y,w,z,r,h,rfl⟩
  | c::t,A,B,D,E,e,a,x,y,w,z,r,k,h => by
    obtain ⟨p,h₁,h₂⟩ := mulN_ok hS (P:=c) (R:=D) h
    rw [List.map_cons,Shape.slope]
    simp only [Q.force_eq]
    rw [←h₂,←toO_add]
    cases t with
    | nil => exact ⟨_,_,_,_,_,_,_,h₁,rfl⟩
    | cons c' t =>
      obtain ⟨P,h₃,h₄⟩ := mulN_ok hS (P:=v) (R:=B) h₁
      obtain ⟨P',h₅,h₆⟩ := chebN_ok hS h₃
      obtain ⟨R,h₇,h₈⟩ := mulN_ok hS (P:=v) (R:=E) h₅
      obtain ⟨R',h₉,h₁₀⟩ := cheb₂_ok hS h₇
      rw [←h₄,←h₆,←h₈,←h₁₀]
      exact slopeN_ok hS v (c'::t) B P' E R' _ _ _ _ _ _ _ k h₉
noncomputable def zeN (C : CN) : QN := ⟨CN.al C,CN.oq C,CN.oq C,0,0,0⟩
theorem zeN_eq (S : Shape) : toQ S (zeN (cn S)) = zeroQ := qext (sub_self _) (sub_self _) (sub_self _) rfl rfl rfl
/-- `slopeTest (G.slope S N m)`. -/
noncomputable def slpN (C : CN) (gi : QN) (co : List QN) (u₁ u₂ : ℕ) (m : QN) : Bool :=
  mulN C m gi fun t => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
    subR (Nat.add (Nat.mul 2 A) u₁) (Nat.add (CN.al C) u₂) (Nat.mul 2 X) (CN.oq C) (Nat.mul 2 Y) (CN.oq C) (Nat.mul 2 w) (Nat.mul 2 z) (Nat.succ (Nat.mul 2 r)) fun v =>
    slopeN C v co (unN C) v (zeN C) (unN C) 0 0 0 0 0 0 0 fun e a x y w z r =>
    subR (Nat.add a (CN.al C)) (Nat.mul e (CN.al C)) (Nat.add x (CN.oq C)) (Nat.mul e (CN.oq C)) (Nat.add y (CN.oq C)) (Nat.mul e (CN.oq C)) w z r fun p =>
    mulN C p gi fun q => Nat.ble (Nat.mul 200 (magN C q)) 432345564227567616) t
theorem slpN_ok {S : Shape} (hS : S.Fits) {G : Geo} {N : Node} {gi m : QN} {co : List QN} {u₁ u₂ : ℕ}
    (h₁ : toQ S gi = G.ginv) (h₃ : co.map (toQ S) = G.coef) (h₄ : N.u = (u₁:ℤ)-u₂)
    (h : slpN (cn S) gi co u₁ u₂ m = true) : slopeTest (G.slope S N (toQ S m)) = true := by
  obtain ⟨⟨A,X,Y,w,z,r⟩,h₅,h₆⟩ := mulN_ok hS h
  obtain ⟨v,h₇,h₈⟩ := subR_ok S h₅
  obtain ⟨e',a',x',y',w',z',r',h₉,hp⟩ := slopeN_ok hS v co _ _ _ _ _ _ _ _ _ _ _ _ h₇
  obtain ⟨p,h₁₀,h₁₁⟩ := subR_ok S h₉
  obtain ⟨q,h₁₂,h₁₃⟩ := mulN_ok hS h₁₀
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
  have ho : toQ S p = toO S e' a' x' y' w' z' r' := by
    rw [h₁₁]
    refine qext ?_ ?_ ?_ rfl rfl rfl
    · show ((Nat.add a' S.lim:ℕ):ℤ)-(Nat.mul e' S.lim:ℕ)-S.lim = (a':ℤ)-e'*S.lim
      rw [FR.nadd,FR.nmul]; push_cast; ring
    · show ((Nat.add x' (oQ S):ℕ):ℤ)-(Nat.mul e' (oQ S):ℕ)-oQ S = (x':ℤ)-e'*oQ S
      rw [FR.nadd,FR.nmul]; push_cast; ring
    · show ((Nat.add y' (oQ S):ℕ):ℤ)-(Nat.mul e' (oQ S):ℕ)-oQ S = (y':ℤ)-e'*oQ S
      rw [FR.nadd,FR.nmul]; push_cast; ring
  unfold slopeTest Geo.slope
  rw [Q.force_eq,Q.force_eq,←hv,←h₁,←h₃,←unN_eq S,←zeN_eq S]
  rw [unN_eq,zeN_eq,hz] at hp
  rw [unN_eq,zeN_eq,←hp,←ho,←h₁₃]
  rw [magN_eq,Nat.ble_eq] at h₁₂
  change 200*(toQ S q).mag ≤ 432345564227567616 at h₁₂
  rw [Nat.ble_eq]
  have e : ((toQ S q).times 2).mag = 2*(toQ S q).mag := by
    show (2*(toQ S q).a).natAbs+(2*(toQ S q).w+2*(toQ S q).z)+2*(toQ S q).r = 2*((toQ S q).a.natAbs+((toQ S q).w+(toQ S q).z)+(toQ S q).r)
    rw [Int.natAbs_mul]
    show 2*(toQ S q).a.natAbs+_+_ = _
    ring
  rw [e]
  unfold ONE
  omega
/-- `(G.knot S N).same K`. -/
noncomputable def knotN (C : CN) (D : SN) (S : Shape) (G : Geo) (gi sh : QN) (co : List QN) (N : Node) (K : Knot) : Bool :=
  (mixF S G N).fc fun v => cvN C (posF S G N v) fun p => logN C D p fun x => cvN C v fun v => sigN C gi sh co (posN N.u) (negN N.u) v fun s =>
    BW.both (BW.both (eqN C x K.L) (eqN C s K.u)) (sameZ (K.L.a+K.L.dev) K.lx)
theorem same_refl (q : Q) : q.same q = true := by
  simp [Q.same]
theorem knotN_ok {S : Shape} (hS : S.Fits) {G : Geo} {N : Node} {K : Knot} {gi sh : QN} {co : List QN}
    (h₁ : toQ S gi = G.ginv) (h₂ : toQ S sh = G.shift) (h₃ : co.map (toQ S) = G.coef)
    (h : knotN (cn S) (sn S) S G gi sh co N K = true) : (G.knot S N).same K = true := by
  unfold knotN at h
  rw [Q.fc_eq,mixF_eq,posF_eq] at h
  obtain ⟨p,h,hp⟩ := cvN_ok h
  obtain ⟨x,h,hx⟩ := logN_ok hS h
  obtain ⟨v,h,hv⟩ := cvN_ok h
  obtain ⟨s,h,hs⟩ := sigN_ok hS h₁ h₂ h₃ (pos_neg N.u).symm h
  obtain ⟨h,h₆⟩ := BW.both_iff.mp h
  obtain ⟨h₄,h₅⟩ := BW.both_iff.mp h
  have h₄ := eqN_ok h₄
  have h₅ := eqN_ok h₅
  rw [hp] at hx
  rw [hv] at hs
  have e : G.knot S N = K := by
    unfold Geo.knot
    simp only [Q.force_eq]
    rw [←hx,←hs,h₄,h₅,sameZ_eq h₆]
  rw [e]
  simp only [Knot.same,same_refl,Bool.true_and]
  exact decide_eq_true rfl
end W10
end

/- Source module: W10ColN -/
@[expose] public section

/-! **Columns of a site in natural numbers.** The sum of the products of a column is computed from the raised entries; the raised parts are
taken off once at the end. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-- Raised entries of a pack, `n = |a|`, `h = w+z`, `m` its size. -/
structure EN where
  A : ℕ
  X : ℕ
  Y : ℕ
  n : ℕ
  w : ℕ
  h : ℕ
  m : ℕ
def enOf (S : Shape) (p : QN) : EN :=
  ⟨p.A,p.X,p.Y,(p.A-S.lim)+(S.lim-p.A),p.w,p.w+p.z,((p.A-S.lim)+(S.lim-p.A))+(p.w+p.z)+p.r⟩
/-- Entries of a list and the sums of the raised parts. -/
noncomputable def enL (C : CN) (l : List QN) : ℕ → ℕ → ℕ → (List EN → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (List EN → ℕ → ℕ → ℕ → Bool) → Bool) (fun a b c g => g [] a b c)
    (fun p _ ih a b c g => QN.rec (motive := fun _ => Bool) (fun A X Y w z r =>
      ih (Nat.add a (Nat.mul (CN.al C) A)) (Nat.add b (Nat.add (Nat.mul (CN.al C) X) (Nat.mul (CN.oq C) A)))
        (Nat.add c (Nat.add (Nat.add (Nat.mul (CN.al C) Y) (Nat.mul (CN.oq C) A)) (Nat.mul (CN.oq C) X)))
        fun l a b c => g (⟨A,X,Y,Nat.add (Nat.sub A (CN.al C)) (Nat.sub (CN.al C) A),w,Nat.add w z,
          Nat.add (Nat.add (Nat.add (Nat.sub A (CN.al C)) (Nat.sub (CN.al C) A)) (Nat.add w z)) r⟩::l) a b c) p) l
/-- Sum of `f` over the list. -/
def sF (f : QN → ℕ) : List QN → ℕ → ℕ
  | [],a => a
  | p::l,a => sF f l (a+f p)
def fA (S : Shape) (p : QN) : ℕ := S.lim*p.A
noncomputable def fB (S : Shape) (p : QN) : ℕ := S.lim*p.X+oQ S*p.A
noncomputable def fC (S : Shape) (p : QN) : ℕ := S.lim*p.Y+oQ S*p.A+oQ S*p.X
theorem enL_eq (S : Shape) : ∀ (l : List QN) (a b c : ℕ) (g : List EN → ℕ → ℕ → ℕ → Bool),
    enL (cn S) l a b c g = g (l.map (enOf S)) (sF (fA S) l a) (sF (fB S) l b) (sF (fC S) l c)
  | [],_,_,_,_ => rfl
  | ⟨A,X,Y,w,z,r⟩::l,a,b,c,g => enL_eq S l _ _ _ fun l a b c => g (enOf S ⟨A,X,Y,w,z,r⟩::l) a b c
/-- Sums of the raised products, of the parts in the norms and of the products of the sizes. -/
noncomputable def dotN (l : List EN) : List EN → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List EN → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun m a b c N M k => List.rec (motive := fun _ => Bool) (k a b c N M) (fun _ _ _ => false) m)
    (fun P _ ih m a b c N M k => List.rec (motive := fun _ => Bool) false (fun V m _ =>
      EN.rec (motive := fun _ => Bool) (fun A X Y n w h t => EN.rec (motive := fun _ => Bool) (fun A' X' Y' n' w' h' t' =>
        ih m (Nat.add a (Nat.mul A A')) (Nat.add b (Nat.add (Nat.mul A X') (Nat.mul A' X)))
          (Nat.add c (Nat.add (Nat.add (Nat.mul A Y') (Nat.mul A' Y)) (Nat.mul X X')))
          (Nat.add N (Nat.add (Nat.mul n n') (Nat.add (Nat.add (Nat.mul n h') (Nat.mul n' h)) (Nat.mul w w'))))
          (Nat.add M (Nat.mul t t')) k) V) P) m) l
theorem sF_add (f : QN → ℕ) : ∀ (l : List QN) (a : ℕ), sF f l a = sF f l 0+a
  | [],a => (Nat.zero_add a).symm
  | p::l,a => by rw [sF,sF,sF_add f l (a+f p),sF_add f l (0+f p)]; ring
theorem dotN_ok (S : Shape) : ∀ (l m : List QN) (a b c N M : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (D : Q),
    dotN (l.map (enOf S)) (m.map (enOf S)) a b c N M k = true → ∃ a' b' c' N' M', k a' b' c' N' M' = true ∧ N ≤ N' ∧
      (dotR (l.map (toQ S)) (m.map (toQ S)) D).a+a+sF (fA S) l 0+sF (fA S) m 0 = D.a+a'+l.length*(S.lim*S.lim) ∧
      (dotR (l.map (toQ S)) (m.map (toQ S)) D).b+b+sF (fB S) l 0+sF (fB S) m 0 = D.b+b'+l.length*(2*(S.lim*oQ S)) ∧
      (dotR (l.map (toQ S)) (m.map (toQ S)) D).c+c+sF (fC S) l 0+sF (fC S) m 0 = D.c+c'+l.length*(2*(S.lim*oQ S)+oQ S*oQ S) ∧
      (dotR (l.map (toQ S)) (m.map (toQ S)) D).w+N ≤ D.w+N' ∧ (dotR (l.map (toQ S)) (m.map (toQ S)) D).z+N ≤ D.z+N' ∧
      (dotR (l.map (toQ S)) (m.map (toQ S)) D).r+N'+M = D.r+M'+N
  | [],[],a,b,c,N,M,k,D,h => ⟨a,b,c,N,M,h,le_rfl,by simp [dotR,sF],by simp [dotR,sF],by simp [dotR,sF],le_rfl,le_rfl,by simp only [List.map_nil,dotR]; omega⟩
  | [],_::_,_,_,_,_,_,_,_,h => absurd h Bool.noConfusion
  | _::_,[],_,_,_,_,_,_,_,h => absurd h Bool.noConfusion
  | ⟨A,X,Y,w,z,r⟩::l,⟨A',X',Y',w',z',r'⟩::m,a,b,c,N,M,k,D,h => by
    obtain ⟨a₁,b₁,c₁,N₁,M₁,h₀,hN,h₁,h₂,h₃,h₄,h₅,h₆⟩ := dotN_ok S l m _ _ _ _ _ k (D.add ((toQ S ⟨A,X,Y,w,z,r⟩).raw (toQ S ⟨A',X',Y',w',z',r'⟩))) h
    refine ⟨a₁,b₁,c₁,N₁,M₁,h₀,?_⟩
    rw [List.map_cons,List.map_cons,dotR]
    generalize dotR (l.map (toQ S)) (m.map (toQ S)) (D.add ((toQ S ⟨A,X,Y,w,z,r⟩).raw (toQ S ⟨A',X',Y',w',z',r'⟩))) = R at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    clear h h₀
    simp only [List.length_cons,sF]
    rw [sF_add _ l (0+_),sF_add _ m (0+_),sF_add _ l (0+_),sF_add _ m (0+_),sF_add _ l (0+_),sF_add _ m (0+_)]
    simp only [enOf,FR.nadd,FR.nmul,Q.add,toQ,Q.raw,Q.mag,natAbs_two,fA,fB,fC] at hN h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    generalize (A-S.lim)+(S.lim-A) = n at *
    generalize (A'-S.lim)+(S.lim-A') = n' at *
    refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
    · push_cast at h₁ ⊢; linear_combination h₁
    · push_cast at h₂ ⊢; linear_combination h₂
    · push_cast at h₃ ⊢; linear_combination h₃
    · linarith [Nat.zero_le (n*n'),Nat.zero_le (n*z'),Nat.zero_le (n'*z),Nat.zero_le (w*w')]
    · linarith [Nat.zero_le (n*n'),Nat.zero_le (n*w'),Nat.zero_le (n'*w)]
    · linear_combination h₆
/-- Data of a column. -/
structure CC where
  l : List EN
  a : ℕ
  b : ℕ
  c : ℕ
  r₁ : ℕ
  r₂ : ℕ
  h₁ : ℤ
  h₃ : ℕ
  h₄ : ℕ
noncomputable def ccOf (S : Shape) (l : List QN) (C : Col) : CC :=
  ⟨l.map (enOf S),sF (fA S) l 0,sF (fB S) l 0,sF (fC S) l 0,C.r₁,C.r₂,C.h₁,C.h₃,C.h₄⟩
/-- One column at a site; `e` the number of coefficients, `cA`, `cB`, `cC` the raised parts. -/
noncomputable def colN (C : CN) (D cA cB cC : ℕ) (V : List EN) (a' b' c' E : ℕ) (u ρ : ℤ) (Z : CC) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al _ _ _ k one low top off _ _ _ _ _ => CC.rec (motive := fun _ => Bool) (fun l la lb lc r₁ r₂ h₁ h₃ h₄ =>
    dotN l V 0 0 0 0 0 fun a b c N M => inl% (
      let u' := (b+cB)-(lb+b')
      let v := (c+cC)-(lc+c')
      let p := u' &&& (((u' >>> k) &&& one)*low)
      let q := v &&& (((v >>> k) &&& one)*low)
      BW.pick (Nat.ble al N) false (BW.pick (Nat.ble (la+a') (a+cA)) (BW.pick (Nat.ble (lb+b') (b+cB)) (BW.pick (Nat.ble (lc+c') (c+cC)) (bulkK h₁ D h₃ h₄ (FR.zsub (((a+cA)-(la+a')) >>> 56) al)
        ((((p%top+((p+off)-u')%top)+(q%top+((q+off)-v)%top))+((M-N)+(r₁*E+r₂))) >>> 56+2) u ρ) false) false) false))) Z) C
theorem shr_off {x : ℤ} {n l : ℕ} (h : (n:ℤ) = x+l*2^56) : (((n >>> 56:ℕ):ℤ)-l) = Int.shiftRight x 56 := by
  have h₁ : Int.shiftRight x 56 = x/((2^56:ℕ):ℤ) := Int.shiftRight_eq_div_pow x 56
  rw [h₁,Nat.shiftRight_eq_div_pow,Int.natCast_div,h]
  push_cast
  rw [Int.add_mul_ediv_right _ _ (by norm_num)]
  ring
theorem colN_ok {S : Shape} {D e E cA cB cC : ℕ} {l m : List QN} {C : Col} {u ρ : List ℤ} (hl : l.map (toQ S) = C.P) (he : l.length = e)
    (hA : cA = e*(S.lim*S.lim)+S.lim*2^56) (hB : cB = e*(2*(S.lim*oQ S))+S.F.off) (hC : cC = e*(2*(S.lim*oQ S)+oQ S*oQ S)+S.F.off)
    (h : colN (cn S) D cA cB cC (m.map (enOf S)) (sF (fA S) m 0) (sF (fB S) m 0) (sF (fC S) m 0) E (Rec.atD u C.c) (Rec.atD ρ C.c) (ccOf S l C) = true) :
    colK D (pre S) e (m.map (toQ S)) E u ρ C = true := by
  obtain ⟨c₀,P,r₁,r₂,h₁,h₃,h₄⟩ := C
  obtain ⟨a,b,c,N,M,hk,-,ha,hb,hc,hw,hz,hr⟩ := dotN_ok S l m 0 0 0 0 0 _ zeroQ h
  obtain ⟨g₁,hk⟩ := pick_false.mp hk
  obtain ⟨g₂,hk⟩ := pick_true.mp hk
  obtain ⟨g₃,hk⟩ := pick_true.mp hk
  obtain ⟨g₄,hk⟩ := pick_true.mp hk
  rw [ble_false] at g₁
  rw [Nat.ble_eq] at g₂ g₃ g₄
  replace hl : l.map (toQ S) = P := hl
  subst hl
  change N < S.lim at g₁
  change sF (fA S) l 0+sF (fA S) m 0 ≤ a+cA at g₂
  change sF (fB S) l 0+sF (fB S) m 0 ≤ b+cB at g₃
  change sF (fC S) l 0+sF (fC S) m 0 ≤ c+cC at g₄
  unfold colK
  simp only [dotK_eq,tidyK_eq,qK_eq,sN_eq,sZ_eq]
  generalize dotR (l.map (toQ S)) (m.map (toQ S)) zeroQ = R at ha hb hc hw hz hr ⊢
  simp only [zeroQ,he] at ha hb hc hw hz hr
  have ht : (Nat.blt R.w S.lim && Nat.blt R.z S.lim) = true := by
    rw [Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq]
    omega
  unfold Shape.tidy
  simp only [ht,Bool.cond_true]
  have hlen : Nat.beq (l.map (toQ S)).length e = true := by rw [List.length_map,he]; exact Nat.beq_refl e
  rw [hlen,Bool.true_and]
  have sb : S.F.size R.b = szN (pre S) ((b+cB)-(sF (fB S) l 0+sF (fB S) m 0)) := by
    rw [←FR.size_eq,FR.size_of S (u:=(b+cB)-(sF (fB S) l 0+sF (fB S) m 0))]
    · rfl
    · rw [Nat.cast_sub g₃,hB]
      push_cast at hb ⊢
      linear_combination hb
  have sc : S.F.size R.c = szN (pre S) ((c+cC)-(sF (fC S) l 0+sF (fC S) m 0)) := by
    rw [←FR.size_eq,FR.size_of S (u:=(c+cC)-(sF (fC S) l 0+sF (fC S) m 0))]
    · rfl
    · rw [Nat.cast_sub g₄,hC]
      push_cast at hc ⊢
      linear_combination hc
  have sa : FR.shr R.a 56 = FR.zsub (((a+cA)-(sF (fA S) l 0+sF (fA S) m 0)) >>> 56) S.lim := by
    rw [FR.shr_eq,FR.zsub_eq]
    refine (shr_off ?_).symm
    rw [Nat.cast_sub g₂,hA]
    push_cast at ha ⊢
    linear_combination -ha
  have sr : R.r = M-N := by omega
  rw [sa,sb,sc,sr]
  exact hk
noncomputable def colsT (C : CN) (D cA cB cC : ℕ) (V : List EN) (a' b' c' E : ℕ) (L : List CC) : List ℤ → List ℤ → Bool :=
  List.rec (motive := fun _ => List ℤ → List ℤ → Bool) (fun _ _ => true)
    (fun Z _ ih u ρ => List.rec (motive := fun _ => Bool) false (fun x u _ => List.rec (motive := fun _ => Bool) false (fun y ρ _ =>
      BW.both (colN C D cA cB cC V a' b' c' E x y Z) (ih u ρ)) ρ) u) L
end W10
end

/- Source module: W10ColU -/
@[expose] public section

/-! **Unrolled columns.** For six coefficients the test of a column is a closed function of the entries of the powers. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-- `bulkK` without signs. -/
noncomputable def bulkN (D h₃ K₁ K₂ K₃ H₁ a dv : ℕ) (u ρ : ℤ) : Bool :=
  iN ρ fun R => inl% (BW.pick (Nat.ble (K₁+(negN u*h₃+D*dv)) ((H₁+D*a)+(posN u+R)*h₃)) (Nat.ble ((K₂+D*(a+dv))+posN u*h₃) (K₃+(negN u+R)*h₃)) false)
theorem bulkN_ok {D h₃ h₄ al a dv : ℕ} {h₁ u ρ : ℤ} (h : bulkN D h₃ (Nat.add (Nat.add (posN h₁) (Nat.mul D al)) h₄) (Nat.add (negN h₁) h₄)
    (Nat.add (posN h₁) (Nat.mul D al)) (negN h₁) a dv u ρ = true) : bulkK h₁ D h₃ h₄ (FR.zsub a al) dv u ρ = true := by
  obtain ⟨R,rfl,h⟩ := iN_ok h
  obtain ⟨g₁,g₂⟩ := pick_true.mp h
  rw [Nat.ble_eq] at g₁ g₂
  simp only [FR.nadd,FR.nmul] at g₁ g₂
  have e₁ := pos_neg h₁
  have e₂ := pos_neg u
  unfold bulkK
  rw [FR.le_eq,FR.abs_eq,FR.sub_eq,FR.sub_eq,FR.mul_eq,FR.mul_eq,FR.mul_eq,FR.zsub_eq,decide_eq_true_eq]
  simp only [FR.nadd,FR.nmul,FR.iofn]
  generalize posN h₁ = p₁ at *
  generalize negN h₁ = n₁ at *
  generalize posN u = p₂ at *
  generalize negN u = n₂ at *
  subst e₁ e₂
  have k₁ : (p₁:ℤ)+D*al+h₄+(n₂*h₃+D*dv) ≤ n₁+D*a+(p₂+R)*h₃ := by exact_mod_cast g₁
  have k₂ : (n₁:ℤ)+h₄+D*(a+dv)+p₂*h₃ ≤ p₁+D*al+(n₂+R)*h₃ := by exact_mod_cast g₂
  clear g₁ g₂ h
  push_cast
  have k₃ : |(p₁:ℤ)-n₁-D*(a-al)-(p₂-n₂)*h₃| ≤ R*h₃-D*dv-h₄ := by
    rw [abs_le]
    constructor
    · linear_combination k₂
    · linear_combination k₁
  linear_combination k₃
abbrev VF : Type := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → Bool
noncomputable def mkF (C : CN) (D cA cB cC : ℕ) (Z : CC) (g : VF → Bool) : Bool :=
  CN.rec (motive := fun _ => Bool) (fun al _ _ _ k one low top off _ _ _ _ _ => CC.rec (motive := fun _ => Bool) (fun l la lb lc r₁ r₂ h₁ h₃ h₄ =>
  List.rec (motive := fun _ => Bool) false (fun e lp1 _ => EN.rec (motive := fun _ => Bool) (fun Ap0 Xp0 Yp0 np0 wp0 hp0 mp0 => List.rec (motive := fun _ => Bool) false (fun e lp2 _ => EN.rec (motive := fun _ => Bool) (fun Ap1 Xp1 Yp1 np1 wp1 hp1 mp1 => List.rec (motive := fun _ => Bool) false (fun e lp3 _ => EN.rec (motive := fun _ => Bool) (fun Ap2 Xp2 Yp2 np2 wp2 hp2 mp2 => List.rec (motive := fun _ => Bool) false (fun e lp4 _ => EN.rec (motive := fun _ => Bool) (fun Ap3 Xp3 Yp3 np3 wp3 hp3 mp3 => List.rec (motive := fun _ => Bool) false (fun e lp5 _ => EN.rec (motive := fun _ => Bool) (fun Ap4 Xp4 Yp4 np4 wp4 hp4 mp4 => List.rec (motive := fun _ => Bool) false (fun e lp6 _ => EN.rec (motive := fun _ => Bool) (fun Ap5 Xp5 Yp5 np5 wp5 hp5 mp5 => List.rec (motive := fun _ => Bool) (BW.force (Nat.add (Nat.add (posN h₁) (Nat.mul D al)) h₄) fun K₁ => BW.force (Nat.add (negN h₁) h₄) fun K₂ => BW.force (Nat.add (posN h₁) (Nat.mul D al)) fun K₃ => BW.force (negN h₁) fun H₁ => g (fun Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 a' b' c' E u ρ => inl% (
    let N := ((((((np0*nv0+((np0*hv0+nv0*hp0)+wp0*wv0))+(np1*nv1+((np1*hv1+nv1*hp1)+wp1*wv1)))+(np2*nv2+((np2*hv2+nv2*hp2)+wp2*wv2)))+(np3*nv3+((np3*hv3+nv3*hp3)+wp3*wv3)))+(np4*nv4+((np4*hv4+nv4*hp4)+wp4*wv4)))+(np5*nv5+((np5*hv5+nv5*hp5)+wp5*wv5)))
    let a := (((((Ap0*Av0+Ap1*Av1)+Ap2*Av2)+Ap3*Av3)+Ap4*Av4)+Ap5*Av5)
    let u' := (((((((Ap0*Xv0+Av0*Xp0)+(Ap1*Xv1+Av1*Xp1))+(Ap2*Xv2+Av2*Xp2))+(Ap3*Xv3+Av3*Xp3))+(Ap4*Xv4+Av4*Xp4))+(Ap5*Xv5+Av5*Xp5))+cB)-(lb+b')
    let v := ((((((((Ap0*Yv0+Av0*Yp0)+Xp0*Xv0)+((Ap1*Yv1+Av1*Yp1)+Xp1*Xv1))+((Ap2*Yv2+Av2*Yp2)+Xp2*Xv2))+((Ap3*Yv3+Av3*Yp3)+Xp3*Xv3))+((Ap4*Yv4+Av4*Yp4)+Xp4*Xv4))+((Ap5*Yv5+Av5*Yp5)+Xp5*Xv5))+cC)-(lc+c')
    let p := u' &&& (((u' >>> k) &&& one)*low)
    let q := v &&& (((v >>> k) &&& one)*low)
    BW.pick (Nat.ble al N) false (BW.pick (Nat.ble (la+a') (a+cA)) (BW.pick (Nat.ble (lb+b') (((((((Ap0*Xv0+Av0*Xp0)+(Ap1*Xv1+Av1*Xp1))+(Ap2*Xv2+Av2*Xp2))+(Ap3*Xv3+Av3*Xp3))+(Ap4*Xv4+Av4*Xp4))+(Ap5*Xv5+Av5*Xp5))+cB)) (BW.pick (Nat.ble (lc+c') ((((((((Ap0*Yv0+Av0*Yp0)+Xp0*Xv0)+((Ap1*Yv1+Av1*Yp1)+Xp1*Xv1))+((Ap2*Yv2+Av2*Yp2)+Xp2*Xv2))+((Ap3*Yv3+Av3*Yp3)+Xp3*Xv3))+((Ap4*Yv4+Av4*Yp4)+Xp4*Xv4))+((Ap5*Yv5+Av5*Yp5)+Xp5*Xv5))+cC)) (bulkN D h₃ K₁ K₂ K₃ H₁ (((a+cA)-(la+a')) >>> 56)
      ((((p%top+((p+off)-u')%top)+(q%top+((q+off)-v)%top))+(((((((mp0*mv0+mp1*mv1)+mp2*mv2)+mp3*mv3)+mp4*mv4)+mp5*mv5)-N)+(r₁*E+r₂))) >>> 56+2) u ρ) false) false) false)))) (fun _ _ _ => false) lp6) e) lp5) e) lp4) e) lp3) e) lp2) e) lp1) e) l) Z) C
/-- The columns at the entries `V`. -/
noncomputable def runF (L : List VF) (V : List EN) (a' b' c' E : ℕ) (u ρ : List ℤ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e lv1 _ => EN.rec (motive := fun _ => Bool) (fun Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 => List.rec (motive := fun _ => Bool) false (fun e lv2 _ => EN.rec (motive := fun _ => Bool) (fun Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 => List.rec (motive := fun _ => Bool) false (fun e lv3 _ => EN.rec (motive := fun _ => Bool) (fun Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 => List.rec (motive := fun _ => Bool) false (fun e lv4 _ => EN.rec (motive := fun _ => Bool) (fun Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 => List.rec (motive := fun _ => Bool) false (fun e lv5 _ => EN.rec (motive := fun _ => Bool) (fun Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 => List.rec (motive := fun _ => Bool) false (fun e lv6 _ => EN.rec (motive := fun _ => Bool) (fun Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 => List.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => List ℤ → List ℤ → Bool) (fun _ _ => true) (fun F _ ih u ρ => List.rec (motive := fun _ => Bool) false (fun x u _ => List.rec (motive := fun _ => Bool) false (fun y ρ _ => BW.both (F Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 a' b' c' E x y) (ih u ρ)) ρ) u) L u ρ) (fun _ _ _ => false) lv6) e) lv5) e) lv4) e) lv3) e) lv2) e) lv1) e) V
/-- What the function of a column says. -/
def FOK (C : CN) (D cA cB cC : ℕ) (F : VF) (Z : CC) : Prop :=
  ∀ (Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 a' b' c' E : ℕ) (u ρ : ℤ), F Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 a' b' c' E u ρ = true →
    colN C D cA cB cC [⟨Av0,Xv0,Yv0,nv0,wv0,hv0,mv0⟩,⟨Av1,Xv1,Yv1,nv1,wv1,hv1,mv1⟩,⟨Av2,Xv2,Yv2,nv2,wv2,hv2,mv2⟩,⟨Av3,Xv3,Yv3,nv3,wv3,hv3,mv3⟩,⟨Av4,Xv4,Yv4,nv4,wv4,hv4,mv4⟩,⟨Av5,Xv5,Yv5,nv5,wv5,hv5,mv5⟩] a' b' c' E u ρ Z = true
theorem mkF_ok {C : CN} {D cA cB cC : ℕ} {Z : CC} {g : VF → Bool} (h : mkF C D cA cB cC Z g = true) : ∃ F, g F = true ∧ FOK C D cA cB cC F Z := by
  obtain ⟨l,la,lb,lc,r₁,r₂,h₁,h₃,h₄⟩ := Z
  obtain ⟨al,ca,cb,cc,k,one,low,top,off,pad,mask,oq,dif,s⟩ := C
  match l,h with
  | [⟨Ap0,Xp0,Yp0,np0,wp0,hp0,mp0⟩,⟨Ap1,Xp1,Yp1,np1,wp1,hp1,mp1⟩,⟨Ap2,Xp2,Yp2,np2,wp2,hp2,mp2⟩,⟨Ap3,Xp3,Yp3,np3,wp3,hp3,mp3⟩,⟨Ap4,Xp4,Yp4,np4,wp4,hp4,mp4⟩,⟨Ap5,Xp5,Yp5,np5,wp5,hp5,mp5⟩],h =>
    refine ⟨_,h,?_⟩
    intro Av0 Xv0 Yv0 nv0 wv0 hv0 mv0 Av1 Xv1 Yv1 nv1 wv1 hv1 mv1 Av2 Xv2 Yv2 nv2 wv2 hv2 mv2 Av3 Xv3 Yv3 nv3 wv3 hv3 mv3 Av4 Xv4 Yv4 nv4 wv4 hv4 mv4 Av5 Xv5 Yv5 nv5 wv5 hv5 mv5 a' b' c' E u ρ h
    unfold colN
    simp only [dotN]
    simp only [show ∀ x : ℕ, Nat.add 0 x = x from Nat.zero_add]
    obtain ⟨g₁,h⟩ := pick_false.mp h
    obtain ⟨g₂,h⟩ := pick_true.mp h
    obtain ⟨g₃,h⟩ := pick_true.mp h
    obtain ⟨g₄,h⟩ := pick_true.mp h
    exact pick_false.mpr ⟨g₁,pick_true.mpr ⟨g₂,pick_true.mpr ⟨g₃,pick_true.mpr ⟨g₄,bulkN_ok h⟩⟩⟩⟩
theorem runF_ok {C : CN} {D cA cB cC : ℕ} {V : List EN} {a' b' c' E : ℕ} : ∀ {L : List VF} {Z : List CC} {u ρ : List ℤ}, List.Forall₂ (FOK C D cA cB cC) L Z →
    runF L V a' b' c' E u ρ = true → colsT C D cA cB cC V a' b' c' E Z u ρ = true := by
  match V with
  | [⟨Av0,Xv0,Yv0,nv0,wv0,hv0,mv0⟩,⟨Av1,Xv1,Yv1,nv1,wv1,hv1,mv1⟩,⟨Av2,Xv2,Yv2,nv2,wv2,hv2,mv2⟩,⟨Av3,Xv3,Yv3,nv3,wv3,hv3,mv3⟩,⟨Av4,Xv4,Yv4,nv4,wv4,hv4,mv4⟩,⟨Av5,Xv5,Yv5,nv5,wv5,hv5,mv5⟩] =>
    intro L
    induction L with
    | nil => intro Z u ρ h₁ h; cases h₁; rfl
    | cons F L ih =>
      intro Z u ρ h₁ h
      cases h₁ with
      | cons h₂ h₃ =>
        cases u with
        | nil => exact absurd h Bool.noConfusion
        | cons x u =>
          cases ρ with
          | nil => exact absurd h Bool.noConfusion
          | cons y ρ =>
            obtain ⟨h₄,h₅⟩ := BW.both_iff.mp h
            exact BW.both_iff.mpr ⟨h₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₄,ih h₃ h₅⟩
  | [] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | [_] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | [_,_] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | [_,_,_] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | [_,_,_,_] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | [_,_,_,_,_] => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
  | _::_::_::_::_::_::_::_ => intro L Z u ρ _ h; exact absurd h Bool.noConfusion
end W10
end

/- Source module: W10Cell -/
@[expose] public section

/-! **The joint test of a cell.** `cellJ T P … = true` gives the tests `cellF`, `sideF`, `cellN` of the cell. -/
namespace W10
open W19 W19.Cube W19.Table Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option linter.unusedVariables false

/-! ### Columns of a cell -/
noncomputable def csN (C : CN) (D N cA cB cC : ℕ) (Cs : List Col) : (List VF → Bool) → Bool :=
  List.rec (motive := fun _ => (List VF → Bool) → Bool) (fun g => g [])
    (fun Z _ ih g => Col.rec (motive := fun _ => Bool) (fun _ P r₁ r₂ h₁ h₃ h₄ => cvL C P fun l => BW.pick (Nat.beq (List.length l) N)
      (enL C l 0 0 0 fun l a b c => mkF C D cA cB cC ⟨l,a,b,c,r₁,r₂,h₁,h₃,h₄⟩ fun F => ih fun t => g (F::t)) false) Z) Cs
def CsOK (S : Shape) (N : ℕ) : List CC → List Col → Prop :=
  List.Forall₂ fun Z C => ∃ l, l.map (toQ S) = C.P ∧ l.length = N ∧ Z = ccOf S l C
def VsOK (S : Shape) (D N cA cB cC : ℕ) (L : List VF) (Cs : List Col) : Prop :=
  ∃ M : List CC, List.Forall₂ (FOK (cn S) D cA cB cC) L M ∧ CsOK S N M Cs
theorem csN_ok {S : Shape} {D N cA cB cC : ℕ} : ∀ {Cs : List Col} {g : List VF → Bool}, csN (cn S) D N cA cB cC Cs g = true →
    ∃ L, g L = true ∧ VsOK S D N cA cB cC L Cs
  | [],_,h => ⟨[],h,[],List.Forall₂.nil,List.Forall₂.nil⟩
  | ⟨c,P,r₁,r₂,h₁,h₃,h₄⟩::Cs,g,h => by
    obtain ⟨l,h₅,h₆⟩ := cvL_ok (l:=P) h
    obtain ⟨h₇,h₈⟩ := pick_true.mp h₅
    rw [enL_eq] at h₈
    obtain ⟨F,h₈,hF⟩ := mkF_ok h₈
    obtain ⟨L,h₉,M,hM,h₁₀⟩ := csN_ok (Cs:=Cs) h₈
    exact ⟨_,h₉,_,List.Forall₂.cons hF hM,List.Forall₂.cons ⟨l,h₆,Nat.eq_of_beq_eq_true h₇,rfl⟩ h₁₀⟩
theorem colsT_ok {S : Shape} {D e E cA cB cC : ℕ} {m : List QN}
    (hA : cA = e*(S.lim*S.lim)+S.lim*2^56) (hB : cB = e*(2*(S.lim*oQ S))+S.F.off) (hC : cC = e*(2*(S.lim*oQ S)+oQ S*oQ S)+S.F.off) :
    ∀ {L : List CC} {Cs : List Col} {u ρ : List ℤ} {c₀ : ℕ} {u₀ ρ₀ : List ℤ}, CsOK S e L Cs → (∀ j < Cs.length, (Cs.getD j ⟨0,[],0,0,0,0,0⟩).c = c₀+j) →
    (∀ j, Rec.atD u j = Rec.atD u₀ (c₀+j)) → (∀ j, Rec.atD ρ j = Rec.atD ρ₀ (c₀+j)) →
    colsT (cn S) D cA cB cC (m.map (enOf S)) (sF (fA S) m 0) (sF (fB S) m 0) (sF (fC S) m 0) E L u ρ = true →
    ∀ Z ∈ Cs, colK D (pre S) e (m.map (toQ S)) E u₀ ρ₀ Z = true
  | [],[],_,_,_,_,_,_,_,_,_,_ => by simp
  | Z::L,C::Cs,[],_,_,_,_,_,_,_,_,h => absurd h Bool.noConfusion
  | Z::L,C::Cs,_::_,[],_,_,_,_,_,_,_,h => absurd h Bool.noConfusion
  | Z::L,C::Cs,x::u,y::ρ,c₀,u₀,ρ₀,h₁,h₂,h₃,h₄,h => by
    obtain ⟨h₅,h₆⟩ := BW.both_iff.mp h
    obtain ⟨⟨l,h₇,h₈,rfl⟩,h₉⟩ := List.forall₂_cons.mp h₁
    have e₀ : C.c = c₀ := h₂ 0 (Nat.succ_pos _)
    have e₁ : x = Rec.atD u₀ C.c := by rw [e₀]; exact h₃ 0
    have e₂ : y = Rec.atD ρ₀ C.c := by rw [e₀]; exact h₄ 0
    rw [e₁,e₂] at h₅
    have ih := colsT_ok hA hB hC (c₀:=c₀+1) (u₀:=u₀) (ρ₀:=ρ₀) h₉
      (fun j hj => by have := h₂ (j+1) (Nat.succ_lt_succ hj); rw [List.getD_cons_succ] at this; omega)
      (fun j => by have := h₃ (j+1); rw [show c₀+1+j = c₀+(j+1) by omega,←this]; rfl)
      (fun j => by have := h₄ (j+1); rw [show c₀+1+j = c₀+(j+1) by omega,←this]; rfl) h₆
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hW
    · exact colN_ok h₇ h₈ hA hB hC h₅
    · exact ih W hW

/-! ### One site -/
noncomputable def powsN (C : CN) (y : QN) (n : ℕ) : QN → (List QN → Bool) → Bool :=
  Nat.rec (motive := fun _ => QN → (List QN → Bool) → Bool) (fun _ g => g [])
    (fun n ih z g => Nat.rec (motive := fun _ => Bool) (g [z]) (fun _ _ => mulN C z y fun t => ih t fun l => g (z::l)) n) n
theorem powsN_ok {S : Shape} (hS : S.Fits) (y : QN) : ∀ (n : ℕ) (z : QN) (g : List QN → Bool), powsN (cn S) y n z g = true →
    ∃ m, g m = true ∧ m.map (toQ S) = S.pows (toQ S y) n (toQ S z)
  | 0,_,g,h => ⟨[],h,rfl⟩
  | 1,z,g,h => ⟨[z],h,by rw [Shape.pows,Q.force_eq,Shape.pows]; rfl⟩
  | n+2,z,g,h => by
    obtain ⟨t,h₁,h₂⟩ := mulN_ok hS (P:=z) (R:=y) h
    obtain ⟨m,h₃,h₄⟩ := powsN_ok hS y (n+1) t (fun l => g (z::l)) h₁
    exact ⟨_,h₃,by rw [Shape.pows,Q.force_eq,List.map_cons,h₄,h₂]⟩
theorem cols_c {H n j : ℕ} {LI : ℕ → ℤ} {lam : ℕ → ℕ} {acc : ℕ → List Q × ℕ × ℕ} (hj : j < n) :
    (((List.range' 0 n).map (mkCol H LI lam acc)).getD j ⟨0,[],0,0,0,0,0⟩).c = j := by
  simp [List.getD,List.getElem?_map,List.getElem?_range' hj,mkCol]
/-- All columns at the site with signal `B`. -/
noncomputable def oneT (C : CN) (D : SN) (N : ℕ) (L : List VF) (B : QN) (z : Rec.Site) : Bool :=
  gsqN C D B fun E => fourN C B fun y =>
  powsN C y N E fun V => enL C V 0 0 0 fun V a b c => BW.force (magN C E) fun e =>
  Rec.Site.rec (motive := fun _ => Bool) (fun _ _ u ρ => runF L V a b c e u ρ) z
theorem oneT_ok {P : Panel} (hS : P.S.Fits) {N n cA cB cC : ℕ} {LI : ℕ → ℤ} {lam : ℕ → ℕ} {acc : ℕ → List Q × ℕ × ℕ} {L : List VF} {B : QN} {z : Rec.Site}
    (hA : cA = N*(P.S.lim*P.S.lim)+P.S.lim*2^56) (hB : cB = N*(2*(P.S.lim*oQ P.S))+P.S.F.off) (hC : cC = N*(2*(P.S.lim*oQ P.S)+oQ P.S*oQ P.S)+P.S.F.off)
    (hL : VsOK P.S 332306998946228968225951765070086144000000000000000000000 N cA cB cC L ((List.range' 0 n).map (mkCol P.H LI lam acc)))
    (h : oneT (cn P.S) (sn P.S) N L B z = true) :
    siteN P N n LI lam acc (toQ P.S B) z = true := by
  obtain ⟨E,h₃,hE⟩ := gsqN_ok hS h
  obtain ⟨y',h₅,h₆⟩ := fourN_ok h₃
  obtain ⟨V,h₇,h₈⟩ := powsN_ok hS y' N E _ h₅
  rw [enL_eq] at h₇
  obtain ⟨zm,zd,u,ρ⟩ := z
  obtain ⟨M,hM,hL⟩ := hL
  have k := colsT_ok (m:=V) hA hB hC (c₀:=0) (u₀:=u) (ρ₀:=ρ) hL
    (fun j hj => by rw [List.length_map,List.length_range'] at hj; rw [cols_c hj,Nat.zero_add]) (fun j => by rw [Nat.zero_add]) (fun j => by rw [Nat.zero_add]) (runF_ok hM h₇)
  unfold siteN
  rw [List.all_eq_true]
  intro c hc
  have hm : mkCol P.H LI lam acc c ∈ (List.range' 0 n).map (mkCol P.H LI lam acc) :=
    List.mem_map_of_mem (by simpa using List.mem_range.mp hc)
  have k₁ := k _ hm
  rw [h₈,h₆,magN_eq,hE] at k₁
  rw [←colK_eq Dk_lit P N _ _ LI lam acc ⟨zm,zd,u,ρ⟩ c]
  exact k₁

variable (T : Table)
noncomputable def siteL (C : CN) (D : SN) (N : ℕ) (L : List VF) (gi sh : QN) (co : List QN) (X : ℤ) (A : Q) (r₀ r₁ : ℕ) (U : QN)
    (ns : List Node) : List Rec.Site → ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List Rec.Site → ℕ → (ℕ → Bool) → Bool)
    (fun Z b g => List.rec (motive := fun _ => Bool) (g b) (fun _ _ _ => false) Z)
    (fun N' _ ih Z b g => List.rec (motive := fun _ => Bool) false (fun z Z _ =>
      BW.force (travK T r₀ r₁ N') fun t => (FR.qadd (axQ X (Int.ofNat t)) A).fc fun m => cvN C m fun m =>
      sigN C gi sh co (posN N'.u) (negN N'.u) m fun s => relN C U s fun B =>
      BW.both (oneT C D N L B z) (mxN b (magN C B) fun b => ih Z b g)) Z) ns
theorem siteL_ok {P : Panel} (hS : P.S.Fits) {N n cA cB cC : ℕ} {LI : ℕ → ℤ} {lam : ℕ → ℕ} {acc : ℕ → List Q × ℕ × ℕ} {L : List VF}
    (hA : cA = N*(P.S.lim*P.S.lim)+P.S.lim*2^56) (hB : cB = N*(2*(P.S.lim*oQ P.S))+P.S.F.off) (hC : cC = N*(2*(P.S.lim*oQ P.S)+oQ P.S*oQ P.S)+P.S.F.off)
    (hL : VsOK P.S 332306998946228968225951765070086144000000000000000000000 N cA cB cC L ((List.range' 0 n).map (mkCol P.H LI lam acc))) {G : Geo} {i : ℕ} {gi sh U : QN} {co : List QN}
    (h₁ : toQ P.S gi = G.ginv) (h₂ : toQ P.S sh = G.shift) (h₃ : co.map (toQ P.S) = G.coef) :
    ∀ (ns : List Node) (Z : List Rec.Site) (b : ℕ) (g : ℕ → Bool),
    siteL T (cn P.S) (sn P.S) N L gi sh co (axP T P.S (T.n+1)) (T.axis P.S T.n T.skew)
      (T.reach i) (T.reach (i+1)) U ns Z b g = true →
    g (maxN (fun N => (T.site P.S G i (toQ P.S U) N).mag) ns b) = true ∧
      pairsK (fun N' z => siteN P N n LI lam acc (T.site P.S G i (toQ P.S U) N') z) ns Z = true ∧ ns.length = Z.length
  | [],[],b,g,h => ⟨h,rfl,rfl⟩
  | [],_::_,b,g,h => absurd h Bool.noConfusion
  | _::_,[],b,g,h => absurd h Bool.noConfusion
  | N'::ns,z::Z,b,g,h => by
    replace h : BW.force (travK T (T.reach i) (T.reach (i+1)) N') (fun t => (FR.qadd (axQ (axP T P.S (T.n+1)) (Int.ofNat t)) (T.axis P.S T.n T.skew)).fc
      fun m => cvN (cn P.S) m fun m => sigN (cn P.S) gi sh co (posN N'.u) (negN N'.u) m fun s => relN (cn P.S) U s fun B =>
      BW.both (oneT (cn P.S) (sn P.S) N L B z) (mxN b (magN (cn P.S) B) fun b =>
        siteL T (cn P.S) (sn P.S) N L gi sh co (axP T P.S (T.n+1)) (T.axis P.S T.n T.skew)
          (T.reach i) (T.reach (i+1)) U ns Z b g)) = true := h
    rw [BW.force_eq,Q.fc_eq] at h
    obtain ⟨m,h₄,h₅⟩ := cvN_ok h
    obtain ⟨s,h₆,h₇⟩ := sigN_ok hS h₁ h₂ h₃ (pos_neg N'.u).symm h₄
    obtain ⟨B,h₈,h₉⟩ := relN_ok hS h₆
    have e : toQ P.S B = T.site P.S G i (toQ P.S U) N' := by
      rw [h₉,h₇,h₅,travK_eq,axQ_eq,FR.qadd_eq,Table.site,Q.force_eq]
      rfl
    obtain ⟨h₁₀,h₁₁⟩ := BW.both_iff.mp h₈
    rw [mxN_eq,magN_eq,e] at h₁₁
    obtain ⟨a₁,a₂,a₃⟩ := siteL_ok hS hA hB hC hL h₁ h₂ h₃ ns Z _ g h₁₁
    have h₁₂ := oneT_ok hS hA hB hC hL h₁₀
    rw [e] at h₁₂
    refine ⟨a₁,?_,by simp [a₃]⟩
    show (siteN P N n LI lam acc (T.site P.S G i (toQ P.S U) N') z && pairsK _ ns Z) = true
    rw [h₁₂,a₂]
    rfl

/-! ### Nodes -/
noncomputable def nodeL (C : CN) (D : SN) (S : Shape) (G : Geo) (gi sh : QN) (co : List QN) (B : ℕ) (m d : ℕ → ℤ) (ns : List Node) :
    ℕ → (List ND → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List ND → Bool) → Bool) (fun _ g => g [])
    (fun N _ ih k g => (mixF S G N).fc fun v => (weightF S G N).fc fun w => cvN C (posF S G N v) fun p => logN C D p fun x => cvN C w fun w =>
      BW.both (massN C D B w x (m k) (d k))
      (cvN C v fun v => sigN C gi sh co (posN N.u) (negN N.u) v fun s =>
        BW.pick (Nat.ble (magN C s) 3314649325744685056) (ih (Nat.succ k) fun l => g (⟨w,x,s⟩::l)) false)) ns
theorem nodeL_ok {S : Shape} (hS : S.Fits) {G : Geo} {gi sh : QN} {co : List QN} {B : ℕ} {m d : ℕ → ℤ}
    (h₁ : toQ S gi = G.ginv) (h₂ : toQ S sh = G.shift) (h₃ : co.map (toQ S) = G.coef) :
    ∀ (ns : List Node) (k : ℕ) (g : List ND → Bool), nodeL (cn S) (sn S) S G gi sh co B m d ns k g = true →
    ∃ L, g L = true ∧ L.map (ND.val S) = G.nodes S ns ∧ ((G.nodes S ns).all fun n => Nat.ble n.2.2.mag (46*ONE)) = true ∧ G.massTest S B m d k ns = true
  | [],k,g,h => ⟨[],h,rfl,rfl,rfl⟩
  | N::ns,k,g,h => by
    replace h : ((mixF S G N).fc fun v => (weightF S G N).fc fun w => cvN (cn S) (posF S G N v) fun p => logN (cn S) (sn S) p fun x => cvN (cn S) w fun w =>
      BW.both (massN (cn S) (sn S) B w x (m k) (d k))
      (cvN (cn S) v fun v => sigN (cn S) gi sh co (posN N.u) (negN N.u) v fun s =>
        BW.pick (Nat.ble (magN (cn S) s) 3314649325744685056) (nodeL (cn S) (sn S) S G gi sh co B m d ns (Nat.succ k) fun l => g (⟨w,x,s⟩::l)) false)) = true := h
    rw [Q.fc_eq,Q.fc_eq,mixF_eq,weightF_eq,posF_eq] at h
    obtain ⟨p,h,hp⟩ := cvN_ok h
    obtain ⟨x,h,hx⟩ := logN_ok hS h
    obtain ⟨w,h,hw⟩ := cvN_ok h
    rw [hp] at hx
    obtain ⟨h₄,h₅⟩ := BW.both_iff.mp h
    obtain ⟨v,h₆,h₇⟩ := cvN_ok h₅
    obtain ⟨s,h₈,h₉⟩ := sigN_ok hS h₁ h₂ h₃ (pos_neg N.u).symm h₆
    obtain ⟨h₁₀,h₁₁⟩ := pick_true.mp h₈
    obtain ⟨L,a₁,a₂,a₃,a₄⟩ := nodeL_ok hS h₁ h₂ h₃ ns _ _ h₁₁
    rw [h₇] at h₉
    rw [magN_eq,h₉] at h₁₀
    refine ⟨_,a₁,?_,?_,?_⟩
    · rw [List.map_cons,a₂]
      simp only [Geo.nodes,List.map_cons,Q.force_eq,ND.val,h₉,hx,hw]
    · simp only [Geo.nodes,List.map_cons,Q.force_eq,List.all_cons,Bool.and_eq_true]
      refine ⟨h₁₀,?_⟩
      simpa only [Geo.nodes,Q.force_eq] using a₃
    · rw [Geo.massTest,a₄,Bool.and_true]
      have h₄ := massN_ok hS h₄
      rw [hx,hw] at h₄
      simp only [Geo.massAt,Geo.logN,Q.force_eq,seqZ_eq]
      exact h₄
noncomputable def valL {γ : Type} (C : CN) (L : List ND) : (List (Q × Q × Q) → γ) → γ :=
  List.rec (motive := fun _ => (List (Q × Q × Q) → γ) → γ) (fun g => g [])
    (fun n _ ih g => ND.rec (motive := fun _ => γ) (fun w x s => (bkQ C w).fc fun w => (bkQ C x).fc fun x => (bkQ C s).fc fun s => ih fun t => g ((w,x,s)::t)) n) L
theorem valL_eq {γ : Type} (S : Shape) : ∀ (L : List ND) (g : List (Q × Q × Q) → γ), valL (cn S) L g = g (L.map (ND.val S))
  | [],_ => rfl
  | ⟨w,x,s⟩::L,g => by
    show (bkQ (cn S) w).fc (fun w => (bkQ (cn S) x).fc fun x => (bkQ (cn S) s).fc fun s => valL (cn S) L fun t => g ((w,x,s)::t)) = _
    rw [Q.fc_eq,Q.fc_eq,Q.fc_eq,valL_eq S L,bkQ_eq,bkQ_eq,bkQ_eq]
    rfl

/-! ### The joint test -/
noncomputable def cellJ (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (B i : ℕ) (Z : List Rec.Site) (m d : ℕ → ℤ) : Bool :=
  preK P.S fun K => cnK P.S fun C => snK P.S fun D => geoF T K P.S i fun G =>
  Bool.and (FR.invOK P.S G.gap && ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    Nat.ble (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Nat.ble (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Table.boundOK (cellAt P i))
  (cvN C G.ginv fun gi => cvN C G.shift fun sh => cvL C G.coef fun co =>
  BW.both (BW.both (BW.both (BW.both (knotN C D P.S G gi sh co loNode (P.lo.getD i ⟨zeroQ,zeroQ,0⟩)) (knotN C D P.S G gi sh co hiNode (P.hi.getD i ⟨zeroQ,zeroQ,0⟩)))
    (cvN C G.d0 fun m => BW.pick (Nat.beq i 0) true (slpN C gi co (posN loNode.u) (negN loNode.u) m)))
    (cvN C G.d1 fun m => BW.pick (Nat.beq i T.m) true (slpN C gi co (posN hiNode.u) (negN hiNode.u) m))) ( cvN C (cellAt P i).U fun U =>
  nodeL C D P.S G gi sh co B m d T.nodes 0 fun L => valL C L fun Q => sZ (Table.midZ Q) fun um => sZ (Table.topZ Q) fun m₀ =>
  forceN (weightsF Q m₀) fun ws => (Table.centre um Q).fc fun U' => BW.both (Bool.and (eqN C U U') (Nat.beq (List.length L) 48))
  (sZ (axP T P.S (T.n+1)) fun X => (T.axis P.S T.n T.skew).fc fun A => BW.force (T.reach i) fun r₀ => BW.force (T.reach (i+1)) fun r₁ =>
  BW.force (Nat.succ P.MT) fun N => colsK P.H (LI i) lam (sacc i) n 0 fun Cs =>
  BW.force (N*(P.S.lim*P.S.lim)+P.S.lim*2^56) fun cA => BW.force (N*(2*(P.S.lim*oQ P.S))+P.S.F.off) fun cB =>
  BW.force (N*(2*(P.S.lim*oQ P.S)+oQ P.S*oQ P.S)+P.S.F.off) fun cC =>
  csN C 332306998946228968225951765070086144000000000000000000000 N cA cB cC Cs fun Cs =>
  siteL T C D N Cs gi sh co X A r₀ r₁ U T.nodes Z 0 fun bz =>
  (FR.down P.S 56 (tauF ws Q id zeroQ)).fc fun t => (⟨m₀,t.b,0,t.w,0,0⟩ : W19.Q).fc fun tau =>
  cvN C tau fun tau' => momL C D P.MS U tau' L 0 (List.replicate (Nat.add P.MS 5) ⟨0,0,0,0,0,0⟩) fun b l =>
  Bool.and (cmpL C 48 l (cellAt P i).mu) (tau.same (cellAt P i).tau && Nat.beq b (cellAt P i).b && Nat.beq bz (cellAt P i).bz &&
    Nat.beq ((cellAt P i).mu.getD 0 zeroQ).mag (cellAt P i).w0 && sameZ (maxZ (fun n => n.2.1.a+n.2.1.dev) Q (-(2^70))) (cellAt P i).lx))))
theorem sameL_refl : ∀ l : List Q, sameL l l = true
  | [] => rfl
  | q::l => by rw [sameL,same_refl,sameL_refl l]; rfl
theorem cell_refl (C : Cell) : C.same C = true := by
  simp only [Cell.same,same_refl,sameL_refl,Bool.and_eq_true,true_and,Nat.beq_eq]
  exact decide_eq_true rfl
theorem cellext {C : Cell} {U tau : Q} {mu : List Q} {b bz w : ℕ} {lx : ℤ} (h₁ : U = C.U) (h₂ : tau = C.tau) (h₃ : mu = C.mu) (h₄ : b = C.b)
    (h₅ : bz = C.bz) (h₆ : w = C.w0) (h₇ : lx = C.lx) : (⟨U,tau,mu,b,bz,w,lx⟩ : Cell) = C := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇; rfl
theorem forceN_eq' {δ : Type} : ∀ (l : List ℕ) (k : List ℕ → δ), forceN l k = k l
  | [],_ => rfl
  | n::l,k => by rw [forceN,seqN_eq,forceN_eq' l]
theorem pickslp {S : Shape} (hS : S.Fits) {G : Geo} {N : Node} {gi : QN} {co : List QN} {i j : ℕ} {q : Q}
    (h₁ : toQ S gi = G.ginv) (h₃ : co.map (toQ S) = G.coef)
    (h : cvN (cn S) q (fun m => BW.pick (Nat.beq i j) true (slpN (cn S) gi co (posN N.u) (negN N.u) m)) = true) :
    (Nat.beq i j || slopeTest (G.slope S N q)) = true := by
  obtain ⟨m,h,hm⟩ := cvN_ok h
  cases hb : Nat.beq i j with
  | true => rfl
  | false =>
    rw [hb] at h
    rw [←hm]
    exact slpN_ok hS h₁ h₃ (pos_neg N.u).symm h
variable {T}
/-- **The joint test gives the three tests.** -/
theorem cellJ_ok {P : Panel} (hS : P.S.Fits) {n : ℕ} {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {B i : ℕ} {Z : List Rec.Site} {m d : ℕ → ℤ}
    (h : cellJ T P n LI lam sacc B i Z m d = true) :
    cellF T P i = true ∧ sideF T P B i m d = true ∧ cellN T P n LI lam sacc i Z = true := by
  unfold cellJ at h
  rw [preK_eq,cnK_eq,snK_eq,geoF_eq T hS] at h
  obtain ⟨c₁,h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨gi,h,e₁⟩ := cvN_ok h
  obtain ⟨sh,h,e₂⟩ := cvN_ok h
  obtain ⟨co,h,e₃⟩ := cvL_ok h
  obtain ⟨c₂,h⟩ := BW.both_iff.mp h
  obtain ⟨c₂,c₅⟩ := BW.both_iff.mp c₂
  obtain ⟨c₂,c₄⟩ := BW.both_iff.mp c₂
  obtain ⟨c₂,c₃⟩ := BW.both_iff.mp c₂
  have c₂ := knotN_ok hS e₁ e₂ e₃ c₂
  have c₃ := knotN_ok hS e₁ e₂ e₃ c₃
  have c₄ := pickslp hS e₁ e₃ c₄
  have c₅ := pickslp hS e₁ e₃ c₅
  obtain ⟨U,h,e₄⟩ := cvN_ok h
  obtain ⟨L,h,eL,hall,hmass⟩ := nodeL_ok hS e₁ e₂ e₃ _ _ _ h
  rw [valL_eq,eL,sZ_eq,sZ_eq,forceN_eq',Q.fc_eq] at h
  obtain ⟨h₁,h⟩ := BW.both_iff.mp h
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h₁
  have e₅ := eqN_ok h₁
  have hlen : L.length = 48 := Nat.eq_of_beq_eq_true h₂
  rw [sZ_eq,Q.fc_eq,BW.force_eq,BW.force_eq,BW.force_eq,colsK_eq] at h
  rw [BW.force_eq,BW.force_eq,BW.force_eq] at h
  obtain ⟨Cs,h,hCs⟩ := csN_ok h
  obtain ⟨h,hp,hl⟩ := siteL_ok T hS rfl rfl rfl hCs e₁ e₂ e₃ _ _ _ _ h
  rw [Q.fc_eq,Q.fc_eq] at h
  obtain ⟨tau',h,ht⟩ := cvN_ok h
  obtain ⟨mu,h,hmu⟩ := momL_ok hS L 0 0 _ _ h
  obtain ⟨h₃,h⟩ := (Bool.and_eq_true _ _).mp h
  have h₄ := cmpL_ok hS h₃
  rw [Nat.zero_add,hlen] at hmu
  rw [hmu,eL,ht] at h₄
  have hz : (List.replicate (Nat.add P.MS 5) (⟨0,0,0,0,0,0⟩ : QN)).map (toA P.S 0) = List.replicate (P.MS+5) zeroQ := by
    rw [List.map_replicate]
    congr 1
    refine qext ?_ ?_ ?_ rfl rfl rfl <;> simp [toA,toO,zeroQ]
  rw [hz] at h₄
  rw [eL] at h
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h₅,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := h
  have h₅ := Q.same_eq h₅
  have h₉ := sameZ_eq h₉
  rw [e₅] at h₄ h₆ h₇
  rw [e₄] at hp
  have hc : T.cell P.S P.MS (T.geo P.S (T.chebs P.S) i) i ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes) = cellAt P i := by
    unfold Table.cell mkCell
    simp only [seqZ_eq,seqN_eq,forceN_eq',Q.force_eq,forceL_eq]
    simp only [FR.down_eq,tauF_eq,weightsF_eq] at h₄ h₅
    refine cellext (e₅.symm.trans e₄) h₅ h₄ h₆ h₇ ?_ h₉
    rw [←h₈,←h₄]
    rfl
  have hs : (T.geoK P.S (T.chebs P.S) i fun G => (cellAt P i).U.fc fun U =>
      sZ (axP T P.S (T.n+1)) fun X => (T.axis P.S T.n T.skew).fc fun A => sN (T.reach i) fun r₀ => sN (T.reach (i+1)) fun r₁ =>
      sN (Nat.succ P.MT) fun N => colsK P.H (LI i) lam (sacc i) n 0 fun Cs =>
      pairsK (fun N' z => geomK T (pre P.S) X A r₀ r₁ G U N' fun B =>
        siteK 332306998946228968225951765070086144000000000000000000000 (pre P.S) P.S N Cs B z) T.nodes Z) = true := by
    rw [Table.geoK_eq,Q.fc_eq,sZ_eq,Q.fc_eq,sN_eq,sN_eq,sN_eq,colsK_eq]
    rw [←hp]
    congr 1
    funext N' z
    rw [geomK_eq T hS,siteK_eq Dk_lit hS]
  refine ⟨?_,?_,?_⟩
  · unfold cellF
    rw [preK_eq,geoF_eq T hS,nodesK_eq hS,baseK_eq T hS,hc,cell_refl,hall]
    simp only [Bool.and_eq_true] at c₁ ⊢
    exact ⟨⟨⟨⟨⟨⟨c₁.1.1.1,c₂⟩,c₃⟩,c₁.1.1.2⟩,c₁.1.2⟩,c₁.2⟩,⟨trivial,trivial⟩⟩
  · unfold sideF
    rw [preK_eq,geoF_eq T hS,massK_eq hS,hmass,Bool.and_true]
    simp only [Bool.and_eq_true] at c₁ ⊢
    have c₆ := c₁.1.1.1.1
    rw [FR.invOK_eq] at c₆
    exact ⟨⟨⟨c₆,c₁.1.1.1.2⟩,c₄⟩,c₅⟩
  · unfold cellN
    rw [preK_eq,forceL_eq,hs,Bool.and_true]
    have hn : T.nodes.length = 48 := by
      have := congrArg List.length eL
      rw [List.length_map,hlen,Geo.nodes,List.length_map] at this
      exact this.symm
    rw [←hl,hn]
    rfl
end W10
end
