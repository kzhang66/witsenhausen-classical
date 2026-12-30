/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
import WitsBenchmark.V14Names
public import WitsBenchmark.W19Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential



/- Source module: W19Exp -/
@[expose] public section

/-! Exponentials, inverses and the logistic function on packed polynomials. The working
scale is `2^56`; scalar exponentials are enclosed at scale `2^60`. -/
namespace W19
open Finset
set_option autoImplicit false

theorem taylor_exp (n : ℕ) (x : ℝ) :
    |Real.exp x - ∑ m ∈ range n, x^m/m.factorial| ≤ |x|^n/n.factorial * Real.exp |x| := by
  have he : ∀ y : ℝ, Real.exp y = ∑' m : ℕ, y^m/m.factorial := fun y => by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have hs := Real.summable_pow_div_factorial x
  have ha := Real.summable_pow_div_factorial |x|
  have h₁ : Real.exp x - ∑ m ∈ range n, x^m/m.factorial =
      ∑' i : ℕ, x^(i+n)/(i+n).factorial := by
    rw [he x,←hs.sum_add_tsum_nat_add n,add_sub_cancel_left]
  have h₂ : ∀ i : ℕ, ‖x^(i+n)/(i+n).factorial‖ ≤ |x|^n/n.factorial * (|x|^i/i.factorial) := by
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (i+n).factorial),
      div_mul_div_comm,←pow_add,add_comm n i]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i n)
    rw [mul_comm (n.factorial:ℝ)]
    exact_mod_cast h
  have h₃ : Summable fun i : ℕ => |x|^n/n.factorial * (|x|^i/i.factorial) := ha.mul_left _
  rw [h₁,he |x|,←tsum_mul_left,←Real.norm_eq_abs]
  exact tsum_of_norm_bounded h₃.hasSum h₂

/-- An interval of natural numbers. -/
structure Iv where
  lo : ℕ
  hi : ℕ

def Iv.has (I : Iv) (h : ℕ) (x : ℝ) : Prop := (I.lo:ℝ) ≤ x*2^h ∧ x*2^h ≤ I.hi

def Iv.sq (I : Iv) : Iv := ⟨(I.lo*I.lo) >>> 80,(I.hi*I.hi) >>> 80 + 1⟩

theorem shift_le (r q : ℕ) : ((r >>> q:ℕ):ℝ) ≤ (r:ℝ)/2^q := by
  rw [Nat.shiftRight_eq_div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self r (2^q)

theorem Iv.has.sq {I : Iv} {x : ℝ} (h : I.has 80 x) (hx : 0 ≤ x) : I.sq.has 80 (x*x) := by
  obtain ⟨h₁,h₂⟩ := h
  have hp : (0:ℝ) < 2^80 := by positivity
  have he : x*x*2^80 = (x*2^80)*(x*2^80)/2^80 := by field_simp
  have h₀ : 0 ≤ x*2^80 := by positivity
  constructor
  · refine (shift_le _ _).trans ?_
    rw [he]
    refine div_le_div_of_nonneg_right ?_ hp.le
    push_cast
    exact mul_le_mul h₁ h₁ (Nat.cast_nonneg _) h₀
  · unfold Iv.sq
    push_cast
    refine le_trans ?_ (shift_nat _ _)
    rw [he]
    refine div_le_div_of_nonneg_right ?_ hp.le
    push_cast
    exact mul_le_mul h₂ h₂ h₀ (Nat.cast_nonneg _)

theorem Iv.has.drop {I : Iv} {x : ℝ} (h : I.has 80 x) :
    (Iv.mk (I.lo >>> 20) (I.hi >>> 20 + 1)).has 60 x := by
  obtain ⟨h₁,h₂⟩ := h
  have hp : (0:ℝ) < 2^20 := by positivity
  have he : x*2^60 = x*2^80/2^20 := by
    rw [eq_div_iff hp.ne',mul_assoc,←pow_add]
  constructor
  · refine (shift_le _ _).trans ?_
    rw [he]
    exact div_le_div_of_nonneg_right h₁ hp.le
  · push_cast
    refine le_trans ?_ (shift_nat _ _)
    rw [he]
    exact div_le_div_of_nonneg_right h₂ hp.le

def poly (a : ℤ) : ℤ :=
  ((((((((((((((((a+295147905179352825856)*a+81667768061025231231209905783624370749440)*a+21091061830899247366488252461977759158103914293399155963330560)*a+5057798457885971416101580625179487815030832930195179837243507269465645502672404480)*a+1119598964748304228788174577505832436390153602438463115895441329156094691465180550700035807488675676160)*a+227182511246923432462989998247804042732776557496078853780189552178463812761227757054867919801765251205137223401391427420160)*a+41907776429946383852536692385683410239948512117965109792486049308277627818327052103972193125633894157676221165765452780820564646862012389785600)*a+6957558238513124578755593733628980543117788544636491823738906146677787835663316879526865727805892459651427027799158243131348598862562814962091434848398749361766400)*a+1026754369630248382779371771227853507340210427723538288234093908534691835333770768488264914659668343337040322400912107201226139051347235576595384821853009917329735357060540141876019200)*a+132581925581925195451315908850303859015458561237685422802894876662094740931948922789222472528945486502818031601549120357074209590916960932779738533235239830537401336900742783842492756821546402065049190400)*a+14674229100056276368019850386751288047962077810863015450610208590947996971587655783045139865577695041114333393804301938652243395070886237014510130524657628242083199877208594425095035407914425016353666320013339336206870118400)*a+1353458743438596815148596492280110880429289000054075615479334422629885431393303864695026174766563935566219985687416717045361436422499501352512808646399945813455137122368346703375535233080426651444439108602951795230010368630189801230064156672000)*a+99867628218145249111500938900791462242284331028877603292226531019929090033619753502763775722913506425798545132967321686774570207657839811750347665993724009030506273990800409447919175218629670177364389615731099370746909551732215173856163885393880860825179127808000)*a+5526697736965498986266881868495694289528306857302201252959032282442301525343670118104779178089491137446604720308719040053217190329832133633814712130567120981246895607184117488553062341913614198420021746055438942455385611809360139822787853749826755229011233779096531276828910813184000)*a+203899157453104617481627048491632283796896919715682839482435721534704987529830619026566822768136578052831468415043204350664426848116545619184054913606682844652617638760369191949525279750462298158333463190937501035642101857564685667921886565266505194101891936515495401271629127131232118562893162610688000)*a+3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000)

/-- Enclosure of `exp (a/2^64)` at scale `2^80`. -/
def start (a : ℤ) : Iv :=
  let n := poly a / 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000
  ⟨(n-16).toNat,(n+17).toNat⟩

theorem poly_eq (a : ℤ) : (poly a:ℝ) =
    (3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000:ℝ) * ∑ m ∈ range 17, ((a:ℝ)/2^64)^m/m.factorial := by
  unfold poly
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  push_cast
  ring

theorem start_ok {a : ℤ} (ha : |(a:ℝ)| ≤ 2^62) : (start a).has 80 (Real.exp ((a:ℝ)/2^64)) := by
  set x := (a:ℝ)/2^64 with hx
  have hx' : |x| ≤ 1/4 := by
    rw [hx,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64),div_le_iff₀ (by positivity)]
    exact ha.trans (by norm_num)
  have h := Real.exp_bound (hx'.trans (by norm_num)) (n:=17) (by norm_num)
  have h₁ : |x|^17 * ((Nat.succ 17:ℝ)/((Nat.factorial 17:ℝ)*(17:ℕ))) * 2^80 ≤ 16 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx' 17)
      (by positivity : (0:ℝ) ≤ (Nat.succ 17:ℝ)/((Nat.factorial 17:ℝ)*(17:ℕ)))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h₂ : |Real.exp x*2^80 - (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000| ≤ 16 := by
    have he : Real.exp x*2^80 - (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 =
        (Real.exp x - ∑ m ∈ range 17, x^m/m.factorial)*2^80 := by
      rw [poly_eq]
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^80)]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h₁
  have h₃ : ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ) ≤ (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Int.ediv_mul_le (poly a) (by norm_num)
  have h₄ : (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 ≤ ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num)]
    have := (Int.lt_ediv_add_one_mul_self (poly a) (by norm_num : (0:ℤ) < 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000)).le
    exact_mod_cast this
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  constructor
  · unfold start
    dsimp only
    rcases le_total 0 (poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16) with h₀ | h₀
    · have : (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16).toNat:ℕ):ℝ) = ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)-16 := by
        have := Int.toNat_of_nonneg h₀
        have hh : (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16).toNat:ℤ):ℝ) = ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16:ℤ):ℝ) := by rw [this]
        rw [Int.cast_natCast,Int.cast_sub] at hh
        rw [hh]
        norm_num
      rw [this]
      linarith
    · rw [Int.toNat_of_nonpos h₀]
      simp only [Nat.cast_zero]
      positivity
  · unfold start
    dsimp only
    have h₇ := Int.self_le_toNat (poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000+17)
    have h₈ : ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)+17 ≤ (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000+17).toNat:ℕ):ℝ) := by exact_mod_cast h₇
    linarith

def expI (a : ℤ) : Iv :=
  let I := (start a).sq.sq.sq.sq.sq.sq.sq.sq
  ⟨I.lo >>> 20,I.hi >>> 20 + 1⟩

theorem expI_ok {a : ℤ} (ha : |(a:ℝ)| ≤ 2^62) : (expI a).has 60 (Real.exp ((a:ℝ)/2^56)) := by
  have hs : ∀ {I : Iv} {y : ℝ}, I.has 80 (Real.exp y) → I.sq.has 80 (Real.exp (y+y)) := by
    intro I y h
    rw [Real.exp_add]
    exact h.sq (Real.exp_pos _).le
  have h := (hs (hs (hs (hs (hs (hs (hs (hs (start_ok ha)))))))))
  have he : ∀ y : ℝ, y/2^64+y/2^64+(y/2^64+y/2^64)+(y/2^64+y/2^64+(y/2^64+y/2^64))+
      (y/2^64+y/2^64+(y/2^64+y/2^64)+(y/2^64+y/2^64+(y/2^64+y/2^64))) = y/2^60 := by
    intro y; ring
  have he' : ∀ y : ℝ, y/2^60+y/2^60+(y/2^60+y/2^60)+(y/2^60+y/2^60+(y/2^60+y/2^60))+
      (y/2^60+y/2^60+(y/2^60+y/2^60)+(y/2^60+y/2^60+(y/2^60+y/2^60))) = y/2^56 := by
    intro y; ring
  simp only [he,he'] at h
  exact h.drop

theorem exp_nat {x : ℝ} {n : ℕ} (h : x ≤ n) : Real.exp x ≤ 2^(2*n) := by
  have h₁ : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp x ≤ Real.exp ((n:ℝ)*1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1^n := Real.exp_nat_mul 1 n
    _ ≤ 4^n := pow_le_pow_left₀ (Real.exp_pos _).le h₁ n
    _ = 2^(2*n) := by rw [pow_mul]; norm_num

/-- Upper bound of `exp (a/2^56)` at scale `2^56` for small arguments. -/
theorem exp_small {x : ℝ} (h : x ≤ -56) : Real.exp x * 2^56 ≤ 1 := by
  have h₁ : Real.exp x ≤ Real.exp (-56) := Real.exp_le_exp.mpr h
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₃ : (2:ℝ)^56 ≤ Real.exp 56 := by
    have := pow_le_pow_left₀ (by norm_num) h₂ 56
    rwa [←Real.exp_nat_mul,show ((56:ℕ):ℝ)*1 = 56 by norm_num] at this
  have h₄ : Real.exp (-56)*Real.exp 56 = 1 := by rw [←Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp (-56) * 2^56 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ Real.exp (-56) * Real.exp 56 := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ = 1 := h₄

/-- `exp u - 1 - u - u^2/2` in units of `2^-56`, for `|u| ≤ d/2^56`. -/
def cube (d : ℕ) : ℕ := (d*d*d*(expI d).hi) / (6*2^172) + 1

theorem cube_ok {u : ℝ} {d : ℕ} (hd : d ≤ 2^62) (hu : |u*2^56| ≤ (d:ℝ)) :
    |(Real.exp u - (1+u+u*u/2))*2^56| ≤ (cube d:ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hv : |u| ≤ (d:ℝ)/2^56 := by
    rw [le_div_iff₀ hp]
    rwa [abs_mul,abs_of_pos hp] at hu
  have h := taylor_exp 3 u
  have hs : ∑ m ∈ range 3, u^m/(m.factorial:ℝ) = 1+u+u*u/2 := by
    norm_num [sum_range_succ,Nat.factorial]
    ring
  rw [hs] at h
  have hE : Real.exp |u| ≤ ((expI d).hi:ℝ)/2^60 := by
    have h₀ : |((d:ℤ):ℝ)| ≤ 2^62 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hd
    have h₁ := (expI_ok h₀).2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by positivity)) ?_
    simpa using h₁
  have h₁ : |u|^3/(Nat.factorial 3:ℝ)*Real.exp |u| ≤
      ((d:ℝ)/2^56)^3/6*(((expI d).hi:ℝ)/2^60) := by
    refine mul_le_mul ?_ hE (Real.exp_pos _).le (by positivity)
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv 3) (by norm_num)
  rw [abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (h.trans h₁) hp.le).trans ?_
  have h₂ : ((d:ℝ)/2^56)^3/6*(((expI d).hi:ℝ)/2^60)*2^56 =
      ((d*d*d*(expI d).hi:ℕ):ℝ)/((6*2^172:ℕ):ℝ) := by
    push_cast
    ring
  rw [h₂]
  unfold cube
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have h₃ := Nat.lt_div_mul_add (a:=d*d*d*(expI d).hi) (b:=6*2^172) (by positivity)
  have h₄ : ((d*d*d*(expI d).hi:ℕ):ℝ) <
      ((d*d*d*(expI d).hi/(6*2^172):ℕ):ℝ)*((6*2^172:ℕ):ℝ)+((6*2^172:ℕ):ℝ) := by exact_mod_cast h₃
  push_cast at h₄ ⊢
  linarith

variable {S : Shape} {M : Marks S.L} {x y : ℝ} {P R : Q}

/-- Drop the constant term. -/
def Q.vary (P : Q) : Q := ⟨0,P.b,P.c,P.w,P.z,P.r⟩

theorem Mem.vary {e : ℕ} (h : Mem S M e x P) : Mem S M e (x-P.a/2^e) P.vary := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (x-(P.a:ℝ)/2^e)*2^e - (((0:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g) =
      x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g) := by
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^e ≠ 0)]
    push_cast
    ring
  change |(x-(P.a:ℝ)/2^e)*2^e - (((0:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g)| ≤ _
  rw [he]
  exact h₅

def one : Q := ⟨2^56,0,0,0,0,0⟩
theorem one_ok (S : Shape) (M : Marks S.L) : Mem S M 56 1 one :=
  Mem.const S M 56 (by norm_num)

/-- The part of the exponential without the constant term. -/
def Shape.jet (S : Shape) (P : Q) : Q :=
  let u := P.vary
  ((one.add u).add (S.scale 1 1 (S.mul u u))).pad (cube P.dev)

theorem Mem.jet (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) (hd : P.dev ≤ 2^62) :
    Mem S M 56 (Real.exp (x-P.a/2^56)) (S.jet P) := by
  have hv := h.vary
  have hm : Mem S M 56 ((x-P.a/2^56)*(x-P.a/2^56)) (S.mul P.vary P.vary) := by
    have := Mem.mul hS (hs ▸ hv) (hs ▸ hv)
    rwa [hs] at this
  have hq : 1 ≤ S.F.k := by
    have := hS.room
    omega
  have h₁ := ((one_ok S M).add hv).add (hm.scale hS hq 1)
  refine h₁.weaken ?_
  have h₂ : |(x-P.a/2^56)*2^56| ≤ (P.dev:ℝ) := by
    have := h.dev
    rwa [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^56 ≠ 0)]
  have h₃ := cube_ok hd h₂
  refine le_of_eq_of_le (congrArg abs ?_) h₃
  push_cast
  ring

/-- The exponential. Very small values become a pure remainder. -/
def Shape.gexpAt (S : Shape) (P : Q) : Q :=
  bif decide (P.a+P.dev ≤ -4035225266123964416) then ⟨0,0,0,0,0,1⟩
  else bif decide (P.a ≤ 4611686018427387904) && (decide (-4611686018427387904 ≤ P.a) &&
      Nat.ble P.dev 4611686018427387904) then
    let H := S.jet P
    let I := expI P.a
    (S.scale I.hi 60 H).pad ((H.mag*(I.hi-I.lo)) >>> 60 + 1)
  else ⟨0,0,0,0,0,2^(2*((P.a+P.dev)/2^56+1).toNat+56)⟩

theorem Mem.gexpAt (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (Real.exp x) (S.gexpAt P) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hd := (abs_le.mp h.dev).2
  have hx : x*2^56 ≤ ((P.a+P.dev:ℤ):ℝ) := by push_cast; linarith
  unfold Shape.gexpAt
  cases h₁ : decide (P.a+P.dev ≤ -4035225266123964416)
  · cases h₂ : (decide (P.a ≤ 4611686018427387904) && (decide (-4611686018427387904 ≤ P.a) &&
        Nat.ble P.dev 4611686018427387904))
    · refine Mem.bound S M 56 ?_
      rw [abs_of_pos (by positivity)]
      have h₃ : x ≤ ((((P.a+P.dev)/2^56+1).toNat:ℕ):ℝ) := by
        have h₄ := Int.self_le_toNat ((P.a+P.dev)/2^56+1)
        have h₅ : (((P.a+P.dev)/2^56+1:ℤ):ℝ) ≤ ((((P.a+P.dev)/2^56+1).toNat:ℕ):ℝ) := by
          exact_mod_cast h₄
        have h₆ := (Int.lt_ediv_add_one_mul_self (P.a+P.dev) (by norm_num : (0:ℤ) < 2^56)).le
        have h₇ : ((P.a+P.dev:ℤ):ℝ) ≤ (((P.a+P.dev)/2^56+1:ℤ):ℝ)*2^56 := by exact_mod_cast h₆
        exact (le_of_mul_le_mul_right (hx.trans h₇) hp).trans h₅
      have h₄ := mul_le_mul_of_nonneg_right (exp_nat h₃) hp.le
      refine h₄.trans (le_of_eq ?_)
      push_cast
      rw [pow_add]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h₂
    obtain ⟨h₃,h₄,h₅⟩ := h₂
    have hd' : P.dev ≤ 2^62 := by simpa using Nat.le_of_ble_eq_true h₅
    have ha : |(P.a:ℝ)| ≤ 2^62 := by
      rw [abs_le]
      constructor
      · have : ((-4611686018427387904:ℤ):ℝ) ≤ P.a := by exact_mod_cast h₄
        push_cast at this
        linarith
      · have : (P.a:ℝ) ≤ ((4611686018427387904:ℤ):ℝ) := by exact_mod_cast h₃
        push_cast at this
        linarith
    obtain ⟨e₁,e₂⟩ := expI_ok ha
    have hH := h.jet hS hs hd'
    have hq : 60 ≤ S.F.k := by
      have := hS.wide
      omega
    refine (hH.scale hS hq ((expI P.a).hi:ℤ)).weaken ?_
    have hm := hH.mag
    set H := S.jet P with hHdef
    set I := expI P.a with hI
    set v := Real.exp (x-P.a/2^56) with hv
    have h₆ : Real.exp x = v*Real.exp ((P.a:ℝ)/2^56) := by
      rw [hv,←Real.exp_add]
      congr 1
      ring
    have h₇ : (I.lo:ℝ) ≤ I.hi := e₁.trans e₂
    have h₈ : I.lo ≤ I.hi := by exact_mod_cast h₇
    have h₉ : Real.exp x*2^56 - v*(((I.hi:ℤ):ℝ)/2^60)*2^56 =
        (v*2^56)*((Real.exp ((P.a:ℝ)/2^56)*2^60-I.hi)/2^60) := by
      rw [h₆]
      push_cast
      field_simp
    rw [h₉,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^60)]
    have h₁₀ : |Real.exp ((P.a:ℝ)/2^56)*2^60-I.hi| ≤ ((I.hi-I.lo:ℕ):ℝ) := by
      rw [Nat.cast_sub h₈,abs_le]
      constructor <;> linarith
    calc
      _ ≤ (H.mag:ℝ)*(((I.hi-I.lo:ℕ):ℝ)/2^60) :=
        mul_le_mul hm (div_le_div_of_nonneg_right h₁₀ (by positivity)) (by positivity)
          (Nat.cast_nonneg _)
      _ = ((H.mag*(I.hi-I.lo):ℕ):ℝ)/2^60 := by push_cast; ring
      _ ≤ _ := by
        refine (shift_nat _ _).trans ?_
        push_cast
        exact le_rfl
  · refine Mem.bound S M 56 ?_
    rw [abs_of_pos (by positivity)]
    have h₂ : P.a+P.dev ≤ -4035225266123964416 := by simpa using h₁
    have h₃ : ((P.a+P.dev:ℤ):ℝ) ≤ -4035225266123964416 := by exact_mod_cast h₂
    have h₄ : x ≤ -56 := by
      refine le_of_mul_le_mul_right (hx.trans (h₃.trans (le_of_eq ?_))) hp
      norm_num
    exact_mod_cast exp_small h₄

/-- The exponential after a recount of the norms. -/
def Shape.gexp (S : Shape) (P : Q) : Q := S.gexpAt (S.tidy P)
theorem Mem.gexp (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (Real.exp x) (S.gexp P) := (h.tidy hS).gexpAt hS hs

/-- One over a positive value. -/
def Shape.first (P : Q) : ℕ := 2^112 / P.a.toNat
def Shape.delta (S : Shape) (P : Q) : Q := (S.scale (Shape.first P) 56 P).sub one
def Shape.invOK (S : Shape) (P : Q) : Bool :=
  Nat.blt 0 (Shape.first P) && Nat.blt (S.delta P).mag (2^56)
def Shape.inv (S : Shape) (P : Q) : Q :=
  let D := S.delta P
  let m := D.mag
  S.scale (Shape.first P) 56 (((one.sub D).add (S.mul D D)).pad (m*m*m/(2^56*(2^56-m))+1))

theorem Mem.inv (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 y P) (hk : S.invOK P = true) :
    y ≠ 0 ∧ Mem S M 56 (1/y) (S.inv P) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hq : 56 ≤ S.F.k := hs ▸ hS.room
  unfold Shape.invOK at hk
  rw [Bool.and_eq_true] at hk
  have h₁ : 0 < Shape.first P := Nat.blt_eq.mp hk.1
  have h₂ : (S.delta P).mag < 2^56 := Nat.blt_eq.mp hk.2
  set v : ℝ := ((Shape.first P:ℤ):ℝ)/2^56 with hv
  have hv₀ : 0 < v := by
    rw [hv]
    have : (0:ℝ) < ((Shape.first P:ℤ):ℝ) := by exact_mod_cast h₁
    positivity
  have hD : Mem S M 56 (y*v-1) (S.delta P) :=
    (h.scale hS hq (Shape.first P:ℤ)).sub (one_ok S M)
  set δ := y*v-1 with hδ
  set m := (S.delta P).mag with hm
  have hδm : |δ| ≤ (m:ℝ)/2^56 := by
    have := hD.mag
    rw [abs_mul,abs_of_pos hp] at this
    rwa [le_div_iff₀ hp]
  have hm₁ : (m:ℝ) < 2^56 := by exact_mod_cast h₂
  have hm₂ : (m:ℝ)/2^56 < 1 := by rwa [div_lt_one hp]
  have hδ₁ := abs_lt.mp (lt_of_le_of_lt hδm hm₂)
  have hs₁ : 0 < 1+δ := by linarith
  have hy : y ≠ 0 := by
    rintro rfl
    rw [hδ] at hs₁
    simp at hs₁
  refine ⟨hy,?_⟩
  have hDD : Mem S M 56 (δ*δ) (S.mul (S.delta P) (S.delta P)) := by
    have := Mem.mul hS (hs ▸ hD) (hs ▸ hD)
    rwa [hs] at this
  have h₃ : Mem S M 56 (1/(1+δ)) (((one.sub (S.delta P)).add
      (S.mul (S.delta P) (S.delta P))).pad (m*m*m/(2^56*(2^56-m))+1)) := by
    refine (((one_ok S M).sub hD).add hDD).weaken ?_
    have h₄ : 1/(1+δ)*2^56-(1-δ+δ*δ)*2^56 = -(δ*δ*δ)/(1+δ)*2^56 := by
      field_simp
      ring
    rw [h₄,abs_mul,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos hs₁,abs_of_pos hp]
    have h₅ : (0:ℝ) < 1-(m:ℝ)/2^56 := by linarith
    have h₆ : 1-(m:ℝ)/2^56 ≤ 1+δ := by linarith [(abs_le.mp hδm).1]
    have h₇ : |δ| * |δ| * |δ| ≤ (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56) := by
      have a₁ := mul_le_mul hδm hδm (abs_nonneg _) (by positivity)
      exact mul_le_mul a₁ hδm (abs_nonneg _) (by positivity)
    have h₈ : |δ| * |δ| * |δ|/(1+δ)*2^56 ≤
        (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56)/(1-(m:ℝ)/2^56)*2^56 :=
      mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) h₇ h₅ h₆) hp.le
    refine h₈.trans ?_
    have h₉ : (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56)/(1-(m:ℝ)/2^56)*2^56 =
        ((m*m*m:ℕ):ℝ)/((2^56*(2^56-m):ℕ):ℝ) := by
      have hc : ((2^56-m:ℕ):ℝ) = 2^56-(m:ℝ) := by
        rw [Nat.cast_sub h₂.le]
        norm_num
      have hn : (2:ℝ)^56-m ≠ 0 := by linarith
      have gen : ∀ X a : ℝ, X ≠ 0 → X-a ≠ 0 → a/X*(a/X)*(a/X)/(1-a/X)*X = a*a*a/(X*(X-a)) := by
        intro X a hX ha
        have : 1-a/X = (X-a)/X := by field_simp
        rw [this]
        field_simp
      rw [gen _ _ hp.ne' hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,hc,Nat.cast_pow,Nat.cast_ofNat]
    have hb : 0 < 2^56*(2^56-m) := by
      have : 0 < 2^56-m := Nat.sub_pos_of_lt h₂
      positivity
    rw [h₉,div_le_iff₀ (by exact_mod_cast hb)]
    have h₁₀ := (Nat.lt_div_mul_add (a:=m*m*m) (b:=2^56*(2^56-m)) hb).le
    have h₁₁ : ((m*m*m:ℕ):ℝ) ≤ ((m*m*m/(2^56*(2^56-m)):ℕ):ℝ)*((2^56*(2^56-m):ℕ):ℝ)+
        ((2^56*(2^56-m):ℕ):ℝ) := by exact_mod_cast h₁₀
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact h₁₁
  have h₁₂ := h₃.scale hS hq (Shape.first P:ℤ)
  have h₁₃ : 1/(1+δ)*(((Shape.first P:ℤ):ℝ)/2^56) = 1/y := by
    rw [←hv,show 1+δ = y*v by rw [hδ]; ring,one_div,one_div,mul_inv,mul_assoc,
      inv_mul_cancel₀ hv₀.ne',mul_one]
  rwa [h₁₃] at h₁₂

/-- `1/(1+exp(-t))` at scale `2^56` with its error. -/
def sig (t : ℤ) : ℤ × ℕ :=
  let I : Iv := bif Nat.ble 4035225266123964416 t.natAbs then ⟨0,16⟩ else expI (-(t.natAbs:ℤ))
  let q : ℕ := (I.hi*2^56)/(2^60+I.hi)
  (bif decide (t < 0) then (q:ℤ) else 2^56-q, (I.hi-I.lo) >>> 4 + 4)

/-- Multiplication by a real number within `2^-q` of `k/2^q`. -/
def Shape.near (S : Shape) (k : ℤ) (q : ℕ) (P : Q) : Q := (S.scale k q P).pad (P.mag >>> q + 1)

theorem Mem.near {e q : ℕ} {c : ℝ} (hS : S.Fits) (hq : q ≤ S.F.k) (h : Mem S M e x P) {k : ℤ}
    (hc : |c*2^q-k| ≤ 1) : Mem S M e (x*c) (S.near k q P) := by
  refine (h.scale hS hq k).weaken ?_
  have hp : (0:ℝ) < 2^q := by positivity
  have he : x*c*2^e - x*((k:ℝ)/2^q)*2^e = (x*2^e)*((c*2^q-k)/2^q) := by
    field_simp
  rw [he,abs_mul,abs_div,abs_of_pos hp]
  have h₁ : |x*2^e| * (|c*2^q-k|/2^q) ≤ (P.mag:ℝ)*(1/2^q) :=
    mul_le_mul h.mag (div_le_div_of_nonneg_right hc hp.le) (by positivity) (Nat.cast_nonneg _)
  refine h₁.trans ?_
  rw [mul_one_div]
  refine (shift_nat _ _).trans ?_
  push_cast
  exact le_rfl

/-- `-x^2/2`. -/
def Shape.sq (S : Shape) (P : Q) : Q := (S.scale 1 1 (S.mul P P)).neg
theorem Mem.sq (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (-(x^2/2)) (S.sq P) := by
  have hq : 1 ≤ S.F.k := by
    have := hS.wide
    omega
  have h₁ : Mem S M 56 (x*x) (S.mul P P) := by
    have := Mem.mul hS (hs ▸ h) (hs ▸ h)
    rwa [hs] at this
  have h₂ := (h₁.scale hS hq 1).neg
  have h₃ : -(x*x*(((1:ℤ):ℝ)/2^1)) = -(x^2/2) := by push_cast; ring
  rwa [h₃] at h₂

/-! ### Evaluation order. `force` replaces a term by its value and changes nothing else. -/
def seqN {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)
def seqZ {α : Sort*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => seqN n fun n => k (.ofNat n)
  | .negSucc n => seqN n fun n => k (.negSucc n)
theorem seqN_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : seqN n k = k n := by cases n <;> rfl
theorem seqZ_eq {α : Sort*} (z : ℤ) (k : ℤ → α) : seqZ z k = k z := by
  cases z with
  | ofNat n => exact seqN_eq n fun n => k (.ofNat n)
  | negSucc n => exact seqN_eq n fun n => k (.negSucc n)
def Q.force {α : Sort*} (P : Q) (k : Q → α) : α :=
  seqZ P.a fun a => seqZ P.b fun b => seqZ P.c fun c =>
    seqN P.w fun w => seqN P.z fun z => seqN P.r fun r => k ⟨a,b,c,w,z,r⟩
theorem Q.force_eq {α : Sort*} (P : Q) (k : Q → α) : P.force k = k P := by
  unfold Q.force
  rw [seqZ_eq,seqZ_eq,seqZ_eq,seqN_eq,seqN_eq,seqN_eq]
def forceL {α : Sort*} : List Q → (List Q → α) → α
  | [],k => k []
  | P::l,k => P.force fun P => forceL l fun l => k (P::l)
theorem forceL_eq {α : Sort*} (l : List Q) (k : List Q → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceL,Q.force_eq,ih]
end W19
end

/- Source module: W19FastA_M -/
@[expose] public section

/-! ### W19FastA -/
section
/-! Packed accumulation: definitions. A value `q` is held as one integer `core q` (blocks for the
linear digits, the quadratic digits and the constant term); a list of values is held as one integer
with one lane per entry. The forms that the kernel runs (`...L`) are written with recursors and stay
unevaluated until used; each has an equation to its plain form. -/
namespace W19
set_option autoImplicit false

/-! ### Forcing and integer operations with few kernel steps -/
/-- Evaluate a natural number before passing it on. -/
noncomputable def sN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n
noncomputable def sZ {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => sN n fun n => k (Int.ofNat n))
    (fun n => sN n fun n => k (Int.negSucc n)) z
theorem sN_eq {α : Type} (n : ℕ) (k : ℕ → α) : sN n k = k n := by cases n <;> rfl
theorem sZ_eq {α : Type} (z : ℤ) (k : ℤ → α) : sZ z k = k z := by
  cases z with
  | ofNat n => exact sN_eq n fun n => k (.ofNat n)
  | negSucc n => exact sN_eq n fun n => k (.negSucc n)

/-- `m - n` as an integer. -/
noncomputable def subZ (m n : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.pred (Nat.sub n m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
theorem subZ_eq (m n : ℕ) : subZ m n = (m:ℤ)-n := by
  unfold subZ
  cases h : Nat.ble n m
  · have h₁ : m < n := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
      exact Bool.noConfusion h
    show Int.negSucc (Nat.pred (n-m)) = _
    rw [Int.negSucc_eq]
    have h₂ : Nat.pred (n-m)+1 = n-m := Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h₁)
    have h₃ : ((Nat.pred (n-m):ℕ):ℤ)+1 = ((n-m:ℕ):ℤ) := by exact_mod_cast h₂
    rw [h₃,Nat.cast_sub h₁.le]
    ring
  · have h₁ : n ≤ m := Nat.le_of_ble_eq_true h
    show Int.ofNat (m-n) = _
    exact Nat.cast_sub h₁

noncomputable def addZ (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => subZ m (Nat.succ n)) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => subZ n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) y) x
theorem addZ_eq (x y : ℤ) : addZ x y = x+y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show subZ m (n+1) = _
      rw [subZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show subZ n (m+1) = _
      rw [subZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl

/-- `-n` as an integer. -/
noncomputable def negZ (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun m _ => Int.negSucc m) n
theorem negZ_eq (n : ℕ) : negZ n = -(n:ℤ) := by cases n <;> rfl

noncomputable def mulZ (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => negZ (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => negZ (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x
theorem mulZ_eq (x y : ℤ) : mulZ x y = x*y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show negZ (m*(n+1)) = _
      rw [negZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show negZ ((m+1)*n) = _
      rw [negZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl

/-- `2^q*x`. -/
noncomputable def shlZ (q : ℕ) (x : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftLeft n q))
    (fun n => negZ (Nat.shiftLeft (Nat.succ n) q)) x
theorem shlZ_eq (q : ℕ) (x : ℤ) : shlZ q x = 2^q*x := by
  cases x with
  | ofNat n =>
    show ((n <<< q:ℕ):ℤ) = _
    rw [Nat.shiftLeft_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc n =>
    show negZ ((n+1) <<< q) = _
    rw [negZ_eq,Nat.shiftLeft_eq,Int.negSucc_eq]; push_cast; ring

/-! ### Packed rows -/
/-- `b + 2^U*c`. -/
def Q.low (U : ℕ) (q : Q) : ℤ := q.b+2^U*q.c
/-- `b + 2^U*c + 2^(U+V)*a`. -/
def Q.core (U V : ℕ) (q : Q) : ℤ := q.b+2^U*(q.c+2^V*q.a)
def Q.sn (q : Q) : ℕ := q.w+q.z
def Q.hn (q : Q) : ℕ := q.a.natAbs+(q.w+q.z)
/-- A list of values: `a`, `b`, `low` in lanes of `X` bits, the norms in lanes of `K` bits and the sum of
all magnitudes. -/
structure LP where
  a : ℤ
  b : ℤ
  e : ℤ
  m : ℕ
  h : ℕ
  s : ℕ
  w : ℕ
  t : ℕ
/-- One value as a factor. -/
structure SP where
  x : ℤ
  a : ℤ
  b : ℤ
  m : ℕ
  h : ℕ
  s : ℕ
  w : ℕ
/-- An accumulator: lanes of `X` bits, remainders in lanes of `K` bits, bound of all magnitudes. -/
structure Col where
  x : ℤ
  r : ℕ
  m : ℕ
def packZ {β : Type} (K : ℕ) (f : β → ℤ) : List β → ℤ
  | [] => 0
  | q::l => f q + 2^K*packZ K f l
def packN {β : Type} (K : ℕ) (f : β → ℕ) : List β → ℕ
  | [] => 0
  | q::l => f q + 2^K*packN K f l
def LP.of (K U X : ℕ) (l : List Q) : LP :=
  ⟨packZ X Q.a l,packZ X Q.b l,packZ X (Q.low U) l,packN K Q.mag l,packN K Q.hn l,packN K Q.sn l,packN K Q.w l,
    (l.map Q.mag).sum⟩
def SP.of (U V : ℕ) (q : Q) : SP := ⟨q.core U V,q.a,q.b,q.mag,q.hn,q.sn,q.w⟩
def Col.of (K U V X : ℕ) (l : List Q) : Col := ⟨packZ X (Q.core U V) l,packN K Q.r l,(l.map Q.mag).sum⟩
def Col.zero : Col := ⟨0,0,0⟩
/-- Add the raw products of all packed values with the factor `s`. -/
def Col.step (U : ℕ) (L : LP) (A : Col) (s : SP) : Col :=
  ⟨A.x+(L.a*s.x+L.e*s.a+2^U*(L.b*s.b)),A.r+(L.m*s.m+L.s*s.s-(L.h*s.h+L.w*s.w)),A.m+L.t*s.m⟩
def Col.plus (A B : Col) : Col := ⟨A.x+B.x,A.r+B.r,A.m+B.m⟩

/-! Lazy forms. -/
noncomputable def absN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) x
theorem absN_eq (x : ℤ) : absN x = x.natAbs := by cases x <;> rfl
noncomputable def posN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun _ => 0) x
noncomputable def negN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun _ => 0) (fun n => Nat.succ n) x
theorem pos_neg (x : ℤ) : ((posN x:ℕ):ℤ)-(negN x:ℕ) = x := by
  cases x with
  | ofNat n => show ((n:ℕ):ℤ)-((0:ℕ):ℤ) = _; simp
  | negSucc n => show ((0:ℕ):ℤ)-((n+1:ℕ):ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring
noncomputable def packL {β : Type} (K : ℕ) (f : β → ℕ) (l : List β) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (Nat.shiftLeft ih K) (f q)) l
theorem packL_eq {β : Type} (K : ℕ) (f : β → ℕ) (l : List β) : packL K f l = packN K f l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    show (packL K f l) <<< K + f q = _
    rw [ih,Nat.shiftLeft_eq,packN]
    ring
/-- Signed lanes from the positive and the negative parts. -/
noncomputable def packS {β : Type} (K : ℕ) (f : β → ℤ) (l : List β) : ℤ :=
  subZ (packL K (fun q => posN (f q)) l) (packL K (fun q => negN (f q)) l)
theorem packS_eq {β : Type} (K : ℕ) (f : β → ℤ) (l : List β) : packS K f l = packZ K f l := by
  unfold packS
  rw [subZ_eq,packL_eq,packL_eq]
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [packN,packN,packZ,←ih]
    have := pos_neg (f q)
    push_cast
    linear_combination this
noncomputable def sumL {β : Type} (f : β → ℕ) (l : List β) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (f q) ih) l
theorem sumL_eq {β : Type} (f : β → ℕ) (l : List β) : sumL f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,List.sum_cons,←ih]; rfl
noncomputable def Q.lowL (U : ℕ) (q : Q) : ℤ := addZ q.b (shlZ U q.c)
noncomputable def Q.coreL (U V : ℕ) (q : Q) : ℤ := addZ q.b (shlZ U (addZ q.c (shlZ V q.a)))
noncomputable def Q.snL (q : Q) : ℕ := Nat.add q.w q.z
noncomputable def Q.hnL (q : Q) : ℕ := Nat.add (absN q.a) q.snL
noncomputable def Q.magL (q : Q) : ℕ := Nat.add q.hnL q.r
theorem Q.lowL_eq (U : ℕ) : Q.lowL U = Q.low U := by funext q; simp only [Q.lowL,addZ_eq,shlZ_eq,Q.low]
theorem Q.coreL_eq (U V : ℕ) : Q.coreL U V = Q.core U V := by
  funext q; simp only [Q.coreL,addZ_eq,shlZ_eq,Q.core]
theorem Q.hnL_eq : Q.hnL = Q.hn := by funext q; simp only [Q.hnL,absN_eq]; rfl
theorem Q.magL_eq : Q.magL = Q.mag := by funext q; simp only [Q.magL,Q.hnL_eq]; rfl
theorem Q.snL_eq : Q.snL = Q.sn := rfl
noncomputable def LP.ofL (K U X : ℕ) (l : List Q) : LP :=
  ⟨packS X Q.a l,packS X Q.b l,packS X (Q.lowL U) l,packL K Q.magL l,packL K Q.hnL l,packL K Q.snL l,packL K Q.w l,
    sumL Q.magL l⟩
theorem LP.ofL_eq (K U X : ℕ) (l : List Q) : LP.ofL K U X l = LP.of K U X l := by
  simp only [LP.ofL,packS_eq,packL_eq,sumL_eq,Q.lowL_eq,Q.magL_eq,Q.hnL_eq,Q.snL_eq,LP.of]
noncomputable def SP.ofL (U V : ℕ) (q : Q) : SP := ⟨q.coreL U V,q.a,q.b,q.magL,q.hnL,q.snL,q.w⟩
theorem SP.ofL_eq (U V : ℕ) : SP.ofL U V = SP.of U V := by
  funext q; simp only [SP.ofL,Q.coreL_eq,Q.magL_eq,Q.hnL_eq,Q.snL_eq,SP.of]
noncomputable def Col.ofL (K U V X : ℕ) (l : List Q) : Col :=
  ⟨packS X (Q.coreL U V) l,packL K Q.r l,sumL Q.magL l⟩
theorem Col.ofL_eq (K U V X : ℕ) (l : List Q) : Col.ofL K U V X l = Col.of K U V X l := by
  simp only [Col.ofL,packS_eq,packL_eq,sumL_eq,Q.coreL_eq,Q.magL_eq,Col.of]
noncomputable def Col.stepL (U : ℕ) (L : LP) (A : Col) (s : SP) : Col :=
  ⟨addZ A.x (addZ (addZ (mulZ L.a s.x) (mulZ L.e s.a)) (shlZ U (mulZ L.b s.b))),
    Nat.add A.r (Nat.sub (Nat.add (Nat.mul L.m s.m) (Nat.mul L.s s.s)) (Nat.add (Nat.mul L.h s.h) (Nat.mul L.w s.w))),
    Nat.add A.m (Nat.mul L.t s.m)⟩
theorem Col.stepL_eq (U : ℕ) (L : LP) (A : Col) (s : SP) : Col.stepL U L A s = Col.step U L A s := by
  simp only [Col.stepL,addZ_eq,mulZ_eq,shlZ_eq]; rfl
noncomputable def Col.plusL (A B : Col) : Col := ⟨addZ A.x B.x,Nat.add A.r B.r,Nat.add A.m B.m⟩
theorem Col.plusL_eq (A B : Col) : A.plusL B = A.plus B := by simp only [Col.plusL,addZ_eq]; rfl
noncomputable def stepsL (U : ℕ) (L : LP) (A : List Col) (s : List SP) : List Col :=
  List.rec (motive := fun _ => List SP → List Col) (fun _ => [])
    (fun A _ ih s => List.rec (motive := fun _ => List Col) [] (fun s t _ => Col.stepL U L A s :: ih t) s) A s
theorem stepsL_eq (U : ℕ) (L : LP) (A : List Col) (s : List SP) :
    stepsL U L A s = List.zipWith (Col.step U L) A s := by
  induction A generalizing s with
  | nil => rfl
  | cons A l ih =>
    cases s with
    | nil => rfl
    | cons s t =>
      show Col.stepL U L A s :: stepsL U L l t = _
      rw [Col.stepL_eq,ih]
      rfl

/-! ### Rows -/
/-- State of a run: one accumulator per source, one for the slope terms. -/
structure St where
  cols : List Col
  g : Col
  ok : Bool
/-- A row passes its packed coefficients, its source terms and its packed slope terms to the
continuation, or stops the run. -/
abbrev RowFn := ℤ → (LP → List SP → Col → St) → St → St
noncomputable def runF (U : ℕ) (row : RowFn) : ℕ → ℤ → List Col → Col → St
  | 0,_,A,G => ⟨A,G,true⟩
  | n+1,j,A,G => row j (fun L s E => sZ (addZ j 1) fun j => runF U row n j (stepsL U L A s) (G.plusL E)) ⟨A,G,false⟩

/-! ### Reading the accumulators -/
/-- Signed digit in the lowest lane, and the rest. -/
def lowZ (X : ℕ) (t : ℤ) : ℤ := (t+2^(X-1))%2^X-2^(X-1)
def highZ (X : ℕ) (t : ℤ) : ℤ := (t+2^(X-1))/2^X
def unpackQ (U V m : ℕ) (t : ℤ) (r : ℕ) : Q := ⟨highZ V (highZ U t),lowZ U t,lowZ V (highZ U t),m,m,r⟩
/-- The first `n` slots of an accumulator, each passed through `op`. -/
def slots (op : Q → Q) (K U V X m : ℕ) : ℕ → ℤ → ℕ → List Q
  | 0,_,_ => []
  | n+1,x,r => op (unpackQ U V m (lowZ X x) (r%2^K)) :: slots op K U V X m n (highZ X x) (r/2^K)

noncomputable def lowL (H P : ℕ) (t : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => subZ (Nat.mod (Nat.add n H) P) H)
    (fun n => Bool.rec (motive := fun _ => ℤ) (subZ (Nat.pred H) (Nat.mod (Nat.sub n H) P))
      (subZ (Nat.mod (Nat.sub (Nat.pred H) n) P) H) (Nat.blt n H)) t
noncomputable def highL (H P : ℕ) (t : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div (Nat.add n H) P))
    (fun n => Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.div (Nat.sub n H) P))
      (Int.ofNat (Nat.div (Nat.sub (Nat.pred H) n) P)) (Nat.blt n H)) t
theorem cut_unique {X : ℕ} {t h r : ℤ} (e : t+2^(X-1) = r+2^X*h) (h₀ : 0 ≤ r) (h₁ : r < 2^X) :
    lowZ X t = r-2^(X-1) ∧ highZ X t = h := by
  have hp : (0:ℤ) < 2^X := by positivity
  have := (Int.ediv_emod_unique hp (a:=t+2^(X-1)) (r:=r) (q:=h)).mpr ⟨e.symm,h₀,h₁⟩
  exact ⟨by rw [lowZ,this.2],this.1⟩
theorem cutL_eq {X : ℕ} (hX : 1 ≤ X) (t : ℤ) :
    lowL (2^(X-1)) (2^X) t = lowZ X t ∧ highL (2^(X-1)) (2^X) t = highZ X t := by
  have hP : (2:ℕ)^X = 2*2^(X-1) := by rw [←pow_succ',Nat.sub_add_cancel hX]
  have hPz : (2:ℤ)^X = 2*2^(X-1) := by exact_mod_cast hP
  have hH : 0 < 2^(X-1) := by positivity
  have hp : 0 < 2^X := by positivity
  have hc : ((2^(X-1):ℕ):ℤ) = 2^(X-1) := by push_cast; rfl
  have hc' : ((2^X:ℕ):ℤ) = 2^X := by push_cast; rfl
  cases t with
  | ofNat n =>
    have h₁ := Nat.mod_add_div (n+2^(X-1)) (2^X)
    have h₂ := cut_unique (X:=X) (t:=Int.ofNat n) (h:=(((n+2^(X-1))/2^X:ℕ):ℤ)) (r:=(((n+2^(X-1))%2^X:ℕ):ℤ))
      (by rw [←hc,←hc',Int.ofNat_eq_coe]; exact_mod_cast h₁.symm) (Int.natCast_nonneg _)
      (by rw [←hc']; exact_mod_cast Nat.mod_lt _ hp)
    rw [h₂.1,h₂.2,←hc]
    exact ⟨subZ_eq _ _,rfl⟩
  | negSucc n =>
    have e₁ : lowL (2^(X-1)) (2^X) (Int.negSucc n) = @Bool.rec (fun _ => ℤ)
      (subZ (Nat.pred (2^(X-1))) (Nat.mod (Nat.sub n (2^(X-1))) (2^X)))
      (subZ (Nat.mod (Nat.sub (Nat.pred (2^(X-1))) n) (2^X)) (2^(X-1))) (Nat.blt n (2^(X-1))) := rfl
    have e₂ : highL (2^(X-1)) (2^X) (Int.negSucc n) = @Bool.rec (fun _ => ℤ)
      (Int.negSucc (Nat.div (Nat.sub n (2^(X-1))) (2^X)))
      (Int.ofNat (Nat.div (Nat.sub (Nat.pred (2^(X-1))) n) (2^X))) (Nat.blt n (2^(X-1))) := rfl
    rw [e₁,e₂]
    cases hb : Nat.blt n (2^(X-1))
    · have hn : 2^(X-1) ≤ n := by
        by_contra hc
        rw [Nat.blt_eq.mpr (Nat.lt_of_not_le hc)] at hb
        exact Bool.noConfusion hb
      have h₁ := Nat.mod_add_div (n-2^(X-1)) (2^X)
      have hm := Nat.mod_lt (n-2^(X-1)) hp
      set q := (n-2^(X-1))/2^X with hq
      set r := (n-2^(X-1))%2^X with hr
      have h₃ : ((n-2^(X-1):ℕ):ℤ) = r+2^X*q := by rw [←hc']; exact_mod_cast h₁.symm
      rw [Nat.cast_sub hn,hc] at h₃
      have h₂ := cut_unique (X:=X) (t:=Int.negSucc n) (h:=Int.negSucc q) (r:=2^X-1-r)
        (by rw [Int.negSucc_eq,Int.negSucc_eq]; linear_combination -h₃)
        (by have : (r:ℤ) < 2^X := by rw [←hc']; exact_mod_cast hm
            linarith) (by have := Int.natCast_nonneg r; linarith)
      rw [h₂.1,h₂.2]
      refine ⟨(subZ_eq _ _).trans ?_,rfl⟩
      show (((2^(X-1)-1:ℕ):ℤ)-(r:ℕ)) = _
      rw [Nat.cast_sub hH,hc,hPz]
      push_cast
      ring
    · have hn : n < 2^(X-1) := Nat.blt_eq.mp hb
      have h₁ := Nat.mod_add_div ((2^(X-1)-1)-n) (2^X)
      have hm := Nat.mod_lt ((2^(X-1)-1)-n) hp
      set q := ((2^(X-1)-1)-n)/2^X with hq
      set r := ((2^(X-1)-1)-n)%2^X with hr
      have h₃ : (((2^(X-1)-1)-n:ℕ):ℤ) = r+2^X*q := by rw [←hc']; exact_mod_cast h₁.symm
      rw [Nat.cast_sub (by omega),Nat.cast_sub hH,hc] at h₃
      have h₂ := cut_unique (X:=X) (t:=Int.negSucc n) (h:=(q:ℤ)) (r:=(r:ℤ))
        (by rw [Int.negSucc_eq]; push_cast at h₃; linear_combination h₃)
        (Int.natCast_nonneg _) (by rw [←hc']; exact_mod_cast hm)
      rw [h₂.1,h₂.2]
      refine ⟨(subZ_eq _ _).trans ?_,rfl⟩
      rw [hc]
      rfl

noncomputable def unpackL (HU PU HV PV m : ℕ) (t : ℤ) (r : ℕ) : Q :=
  ⟨highL HV PV (highL HU PU t),lowL HU PU t,lowL HV PV (highL HU PU t),m,m,r⟩
noncomputable def slotsL (op : Q → Q) (Y HU PU HV PV HX PX m : ℕ) (n : ℕ) (x : ℤ) (r : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℤ → ℕ → List Q) (fun _ _ => [])
    (fun _ ih x r => op (unpackL HU PU HV PV m (lowL HX PX x) (Nat.mod r Y)) :: ih (highL HX PX x) (Nat.div r Y)) n x r
theorem slotsL_eq (op : Q → Q) {U V X : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hX : 1 ≤ X) (K m n : ℕ) (x : ℤ) (r : ℕ) :
    slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m n x r = slots op K U V X m n x r := by
  induction n generalizing x r with
  | zero => rfl
  | succ n ih =>
    have h : slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m (n+1) x r =
      op (unpackL (2^(U-1)) (2^U) (2^(V-1)) (2^V) m (lowL (2^(X-1)) (2^X) x) (Nat.mod r (2^K))) ::
        slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m n (highL (2^(X-1)) (2^X) x)
          (Nat.div r (2^K)) := rfl
    rw [h,ih]
    simp only [unpackL,(cutL_eq hU _).1,(cutL_eq hU _).2,(cutL_eq hV _).1,(cutL_eq hV _).2,(cutL_eq hX _).1,
      (cutL_eq hX _).2]
    rfl
end W19
end

/-! ### W19FastP -/
section
/-! Integer operations by recursors, and the operations on `Q` written with them. Every fast form
is equal to the plain one, so results are the same numbers; only the kernel work is smaller. -/
namespace W19
namespace FR
set_option autoImplicit false

/-! ### Integers -/
/-- `-n`. -/
noncomputable def zneg (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun m _ => Int.negSucc m) n
theorem zneg_eq (n : ℕ) : zneg n = -(n:ℤ) := by cases n <;> rfl
/-- `m - n`. -/
noncomputable def zsub (m n : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.pred (Nat.sub n m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
theorem zsub_eq (m n : ℕ) : zsub m n = (m:ℤ)-n := by
  unfold zsub
  cases h : Nat.ble n m
  · have h₁ : m < n := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
      exact Bool.noConfusion h
    show Int.negSucc (Nat.pred (n-m)) = _
    rw [Int.negSucc_eq]
    have h₂ : Nat.pred (n-m)+1 = n-m := Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h₁)
    have h₃ : ((Nat.pred (n-m):ℕ):ℤ)+1 = ((n-m:ℕ):ℤ) := by exact_mod_cast h₂
    rw [h₃,Nat.cast_sub h₁.le]
    ring
  · exact Nat.cast_sub (Nat.le_of_ble_eq_true h)
noncomputable def add (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => zsub m (Nat.succ n)) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => zsub n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) y) x
theorem add_eq (x y : ℤ) : add x y = x+y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zsub m (n+1) = _
      rw [zsub_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show zsub n (m+1) = _
      rw [zsub_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl
noncomputable def neg (x : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => zneg m) (fun m => Int.ofNat (Nat.succ m)) x
theorem neg_eq (x : ℤ) : neg x = -x := by
  cases x with
  | ofNat m => exact zneg_eq m
  | negSucc m => rfl
noncomputable def sub (x y : ℤ) : ℤ := add x (neg y)
theorem sub_eq (x y : ℤ) : sub x y = x-y := by rw [sub,add_eq,neg_eq,sub_eq_add_neg]
noncomputable def mul (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => zneg (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => zneg (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x
theorem mul_eq (x y : ℤ) : mul x y = x*y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zneg (m*(n+1)) = _
      rw [zneg_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show zneg ((m+1)*n) = _
      rw [zneg_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl
noncomputable def abs (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) x
theorem abs_eq (x : ℤ) : abs x = x.natAbs := by cases x <;> rfl
noncomputable def toN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun _ => 0) x
theorem toN_eq (x : ℤ) : toN x = x.toNat := by cases x <;> rfl
noncomputable def shr (x : ℤ) (q : ℕ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight n q)) (fun n => Int.negSucc (Nat.shiftRight n q)) x
theorem shr_eq (x : ℤ) (q : ℕ) : shr x q = Int.shiftRight x q := by cases x <;> rfl
/-- `decide (x ≤ y)`. -/
noncomputable def le (x y : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) y)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) y) x
theorem le_eq (x y : ℤ) : le x y = decide (x ≤ y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      show Nat.ble m n = _
      rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_iff,Int.ofNat_eq_coe,Int.ofNat_eq_coe,Nat.cast_le]
    | negSucc n =>
      show false = _
      rw [eq_comm,decide_eq_false_iff_not,not_le]
      exact lt_of_lt_of_le (Int.negSucc_lt_zero n) (Int.natCast_nonneg m)
  | negSucc m =>
    cases y with
    | ofNat n =>
      show true = _
      rw [eq_comm,decide_eq_true_iff]
      exact le_of_lt (lt_of_lt_of_le (Int.negSucc_lt_zero m) (Int.natCast_nonneg n))
    | negSucc n =>
      show Nat.ble n m = _
      rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_iff,Int.negSucc_eq,Int.negSucc_eq]
      omega
/-- `x / y` (rounding to `-∞` for positive `y`). -/
noncomputable def div (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div m n)) (fun n => zneg (Nat.div m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ)
      (fun n => Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun k _ => Int.negSucc (Nat.div m (Nat.succ k))) n)
      (fun n => Int.ofNat (Nat.succ (Nat.div m (Nat.succ n)))) y) x
theorem div_eq (x y : ℤ) : div x y = x/y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zneg (m/(n+1)) = _
      rw [zneg_eq]; rfl
  | negSucc m =>
    cases y with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
noncomputable def ofN (n : ℕ) : ℤ := Int.ofNat n
theorem ofN_eq (n : ℕ) : ofN n = (n:ℤ) := rfl

/-! ### Natural operations in plain notation -/
theorem nadd (a b : ℕ) : Nat.add a b = a+b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a-b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a*b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a/b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a^b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nsucc (a : ℕ) : Nat.succ a = a+1 := rfl
theorem iofn (a : ℕ) : Int.ofNat a = (a:ℤ) := rfl

/-! ### Values -/
noncomputable def mag (P : Q) : ℕ := Nat.add (Nat.add (abs P.a) (Nat.add P.w P.z)) P.r
theorem mag_eq (P : Q) : mag P = P.mag := by simp [mag,Q.mag,abs_eq]
noncomputable def dev (P : Q) : ℕ := Nat.add (Nat.add P.w P.z) P.r
theorem dev_eq (P : Q) : dev P = P.dev := rfl
noncomputable def qadd (P R : Q) : Q :=
  ⟨add P.a R.a,add P.b R.b,add P.c R.c,Nat.add P.w R.w,Nat.add P.z R.z,Nat.add P.r R.r⟩
theorem qadd_eq (P R : Q) : qadd P R = P.add R := by simp [qadd,Q.add,add_eq]
noncomputable def qneg (P : Q) : Q := ⟨neg P.a,neg P.b,neg P.c,P.w,P.z,P.r⟩
theorem qneg_eq (P : Q) : qneg P = P.neg := by simp [qneg,Q.neg,neg_eq]
noncomputable def qsub (P R : Q) : Q :=
  ⟨sub P.a R.a,sub P.b R.b,sub P.c R.c,Nat.add P.w R.w,Nat.add P.z R.z,Nat.add P.r R.r⟩
theorem qsub_eq (P R : Q) : qsub P R = P.sub R := by simp [qsub,Q.sub,sub_eq]
noncomputable def times (k : ℤ) (P : Q) : Q :=
  ⟨mul k P.a,mul k P.b,mul k P.c,Nat.mul (abs k) P.w,Nat.mul (abs k) P.z,Nat.mul (abs k) P.r⟩
theorem times_eq (k : ℤ) (P : Q) : times k P = P.times k := by simp [times,Q.times,mul_eq,abs_eq]
noncomputable def raw (P R : Q) : Q :=
  ⟨mul P.a R.a,add (mul P.a R.b) (mul R.a P.b),add (add (mul P.a R.c) (mul R.a P.c)) (mul P.b R.b),
    Nat.add (Nat.mul (abs P.a) R.w) (Nat.mul (abs R.a) P.w),
    Nat.add (Nat.add (Nat.mul (abs P.a) R.z) (Nat.mul (abs R.a) P.z)) (Nat.mul P.w R.w),
    Nat.add (Nat.add (Nat.add (Nat.mul P.r (mag R)) (Nat.mul (Nat.add (abs P.a) (Nat.add P.w P.z)) R.r))
      (Nat.mul P.w R.z)) (Nat.mul P.z (Nat.add R.w R.z))⟩
theorem raw_eq (P R : Q) : raw P R = P.raw R := by simp [raw,Q.raw,mul_eq,add_eq,abs_eq,mag_eq]
noncomputable def pad (P : Q) (e : ℕ) : Q := ⟨P.a,P.b,P.c,P.w,P.z,Nat.add P.r e⟩
theorem pad_eq (P : Q) (e : ℕ) : pad P e = P.pad e := rfl

section shape
variable (S : Shape)
noncomputable def raise (N : ℤ) : ℕ := toN (add N (Int.ofNat S.F.off))
/-- Sum of the absolute digits of `N`, from the raised value `u = N + off`. -/
noncomputable def sizeU (u : ℕ) : ℕ :=
  let p := Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u S.F.k) S.F.one) S.F.low)
  Nat.add (Nat.mod p S.F.top) (Nat.mod (Nat.sub (Nat.add p S.F.off) u) S.F.top)
noncomputable def size (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun u => sizeU S u)
    (fun _ => Nat.add (Nat.mod (Nat.land 0 (Nat.mul (Nat.land (Nat.shiftRight 0 S.F.k) S.F.one) S.F.low)) S.F.top)
      (Nat.mod (abs N) S.F.top)) (add N (Int.ofNat S.F.off))
theorem size_of {N : ℤ} {u : ℕ} (h : N + S.F.off = u) : size S N = sizeU S u := by
  have h₁ : add N (Int.ofNat S.F.off) = Int.ofNat u := by rw [add_eq]; exact h
  rw [size,h₁]
theorem size_eq (N : ℤ) : size S N = S.F.size N := by
  unfold Fmt.size Fmt.pos Fmt.raise
  rcases le_or_gt 0 (N + S.F.off) with h | h
  · obtain ⟨u,hu⟩ := Int.eq_ofNat_of_zero_le h
    rw [size_of S hu,hu,Int.toNat_natCast]
    simp only [sizeU,nadd,nsub,nmul,nland,nshr,nmod]
    congr 2
    have h₂ : (((u &&& (u >>> S.F.k &&& S.F.one) * S.F.low : ℕ):ℤ) - N) =
        (((u &&& (u >>> S.F.k &&& S.F.one) * S.F.low) + S.F.off : ℕ):ℤ) - (u:ℤ) := by
      push_cast
      linarith
    rw [h₂,Int.toNat_sub]
  · have h₁ : add N (Int.ofNat S.F.off) = Int.negSucc (Int.toNat (-(N + S.F.off)) - 1) := by
      rw [add_eq]
      have : 0 < -(N + S.F.off) := by linarith
      have h₃ : ((Int.toNat (-(N + S.F.off)) - 1 : ℕ):ℤ) = -(N + S.F.off) - 1 := by
        rw [Nat.cast_sub (by omega),Int.toNat_of_nonneg this.le]
        rfl
      rw [Int.negSucc_eq,h₃]
      simp
    have h₂ : (N + S.F.off).toNat = 0 := Int.toNat_of_nonpos h.le
    rw [size,h₁,h₂]
    simp only [nadd,nmul,nland,nshr,nmod,abs_eq]
    congr 2
    have h₃ : N < 0 := by have := Int.natCast_nonneg S.F.off; linarith
    simp only [Nat.zero_shiftRight,Nat.zero_and,Nat.cast_zero,zero_sub]
    omega
noncomputable def cut (q : ℕ) (N : ℤ) : ℤ :=
  zsub (Nat.land (Nat.shiftRight (raise S N) q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1)))
    (Nat.mul S.F.one (Nat.pow 2 (Nat.sub S.F.k q)))
theorem cut_eq (q : ℕ) (N : ℤ) : cut S q N = S.F.cut q N := by
  simp [cut,Fmt.cut,Fmt.raise,raise,toN_eq,add_eq,zsub_eq]
noncomputable def downA (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (mag P) q)⟩
    (⟨shr P.a q,cut S q P.b,cut S q P.c,size S (cut S q P.b),size S (cut S q P.c),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩) (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem downA_eq (q : ℕ) (P : Q) : downA S q P = S.down q P := by
  unfold downA Shape.down
  cases Nat.blt P.w S.lim && Nat.blt P.z S.lim
  · simp [mag_eq]
  · simp [shr_eq,cut_eq,size_eq]
/-- The digits after the cut, raised by `2^(k-q)`. -/
noncomputable def cutN (q : ℕ) (N : ℤ) : ℕ :=
  Nat.land (Nat.shiftRight (raise S N) q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1))
noncomputable def offq (q : ℕ) : ℕ := Nat.mul S.F.one (Nat.pow 2 (Nat.sub S.F.k q))
theorem cut_N (q : ℕ) (N : ℤ) : cut S q N = zsub (cutN S q N) (offq S q) := rfl
/-- The same as `downA` when `offq ≤ off`: the norms are read from the raised digits directly. -/
noncomputable def downB (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (mag P) q)⟩
    (⟨shr P.a q,zsub (cutN S q P.b) (offq S q),zsub (cutN S q P.c) (offq S q),
      sizeU S (Nat.add (cutN S q P.b) (Nat.sub S.F.off (offq S q))),
      sizeU S (Nat.add (cutN S q P.c) (Nat.sub S.F.off (offq S q))),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩) (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem size_cut {q : ℕ} (h : offq S q ≤ S.F.off) (N : ℤ) :
    size S (cut S q N) = sizeU S (Nat.add (cutN S q N) (Nat.sub S.F.off (offq S q))) := by
  refine size_of S ?_
  rw [cut_N,zsub_eq,nadd,nsub]
  push_cast [Nat.cast_sub h]
  ring
theorem downB_eq {q : ℕ} (h : offq S q ≤ S.F.off) (P : Q) : downB S q P = downA S q P := by
  unfold downB downA
  rw [size_cut S h,size_cut S h]
  rfl
noncomputable def down (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) (downA S q P) (downB S q P) (Nat.ble (offq S q) S.F.off)
theorem down_eq (q : ℕ) (P : Q) : down S q P = S.down q P := by
  unfold down
  cases h : Nat.ble (offq S q) S.F.off
  · exact downA_eq S q P
  · exact (downB_eq S (Nat.le_of_ble_eq_true h) P).trans (downA_eq S q P)
noncomputable def tidy (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) P ⟨P.a,P.b,P.c,size S P.b,size S P.c,P.r⟩
    (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem tidy_eq (P : Q) : tidy S P = S.tidy P := by
  unfold tidy Shape.tidy
  cases Nat.blt P.w S.lim && Nat.blt P.z S.lim
  · rfl
  · simp [size_eq]
noncomputable def qmul (P R : Q) : Q := down S S.s (raw P R)
theorem qmul_eq (P R : Q) : qmul S P R = S.mul P R := by rw [qmul,raw_eq,down_eq]; rfl
noncomputable def scale (k : ℤ) (q : ℕ) (P : Q) : Q := down S q (times k P)
theorem scale_eq (k : ℤ) (q : ℕ) (P : Q) : scale S k q P = S.scale k q P := by
  rw [scale,times_eq,down_eq]; rfl
end shape
end FR
end W19
end
end
