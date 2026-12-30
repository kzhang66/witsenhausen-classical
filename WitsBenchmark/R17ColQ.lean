/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17ColDes





/- Source module: R17ColDesT -/
@[expose] public section

/-! E.17, force columns: a table that passes the test gives both weights of all targets. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000

def M384 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- Field `i` of 384 bits. -/
def fd (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 384 i)) M384
theorem fd_eq (A i : ℕ) : fd A i = dig 384 A i := by
  unfold fd dig
  rw [show M384 = 2^384-1 by unfold M384;norm_num]
  rfl
/-- Coefficient of target `i`. -/
def cf (A i : ℕ) : ℤ := zd (fd A (Nat.succ i)) (fd A 0)

/-! ### The poles: `∏ |r-P|/(r+X) ≤ 2` for all `r ≥ 0` -/
def mxN (a b : ℕ) : ℕ := seqN a fun a => seqN b fun b => Nat.add a (Nat.sub b a)
theorem mxN_eq (a b : ℕ) : mxN a b = max a b := by unfold mxN;simp only [seqN_eq];change a+(b-a) = _;omega
def adN (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
theorem adN_real (a b : ℕ) : (adN a b:ℝ) = |(a:ℝ)-b| := by
  have h : ((adN a b:ℕ):ℤ) = |(a:ℤ)-b| := by change (((a-b)+(b-a):ℕ):ℤ) = _;rcases le_total (a:ℤ) b with h|h
                                             · rw [abs_of_nonpos (by omega)];omega
                                             rw [abs_of_nonneg (by omega)];omega
  exact_mod_cast h
def gIn (D : Dz) (a b : ℕ) : Bool :=
  Nat.ble (prN (fun X P => mxN (Nat.mul (adN a P) (Nat.add b X)) (Nat.mul (adN b P) (Nat.add a X))) D)
    (Nat.mul 2 (prN (fun X _ => Nat.mul (Nat.add a X) (Nat.add b X)) D))
def gLast (D : Dz) (a : ℕ) : Bool :=
  Nat.ble (prN (fun X P => mxN (adN a P) (Nat.add a X)) D) (Nat.mul 2 (prN (fun X _ => Nat.add a X) D))
def gAll (D : Dz) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => gLast D a) (fun b _ ih a => cond (gIn D a b) (ih b) false) l

theorem step_le {r a b p x : ℝ} (hx : 0 < x) (hp : 0 < p) (ha : 0 ≤ a) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    |(r-p)/(r+x)| ≤ max (|a-p| * (b+x)) (|b-p| * (a+x))/((a+x)*(b+x)) := by
  have x₁ : 0 < a+x := by linarith only [ha,hx]
  have x₂ : 0 < b+x := by linarith only [ha,hx,h₁,h₂]
  have x₃ : 0 < r+x := by linarith only [ha,hx,h₁]
  have e₁ : (a-p)/(a+x) ≤ (r-p)/(r+x) := by
    rw [div_le_div_iff₀ x₁ x₃]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (add_pos hx hp).le]
  have e₂ : (r-p)/(r+x) ≤ (b-p)/(b+x) := by
    rw [div_le_div_iff₀ x₃ x₂]
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (add_pos hx hp).le]
  have m₁ : |a-p|/(a+x) ≤ max (|a-p| * (b+x)) (|b-p| * (a+x))/((a+x)*(b+x)) := by
    rw [div_le_div_iff₀ x₁ (mul_pos x₁ x₂)]
    have := mul_le_mul_of_nonneg_right (le_max_left (|a-p| * (b+x)) (|b-p| * (a+x))) x₁.le
    linarith only [this]
  have m₂ : |b-p|/(b+x) ≤ max (|a-p| * (b+x)) (|b-p| * (a+x))/((a+x)*(b+x)) := by
    rw [div_le_div_iff₀ x₂ (mul_pos x₁ x₂)]
    have := mul_le_mul_of_nonneg_right (le_max_right (|a-p| * (b+x)) (|b-p| * (a+x))) x₂.le
    linarith only [this]
  have n₁ := (abs_le.mp (le_of_eq (abs_div (a-p) (a+x)))).1
  have n₂ := (abs_le.mp (le_of_eq (abs_div (b-p) (b+x)))).2
  rw [abs_of_pos x₁] at n₁
  rw [abs_of_pos x₂] at n₂
  exact abs_le.mpr ⟨by linarith only [e₁,m₁,n₁],by linarith only [e₂,m₂,n₂]⟩
theorem step_last {r a p x : ℝ} (hx : 0 < x) (hp : 0 < p) (ha : 0 ≤ a) (h₁ : a ≤ r) :
    |(r-p)/(r+x)| ≤ max |a-p| (a+x)/(a+x) := by
  have x₁ : 0 < a+x := by linarith only [ha,hx]
  have x₃ : 0 < r+x := by linarith only [ha,hx,h₁]
  have e₁ : (a-p)/(a+x) ≤ (r-p)/(r+x) := by
    rw [div_le_div_iff₀ x₁ x₃]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (add_pos hx hp).le]
  have e₂ : (r-p)/(r+x) ≤ 1 := by rw [div_le_one x₃];linarith only [hx,hp]
  have m₁ : |a-p|/(a+x) ≤ max |a-p| (a+x)/(a+x) := div_le_div_of_nonneg_right (le_max_left _ _) x₁.le
  have m₂ : 1 ≤ max |a-p| (a+x)/(a+x) := by rw [one_le_div x₁];exact le_max_right _ _
  have n₁ := (abs_le.mp (le_of_eq (abs_div (a-p) (a+x)))).1
  rw [abs_of_pos x₁] at n₁
  exact abs_le.mpr ⟨by linarith only [e₁,m₁,n₁],by linarith only [e₂,m₂]⟩

theorem gP_abs (D : Dz) (r : ℝ) {f : ℕ → ℝ} (h : ∀ l, |(r-(D.P l:ℝ))/(r+D.X l)| ≤ f l) :
    |gP (fun l => (D.X l:ℝ)) (fun l => (D.P l:ℝ)) r D.len| ≤ ∏ l ∈ Finset.range D.len, f l := by
  rw [gP_eq,←Finset.prod_div_distrib,Finset.abs_prod]
  gcongr with l
  exact h l

theorem gAll_ok {D : Dz} (hp : ∀ l, 0 < D.X l ∧ 0 < D.P l) : ∀ (l : List ℕ) (a : ℕ), gAll D l a = true → ∀ r : ℝ, (a:ℝ) ≤ r →
    |gP (fun l => (D.X l:ℝ)) (fun l => (D.P l:ℝ)) r D.len| ≤ 2
  | [],a,h,r,hr => by
    have h := Nat.le_of_ble_eq_true (show gLast D a = true from h)
    rw [prN_eq,prN_eq] at h
    refine (gP_abs D r fun l => step_last (a:=a) (Nat.cast_pos.mpr (hp l).1) (Nat.cast_pos.mpr (hp l).2) (Nat.cast_nonneg a) hr).trans ?_
    rw [Finset.prod_div_distrib,div_le_iff₀ (Finset.prod_pos fun l _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) (Nat.cast_pos.mpr (hp l).1))]
    have h : (((∏ l ∈ Finset.range D.len, mxN (adN a (D.P l)) (a+D.X l)):ℕ):ℝ) ≤ ((2*∏ l ∈ Finset.range D.len, (a+D.X l):ℕ):ℝ) := by exact_mod_cast h
    push_cast [mxN_eq,adN_real] at h
    exact h
  | b::l,a,h,r,hr => by
    obtain ⟨h₁,h₂⟩ := cond_true (show cond (gIn D a b) (gAll D l b) false = true from h)
    rcases le_total (b:ℝ) r with hb|hb
    · exact gAll_ok hp l b h₂ r hb
    have h := Nat.le_of_ble_eq_true h₁
    rw [prN_eq,prN_eq] at h
    refine (gP_abs D r fun l => step_le (a:=a) (b:=b) (Nat.cast_pos.mpr (hp l).1) (Nat.cast_pos.mpr (hp l).2) (Nat.cast_nonneg a) hr hb).trans ?_
    have q : ∀ (c l : ℕ), (0:ℝ) < c+D.X l := fun c l => add_pos_of_nonneg_of_pos (Nat.cast_nonneg c) (Nat.cast_pos.mpr (hp l).1)
    rw [Finset.prod_div_distrib,div_le_iff₀ (Finset.prod_pos fun l _ => mul_pos (q a l) (q b l))]
    have h : (((∏ l ∈ Finset.range D.len, mxN (adN a (D.P l)*(b+D.X l)) (adN b (D.P l)*(a+D.X l))):ℕ):ℝ) ≤
      ((2*∏ l ∈ Finset.range D.len, ((a+D.X l)*(b+D.X l)):ℕ):ℝ) := by exact_mod_cast h
    push_cast [mxN_eq,adN_real] at h
    exact h

/-! ### The targets -/
def cnF (D : Dz) (X : ℕ) : ℤ := Int.ofNat (prN (fun _ P => Nat.add X P) D)
def cdF (D : Dz) (X : ℕ) : ℤ := zm (Int.ofNat X) (prZ (fun x _ => cond (Nat.beq x X) (Int.ofNat 1) (zd X x)) D)
/-- The coefficient of a node, in units `1/(2^160+1)`; it does not depend on the target. -/
def ctF (D : Dz) (X : ℕ) : ℤ := seqZ (cnF D X) fun n => seqZ (cdF D X) fun d => seqZ (zm n (Int.ofNat 1461501637330902918203684832716283019655932542977)) fun n => Int.ediv n d
def Lq (h : ℤ) (Y X : ℕ) (c : ℤ) : ℤ := Int.ediv (zm h c) (zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zd Y X))
def Qq (h : ℤ) (Y X : ℕ) (c : ℤ) : ℤ := Int.ediv (zm (zm h c) (Int.ofNat X)) (zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zm (zd Y X) (zd Y X)))
def LqF (h : ℤ) (Y X : ℕ) (c : ℤ) : ℤ :=
  seqZ (zm h c) fun a => seqZ (zd Y X) fun y => seqZ (zm (Int.ofNat 1461501637330902918203684832716283019655932542977) y) fun b => Int.ediv a b
def QqF (h : ℤ) (Y X : ℕ) (c : ℤ) : ℤ :=
  seqZ (zm h c) fun a => seqZ (zm a (Int.ofNat X)) fun a => seqZ (zd Y X) fun y => seqZ (zm y y) fun y => seqZ (zm (Int.ofNat 1461501637330902918203684832716283019655932542977) y) fun b => Int.ediv a b
theorem LqF_eq : LqF = Lq := by funext h Y X c;simp only [LqF,Lq,seqZ_eq]
theorem QqF_eq : QqF = Qq := by funext h Y X c;simp only [QqF,Qq,seqZ_eq]
/-- One coefficient pair against the values. The factors `2^k+1` keep the low digits of the products different. -/
def ckT (h S : ℤ) (Y i X : ℕ) (c : ℤ) (A B : ℕ) : Bool :=
  seqN (zn (zd Y X)) fun v =>
  cond (cond (Nat.ble 1267650600228229401496703205376 v) (cond (Nat.ble X (Nat.mul 1048576 v)) (Nat.ble (zn c) 59285549689505892056868344324448208820874232148807968788202283012051522375647232) false) false)
    (seqZ (LqF h Y X c) fun L => seqZ (QqF h Y X c) fun Q => seqZ (cf A i) fun a => seqZ (cf B i) fun b =>
     cond (Nat.ble (zn L) 1606938044258990275541962092341162602522202993782792835301376)
      (cond (Nat.ble (zn (za (za (zm b (Int.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662657)) (zm Q (Int.ofNat 1461501637330902918203684832716283019655932542977))) (zm (Int.negSucc 0) (za (zm S L) (za b Q))))) 452312848583266388373324160190187140051835877600158453279131187530910662656)
        (Nat.ble (zn (za (zm (za a b) (Int.ofNat 309485009821345068724781057)) (zm (Int.negSucc 0) (za (za a b) L)))) 618970019642690137449562112) false) false) false
def tcT (D : Dz) (e : Ez) (dl i : ℕ) : Bool :=
  seqN (nodX i) fun Y => seqZ (prZ (fun X _ => zd Y X) D) fun hn => seqN (prN (fun _ P => Nat.add Y P) D) fun hd =>
  seqZ (zm hn (Int.ofNat (Nat.mul Y 1461501637330902918203684832716283019655932542976))) fun hz => seqZ (Int.ediv hz (Int.ofNat hd)) fun h =>
  seqZ (smZ (fun X c _ _ _ => QqF h Y X c) e) fun S =>
  cond (cond (Nat.ble 1 Y) (cond (Nat.ble (zn S) 1606938044258990275541962092341162602522202993782792835301376) (Nat.ble (zn h) 59285549689505892056868344324448208820874232148807968788202283012051522375647232) false) false)
    (cond (Nat.ble (Nat.mul (Nat.add (Nat.mul (Nat.mul (zn hn) (Nat.add 2923003274661805836407369665432566039311865085952 (zn S))) (Nat.mul 2361183241434822606848 Y))
        (Nat.mul (Nat.mul hd 1461501637330902918203684832716283019655932542976) (smN (fun X _ _ _ _ => Nat.add Y X) e))) (Nat.pow 2 (Nat.add dl 5)))
        (Nat.mul (Nat.mul 15 (Nat.mul hd 1461501637330902918203684832716283019655932542976)) (Nat.mul 1180591620717411303424 Y)))
      (cond (Nat.ble (smN (fun _ _ _ A B => Nat.add (zn (cf A i)) (zn (cf B i))) e) 19342813113834066795298816)
        (alE (fun X c _ A B => ckT h S Y i X c A B) e) false) false) false
/-- The test of a table with `K` targets, error `2^-dl`, and grid `g`. -/
def desT (D : Dz) (K dl : ℕ) (g : List ℕ) : Bool :=
  cond (Nat.ble (prN (fun _ _ => 2) D) 18446744073709551616) (cond (alD (fun X P _ _ => cond (Nat.ble 1 X) (Nat.ble 1 P) false) D) (cond (decD D) (cond (gAll D g 0)
    (cond (alD (fun _ _ A B => seqN (Nat.pow 2 (Nat.mul 384 (Nat.succ K))) fun b => cond (Nat.ble (Nat.succ A) b) (cond (Nat.ble (Nat.succ B) b)
        (every (Nat.succ K) fun i => cond (Nat.ble (fd A i) 77371252455336267181195264) (Nat.ble (fd B i) 77371252455336267181195264) false) false) false) D)
      (ezK (ctF D) (fun _ => Int.ofNat 0) D fun e => every K fun i => tcT D e dl i) false) false) false) false) false

/-- What a tested table gives. -/
structure DesOK (D : Dz) (K dl : ℕ) : Prop where
  len : D.len ≤ 64
  pos : ∀ l, 0 < D.X l
  bigA : ∀ l < D.len, D.A l < 2^(384*(K+1)) ∧ D.B l < 2^(384*(K+1))
  fldA : ∀ l < D.len, ∀ i ≤ K, fd (D.A l) i ≤ 2^86 ∧ fd (D.B l) i ≤ 2^86
  amp : ∀ i < K, ∑ l ∈ Finset.range D.len, (|(cf (D.A l) i:ℝ)|+|(cf (D.B l) i:ℝ)|) ≤ 2^84
  err : ∀ i < K, ∀ r : ℝ, 0 < r → ∀ s₁ s₀ : ℝ,
    |∑ l ∈ Finset.range D.len, ((cf (D.A l) i:ℝ)*s₁+(cf (D.B l) i:ℝ)*s₀)*((D.X l:ℝ)/(D.X l+r))-
      2^72*((nodX i:ℝ)/(nodX i+r)*((nodX i:ℝ)/(nodX i+r)*s₁+r/(nodX i+r)*s₀))| ≤
      2^72*(15/2^(dl+5)*((nodX i:ℝ)/(nodX i+r)*(|s₁|+|s₀|)))

/-- Rounded coefficients: the error of the two combinations. -/
theorem comb_err {M : ℕ} {u lam mu a b : ℕ → ℝ} {v w Eu Ew η c : ℝ} (_ : 0 ≤ v)
    (h₁ : v = ∑ l ∈ Finset.range M, lam l*u l+Eu) (h₂ : w = ∑ l ∈ Finset.range M, mu l*u l+Ew)
    (ha : ∀ l < M, |a l-(lam l-mu l)| ≤ η) (hb : ∀ l < M, |b l-mu l| ≤ η) (hu : ∀ l < M, 0 ≤ u l)
    {f : ℕ → ℝ} (hf : ∀ l < M, u l ≤ f l*v) (hη : 0 ≤ η)
    (h₃ : |Eu-Ew| ≤ c*v) (h₄ : |Ew| ≤ c*v) (s₁ s₀ : ℝ) :
    |∑ l ∈ Finset.range M, (a l*s₁+b l*s₀)*u l-((v-w)*s₁+w*s₀)| ≤ (c+η*∑ l ∈ Finset.range M, f l)*(v*(|s₁|+|s₀|)) := by
  have e : ∑ l ∈ Finset.range M, (a l*s₁+b l*s₀)*u l-((v-w)*s₁+w*s₀) =
      ∑ l ∈ Finset.range M, ((a l-(lam l-mu l))*s₁+(b l-mu l)*s₀)*u l-((Eu-Ew)*s₁+Ew*s₀) := by
    have : ∑ l ∈ Finset.range M, ((a l-(lam l-mu l))*s₁+(b l-mu l)*s₀)*u l =
        ∑ l ∈ Finset.range M, (a l*s₁+b l*s₀)*u l-(∑ l ∈ Finset.range M, lam l*u l-∑ l ∈ Finset.range M, mu l*u l)*s₁-
          (∑ l ∈ Finset.range M, mu l*u l)*s₀ := by
      rw [←Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    linear_combination (-s₁)*h₁+(s₁-s₀)*h₂
  rw [e]
  have s : |∑ l ∈ Finset.range M, ((a l-(lam l-mu l))*s₁+(b l-mu l)*s₀)*u l| ≤ (η*∑ l ∈ Finset.range M, f l)*(v*(|s₁|+|s₀|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl := Finset.mem_range.mp hl
    rw [abs_mul,abs_of_nonneg (hu l hl)]
    have p : |(a l-(lam l-mu l))*s₁+(b l-mu l)*s₀| ≤ η*(|s₁|+|s₀|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have q₁ := mul_le_mul_of_nonneg_right (ha l hl) (abs_nonneg s₁)
      have q₂ := mul_le_mul_of_nonneg_right (hb l hl) (abs_nonneg s₀)
      linarith only [q₁,q₂]
    refine (mul_le_mul p (hf l hl) (hu l hl) (by positivity)).trans (le_of_eq (by ring))
  have t : |(Eu-Ew)*s₁+Ew*s₀| ≤ c*(v*(|s₁|+|s₀|)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have q₁ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg s₁)
    have q₂ := mul_le_mul_of_nonneg_right h₄ (abs_nonneg s₀)
    linarith only [q₁,q₂]
  refine (abs_sub _ _).trans ((add_le_add s t).trans (le_of_eq (by ring)))

theorem ncond {b x : Bool} (h : cond b false x = true) : x = true := by
  cases b
  · exact h
  exact absurd h Bool.false_ne_true
theorem zn_real (a : ℤ) : (zn a:ℝ) = |(a:ℝ)| := by rw [zn_eq,abs_cast]
theorem zd_real (a b : ℕ) : ((zd a b:ℤ):ℝ) = (a:ℝ)-b := by rw [zd_sub];push_cast;rfl

/-- The coefficients of one target. -/
theorem coef_ok {Z F S S' lam q L Q a b : ℝ} (hZ : Z = 1461501637330902918203684832716283019655932542976) (hF : F = 4722366482869645213696) (hS : |Z*S-S'| ≤ 8589934592) (hL : |Z*lam-L| ≤ 134217728)
    (hQ : |Z*q-Q| ≤ 134217728) (hS' : |S'| ≤ 1606938044258990275541962092341162602522202993782792835301376) (hL' : |L| ≤ 1606938044258990275541962092341162602522202993782792835301376)
    (h₁ : |b*452312848583266388373324160190187140051835877600158453279131187530910662656-(S'*L-Z*Q)| ≤ 452312848583266388373324160190187140051835877600158453279131187530910662656) (h₂ : |(a+b)*309485009821345068724781056-L| ≤ 618970019642690137449562112) :
    |a-(F*lam-F*(S*lam-q))| ≤ 4 ∧ |b-F*(S*lam-q)| ≤ 4 := by
  have t₁ : |(Z*S-S')*L| ≤ 8589934592*1606938044258990275541962092341162602522202993782792835301376 := by rw [abs_mul];exact mul_le_mul hS hL' (abs_nonneg _) (by norm_num)
  have t₂ : |Z*S*(Z*lam-L)| ≤ (1606938044258990275541962092341162602522202993782792835301376+8589934592)*134217728 := by
    rw [abs_mul]
    refine mul_le_mul ?_ hL (abs_nonneg _) (by norm_num)
    have := abs_sub_abs_le_abs_sub (Z*S) S'
    linarith only [this,hS,hS']
  obtain ⟨a₁,b₁⟩ := abs_le.mp t₁
  obtain ⟨a₂,b₂⟩ := abs_le.mp t₂
  obtain ⟨a₃,b₃⟩ := abs_le.mp hQ
  obtain ⟨a₄,b₄⟩ := abs_le.mp h₁
  obtain ⟨a₅,b₅⟩ := abs_le.mp h₂
  obtain ⟨a₆,b₆⟩ := abs_le.mp hL
  have e : Z*Z*(S*lam-q) = (Z*S-S')*L+Z*S*(Z*lam-L)+(S'*L-Z*Q)-Z*(Z*q-Q) := by ring
  have hZZ : Z*Z = 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 := by rw [hZ];norm_num
  rw [hZZ] at e
  subst hZ
  subst hF
  have k : |b-4722366482869645213696*(S*lam-q)| ≤ 1.5 := by
    set m := S*lam-q
    set c := S'*L-1461501637330902918203684832716283019655932542976*Q
    exact abs_le.mpr ⟨by linarith only [e,a₁,a₂,b₃,a₄,b₁,b₂,a₃,b₄],by linarith only [e,a₁,a₂,b₃,a₄,b₁,b₂,a₃,b₄]⟩
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  have k' : |a+b-4722366482869645213696*lam| ≤ 2.2 := abs_le.mpr ⟨by linarith only [a₅,b₅,a₆,b₆],by linarith only [a₅,b₅,a₆,b₆]⟩
  obtain ⟨k₃,k₄⟩ := abs_le.mp k'
  exact ⟨abs_le.mpr ⟨by linarith only [k₁,k₂,k₃,k₄],by linarith only [k₁,k₂,k₃,k₄]⟩,abs_le.mpr ⟨by linarith only [k₁],by linarith only [k₂]⟩⟩

/-- Two rounded factors and a rounded quotient. -/
theorem apx {H h C c m μ Q : ℝ} (h₁ : |H-h| ≤ 1) (h₂ : |C-c| ≤ 1) (hh : |h| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232) (hc : |c| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232)
    (hm : |m| ≤ μ) (hQ : |h*c*m-Q| ≤ 1) : |H*C*m-Q| ≤ 1+118571099379011784113736688648896417641748464297615937576404566024103044751294465*μ := by
  have e : H*C*m-Q = ((H-h)*C+h*(C-c))*m+(h*c*m-Q) := by ring
  have k : |C| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232+1 := by
    have := abs_sub_abs_le_abs_sub C c
    linarith only [this,h₂,hc]
  have a₁ : |(H-h)*C| ≤ 1*(59285549689505892056868344324448208820874232148807968788202283012051522375647232+1) := by rw [abs_mul];exact mul_le_mul h₁ k (abs_nonneg _) (by norm_num)
  have a₂ : |h*(C-c)| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232*1 := by rw [abs_mul];exact mul_le_mul hh h₂ (abs_nonneg _) (by norm_num)
  have a₃ : |(H-h)*C+h*(C-c)| ≤ 118571099379011784113736688648896417641748464297615937576404566024103044751294465 := by
    have := abs_add_le ((H-h)*C) (h*(C-c))
    linarith only [this,a₁,a₂]
  have a₄ : |((H-h)*C+h*(C-c))*m| ≤ 118571099379011784113736688648896417641748464297615937576404566024103044751294465*μ := by rw [abs_mul];exact mul_le_mul a₃ hm (abs_nonneg _) (by norm_num)
  rw [e]
  have := abs_add_le (((H-h)*C+h*(C-c))*m) (h*c*m-Q)
  linarith only [this,a₄,hQ]

theorem tcT_ok {D : Dz} {dl i : ℕ} (hp : ∀ l, 0 < D.X l ∧ 0 < D.P l) (hM : D.len ≤ 64) (hj : ∀ i < D.len, ∀ j < i, D.X i < D.X j)
    (hG : ∀ r : ℝ, 0 ≤ r → |gP (fun l => (D.X l:ℝ)) (fun l => (D.P l:ℝ)) r D.len| ≤ 2)
    (h : tcT D (ezP (ctF D) (fun _ => Int.ofNat 0) D) dl i = true) :
    ∑ l ∈ Finset.range D.len, (|(cf (D.A l) i:ℝ)|+|(cf (D.B l) i:ℝ)|) ≤ 2^84 ∧ ∀ r : ℝ, 0 < r → ∀ s₁ s₀ : ℝ,
    |∑ l ∈ Finset.range D.len, ((cf (D.A l) i:ℝ)*s₁+(cf (D.B l) i:ℝ)*s₀)*((D.X l:ℝ)/(D.X l+r))-
      2^72*((nodX i:ℝ)/(nodX i+r)*((nodX i:ℝ)/(nodX i+r)*s₁+r/(nodX i+r)*s₀))| ≤
      2^72*(15/2^(dl+5)*((nodX i:ℝ)/(nodX i+r)*(|s₁|+|s₀|))) := by
  unfold tcT ckT at h
  rw [LqF_eq,QqF_eq] at h
  simp only [seqN_eq,seqZ_eq] at h
  obtain ⟨hYS,h⟩ := cond_true h
  obtain ⟨hY0,hS0⟩ := cond_true hYS
  obtain ⟨hS0,hh0⟩ := cond_true hS0
  obtain ⟨hε,h⟩ := cond_true h
  obtain ⟨hA,h⟩ := cond_true h
  have hY := Nat.le_of_ble_eq_true hY0
  have hS := Nat.le_of_ble_eq_true hS0
  have hε := Nat.le_of_ble_eq_true hε
  have hA := Nat.le_of_ble_eq_true hA
  rw [smN_eq] at hA hε
  rw [smZ_eq] at hS hε h
  have h := alE_ok _ _ _ D h
  set Y := nodX i
  set M := D.len
  set hn := prZ (fun X _ => zd Y X) D with e_hn
  set hd := prN (fun _ P => Nat.add Y P) D with e_hd
  set hq := Int.ediv (zm hn (Int.ofNat (Nat.mul Y 1461501637330902918203684832716283019655932542976))) (Int.ofNat hd) with e_hq
  set S' := ∑ l ∈ Finset.range M, Qq hq Y (D.X l) (ctF D (D.X l)) with e_S'
  have hh1 : |(hq:ℝ)| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232 := by
    rw [←zn_real]
    exact_mod_cast Nat.le_of_ble_eq_true hh0
  have hc3 : ∀ l < M, (1267650600228229401496703205376:ℝ) ≤ |(Y:ℝ)-D.X l| ∧ (D.X l:ℝ) ≤ 1048576*|(Y:ℝ)-D.X l| ∧ |((ctF D (D.X l):ℤ):ℝ)| ≤ 59285549689505892056868344324448208820874232148807968788202283012051522375647232 := by
    intro l hl
    obtain ⟨c,-⟩ := cond_true (h l hl)
    obtain ⟨c₁,c⟩ := cond_true c
    obtain ⟨c₂,c₃⟩ := cond_true c
    have c₁ := Nat.le_of_ble_eq_true c₁
    have c₂ := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    rw [←zd_real,←zn_real,←zn_real]
    exact ⟨by exact_mod_cast c₁,by exact_mod_cast c₂,by exact_mod_cast c₃⟩
  let x : ℕ → ℝ := fun l => (D.X l:ℝ)
  let ρ : ℕ → ℝ := fun l => (D.P l:ℝ)
  have hx : ∀ l, 0 < x l := fun l => Nat.cast_pos.mpr (hp l).1
  have hρ : ∀ l, 0 < ρ l := fun l => Nat.cast_pos.mpr (hp l).2
  have ht : (0:ℝ) < Y := by exact_mod_cast hY
  have xinj : ∀ l < M, ∀ m < M, D.X l = D.X m → l = m := by
    intro l hl m hm e
    rcases lt_trichotomy l m with q|q|q
    · have := hj m hm l q;omega
    · exact q
    have := hj l hl m q;omega
  have hne : ∀ l < M, (Y:ℝ) ≠ x l := by
    intro l hl e
    have := (hc3 l hl).1
    have e : (Y:ℝ) = D.X l := e
    rw [e,sub_self,abs_zero] at this
    norm_num at this
  have rn : (hn:ℝ) = ∏ l ∈ Finset.range M, ((Y:ℝ)-x l) := by
    rw [e_hn,prZ_eq]
    push_cast [zd_real]
    rfl
  have rd : (hd:ℝ) = ∏ l ∈ Finset.range M, ((Y:ℝ)+ρ l) := by
    rw [e_hd,prN_eq]
    simp only [Nat.add_eq]
    push_cast
    rfl
  have hd0 : (0:ℝ) < hd := by rw [rd];exact Finset.prod_pos fun l _ => add_pos ht (hρ l)
  have rH : hP x ρ Y M = (hn:ℝ)/hd := by rw [hP_eq,rn,rd]
  have rcn : ∀ l, ((cnF D (D.X l):ℤ):ℝ) = ∏ m ∈ Finset.range M, (x l+ρ m) := by
    intro l
    unfold cnF
    rw [prN_eq]
    simp only [Nat.add_eq,Int.ofNat_eq_natCast]
    push_cast
    rfl
  have rcd : ∀ l < M, ((cdF D (D.X l):ℤ):ℝ) = x l*∏ m ∈ Finset.range M, (if m = l then 1 else x l-x m) := by
    intro l hl
    unfold cdF
    rw [prZ_eq,zm_eq,Int.ofNat_eq_natCast]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    by_cases e : m = l
    · rw [ite_eq_left e,e,show Nat.beq (D.X l) (D.X l) = true from Nat.beq_refl _];simp
    rw [ite_eq_right e]
    have : Nat.beq (D.X m) (D.X l) = false := by
      rcases q : Nat.beq (D.X m) (D.X l) with _|_
      · rfl
      exact absurd (xinj m (Finset.mem_range.mp hm) l hl (Nat.eq_of_beq_eq_true q)) e
    rw [this]
    exact zd_real _ _
  have cd0 : ∀ l < M, ((cdF D (D.X l):ℤ):ℝ) ≠ 0 := by
    intro l hl
    rw [rcd l hl]
    refine mul_ne_zero (hx l).ne' (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
    split_ifs with e
    · exact one_ne_zero
    refine sub_ne_zero.mpr fun q => e (xinj m (Finset.mem_range.mp hm) l hl ?_)
    have q : (D.X l:ℝ) = D.X m := q
    exact_mod_cast q.symm
  have hyx : ∀ l < M, (Y:ℝ)-x l ≠ 0 := fun l hl => sub_ne_zero.mpr (hne l hl)
  have rh : |(hn:ℝ)*(Y*1461501637330902918203684832716283019655932542976)/hd-(hq:ℝ)| ≤ 1 := by
    have q := fl_ok (zm hn (Int.ofNat (Nat.mul Y 1461501637330902918203684832716283019655932542976))) (Int.ofNat hd) (by
      intro e
      have e : ((Int.ofNat hd:ℤ):ℝ) = 0 := by rw [e];exact Int.cast_zero
      exact hd0.ne' e)
    refine le_trans (le_of_eq (congrArg abs (congrArg (·-_) ?_))) q
    simp only [zm_eq,Int.ofNat_eq_natCast,Nat.mul_eq]
    push_cast
    rfl
  have rc : ∀ l < M, |((cnF D (D.X l):ℤ):ℝ)*1461501637330902918203684832716283019655932542977/((cdF D (D.X l):ℤ):ℝ)-((ctF D (D.X l):ℤ):ℝ)| ≤ 1 := by
    intro l hl
    have q := fl_ok (zm (cnF D (D.X l)) (Int.ofNat 1461501637330902918203684832716283019655932542977)) (cdF D (D.X l)) (by exact_mod_cast cd0 l hl)
    unfold ctF
    simp only [seqZ_eq]
    refine le_trans (le_of_eq (congrArg abs (congrArg (·-_) ?_))) q
    simp only [zm_eq,Int.ofNat_eq_natCast]
    push_cast
    rfl
  have rlam : ∀ l < M, 1461501637330902918203684832716283019655932542976*lamP x ρ M Y l = (hn:ℝ)*(Y*1461501637330902918203684832716283019655932542976)/hd*(((cnF D (D.X l):ℤ):ℝ)*1461501637330902918203684832716283019655932542977/((cdF D (D.X l):ℤ):ℝ))*(1/(1461501637330902918203684832716283019655932542977*((Y:ℝ)-x l))) := by
    intro l hl
    unfold lamP
    rw [rH,cP_eq x ρ l M hl,←rcn,←rcd l hl]
    have := cd0 l hl
    have := hyx l hl
    have := hd0.ne'
    field_simp
  have y0 : ∀ l < M, 0 < |(Y:ℝ)-x l| := fun l hl => abs_pos.mpr (hyx l hl)
  have rL : ∀ l < M, |1461501637330902918203684832716283019655932542976*lamP x ρ M Y l-(Lq hq Y (D.X l) (ctF D (D.X l)):ℝ)| ≤ 134217728 := by
    intro l hl
    rw [rlam l hl]
    obtain ⟨c₁,c₂,c₃⟩ := hc3 l hl
    have nz : zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zd Y (D.X l)) ≠ 0 := by
      intro e
      have e : ((zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zd Y (D.X l)):ℤ):ℝ) = 0 := by rw [e];exact Int.cast_zero
      simp only [zm_eq,Int.ofNat_eq_natCast] at e
      push_cast [zd_real] at e
      exact mul_ne_zero (by norm_num) (hyx l hl) e
    have q := fl_ok (zm hq (ctF D (D.X l))) _ nz
    have m : |1/(1461501637330902918203684832716283019655932542977*((Y:ℝ)-x l))| ≤ 1/1852673427797059126777135760139006525652319754650249024631321344126610074238976 := by
      rw [abs_div,abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1461501637330902918203684832716283019655932542977)]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have c₁ : (1267650600228229401496703205376:ℝ) ≤ |(Y:ℝ)-x l| := c₁
      linarith only [c₁]
    refine (apx rh (rc l hl) hh1 c₃ m (le_trans (le_of_eq (congrArg abs (congrArg (·-_) ?_))) q)).trans (by norm_num)
    simp only [zm_eq,Int.ofNat_eq_natCast]
    push_cast [zd_real]
    rw [mul_one_div]
  have rQ : ∀ l < M, |1461501637330902918203684832716283019655932542976*(lamP x ρ M Y l*(x l/((Y:ℝ)-x l)))-(Qq hq Y (D.X l) (ctF D (D.X l)):ℝ)| ≤ 134217728 := by
    intro l hl
    obtain ⟨c₁,c₂,c₃⟩ := hc3 l hl
    have yy := hyx l hl
    have e : 1461501637330902918203684832716283019655932542976*(lamP x ρ M Y l*(x l/((Y:ℝ)-x l))) = (hn:ℝ)*(Y*1461501637330902918203684832716283019655932542976)/hd*(((cnF D (D.X l):ℤ):ℝ)*1461501637330902918203684832716283019655932542977/((cdF D (D.X l):ℤ):ℝ))*(x l/(1461501637330902918203684832716283019655932542977*(((Y:ℝ)-x l)*((Y:ℝ)-x l)))) := by
      rw [←mul_assoc,rlam l hl,mul_assoc]
      congr 1
      rw [div_mul_div_comm,one_mul,mul_assoc]
    rw [e]
    have nz : zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zm (zd Y (D.X l)) (zd Y (D.X l))) ≠ 0 := by
      intro e
      have e : ((zm (Int.ofNat 1461501637330902918203684832716283019655932542977) (zm (zd Y (D.X l)) (zd Y (D.X l))):ℤ):ℝ) = 0 := by rw [e];exact Int.cast_zero
      simp only [zm_eq,Int.ofNat_eq_natCast] at e
      push_cast [zd_real] at e
      exact mul_ne_zero (by norm_num) (mul_ne_zero yy yy) e
    have q := fl_ok (zm (zm hq (ctF D (D.X l))) (Int.ofNat (D.X l))) _ nz
    have m : |x l/(1461501637330902918203684832716283019655932542977*(((Y:ℝ)-x l)*((Y:ℝ)-x l)))| ≤ 1/1766847064778384329583297500742918515827483896875618958121606201292619776 := by
      rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1461501637330902918203684832716283019655932542977),abs_of_pos (hx l)]
      have c₁ : (1267650600228229401496703205376:ℝ) ≤ |(Y:ℝ)-x l| := c₁
      have c₂ : x l ≤ 1048576*|(Y:ℝ)-x l| := c₂
      have p := y0 l hl
      set v := |(Y:ℝ)-x l|
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos p p)) (by norm_num)]
      have q₁ := mul_le_mul_of_nonneg_right c₁ p.le
      have q₂ := mul_pos p p
      linarith only [c₂,q₁,q₂]
    refine (apx rh (rc l hl) hh1 c₃ m (le_trans (le_of_eq (congrArg abs (congrArg (·-_) ?_))) q)).trans (by norm_num)
    simp only [zm_eq,Int.ofNat_eq_natCast]
    push_cast [zd_real]
    rw [mul_div_assoc']
  obtain ⟨S,hSd⟩ : ∃ S, S = ∑ l ∈ Finset.range M, lamP x ρ M Y l*(x l/((Y:ℝ)-x l)) := ⟨_,rfl⟩
  have rS : |1461501637330902918203684832716283019655932542976*S-(S':ℝ)| ≤ 8589934592 := by
    rw [hSd,e_S',Finset.mul_sum]
    push_cast
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl => rQ l (Finset.mem_range.mp hl)).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hM : (M:ℝ) ≤ 64 := by exact_mod_cast hM
    linarith only [hM]
  have hS1 : |(S':ℝ)| ≤ 1606938044258990275541962092341162602522202993782792835301376 := by
    rw [←zn_real]
    exact_mod_cast hS
  have co : ∀ l < M, |(cf (D.A l) i:ℝ)-(4722366482869645213696*lamP x ρ M Y l-4722366482869645213696*(S*lamP x ρ M Y l-lamP x ρ M Y l*(x l/((Y:ℝ)-x l))))| ≤ 4 ∧
      |(cf (D.B l) i:ℝ)-4722366482869645213696*(S*lamP x ρ M Y l-lamP x ρ M Y l*(x l/((Y:ℝ)-x l)))| ≤ 4 := by
    intro l hl
    have c := h l hl
    set L := Lq hq Y (D.X l) (ctF D (D.X l)) with e_L
    set Q := Qq hq Y (D.X l) (ctF D (D.X l)) with e_Q
    obtain ⟨-,c⟩ := cond_true c
    obtain ⟨c₁,c⟩ := cond_true c
    obtain ⟨c₂,c₃⟩ := cond_true c
    have c₁ := Nat.le_of_ble_eq_true c₁
    have c₂ := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    refine coef_ok (Z:=1461501637330902918203684832716283019655932542976) (F:=4722366482869645213696) (S':=(S':ℝ)) (L:=(L:ℝ)) (Q:=(Q:ℝ)) rfl rfl rS (rL l hl) (rQ l hl) hS1 ?_ ?_ ?_
    · rw [←zn_real]
      exact_mod_cast c₁
    · have c₂ : ((zn (za (za (zm (cf (D.B l) i) (Int.ofNat 452312848583266388373324160190187140051835877600158453279131187530910662657)) (zm Q (Int.ofNat 1461501637330902918203684832716283019655932542977))) (zm (Int.negSucc 0) (za (zm S' L) (za (cf (D.B l) i) Q)))):ℕ):ℝ) ≤ ((452312848583266388373324160190187140051835877600158453279131187530910662656:ℕ):ℝ) := by
        exact_mod_cast c₂
      rw [zn_real] at c₂
      simp only [zm_eq,za_eq,Int.ofNat_eq_natCast,Int.negSucc_eq] at c₂
      push_cast at c₂
      refine le_trans (le_of_eq (congrArg abs ?_)) c₂
      ring
    have c₃ : ((zn (za (zm (za (cf (D.A l) i) (cf (D.B l) i)) (Int.ofNat 309485009821345068724781057)) (zm (Int.negSucc 0) (za (za (cf (D.A l) i) (cf (D.B l) i)) L))):ℕ):ℝ) ≤ ((618970019642690137449562112:ℕ):ℝ) := by
      exact_mod_cast c₃
    rw [zn_real] at c₃
    simp only [zm_eq,za_eq,Int.ofNat_eq_natCast,Int.negSucc_eq] at c₃
    push_cast at c₃
    refine le_trans (le_of_eq (congrArg abs ?_)) c₃
    ring
  constructor
  · have hA : ((∑ l ∈ Finset.range M, Nat.add (zn (cf (D.A l) i)) (zn (cf (D.B l) i)):ℕ):ℝ) ≤ ((19342813113834066795298816:ℕ):ℝ) := by exact_mod_cast hA
    simp only [Nat.add_eq] at hA
    push_cast [zn_real] at hA
    refine hA.trans (by norm_num)
  intro r hr s₁ s₀
  have hjr : ∀ i < M, ∀ j < i, x i ≠ x j := by
    intro i hi j hj' e
    have := hj i hi j hj'
    have e : (D.X i:ℝ) = D.X j := e
    have e : D.X i = D.X j := by exact_mod_cast e
    omega
  have I₁ := interp hx hρ hr M hjr Y ht hne
  have I₂ := interp_two hx hρ hr hjr ht hne hSd
  have G := hG r hr.le
  change |gP x ρ r M| ≤ 2 at G
  set g := gP x ρ r M
  set H := hP x ρ Y M
  have hYr : (0:ℝ) < Y+r := add_pos ht hr
  set u := (Y:ℝ)/(Y+r) with e_u
  have hu0 : 0 < u := div_pos ht hYr
  have hu1 : r/(Y+r) = 1-u := by rw [e_u,eq_sub_iff_add_eq,←add_div,add_comm r,div_self hYr.ne']
  have hu2 : u < 1 := by rw [e_u,div_lt_one hYr];linarith only [hr]
  rw [hu1] at I₂ ⊢
  have hgH : |g*H| ≤ 2*|H| := by rw [abs_mul];exact mul_le_mul_of_nonneg_right G (abs_nonneg _)
  have w₁ : |g*H*(u*(1-u)+S*u)| ≤ 2*|H| * ((1+|S|)*u) := by
    rw [abs_mul]
    refine mul_le_mul hgH ?_ (abs_nonneg _) (by positivity)
    have : |u*(1-u)+S*u| ≤ |u*(1-u)|+|S*u| := abs_add_le _ _
    rw [abs_mul S u,abs_of_pos hu0,abs_of_nonneg (mul_nonneg hu0.le (by linarith only [hu2]))] at this
    have q := mul_pos hu0 hu0
    linarith only [this,q]
  have w₂ : |g*H*u-g*H*(u*(1-u)+S*u)| ≤ 2*|H| * ((1+|S|)*u) := by
    rw [show g*H*u-g*H*(u*(1-u)+S*u) = g*H*(u*u-S*u) by ring,abs_mul]
    refine mul_le_mul hgH ?_ (abs_nonneg _) (by positivity)
    have : |u*u-S*u| ≤ |u*u|+|S*u| := abs_sub _ _
    rw [abs_mul S u,abs_of_pos hu0,abs_of_nonneg (mul_nonneg hu0.le hu0.le)] at this
    have q := mul_lt_mul_of_pos_left hu2 hu0
    linarith only [this,q]
  have C := comb_err (M:=M) (u:=fun l => x l/(x l+r)) (lam:=fun l => 4722366482869645213696*lamP x ρ M Y l)
    (mu:=fun l => 4722366482869645213696*(S*lamP x ρ M Y l-lamP x ρ M Y l*(x l/((Y:ℝ)-x l)))) (a:=fun l => (cf (D.A l) i:ℝ)) (b:=fun l => (cf (D.B l) i:ℝ))
    (v:=4722366482869645213696*u) (w:=4722366482869645213696*(u*(1-u))) (Eu:=4722366482869645213696*(g*H*u)) (Ew:=4722366482869645213696*(g*H*(u*(1-u)+S*u))) (η:=4) (c:=2*|H| * (1+|S|)) (by positivity)
    (by refine (congrArg (4722366482869645213696*·) I₁).trans ?_;rw [mul_add,Finset.mul_sum];congr 1;exact Finset.sum_congr rfl fun l _ => by ring)
    (by refine (congrArg (4722366482869645213696*·) I₂).trans ?_;rw [mul_add,Finset.mul_sum];congr 1;exact Finset.sum_congr rfl fun l _ => by ring)
    (fun l hl => (co l hl).1) (fun l hl => (co l hl).2) (fun l _ => (div_pos (hx l) (add_pos (hx l) hr)).le)
    (f:=fun l => (1+x l/Y)/4722366482869645213696) (fun l _ => by
      have p := hx l
      rw [e_u,show (1+x l/Y)/4722366482869645213696*(4722366482869645213696*((Y:ℝ)/(Y+r))) = (1+x l/Y)*((Y:ℝ)/(Y+r)) by ring,
        show (1+x l/Y)*((Y:ℝ)/(Y+r)) = (Y+x l)/(Y+r) by field_simp,div_le_div_iff₀ (add_pos p hr) hYr]
      have q₁ := mul_pos p p
      have q₂ := mul_pos ht hr
      linarith only [q₁,q₂]) (by norm_num)
    (by rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4722366482869645213696)]
        refine (mul_le_mul_of_nonneg_left w₂ (by norm_num)).trans (le_of_eq (by ring)))
    (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4722366482869645213696)]
        refine (mul_le_mul_of_nonneg_left w₁ (by norm_num)).trans (le_of_eq (by ring))) s₁ s₀
  have cc : 2*|H| * (1+|S|)+4*∑ l ∈ Finset.range M, (1+x l/Y)/4722366482869645213696 ≤ 15/2^(dl+5) := by
    have hε : (((zn hn*(2923003274661805836407369665432566039311865085952+zn S')*(2361183241434822606848*Y)+hd*1461501637330902918203684832716283019655932542976*∑ l ∈ Finset.range M, (Y+D.X l))*2^(dl+5):ℕ):ℝ) ≤
      ((15*(hd*1461501637330902918203684832716283019655932542976)*(1180591620717411303424*Y):ℕ):ℝ) := by exact_mod_cast hε
    push_cast [zn_real] at hε
    have s1 : 1+|S| ≤ (2923003274661805836407369665432566039311865085952+|(S':ℝ)|)/1461501637330902918203684832716283019655932542976 := by
      rw [le_div_iff₀ (by norm_num)]
      have q := abs_sub_abs_le_abs_sub (1461501637330902918203684832716283019655932542976*S) (S':ℝ)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1461501637330902918203684832716283019655932542976)] at q
      linarith only [q,rS]
    have eH : |H| = |(hn:ℝ)|/hd := by rw [rH,abs_div,abs_of_pos hd0]
    have pw : (0:ℝ) < 2^(dl+5) := by positivity
    have e2 : ∑ l ∈ Finset.range M, (1+x l/Y)/4722366482869645213696 = (∑ l ∈ Finset.range M, ((Y:ℝ)+D.X l))/(4722366482869645213696*Y) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (1+x l/Y)/4722366482869645213696 = ((Y:ℝ)+x l)/(4722366482869645213696*Y)
      field_simp
    rw [eH,e2]
    have a₁ : 2*(|(hn:ℝ)|/hd)*(1+|S|) ≤ 2*(|(hn:ℝ)|/hd)*((2923003274661805836407369665432566039311865085952+|(S':ℝ)|)/1461501637330902918203684832716283019655932542976) := mul_le_mul_of_nonneg_left s1 (by positivity)
    refine (add_le_add_left a₁ _).trans ?_
    rw [le_div_iff₀ pw]
    set SX := ∑ l ∈ Finset.range M, ((Y:ℝ)+D.X l)
    have e3 : (2*(|(hn:ℝ)|/hd)*((2923003274661805836407369665432566039311865085952+|(S':ℝ)|)/1461501637330902918203684832716283019655932542976)+4*(SX/(4722366482869645213696*Y)))*2^(dl+5) =
        ((|(hn:ℝ)| * (2923003274661805836407369665432566039311865085952+|(S':ℝ)|)*(2361183241434822606848*Y)+hd*1461501637330902918203684832716283019655932542976*SX)*2^(dl+5))/(hd*1461501637330902918203684832716283019655932542976*(1180591620717411303424*Y)) := by
      field_simp
      ring
    rw [e3,div_le_iff₀ (by positivity)]
    linarith only [hε]
  have v0 : 0 ≤ 4722366482869645213696*u*(|s₁|+|s₀|) := by positivity
  have C2 := C.trans (mul_le_mul_of_nonneg_right cc v0)
  rw [show (2:ℝ)^72 = 4722366482869645213696 by norm_num]
  refine le_trans (le_of_eq (congrArg abs ?_)) (C2.trans (le_of_eq (by ring)))
  congr 1
  ring
theorem des_ok {D : Dz} {K dl : ℕ} {g : List ℕ} (h : desT D K dl g = true) : DesOK D K dl := by
  unfold desT at h
  obtain ⟨h₁,h⟩ := cond_true h
  obtain ⟨h₂,h⟩ := cond_true h
  obtain ⟨h₃,h⟩ := cond_true h
  obtain ⟨h₄,h⟩ := cond_true h
  obtain ⟨h₅,h⟩ := cond_true h
  rw [ezK_eq] at h
  have hp := D.X_pos h₂
  have hM : D.len ≤ 64 := by
    have q := Nat.le_of_ble_eq_true h₁
    rw [prN_eq,Finset.prod_const,Finset.card_range] at q
    exact (Nat.pow_le_pow_iff_right (a:=2) (by norm_num)).mp (q.trans (by norm_num))
  have f := alD_ok _ D h₅
  have fl : ∀ l < D.len, (D.A l < 2^(384*(K+1)) ∧ D.B l < 2^(384*(K+1))) ∧ ∀ i ≤ K, fd (D.A l) i ≤ 2^86 ∧ fd (D.B l) i ≤ 2^86 := by
    intro l hl
    have q := f l hl
    simp only [seqN_eq] at q
    obtain ⟨q₁,q⟩ := cond_true q
    obtain ⟨q₂,q⟩ := cond_true q
    refine ⟨⟨Nat.le_of_ble_eq_true q₁,Nat.le_of_ble_eq_true q₂⟩,fun i hi => ?_⟩
    obtain ⟨q₃,q₄⟩ := cond_true (every_ok q i (Nat.lt_succ_of_le hi))
    exact ⟨(Nat.le_of_ble_eq_true q₃).trans (by norm_num),(Nat.le_of_ble_eq_true q₄).trans (by norm_num)⟩
  have hG : ∀ r : ℝ, 0 ≤ r → |gP (fun l => (D.X l:ℝ)) (fun l => (D.P l:ℝ)) r D.len| ≤ 2 := fun r hr =>
    gAll_ok hp g 0 h₄ r (by rw [Nat.cast_zero];exact hr)
  have t := fun i hi => tcT_ok hp hM (decD_ok D h₃) hG (every_ok h i hi)
  exact ⟨hM,fun l => (hp l).1,fun l hl => (fl l hl).1,fun l hl => (fl l hl).2,fun i hi => (t i hi).1,fun i hi => (t i hi).2⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColRel -/
@[expose] public section

/-! E.17, force columns: every slot of an ordinate against its slot 13, and the weights at a nearby node. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Real (exp)
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option exponentiation.threshold 1000

/-- Slot without its offset. -/
def sg (R : ℕ) (G Z : ℤ) (x : Bool) (j : ℕ) : ℝ := (slotZS R G Z x j:ℝ)-BIAS

theorem cd_gt (n d : ℕ) (hd : 0 < d) : (n:ℝ) ≤ (cdN n d:ℝ)*d := by
  have := cdN_ok n hd
  rwa [div_le_iff₀ (by exact_mod_cast hd)] at this
theorem cd_le (n d : ℕ) (_ : 0 < d) : ((cdN n d:ℕ):ℝ) ≤ (n:ℝ)/d+1 := by
  unfold cdN
  push_cast
  exact add_le_add_left Nat.cast_div_le _

structure Rel (s : ℕ → ℝ) : Prop where
  p13 : 0 ≤ s 13
  p10 : 0 ≤ s 10
  p11 : 0 ≤ s 11
  p12 : 0 ≤ s 12
  r1 : |s 1| ≤ 3*s 13
  r10 : s 10 ≤ s 13
  r11 : s 11 ≤ 100*s 13
  r12 : s 12 ≤ 100*s 13
  rL : 480*|s 2|+80*|s 3|+10*|s 4|+|s 0| ≤ 163300*s 13
  rR : 480*|s 6|+80*|s 7|+10*|s 8|+|s 9| ≤ 7973000*s 13

/-- Pure numbers behind the relations. -/
theorem rel_nums {T P Pm dP e θ mid VL dL VR dR WL WR ck ds dl dr : ℝ} (hT : T = 1180591620717411303449) (hP : 0 ≤ P) (hdP : 0 ≤ dP)
    (hPm : Pm = P+dP) (he : 0 ≤ e) (hθ : 0 ≤ θ) (hm : 0 ≤ mid) (h₁ : 0 ≤ VL) (h₂ : 0 ≤ dL) (h₃ : 0 ≤ VR) (h₄ : 0 ≤ dR)
    (hWL : WL*16777216 ≤ VL*15000000000000000000) (hWR : WR*16777216 ≤ VR*48000000000000000000000000)
    (hc : ∃ c₁ c₂, ck = c₁+c₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ (16777216+e)*Pm ≤ c₁*50000000 ∧ ds ≤ c₁ ∧ 102*((mid+θ)*(VL+dL+(VR+dR))) ≤ c₂*335544320000)
    (hl : dl ≤ (θ*VL+(mid+θ)*dL)/33554432+1) (hr : dr ≤ (θ*VR+(mid+θ)*dR)/33554432+1) :
    P ≤ 3*ck ∧ ds ≤ ck ∧ dl ≤ 100*ck ∧ dr ≤ 100*ck ∧ mid*(65536*WL) ≤ 163300*T*ck ∧ mid*WR ≤ 7973000*T*ck := by
  obtain ⟨c₁,c₂,rfl,a₁,a₂,a₃,a₄,a₅⟩ := hc
  have m₁ := mul_nonneg hm h₁
  have m₂ := mul_nonneg hm h₂
  have m₃ := mul_nonneg hm h₃
  have m₄ := mul_nonneg hm h₄
  have t₁ := mul_nonneg hθ h₁
  have t₂ := mul_nonneg hθ h₂
  have t₃ := mul_nonneg hθ h₃
  have t₄ := mul_nonneg hθ h₄
  have p₁ := mul_nonneg he hP
  have p₂ := mul_nonneg he hdP
  have b₁ := mul_le_mul_of_nonneg_left hWL hm
  have b₂ := mul_le_mul_of_nonneg_left hWR hm
  subst hPm
  subst hT
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith only [a₁,a₂,a₃,a₄,a₅,m₁,m₂,m₃,m₄,t₁,t₂,t₃,t₄,p₁,p₂,b₁,b₂,hl,hr,hP,hdP]

theorem lift_sub {c : ℤ} (h : 1 ≤ lift c) : (lift c:ℝ)-BIAS = (c:ℝ) := by rw [lift_real h];ring

theorem rel_ok {R : ℕ} {G Z : ℤ} {x : Bool} (h : InRange (slotZS R G Z x)) : Rel (sg R G Z x) := by
  set S := ordS G Z
  set a := capF Z.natAbs
  set b := capF ((S.natAbs+R)/20+1)
  have T0 : (0:ℝ) < T70 := by rw [T70_real];norm_num
  have hs : ∀ j, sg R G Z x j = (slotP R G Z S a b x j:ℝ)-BIAS := fun j => rfl
  set e := eP R S x
  set θ := thN a b e
  set mid := midN a b
  have e1 : sg R G Z x 1 = (Pz G Z S:ℝ)*T70 := by
    refine (lift_sub (c:=Pz G Z S*(T70:ℤ)) (h 1 (by norm_num)).1).trans ?_;push_cast;ring
  have e2 : sg R G Z x 2 = (mid:ℝ)*((Lz G Z S (bl x) 0:ℝ)*8192000000) := by
    refine (lift_sub (c:=(mid:ℤ)*(Lz G Z S (bl x) 0*8192000000)) (h 2 (by norm_num)).1).trans ?_;push_cast;ring
  have e3 : sg R G Z x 3 = (mid:ℝ)*((Lz G Z S (bl x) 1:ℝ)*163840000) := by
    refine (lift_sub (c:=(mid:ℤ)*(Lz G Z S (bl x) 1*163840000)) (h 3 (by norm_num)).1).trans ?_;push_cast;ring
  have e4 : sg R G Z x 4 = (mid:ℝ)*((Lz G Z S (bl x) 2:ℝ)*3276800) := by
    refine (lift_sub (c:=(mid:ℤ)*(Lz G Z S (bl x) 2*3276800)) (h 4 (by norm_num)).1).trans ?_;push_cast;ring
  have e0 : sg R G Z x 0 = (mid:ℝ)*((Lz G Z S (bl x) 3:ℝ)*65536) := by
    refine (lift_sub (c:=(mid:ℤ)*(Lz G Z S (bl x) 3*65536)) (h 0 (by norm_num)).1).trans ?_;push_cast;ring
  have e6 : sg R G Z x 6 = (mid:ℝ)*((Rz G Z S (br x) 0:ℝ)*1000000000) := by
    refine (lift_sub (c:=(mid:ℤ)*(Rz G Z S (br x) 0*1000000000)) (h 6 (by norm_num)).1).trans ?_;push_cast;ring
  have e7 : sg R G Z x 7 = (mid:ℝ)*((Rz G Z S (br x) 1:ℝ)*1000000) := by
    refine (lift_sub (c:=(mid:ℤ)*(Rz G Z S (br x) 1*1000000)) (h 7 (by norm_num)).1).trans ?_;push_cast;ring
  have e8 : sg R G Z x 8 = (mid:ℝ)*((Rz G Z S (br x) 2:ℝ)*1000) := by
    refine (lift_sub (c:=(mid:ℤ)*(Rz G Z S (br x) 2*1000)) (h 8 (by norm_num)).1).trans ?_;push_cast;ring
  have e9 : sg R G Z x 9 = (mid:ℝ)*(Rz G Z S (br x) 3:ℝ) := by
    refine (lift_sub (c:=(mid:ℤ)*(Rz G Z S (br x) 3*1)) (h 9 (by norm_num)).1).trans ?_;push_cast;ring
  have nn : ∀ n : ℕ, ((n*T70+BIAS:ℕ):ℝ)-BIAS = (n:ℝ)*T70 := fun n => by push_cast;ring
  have e10 : sg R G Z x 10 = (dsN R G Z S e:ℝ)*T70 := nn _
  have e11 : sg R G Z x 11 = (ddN a b θ (VL G Z S (bl x)) (dL R G Z S a b (bl x)):ℝ)*T70 := nn _
  have e12 : sg R G Z x 12 = (ddN a b θ (VR G Z S (br x)) (dR R G Z S a b (br x)):ℝ)*T70 := nn _
  have e13 : sg R G Z x 13 = (ckN R G Z S a b e θ (VL G Z S (bl x)) (dL R G Z S a b (bl x)) (VR G Z S (br x)) (dR R G Z S a b (br x)):ℝ)*T70 := nn _
  set Vl := VL G Z S (bl x) with e_Vl
  set Vr := VR G Z S (br x) with e_Vr
  set Dl := dL R G Z S a b (bl x)
  set Dr := dR R G Z S a b (br x)
  set ck := ckN R G Z S a b e θ Vl Dl Vr Dr with e_ck
  have one : ∀ n d : ℕ, (1:ℝ) ≤ (cdN n d:ℕ) := fun n d => by unfold cdN;exact_mod_cast Nat.le_add_left _ _
  have K := rel_nums (T:=(T70:ℝ)) (P:=|(Pz G Z S:ℝ)|) (Pm:=(Pm R G Z S:ℝ)) (dP:=(dPz R G Z S:ℝ)) (e:=(e:ℝ)) (θ:=(θ:ℝ)) (mid:=(mid:ℝ)) (VL:=(Vl:ℝ)) (dL:=(Dl:ℝ))
    (VR:=(Vr:ℝ)) (dR:=(Dr:ℝ)) (WL:=((wL fun i => (Lz G Z S (bl x) i).natAbs:ℕ):ℝ)) (WR:=((wR fun i => (Rz G Z S (br x) i).natAbs:ℕ):ℝ)) (ck:=(ck:ℝ))
    (ds:=(dsN R G Z S e:ℝ)) (dl:=(ddN a b θ Vl Dl:ℝ)) (dr:=(ddN a b θ Vr Dr:ℝ)) T70_real (abs_nonneg _) (Nat.cast_nonneg _)
    (by unfold Pm;push_cast [abs_cast];ring) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by have := cd_gt ((wL fun i => (Lz G Z S (bl x) i).natAbs)*16777216) 15000000000000000000 (by norm_num)
        push_cast at this ⊢
        exact this)
    (by have := cd_gt ((wR fun i => (Rz G Z S (br x) i).natAbs)*16777216) 48000000000000000000000000 (by norm_num)
        push_cast at this ⊢
        exact this)
    ⟨(cdN ((16777216+e)*Pm R G Z S) 50000000:ℕ),(cdN (102*((mid+θ)*(Vl+Dl+(Vr+Dr)))) 335544320000:ℕ),by rw [e_ck];unfold ckN;push_cast;rfl,one _ _,one _ _,
      by have := cd_gt ((16777216+e)*Pm R G Z S) 50000000 (by norm_num)
         push_cast at this ⊢
         exact this,
      by have : dsN R G Z S e ≤ cdN ((16777216+e)*Pm R G Z S) 50000000 := by
           unfold dsN cdN
           refine Nat.add_le_add_right (Nat.div_le_div_right ?_) 1
           unfold Pm
           rw [Nat.mul_add]
           exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
         exact_mod_cast this,
      by have := cd_gt (102*((mid+θ)*(Vl+Dl+(Vr+Dr)))) 335544320000 (by norm_num)
         push_cast at this ⊢
         exact this⟩
    (by have := cd_le (θ*Vl+(mid+θ)*Dl) 33554432 (by norm_num)
        push_cast at this
        exact this)
    (by have := cd_le (θ*Vr+(mid+θ)*Dr) 33554432 (by norm_num)
        push_cast at this
        exact this)
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩ := K
  have mm := fun {x y : ℝ} (h : x ≤ y) => mul_le_mul_of_nonneg_right h T0.le
  have hm : (0:ℝ) ≤ mid := Nat.cast_nonneg _
  refine ⟨by rw [e13];positivity,by rw [e10];positivity,by rw [e11];positivity,by rw [e12];positivity,?_,?_,?_,?_,?_,?_⟩
  · rw [e1,e13,abs_mul,abs_of_pos T0]
    exact (mm k₁).trans (le_of_eq (by ring))
  · rw [e10,e13];exact mm k₂
  · rw [e11,e13];exact (mm k₃).trans (le_of_eq (by ring))
  · rw [e12,e13];exact (mm k₄).trans (le_of_eq (by ring))
  · rw [e2,e3,e4,e0,e13]
    simp only [abs_mul,abs_of_nonneg hm]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 8192000000),abs_of_pos (by norm_num : (0:ℝ) < 163840000),abs_of_pos (by norm_num : (0:ℝ) < 3276800),
      abs_of_pos (by norm_num : (0:ℝ) < 65536)]
    refine le_trans (le_of_eq ?_) (k₅.trans (le_of_eq (by ring)))
    unfold wL
    push_cast [abs_cast]
    ring
  rw [e6,e7,e8,e9,e13]
  simp only [abs_mul,abs_of_nonneg hm]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1000000000),abs_of_pos (by norm_num : (0:ℝ) < 1000000),abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  refine le_trans (le_of_eq ?_) (k₆.trans (le_of_eq (by ring)))
  unfold wR
  push_cast [abs_cast]
  ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColErr -/
@[expose] public section

/-! E.17, force columns: errors of the interpolated sums. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Real (exp)
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option exponentiation.threshold 1000

theorem comb_sum {M m : ℕ} {al be X q ρ σ₁ σ₀ v w : ℕ → ℝ} {h : ℕ → ℕ → ℝ} {F ε B Am : ℝ} (hB : 0 ≤ B)
    (hh : ∀ l < M, ∀ c < m, |h l c-q c*(X l/(X l+ρ c))| ≤ 1) (ham : ∑ l ∈ Finset.range M, (|al l|+|be l|) ≤ Am)
    (hσ : ∀ c < m, |σ₁ c| ≤ B ∧ |σ₀ c| ≤ B) (hq : ∀ c < m, 0 ≤ q c)
    (herr : ∀ c < m, |∑ l ∈ Finset.range M, (al l*σ₁ c+be l*σ₀ c)*(X l/(X l+ρ c))-F*(v c*(v c*σ₁ c+w c*σ₀ c))| ≤
      F*(ε*(v c*(|σ₁ c|+|σ₀ c|)))) :
    |∑ l ∈ Finset.range M, ∑ c ∈ Finset.range m, h l c*(al l*σ₁ c+be l*σ₀ c)-F*∑ c ∈ Finset.range m, q c*(v c*(v c*σ₁ c+w c*σ₀ c))| ≤
      F*(ε*∑ c ∈ Finset.range m, q c*(v c*(|σ₁ c|+|σ₀ c|)))+m*(B*Am) := by
  rw [Finset.sum_comm,Finset.mul_sum,←Finset.sum_sub_distrib]
  have step : ∀ c ∈ Finset.range m, |∑ l ∈ Finset.range M, h l c*(al l*σ₁ c+be l*σ₀ c)-F*(q c*(v c*(v c*σ₁ c+w c*σ₀ c)))| ≤
      F*(ε*(q c*(v c*(|σ₁ c|+|σ₀ c|))))+B*Am := by
    intro c hc
    have hc := Finset.mem_range.mp hc
    obtain ⟨b₁,b₀⟩ := hσ c hc
    have e : ∑ l ∈ Finset.range M, h l c*(al l*σ₁ c+be l*σ₀ c)-F*(q c*(v c*(v c*σ₁ c+w c*σ₀ c))) =
        ∑ l ∈ Finset.range M, (h l c-q c*(X l/(X l+ρ c)))*(al l*σ₁ c+be l*σ₀ c)+
        q c*(∑ l ∈ Finset.range M, (al l*σ₁ c+be l*σ₀ c)*(X l/(X l+ρ c))-F*(v c*(v c*σ₁ c+w c*σ₀ c))) := by
      rw [mul_sub,Finset.mul_sum,←add_sub_assoc,←Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun l _ => by ring
      ring
    have a₁ : |∑ l ∈ Finset.range M, (h l c-q c*(X l/(X l+ρ c)))*(al l*σ₁ c+be l*σ₀ c)| ≤ B*Am := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ham hB))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [abs_mul]
      have q₁ : |al l*σ₁ c+be l*σ₀ c| ≤ B*(|al l|+|be l|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        have := mul_le_mul_of_nonneg_left b₁ (abs_nonneg (al l))
        have := mul_le_mul_of_nonneg_left b₀ (abs_nonneg (be l))
        linarith
      have := mul_le_mul (hh l (Finset.mem_range.mp hl) c hc) q₁ (abs_nonneg _) (by norm_num)
      linarith only [this]
    have a₂ : |q c*(∑ l ∈ Finset.range M, (al l*σ₁ c+be l*σ₀ c)*(X l/(X l+ρ c))-F*(v c*(v c*σ₁ c+w c*σ₀ c)))| ≤
        F*(ε*(q c*(v c*(|σ₁ c|+|σ₀ c|)))) := by
      rw [abs_mul,abs_of_nonneg (hq c hc)]
      exact (mul_le_mul_of_nonneg_left (herr c hc) (hq c hc)).trans (le_of_eq (by ring))
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [a₁,a₂]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.mul_sum,Finset.mul_sum]

/-- A relative change of the first argument. -/
theorem W_rel {a a' b κ : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (h : |a'-a| ≤ κ*a') :
    |W1 a' b-W1 a b| ≤ 2*κ*(b*(a'/(a'+b))) ∧ |W0 a' b-W0 a b| ≤ 2*κ*(b*(a'/(a'+b))) := by
  obtain ⟨x₀,x₁⟩ := frac_le ha hb
  obtain ⟨y₀,y₁⟩ := frac_le ha' hb
  obtain ⟨u₀,u₁⟩ := frac_le hb ha
  have h₁ : W1 a' b-W1 a b = (a'-a)*((b/(b+a))*(b/(b+a'))*(a/(a+b)+a'/(a'+b))) := by
    unfold W1;field_simp;try ring
  have h₀ : W0 a' b-W0 a b = (a'-a)*((b/(b+a))*(b/(b+a'))*(1-(a/(a+b)+a'/(a'+b)))) := by
    unfold W0;field_simp;try ring
  have v₀ : 0 ≤ b/(b+a') := by positivity
  have e : b*(a'/(a'+b)) = a'*(b/(b+a')) := by rw [add_comm b a'];ring
  have k0 : 0 ≤ κ*a' := (abs_nonneg _).trans h
  have key : ∀ z : ℝ, |z| ≤ 2 → |(a'-a)*((b/(b+a))*(b/(b+a'))*z)| ≤ 2*κ*(b*(a'/(a'+b))) := by
    intro z hz
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg u₀,abs_of_nonneg v₀,e]
    have q₁ : b/(b+a)*(b/(b+a'))*|z| ≤ 1*(b/(b+a'))*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right u₁ v₀) hz (abs_nonneg _) (by positivity)
    refine (mul_le_mul h q₁ (by positivity) k0).trans (le_of_eq (by ring))
  rw [h₁,h₀]
  exact ⟨key _ (abs_le.mpr ⟨by linarith only [x₀,y₀],by linarith only [x₁,y₁]⟩),
    key _ (abs_le.mpr ⟨by linarith only [x₁,y₁],by linarith only [x₀,y₀]⟩)⟩

theorem cell_move {p q : ℕ} {t t' x y κ : ℝ} (hp : Near p x) (hq : Near q y) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (ht9 : t ≤ 9000000)
    (ht' : 0 < t') (hκ : |t'-t| ≤ κ*t') (s₁ s₀ : ℝ) :
    |q*(t'*p/(t'*p+q)*(t'*p/(t'*p+q)*s₁+q/(t'*p+q)*s₀))-340282366920938463463374607431768211456*(W1 (t*x) y*s₁+W0 (t*x) y*s₀)| ≤
      2*κ*(q*(t'*p/(t'*p+q)*(|s₁|+|s₀|)))+1153000000*(|s₁|+|s₀|) := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp.1
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.1
  have a₁ : 0 < t'*p := mul_pos ht' hpr
  have a₂ : 0 < t*p := mul_pos ht hpr
  obtain ⟨r₁,r₀⟩ := W_rel a₂ a₁ hqr (κ:=κ) (by
    rw [←sub_mul,abs_mul,abs_of_pos hpr]
    exact (mul_le_mul_of_nonneg_right hκ hpr.le).trans (le_of_eq (by ring)))
  have d : |t*p-340282366920938463463374607431768211456*(t*x)| ≤ 9000000*128 := by
    rw [show t*p-340282366920938463463374607431768211456*(t*x) = t*(p-340282366920938463463374607431768211456*x) by ring,abs_mul,abs_of_pos ht]
    exact mul_le_mul ht9 hp.2 (abs_nonneg _) (by norm_num)
  obtain ⟨g₁,g₀⟩ := W_move (a':=340282366920938463463374607431768211456*(t*x)) (b':=340282366920938463463374607431768211456*y) a₂ (by positivity) hqr (by positivity) d hq.2
  obtain ⟨c₁,c₀⟩ := W_scale (c:=340282366920938463463374607431768211456) (a:=t*x) (b:=y) (by norm_num)
  rw [c₁] at g₁
  rw [c₀] at g₀
  have e₁ : W1 (t'*p) q = q*(t'*p/(t'*p+q)*(t'*p/(t'*p+q))) := by unfold W1;field_simp
  have e₀ : W0 (t'*p) q = q*(t'*p/(t'*p+q)*(q/(t'*p+q))) := by unfold W0;field_simp
  have f₁ := (abs_sub_le (W1 (t'*p) q) _ _).trans (add_le_add r₁ g₁)
  have f₀ := (abs_sub_le (W0 (t'*p) q) _ _).trans (add_le_add r₀ g₀)
  rw [e₁] at f₁
  rw [e₀] at f₀
  set v := t'*p/(t'*p+q)
  set w := (q:ℝ)/(t'*p+q)
  have e : q*(v*(v*s₁+w*s₀))-340282366920938463463374607431768211456*(W1 (t*x) y*s₁+W0 (t*x) y*s₀) =
      (q*(v*v)-340282366920938463463374607431768211456*W1 (t*x) y)*s₁+(q*(v*w)-340282366920938463463374607431768211456*W0 (t*x) y)*s₀ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have z₁ := mul_le_mul_of_nonneg_right f₁ (abs_nonneg s₁)
  have z₀ := mul_le_mul_of_nonneg_right f₀ (abs_nonneg s₀)
  have := abs_nonneg s₁
  have := abs_nonneg s₀
  linarith
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColQ -/
@[expose] public section

/-! E.17, force columns: the test of a block with interpolation in the nodes (definitions, plain forms). -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Rc
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 5000

/-- Ordinates with `s = p q`, `r = 2^256 q` and both packed numbers in one. -/
inductive Pq
  | nil
  | one (p s r K : ℕ) (t : Pq)
  | many (p0 s0 r0 K0 p1 s1 r1 K1 p2 s2 r2 K2 p3 s3 r3 K3 p4 s4 r4 K4 p5 s5 r5 K5 p6 s6 r6 K6 p7 s7 r7 K7 : ℕ) (t : Pq)
def convK (l : Pk) : (Pq → Bool) → Bool :=
  Pk.rec (motive := fun _ => (Pq → Bool) → Bool) (fun k => k .nil)
    (fun p q K D _ ih k => ih fun l => seqN (Nat.mul p q) fun s => seqN (Nat.shiftLeft q 256) fun r => seqN (Nat.add (Nat.shiftLeft K 4032) D) fun K => k (.one p s r K l))
    (fun p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 _ ih k => ih fun l => seqN (Nat.mul p0 q0) fun s0 => seqN (Nat.shiftLeft q0 256) fun r0 => seqN (Nat.add (Nat.shiftLeft K0 4032) D0) fun K0 => seqN (Nat.mul p1 q1) fun s1 => seqN (Nat.shiftLeft q1 256) fun r1 => seqN (Nat.add (Nat.shiftLeft K1 4032) D1) fun K1 => seqN (Nat.mul p2 q2) fun s2 => seqN (Nat.shiftLeft q2 256) fun r2 => seqN (Nat.add (Nat.shiftLeft K2 4032) D2) fun K2 => seqN (Nat.mul p3 q3) fun s3 => seqN (Nat.shiftLeft q3 256) fun r3 => seqN (Nat.add (Nat.shiftLeft K3 4032) D3) fun K3 => seqN (Nat.mul p4 q4) fun s4 => seqN (Nat.shiftLeft q4 256) fun r4 => seqN (Nat.add (Nat.shiftLeft K4 4032) D4) fun K4 => seqN (Nat.mul p5 q5) fun s5 => seqN (Nat.shiftLeft q5 256) fun r5 => seqN (Nat.add (Nat.shiftLeft K5 4032) D5) fun K5 => seqN (Nat.mul p6 q6) fun s6 => seqN (Nat.shiftLeft q6 256) fun r6 => seqN (Nat.add (Nat.shiftLeft K6 4032) D6) fun K6 => seqN (Nat.mul p7 q7) fun s7 => seqN (Nat.shiftLeft q7 256) fun r7 => seqN (Nat.add (Nat.shiftLeft K7 4032) D7) fun K7 => k (.many p0 s0 r0 K0 p1 s1 r1 K1 p2 s2 r2 K2 p3 s3 r3 K3 p4 s4 r4 K4 p5 s5 r5 K5 p6 s6 r6 K6 p7 s7 r7 K7 l)) l
/-- The packed sum with the total weight at the node `e/2^256`. -/
def foldQ (e : ℕ) (l : Pq) : ℕ :=
  Pq.rec (motive := fun _ => ℕ) 0 (fun p0 s0 r0 K0 _ ih => (Nat.add ih (Nat.mul K0 (Nat.div (Nat.mul e s0) (Nat.add (Nat.mul e p0) r0)))))
    (fun p0 s0 r0 K0 p1 s1 r1 K1 p2 s2 r2 K2 p3 s3 r3 K3 p4 s4 r4 K4 p5 s5 r5 K5 p6 s6 r6 K6 p7 s7 r7 K7 _ ih => (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add ih (Nat.mul K0 (Nat.div (Nat.mul e s0) (Nat.add (Nat.mul e p0) r0)))) (Nat.mul K1 (Nat.div (Nat.mul e s1) (Nat.add (Nat.mul e p1) r1)))) (Nat.mul K2 (Nat.div (Nat.mul e s2) (Nat.add (Nat.mul e p2) r2)))) (Nat.mul K3 (Nat.div (Nat.mul e s3) (Nat.add (Nat.mul e p3) r3)))) (Nat.mul K4 (Nat.div (Nat.mul e s4) (Nat.add (Nat.mul e p4) r4)))) (Nat.mul K5 (Nat.div (Nat.mul e s5) (Nat.add (Nat.mul e p5) r5)))) (Nat.mul K6 (Nat.div (Nat.mul e s6) (Nat.add (Nat.mul e p6) r6)))) (Nat.mul K7 (Nat.div (Nat.mul e s7) (Nat.add (Nat.mul e p7) r7))))) l
/-- The packed sums at the nodes, with the coefficients. -/
inductive Zl
  | nil
  | cons (Z A B : ℕ) (t : Zl)
def mkZ (E : ℕ) (l : Pq) (D : Dz) : (Zl → Bool) → Bool :=
  Dz.rec (motive := fun _ => (Zl → Bool) → Bool) (fun k => k .nil)
    (fun X _ A B _ ih k => ih fun z => seqN (foldQ (Nat.mul E X) l) fun Z => k (.cons Z A B z)) D
def comb (a b : ℕ) (z : Zl) : ℕ :=
  Zl.rec (motive := fun _ => ℕ) 0 (fun Z A B _ ih =>
    Nat.add (Nat.add ih (Nat.mul (Nat.land (Nat.shiftRight Z a) M288) A)) (Nat.mul (Nat.land (Nat.shiftRight Z b) M288) B)) z
def combK (z : Zl) : ℕ :=
  Zl.rec (motive := fun _ => ℕ) 0 (fun Z A B _ ih =>
    Nat.add ih (Nat.mul (Nat.add A B) (Nat.sub (Nat.add (Nat.land (Nat.shiftRight Z 7776) M288) (Nat.land (Nat.shiftRight Z 3744) M288))
      (Nat.add (Nat.land (Nat.shiftRight Z 5472) M288) (Nat.land (Nat.shiftRight Z 1440) M288))))) z

/-- One side with the error `w` of the four sums. -/
def sideQ (u₁ u₂ d c E W V j : ℕ) (x₀ x₁ x₂ x₃ : ℤ) : Bool :=
  seqN (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 80 (zn x₁)) (zn x₃)) W) T70) (Nat.mul c E)) fun w =>
  cond (under u₁ u₂ d (claim V j) (zsub (zm (za (zm (Int.ofNat 480) x₀) (zmin (zm (Int.ofNat 10) x₂))) (Int.ofNat T70)) w))
    (above u₁ u₂ d (claim V (Nat.succ j)) (za (zm (za (zm (Int.ofNat 480) x₀) (zmax (zm (Int.ofNat 10) x₂))) (Int.ofNat T70)) (Int.ofNat w))) false
/-- `2^72 EPS`. -/
def RHQ : ℕ := 57896044618658097711785492504343953926634992332820282019728792003956564819968
/-- The seven claims `V` of one node; `g` bounds the error of slot 13, `T` contains tail and rounding. -/
def finQ (u₁ u₂ V g T : ℕ) (x₀ x₁ x₂ x₃ x₄ x₆ x₇ x₈ x₉ : ℤ) (x₁₀ x₁₁ x₁₂ x₁₃ : ℕ) : Bool :=
  seqN (Nat.add (Nat.mul 16777216 (Nat.add (Nat.mul 3 g) RHQ)) (Nat.mul 50000000 (Nat.add x₁₀ (Nat.add g T)))) fun e =>
  cond (under u₁ u₂ 1834798892792057209327510094086184134055641229471095277122919208290581091295824094650792928192204719207219200000000 (claim V 0) (zsub (zm (Int.ofNat 16777216) x₁) e))
    (cond (above u₁ u₂ 1834798892792057209327510094086184134055641229471095277122919208290581091295824094650792928192204719207219200000000 (claim V 1) (za (zm (Int.ofNat 16777216) x₁) (Int.ofNat e)))
      (cond (above u₁ u₂ 36695977855841144186550201881723682681112824589421905542458384165811621825916481893015858563844094384144384 (claim V 6) (Int.ofNat (Nat.add x₁₃ (Nat.add g T))))
        (cond (sideQ u₁ u₂ 72147228142812156762292620915619298045682302168770620048916579940718913439497876720220619205202597086778590494720000000000000000000 1966080000000000000000000 (Nat.add x₁₁ (Nat.add (Nat.mul 100 g) T))
            (Nat.add (Nat.mul 163300 g) (Nat.mul 571 RHQ)) V 2 x₂ x₃ x₄ x₀)
          (sideQ u₁ u₂ 3522813874160749841908819380645473537386831160584502932076004879917915695287982261729522422129033060877860864000000000000000000000000 96000000000000000000000000 (Nat.add x₁₂ (Nat.add (Nat.mul 100 g) T))
            (Nat.add (Nat.mul 7973000 g) (Nat.mul 571 RHQ)) V 4 x₆ x₇ x₈ x₉)
          false) false) false) false
/-- Target `i` from the packed combinations. -/
def trgQ (n₀ V X Y dl VK NK V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13 N0 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11 N12 N13 i : ℕ) : Bool :=
  seqN (nodE (Nat.add n₀ i)) fun N => seqN (Nat.land N M160) fun e =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) fun u₁ =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) fun u₂ =>
      seqN (fd V5 (Nat.succ i)) fun f5 => seqN (Nat.succ (Nat.shiftRight (Nat.sub (fd VK (Nat.succ i)) NK) dl)) fun g =>
      seqZ (zd (Nat.add (fd V0 (Nat.succ i)) N5) (Nat.add f5 N0)) fun x0 => seqZ (zd (Nat.add (fd V1 (Nat.succ i)) N5) (Nat.add f5 N1)) fun x1 => seqZ (zd (Nat.add (fd V2 (Nat.succ i)) N5) (Nat.add f5 N2)) fun x2 => seqZ (zd (Nat.add (fd V3 (Nat.succ i)) N5) (Nat.add f5 N3)) fun x3 => seqZ (zd (Nat.add (fd V4 (Nat.succ i)) N5) (Nat.add f5 N4)) fun x4 => seqZ (zd (Nat.add (fd V6 (Nat.succ i)) N5) (Nat.add f5 N6)) fun x6 => seqZ (zd (Nat.add (fd V7 (Nat.succ i)) N5) (Nat.add f5 N7)) fun x7 => seqZ (zd (Nat.add (fd V8 (Nat.succ i)) N5) (Nat.add f5 N8)) fun x8 => seqZ (zd (Nat.add (fd V9 (Nat.succ i)) N5) (Nat.add f5 N9)) fun x9 => seqN (Nat.sub (Nat.add (fd V10 (Nat.succ i)) N5) (Nat.add f5 N10)) fun x10 => seqN (Nat.sub (Nat.add (fd V11 (Nat.succ i)) N5) (Nat.add f5 N11)) fun x11 => seqN (Nat.sub (Nat.add (fd V12 (Nat.succ i)) N5) (Nat.add f5 N12)) fun x12 => seqN (Nat.sub (Nat.add (fd V13 (Nat.succ i)) N5) (Nat.add f5 N13)) fun x13 => 
      finQ u₁ u₂ (Nat.land (Nat.shiftRight V (Nat.mul 336 i)) M336) g (Nat.add RHQ (Nat.mul (tailA X Y e) 4722366482869645213696)) x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x12 x13
/-- All targets. -/
def nodesQ (n₀ V X Y dl k : ℕ) (z : Zl) : Bool :=
  seqN (comb 4032 0 z) fun V0 => seqN (comb 4320 288 z) fun V1 => seqN (comb 4608 576 z) fun V2 => seqN (comb 4896 864 z) fun V3 => seqN (comb 5184 1152 z) fun V4 => seqN (comb 5472 1440 z) fun V5 => seqN (comb 5760 1728 z) fun V6 => seqN (comb 6048 2016 z) fun V7 => seqN (comb 6336 2304 z) fun V8 => seqN (comb 6624 2592 z) fun V9 => seqN (comb 6912 2880 z) fun V10 => seqN (comb 7200 3168 z) fun V11 => seqN (comb 7488 3456 z) fun V12 => seqN (comb 7776 3744 z) fun V13 => seqN (combK z) fun VK =>
  seqN (fd V0 0) fun N0 => seqN (fd V1 0) fun N1 => seqN (fd V2 0) fun N2 => seqN (fd V3 0) fun N3 => seqN (fd V4 0) fun N4 => seqN (fd V5 0) fun N5 => seqN (fd V6 0) fun N6 => seqN (fd V7 0) fun N7 => seqN (fd V8 0) fun N8 => seqN (fd V9 0) fun N9 => seqN (fd V10 0) fun N10 => seqN (fd V11 0) fun N11 => seqN (fd V12 0) fun N12 => seqN (fd V13 0) fun N13 => seqN (fd VK 0) fun NK =>
  every k fun i => trgQ n₀ V X Y dl VK NK V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13 N0 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11 N12 N13 i
/-- The whole test. `D` is a tested table with `K` targets and error `2^-dl`. -/
def pieceQ (D : Dz) (K dl : ℕ) (R G : ℕ) (lo : ℤ) (a b n₀ V k : ℕ) : Bool :=
  cond (cond (rangeA R G lo (Nat.add (Nat.mul 8 a) b) n₀ k) (cond (Nat.ble k K) (cond (Nat.ble (Nat.add n₀ 20) 179) (cond (Nat.ble 12 dl) (Nat.ble dl 60) false) false) false) false)
    (seqN (cX R G lo (Nat.add (Nat.mul 8 a) b)) fun X => seqN (cY R G lo) fun Y =>
     rowOJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) (Nat.mul 8 a) b Pk.nil
      fun l => rowPJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) a l
        fun l => convK l fun l => seqN (Nat.land (nodE (Nat.add n₀ 20)) M160) fun E => mkZ E l D (nodesQ n₀ V X Y dl k)) false

/-! ### Plain forms -/
/-- Total weight of an ordinate. -/
def hQ (e p q : ℕ) : ℕ := e*(p*q)/(e*p+q*2^256)
def totQ (e : ℕ) : Cells → ℕ
  | .nil => 0
  | .cons p q K D t => (K*2^4032+D)*hQ e p q+totQ e t
def cv : Pk → Pq
  | .nil => .nil
  | .one p q K D t => .one p (p*q) (q*2^256) (K*2^4032+D) (cv t)
  | .many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 t => .many p0 (p0*q0) (q0*2^256) (K0*2^4032+D0) p1 (p1*q1) (q1*2^256) (K1*2^4032+D1) p2 (p2*q2) (q2*2^256) (K2*2^4032+D2) p3 (p3*q3) (q3*2^256) (K3*2^4032+D3) p4 (p4*q4) (q4*2^256) (K4*2^4032+D4) p5 (p5*q5) (q5*2^256) (K5*2^4032+D5) p6 (p6*q6) (q6*2^256) (K6*2^4032+D6) p7 (p7*q7) (q7*2^256) (K7*2^4032+D7) (cv t)
theorem convK_eq : ∀ (l : Pk) (k : Pq → Bool), convK l k = k (cv l)
  | .nil,_ => rfl
  | .one p q K D t,k => by
    have h : convK (.one p q K D t) k = convK t fun l => seqN (Nat.mul p q) fun s => seqN (Nat.shiftLeft q 256) fun r => seqN (Nat.add (Nat.shiftLeft K 4032) D) fun K => k (.one p s r K l) := rfl
    rw [h,convK_eq t]
    simp only [seqN_eq,shl_eq]
    rfl
  | .many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 t,k => by
    have h : convK (.many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 t) k = convK t fun l => seqN (Nat.mul p0 q0) fun s0 => seqN (Nat.shiftLeft q0 256) fun r0 => seqN (Nat.add (Nat.shiftLeft K0 4032) D0) fun K0 => seqN (Nat.mul p1 q1) fun s1 => seqN (Nat.shiftLeft q1 256) fun r1 => seqN (Nat.add (Nat.shiftLeft K1 4032) D1) fun K1 => seqN (Nat.mul p2 q2) fun s2 => seqN (Nat.shiftLeft q2 256) fun r2 => seqN (Nat.add (Nat.shiftLeft K2 4032) D2) fun K2 => seqN (Nat.mul p3 q3) fun s3 => seqN (Nat.shiftLeft q3 256) fun r3 => seqN (Nat.add (Nat.shiftLeft K3 4032) D3) fun K3 => seqN (Nat.mul p4 q4) fun s4 => seqN (Nat.shiftLeft q4 256) fun r4 => seqN (Nat.add (Nat.shiftLeft K4 4032) D4) fun K4 => seqN (Nat.mul p5 q5) fun s5 => seqN (Nat.shiftLeft q5 256) fun r5 => seqN (Nat.add (Nat.shiftLeft K5 4032) D5) fun K5 => seqN (Nat.mul p6 q6) fun s6 => seqN (Nat.shiftLeft q6 256) fun r6 => seqN (Nat.add (Nat.shiftLeft K6 4032) D6) fun K6 => seqN (Nat.mul p7 q7) fun s7 => seqN (Nat.shiftLeft q7 256) fun r7 => seqN (Nat.add (Nat.shiftLeft K7 4032) D7) fun K7 => k (.many p0 s0 r0 K0 p1 s1 r1 K1 p2 s2 r2 K2 p3 s3 r3 K3 p4 s4 r4 K4 p5 s5 r5 K5 p6 s6 r6 K6 p7 s7 r7 K7 l) := rfl
    rw [h,convK_eq t]
    simp only [seqN_eq,shl_eq]
    rfl
theorem foldQ_eq (e : ℕ) : ∀ l : Pk, foldQ e (cv l) = totQ e l.un
  | .nil => rfl
  | .one p q K D t => by
    have h : foldQ e (cv (.one p q K D t)) = foldQ e (cv t)+(K*2^4032+D)*hQ e p q := rfl
    rw [h,foldQ_eq e t,Nat.add_comm];rfl
  | .many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 t => by
    have h : foldQ e (cv (.many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 t)) = ((((((((foldQ e (cv t)+(K0*2^4032+D0)*hQ e p0 q0)+(K1*2^4032+D1)*hQ e p1 q1)+(K2*2^4032+D2)*hQ e p2 q2)+(K3*2^4032+D3)*hQ e p3 q3)+(K4*2^4032+D4)*hQ e p4 q4)+(K5*2^4032+D5)*hQ e p5 q5)+(K6*2^4032+D6)*hQ e p6 q6)+(K7*2^4032+D7)*hQ e p7 q7) := rfl
    rw [h,foldQ_eq e t]
    simp only [Pk.un,totQ]
    ring
/-- The combinations over a table. -/
def zlP (f : ℕ → ℕ) : Dz → Zl
  | .nil => .nil
  | .cons X _ A B t => .cons (f X) A B (zlP f t)
theorem mkZ_eq (E : ℕ) (l : Pq) : ∀ (D : Dz) (k : Zl → Bool), mkZ E l D k = k (zlP (fun X => foldQ (E*X) l) D)
  | .nil,_ => rfl
  | .cons X P A B t,k => by
    have h : mkZ E l (.cons X P A B t) k = mkZ E l t fun z => seqN (foldQ (Nat.mul E X) l) fun Z => k (.cons Z A B z) := rfl
    rw [h,mkZ_eq E l t]
    simp only [seqN_eq]
    rfl
theorem dg (Z j : ℕ) : Nat.land (Nat.shiftRight Z (288*j)) M288 = digF Z j := rfl
theorem comb_eq (f : ℕ → ℕ) (i j : ℕ) : ∀ D : Dz, comb (288*i) (288*j) (zlP f D) =
    ∑ l ∈ Finset.range D.len, (digF (f (D.X l)) i*D.A l+digF (f (D.X l)) j*D.B l)
  | .nil => rfl
  | .cons X P A B t => by
    have h : comb (288*i) (288*j) (zlP f (.cons X P A B t)) = comb (288*i) (288*j) (zlP f t)+digF (f X) i*A+digF (f X) j*B := rfl
    rw [h,comb_eq f i j t,Dz.len,Finset.sum_range_succ',Nat.add_assoc];rfl
theorem combK_eq (f : ℕ → ℕ) : ∀ D : Dz, combK (zlP f D) =
    ∑ l ∈ Finset.range D.len, (D.A l+D.B l)*((digF (f (D.X l)) 27+digF (f (D.X l)) 13)-(digF (f (D.X l)) 19+digF (f (D.X l)) 5))
  | .nil => rfl
  | .cons X P A B t => by
    have h : combK (zlP f (.cons X P A B t)) = combK (zlP f t)+(A+B)*((digF (f X) 27+digF (f X) 13)-(digF (f X) 19+digF (f X) 5)) := rfl
    rw [h,combK_eq f t,Dz.len,Finset.sum_range_succ'];rfl
theorem totQ_cells (e R : ℕ) (G : ℤ) : ∀ (n : ℕ) (Z : ℤ) (l : Cells),
    totQ e (cellsOf R G n Z l) = totQ e l+∑ i ∈ Finset.range n, (pkf 288 14 (slotZS R G (Z+(i:ℕ)) true)*2^4032+pkf 288 14 (slotZS R G (Z+(i:ℕ)) false))*
      hQ e (gau (20*(Z+(i:ℕ)).natAbs)) (gau (ordS G (Z+(i:ℕ))).natAbs)
  | 0,Z,l => by simp [cellsOf]
  | n+1,Z,l => by
    rw [cellsOf,totQ_cells e R G n (Z+1),Finset.sum_range_succ',totQ]
    have : ∀ i : ℕ, Z+1+(i:ℤ) = Z+((i+1:ℕ):ℤ) := fun i => by push_cast;ring
    simp only [this]
    rw [Nat.cast_zero,add_zero]
    ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end
