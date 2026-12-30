/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.D_d1

public import WitsBenchmark.PL1



/- Source module: PRow -/
@[expose] public section

/-! Row sums digit by digit: `∑_l h_n(l) b_l` is computed for each digit `k` of the receiver values as (whole table row) times (one digit), so the
number `k` of a list has the orders `n < 20` in its slots of 256 bits. The row stage reads the moment `n` as the column `n` of that list. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
/-- the rows `1 ≤ l ≤ 1361`, orders below 20 -/
noncomputable def rowsM (rows : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) [] (fun r l _ => Nat.land r (Nat.pred (Nat.shiftLeft 1 5120))::ih l) l) LR t) rows
noncomputable def dotN (s : ℕ) (f : ℕ × ℕ → ℕ) (rs : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k => a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::k) (fun r _ ih ps a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k =>
    List.rec (motive := fun _ => List ℕ) (a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::k) (fun p ps _ => (fun x => ih ps (Nat.add a0 (Nat.mul r (dg x (Nat.add s 0)))) (Nat.add a1 (Nat.mul r (dg x (Nat.add s 256)))) (Nat.add a2 (Nat.mul r (dg x (Nat.add s 512)))) (Nat.add a3 (Nat.mul r (dg x (Nat.add s 768)))) (Nat.add a4 (Nat.mul r (dg x (Nat.add s 1024)))) (Nat.add a5 (Nat.mul r (dg x (Nat.add s 1280)))) (Nat.add a6 (Nat.mul r (dg x (Nat.add s 1536)))) (Nat.add a7 (Nat.mul r (dg x (Nat.add s 1792)))) (Nat.add a8 (Nat.mul r (dg x (Nat.add s 2048)))) (Nat.add a9 (Nat.mul r (dg x (Nat.add s 2304)))) (Nat.add a10 (Nat.mul r (dg x (Nat.add s 2560)))) (Nat.add a11 (Nat.mul r (dg x (Nat.add s 2816)))) (Nat.add a12 (Nat.mul r (dg x (Nat.add s 3072)))) (Nat.add a13 (Nat.mul r (dg x (Nat.add s 3328)))) (Nat.add a14 (Nat.mul r (dg x (Nat.add s 3584)))) (Nat.add a15 (Nat.mul r (dg x (Nat.add s 3840)))) (Nat.add a16 (Nat.mul r (dg x (Nat.add s 4096)))) (Nat.add a17 (Nat.mul r (dg x (Nat.add s 4352)))) (Nat.add a18 (Nat.mul r (dg x (Nat.add s 4608)))) (Nat.add a19 (Nat.mul r (dg x (Nat.add s 4864)))) (Nat.add a20 (Nat.mul r (dg x (Nat.add s 5120)))) (Nat.add a21 (Nat.mul r (dg x (Nat.add s 5376)))) (Nat.add a22 (Nat.mul r (dg x (Nat.add s 5632)))) (Nat.add a23 (Nat.mul r (dg x (Nat.add s 5888)))) k) (f p)) ps) rs
noncomputable def p1 (p : ℕ × ℕ) : ℕ := Prod.rec (motive := fun _ => ℕ) (fun a _ => a) p
noncomputable def p2 (p : ℕ × ℕ) : ℕ := Prod.rec (motive := fun _ => ℕ) (fun _ a => a) p
noncomputable def dots (f : ℕ × ℕ → ℕ) (rs : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ := dotN 0 f rs ps 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 []
/-- results of a segment, nine lists: `[b0, d0]` at the left centre; then sums with the receiver and with its square for the right sum of cell
`j-1`, the right sum of cell `j-2`, the left sum of cell `j`, the left sum of cell `j+1` -/
noncomputable def segR (rs : List ℕ) (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun p asc _ => [[p1 p,p2 p],dots p1 (dropL rn rs) asc,dots p2 (dropL rn rs) asc,
    dots p1 (dropL rf rs) (p::asc),dots p2 (dropL rf rs) (p::asc),dots p1 (dropL ln rs) out,dots p2 (dropL ln rs) out,
    dots p1 (dropL lf rs) out,dots p2 (dropL lf rs) out]) (revL out [])
noncomputable def eqLL (l : List (List ℕ)) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m _ => gd (eqL a b) false (ih m)) m) l
noncomputable def segY (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (cd : List Cd) (As : List (List ℕ)) (s : Sg) : List (List ℕ) :=
  Sg.rec (motive := fun _ => List (List ℕ)) (fun j b b' st rn rf ln lf => rowsG [] g fun rows =>
    St.rec (motive := fun _ => List (List ℕ)) [] (fun _ _ _ out => segR (rowsM rows) rn rf ln lf out)
      (cellD true Hs cd As j fun pc ps p => cellD true Hs cd As (Nat.succ j) fun qc qs q =>
        cellD false Hr cd As (Nat.succ (Nat.succ j)) fun rc rs r => cellD false Hr cd As (Nat.succ (Nat.succ (Nat.succ j))) fun sc ss s =>
        stF (blockD d b pc ps p qc qs q rc rs r sc ss s st) fun st => blockD d b' pc ps p qc qs q rc rs r sc ss s st)) s
/-- the results of segment `s` are `S` -/
noncomputable def segD (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) (S : List (List ℕ)) : Bool :=
  Pd.rec (motive := fun _ => Bool) (fun _ _ _ _ _ cd _ _ _ _ _ _ _ _ _ => eqLL (segY g Hs Hr d cd As s) S) p

/-! ### Row stage -/
/-- sum of two lists, a missing entry is 0 -/
noncomputable def addZ (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun m => m) (fun a t ih m => List.rec (motive := fun _ => List ℕ) (a::t) (fun b m _ => Nat.add a b::ih m) m) l
/-- the twenty moments, highest first: even orders right + left, without the bias `ke` (6144 bits per even order); odd orders right - left;
`e` = the centre, only in order 0 -/
noncomputable def momsD (e ke : ℕ) (R L : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ acc => acc) (fun _ ih s e ke acc =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Nat.add (Nat.add (colF s R) (colF s L)) e) B20) (Nat.land ke Y1)) fun x =>
    red T20 M20 120 [] (Nat.sub (Nat.add (colF (Nat.add s 256) R) B20) (colF (Nat.add s 256) L)) fun y =>
      ih (Nat.add s 512) 0 (Nat.shiftRight ke 6144) (y::x::acc)) 10 0 e ke []
/-- `rowC` with the moments from the lists of digits -/
noncomputable def rowD (r : Rs) (nds : List Nd) (shift c eN eS : ℕ) (st : Bool) (V : List ℕ) (p0 p1 : ℕ) (S S' T T' : List (List ℕ)) (k : ℕ → ℕ → Bool) : Bool :=
  Rs.rec (motive := fun _ => Bool) (fun _ e0 ke _ zs pc kc sp le ri =>
    fL false (momsD (Nat.mul e0 (nthL (nthD [] S 0) 0)) ke (addZ (nthD [] S 1) (nthD [] S' 3)) (addZ (nthD [] T 5) (nthD [] T' 7))) fun ms =>
    fL false (momsD (Nat.mul e0 (nthL (nthD [] S 0) 1)) ke (addZ (nthD [] S 2) (nthD [] S' 4)) (addZ (nthD [] T 6) (nthD [] T' 8))) fun ds =>
    fc (Nat.mul 4 c) fun x => cent x ms ds zs [] [] fun B D =>
    List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
    polys kc pc B N0 N0 (revL (revL D' []) [N0]) d0 N0 [] [] fun P Q => fL false P fun P => fL false Q fun Q =>
    gd (allS P V p0 p1 shift c eN nds true) false
    (gd (gd st true (allS P V p0 p1 shift c eS sp true)) false
    (site false V p0 p1 le fun s X => priceT Q shift c s X fun u => site false V p0 p1 ri fun s X => priceT Q shift c s X fun v => k u v))) D) r
noncomputable def rowsAllD (r : Rs) (nds : List Nd) (Ts : List ℕ) (shift : ℕ) (free : ℕ → Bool) (cr : List Cr) :
    List (List (List ℤ)) → List ℕ → List (List (List ℕ)) → ℕ → Bool :=
  List.rec (motive := fun _ => List (List (List ℤ)) → List ℕ → List (List (List ℕ)) → ℕ → Bool) (fun _ _ _ _ => true)
    (fun h _ ih cs ps Ss u => List.rec (motive := fun _ => Bool) false (fun ce cs _ => List.rec (motive := fun _ => Bool) false (fun p0 ps _ =>
      List.rec (motive := fun _ => Bool) false (fun T' Ss _ => Cr.rec (motive := fun _ => Bool) (fun c _ eN eS st eJ =>
        vals Ts shift c ce fun V => rowD r nds shift c eN eS st V p0 (nthL ps 0) (nthD [] Ss 1) (nthD [] Ss 2) (nthD [] Ss 0) T' fun u' v =>
          fc (Nat.sub (Nat.add u N0) u') fun J =>
          gd (gd (Nat.beq u 0) (gd (Nat.beq eJ 0) (norm1 eJ J) (free J)) true) false (ih cs ps Ss v)) h) Ss) ps) cs) cr
noncomputable def rowsD (g : Gd) (p : Pd) (G : ℕ) (Ss : List (List (List ℕ))) : Bool :=
  rowsG false g fun rows => prep g rows fun r => Gd.rec (motive := fun _ => Bool) (fun nds _ _ _ _ _ _ _ =>
    Pd.rec (motive := fun _ => Bool) (fun x x1 pin cuts cs _ _ _ cr fi free kr eF _ _ => chebs false x fun Ts => mc false pin x1 fun shift =>
      fL false (combs Ts cuts) fun ps => rowsAllD r nds Ts shift (freeG x Ts free (nthL ps fi) kr eF G) cr cs ps ([]::Ss) 0) p) g
/-- value of a segment, 9 lists of 24 numbers of 6144 bits -/
noncomputable def segZ (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) : ℕ :=
  Pd.rec (motive := fun _ => ℕ) (fun _ _ _ _ _ cd _ _ _ _ _ _ _ _ _ =>
    List.rec (motive := fun _ => ℕ) 0 (fun l _ ih => Nat.add (pk 6144 l) (Nat.shiftLeft ih 147456)) (segY g Hs Hr d cd As s)) p
end Pan
end

/- Source module: DA -/
@[expose] public section

/-! Lane D, part A: values of packed numbers, linear forms, the reductions at the level of values. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep Has)

/-- the same definitions as in PanStatements -/
noncomputable def dig (G n : ℕ) : ℝ := (((G/2^(256*n)%2^256:ℕ):ℝ)-2^124)/2^104
noncomputable def val (G : ℕ) (v : ℝ) : ℝ := ∑ n ∈ Finset.range 24, dig G n*v^n

/-! ### Digits of sums -/
theorem sum_split (B m : ℕ) (d : ℕ → ℕ) : ∑ i ∈ range (m+1), d i*B^i = d 0+B*∑ i ∈ range m, d (i+1)*B^i := by
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · rw [pow_zero,mul_one]
  · exact sum_congr rfl fun i _ => by ring
theorem digit_pow {B : ℕ} (hB : 0 < B) : ∀ (n m : ℕ) (d : ℕ → ℕ), n < m → (∀ i < m, d i < B) → (∑ i ∈ range m, d i*B^i)/B^n%B = d n
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, m+1, d, _, hd => by
    rw [sum_split,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd 0 (Nat.succ_pos _))]
  | n+1, m+1, d, h, hd => by
    rw [sum_split,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (hd 0 (Nat.succ_pos _)),zero_add]
    exact digit_pow hB n m (fun i => d (i+1)) (Nat.lt_of_succ_lt_succ h) (fun i hi => hd _ (Nat.succ_lt_succ hi))
theorem digit_sum {n m : ℕ} {d : ℕ → ℕ} (h : n < m) (hd : ∀ i < m, d i < 2^256) : (∑ i ∈ range m, d i*2^(256*i))/2^(256*n)%2^256 = d n := by
  simp only [pow_mul]
  exact digit_pow (by positivity) n m d h hd
theorem sum_lt {m : ℕ} : ∀ {d : ℕ → ℕ}, (∀ i < m, d i < 2^256) → ∑ i ∈ range m, d i*2^(256*i) < 2^(256*m) := by
  induction m with
  | zero => intro d _; simp
  | succ m ih =>
    intro d hd
    rw [sum_range_succ,show 256*(m+1) = 256*m+256 by ring,pow_add]
    have h₁ := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have h₂ : d m+1 ≤ 2^256 := hd m (Nat.lt_succ_self _)
    have h₃ := Nat.mul_le_mul_right (2^(256*m)) h₂
    rw [add_mul,one_mul] at h₃
    rw [mul_comm (2^(256*m))]
    omega

/-! ### Values -/
theorem N0_sum : ((N0:ℕ):ℤ) = ∑ k ∈ range 24, 2^124*(2^256)^k := by decide +kernel
/-- a packed polynomial -/
def PN (U : ℕ) : Prop := ∃ p, Pol U p
theorem _root_.Pan.Pol.sumD {U : ℕ} {p : ℤ[X]} (h : Pol U p) : U = ∑ k ∈ range 24, (p.coeff k+2^124).toNat*2^(256*k) := by
  have h₀ : ∀ k, 0 ≤ p.coeff k+2^124 := fun k => by linarith [h.lo k]
  have e : ((∑ k ∈ range 24, (p.coeff k+2^124).toNat*2^(256*k) : ℕ):ℤ) = pkz p+N0 := by
    rw [Nat.cast_sum]
    rw [pkz,Pan.eval_eq (n:=24) (by norm_num) h.deg,N0_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul,Int.toNat_of_nonneg (h₀ k),Nat.cast_pow,pow_mul,Nat.cast_ofNat]; ring
  have := h.eq.trans e.symm
  exact_mod_cast this
theorem _root_.Pan.Pol.digitD {U : ℕ} {p : ℤ[X]} (h : Pol U p) {n : ℕ} (hn : n < 24) : U/2^(256*n)%2^256 = (p.coeff n+2^124).toNat := by
  conv_lhs => rw [h.sumD]
  refine digit_sum hn fun i _ => ?_
  have h₁ := h.lo i
  have h₂ := h.hi i
  rw [Int.toNat_lt (by linarith)]
  push_cast; linarith [show (2:ℤ)^124+2^124 ≤ 2^256 by norm_num]
theorem _root_.Pan.Pol.valD {U : ℕ} {p : ℤ[X]} (h : Pol U p) (v : ℝ) : val U v = aeval v p/2^104 := by
  rw [Pan.aeval_eq (n:=24) (by norm_num) h.deg,val,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [dig,h.digitD (mem_range.mp hn)]
  have h₀ : 0 ≤ p.coeff n+2^124 := by linarith [h.lo n]
  have e : (((p.coeff n+2^124).toNat:ℕ):ℝ) = p.coeff n+2^124 := by
    have : (((p.coeff n+2^124).toNat:ℕ):ℤ) = p.coeff n+2^124 := Int.toNat_of_nonneg h₀
    exact_mod_cast this
  rw [e]; ring
theorem _root_.Pan.Pol.ltD {U : ℕ} {p : ℤ[X]} (h : Pol U p) : ∀ n < 24, U/2^(256*n)%2^256 < 2^125 := fun n hn => by
  rw [h.digitD hn,Int.toNat_lt (by linarith [h.lo n])]
  push_cast; linarith [h.hi n,show (2:ℤ)^124+2^124 = 2^125 by norm_num]
theorem has_val {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : PN U ∧ ∀ v, |v| ≤ 1 → |val U v-f v| ≤ r := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨⟨p,hp⟩,fun v hv => by rw [Pan.Pol.valD hp,abs_sub_comm]; exact h v hv⟩

/-! ### Linear forms: an integer that is the value at `2^256` of a polynomial with small coefficients -/
def Lin (D : ℕ) (x : ℤ) (A : ℤ) (f : ℝ → ℝ) : Prop :=
  ∃ q : ℤ[X], (∀ k, D ≤ k → q.coeff k = 0) ∧ (∀ k, |q.coeff k| ≤ A) ∧ x = pkz q ∧ ∀ v : ℝ, aeval v q = f v
namespace Lin
variable {D : ℕ} {x y A B : ℤ} {f g : ℝ → ℝ}
theorem of {U : ℕ} (h : PN U) : Lin 24 (U-N0) (2^124) (fun v => 2^104*val U v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.deg,hp.coeff_abs,by linarith [hp.eq],fun v => by show _ = 2^104*val U v; rw [Pan.Pol.valD hp]; field_simp⟩
theorem nonneg (h : Lin D x A f) : 0 ≤ A := let ⟨_,_,h,_⟩ := h; (abs_nonneg _).trans (h 0)
theorem add (h : Lin D x A f) (h' : Lin D y B g) : Lin D (x+y) (A+B) (fun v => f v+g v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  obtain ⟨q,a',b',c',d'⟩ := h'
  exact ⟨p+q,fun k hk => by rw [coeff_add,a k hk,a' k hk,add_zero],fun k => by rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (b k) (b' k)),
    by rw [c,c']; simp only [pkz,eval_add],fun v => by rw [map_add,d,d']⟩
theorem smul (h : Lin D x A f) (n : ℤ) : Lin D (n*x) (|n| * A) (fun v => n*f v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨C n*p,fun k hk => by rw [coeff_C_mul,a k hk,mul_zero],fun k => by rw [coeff_C_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (b k) (abs_nonneg _),
    by rw [c]; simp only [pkz,eval_mul,eval_C],fun v => by rw [map_mul,d,aeval_C]; simp⟩
theorem const (n : ℤ) {D : ℕ} (hD : 0 < D) : Lin D n |n| (fun _ => n) :=
  ⟨C n,fun k hk => by rw [coeff_C,if_neg (by omega)],fun k => by rw [coeff_C]; split_ifs <;> simp,by simp only [pkz,eval_C],
    fun v => by rw [aeval_C]; simp⟩
theorem zero : Lin D 0 0 (fun _ => 0) := ⟨0,fun k _ => coeff_zero k,fun k => by simp,by simp [pkz],fun v => by simp⟩
theorem mul (h : Lin 24 x A f) (h' : Lin 24 y B g) : Lin 48 (x*y) (24*(A*B)) (fun v => f v*g v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  obtain ⟨q,a',b',c',d'⟩ := h'
  exact ⟨p*q,Pan.mul_coeff_zero a a',Pan.mul_coeff_abs a b b',by rw [c,c']; simp only [pkz,eval_mul],fun v => by rw [map_mul,d,d']⟩
theorem up (h : Lin 24 x A f) : Lin 48 x A f := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨p,fun k hk => a k (by omega),b,c,d⟩
theorem mono (h : Lin D x A f) (hA : A ≤ B) : Lin D x B f := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨p,a,fun k => (b k).trans hA,c,d⟩
theorem of_eq (h : Lin D x A f) (hg : ∀ v, g v = f v) : Lin D x A g := by rwa [show g = f from funext hg]
theorem cast (h : Lin D x A f) (hx : y = x) : Lin D y A f := hx ▸ h
end Lin

theorem ev_bound {v : ℝ} (hv : |v| ≤ 1) (k : ℕ) : |v^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
/-- **reduction of a linear form**: no digit is dropped, only the rounding remains -/
theorem red_lin {β : Sort*} {T M s t B : ℕ} (hc : RC T M s t B) (z : β) {a b : ℕ} (k : ℕ → β) {x : ℤ} {f : ℝ → ℝ} (h : Lin 24 x (2^254) f)
    (hE : (a:ℤ)-b = x+B) : red T M s z (Nat.sub a b) k = z ∨
      ∃ U, red T M s z (Nat.sub a b) k = k U ∧ PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v/2^(s+104)| ≤ 24/2^104 := by
  obtain ⟨q,h₀,h₁,h₂,h₃⟩ := h
  have hq0 : ∀ k, 48 ≤ k → q.coeff k = 0 := fun k hk => h₀ k (by omega)
  have hp := Pan.bias_pos hc.hB hq0 h₁
  rw [h₂] at hE
  have hE' : ((Nat.sub a b:ℕ):ℤ) = pkz q+B := by
    rw [←hE] at hp ⊢; exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hp)
  rcases Pan.red_ok hc.hT hc.hM hc.hB hc.hs hc.ht (z:=z) (k:=k) hq0 h₁ hE' with h | ⟨U,p,h₄,h₅,h₆,-⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₄,⟨p,h₅⟩,fun v hv => ?_⟩
  rw [Pan.Pol.valD h₅,←h₃,Pan.aeval_eq (n:=24) (by norm_num) h₅.deg,Pan.aeval_eq (n:=24) (by norm_num) h₀,sum_div,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1/2^104) fun k hk => ?_).trans (by simp; norm_num))
  rw [h₆ k (mem_range.mp hk)]
  have hs : (0:ℤ) < 2^s := by positivity
  have e₁ := Int.emod_add_mul_ediv (q.coeff k) (2^s)
  have e₂ := Int.emod_nonneg (q.coeff k) hs.ne'
  have e₃ := Int.emod_lt_of_pos (q.coeff k) hs
  set m := q.coeff k%2^s
  set d := q.coeff k/2^s
  have e₄ : (q.coeff k:ℝ) = m+2^s*d := by rw [←e₁]; push_cast; ring
  have e₅ : (0:ℝ) ≤ m := by exact_mod_cast e₂
  have e₆ : (m:ℝ) ≤ 2^s := by exact_mod_cast e₃.le
  have : (d:ℝ)*v^k/2^104-(q.coeff k:ℝ)*v^k/2^(s+104) = -((m/2^s)*v^k/2^104) := by
    rw [e₄,pow_add]; field_simp; (try ring)
  rw [this,abs_neg,abs_div,abs_mul,abs_of_nonneg (div_nonneg e₅ (by positivity)),abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_one₀ ((div_le_one (by positivity)).mpr e₆) (abs_nonneg _) (ev_bound hv k)) (by positivity)
/-- **reduction of a product** -/
theorem red_mul {β : Sort*} {T M s t B : ℕ} (hc : RC T M s t B) (z : β) {a b : ℕ} (k : ℕ → β) {x : ℤ} {f : ℝ → ℝ} (h : Lin 48 x (2^254) f)
    (hE : (a:ℤ)-b = x+B) : red T M s z (Nat.sub a b) k = z ∨
      ∃ U, red T M s z (Nat.sub a b) k = k U ∧ PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v/2^(s+104)| ≤ ep s t := by
  obtain ⟨q,h₀,h₁,h₂,h₃⟩ := h
  rw [h₂] at hE
  rcases Pan.red_has hc (z:=z) (k:=k) h₀ h₁ hE (f:=fun v => f v/2^(s+104)) (r:=0) (fun v _ => by rw [h₃]; simp) with h | ⟨U,h,h'⟩
  · exact Or.inl h
  · obtain ⟨a,b⟩ := has_val h'
    exact Or.inr ⟨U,h,a,fun v hv => by simpa using b v hv⟩
end PanD
end

/- Source module: DB -/
@[expose] public section

/-! Lane D, part B: the packed row sums `dots`, the columns `colF`, the moments `momsD`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq)

theorem dg_eq (a s : ℕ) : dg a s = a/2^s%2^256 := by
  show Nat.land (Nat.shiftRight a s) Pan.X1 = _
  rw [show Pan.X1 = 2^256-1 by decide +kernel]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (by rw [show Nat.shiftRight a s = a/2^s from Nat.shiftRight_eq_div_pow a s])

theorem revL_eq {α : Type} : ∀ (l a : List α), Pan.revL l a = l.reverse++a
  | [], _ => rfl
  | h::l, a => by
    show Pan.revL l (h::a) = _
    rw [revL_eq l,List.reverse_cons,List.append_assoc]; rfl
theorem fL_eq {β : Sort*} (z : β) (l : List ℕ) (k : List ℕ → β) : Pan.fL z l k = k l := by
  have h₁ : ∀ (l acc : List ℕ) (k : List ℕ → β), (List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => ih (a::acc) k) l acc k : β) = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; refine (ih (a::acc) k).trans ?_; rw [List.reverse_cons,List.append_assoc]; rfl
  have h₂ : ∀ (l acc : List ℕ) (k : List ℕ → β), (List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => fc a fun a => ih (a::acc) k) l acc k : β) = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; refine (fc_eq _ _).trans ((ih (a::acc) k).trans ?_); rw [List.reverse_cons,List.append_assoc]; rfl
  unfold Pan.fL
  rw [h₁,h₂,List.append_nil,List.append_nil,List.reverse_reverse]

/-! ### The lists of 24 numbers -/
abbrev Prs := List (ℕ × (ℕ × ℕ))
/-- number `k`: whole row times digit `k` of the value -/
noncomputable def DL (f : ℕ × ℕ → ℕ) (Z : Prs) : List ℕ := (List.range 24).map fun k => (Z.map fun x => x.1*dg (f x.2) (256*k)).sum
theorem dotN_eq (f : ℕ × ℕ → ℕ) : ∀ (rs : List ℕ) (ps : List (ℕ × ℕ)) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℕ) (k : List ℕ),
    Pan.dotN 0 f rs ps a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k = (a0+((List.zip rs ps).map fun x => x.1*dg (f x.2) 0).sum)::(a1+((List.zip rs ps).map fun x => x.1*dg (f x.2) 256).sum)::(a2+((List.zip rs ps).map fun x => x.1*dg (f x.2) 512).sum)::(a3+((List.zip rs ps).map fun x => x.1*dg (f x.2) 768).sum)::(a4+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1024).sum)::(a5+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1280).sum)::(a6+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1536).sum)::(a7+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1792).sum)::(a8+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2048).sum)::(a9+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2304).sum)::(a10+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2560).sum)::(a11+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2816).sum)::(a12+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3072).sum)::(a13+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3328).sum)::(a14+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3584).sum)::(a15+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3840).sum)::(a16+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4096).sum)::(a17+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4352).sum)::(a18+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4608).sum)::(a19+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4864).sum)::(a20+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5120).sum)::(a21+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5376).sum)::(a22+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5632).sum)::(a23+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5888).sum)::k
  | [], ps, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by simp [show ∀ ps, List.zip ([]:List ℕ) (ps : List (ℕ × ℕ)) = [] from fun _ => rfl]; rfl
  | r::rs, [], a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by simp only [List.zip_nil_right,List.map_nil,List.sum_nil,add_zero]; rfl
  | r::rs, p::ps, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by
    refine (dotN_eq f rs ps (a0+r*dg (f p) 0) (a1+r*dg (f p) 256) (a2+r*dg (f p) 512) (a3+r*dg (f p) 768) (a4+r*dg (f p) 1024) (a5+r*dg (f p) 1280) (a6+r*dg (f p) 1536) (a7+r*dg (f p) 1792) (a8+r*dg (f p) 2048) (a9+r*dg (f p) 2304) (a10+r*dg (f p) 2560) (a11+r*dg (f p) 2816) (a12+r*dg (f p) 3072) (a13+r*dg (f p) 3328) (a14+r*dg (f p) 3584) (a15+r*dg (f p) 3840) (a16+r*dg (f p) 4096) (a17+r*dg (f p) 4352) (a18+r*dg (f p) 4608) (a19+r*dg (f p) 4864) (a20+r*dg (f p) 5120) (a21+r*dg (f p) 5376) (a22+r*dg (f p) 5632) (a23+r*dg (f p) 5888) k).trans ?_
    simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,add_assoc]
theorem dots_eq (f : ℕ × ℕ → ℕ) (rs : List ℕ) (ps : List (ℕ × ℕ)) : Pan.dots f rs ps = DL f (List.zip rs ps) := by
  refine (dotN_eq f rs ps 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 []).trans ?_
  simp only [zero_add]
  rfl

theorem addZ_nil : ∀ l : List ℕ, Pan.addZ l [] = l
  | [] => rfl
  | _::_ => rfl
theorem addZ_map {α : Type} (g h : α → ℕ) : ∀ l : List α, Pan.addZ (l.map g) (l.map h) = l.map fun k => g k+h k
  | [] => rfl
  | a::l => by
    show Nat.add (g a) (h a)::Pan.addZ (l.map g) (l.map h) = _
    rw [addZ_map g h l]; rfl
theorem addZ_DL (f : ℕ × ℕ → ℕ) (Z Z' : Prs) : Pan.addZ (DL f Z) (DL f Z') = DL f (Z++Z') := by
  unfold DL; rw [addZ_map]; simp only [List.map_append,List.sum_append]
theorem addZ_DL' (f : ℕ × ℕ → ℕ) (Z : Prs) : Pan.addZ (DL f Z) [] = DL f Z := addZ_nil _

theorem colF_cons (s a : ℕ) (l : List ℕ) : Pan.colF s (a::l) = dg a s+Pan.colF s l*2^256 :=
  congrArg (dg a s+·) (Nat.shiftLeft_eq (Pan.colF s l) 256)
theorem colF_eq (s : ℕ) (g : ℕ → ℕ) (n : ℕ) : Pan.colF s ((List.range n).map g) = ∑ k ∈ range n, dg (g k) s*2^(256*k) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [colF_cons,ih,sum_range_succ',mul_zero,pow_zero,mul_one,sum_mul,add_comm]
    refine congrArg₂ (·+·) (sum_congr rfl fun k _ => ?_) rfl
    show dg (g (k+1)) s*2^(256*k)*2^256 = dg (g (k+1)) s*2^(256*(k+1))
    rw [mul_add,pow_add,mul_one,mul_assoc]

/-- a table row, orders below 20 -/
def RowP (r : ℕ) : Prop := ∃ e : ℕ → ℕ, r = ∑ i ∈ range 20, e i*2^(256*i) ∧ ∀ i, e i ≤ 2^105

theorem list_sum_lt {α : Type} (g : α → ℕ) (B : ℕ) : ∀ Z : List α, (∀ x ∈ Z, g x ≤ B) → (Z.map g).sum ≤ Z.length*B
  | [], _ => by simp
  | a::Z, h => by
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (list_sum_lt g B Z fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a List.mem_cons_self)
theorem list_sum_exch {α : Type} (g : α → ℕ → ℕ) (n : ℕ) : ∀ Z : List α,
    (Z.map fun x => ∑ i ∈ range n, g x i).sum = ∑ i ∈ range n, (Z.map fun x => g x i).sum
  | [] => by simp
  | a::Z => by simp only [List.map_cons,List.sum_cons]; rw [list_sum_exch g n Z,sum_add_distrib]
/-- a digit of a sum of products -/
theorem dg_sum {α : Type} (Z : List α) (r d : α → ℕ) (hr : ∀ x ∈ Z, RowP (r x)) (hd : ∀ x ∈ Z, d x ≤ 2^125) (hl : Z.length ≤ 3000) {n : ℕ} (hn : n < 20) :
    dg ((Z.map fun x => r x*d x).sum) (256*n) = (Z.map fun x => dg (r x) (256*n)*d x).sum := by
  classical
  choose! e he using hr
  have k₁ : ∀ x ∈ Z, dg (r x) (256*n) = e x n := fun x hx => by
    rw [dg_eq,(he x hx).1]; exact digit_sum hn fun i _ => lt_of_le_of_lt ((he x hx).2 i) (by norm_num)
  have k₂ : (Z.map fun x => r x*d x).sum = ∑ i ∈ range 20, (Z.map fun x => e x i*d x).sum*2^(256*i) := by
    rw [show (Z.map fun x => r x*d x) = Z.map fun x => ∑ i ∈ range 20, e x i*d x*2^(256*i) from
      List.map_congr_left fun x hx => by rw [(he x hx).1,sum_mul]; exact sum_congr rfl fun i _ => by ring,list_sum_exch]
    exact sum_congr rfl fun i _ => by rw [←List.sum_map_mul_right]
  rw [dg_eq,k₂,digit_sum hn fun i _ => ?_]
  · exact congrArg List.sum (List.map_congr_left fun x hx => by rw [k₁ x hx])
  · refine lt_of_le_of_lt (list_sum_lt _ (2^105*2^125) Z fun x hx => Nat.mul_le_mul ((he x hx).2 i) (hd x hx)) ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by norm_num)

theorem pn_dg {U : ℕ} (h : PN U) {n : ℕ} (hn : n < 24) : dg U (256*n) ≤ 2^125 := by
  obtain ⟨p,hp⟩ := h; rw [dg_eq]; exact (hp.ltD n hn).le
theorem pn_sum {U : ℕ} (h : PN U) : ∑ k ∈ range 24, dg U (256*k)*2^(256*k) = U := by
  obtain ⟨p,hp⟩ := h
  conv_rhs => rw [hp.sumD]
  exact sum_congr rfl fun k hk => by rw [dg_eq,hp.digitD (mem_range.mp hk)]

/-- what is needed of the pairs (row, value) -/
structure PrsOk (f : ℕ × ℕ → ℕ) (Z : Prs) : Prop where
  row : ∀ x ∈ Z, RowP x.1
  val : ∀ x ∈ Z, PN (f x.2)
  len : Z.length ≤ 3000
/-- **a column of the lists of digits is the packed moment** -/
theorem colF_DL {f : ℕ × ℕ → ℕ} {Z : Prs} (h : PrsOk f Z) {n : ℕ} (hn : n < 20) :
    Pan.colF (256*n) (DL f Z) = (Z.map fun x => dg x.1 (256*n)*f x.2).sum := by
  unfold DL
  rw [colF_eq,show (Z.map fun x => dg x.1 (256*n)*f x.2) = Z.map fun x => ∑ k ∈ range 24, dg x.1 (256*n)*dg (f x.2) (256*k)*2^(256*k) from
    List.map_congr_left fun x hx => by conv_lhs => rw [←pn_sum (h.val x hx)]
                                       rw [mul_sum]; exact sum_congr rfl fun k _ => by ring,list_sum_exch]
  refine sum_congr rfl fun k hk => ?_
  rw [dg_sum Z (fun x => x.1) (fun x => dg (f x.2) (256*k)) h.row (fun x hx => pn_dg (h.val x hx) (mem_range.mp hk)) h.len hn,←List.sum_map_mul_right]

/-- the real moment of order `n` over pairs -/
noncomputable def mo (f : ℕ × ℕ → ℕ) (Z : Prs) (n : ℕ) (v : ℝ) : ℝ := (Z.map fun x => (dg x.1 (256*n):ℝ)/2^104*val (f x.2) v).sum
/-- sum of the weights -/
noncomputable def wt (Z : Prs) (n : ℕ) : ℕ := (Z.map fun x => dg x.1 (256*n)).sum

theorem rowP_dg {r : ℕ} (h : RowP r) {n : ℕ} (hn : n < 20) : dg r (256*n) ≤ 2^105 := by
  obtain ⟨e,h₁,h₂⟩ := h
  rw [dg_eq,h₁,digit_sum hn fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num)]; exact h₂ n
theorem lin_sum {f : ℕ × ℕ → ℕ} {n : ℕ} (hn : n < 20) : ∀ {Z : Prs}, (∀ x ∈ Z, RowP x.1) → (∀ x ∈ Z, PN (f x.2)) →
    Lin 24 (((Z.map fun x => dg x.1 (256*n)*f x.2).sum:ℕ)-N0*(wt Z n:ℕ)) (Z.length*(2^105*2^124)) (fun v => 2^208*mo f Z n v)
  | [], _, _ => by
    refine ((Lin.zero (D:=24)).mono (by simp)).cast (by simp [wt]) |>.of_eq fun v => ?_
    simp [mo]
  | a::Z, h₁, h₂ => by
    have ih := lin_sum hn (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx))
    have hr := rowP_dg (h₁ a List.mem_cons_self) hn
    have hp := ((Lin.of (h₂ a List.mem_cons_self)).smul (dg a.1 (256*n):ℤ))
    refine (((hp.add ih).mono ?_).cast ?_).of_eq fun v => ?_
    · rw [List.length_cons,abs_of_nonneg (Int.natCast_nonneg _)]
      have : ((dg a.1 (256*n):ℕ):ℤ) ≤ 2^105 := by exact_mod_cast hr
      push_cast; nlinarith
    · simp only [wt,List.map_cons,List.sum_cons]; push_cast; ring
    · simp only [mo,List.map_cons,List.sum_cons]; push_cast; ring
end PanD
end

/- Source module: DC -/
@[expose] public section

/-! Lane D, part C: the twenty moments. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T20 M20 B20 Y1)

/-- `U` holds `f` up to `r` -/
def Near (U : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop := PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v| ≤ r
def desc (a n : ℕ) (f : ℕ → ℕ) : List ℕ := ((List.range' a n).map f).reverse
def asc (a n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range' a n).map f
theorem desc_succ (a n : ℕ) (f : ℕ → ℕ) : desc a (n+1) f = f (a+n)::desc a n f := by
  unfold desc
  rw [List.range'_concat,List.map_append,List.reverse_append,one_mul]; rfl
theorem asc_succ (a n : ℕ) (f : ℕ → ℕ) : asc a (n+1) f = f a::asc (a+1) n f := by
  unfold asc; rw [List.range'_succ]; rfl
theorem desc_low (a n : ℕ) (f : ℕ → ℕ) : desc a (n+1) f = desc (a+1) n f++[f a] := by
  unfold desc; rw [List.range'_succ,List.map_cons,List.reverse_cons]
theorem desc_congr {a n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, a ≤ i → i < a+n → f i = g i) : desc a n f = desc a n g := by
  unfold desc
  exact congrArg List.reverse (List.map_congr_left fun i hi => by rw [List.mem_range'_1] at hi; exact h i hi.1 hi.2)
theorem asc_congr {a n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, a ≤ i → i < a+n → f i = g i) : asc a n f = asc a n g := by
  unfold asc
  exact List.map_congr_left fun i hi => by rw [List.mem_range'_1] at hi; exact h i hi.1 hi.2
theorem desc_rev (a n : ℕ) (f : ℕ → ℕ) : (desc a n f).reverse = asc a n f := List.reverse_reverse _

/-! ### The recursion of `momsD` -/
def StepL (E : ℕ) (Q : ℕ → Prop) : Prop := ∀ k : ℕ → List ℕ, red T20 M20 120 [] E k = [] ∨ ∃ U, red T20 M20 120 [] E k = k U ∧ Q U
noncomputable def mrec (R L : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ acc => acc) (fun _ ih s e ke acc =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF s R) (Pan.colF s L)) e) B20) (Nat.land ke Y1)) fun x =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Pan.colF (Nat.add s 256) R) B20) (Pan.colF (Nat.add s 256) L)) fun y =>
      ih (Nat.add s 512) 0 (Nat.shiftRight ke 6144) (y::x::acc)) N
theorem mrec_ok {R L : List ℕ} {e ke : ℕ} {Q : ℕ → ℕ → Prop} {M : ℕ}
    (hE : ∀ i < M, StepL (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF (512*i) R) (Pan.colF (512*i) L)) (if i = 0 then e else 0)) B20)
      (Nat.land (ke >>> (6144*i)) Y1)) (Q (2*i)))
    (hO : ∀ i < M, StepL (Nat.sub (Nat.add (Pan.colF (512*i+256) R) B20) (Pan.colF (512*i+256) L)) (Q (2*i+1))) :
    ∀ (N i : ℕ) (acc : List ℕ), i+N = M → mrec R L N (512*i) (if i = 0 then e else 0) (ke >>> (6144*i)) acc = [] ∨
      ∃ m, mrec R L N (512*i) (if i = 0 then e else 0) (ke >>> (6144*i)) acc = desc (2*i) (2*N) m++acc ∧ ∀ n, 2*i ≤ n → n < 2*i+2*N → Q n (m n)
  | 0, i, acc, _ => Or.inr ⟨fun _ => 0,rfl,fun n h h' => by omega⟩
  | N+1, i, acc, h => by
    rcases hE i (by omega) (fun x =>
      red T20 M20 120 [] (Nat.sub (Nat.add (Pan.colF (Nat.add (512*i) 256) R) B20) (Pan.colF (Nat.add (512*i) 256) L)) fun y =>
      mrec R L N (Nat.add (512*i) 512) 0 (Nat.shiftRight (ke >>> (6144*i)) 6144) (y::x::acc)) with h₁ | ⟨x,h₁,hx⟩
    · exact Or.inl h₁
    rcases hO i (by omega) (fun y => mrec R L N (Nat.add (512*i) 512) 0 (Nat.shiftRight (ke >>> (6144*i)) 6144) (y::x::acc)) with h₂ | ⟨y,h₂,hy⟩
    · exact Or.inl (h₁.trans h₂)
    have e₁ : Nat.add (512*i) 512 = 512*(i+1) := rfl
    have e₂ : Nat.shiftRight (ke >>> (6144*i)) 6144 = ke >>> (6144*(i+1)) := by
      show (ke >>> (6144*i)) >>> 6144 = _
      rw [←Nat.shiftRight_add,mul_add,mul_one]
    have e₃ : (0:ℕ) = if i+1 = 0 then e else 0 := by rw [if_neg (Nat.succ_ne_zero i)]
    have h₃ := h₁.trans h₂
    rw [e₁,e₂] at h₃
    have h₄ := mrec_ok hE hO N (i+1) (y::x::acc) (by omega)
    rw [←e₃] at h₄
    rcases h₄ with h₄ | ⟨m,h₄,hm⟩
    · exact Or.inl (h₃.trans h₄)
    refine Or.inr ⟨fun n => if n = 2*i then x else if n = 2*i+1 then y else m n,h₃.trans (h₄.trans ?_),fun n a b => ?_⟩
    · rw [show 2*(N+1) = 2*N+1+1 by ring,desc_low,desc_low,List.append_assoc,List.append_assoc,show 2*i+1+1 = 2*(i+1) by ring]
      have e₄ : desc (2*(i+1)) (2*N) (fun n => if n = 2*i then x else if n = 2*i+1 then y else m n) = desc (2*(i+1)) (2*N) m :=
        desc_congr fun n a b => by rw [if_neg (by omega),if_neg (by omega)]
      rw [e₄]; simp
    · (try dsimp only)
      split_ifs with c d
      · rw [c]; exact hx
      · rw [d]; exact hy
      · exact hm n (by omega) (by omega)

variable {f : ℕ × ℕ → ℕ} {R L : Prs}
theorem mom_even (hR : PrsOk f R) (hL : PrsOk f L) {i U₀ z : ℕ} (hi : i < 10) (h₀ : PN U₀)
    (hz : z = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i))) :
    StepL (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF (512*i) (DL f R)) (Pan.colF (512*i) (DL f L))) (if i = 0 then 2^104*U₀ else 0)) B20) z)
      fun U => Near U (fun v => ((if i = 0 then val U₀ v else 0)+(mo f R (2*i) v+(-1)^(2*i)*mo f L (2*i) v))/2^16) (24/2^104) := by
  intro k
  have e : 512*i = 256*(2*i) := by ring
  have hn : 2*i < 20 := by omega
  rw [e,colF_DL hR hn,colF_DL hL hn]
  have l₀ : Lin 24 ((if i = 0 then 2^104*U₀ else 0:ℕ)-N0*(if i = 0 then 2^104 else 0:ℕ)) (2^104*2^124) (fun v => 2^208*(if i = 0 then val U₀ v else 0)) := by
    split_ifs with c
    · exact (((Lin.of h₀).smul (2^104)).mono (by norm_num)).cast (by push_cast; ring) |>.of_eq fun v => by push_cast; ring
    · exact ((Lin.zero.mono (by norm_num)).cast (by simp)).of_eq fun v => by simp
  have l := (l₀.add ((lin_sum hn hR.row hR.val).add (lin_sum hn hL.row hL.val)))
  have hl₁ : (R.length:ℤ) ≤ 3000 := by exact_mod_cast hR.len
  have hl₂ : (L.length:ℤ) ≤ 3000 := by exact_mod_cast hL.len
  rcases red_lin Pan.rc20 ([]:List ℕ) k (l.mono (by nlinarith)) (b:=z)
      (a:=(R.map fun x => dg x.1 (256*(2*i))*f x.2).sum+(L.map fun x => dg x.1 (256*(2*i))*f x.2).sum+(if i = 0 then 2^104*U₀ else 0)+B20) (by
    rw [hz]
    push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have := h₃ v hv
  convert this using 3
  rw [pow_mul,neg_one_sq,one_pow]; ring
theorem mom_odd (hR : PrsOk f R) (hL : PrsOk f L) {i : ℕ} (hi : i < 10) (hz : wt R (2*i+1) = wt L (2*i+1)) :
    StepL (Nat.sub (Nat.add (Pan.colF (512*i+256) (DL f R)) B20) (Pan.colF (512*i+256) (DL f L)))
      fun U => Near U (fun v => (mo f R (2*i+1) v+(-1)^(2*i+1)*mo f L (2*i+1) v)/2^16) (24/2^104) := by
  intro k
  have e : 512*i+256 = 256*(2*i+1) := by ring
  have hn : 2*i+1 < 20 := by omega
  rw [e,colF_DL hR hn,colF_DL hL hn]
  have l := (lin_sum hn hR.row hR.val).add ((lin_sum hn hL.row hL.val).smul (-1))
  have hl₁ : (R.length:ℤ) ≤ 3000 := by exact_mod_cast hR.len
  have hl₂ : (L.length:ℤ) ≤ 3000 := by exact_mod_cast hL.len
  rcases red_lin Pan.rc20 ([]:List ℕ) k (l.mono (by rw [abs_neg,abs_one]; nlinarith)) (b:=(L.map fun x => dg x.1 (256*(2*i+1))*f x.2).sum)
      (a:=(R.map fun x => dg x.1 (256*(2*i+1))*f x.2).sum+B20) (by
    have hz' : (wt R (2*i+1):ℤ) = wt L (2*i+1) := by exact_mod_cast hz
    push_cast; rw [hz']; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have := h₃ v hv
  convert this using 3
  rw [pow_succ,pow_mul,neg_one_sq,one_pow]; push_cast; ring

/-- the exact combination that the moment `n` holds -/
noncomputable def tot (f : ℕ × ℕ → ℕ) (U₀ : ℕ) (R L : Prs) (n : ℕ) (v : ℝ) : ℝ :=
  (if n = 0 then val U₀ v else 0)+(mo f R n v+(-1)^n*mo f L n v)
/-- **the twenty moments** -/
theorem momsD_ok (hR : PrsOk f R) (hL : PrsOk f L) {U₀ ke : ℕ} (h₀ : PN U₀)
    (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i)))
    (hw : ∀ i < 10, wt R (2*i+1) = wt L (2*i+1)) :
    Pan.momsD (2^104*U₀) ke (DL f R) (DL f L) = [] ∨ ∃ m, Pan.momsD (2^104*U₀) ke (DL f R) (DL f L) = desc 0 20 m ∧
      ∀ n < 20, Near (m n) (fun v => tot f U₀ R L n v/2^16) (24/2^104) := by
  have h := mrec_ok (R:=DL f R) (L:=DL f L) (e:=2^104*U₀) (ke:=ke) (M:=10) (Q:=fun n U => Near U (fun v => tot f U₀ R L n v/2^16) (24/2^104))
    (fun i hi k => ?_) (fun i hi k => ?_) 10 0 [] rfl
  · rw [mul_zero,mul_zero,if_pos rfl,Nat.shiftRight_zero,mul_zero] at h
    simp only [List.append_nil] at h
    rcases h with h | ⟨m,h₁,h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨m,h₁,fun n hn => h₂ n (Nat.zero_le _) (by omega)⟩
  · have := mom_even hR hL hi h₀ (hk i hi) k
    simpa only [tot,show (2*i = 0) = (i = 0) by simp] using this
  · have := mom_odd hR hL hi (hw i hi) k
    simpa only [tot,if_neg (Nat.succ_ne_zero (2*i)),zero_add] using this
end PanD
end

/- Source module: DD -/
@[expose] public section

/-! Lane D, part D: centring of the moments and the coefficients of the force and price polynomials. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T4 M4 B4 K1 K1c K2a K2b K2c BK1 BK2 Pc Kc)

theorem val_cap {U : ℕ} (h : PN U) {v : ℝ} (hv : |v| ≤ 1) : |val U v| ≤ 2^25 := by
  obtain ⟨p,hp⟩ := h
  rw [hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^124) fun k _ => ?_).trans (by rw [sum_const,card_range]; norm_num))
  rw [abs_mul]
  have : |(p.coeff k:ℝ)| ≤ 2^124 := by exact_mod_cast hp.coeff_abs k
  exact (mul_le_mul this (ev_bound hv k) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
theorem val_N0 (v : ℝ) : val N0 v = 0 := by
  have h : Pol N0 0 := ⟨fun k _ => by simp,fun k => by simp,fun k => by simp,by simp [pkz]⟩
  rw [h.valD]; simp
theorem pn_N0 : PN N0 := ⟨0,fun k _ => by simp,fun k => by simp,fun k => by simp,by simp [pkz]⟩

/-! ### Centring -/
/-- exact centred moments from the moments `m`, `d` and the weight `z`; `x` = 4 × centre -/
noncomputable def Bn (x : ℕ) (m z : ℕ) (v : ℝ) : ℝ := 2^16/540*val m v-x/540*(z/2^104)
noncomputable def Dn (x : ℕ) (m d z : ℕ) (v : ℝ) : ℝ := 2^32/540^2*val d v-2*(x/540)*(2^16/540*val m v)+(x/540)^2*(z/2^104)

theorem fl_err {k a b : ℕ} {A B : ℝ} (hA : (a:ℝ) = A) (hB : (b:ℝ) = B) (h : k = a/b) (hb : 0 < b) : |(k:ℝ)-A/B| ≤ 1 := by
  rw [←hA,←hB]
  have h₁ := Nat.div_add_mod a b
  have h₂ := Nat.mod_lt a hb
  rw [←h] at h₁
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h₃ : (b:ℝ)*k+(a%b:ℕ) = a := by exact_mod_cast h₁
  have h₄ : ((a%b:ℕ):ℝ) ≤ b := by exact_mod_cast h₂.le
  have h₅ : (0:ℝ) ≤ (a%b:ℕ) := Nat.cast_nonneg _
  rw [show (k:ℝ)-a/b = -((a%b:ℕ)/b) by rw [←h₃]; field_simp; (try ring),abs_neg,abs_of_nonneg (by positivity)]
  exact (div_le_one hb').mpr h₄

variable {x m d z : ℕ}
theorem cent_b (hx : x ≤ 2^16) (hz : z ≤ 2^117) (hm : PN m) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul (Nat.mul x z) K1c)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul (Nat.mul x z) K1c)) k = k U ∧ Near U (Bn x m z) (1/2^70) := by
  have e₁ : ((BK1:ℕ):ℤ) = B4-N0*K1 := by decide +kernel
  have k₁ : (K1:ℤ) ≤ 2^111 := by decide +kernel
  have k₂ : (K1c:ℤ) ≤ 2^95 := by decide +kernel
  have hc : 0 ≤ (K1:ℤ) := Int.natCast_nonneg _
  have hxz : ((x*z*K1c:ℕ):ℤ) ≤ 2^16*2^117*2^95 := by
    have : x*z*K1c ≤ 2^16*2^117*2^95 := Nat.mul_le_mul (Nat.mul_le_mul hx hz) (by exact_mod_cast k₂)
    exact_mod_cast this
  have l := ((Lin.of hm).smul K1).add (Lin.const (-(x*z*K1c:ℕ):ℤ) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_right k₁ (by norm_num : (0:ℤ) ≤ 2^124)
      linarith [show (2:ℤ)^111*2^124+2^16*2^117*2^95 ≤ 2^254 by norm_num])) (a:=m*K1+BK1) (b:=x*z*K1c) (by
      rw [Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have h₄ := h₃ v hv
  have c₁ : |(K1:ℝ)-2^120/540| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K1) (a:=2^120) (b:=540) (by decide +kernel) (by norm_num)
  have c₂ : |(K1c:ℝ)-2^104/540| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K1c) (a:=2^104) (b:=540) (by decide +kernel) (by norm_num)
  have hc := val_cap hm hv
  have hxz' : (x:ℝ)*z ≤ 2^133 := by
    have : x*z ≤ 2^16*2^117 := Nat.mul_le_mul hx hz
    exact_mod_cast this.trans_eq (by norm_num)
  have hxz0 : (0:ℝ) ≤ (x:ℝ)*z := by positivity
  push_cast at h₄
  unfold Bn
  generalize val m v = M at *
  generalize val U v = W at *
  generalize (K1:ℝ) = a at *
  generalize (K1c:ℝ) = b at *
  have e : W-(2^16/540*M-x/540*(z/2^104)) = (W-(a*(2^104*M)+-(x*z*b))/2^(104+104))+((a-2^120/540)*M/2^104-(b-2^104/540)*(x*z)/2^208) := by
    field_simp; (try ring)
  rw [e]
  have t₁ : |(a-2^120/540)*M/2^104| ≤ 1*2^25/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul c₁ hc (abs_nonneg _) (by norm_num)) (by positivity)
  have t₂ : |(b-2^104/540)*(x*z)/2^208| ≤ 1*2^133/2^208 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^208 by positivity),abs_of_nonneg hxz0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₂ hxz' hxz0 (by norm_num)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₄ ((abs_sub _ _).trans (add_le_add t₁ t₂))).trans ?_)
  norm_num
theorem cent_d (hx : x ≤ 2^16) (hz : z ≤ 2^117) (hm : PN m) (hd : PN d) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul (Nat.mul x z) x) K2c) (Nat.mul N0 (Nat.mul x K2b))))
      (Nat.mul m (Nat.mul x K2b))) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul (Nat.mul x z) x) K2c) (Nat.mul N0 (Nat.mul x K2b))))
      (Nat.mul m (Nat.mul x K2b))) k = k U ∧ Near U (Dn x m d z) (1/2^58) := by
  have e₁ : ((BK2:ℕ):ℤ) = B4-N0*K2a := by decide +kernel
  have k₁ : (K2a:ℤ) ≤ 2^118 := by decide +kernel
  have k₂ : (K2c:ℤ) ≤ 2^86 := by decide +kernel
  have k₃ : (K2b:ℤ) ≤ 2^103 := by decide +kernel
  have hc : 0 ≤ (K2a:ℤ) := Int.natCast_nonneg _
  have hxz : ((x*z*x*K2c:ℕ):ℤ) ≤ 2^16*2^117*2^16*2^86 := by
    have : x*z*x*K2c ≤ 2^16*2^117*2^16*2^86 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hz) hx) (by exact_mod_cast k₂)
    exact_mod_cast this
  have hxk : ((x*K2b:ℕ):ℤ) ≤ 2^16*2^103 := by
    have : x*K2b ≤ 2^16*2^103 := Nat.mul_le_mul hx (by exact_mod_cast k₃)
    exact_mod_cast this
  have l := (((Lin.of hd).smul K2a).add ((Lin.of hm).smul (-(x*K2b:ℕ):ℤ))).add (Lin.const ((x*z*x*K2c:ℕ):ℤ) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_right k₁ (by norm_num : (0:ℤ) ≤ 2^124)
      have := mul_le_mul_of_nonneg_right hxk (by norm_num : (0:ℤ) ≤ 2^124)
      linarith [show (2:ℤ)^118*2^124+2^16*2^103*2^124+2^16*2^117*2^16*2^86 ≤ 2^254 by norm_num]))
      (a:=d*K2a+BK2+(x*z*x*K2c+N0*(x*K2b))) (b:=m*(x*K2b)) (by
      rw [Nat.cast_add,Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have h₄ := h₃ v hv
  have c₁ : |(K2a:ℝ)-2^136/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2a) (a:=2^136) (b:=540^2) (by decide +kernel) (by norm_num)
  have c₂ : |(K2c:ℝ)-2^104/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2c) (a:=2^104) (b:=540^2) (by decide +kernel) (by norm_num)
  have c₃ : |(K2b:ℝ)-2^121/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2b) (a:=2^121) (b:=540^2) (by decide +kernel) (by norm_num)
  have hc := val_cap hm hv
  have hc' := val_cap hd hv
  have hx' : (x:ℝ) ≤ 2^16 := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have hxz' : (x:ℝ)*z*x ≤ 2^149 := by
    have : x*z*x ≤ 2^16*2^117*2^16 := Nat.mul_le_mul (Nat.mul_le_mul hx hz) hx
    exact_mod_cast this.trans_eq (by norm_num)
  have hxz0 : (0:ℝ) ≤ (x:ℝ)*z*x := by positivity
  push_cast at h₄
  unfold Dn
  generalize val m v = M at *
  generalize val d v = N at *
  generalize val U v = W at *
  generalize (K2a:ℝ) = a at *
  generalize (K2c:ℝ) = b at *
  generalize (K2b:ℝ) = c at *
  have e : W-(2^32/540^2*N-2*(x/540)*(2^16/540*M)+(x/540)^2*(z/2^104)) =
      (W-(a*(2^104*N)+-(x*c)*(2^104*M)+x*z*x*b)/2^(104+104))+(((a-2^136/540^2)*N/2^104-(c-2^121/540^2)*(x*M)/2^104)+(b-2^104/540^2)*(x*z*x)/2^208) := by
    field_simp; (try ring)
  rw [e]
  have t₁ : |(a-2^136/540^2)*N/2^104| ≤ 1*2^25/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul c₁ hc' (abs_nonneg _) (by norm_num)) (by positivity)
  have t₂ : |(b-2^104/540^2)*(x*z*x)/2^208| ≤ 1*2^149/2^208 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^208 by positivity),abs_of_nonneg hxz0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₂ hxz' hxz0 (by norm_num)) (by positivity)
  have t₃ : |(c-2^121/540^2)*(x*M)/2^104| ≤ 1*(2^16*2^25)/2^104 := by
    rw [abs_div,abs_mul,abs_mul (x:ℝ),abs_of_pos (show (0:ℝ) < 2^104 by positivity),abs_of_nonneg hx0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₃ (mul_le_mul hx' hc (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₄ ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add t₁ t₃)) t₂))).trans ?_)
  norm_num

theorem cent_ok (hx : x ≤ 2^16) {ms ds zs : ℕ → ℕ} : ∀ (N : ℕ) (B D : List ℕ) (k : List ℕ → List ℕ → Bool),
    (∀ n < N, zs n ≤ 2^117 ∧ PN (ms n) ∧ PN (ds n)) →
    Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) B D k = false ∨ ∃ b e : ℕ → ℕ,
      Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) B D k = k (asc 0 N b++B) (asc 0 N e++D) ∧
      ∀ n < N, Near (b n) (Bn x (ms n) (zs n)) (1/2^70) ∧ Near (e n) (Dn x (ms n) (ds n) (zs n)) (1/2^58)
  | 0, B, D, k, _ => Or.inr ⟨fun _ => 0,fun _ => 0,rfl,fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N+1, B, D, k, h => by
    obtain ⟨h₁,h₂,h₃⟩ := h N (Nat.lt_succ_self N)
    have e : ∀ m d z (l l' l'' : List ℕ), Pan.cent x (m::l) (d::l') (z::l'') B D k = fc (Nat.mul x z) fun xz =>
      red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul xz K1c)) fun b' =>
      fc (Nat.mul x K2b) fun xk => red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul xz x) K2c) (Nat.mul N0 xk)))
        (Nat.mul m xk)) fun d' => Pan.cent x l l' l'' (b'::B) (d'::D) k := fun _ _ _ _ _ _ => rfl
    rw [desc_succ,desc_succ,desc_succ,zero_add,e,fc_eq]
    rcases cent_b hx h₁ h₂ (fun b' => fc (Nat.mul x K2b) fun xk => red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul (ds N) K2a) BK2)
      (Nat.add (Nat.mul (Nat.mul (Nat.mul x (zs N)) x) K2c) (Nat.mul N0 xk))) (Nat.mul (ms N) xk)) fun d' =>
      Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) (b'::B) (d'::D) k) with h₄ | ⟨U,h₄,hU⟩
    · exact Or.inl h₄
    rw [h₄,fc_eq]
    rcases cent_d hx h₁ h₂ h₃ (fun d' => Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) (U::B) (d'::D) k) with h₅ | ⟨W,h₅,hW⟩
    · exact Or.inl h₅
    rw [h₅]
    rcases cent_ok hx N (U::B) (W::D) k fun n hn => h n (Nat.lt_succ_of_lt hn) with h₆ | ⟨b,c,h₆,h₇⟩
    · exact Or.inl h₆
    refine Or.inr ⟨fun n => if n = N then U else b n,fun n => if n = N then W else c n,h₆.trans ?_,fun n hn => ?_⟩
    · have a₁ : ∀ (g : ℕ → ℕ) (V : ℕ) (l : List ℕ), asc 0 (N+1) (fun n => if n = N then V else g n)++l = asc 0 N g++V::l := fun g V l => by
        have : asc 0 (N+1) (fun n => if n = N then V else g n) = asc 0 N (fun n => if n = N then V else g n)++[V] := by
          unfold asc; rw [List.range'_concat]; simp
        rw [this,List.append_assoc,asc_congr (g:=g) fun i _ hi => by rw [if_neg (by omega)]]; rfl
      rw [a₁,a₁]
    · (try dsimp only)
      split_ifs with c
      · rw [c]; exact ⟨hU,hW⟩
      · exact h₇ n (by omega)
end PanD
end

/- Source module: DE -/
@[expose] public section

/-! Lane D, part E: the coefficients of the force and price polynomials. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T4 M4 B4 Pc Kc)

/-- shifted sequences -/
def shN (z : ℕ) (f : ℕ → ℕ) (n k : ℕ) : ℕ := if n < k then z else f (n-k)
noncomputable def shR (f : ℕ → ℝ) (n k : ℕ) : ℝ := if n < k then 0 else f (n-k)
theorem shN_succ (z : ℕ) (f : ℕ → ℕ) (n k : ℕ) : shN z f (n+1) (k+1) = shN z f n k := by
  unfold shN; rw [Nat.add_sub_add_right]; simp only [Nat.add_lt_add_iff_right]
theorem shN_one (z : ℕ) (f : ℕ → ℕ) (n : ℕ) : shN z f (n+1) 1 = f n := by unfold shN; rw [if_neg (by omega),Nat.add_sub_cancel]
noncomputable def FC (B D Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  8*shR B n 2+256*(n+1)*D (n+1)+16*(n+1)*shR Z n 1-128*(n+1)*B n-16*shR D n 1-shR Z n 3
noncomputable def PC (B D Z : ℕ → ℝ) (n : ℕ) : ℝ := 16*D n+shR Z n 2-8*shR B n 1

def pcL (z : ℕ → ℕ) (n : ℕ) : Pc := ⟨shN 0 z n 1*((n+1)*2^4),shN 0 z n 3,shN 0 z n 2,n+1⟩
theorem pcs_eq (z : ℕ → ℕ) : ∀ (N n : ℕ), Pan.pcs (asc n N z) n (shN 0 z n 1) (shN 0 z n 2) (shN 0 z n 3) = (List.range' n N).map (pcL z)
  | 0, _ => rfl
  | N+1, n => by
    have e : ∀ (a b c x : ℕ) (l : List ℕ), Pan.pcs (x::l) n a b c = fc (Nat.mul a (Nat.shiftLeft (Nat.succ n) 4)) fun p => fc (Nat.succ n) fun n =>
      Pc.mk p c b n::Pan.pcs l n x a b := fun _ _ _ _ _ => rfl
    rw [asc_succ,e,fc_eq,fc_eq,List.range'_succ,List.map_cons]
    have h := pcs_eq z N (n+1)
    rw [shN_one,shN_succ,shN_succ] at h
    rw [show Nat.succ n = n+1 from rfl,h]
    refine congrArg (·::_) ?_
    unfold pcL
    rw [show Nat.shiftLeft (n+1) 4 = (n+1)*2^4 from Nat.shiftLeft_eq _ _]; rfl
theorem pcs_ok (z : ℕ → ℕ) (N : ℕ) : Pan.pcs (asc 0 N z) 0 0 0 0 = (List.range' 0 N).map (pcL z) := pcs_eq z N 0

theorem shN_val (f : ℕ → ℕ) (n k : ℕ) (v : ℝ) : val (shN N0 f n k) v = shR (fun i => val (f i) v) n k := by
  unfold shN shR; split_ifs
  · exact val_N0 v
  · rfl
theorem shN_cast (f : ℕ → ℕ) (n k : ℕ) : (shN 0 f n k:ℝ)/2^104 = shR (fun i => (f i:ℝ)/2^104) n k := by
  unfold shN shR; split_ifs <;> simp
theorem shN_pn {f : ℕ → ℕ} {N : ℕ} (h : ∀ n < N, PN (f n)) {n : ℕ} (hn : n < N) (k : ℕ) : PN (shN N0 f n k) := by
  unfold shN; split_ifs
  · exact pn_N0
  · exact h _ (by omega)
theorem shN_le {f : ℕ → ℕ} {N B : ℕ} (h : ∀ n < N, f n ≤ B) {n : ℕ} (hn : n < N) (k : ℕ) : shN 0 f n k ≤ B := by
  unfold shN; split_ifs
  · exact Nat.zero_le _
  · exact h _ (by omega)

/-- result `U` against a value -/
def At (U : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop := PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v| ≤ r

variable {f c : ℕ} {f₀ c₀ : ℝ}
theorem poly_f (hf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104) (hf' : f ≤ 2^90) {b b2 d d1 zp zm n : ℕ} (hn : n < 20)
    (h₁ : PN b) (h₂ : PN b2) (h₃ : PN d) (h₄ : PN d1) (h₅ : zp ≤ 2^126) (h₆ : zm ≤ 2^117) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft (Nat.mul 128 (n+1)) 1))) (Nat.mul N0 (Nat.add (Nat.mul 128 (n+1)) 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b (Nat.mul 128 (n+1))) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft (Nat.mul 128 (n+1)) 1) 8))) zm) f)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft (Nat.mul 128 (n+1)) 1))) (Nat.mul N0 (Nat.add (Nat.mul 128 (n+1)) 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b (Nat.mul 128 (n+1))) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft (Nat.mul 128 (n+1)) 1) 8))) zm) f)) k = k U ∧
      At U (fun v => (8*val b2 v+256*(n+1)*val d v+zp/2^104-128*(n+1)*val b v-16*val d1 v-zm/2^104)*f₀) (1/2^64) := by
  have e₂ : Nat.shiftLeft (Nat.mul 128 (n+1)) 1 = 128*(n+1)*2 := Nat.shiftLeft_eq _ _
  rw [e₂]
  have hn' : ((n:ℤ)+1) ≤ 20 := by exact_mod_cast hn
  have hn0 : (0:ℤ) ≤ (n:ℤ)+1 := by positivity
  have l := (((((Lin.of h₂).smul 8).add ((Lin.of h₃).smul (256*((n:ℤ)+1)))).add (((Lin.of h₁).smul (-(128*((n:ℤ)+1)))).add ((Lin.of h₄).smul (-16)))).add
    (Lin.const ((zp:ℤ)-zm) (D:=24) (by norm_num))).smul f
  have hz : |(zp:ℤ)-zm| ≤ 2^126 := by
    have a : (zp:ℤ) ≤ 2^126 := by exact_mod_cast h₅
    have b : (zm:ℤ) ≤ 2^126 := by exact_mod_cast h₆.trans (by norm_num)
    rw [abs_le]; constructor <;> linarith [Int.natCast_nonneg zp,Int.natCast_nonneg zm]
  have hfz : (f:ℤ) ≤ 2^90 := by exact_mod_cast hf'
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg (Int.natCast_nonneg f),abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hn0),abs_of_nonneg (mul_nonneg (by norm_num) hn0)]
      have : |(8:ℤ)| * 2^124+256*((n:ℤ)+1)*2^124+(128*((n:ℤ)+1)*2^124+|(-16:ℤ)| * 2^124)+|(zp:ℤ)-zm| ≤ 2^140 := by
        rw [abs_of_pos (by norm_num : (0:ℤ) < 8),show |(-16:ℤ)| = 16 by norm_num]
        nlinarith
      refine (mul_le_mul hfz this (by positivity) (by positivity)).trans (by norm_num)))
    (a:=(8*b2+d*(128*(n+1)*2)+N0*(128*(n+1)+16)+zp)*f+B4) (b:=(b*(128*(n+1))+16*d1+N0*(128*(n+1)*2+8)+zm)*f) (by push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have c₁ := val_cap h₁ hv
  have c₂ := val_cap h₂ hv
  have c₃ := val_cap h₃ hv
  have c₄ := val_cap h₄ hv
  have nr : ((n:ℝ)+1) ≤ 20 := by exact_mod_cast hn
  have nr0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  have z₁ : |(zp:ℝ)-zm| ≤ 2^126 := by exact_mod_cast hz
  push_cast at g
  set S : ℝ := 8*val b2 v+256*(n+1)*val d v+zp/2^104-128*(n+1)*val b v-16*val d1 v-zm/2^104 with hS
  have hS' : |S| ≤ 2^39 := by
    have e : S = 8*val b2 v+256*(((n:ℝ)+1)*val d v)-128*(((n:ℝ)+1)*val b v)-16*val d1 v+((zp:ℝ)-zm)/2^104 := by rw [hS]; ring
    have q₁ : |((n:ℝ)+1)*val d v| ≤ 20*2^25 := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr c₃ (abs_nonneg _) (by norm_num)
    have q₂ : |((n:ℝ)+1)*val b v| ≤ 20*2^25 := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr c₁ (abs_nonneg _) (by norm_num)
    have q₃ : |((zp:ℝ)-zm)/2^104| ≤ 2^22 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
      exact z₁.trans_eq (by norm_num)
    rw [e]
    rw [abs_le] at c₂ c₄ q₁ q₂ q₃ ⊢
    norm_num at c₂ c₄ q₁ q₂ q₃ ⊢
    constructor <;> linarith [c₂.1,c₂.2,c₄.1,c₄.2,q₁.1,q₁.2,q₂.1,q₂.2,q₃.1,q₃.2]
  have e : val U v-S*f₀ = (val U v-(f:ℝ)*S/2^104)+S*(f/2^104-f₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=24/2^104) (d:=2^39*(1/2^104)) ?_ ?_).trans (by norm_num))
  · refine le_of_eq_of_le (congrArg abs ?_) g
    rw [hS]; field_simp; ring
  · rw [abs_mul]; exact mul_le_mul hS' hf (abs_nonneg _) (by positivity)
theorem poly_c (hf : |(c:ℝ)/2^104-c₀| ≤ 1/2^104) (hf' : c ≤ 2^93) {d0 b1 zq : ℕ}
    (h₁ : PN d0) (h₂ : PN b1) (h₅ : zq ≤ 2^117) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) k = k U ∧
      At U (fun v => (16*val d0 v+zq/2^104-8*val b1 v)*c₀) (1/2^64) := by
  rw [show Nat.shiftLeft N0 3 = N0*2^3 from Nat.shiftLeft_eq _ _,show Nat.shiftLeft N0 4 = N0*2^4 from Nat.shiftLeft_eq _ _]
  have l := ((((Lin.of h₁).smul 16).add ((Lin.of h₂).smul (-8))).add (Lin.const (zq:ℤ) (D:=24) (by norm_num))).smul c
  have hz : |(zq:ℤ)| ≤ 2^117 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₅
  have hfz : (c:ℤ) ≤ 2^93 := by exact_mod_cast hf'
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg (Int.natCast_nonneg c)]
      have : |(16:ℤ)| * 2^124+|(-8:ℤ)| * 2^124+|(zq:ℤ)| ≤ 2^140 := by
        rw [abs_of_pos (by norm_num : (0:ℤ) < 16),show |(-8:ℤ)| = 8 by norm_num]; linarith [show (16:ℤ)*2^124+8*2^124+2^117 ≤ 2^140 by norm_num]
      refine (mul_le_mul hfz this (by positivity) (by positivity)).trans (by norm_num)))
    (a:=(16*d0+N0*2^3+zq)*c+B4) (b:=(8*b1+N0*2^4)*c) (by push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have c₁ := val_cap h₁ hv
  have c₂ := val_cap h₂ hv
  have z₁ : |(zq:ℝ)| ≤ 2^117 := by exact_mod_cast hz
  push_cast at g
  set S : ℝ := 16*val d0 v+zq/2^104-8*val b1 v with hS
  have hS' : |S| ≤ 2^39 := by
    have q₃ : |(zq:ℝ)/2^104| ≤ 2^13 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
      exact z₁.trans_eq (by norm_num)
    rw [hS]
    rw [abs_le] at c₂ c₁ q₃ ⊢
    norm_num at c₂ c₁ q₃ ⊢
    constructor <;> linarith [c₂.1,c₂.2,c₁.1,c₁.2,q₃.1,q₃.2]
  have e : val U v-S*c₀ = (val U v-(c:ℝ)*S/2^104)+S*(c/2^104-c₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=24/2^104) (d:=2^39*(1/2^104)) ?_ ?_).trans (by norm_num))
  · refine le_of_eq_of_le (congrArg abs ?_) g
    rw [hS]; field_simp; ring
  · rw [abs_mul]; exact mul_le_mul hS' hf (abs_nonneg _) (by positivity)

variable (hf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104) (hf' : f ≤ 2^90) (hc : |(c:ℝ)/2^104-c₀| ≤ 1/2^104) (hc' : c ≤ 2^93)
include hf hf' hc hc' in
theorem polys_ok {b e z : ℕ → ℕ} (hb : ∀ n < 20, PN (b n)) (he : ∀ n < 21, PN (e n)) (hz : ∀ n < 20, z n ≤ 2^117) :
    ∀ (N n : ℕ) (F C : List ℕ) (k : List ℕ → List ℕ → Bool), n+N = 20 →
    Pan.polys ⟨f,c⟩ ((List.range' n N).map (pcL z)) (asc n N b) (shN N0 b n 1) (shN N0 b n 2) (asc (n+1) N e) (e n) (shN N0 e n 1) F C k = false ∨
    ∃ p q : ℕ → ℕ, Pan.polys ⟨f,c⟩ ((List.range' n N).map (pcL z)) (asc n N b) (shN N0 b n 1) (shN N0 b n 2) (asc (n+1) N e) (e n) (shN N0 e n 1) F C k =
        k (desc n N p++F) (desc n N q++C) ∧
      ∀ i, n ≤ i → i < 20 → At (p i) (fun v => FC (fun i => val (b i) v) (fun i => val (e i) v) (fun i => (z i:ℝ)/2^104) i*f₀) (1/2^64) ∧
        At (q i) (fun v => PC (fun i => val (b i) v) (fun i => val (e i) v) (fun i => (z i:ℝ)/2^104) i*c₀) (1/2^64)
  | 0, n, F, C, k, h => Or.inr ⟨fun _ => 0,fun _ => 0,rfl,fun i h₁ h₂ => by omega⟩
  | N+1, n, F, C, k, h => by
    have hn : n < 20 := by omega
    have E : ∀ (P : Pc) (l : List Pc) (b' : ℕ) (bs : List ℕ) (b1 b2 d : ℕ) (ds : List ℕ) (d0 d1 : ℕ), Pan.polys ⟨f,c⟩ (P::l) (b'::bs) b1 b2 (d::ds) d0 d1 F C k =
      Pc.rec (motive := fun _ => Bool) (fun zp zm zq n => fc (Nat.mul 128 n) fun n1 => 
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft n1 1))) (Nat.mul N0 (Nat.add n1 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b' n1) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft n1 1) 8))) zm) f)) fun x =>
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) fun y => Pan.polys ⟨f,c⟩ l bs b' b1 ds d d0 (x::F) (y::C) k) P := fun _ _ _ _ _ _ _ _ _ _ => rfl
    rw [List.range'_succ,List.map_cons,asc_succ,asc_succ,E]
    unfold pcL
    dsimp only
    rw [fc_eq]
    have hp : shN 0 z n 1*((n+1)*2^4) ≤ 2^126 := by
      refine (Nat.mul_le_mul (shN_le hz hn 1) (Nat.mul_le_mul_right (2^4) (show n+1 ≤ 20 by omega))).trans (by norm_num)
    rcases poly_f hf hf' hn (hb n hn) (shN_pn hb hn 2) (he (n+1) (by omega)) (shN_pn he (by omega : n < 21) 1) hp (shN_le hz hn 3) _ with h₁ | ⟨x,h₁,hx⟩
    · exact Or.inl h₁
    rcases poly_c hc hc' (he n (by omega)) (shN_pn hb hn 1) (shN_le hz hn 2) (fun y => Pan.polys ⟨f,c⟩ ((List.range' (n+1) N).map (pcL z)) (asc (n+1) N b) (b n) (shN N0 b n 1)
        (asc (n+1+1) N e) (e (n+1)) (e n) (x::F) (y::C) k) with h₂ | ⟨y,h₂,hy⟩
    · exact Or.inl (h₁.trans h₂)
    have h₃ := polys_ok hb he hz N (n+1) (x::F) (y::C) k (by omega)
    rw [shN_one,shN_one,shN_succ] at h₃
    rcases h₃ with h₃ | ⟨p,q,h₃,h₄⟩
    · exact Or.inl (h₁.trans (h₂.trans h₃))
    refine Or.inr ⟨fun i => if i = n then x else p i,fun i => if i = n then y else q i,h₁.trans (h₂.trans (h₃.trans ?_)),fun i a b' => ?_⟩
    · have a₁ : ∀ (g : ℕ → ℕ) (V : ℕ) (l : List ℕ), desc n (N+1) (fun i => if i = n then V else g i)++l = desc (n+1) N g++V::l := fun g V l => by
        rw [desc_low,if_pos rfl,List.append_assoc,desc_congr (g:=g) fun i _ hi => by rw [if_neg (by omega)]]; rfl
      rw [a₁,a₁]
    · dsimp only
      split_ifs with c'
      · subst c'
        refine ⟨⟨hx.1,fun v hv => ?_⟩,⟨hy.1,fun v hv => ?_⟩⟩
        · refine le_of_eq_of_le (congrArg (fun t => |val x v-t*f₀|) ?_) (hx.2 v hv)
          (try dsimp only)
          unfold FC
          rw [shN_val,shN_val]
          have := shN_cast z i 1
          have := shN_cast z i 3
          rw [←shN_cast z i 1,←shN_cast z i 3]; push_cast; ring
        · refine le_of_eq_of_le (congrArg (fun t => |val y v-t*c₀|) ?_) (hy.2 v hv)
          try dsimp only
          unfold PC
          rw [shN_val,←shN_cast z i 2]
      · exact h₄ i (by omega) b'
end PanD
end
