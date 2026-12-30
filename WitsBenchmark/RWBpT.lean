/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BpZ
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

@[expose] public section

/-! The table of the packed evaluator by columns, ascending and descending in the lattice, and the short table of the rows, as
literals; one kernel test compares them with the table of the evaluator. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false

public meta section
namespace Bp.Lit
open Lean Elab Command
def f0 : Nat := (1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599*2^264)/2^430
def g0 : Nat := (List.range 40).foldl (fun a k => 2^264-a/((40-k)*36450)) (2^264)
def g1 : Nat := (List.range 40).foldl (fun a k => 2^264-a/((40-k)*18225)) (2^264)
def rows : Array (Array Nat) := Id.run do
  let mut f := f0; let mut g := g0; let mut R := #[]
  for j in [0:2350] do
    let mut p := f/2^40
    let mut t := #[]
    for r in [0:52] do
      t := t.push p; p := p*j/(135*(r+1))
    R := R.push t
    f := f*g/2^264; g := g*g1/2^264
  return R
def pack (a : Array Nat) : Nat := a.foldr (fun x s => (s <<< 512)+x) 0
/-- a large number in pieces; its decimal form is slow to print -/
partial def pieces (n : Nat) : Expr := if n.log2 < 16384 then mkRawNatLit n else
  let k := n.log2/1024/2*1024
  mkApp2 (mkConst ``Nat.add) (pieces (n % 2^k)) (mkApp2 (mkConst ``Nat.shiftLeft) (pieces (n >>> k)) (mkRawNatLit k))
def add (n : Name) (t v : Expr) : CommandElabM Unit := liftCoreM <|
  addDecl (.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }) (forceExpose := true)
def natL : Expr := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
def consE (a l : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) a l
def nilE : Expr := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
elab "mk_tables" : command => do
  let R := rows
  let mut a := #[]; let mut b := #[]
  for r in [0:52] do
    let c := R.map (·[r]!)
    let x := `Bp.F ++ .mkSimple s!"tt{r}"; let y := `Bp.F ++ .mkSimple s!"rr{r}"
    add x (mkConst ``Nat) (pieces (pack c)); add y (mkConst ``Nat) (pieces (pack c.reverse))
    a := a.push x; b := b.push y
  add `Bp.F.TTL natL (a.foldr (fun n l => consE (mkConst n) l) nilE)
  add `Bp.F.RRL natL (b.foldr (fun n l => consE (mkConst n) l) nilE)
  let S := (R.extract 0 1600).map fun t => pack ((t.extract 0 32).map (· / 2^116))
  let mut tl := nilE
  for i in [0:16] do
    let k := 15-i
    let c := (S.extract (100*k) (100*k+100)).foldr (fun v l => consE (mkRawNatLit v) l) tl
    let n := `Bp.F ++ .mkSimple s!"ts{k}"
    add n natL c; tl := mkConst n
  add `Bp.F.TSL natL tl
  add `Bp.F.sA (mkConst ``Nat) (mkRawNatLit (S.foldl (·+·) 0))
  add `Bp.F.sB (mkConst ``Nat) (mkRawNatLit ((S.zipIdx.map fun (v,j) => v*j).foldl (·+·) 0))
end Bp.Lit
end

noncomputable section
namespace Bp.F
open Finset
mk_tables
universe u
def seqL {β : Sort u} (l : List ℕ) (k : List ℕ → β) : β := List.rec (motive := fun _ => β) (k List.nil) (fun a t _ => k (List.cons a t)) l
theorem seqL_eq {β : Sort u} (l : List ℕ) (k : List ℕ → β) : seqL l k = k l := by cases l <;> rfl
def beqL (l : List ℕ) : List ℕ → Bool := List.rec (motive := fun _ => List ℕ → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
  (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b t _ => gd (Nat.beq a b) (ih t)) m) l
theorem beqL_eq (l m : List ℕ) (h : beqL l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b t => exact Bool.noConfusion (h : false = true)
  | cons a l ih => cases m with
    | nil => exact Bool.noConfusion (h : false = true)
    | cons b t =>
      have h : gd (Nat.beq a b) (beqL l t) = true := h
      rw [gd_iff] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih t h.2]
/-- one step of the recurrence for all entries, in reversed order -/
def nx (r : ℕ) (P : List ℕ) : ℕ → List ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc)
  (fun a _ ih j acc => seqN (Nat.div (Nat.mul a j) (Nat.mul (nat_lit 135) (Nat.succ r))) fun b => seqN (Nat.succ j) fun j => ih j (List.cons b acc)) P
/-- first entry highest -/
def pk (l : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
  (fun a _ ih acc => seqN (Nat.add a (Nat.shiftLeft acc (nat_lit 512))) fun acc => ih acc) l
/-- the same in blocks of fifty entries -/
def pkB (l : List ℕ) : ℕ → ℕ → ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun w c acc => Nat.add c (Nat.shiftLeft acc w))
  (fun a _ ih w c acc => seqN (Nat.add a (Nat.shiftLeft c (nat_lit 512))) fun c => seqN (Nat.add w (nat_lit 512)) fun w =>
    Bool.rec (ih w c acc) (seqN (Nat.add c (Nat.shiftLeft acc w)) fun acc => ih (nat_lit 0) (nat_lit 0) acc) (Nat.beq w (nat_lit 25600))) l
theorem pkB_eq (l : List ℕ) (w c acc : ℕ) : pkB l w c acc = pk l (Nat.add c (Nat.shiftLeft acc w)) := by
  induction l generalizing w c acc with
  | nil => rfl
  | cons a l ih =>
    have e : pkB (a::l) w c acc = seqN (Nat.add a (Nat.shiftLeft c (nat_lit 512))) fun c => seqN (Nat.add w (nat_lit 512)) fun w =>
      Bool.rec (pkB l w c acc) (seqN (Nat.add c (Nat.shiftLeft acc w)) fun acc => pkB l (nat_lit 0) (nat_lit 0) acc) (Nat.beq w (nat_lit 25600)) := rfl
    have e2 : pk (a::l) (Nat.add c (Nat.shiftLeft acc w)) = seqN (Nat.add a (Nat.shiftLeft (Nat.add c (Nat.shiftLeft acc w)) (nat_lit 512))) fun acc => pk l acc := rfl
    have h : Nat.add a (Nat.shiftLeft (Nat.add c (Nat.shiftLeft acc w)) 512) = Nat.add (Nat.add a (Nat.shiftLeft c 512)) (Nat.shiftLeft acc (Nat.add w 512)) := by
      show a+(c+acc<<<w)<<<512 = a+c<<<512+acc<<<(w+512)
      simp only [Nat.shiftLeft_eq,pow_add]; ring
    have h0 (x : ℕ) : Nat.add 0 (Nat.shiftLeft x 0) = x := by show 0+x<<<0 = x; simp
    rw [e,e2,seqN_eq,seqN_eq,seqN_eq,seqN_eq,h]
    cases Nat.beq (Nat.add w (nat_lit 512)) (nat_lit 25600)
    · exact ih _ _ _
    · exact (ih _ _ _).trans (by rw [h0])
def chkC (ts : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ => true)
    (fun t _ ih rs r P Q => gd (Nat.beq (pk Q (nat_lit 0)) t) (gd (Nat.beq (pk P (nat_lit 0)) (hd rs))
      (seqL (nx r P (nat_lit 0) List.nil) fun Q => seqL (revL Q List.nil) fun P => ih (tl rs) (Nat.succ r) P Q))) ts
def chkD (ts : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ => true)
    (fun t _ ih rs r P Q => gd (Nat.beq (pkB Q (nat_lit 0) (nat_lit 0) (nat_lit 0)) t) (gd (Nat.beq (pkB P (nat_lit 0) (nat_lit 0) (nat_lit 0)) (hd rs))
      (seqL (nx r P (nat_lit 0) List.nil) fun Q => seqL (revL Q List.nil) fun P => ih (tl rs) (Nat.succ r) P Q))) ts
theorem chkD_eq (ts rs : List ℕ) (r : ℕ) (P Q : List ℕ) : chkD ts rs r P Q = chkC ts rs r P Q := by
  induction ts generalizing rs r P Q with
  | nil => rfl
  | cons t ts ih =>
    have h (l : List ℕ) : pkB l 0 0 0 = pk l 0 := pkB_eq l 0 0 0
    have e : chkD (t::ts) rs r P Q = gd (Nat.beq (pkB Q 0 0 0) t) (gd (Nat.beq (pkB P 0 0 0) (hd rs))
      (seqL (nx r P 0 List.nil) fun Q => seqL (revL Q List.nil) fun P => chkD ts (tl rs) (Nat.succ r) P Q)) := rfl
    have e2 : chkC (t::ts) rs r P Q = gd (Nat.beq (pk Q 0) t) (gd (Nat.beq (pk P 0) (hd rs))
      (seqL (nx r P 0 List.nil) fun Q => seqL (revL Q List.nil) fun P => chkC ts (tl rs) (Nat.succ r) P Q)) := rfl
    rw [e,e2,h,h]
    simp only [seqL_eq,ih]
def low (l : List ℕ) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun a _ ih acc => seqN (Nat.land a m1) fun b => ih (List.cons b acc)) l
def big (tt rr ts : List ℕ) (a b : ℕ) : Bool := seqL table fun T => gd (beqL (tabS T (nat_lit 1600)) ts) (gd (gd (Nat.beq (sumL ts) a) (Nat.beq (zC ts (nat_lit 0)) b))
  (seqL (low T List.nil) fun Q => seqL (revL Q List.nil) fun P => chkC tt rr (nat_lit 0) P Q))
def bigD (tt rr ts : List ℕ) (a b : ℕ) : Bool := seqL table fun T => gd (beqL (tabS T (nat_lit 1600)) ts) (gd (gd (Nat.beq (sumL ts) a) (Nat.beq (zC ts (nat_lit 0)) b))
  (seqL (low T List.nil) fun Q => seqL (revL Q List.nil) fun P => chkD tt rr (nat_lit 0) P Q))
theorem bigD_eq (tt rr ts : List ℕ) (a b : ℕ) : bigD tt rr ts a b = big tt rr ts a b := by unfold bigD big; simp only [seqL_eq,chkD_eq]
theorem bigD_ok : bigD TTL RRL TSL sA sB = true := by decide +kernel
theorem big_ok : big TTL RRL TSL sA sB = true := (bigD_eq _ _ _ _ _).symm.trans bigD_ok
theorem TTL_len : TTL.length = 52 := by decide +kernel
theorem RRL_len : RRL.length = 52 := by decide +kernel
end Bp.F
end
