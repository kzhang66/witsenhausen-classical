/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP98Pure005
public import WitsBenchmark.BWRaw
@[expose] public section

/-! Band tests on 1203 lanes of 64 bits. The rows are lower bounds for all choices of the far ends of the two shapes
at a few nodes `k/C` of the mass rate; a band is tested with convex combinations of the rows at two nodes. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false
noncomputable section

/-! ### lanes -/
def top : Nat := Lane.mask
def full : Nat := Nat.sub (Nat.shiftLeft 1 76992) 1
def body : Nat := Nat.sub (Nat.shiftLeft 1 76864) 1
def mn (x y : Nat) : Nat :=
  Nat.sub x (Nat.land (Nat.sub (Nat.add x top) y) (Nat.sub (Nat.land (Nat.sub (Nat.add x top) y) top)
    (Nat.shiftRight (Nat.land (Nat.sub (Nat.add x top) y) top) 63)))
def mn4 (f : Nat → Nat) : Nat := mn (mn (f 0) (f 1)) (mn (f 2) (f 3))
/-- the least of `f 0, ..., f n` -/
def lo (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (f 0) (fun j ih => mn ih (BW.force (Nat.succ j) f)) n
def cell (x j : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 64 j)) 18446744073709551615
def spot (v j : Nat) : Nat := Nat.shiftLeft v (Nat.mul 64 j)
def dup (x : Nat) : Nat := Nat.add (Nat.land x body) (Nat.add (spot (cell x 700) 1201) (spot (cell x 763) 1202))
/-- lane `a` takes the value of lane `b` -/
def sw (x a b : Nat) : Nat := Nat.sub (Nat.add x (spot (cell x b) a)) (spot (cell x a) a)
def adj (x r : Nat) : Nat := BW.pick (Nat.ble 42 r) (sw (sw x 763 1202) 700 1201) (BW.pick (Nat.ble 40 r) (sw x 763 1202) x)
def cls (r : Nat) : Nat := BW.pick (Nat.ble 42 r) 42 (BW.pick (Nat.ble 40 r) 40 0)
def flip (x : Nat) : Nat := Nat.land (Polar.mirrorWord x 1) body

/-! ### mass rows -/
def off (b : Bool) (d : Nat) : Nat :=
  BW.pick b (Nat.land (Nat.shiftLeft Gallop.stations (Nat.mul 64 d)) full) (Nat.shiftRight Gallop.stations (Nat.mul 64 d))
def cum (b : Bool) (w : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun d ih => BW.force (Nat.succ d) fun d => Nat.add ih (Nat.mul (w d) (off b d))) n
def cumOne (b : Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun d ih => Nat.add ih (BW.force (Nat.succ d) (off b))) n
def m33 : Nat := Nat.mul 8589934591 Lane.ones
def mass (b : Bool) (t n : Nat) : Nat :=
  Nat.add (Nat.add (BW.pick b Gallop.stations 0) (cumOne b n))
    (Nat.land (Nat.shiftRight (Nat.add (BW.pick b (Nat.mul (Gallop.tilted b t 0) Gallop.stations) 0) (cum b (Gallop.tilted b t) n)) 31) m33)
def mt (t l : Nat) : Nat := dup (mass true t (Nat.add 38 l))
def mf (t r : Nat) : Nat := dup (mass false t (Nat.add 38 r))

/-! ### rows -/
def two : Nat := Nat.mul 68719476736 Lane.ones
def capL (C l : Nat) : Nat := Nat.mul C (leftPage l)
def capR (C r : Nat) : Nat := Nat.mul C (rightPage r)
/-- least left part -/
def near (C k t : Nat) : Nat := lo (fun l => Nat.add (Nat.mul k (mt t l)) (capL C l)) 50
def fore (C k r : Nat) : Nat :=
  Nat.add (mn4 (fun t => Nat.add (adj (near C k t) (cls r)) (Nat.mul k (mf t r)))) (capR C r)
def wall : Nat := 2305843009213693952
def gate (r : Nat) : Nat :=
  Nat.add (spot wall (BW.pick (Nat.ble 42 r) 700 1201)) (spot wall (BW.pick (Nat.ble 40 r) 763 1202))
def debR (C r : Nat) : Nat := Nat.add (Nat.mul C (dup (Nat.sub (Nat.add two (Ends.cost r)) (rightPage r)))) (gate r)
def debL (C l : Nat) : Nat := Nat.mul C (Nat.sub (Nat.add two (dup (flip (Ends.cost l)))) (leftPage l))
def far (C k t : Nat) : Nat := lo (fun r => Nat.add (Nat.mul k (mf t r)) (debR C r)) 50
def raw (C k l : Nat) : Nat := Nat.add (mn4 (fun t => Nat.add (far C k t) (Nat.mul k (mt t l)))) (debL C l)
def back (C k l : Nat) : Nat := Nat.land (mn (raw C k l) (sw (sw (raw C k l) 763 1202) 700 1201)) body
def turned (C k l : Nat) : Nat := flip (fore C k l)
def discA (r : Nat) : Nat := Nat.shiftRight Polar.rateB (Nat.mul 64 (Nat.add 38 r))
def discB (l : Nat) : Nat := flip (Nat.shiftRight Polar.rateA (Nat.mul 64 (Nat.add 38 l)))
/-- least rows over the far shapes `27..27+j`, with the bridge payment -/
def deepB (C k j : Nat) : Nat := lo (fun n => Nat.add (back C k (Nat.add n 27)) (Nat.mul C (discB (Nat.add n 27)))) j
def deepT (C k j : Nat) : Nat := lo (fun n => Nat.add (turned C k (Nat.add n 27)) (Nat.mul C (discB (Nat.add n 27)))) j

/-! ### tests -/
def seg (l r v : Nat) : Nat := Nat.shiftLeft (Nat.land (Nat.mul v Lane.ones) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 (Nat.sub (Nat.succ r) l))) 1)) (Nat.mul 64 l)
def mx (x y : Nat) : Nat := Nat.add x (Nat.sub y (mn x y))
def goal (s : Nat) : Nat := mx
  (mx (seg 500 (700+s) (Polar.inner s)) (seg 470 (730+s) (Polar.outer s)))
  (mx (seg (730+s) (763+s) (if s ≤ 145 then 16722773451 else 0)) (seg (763+s) (800+s) (if s ≤ 140 then 16715569584 else 0)))
def used (s : Nat) : Nat := Nat.land Lane.ones (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 (Nat.sub 1201 s))) 1)
def barA (D s c : Nat) : Nat := Nat.sub top (Nat.mul (Nat.mul D c) (used s))
def barB (D s c : Nat) : Nat := Nat.sub (barA D s c) (Nat.mul D (Nat.shiftRight (goal s) (Nat.mul 64 s)))
def mix (f : Nat → Nat) (k w k' w' : Nat) : Nat := Nat.add (Nat.mul w (f k)) (Nat.mul w' (f k'))
def test (x y b : Nat) (s : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.add x (Nat.shiftRight y (Nat.mul 64 s))) b) top) top
def rowF (C r k w k' w' : Nat) : Nat := mix (fun k => fore C k r) k w k' w'
def closeAt (C D s k w k' w' p v p' v' r l : Nat) : Bool :=
  BW.both (test (rowF C r k w k' w') (mix (fun k => back C k l) p v p' v') (barA D s 137438953472) s)
    (test (rowF C r k w k' w') (mix (fun k => turned C k l) p v p' v') (barB D s 137438953472) s)
def openAt (C D s k w k' w' p v p' v' r j : Nat) : Bool :=
  BW.force j fun j =>
  BW.both (test (Nat.add (rowF C r k w k' w') (Nat.mul D (discA r))) (mix (fun k => deepB C k j) p v p' v') (barA D s 192441756437) s)
    (test (Nat.add (rowF C r k w k' w') (Nat.mul D (discA r))) (mix (fun k => deepT C k j) p v p' v') (barB D s 192441756437) s)
def small (a b : Nat) : Nat := BW.pick (Nat.ble a b) a b
def big (a b : Nat) : Nat := BW.pick (Nat.ble a b) b a
def firstR (s : Nat) : Nat := big (Nat.sub s 127) (Nat.sub (Nat.div (Nat.add s 1) 2) 54)
def countR (s : Nat) : Nat := Nat.sub (Nat.succ (small 50 (small (Nat.sub s 77) (Nat.sub (Nat.div s 2) 23)))) (firstR s)
/-- the test for spacing `s` with left rate `(w*k+w'*k')/D` and right rate `(v*p+v'*p')/D` -/
def deal (C D s k w k' w' p v p' v' : Nat) : Bool :=
  BW.both (Nat.beq (Nat.mul C (Nat.add w w')) D) (BW.both (Nat.beq (Nat.mul C (Nat.add v v')) D)
  (BW.both (BW.both (Nat.ble C 16777216) (Nat.ble D 16777216)) (BW.both (BW.both (BW.both (Nat.ble k C) (Nat.ble k' C)) (BW.both (Nat.ble p C) (Nat.ble p' C)))
  (BW.both (BW.all (fun r => BW.force (Nat.sub (Nat.sub s 77) r) (closeAt C D s k w k' w' p v p' v' r)) (firstR s) (countR s))
    (BW.all (fun r => openAt C D s k w k' w' p v p' v' r (small 23 (Nat.sub (Nat.sub s r) 105))) 27 (small 24 (Nat.sub s 131)))))))
/-- both orders of the two shapes -/
def pair (C W s k w k' w' p v p' v' : Nat) : Bool :=
  BW.both (deal C (Nat.mul C W) s k w k' w' p v p' v') (deal C (Nat.mul C W) s p v p' v' k w k' w')

end
end Wits.Gaussian.V14.FitPath.Affine.Slab
