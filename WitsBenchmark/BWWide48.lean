/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBlockCore_M
public import Mathlib.Tactic.Ring


public import WitsBenchmark.BWInl
public import WitsBenchmark.BWDebitA

/- Source module: CP48WideStart_M -/
@[expose] public section

/-! ### CP48WideStart -/
section
-- V14NewActionsWideCode d656cfdbbc715e9f07cfa056669f0b211b7e91768b0196c4dcd5c6fe63b2add0
section

/- Certified-cell arithmetic for the trial 44.864. Signal and noise
   coordinates are in millionths. The risk unit is 10^-24. The
   exponential en, ep lower bounds are directed downward. A zero
   denominator costs a whole unit and cannot pass the final test. -/
namespace Wits.Gaussian.V14.WideBill
open EndBand
set_option maxRecDepth 60000
set_option maxHeartbeats 800000000
set_option Elab.async false

def D : Nat := 1000000
def U : Nat := 44864000
def up (a b : Nat) := a/b + 1
def coord (k j : Nat) := 37864000 + k*j
def far (m M y : Nat) := max (M-y) (y-m)
def root (b : Nat) := en (128*b) (1000*D)
def grow (a : Nat) := en (601*a) (1000*D)
def loss (q : Nat) := en (q*q) (2*D^2)
def gain (q : Nat) := ep (q*q) (2*D^2)
def margin (m M y : Nat) :=
  let b := M-y
  U-m + up (693*(b+310000)*S) (D*root b)
def top (m M y : Nat) :=
  let a := y-m
  M+up (693*(a+310000)*S) (D*grow a)+up (4*S) (loss (far m M y))
def num (y : Nat) :=
  238700*S*S*(100000*grow (y-35899000)+133*S)
def den (m M y : Nat) :=
  100000*loss (far m M y)*gain (y-35899841)*grow (y-35899000)
def lo (m M y : Nat) :=
  let r := den m M y
  let s := num y
  up (r*margin m M y + 8965000*s) (s+r)
def cap (m M l r : Nat) :=
  max (lo m M l) (min (70*D) (top m M r-U))
def peak (l r : Nat) := gain (max (U-r) (l-U))
def safe (m M l r : Nat) :=
  root (M-l)*grow (r-m)*loss (far m M r)*den m M l*peak l r
def cell (m M k j : Nat) :=
  let l := coord k j
  let r := l+k
  if safe m M l r = 0 then D^4
  else up (398943*k*S*cap m M l r^2) (peak l r)

def block (m M k : Nat) : Nat → Nat → Nat
  | _,0 => 0
  | i,n+1 => cell m M k i + block m M k (i+1) n

end Wits.Gaussian.V14.WideBill

end

-- V14NewActionsWideSum 63606eeaf24975d68753416ff24c1bf3183bf80a67898e9cfd80b945f970db70
section
namespace Wits.Gaussian.V14.WideBill
set_option maxRecDepth 60000
set_option maxHeartbeats 800000000
set_option Elab.async false
variable {m M k j h n p q : Nat}
theorem split (m M k j h n : Nat) :
    block m M k j (h+n) = block m M k j h + block m M k (j+h) n := by
  induction h generalizing j with
  | zero => simp only [Nat.zero_add, Nat.add_zero, block]
  | succ h ih =>
    rw [Nat.succ_add,block,ih,block]
    rw [Nat.add_assoc j 1 h,Nat.add_comm 1 h]
    exact (Nat.add_assoc ..).symm

theorem merge (ha : block m M k j h = p) (hb : block m M k (j+h) n = q) :
    block m M k j (h+n) = p+q := by
  rw [split,ha,hb]

end Wits.Gaussian.V14.WideBill

end
end

/-! ### V14NewBandPart0000 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_0 : rows 106280 10 0 9408000000 0 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0004 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_4 : rows 106280 10 0 9408000000 4 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0008 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_8 : rows 106280 10 0 9408000000 8 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0012 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_12 : rows 106280 10 0 9408000000 12 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0016 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_16 : rows 106280 10 0 9408000000 16 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0020 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_20 : rows 106280 10 0 9408000000 20 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0024 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_24 : rows 106280 10 0 9408000000 24 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0028 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_28 : rows 106280 10 0 9408000000 28 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0032 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_32 : rows 106280 10 0 9408000000 32 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end
end

/- Source module: BWWide48 -/
@[expose] public section

/-! Fast form of `WideBill.block`: the same integers with raw operations; the value shared by adjacent cells is passed on. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Wide48
open Wits.Gaussian.V14 EndBand WideBill
open BW BW.Debit
noncomputable section
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
def ss : Nat := raw% 10^23
theorem ss_eq : ss = S := by decide +kernel
def rq (v n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun v => v) (fun _ ih v => force (raw% (v*v)/ss) ih) n v
theorem rq_eq (n : Nat) : ∀ v, rq v n = repeatSquare v n := by
  have h : ∀ n v, repeatSquare v (n+1) = repeatSquare (v*v/S) n := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [repeatSquare,ih v]; rfl
  induction n with
  | zero => intro v; rfl
  | succ n ih =>
    intro v
    rw [h,←ih]
    show force (Nat.div (Nat.mul v v) ss) (fun v => rq v n) = _
    rw [fe,ss_eq]; rfl
/-- ten squarings as one shared term -/
def s10 (x : Nat) : Nat := inl% let x := x*x/ss; let x := x*x/ss; let x := x*x/ss; let x := x*x/ss; let x := x*x/ss;
  let x := x*x/ss; let x := x*x/ss; let x := x*x/ss; let x := x*x/ss; let x := x*x/ss; x
theorem rq_add (a b v : Nat) : rq v (a+b) = rq (rq v a) b := by
  induction a generalizing v with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _
theorem s10_eq (v : Nat) : s10 v = rq v 10 := rfl
theorem s30 (v : Nat) : s10 (s10 (s10 v)) = repeatSquare v 30 := by
  rw [s10_eq,s10_eq,s10_eq,←rq_add,←rq_add,rq_eq]
/-- `en a b` with `z = b*2^30` -/
def nE (z a : Nat) : Nat := s10 (s10 (s10 (inl% ss-((ss*a)/z+1))))
def pE (z a : Nat) : Nat := s10 (s10 (s10 (inl% ss+(ss*a)/z)))
theorem nE_eq (a b : Nat) : nE (b*2^30) a = en a b := by unfold nE; rw [s30,ss_eq]; rfl
theorem pE_eq (a b : Nat) : pE (b*2^30) a = ep a b := by unfold pE; rw [s30,ss_eq]; rfl
def z1 : Nat := raw% 1000*1000000*2^30
def z2 : Nat := raw% 2*1000000^2*2^30
theorem zz : z1 = 1000*D*2^30 ∧ z2 = 2*D^2*2^30 := by decide +kernel
def ro (b : Nat) : Nat := nE z1 (raw% 128*b)
def gr (a : Nat) : Nat := nE z1 (raw% 601*a)
def lo' (q : Nat) : Nat := nE z2 (raw% q*q)
def ga (q : Nat) : Nat := pE z2 (raw% q*q)
theorem ro_eq (b : Nat) : ro b = root b := by unfold ro; rw [zz.1,nE_eq]; rfl
theorem gr_eq (b : Nat) : gr b = grow b := by unfold gr; rw [zz.1,nE_eq]; rfl
theorem lo_eq (b : Nat) : lo' b = loss b := by unfold lo'; rw [zz.2,nE_eq]; rfl
theorem ga_eq (b : Nat) : ga b = gain b := by unfold ga; rw [zz.2,pE_eq]; rfl
def mx (a b : Nat) : Nat := pick (Nat.ble a b) b a
theorem mx_eq (a b : Nat) : mx a b = max a b := by unfold mx; rw [pick_ble]; split <;> omega
def mn (a b : Nat) : Nat := pick (Nat.ble a b) a b
theorem mn_eq (a b : Nat) : mn a b = min a b := by unfold mn; rw [pick_ble]; split <;> omega
def ds (m M y : Nat) : Nat := lo' (mx (raw% M-y) (raw% y-m))
theorem ds_eq (m M y : Nat) : ds m M y = loss (far m M y) := by unfold ds; rw [lo_eq,mx_eq]; rfl
def c0 : Nat := raw% 238700*10^23*10^23
def c1 : Nat := raw% 133*10^23
def c2 : Nat := raw% 693*10^23
def c3 : Nat := raw% 4*10^23
theorem cc : (c0 = 238700*S*S ∧ c1 = 133*S) ∧ (c2 = 693*S ∧ c3 = 4*S) := by decide +kernel
/-- one cell; `f = ds l`, `f' = ds r` -/
def ce (m M k l r f f' : Nat) : Nat := inl%
  let R := ro (M-l); let G := gr (r-m); let P := ga (mx (44864000-r) (l-44864000)); let g := gr (l-35899000)
  let e := 100000*f*ga (l-35899841)*g
  pick (Nat.ble 1 (R*G*f'*e*P))
    (let s := c0*(100000*g+c1); let A := (e*(44864000-m+((c2*(M-l+310000))/(1000000*R)+1))+8965000*s)/(s+e)+1
     let C := mx A (mn 70000000 (M+((c2*(r-m+310000))/(1000000*G)+1)+(c3/f'+1)-44864000)); (398943*k*ss*(C*C))/P+1)
    1000000000000000000000000
theorem nums : D^4 = 1000000000000000000000000 ∧ 70*D = 70000000 := by decide +kernel
theorem ce_eq (m M k j : Nat) : ce m M k (coord k j) (coord k j+k) (ds m M (coord k j)) (ds m M (coord k j+k)) = cell m M k j := by
  obtain ⟨⟨a0,a1⟩,a2,a3⟩ := cc
  unfold ce
  rw [pick_ble,ds_eq,ds_eq,mx_eq,mx_eq,mn_eq]
  simp only [ro_eq,gr_eq,ga_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv]
  rw [a0,a1,a2,a3,ss_eq,←nums.1,←nums.2]
  unfold cell
  generalize coord k j = l
  (try dsimp only)
  generalize l+k = r
  have hs : root (M-l)*grow (r-m)*loss (far m M r)*(100000*loss (far m M l)*gain (l-35899841)*grow (l-35899000))*gain (max (44864000-r) (l-44864000)) = safe m M l r := rfl
  rw [hs]
  by_cases h : safe m M l r = 0
  · rw [if_neg (by omega),if_pos h]
  · rw [if_pos (by omega),if_neg h]
    have e₁ : 693*S*(M-l+310000) = 693*(M-l+310000)*S := by ring
    have e₂ : 693*S*(r-m+310000) = 693*(r-m+310000)*S := by ring
    rw [e₁,e₂,←Nat.pow_two]
    rfl
def bk (m M k n : Nat) : Nat → Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ s => s)
  (fun _ ih l f s => inl% let r := l+k; let f' := ds m M r; force (s+ce m M k l r f f') (ih r f')) n
theorem bk_eq (m M k n : Nat) : ∀ i s, bk m M k n (coord k i) (ds m M (coord k i)) s = s+block m M k i n := by
  induction n with
  | zero => intro i s; rfl
  | succ n ih =>
    intro i s
    show force (Nat.add s (ce m M k (coord k i) (Nat.add (coord k i) k) (ds m M (coord k i)) (ds m M (Nat.add (coord k i) k)))) (bk m M k n (Nat.add (coord k i) k) (ds m M (Nat.add (coord k i) k))) = _
    rw [fe]
    simp only [Nat.add_eq]
    rw [ce_eq]
    have e : coord k i+k = coord k (i+1) := by unfold coord; ring
    rw [e,ih,block,Nat.add_assoc]
def test (m M k i n v : Nat) : Bool := force (raw% 37864000+k*i) fun l => force (ds m M l) fun f => Nat.beq (bk m M k n l f 0) v
theorem block_of {m M k i n v : Nat} (h : test m M k i n v = true) : block m M k i n = v := by
  unfold test at h
  rw [fe,fe] at h
  have h := Nat.eq_of_beq_eq_true h
  have e := bk_eq m M k n i 0
  rw [Nat.zero_add] at e
  exact e.symm.trans h
end
end BW.Wide48
end
