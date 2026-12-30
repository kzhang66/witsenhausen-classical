/- `BW.Grid.ck` with plain substitution instead of forced numbers; same values. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWGrid@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Grid
open Wits.Gaussian.Local.Low.GridBound
open BW BW.Debit
noncomputable section
def cuL (u : Nat) : Nat := (fun v => raw% a1+a2*v+(a3*u+v*u)) (raw% u*u)
def rvL (u : Nat) : Nat := (fun v => raw% a1+a2*v-(a3*u+v*u)) (raw% u*u)
def fstL (l r : Nat) : Nat := pick (Nat.ble l r) (pick (Nat.ble r l) sc ((fun u => raw% (un-(rvL u)^8)*bc/(un*u)+1) (raw% r-l)))
  ((fun u => raw% (((fun v => raw% a4*cuL u+v*v) (raw% u*u))^8-ou)*bc/(ou*u)+1) (raw% l-r))
def sndL (l r : Nat) : Nat := pick (Nat.ble l r) (pick (Nat.ble r l) hf ((fun u => raw% ((rvL u)^8*bs+u*un-bu)*bc/(un*(u*u))) (raw% r-l)))
  ((fun u => raw% ((cuL u)^8*bs-(bs+u)*un)*bc/(un*(u*u))) (raw% l-r))
def htL (j : Nat) : Nat := (fun u => (fun v => raw% h0/(100000*(h1+h2*v+(h3*u+v*u))^32)+1) (raw% u*u)) (raw% j*j)
def blL (b2 bt q w lo hi s t r : Nat) : Nat := (fun d => pick (Nat.ble 1 d) (raw% b2*(hi*hi)*(t*t)*r/(10000000000*d)+1) 1200000000000000) (raw% (100-w)*ff+b2*(lo*lo)*s-bt*(5000000000+q*w*1000000))
def mxxL (a b : Nat) : Nat := (fun a => (fun b => pick (Nat.ble a b) b a) b) a
def stL (a b q a2 b2 bt h j : Nat) : Nat := (fun k => (fun w => (fun r => raw% (blL b2 bt q w ((2*j-b)+(a-2*k)) (mxxL (2*k-a) (b-2*j)) ((fun x => sndL x b2) (raw% 2*a*j)) ((fun y => fstL y a2) (raw% 2*b*k)) r)+
    (blL b2 bt q w (2*j+a) (2*k+b) ((fun y => sndL 0 y) (raw% 2*b*k+b2)) ((fun x => fstL 0 x) (raw% 2*a*j+a2)) r)) (htL j)) (sw j)) (raw% j+h)
def ckL (a b q h n cap : Nat) : Bool := (fun a2 b2 => (fun bt =>
  Nat.ble (raw% (Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (stL a b q a2 b2 bt h (raw% i*h))) n)*h) (raw% cap*120000000)) (raw% b2*tt)) (raw% a*a) (raw% b*b)
theorem cuL_eq (u : Nat) : cuL u = cu u := by
  unfold cuL cu; simp only [fe]; (try rfl)
theorem rvL_eq (u : Nat) : rvL u = rv u := by
  unfold rvL rv; simp only [fe]; (try rfl)
theorem fstL_eq (l r : Nat) : fstL l r = fst l r := by
  unfold fstL fst; simp only [fe,cuL_eq,rvL_eq]; (try rfl)
theorem sndL_eq (l r : Nat) : sndL l r = snd l r := by
  unfold sndL snd; simp only [fe,cuL_eq,rvL_eq]; (try rfl)
theorem htL_eq (j : Nat) : htL j = ht j := by
  unfold htL ht; simp only [fe]; (try rfl)
theorem blL_eq (b2 bt q w lo hi s t r : Nat) : blL b2 bt q w lo hi s t r = bl b2 bt q w lo hi s t r := by
  unfold blL bl; simp only [fe]; (try rfl)
theorem mxxL_eq (a b : Nat) : mxxL a b = mxx a b := by
  unfold mxxL mxx; simp only [fe]; (try rfl)
theorem stL_eq (a b q a2 b2 bt h j : Nat) : stL a b q a2 b2 bt h j = st a b q a2 b2 bt h j := by
  unfold stL st; simp only [fe,fstL_eq,sndL_eq,htL_eq,blL_eq,mxxL_eq]; (try rfl)
theorem ckL_eq (a b q h n cap : Nat) : ckL a b q h n cap = ck a b q h n cap := by
  unfold ckL ck; simp only [fe,stL_eq]
  have e : ∀ (f : Nat → Nat) (n : Nat), (Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n : Nat) = BW.sum f 0 n := by
    intro f n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_succ,← ih,Nat.zero_add]; rfl
  rw [e]
theorem checkL {a b q h n cap : Nat} (hc : ckL a b q h n cap = true) : checkGrid a b q h n cap = true := check (by rw [← ckL_eq]; exact hc)
end
end BW.Grid
