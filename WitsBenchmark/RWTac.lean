/- Part of the Lean 4.36 version of the v14 development. -/
module
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic
import WitsBenchmark.V14Names
public meta section
/-! A tactic which selects the fast test; it only builds a term which the kernel checks. -/
namespace RW.Hint
open Lean Meta Elab Tactic
def uu : Nat := 10^15
def arM (x : Nat) : Nat := Id.run do
  let mut a := uu*(20000*2^18-x)/(20000*2^18)
  for _ in [0:18] do a := a*a/uu
  return a
def barM (f a : Nat) : Nat := let Q := 10^32; let d := 200*Q-a*f; f-(5*d*d/(734*a*Q)+1)
def pieceM (Z D q x t : Nat) : Nat :=
  let o := Z*arM ((q*(q-4*t)+3)/4)/D; let s := o*uu/(uu+o)
  let r := 40*uu*barM (x*s*10^32/(40*uu)) (2*t)/(x*10^32)
  3989*arM ((t+1)^2)*r*r/(1000000*uu^2)
/-- the shortest window which suffices -/
def window (z l u b h K : Nat) : Option (Nat × Nat) := Id.run do
  let N := min 520 ((5*(l+b)-415)/2)
  let D := 1000^z; let Z := 1105^z-D; let q := 5*(u+b-10+12); let s := 5*l-(h+1)
  let need := (K*400*uu+s*s-1)/(s*s)
  let mut T : Array Nat := #[]
  for v in [0:N] do T := T.push (pieceM Z D q (l+b-57) (80+v))
  let mut best : Option (Nat × Nat) := none
  let mut c := 0
  let mut S := 0
  for v in [0:N] do
    S := S+T[v]!
    while c < v && S-T[c]! ≥ need do
      S := S-T[c]!; c := c+1
    if S ≥ need then
      match best with
      | some (_,n) => if v+1-c < n then best := some (c,v+1-c)
      | none => best := some (c,v+1-c)
  return best
def natOf (e : Expr) : MetaM Nat := do
  let e ← whnf (mkApp2 (mkConst ``Nat.add) (← instantiateMVars e) (mkRawNatLit 0))
  match e with
  | .lit (.natVal n) => return n
  | _ => match (← getNatValue? e) with
    | some n => return n
    | none => throwError "not a number {e}"
def win (e K : Expr) : TacticM (TSyntax `term × TSyntax `term) := do
  let e := (← instantiateMVars e).consumeMData
  unless e.getAppNumArgs == 5 && e.getAppFn.constName! == `Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.budget do throwError "rwk: {e}"
  let v ← e.getAppArgs.mapM fun x => (natOf x : MetaM Nat)
  let K ← natOf K
  match window v[0]! v[1]! v[2]! v[3]! v[4]! K with
  | none => throwError "rwk: no window {v} {K}"
  | some (c,n) => return (quote c,quote n)
def table : List (Name × Name) := let g := `Wits.Gaussian.V14.Geo.OuterTrial.Gain; let r := `Wits.Gaussian.V14.Geo.OuterTrial.Rows60
  [(g ++ `Early.Paid,`RW.Gain.paid_ok),(g ++ `Early.Rows60Extras.Raised,`RW.Gain.rais60_ok),(g ++ `Early.Rows40Advanced.Raised,`RW.Gain.rais40_ok),
   (g ++ `Rows60Rapid.FirstGrid.Region,`RW.Gain.firstG_ok),(g ++ `Rows60Rapid.Band,`RW.Gain.bandG_ok),
   (r ++ `Early.Paid,`RW.Core.paid_ok),(r ++ `Early.Raised,`RW.Core.rais60_ok),(r ++ `FirstGrid.Region,`RW.Core.firstG_ok),(r ++ `Band,`RW.Core.bandG_ok),
   (g ++ `Rows34Harm.HarmBand,`RW.G34.harm_ok),(g ++ `Rows40Harm.HarmBand,`RW.G40.harm_ok),
   (g ++ `Rows40LowCost.Region,`RW.GLow.low_ok),(g ++ `Rows40LowerCost.Region,`RW.G40.lower_ok),
   (g ++ `Rows34Small.Region,`RW.G34.small_ok),(g ++ `Rows34Thirty.Region,`RW.G34.thirty_ok),(g ++ `Rows34Broad.Region,`RW.G34.broad_ok)]
/-- the fast test for the kind of goal at hand -/
elab "rwk" : tactic => withMainContext do
  let g := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some h := g.getAppFn.constName? | throwError "rwk: {g}"
  if h == ``LE.le then
    let (c,n) ← win (g.getArg! 3) (g.getArg! 2)
    evalTactic (← `(tactic| exact $(mkIdent `RW.bud_ok) $c $n (by decide +kernel)))
  else if h == `Wits.Gaussian.V14.Geo.OuterTrial.Rows34.Paid then
    let e ← whnfD g
    let parts ← (do
      let mut e := e; let mut r := #[]
      for _ in [0:5] do
        e := (← whnfD e)
        r := r.push (e.getArg! 0); e := e.getArg! 1
      return r.push e : TacticM (Array Expr))
    let f (e : Expr) : TacticM (TSyntax `term × TSyntax `term) := do
      let e ← if e.isAppOfArity ``LE.le 4 then pure e else whnfR e
      win (e.getArg! 3) (e.getArg! 2)
    let (a,b) ← f parts[3]!
    let (c,d) ← f parts[4]!
    let (u,v) ← f parts[5]!
    evalTactic (← `(tactic| exact $(mkIdent `RW.G34.paid_ok) $a $b $c $d $u $v (by decide +kernel)))
  else match table.lookup h with
    | some t => evalTactic (← `(tactic| exact $(mkIdent t) (by decide +kernel)))
    | none => throwError "rwk: {h}"
end RW.Hint
end
