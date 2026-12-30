/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Lean
public meta import Lean.Elab.Command
public meta import Lean

@[expose] public section

/-! `inline% [f, g] t`: `t` with the definitions `f`, `g` unfolded and all redexes reduced, equal subterms shared; the kernel
then has fewer steps. `norm% t`: the normal form of a term of data, computed by the kernel (it must be compared with `t` afterwards). -/
open Lean Meta Elab Term
namespace W21
meta def inlE (ns : List Name) (e : Expr) : MetaM Expr := do
  let e ← Core.transform e (pre := fun e => do
    let e := e.headBeta
    match e.getAppFn with
    | .const n ls =>
      if ns.contains n then
        let some (.defnInfo d) := (← getEnv).find? n | return .continue e
        return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs)
      else return .continue e
    | _ => return .continue e)
  Core.betaReduce e
elab "inline% " "[" ids:ident,* "] " t:term : term <= ty => do
  let ns ← ids.getElems.toList.mapM fun (i : TSyntax `ident) => (realizeGlobalConstNoOverloadWithInfo i.raw : TermElabM Name)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← inlE ns (← instantiateMVars e)
  return ShareCommon.shareCommon' e
/-- a large number in pieces; its decimal form is slow to print -/
meta partial def pieces (n : Nat) : Expr := if n.log2 < 4096 then mkRawNatLit n else
  let k := (n.log2+128)/256*128
  mkApp2 (mkConst ``Nat.add) (pieces (n % 2^k)) (mkApp2 (mkConst ``Nat.shiftLeft) (pieces (n >>> k)) (mkRawNatLit k))
meta partial def norE (env : Environment) (e : Expr) : MetaM Expr := do
  let e ← ofExceptKernelException (Lean.Kernel.whnf env {} e)
  if let .lit (.natVal n) := e then return pieces n
  let .const n _ := e.getAppFn | throwError "norm%: no data {e.getAppFn}"
  let some (.ctorInfo c) := env.find? n | throwError "norm%: no constructor {n}"
  let mut r := e.getAppFn; let mut i := 0
  for a in e.getAppArgs do
    r := .app r (← if i < c.numParams then pure a else norE env a)
    i := i+1
  return r
elab "norm% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  return ShareCommon.shareCommon' (← norE (← getEnv) (← instantiateMVars e))
end W21
