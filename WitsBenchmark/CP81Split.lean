/- A closed number as a tree of literals of three cells (8256 bits) each. The kernel hashes a literal by its low bits; pieces that begin inside
the gap of a cell all begin with zeros, collide in its tables and make long sums quadratically slow. The result is not trusted: every use is
followed by an equation that the kernel checks. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatLit
public meta section
namespace Wits.NatLit
open Lean Elab Term Meta

partial def cellPieces (n : Nat) : Expr :=
  if n.log2 < 8256 then mkRawNatLit n else
    let k := 8256 * 2 ^ min 10 (n.log2 / 8256).log2
    mkApp2 (mkConst ``Nat.add) (cellPieces (n % 2 ^ k)) (mkApp2 (mkConst ``Nat.shiftLeft) (cellPieces (n >>> k)) (mkRawNatLit k))

/-- numbers up to 2^19 bits stay literals -/
def splitCells (n : Nat) : Expr := if n.log2 < 524288 then mkRawNatLit n else cellPieces n

def evalCells (s : Term) : TermElabM Expr := do
  let e ← Wits.NatLit.eval s
  match e.rawNatLit? with
  | some n => return splitCells n
  | none => throwError "no literal"

end Wits.NatLit
