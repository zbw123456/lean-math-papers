import MathPapers.Combinatorics.BKWProtocolTime
import Lean.Data.Json

/-! Read labelled multigraphs as JSON. The shared service uses a fresh line per
adaptive query. Even degrees use the direct, locally verified factor algorithm. -/
namespace BKWTotalSixCLI
open Lean MathPapers.Combinatorics
open BKWCut BKWSixRemainder BKWInducedTotal BKWSixFactorColor BKWSixEvenColor BKWMatchingInterface

structure Input where
  vertices : Nat
  edges : Array (Nat × Nat)
  deriving FromJson

def parseGraph (input : Input) : Except String (Multi input.vertices input.edges.size) :=
  if ok : ∀ i : Fin input.edges.size, input.edges[i].1 < input.vertices ∧ input.edges[i].2 < input.vertices ∧
      input.edges[i].1 ≠ input.edges[i].2 then
    .ok ⟨Vector.ofFn (fun e => ⟨input.edges[e].1,(ok e).1⟩),Vector.ofFn (fun e => ⟨input.edges[e].2,(ok e).2.1⟩),
      fun e h => (ok e).2.2 (by simpa only [BKWRegularize.row_get] using congrArg Fin.val h)⟩
  else .error "Edge endpoints must be distinct vertex indices between 0 and vertices-1."

def result {n m k} (G : Multi n m) (out : Option (Colors n m k)) : IO Unit := do
  let some w := out | throw (IO.userError "The solver returned no colouring.")
  unless (decide (ordinary G w)) do throw (IO.userError "Invalid total colouring.")
  IO.println (Json.mkObj [("palette",toJson k),("vertices",toJson (w.1.toArray.map Fin.val)),
    ("edges",toJson (w.2.toArray.map Fin.val))]).compress

abbrev Peer := IO.Process.Child {stdin := .piped,stdout := .piped,stderr := .inherit}

def ask (handle : IO.Ref (Option Peer)) (service : List String) (n) (rows : List (Pair n)) : IO Bool := do
  let child ← match ← handle.get with
    | some child => pure child
    | none => do
      let cmd :: args := service | throw (IO.userError "This input needs the matching service. Supply its executable and arguments after the input file.")
      let child ← IO.Process.spawn {cmd,args := args.toArray,stdin := .piped,stdout := .piped,stderr := .inherit}
      handle.set (some child)
      pure child
  child.stdin.putStrLn (String.mk (BKWMatchingWire.line (BKWMatchingWire.encode n rows)))
  child.stdin.flush
  match (← child.stdout.getLine).trim with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "The matching service returned an invalid response.")

def solve (G : Multi n m) (service : List String) : IO Unit := do
  let D := BKWShannon.maxDegree G
  if e : D ≤ 2 then
    -- The four-colour construction also handles maximum degree zero and one.
    have _bound : ∀ x, (star G x).card ≤ 2 := fun x => (Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ x)).trans e
    result G (degreeTwo G)
  else if parity : D%2=0 then
    result G (evenColor G (D/2) (by omega))
  else
    let handle ← IO.mkRef (none : Option Peer)
    try
      let out ← BKWProtocolTime.drive (ask handle service) (BKWQueryProgram.tree D (by omega) (n+1) G)
      result G out
    finally
      if let some child ← handle.get then
        child.stdin.putStrLn "."
        child.stdin.flush
        let code ← child.wait
        if code != 0 then throw (IO.userError s!"Matching service exited with status {code}.")

end BKWTotalSixCLI

def main (args : List String) : IO Unit := do
  let file :: service := args | throw (IO.userError "Usage: BKWTotalSix.lean graph.json [matching-command args...]")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let input ← IO.ofExcept (Lean.fromJson? (α := BKWTotalSixCLI.Input) json)
  let graph ← IO.ofExcept (BKWTotalSixCLI.parseGraph input)
  BKWTotalSixCLI.solve graph service
