import MathPapers.Combinatorics.JMSCodecCorollary

/-! Empty colour type, and string-labelled rows with repeated entries. -/
namespace MathPapers.Combinatorics.JMSCodecExamples
open BKWCut BKWVariableLists JMSCodecAPI

def zero : Multi 0 0 := ⟨#v[],#v[],fun i => Fin.elim0 i⟩
def one : Multi 1 0 := ⟨#v[],#v[],fun i => Fin.elim0 i⟩
def colors : Input 1 String := #v[["a","a","b","c","d","e","f","g"]]
def half : Input 3 String := Vector.replicate 3 ["c","d","e","f","c"]

example : (run zero (fun i : Fin 0 => i) (#v[] : Input 0 Empty) #v[] #v[]).isSome = true := by decide
example : (run one (fun _ => 0) colors #v[] half).isSome = true := by decide
example : (run one (fun _ => 0) colors #v[] (Vector.replicate 3 ["x","y","x","z"])).isSome = false := by
  decide

end MathPapers.Combinatorics.JMSCodecExamples
