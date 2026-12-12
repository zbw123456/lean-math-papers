import MathPapers.Combinatorics.BKWComponentAssembly
import MathPapers.Combinatorics.CGMNPartialColorSearch

/-! Run the local solver only at the least vertex of each component.
The two output vectors are in the original endpoint numbering. -/
namespace MathPapers.Combinatorics.BKWComponentTables
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentAssembly
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def parts (G : Multi n m) := Vector.ofFn (fun x => component G univ x)

theorem part_get (G : Multi n m) (x) : (parts G).get x=component G univ x := BKWRegularize.row_get ..

def root (G : Multi n m) (x : Fin n) : Fin n := ((parts G).get x).min' (by
  rw [part_get]; exact ⟨x,(component_spec G univ (mem_univ x)).1⟩)

theorem root_part (G : Multi n m) (x : Fin n) : (parts G).get (root G x)=(parts G).get x := by
  have inside := min'_mem ((parts G).get x) (show ((parts G).get x).Nonempty from ⟨x,(part_get G x).symm ▸ (component_spec G univ (mem_univ x)).1⟩)
  have mem : root G x∈component G univ x := (part_get G x) ▸ inside
  rw [part_get,part_get]
  exact component_eq_of_mem G (mem_univ x) mem

theorem same_root (G : Multi n m) {x y : Fin n} (eq : (parts G).get x=(parts G).get y) : root G x=root G y := by
  unfold root
  have same {A B : Finset (Fin n)} (e : A=B) (ha : A.Nonempty) (hb : B.Nonempty) : A.min' ha=B.min' hb := by subst B; rfl
  exact same eq _ _

theorem root_root (G : Multi n m) (x : Fin n) : root G (root G x)=root G x := same_root G (root_part G x)

def block (G : Multi n m) (S : Nodes n) (V : Input n C) (E : Input m C) : Table n m C × ℕ :=
  let H := induced G S
  let d := BKWShannon.maxDegree H
  let p := BKWPaletteCost.solve H (d+2) (d+1) (takeInput S V) (takeInput (rows G S) E)
  (p.1.elim (table (fun _ => none)) (fun w => seed G S w.1 w.2),p.2)

def rootMap (P : Vector (Nodes n) n) : Vector (Fin n) n :=
  Vector.ofFn fun x => if h : (P.get x).Nonempty then (P.get x).min' h else x

theorem read_key (G : Multi n m) (x) : (rootMap (parts G)).get x=root G x := by
  have ne : ((parts G).get x).Nonempty := ⟨x,(part_get G x).symm ▸ (component_spec G univ (mem_univ x)).1⟩
  simp only [rootMap,BKWRegularize.row_get,ne,dif_pos,root]

def cellMap (G : Multi n m) (P : Vector (Nodes n) n) (K : Vector (Fin n) n) (V : Input n C) (E : Input m C) :=
  Vector.ofFn fun x => if K.get x=x then block G (P.get x) V E else (table (fun _ => none),0)

def cells (G : Multi n m) (V : Input n C) (E : Input m C) :=
  let P := parts G
  cellMap G P (rootMap P) V E

theorem selected (G : Multi n m) (V : Input n C) (E : Input m C) (x : Fin n) :
    (cells G V E).get (root G x)=block G ((parts G).get x) V E := by
  simp only [cells,cellMap,BKWRegularize.row_get,read_key,root_root,if_pos,root_part]

def outputWith (G : Multi n m) (K : Vector (Fin n) n) (A : Vector (Table n m C × ℕ) n) :=
  table (fun i => entry (A.get (K.get (rootVertex G i))).1 i)

def output (G : Multi n m) (A : Vector (Table n m C × ℕ) n) := outputWith G (rootMap (parts G)) A

def solve (G : Multi n m) (V : Input n C) (E : Input m C) : Option (Vector C n × Vector C m) × ℕ :=
  let P := parts G
  let K := rootMap P
  let a := cellMap G P K V E
  let z := outputWith G K a
  (do
    let v ← BKWVariableLists.decode z.1
    let e ← BKWVariableLists.decode z.2
    pure (v,e), ∑ x,(a.get x).2)

theorem local_valid (G : Multi n m) (S : Nodes n) (V : Input n C) (E : Input m C)
    (can : let H := induced G S
           let d := BKWShannon.maxDegree H
           ∃ z,(BKWPaletteCost.solve H (d+2) (d+1) (takeInput S V) (takeInput (rows G S) E)).1=some z ∧
             totalLegal H (takeInput S V) (takeInput (rows G S) E) z) :
    valid G (lists V E) (active G S) (block G S V E).1 := by
  obtain ⟨z,got,good⟩ := can
  simp only [block,got,Option.elim_some]
  exact seed_valid G S V E _ _ good

end MathPapers.Combinatorics.BKWComponentTables
