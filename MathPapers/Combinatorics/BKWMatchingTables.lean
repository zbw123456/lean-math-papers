import MathPapers.Combinatorics.BKWMatchingObstruction

/-! Indexed square lists and the endpoint-table implementation have equivalent
colourability. Distinct indices count as distinct edges on each fixed shore. -/
namespace MathPapers.Combinatorics.BKWMatchingTables

open Finset CompleteTotalLists BKWCompleteBipartite BKWVariableLists BKWTotalColoring BKWCut
open BKWMatchingObstruction
variable {a b : ℕ}

noncomputable def vertices (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) : Input (a+b) ℕ :=
  Vector.ofFn (Fin.addCases (fun i => (L i).toList) (fun j => (R j).toList))

noncomputable def edges (E : Fin a → Fin b → Finset ℕ) : Input (a*b) ℕ :=
  Vector.ofFn fun e => (E (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).toList

theorem at_left (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (i : Fin a) :
    ((vertices L R).get (left b i)).toFinset=L i := by
  simp [vertices,BKWRegularize.row_get,left]

theorem at_right (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (j : Fin b) :
    ((vertices L R).get (right a j)).toFinset=R j := by
  simp [vertices,BKWRegularize.row_get,right]

theorem at_edge (E : Fin a → Fin b → Finset ℕ) (i : Fin a) (j : Fin b) :
    ((edges E).get (edge i j)).toFinset=E i j := by
  simp only [edges,BKWRegularize.row_get,edge,Equiv.symm_apply_apply,Finset.toList_toFinset]

theorem read_legal {V : Input (a+b) ℕ} {E : Input (a*b) ℕ} {z}
    (ok : totalLegal (graph a b) V E z) :
    Nonempty (Coloring (fun i => (V.get (left b i)).toFinset) (fun j => (V.get (right a j)).toFinset)
      (fun i j => (E.get (edge i j)).toFinset)) := by
  refine ⟨⟨fun i => z.1.get (left b i),fun j => z.1.get (right a j),fun i j => z.2.get (edge i j),
    fun i => List.mem_toFinset.mpr (ok.1.1 _),fun j => List.mem_toFinset.mpr (ok.1.1 _),
    fun i j => List.mem_toFinset.mpr (ok.2.1.1 _),fun i j => ok.1.2 _ _ (cross_linked i j),?_,?_,?_,?_⟩⟩
  · intro i j
    simpa only [first_edge] using (ok.2.2 (edge i j)).1
  · intro i j
    simpa only [second_edge] using (ok.2.2 (edge i j)).2
  · intro i j k eq
    have meet : touch (graph a b) (edge i j) (edge i k) := Or.inl (Or.inl (by simp))
    exact congrArg Prod.snd (finProdFinEquiv.injective (ok.2.1.2 _ _ meet eq))
  · intro j i k eq
    have meet : touch (graph a b) (edge i j) (edge k j) := Or.inr (Or.inr (by simp))
    exact congrArg Prod.fst (finProdFinEquiv.injective (ok.2.1.2 _ _ meet eq))

theorem indexed_iff (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (E : Fin a → Fin b → Finset ℕ) :
    Nonempty (Coloring L R E) ↔ ∃ z, totalLegal (graph a b) (vertices L R) (edges E) z := by
  constructor
  · rintro ⟨c⟩
    exact to_totalLegal _ _ (by simpa only [at_left,at_right,at_edge] using c)
  · rintro ⟨z,ok⟩
    simpa only [at_left,at_right,at_edge] using read_legal ok

theorem bad_tables {n : ℕ} (u v r : Fin n) (ne : u≠v) :
    let V := vertices (leftList u) (fun _ : Fin n => range (n+2))
    let E := edges (edgeList u v r)
    (∀ i, (V.get (left n i)).toFinset.card=n+1) ∧ (∀ j, (V.get (right n j)).toFinset.card=n+2) ∧
    (∀ i j, (E.get (edge i j)).toFinset.card=if (i,j)∈stars u v r then n else n+1) ∧
    ¬ ∃ z, totalLegal (graph n n) V E z := by
  dsimp only
  simp only [at_left,at_right,at_edge]
  have dims := sizes u v r
  exact ⟨dims.1,fun _ => dims.2.1,dims.2.2,fun w => impossible u v r ne ((indexed_iff ..).2 w)⟩

end MathPapers.Combinatorics.BKWMatchingTables
