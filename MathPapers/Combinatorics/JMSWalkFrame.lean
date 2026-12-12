import MathPapers.Combinatorics.JMSWalkWork

/-! Recover the third neighbour and both oriented row indices by finite scans. -/
namespace MathPapers.Combinatorics.JMSWalkFrame
open BKWCut BKWVertexGraph BKWCoreSets JMSWalkSearch JMSRingShortest JMSRingFrame Finset
variable {n m k : ℕ}

def first (p : Fin n → Bool) (h : ∃ i, p i = true) : Fin n :=
  ((List.finRange n).find? p).get (List.find?_isSome.mpr (by simpa using h))

theorem first_ok (p : Fin n → Bool) (h : ∃ i, p i = true) : p (first p h) = true := by
  have found : (List.finRange n).find? p = some (first p h) := (Option.some_get _).symm
  exact List.find?_some found

def getCycle (G : Multi n m) (non : 0 < n) (two : minTwo G univ) : Output n :=
  (seek G n).get (by obtain ⟨w,eq,_⟩ := success G non two; rw [eq]; rfl)

theorem shortest (G : Multi n m) (non : 0 < n) (two : minTwo G univ) :
    Shortest G (getCycle G non two).2 := by
  obtain ⟨w,eq,ok⟩ := success G non two
  have read : getCycle G non two = w := Option.some.inj ((Option.some_get _).trans eq)
  rw [read]
  exact ok

def test (G : Multi n m) (v : Circ k → Fin n) (i : Circ k) (x : Fin n) :=
  decide (linked G (v i) x ∧ ∀ j, x ≠ v j)

local instance (G : Multi n m) (e x y) : Decidable (Ends G e x y) := by unfold Ends; infer_instance

def row (G : Multi n m) (x y : Fin n) (link : linked G x y) : Fin m :=
  first (fun e => @decide (Ends G e x y) (by unfold Ends; infer_instance))
    (by obtain ⟨e,h⟩ := link; exact ⟨e,decide_eq_true h⟩)

theorem row_ok (G : Multi n m) (x y : Fin n) (link : linked G x y) : Ends G (row G x y link) x y := by
  unfold row
  apply of_decide_eq_true
  exact first_ok (fun e => decide (Ends G e x y))
    (by obtain ⟨e,h⟩ := link; exact ⟨e,decide_eq_true h⟩)

def complete (G : Multi n m) (v : Circ k → Fin n) (best : Shortest G v)
    (many : ∀ x, 3 ≤ (nbr G univ x).card) (reg : ∀ x, (BKWCut.star G x).card = 3) : Frame G k :=
  let has : ∀ i, ∃ x, test G v i x = true := fun i => by
    obtain ⟨x,h⟩ := third G best many i
    exact ⟨x,decide_eq_true h⟩
  let z (i) := first (test G v i) (has i)
  let good : ∀ i, linked G (v i) (z i) ∧ ∀ j, z i ≠ v j :=
    fun i => of_decide_eq_true (first_ok (test G v i) (has i))
  ⟨v,z,fun i => row G _ _ (best.1.2 i),fun i => row G _ _ (good i).1,
    best,fun i => (good i).2,fun i => row_ok G _ _ (best.1.2 i),
    fun i => row_ok G _ _ (good i).1,reg⟩

def build (G : Multi n m) (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (BKWCut.star G x).card = 3) : Σ k, Frame G k :=
  let many : ∀ x, 3 ≤ (nbr G univ x).card := fun x =>
    ((BKWEightConfigurations.neighbor_count (BKWCubicTableIndex.key_simple G hs) x).trans (reg x)).ge
  let two : minTwo G univ := fun x _ => Nat.le_trans (by decide : 2 ≤ 3) (many x)
  let w := getCycle G non two
  ⟨w.1,complete G w.2 (shortest G non two) many reg⟩

theorem size (G : Multi n m) (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (BKWCut.star G x).card = 3) : (build G non hs reg).1+3 ≤ n := by
  simpa [Circ] using Fintype.card_le_of_injective _ (build G non hs reg).2.best.1.1

end MathPapers.Combinatorics.JMSWalkFrame
