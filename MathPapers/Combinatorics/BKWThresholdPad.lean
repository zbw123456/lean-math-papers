import MathPapers.Combinatorics.BKWThresholdSharp

/-! Encode arbitrary residual vertex palettes above a prescribed edge assignment. -/
namespace MathPapers.Combinatorics.BKWThresholdPad
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition
variable {n m : ℕ}

def offset (w : Vector ℕ m) := (univ.sup w.get) + 1

def encode (w : Vector ℕ m) (c : ℕ) := offset w + c

def padded (G : Multi n m) (w : Vector ℕ m) (L : Fin n → Finset ℕ) : Input n ℕ :=
  Vector.ofFn fun x => ((L x).image (encode w) ∪ used G w x).sort (· ≤ ·)

theorem bound (w : Vector ℕ m) (e) : w.get e < offset w :=
  Nat.lt_succ_of_le (le_sup (f := w.get) (mem_univ e))

theorem apart (G : Multi n m) (w : Vector ℕ m) (L : Fin n → Finset ℕ) (x) :
    Disjoint ((L x).image (encode w)) (used G w x) := by
  apply disjoint_left.mpr
  intro c hc hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨e,_,eq⟩ := mem_image.mp hu
  exact (not_le.mpr (bound w e)) (eq.symm ▸ (Nat.le_add_right (offset w) i))

theorem read (G : Multi n m) (w : Vector ℕ m) (L : Fin n → Finset ℕ) (x) :
    ((padded G w L).get x).toFinset = (L x).image (encode w) ∪ used G w x := by
  simp [padded,Vector.get]

theorem cardinal (G : Multi n m) (E : Input m ℕ) (w : Vector ℕ m) (good : coloring G E w)
    (L : Fin n → Finset ℕ) (x) :
    ((padded G w L).get x).toFinset.card = (L x).card + (star G x).card := by
  rw [read,card_union_of_disjoint (apart G w L x),card_image_of_injective]
  · unfold used
    rw [card_image_of_injOn (BKWSevenChoice.star_injection G good x)]
  · exact fun _ _ h => Nat.add_left_cancel h

theorem extract (G : Multi n m) (E : Input m ℕ) (w : Vector ℕ m) (L : Fin n → Finset ℕ)
    (v : Vector ℕ n) (ok : totalLegal G (padded G w L) E (v,w)) (x) :
    ∃ c ∈ L x, encode w c = v.get x := by
  have h := List.mem_toFinset.mpr (ok.1.1 x)
  rw [read] at h
  rcases mem_union.mp h with enc|old
  · exact mem_image.mp enc
  obtain ⟨e,he,eq⟩ := mem_image.mp old
  rcases (mem_filter.mp he).2 with rfl|rfl
  · exact ((ok.2.2 e).1 eq).elim
  · exact ((ok.2.2 e).2 eq).elim

theorem reflect (G : Multi n m) (E : Input m ℕ) (w : Vector ℕ m) (L : Fin n → Finset ℕ)
    (v : Vector ℕ n) (ok : totalLegal G (padded G w L) E (v,w)) :
    ∃ f : Fin n → ℕ, (∀ x, f x ∈ L x) ∧ ∀ x y, linked G x y → f x ≠ f y := by
  choose f mem eq using extract G E w L v ok
  refine ⟨f,mem,fun x y rel same => ok.1.2 x y rel ?_⟩
  exact (eq x).symm.trans ((congrArg (encode w) same).trans (eq y))

end MathPapers.Combinatorics.BKWThresholdPad
