import MathPapers.Combinatorics.BKWThresholdSaturated

/-! Edges from a common D-palette force c-choosability on the D-valent support. -/
namespace MathPapers.Combinatorics.BKWThresholdValent
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition BKWThresholdSaturated
  ERTCoreLists BKWThresholdDrop BKWSectionSevenQuestions
variable {n m D c : ℕ}

def Choose (G : Multi n m) (S : Nodes n) (c : ℕ) :=
  ∀ L : Fin n → Finset ℕ, (∀ x ∈ S, c ≤ (L x).card) → ∃ f : Fin n → ℕ,
    (∀ x ∈ S, f x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, linked G x y → f x ≠ f y

def top (G : Multi n m) (D : ℕ) := univ.filter fun x => (star G x).card = D

def pad (D : ℕ) (L : Fin n → Finset ℕ) : Input n ℕ :=
  Vector.ofFn fun x => (range D ∪ (L x).image (D + ·)).sort (· ≤ ·)

theorem read (D : ℕ) (L : Fin n → Finset ℕ) (x) :
    ((pad D L).get x).toFinset = range D ∪ (L x).image (D + ·) := by
  simp [pad,Vector.get]

theorem width (D : ℕ) (L : Fin n → Finset ℕ) (x) :
    ((pad D L).get x).toFinset.card = D + (L x).card := by
  have dis : Disjoint (range D) ((L x).image (D + ·)) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (not_le.mpr (mem_range.mp hi)) (Nat.le_add_right _ _)
  rw [read,card_union_of_disjoint dis,card_range,card_image_of_injective]
  exact fun _ _ h => Nat.add_left_cancel h

theorem extract (G : Multi n m) (L : Fin n → Finset ℕ) {v w}
    (ok : totalLegal G (pad D L) (common m D) (v,w)) {x} (hx : x ∈ top G D) :
    v.get x - D ∈ L x := by
  have mem := List.mem_toFinset.mpr (ok.1.1 x)
  rw [read] at mem
  rcases mem_union.mp mem with old|new
  · rw [←saturated G w ok.2.1 x (mem_filter.mp hx).2] at old
    obtain ⟨e,he,h⟩ := mem_image.mp old
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact ((ok.2.2 e).1 h).elim
    · exact ((ok.2.2 e).2 h).elim
  · obtain ⟨i,hi,eq⟩ := mem_image.mp new
    change D + i = v.get x at eq
    simpa [←eq] using hi

theorem forced (G : Multi n m) (ok : mixedChoosable G (D+c) D) :
    Choose G (top G D) c := by
  intro L widthL
  let R (x) := if x ∈ top G D then L x else range c
  have wide (x) : D+c ≤ ((pad D R).get x).toFinset.card := by
    rw [width]
    by_cases h : x ∈ top G D
    · simpa [R,h] using widthL x h
    · simp [R,h]
  obtain ⟨⟨v,w⟩,good⟩ := ok _ (common m D) wide (fun e => (BKWThresholdSaturated.width m D e).ge)
  have lower (x) (hx : x ∈ top G D) : D ≤ v.get x := by
    by_contra! h
    have old := mem_range.mpr h
    rw [←saturated G w good.2.1 x (mem_filter.mp hx).2] at old
    obtain ⟨e,he,h⟩ := mem_image.mp old
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact (good.2.2 e).1 h
    · exact (good.2.2 e).2 h
  refine ⟨fun x => v.get x - D,fun x hx => ?_,fun x hx y hy rel => ?_⟩
  · simpa [R,hx] using extract G R good hx
  · have ne : v.get x ≠ v.get y := good.1.2 x y rel
    have := lower x hx
    have := lower y hy
    dsimp only
    omega

end MathPapers.Combinatorics.BKWThresholdValent
