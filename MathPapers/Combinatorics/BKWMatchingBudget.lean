import MathPapers.Combinatorics.BKWMatchingExtension
import MathPapers.Combinatorics.CompleteTotalLists

/-! Any square complete-bipartite colouring theorem that allows p colours on
a diagonal matching allows them on an arbitrary partial matching. -/
namespace MathPapers.Combinatorics.BKWMatchingBudget

open Finset CompleteTotalLists BKWMatchingExtension

def Diagonal (n : ℕ) : Prop := ∀ (L R : Fin n → Finset ℕ) (E : Fin n → Fin n → Finset ℕ),
  (∀ i, n+1 ≤ (L i).card) → (∀ j, n+2 ≤ (R j).card) →
  (∀ i j, (if i=j then n else n+1) ≤ (E i j).card) → Nonempty (Coloring L R E)

def relabelColumns {a n : ℕ} (f : Equiv.Perm (Fin n)) {L : Fin a → Finset ℕ}
    {R : Fin n → Finset ℕ} {E : Fin a → Fin n → Finset ℕ}
    (c : Coloring L (fun j => R (f j)) (fun i j => E i (f j))) : Coloring L R E where
  l := c.l
  b := fun j => c.b (f.symm j)
  e := fun i j => c.e i (f.symm j)
  lm := c.lm
  bm j := by simpa using c.bm (f.symm j)
  em i j := by simpa using c.em i (f.symm j)
  across i j := c.across i (f.symm j)
  atLeft i j := c.atLeft i (f.symm j)
  atRight i j := c.atRight i (f.symm j)
  inRow i := (c.inRow i).comp f.symm.injective
  inColumn j := c.inColumn (f.symm j)

def swapShores {a b : ℕ} {L : Fin a → Finset ℕ} {R : Fin b → Finset ℕ}
    {E : Fin a → Fin b → Finset ℕ} (c : Coloring L R E) :
    Coloring R L (fun j i => E i j) where
  l := c.b
  b := c.l
  e := fun j i => c.e i j
  lm := c.bm
  bm := c.lm
  em j i := c.em i j
  across j i := (c.across i j).symm
  atLeft j i := c.atRight i j
  atRight j i := c.atLeft i j
  inRow := c.inColumn
  inColumn := c.inRow

theorem on_matching {n : ℕ} (diagonal : Diagonal n) (M : Finset (Pair n)) (hm : Matching M)
    (L R : Fin n → Finset ℕ) (E : Fin n → Fin n → Finset ℕ)
    (left : ∀ i, n+1≤(L i).card) (right : ∀ j, n+2≤(R j).card)
    (budget : ∀ i j, (if (i,j)∈M then n else n+1)≤(E i j).card) :
    Nonempty (Coloring L R E) := by
  obtain ⟨f,acts⟩ := exists_permutation hm
  obtain ⟨c⟩ := diagonal L (fun j => R (f j)) (fun i j => E i (f j)) left (fun j => right (f j)) (by
    intro i j
    change (if i=j then n else n+1) ≤ (E i (f j)).card
    have B := budget i (f j)
    by_cases e : i=j
    · rw [if_pos e]
      split at B <;> omega
    · rw [if_neg e]
      have outside : (i,f j) ∉ M := fun inside => e (f.injective (acts (i,f j) inside))
      rwa [if_neg outside] at B)
  exact ⟨relabelColumns f c⟩

theorem either_shore {n : ℕ} (diagonal : Diagonal n) (M : Finset (Pair n)) (hm : Matching M)
    (L R : Fin n → Finset ℕ) (E : Fin n → Fin n → Finset ℕ)
    (shores : ((∀ i, n+1≤(L i).card) ∧ (∀ j, n+2≤(R j).card)) ∨
      ((∀ i, n+2≤(L i).card) ∧ (∀ j, n+1≤(R j).card)))
    (budget : ∀ i j, (if (i,j)∈M then n else n+1)≤(E i j).card) :
    Nonempty (Coloring L R E) := by
  rcases shores with ⟨l,r⟩ | ⟨l,r⟩
  · exact on_matching diagonal M hm L R E l r budget
  · obtain ⟨w⟩ := on_matching diagonal (M.image Prod.swap) (transpose_matching hm) R L (fun j i => E i j) r l (by
      intro j i
      have membership : (j,i) ∈ M.image Prod.swap ↔ (i,j)∈M := by
        constructor
        · rintro h
          obtain ⟨⟨a,b⟩,inside,e⟩ := mem_image.mp h
          cases e
          exact inside
        · exact fun h => mem_image.mpr ⟨(i,j),h,rfl⟩
      simpa only [membership] using budget i j)
    exact ⟨swapShores w⟩

def deficits {n : ℕ} (E : Fin n → Fin n → Finset ℕ) : Finset (Pair n) :=
  univ.filter (fun ij => (E ij.1 ij.2).card < n+1)

theorem from_actual_sizes {n : ℕ} (diagonal : Diagonal n)
    (L R : Fin n → Finset ℕ) (E : Fin n → Fin n → Finset ℕ)
    (shores : ((∀ i, n+1≤(L i).card) ∧ (∀ j, n+2≤(R j).card)) ∨
      ((∀ i, n+2≤(L i).card) ∧ (∀ j, n+1≤(R j).card)))
    (floor : ∀ i j, n≤(E i j).card) (hm : Matching (deficits E)) : Nonempty (Coloring L R E) := by
  apply either_shore diagonal (deficits E) hm L R E shores
  intro i j
  by_cases small : (E i j).card < n+1
  · simpa [deficits,small] using floor i j
  · simpa [deficits,small] using Nat.le_of_not_gt small

end MathPapers.Combinatorics.BKWMatchingBudget
