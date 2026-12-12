import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-! Inclusion-maximal degree-four bipartite boards. In a five-by-five
board the missing cells form a minimal edge cover. In a four-by-six
board exactly two entries in each row are missing. -/
namespace MathPapers.Combinatorics.BKWTenFourMaximal
open Finset
variable {a b d : ℕ}

abbrev Board (a b : ℕ) := Finset (Fin a × Fin b)

def row (X : Board a b) (i : Fin a) := univ.filter (fun j => (i,j)∈X)

def col (X : Board a b) (j : Fin b) := univ.filter (fun i => (i,j)∈X)

def bounded (d : ℕ) (X : Board a b) := (∀ i, (row X i).card≤d) ∧ ∀ j, (col X j).card≤d

def maximal (d : ℕ) (X : Board a b) := bounded d X ∧ ∀ Y : Board a b, X⊆Y → bounded d Y → Y=X

theorem extend (X : Board a b) (ok : bounded d X) : ∃ Y, X⊆Y ∧ maximal d Y := by
  classical
  let T := (univ : Finset (Board a b)).filter (fun Y => X⊆Y ∧ bounded d Y)
  obtain ⟨Y,hy,most⟩ := exists_max_image T Finset.card ⟨X,mem_filter.mpr ⟨mem_univ _,Subset.rfl,ok⟩⟩
  obtain ⟨sub,valid⟩ := (mem_filter.mp hy).2
  refine ⟨Y,sub,valid,fun Z inc hz => (eq_of_subset_of_card_le inc ?_).symm⟩
  exact most Z (mem_filter.mpr ⟨mem_univ _,sub.trans inc,hz⟩)

theorem add_cell (X : Board a b) (ok : bounded d X) (i : Fin a) (j : Fin b)
    (rr : (row X i).card<d) (cc : (col X j).card<d) : bounded d (insert (i,j) X) := by
  constructor
  · intro y
    by_cases h : y=i
    · subst y
      have eq : row (insert (i,j) X) i=insert j (row X i) := by ext z; simp [row,eq_comm]
      rw [eq]
      exact (card_insert_le _ _).trans rr
    · have eq : row (insert (i,j) X) y=row X y := by ext z; simp [row,h]
      exact eq ▸ ok.1 y
  · intro y
    by_cases h : y=j
    · subst y
      have eq : col (insert (i,j) X) j=insert i (col X j) := by ext z; simp [col,eq_comm]
      rw [eq]
      exact (card_insert_le _ _).trans cc
    · have eq : col (insert (i,j) X) y=col X y := by ext z; simp [col,h]
      exact eq ▸ ok.2 y

theorem blocked (X : Board a b) (max : maximal d X) {i j} (miss : (i,j)∉X) :
    (row X i).card=d ∨ (col X j).card=d := by
  by_contra! h
  have eq := max.2 (insert (i,j) X) (subset_insert ..) (add_cell X max.1 i j
    (lt_of_le_of_ne (max.1.1 _) h.1) (lt_of_le_of_ne (max.1.2 _) h.2))
  exact miss (eq ▸ mem_insert_self _ _)

theorem five_by_five (X : Board 5 5) (max : maximal 4 X) :
    (∀ i, (row X i)ᶜ.Nonempty) ∧ (∀ j, (col X j)ᶜ.Nonempty) ∧
    ∀ i j, (i,j)∉X → (row X i)ᶜ.card=1 ∨ (col X j)ᶜ.card=1 := by
  have low (S : Finset (Fin 5)) (h : S.card≤4) : Sᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fin]
    omega
  refine ⟨fun i => low _ (max.1.1 i),fun j => low _ (max.1.2 j),?_⟩
  intro i j h
  rcases blocked X max h with u|u <;> simp [card_compl,u]

theorem four_by_six (X : Board 4 6) (max : maximal 4 X) (i : Fin 4) : (row X i)ᶜ.card=2 := by
  have cap := max.1.1 i
  suffices h : (row X i).card=4 by simp [card_compl,h]
  by_contra h
  have some : (row X i)ᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨j,out⟩ := some
  have no : (i,j)∉X := by simpa [row] using out
  have full := (blocked X max no).resolve_left h
  have all : col X j=univ := eq_univ_of_card _ (by simpa using full)
  have here : i∈col X j := all ▸ mem_univ _
  exact no (mem_filter.mp here).2

end MathPapers.Combinatorics.BKWTenFourMaximal
