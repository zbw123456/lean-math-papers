import MathPapers.Combinatorics.CliqueRankPolynomial
import MathPapers.Combinatorics.JanssenRectangle

/-! The augmented total graph in Proposition 12 of Cames van Batenburg,
Goedgebeur, Mazzuoccolo and Negrini. Write t = r+1. -/
namespace MathPapers.Combinatorics.CGMNRankProfile

open Finset JanssenRectangle CliqueRankPolynomial
variable {r : ℕ}

abbrev Board (r : ℕ) := Fin r × Fin (r+1)
abbrev Vertex (r : ℕ) := Fin r ⊕ Fin r ⊕ Fin (r+1) ⊕ Board r
abbrev A (i : Fin r) : Vertex r := .inl i
abbrev U (i : Fin r) : Vertex r := .inr (.inl i)
abbrev B (j : Fin (r+1)) : Vertex r := .inr (.inr (.inl j))
abbrev E (i : Fin r) (j : Fin (r+1)) : Vertex r := .inr (.inr (.inr (i,j)))

abbrev Clique (r : ℕ) := Fin r ⊕ Fin (r+1) ⊕ Board r
abbrev row (i : Fin r) : Clique r := .inl i
abbrev col (j : Fin (r+1)) : Clique r := .inr (.inl j)
abbrev cross (i : Fin r) (j : Fin (r+1)) : Clique r := .inr (.inr (i,j))

def Slot : Clique r → Type
  | .inl _ => Fin (r+1) ⊕ Bool
  | .inr (.inl _) => Fin r ⊕ Unit
  | .inr (.inr _) => Bool

instance (c : Clique r) : Fintype (Slot c) := by
  rcases c with i | j | e <;> unfold Slot <;> infer_instance
instance (c : Clique r) : DecidableEq (Slot c) := by
  rcases c with i | j | e <;> unfold Slot <;> infer_instance

def node : (c : Clique r) → Slot c → Vertex r
  | .inl i, .inl j => E i j
  | .inl i, .inr false => A i
  | .inl i, .inr true => U i
  | .inr (.inl j), .inl i => E i j
  | .inr (.inl j), .inr () => B j
  | .inr (.inr (i,_)), false => A i
  | .inr (.inr (_,j)), true => B j

def rank : (c : Clique r) → Slot c → ℕ
  | .inl i, .inl j => rowRank i j
  | .inl _, .inr false => r+2
  | .inl _, .inr true => r+1
  | .inr (.inl j), .inl i => colRank i j
  | .inr (.inl _), .inr () => 0
  | .inr (.inr _), false => 0
  | .inr (.inr _), true => 1

abbrev Order (r : ℕ) := Orders (@Slot r)
def canonical (r : ℕ) : Order r := fun _ => Equiv.refl _
abbrev localRank (p : Order r) (c : Clique r) (s : Slot c) := rank c (p c s)
noncomputable abbrev score (p : Order r) := powers node rank p

theorem rank_injective (c : Clique r) : Function.Injective (rank c) := by
  rcases c with i | j | e
  · rintro (j | b) (k | d) h
    · exact congrArg Sum.inl (row_injective i h)
    · have h₁ := row_le i j; cases d <;> simp [rank] at h <;> omega
    · have h₁ := row_le i k; cases b <;> simp [rank] at h <;> omega
    · cases b <;> cases d <;> simp_all [rank]
  · rintro (i | ⟨⟩) (k | ⟨⟩) h
    · exact congrArg Sum.inl (col_injective j h)
    · have := (col_bounds i j).1; change colRank i j = 0 at h; omega
    · have := (col_bounds k j).1; change 0 = colRank k j at h; omega
    · rfl
  · intro b d h
    cases b <;> cases d <;> simp_all [rank]

theorem rank_lt (c : Clique r) (s : Slot c) : rank c s < Fintype.card (Slot c) := by
  rcases c with i | j | e
  · rcases s with j | b
    · have h := row_le i j
      simp [rank,Slot]; omega
    · cases b <;> simp [rank,Slot]
  · rcases s with i | ⟨⟩
    · have h := (col_bounds i j).2
      simp [rank,Slot]; omega
    · simp [rank,Slot]
  · cases s <;> simp [Slot,rank]

theorem rank_bijective (c : Clique r) :
    Function.Bijective (fun s => (⟨rank c s,rank_lt c s⟩ : Fin (Fintype.card (Slot c)))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun _ _ h => rank_injective c (congrArg Fin.val h),by simp⟩

theorem score_a (p : Order r) (i : Fin r) : score p (A i) =
    localRank p (row i) (.inr false) + ∑ j, localRank p (cross i j) false := by
  classical
  simp [powers,Finsupp.finset_sum_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Finsupp.single_apply,node,Slot,localRank,row,cross]

theorem score_u (p : Order r) (i : Fin r) : score p (U i) =
    localRank p (row i) (.inr true) := by
  classical
  simp [powers,Finsupp.finset_sum_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Finsupp.single_apply,node,Slot,localRank,row]

theorem score_b (p : Order r) (j : Fin (r+1)) : score p (B j) =
    localRank p (col j) (.inr ()) + ∑ i, localRank p (cross i j) true := by
  classical
  simp [powers,Finsupp.finset_sum_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Finsupp.single_apply,node,Slot,localRank,col,cross]

theorem score_e (p : Order r) (i : Fin r) (j : Fin (r+1)) : score p (E i j) =
    localRank p (row i) (.inl j) + localRank p (col j) (.inl i) := by
  classical
  simp [powers,Finsupp.finset_sum_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Finsupp.single_apply,node,Slot,localRank,row,col,ite_and,
    Finset.sum_ite_irrel,Finset.sum_ite_eq']

end MathPapers.Combinatorics.CGMNRankProfile
