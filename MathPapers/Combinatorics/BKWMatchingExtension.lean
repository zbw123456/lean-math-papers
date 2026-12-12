import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-! Complete a partial matching of the two labelled shores to a permutation.
Scanning the chosen edges performs at most one transposition per input pair. -/
namespace MathPapers.Combinatorics.BKWMatchingExtension

open Finset Equiv

abbrev Pair (n : ℕ) := Fin n × Fin n

def separate {n : ℕ} (a b : Pair n) : Prop := a.1≠b.1 ∧ a.2≠b.2

def Matching {n : ℕ} (M : Finset (Pair n)) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a≠b → separate a b

def extendList {n : ℕ} : List (Pair n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | a::as => let e := extendList as; e.trans (swap (e a.1) a.2)

theorem extendList_spec {n : ℕ} (as : List (Pair n)) (disjointEnds : as.Pairwise separate) :
    ∀ a ∈ as, extendList as a.1=a.2 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp disjointEnds
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact swap_apply_left _ _
    · have h := ih tail b hb
      obtain ⟨left,right⟩ := avoid b hb
      change swap ((extendList as) a.1) a.2 ((extendList as) b.1) = b.2
      rw [swap_apply_of_ne_of_ne ((extendList as).injective.ne left.symm) (h ▸ right.symm),h]

theorem exists_permutation {n : ℕ} {M : Finset (Pair n)} (disjointEnds : Matching M) :
    ∃ e : Equiv.Perm (Fin n), ∀ q ∈ M, e q.1=q.2 := by
  classical
  have pairwise : M.toList.Pairwise separate :=
    M.nodup_toList.pairwise_of_forall_ne (fun a ha b hb ne => disjointEnds a (mem_toList.mp ha) b (mem_toList.mp hb) ne)
  exact ⟨extendList M.toList,fun q h => extendList_spec _ pairwise q (mem_toList.mpr h)⟩

theorem matching_iff_permutation {n : ℕ} (M : Finset (Pair n)) :
    Matching M ↔ ∃ e : Equiv.Perm (Fin n), ∀ q ∈ M, e q.1=q.2 := by
  refine ⟨exists_permutation,?_⟩
  rintro ⟨e,acts⟩ a ha b hb ne
  have A := acts a ha
  have B := acts b hb
  constructor
  · intro l
    exact ne (Prod.ext l (A.symm.trans ((congrArg e l).trans B)))
  · intro r
    exact ne (Prod.ext (e.injective (A.trans (r.trans B.symm))) r)

theorem transpose_matching {n : ℕ} {M : Finset (Pair n)} (hm : Matching M) :
    Matching (M.image Prod.swap) := by
  intro u hu v hv ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨l,r⟩ := hm a ha b hb (fun eq => ne (congrArg Prod.swap eq))
  exact ⟨r,l⟩

theorem nonmatching_two :
    ¬ ∃ e : Equiv.Perm (Fin 2), ∀ z ∈ ({(0,0),(0,1)} : Finset (Pair 2)), e z.1=z.2 := by
  rintro ⟨e,h⟩
  have a : e 0=0 := h (0,0) (by decide)
  have b : e 0=1 := h (0,1) (by decide)
  exact (by decide : (0 : Fin 2)≠1) (a.symm.trans b)

end MathPapers.Combinatorics.BKWMatchingExtension
