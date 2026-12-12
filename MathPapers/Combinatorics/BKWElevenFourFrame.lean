import MathPapers.Combinatorics.BKWElevenFourData
import MathPapers.Combinatorics.BKWTenFourMaximal

/-! A deficient row monopolizes each of its missing columns. -/
namespace MathPapers.Combinatorics.BKWElevenFourFrame
open Finset BKWElevenFourData BKWTenFourMaximal
open BKWCubicTenBoardData (count)
open BKWCubicTenBoardProof (count_eq)
set_option Elab.async false
set_option maxHeartbeats 1500000

def reads (X : Board 5 6) (r : I ≃ I) (c : J ≃ J) : Pattern :=
  fun i j => decide ((r i,c j) ∉ X)

theorem row_count (X : Board 5 6) (r : I ≃ I) (c : J ≃ J) (i : I) :
    six (reads X r c i) = 6 - (row X (r i)).card := by
  have eq : (univ.filter (fun j => reads X r c i j=true)).map c.toEmbedding =
      (row X (r i))ᶜ := by
    ext x
    obtain ⟨j,rfl⟩ := c.surjective x
    simp [reads,row]
  have z := congrArg Finset.card eq
  rw [card_map,card_compl,Fintype.card_fin] at z
  rw [← z]
  exact (by decide : ∀ f : Mask, six f=(univ.filter (fun j => f j=true)).card) _

theorem col_count (X : Board 5 6) (r : I ≃ I) (c : J ≃ J) (j : J) :
    count (fun i => reads X r c i j) = 5 - (col X (c j)).card := by
  have eq : (univ.filter (fun i => reads X r c i j=true)).map r.toEmbedding =
      (col X (c j))ᶜ := by
    ext x
    obtain ⟨i,rfl⟩ := r.surjective x
    simp [reads,col]
  have z := congrArg Finset.card eq
  rw [card_map,card_compl,Fintype.card_fin] at z
  rw [count_eq,z]

theorem two_label (f : Mask) (hf : six f=2) : ∃ n, pair n=f := by
  obtain ⟨n,h⟩ := (by decide : ∀ y : Mask, six y=2 → ∃ n, ∀ j, pair n j=y j) f hf
  exact ⟨n,funext h⟩

theorem lonely (X : Board 5 6) (mx : maximal 4 X) {i k : I}
    (hi : (row X i).card≠4) (ik : i≠k) : Disjoint (row X i)ᶜ (row X k)ᶜ := by
  refine disjoint_left.mpr ?_
  intro j u v
  simp [row] at u v
  have h := (blocked X mx u).resolve_left hi
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (col X j)ᶜ.card=1 by simp [card_compl,h])
  have a : i ∈ (col X j)ᶜ := by simp [col,u]
  have b : k ∈ (col X j)ᶜ := by simp [col,v]
  rw [hz,mem_singleton] at a b
  exact ik (a.trans b.symm)

theorem unique (X : Board 5 6) (mx : maximal 4 X) {i k : I}
    (hi : (row X i).card≠4) (hk : (row X k).card≠4) : i=k := by
  by_contra ik
  obtain ⟨z,iz,kz⟩ := (by decide : ∀ a b : I, ∃ z, a≠z ∧ b≠z) i k
  have h := card_le_univ ((row X i)ᶜ ∪ (row X k)ᶜ ∪ (row X z)ᶜ)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨lonely X mx hi iz,lonely X mx hk kz⟩),card_union_of_disjoint (lonely X mx hi ik)] at h
  simp only [card_compl,Fintype.card_fin] at h
  have := mx.1.1 i
  have := mx.1.1 k
  have := mx.1.1 z
  omega

theorem arrange (X : Board 5 6) (mx : maximal 4 X) :
    ∃ r : I ≃ I, ∀ i, i.val < 4 → (row X (r i)).card=4 := by
  by_cases all : ∀ i, (row X i).card=4
  · exact ⟨Equiv.refl _,fun i _ => all i⟩
  have all := not_forall.mp all
  obtain ⟨z,h⟩ := all
  refine ⟨Equiv.swap 4 z,fun i hi => ?_⟩
  by_contra bad
  have eq := unique X mx bad h
  have : i = (4 : I) := (Equiv.swap 4 z).injective (by rw [eq,Equiv.swap_apply_left])
  subst i
  contradiction

end MathPapers.Combinatorics.BKWElevenFourFrame
