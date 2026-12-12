import MathPapers.Combinatorics.HMTSmallOrders

/-! Reduction from arbitrary lists on at most thirteen vertices to the
six-by-seven nine-colour incidence problem in Hanson–MacGillivray–Toft. -/
namespace MathPapers.Combinatorics.HMTThirteenReduction

open Finset HMTPartitionLayers HMTMinimalPalette HMTSmallOrders
open BKWVariableLists BKWTotalColoring BKWCompleteBipartite BKWRegularLists BKWSquareBadLists
variable {a b : ℕ}

def nineCase := ∀ (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (R : Fin 7 → Finset ℕ),
  U.card = 9 → (∀ i, L i ⊆ U ∧ (L i).card = 3) → (∀ j, R j ⊆ U ∧ (R j).card = 3) → hits L R

def repeatIndex (r : ℕ) (hr : 0 < r) {s} (i : Fin s) : Fin r :=
  ⟨min i.val (r-1),by omega⟩

theorem repeat_cast {r s : ℕ} (h : r ≤ s) (hr : 0 < r) (i : Fin r) :
    repeatIndex r hr (Fin.castLE h i) = i := by
  apply Fin.ext
  exact min_eq_left (by change i.val ≤ r-1; omega)

theorem padded_nine (cert : nineCase) (U : Finset ℕ) (nine : U.card = 9)
    (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (left : ∀ i, L i ⊆ U ∧ (L i).card = 3) (right : ∀ j, R j ⊆ U ∧ (R j).card = 3)
    (ha : 0 < a) (al : a ≤ 6) (hb : 0 < b) (br : b ≤ 7) : hits L R := by
  obtain ⟨A,l,r⟩ := cert U (L ∘ repeatIndex a ha) (R ∘ repeatIndex b hb) nine
    (fun i => left _) (fun j => right _)
  exact ⟨A,fun i => by simpa [Function.comp_def,repeat_cast] using l (Fin.castLE al i),
    fun j => by simpa [Function.comp_def,repeat_cast] using r (Fin.castLE br j)⟩

theorem hits_thirteen (cert : nineCase) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (hl : ∀ i, 3 ≤ (L i).card) (hr : ∀ j, 3 ≤ (R j).card) (size : a+b ≤ 13) : hits L R := by
  choose L' ll ls using fun i => exists_subset_card_eq (hl i)
  choose R' rr rs using fun j => exists_subset_card_eq (hr j)
  by_contra bad
  have wrong : ¬hits L' R' := by
    rintro ⟨A,l,r⟩
    exact bad ⟨A,fun i => by obtain ⟨z,h,hz⟩ := l i; exact ⟨z,ll i h,hz⟩,
      fun j => by obtain ⟨z,h,hz⟩ := r j; exact ⟨z,rr j h,hz⟩⟩
  obtain ⟨X,Y,exactSize,no,pairs⟩ := minimal L' R' ⟨ls,rs⟩ wrong
  obtain ⟨nine,normal|reverse⟩ := nine_only X Y exactSize no pairs size
  · exact no (padded_nine cert _ nine X Y (fun i => ⟨left_sub ..,exactSize.1 i⟩)
       (fun j => ⟨right_sub ..,exactSize.2 j⟩) (by omega) (by omega) (by omega) (by omega))
  · exact no (swap Y X (padded_nine cert _ nine Y X (fun j => ⟨right_sub ..,exactSize.2 j⟩)
       (fun i => ⟨left_sub ..,exactSize.1 i⟩) (by omega) (by omega) (by omega) (by omega)))

theorem complete_thirteen (cert : nineCase) (size : a+b ≤ 13) : vertexChoosable (graph a b) 3 := by
  intro V hv
  let L := fun i => V.get (left b i)
  let R := fun j => V.get (right a j)
  have eq : joinRows L R = V := by
    apply Vector.ext
    intro k hk
    change (joinRows L R).get ⟨k,hk⟩ = V.get ⟨k,hk⟩
    exact Fin.addCases (fun i => left_row L R i) (fun j => right_row L R j) ⟨k,hk⟩
  rw [←eq]
  apply (split_iff L R).2
  obtain ⟨A,l,r⟩ := hits_thirteen cert (fun i => (L i).toFinset) (fun j => (R j).toFinset)
    (fun i => hv (left b i)) (fun j => hv (right a j)) size
  exact ⟨A,fun i => by simpa only [List.mem_toFinset] using l i,
    fun j => by simpa only [List.mem_toFinset] using r j⟩

end MathPapers.Combinatorics.HMTThirteenReduction
