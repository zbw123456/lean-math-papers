import MathPapers.Combinatorics.ERTSevenTriples

/-! Hanson–MacGillivray–Toft, Theorem 1 (1996): count missing and
contained lists on a single layer of the Boolean lattice. -/
namespace MathPapers.Combinatorics.HMTPartitionLayers

open Finset
variable {a b k l : ℕ}

def hits (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) :=
  ∃ A : Finset ℕ, (∀ i, ∃ z ∈ L i, z ∈ A) ∧ ∀ j, ∃ z ∈ R j, z ∉ A

def pool (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) := univ.biUnion L ∪ univ.biUnion R

theorem left_sub (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (i) : L i ⊆ pool L R :=
  fun _ hz => mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)

theorem right_sub (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (j) : R j ⊆ pool L R :=
  fun _ hz => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)

theorem swap (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) : hits L R → hits R L := by
  rintro ⟨A,left,right⟩
  refine ⟨pool L R \ A,fun j => ?_,fun i => ?_⟩
  · obtain ⟨z,hz,ha⟩ := right j
    exact ⟨z,hz,mem_sdiff.mpr ⟨right_sub _ _ _ hz,ha⟩⟩
  · obtain ⟨z,hz,ha⟩ := left i
    exact ⟨z,hz,fun h => (mem_sdiff.mp h).2 ha⟩

def missingLayer (U S : Finset ℕ) (l : ℕ) := (U \ S).powersetCard l

def containingLayer (U S : Finset ℕ) (l : ℕ) :=
  if S.card ≤ l then ((U \ S).powersetCard (l-S.card)).image (fun T => T ∪ S) else ∅

def containCount (N k l : ℕ) := if k ≤ l then (N-k).choose (l-k) else 0

theorem missing_count {U S : Finset ℕ} (h : S ⊆ U) (l : ℕ) :
    (missingLayer U S l).card = (U.card-S.card).choose l := by
  have := card_sdiff_add_card_eq_card h
  simp only [missingLayer,card_powersetCard]
  congr 1; omega

theorem containing_count {U S : Finset ℕ} (h : S ⊆ U) (l : ℕ) :
    (containingLayer U S l).card = containCount U.card S.card l := by
  unfold containingLayer containCount
  split
  · rename_i le
    have inj : Set.InjOn (fun T => T ∪ S) ((U\S).powersetCard (l-S.card) : Set (Finset ℕ)) := by
      intro A hA B hB eq
      have dis (X) (hx : X ∈ (U\S).powersetCard (l-S.card)) : Disjoint X S :=
        disjoint_left.mpr fun _ hz => (mem_sdiff.mp ((mem_powersetCard.mp hx).1 hz)).2
      have drop (X) (hx : X ∈ (U\S).powersetCard (l-S.card)) : (X ∪ S) \ S = X := by
        ext z
        simp only [mem_sdiff,mem_union]
        exact ⟨fun p => p.1.resolve_right p.2,fun hz => ⟨Or.inl hz,disjoint_left.mp (dis X hx) hz⟩⟩
      exact (drop A hA).symm.trans ((congrArg (fun T => T \ S) eq).trans (drop B hB))
    rw [card_image_of_injOn inj]
    exact missing_count h _
  · simp

theorem covering (U : Finset ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (bad : ¬hits L R) (l : ℕ) : U.powersetCard l ⊆
      (univ.biUnion fun i => missingLayer U (L i) l) ∪
      (univ.biUnion fun j => containingLayer U (R j) l) := by
  intro X hx
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
  by_cases left : ∀ i, ∃ z ∈ L i, z ∈ X
  · have right : ¬∀ j, ∃ z ∈ R j, z ∉ X := fun r => bad ⟨X,left,r⟩
    push_neg at right
    obtain ⟨j,hj⟩ := right
    have inside : R j ⊆ X := hj
    have le : (R j).card ≤ l := (card_le_card inside).trans_eq card
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,?_⟩
    rw [containingLayer,if_pos le]
    apply mem_image.mpr
    refine ⟨X \ R j,mem_powersetCard.mpr ⟨sdiff_subset_sdiff sub (Subset.rfl),?_⟩,sdiff_union_of_subset inside⟩
    have := card_sdiff_add_card_eq_card inside
    omega
  · push_neg at left
    obtain ⟨i,hi⟩ := left
    refine mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨?_,card⟩⟩)
    exact fun z hz => mem_sdiff.mpr ⟨sub hz,fun mem => hi z mem hz⟩

theorem layer_bound (U : Finset ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (hl : ∀ i, L i ⊆ U ∧ (L i).card = k) (hr : ∀ j, R j ⊆ U ∧ (R j).card = k)
    (bad : ¬hits L R) (l : ℕ) :
    U.card.choose l ≤ a*(U.card-k).choose l + b*containCount U.card k l := by
  have lcount := card_biUnion_le_card_mul univ (fun i => missingLayer U (L i) l) ((U.card-k).choose l)
    (fun i _ => (missing_count (hl i).1 l).trans_le (by rw [(hl i).2]))
  have rcount := card_biUnion_le_card_mul univ (fun j => containingLayer U (R j) l) (containCount U.card k l)
    (fun j _ => (containing_count (hr j).1 l).trans_le (by rw [(hr j).2]))
  simp only [card_univ,Fintype.card_fin] at lcount rcount
  have count := (card_le_card (covering U L R bad l)).trans (card_union_le _ _)
  rw [card_powersetCard] at count
  exact count.trans (Nat.add_le_add lcount rcount)

theorem theorem_1 (U : Finset ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (hl : ∀ i, L i ⊆ U ∧ (L i).card = k) (hr : ∀ j, R j ⊆ U ∧ (R j).card = k)
    (bad : ¬hits L R) (l : ℕ) :
    2*U.card.choose l ≤ (a+b)*((U.card-k).choose l + containCount U.card k l) := by
  have h := Nat.add_le_add (layer_bound U L R hl hr bad l) (layer_bound U R L hr hl (fun ok => bad (swap R L ok)) l)
  calc 2*U.card.choose l = U.card.choose l + U.card.choose l := by omega
       _ ≤ _ := h
       _ = _ := by ring

end MathPapers.Combinatorics.HMTPartitionLayers
