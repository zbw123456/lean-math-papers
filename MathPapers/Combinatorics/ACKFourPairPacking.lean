import MathPapers.Combinatorics.ACKProductLists

/-! Six hitting sets with pairwise intersections of size at most two.
The overlap template allows the two alternative colours to coincide
with one another or with either of the remaining pairs. -/
namespace MathPapers.Combinatorics.ACKFourPairPacking
open Finset HMTPartitionLayers ACKTransversals
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {k b : ℕ}

theorem separated (L : Fin 4 → Finset ℕ) (R : Fin b → Finset ℕ) (short : b<6)
    (hr : ∀ j, 3≤(R j).card) (sets : Fin 6 → Finset ℕ)
    (cover : ∀ i j, ∃ z∈L j, z∈sets i)
    (small : ∀ i j, i≠j → ((sets i)∩(sets j)).card≤2) : hits L R := by
  by_contra bad
  have failed (i) : ∃ j, R j ⊆ sets i := by
    by_contra! good
    exact bad ⟨sets i,cover i,fun j => not_subset.mp (good j)⟩
  choose blocked sub using failed
  have inj : Function.Injective blocked := by
    intro i j eq
    by_contra ne
    have bound := card_le_card (subset_inter (sub i) (eq.symm ▸ sub j))
    have := small i j ne
    have := hr (blocked i)
    omega
  have card := Fintype.card_le_of_injective blocked inj
  simp only [Fintype.card_fin] at card
  omega

theorem image_overlap (f : Fin k → ℕ) (X Y W : Finset (Fin k)) (room : W.card≤2)
    (allow : ∀ x∈X, ∀ y∈Y, f x=f y → x∈W ∨ y∈W) : (X.image f ∩ Y.image f).card≤2 := by
  apply (card_le_card (t:=W.image f) _).trans (card_image_le.trans room)
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hc).1
  obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_inter.mp hc).2
  rcases allow x hx y hy eq.symm with h|h
  · exact mem_image.mpr ⟨x,h,rfl⟩
  · exact mem_image.mpr ⟨y,h,eq⟩

def separateRows : Fin 4 → Finset (Fin 8) := ![{0,1},{2,3},{4,5},{6,7}]

def paritySets : Fin 6 → Finset (Fin 8) :=
  ![{0,2,4,6},{0,2,5,7},{0,3,4,7},{0,3,5,6},{1,2,4,7},{1,2,5,6}]

theorem disjoint_templates (f : Fin 8 → ℕ) (inj : Function.Injective f)
    (i j : Fin 6) (ne : i≠j) : ((paritySets i).image f ∩ (paritySets j).image f).card≤2 := by
  have bounds : ∀ i j : Fin 6, i≠j → (paritySets i ∩ paritySets j).card≤2 := by decide
  apply image_overlap f _ _ _ (bounds i j ne)
  intro x hx y hy eq
  obtain rfl := inj eq
  exact Or.inl (mem_inter.mpr ⟨hx,hy⟩)

def overlapRows : Fin 4 → Finset (Fin 7) := ![{0,1},{0,2},{3,4},{5,6}]

def overlapSets : Fin 6 → Finset (Fin 7) :=
  ![{0,3,5},{0,3,6},{0,4,5},{0,4,6},{1,2,3,5},{1,2,4,6}]

def allowed (x y : Fin 7) := x=y ∨ x≠0 ∧ y≠0 ∧ (x=1 ∨ x=2 ∨ y=1 ∨ y=2)

def boundary (i j : Fin 6) :=
  if i.val<4 then if j.val<4 then overlapSets i ∩ overlapSets j else (overlapSets i).erase 0
  else if j.val<4 then (overlapSets j).erase 0 else {1,2}

theorem overlap_templates (f : Fin 7 → ℕ) (ident : ∀ x y, f x=f y → allowed x y)
    (i j : Fin 6) (ne : i≠j) : ((overlapSets i).image f ∩ (overlapSets j).image f).card≤2 := by
  have bounds : ∀ i j : Fin 6, i≠j → (boundary i j).card≤2 := by decide
  have pass : ∀ i j : Fin 6, i≠j → ∀ x∈overlapSets i, ∀ y∈overlapSets j,
      allowed x y → x∈boundary i j ∨ y∈boundary i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> unfold allowed <;> decide
  apply image_overlap f _ _ _ (bounds i j ne)
  exact fun x hx y hy eq => pass i j ne x hx y hy (ident x y eq)

theorem project (L : Fin 4 → Finset ℕ) (R : Fin b → Finset ℕ) (short : b<6) (hr : ∀ j, 3≤(R j).card)
    (rows : Fin 4 → Finset (Fin k)) (sets : Fin 6 → Finset (Fin k)) (f : Fin k → ℕ)
    (list : ∀ j x, x∈rows j → f x∈L j) (meets : ∀ i j, (rows j ∩ sets i).Nonempty)
    (small : ∀ i j, i≠j → ((sets i).image f ∩ (sets j).image f).card≤2) : hits L R := by
  apply separated L R short hr (fun i => (sets i).image f) _ small
  intro i j
  obtain ⟨x,h⟩ := meets i j
  exact ⟨_,list j x (mem_inter.mp h).1,mem_image.mpr ⟨x,(mem_inter.mp h).2,rfl⟩⟩

end MathPapers.Combinatorics.ACKFourPairPacking
