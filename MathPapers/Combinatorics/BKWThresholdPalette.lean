import MathPapers.Combinatorics.BKWThresholdDense

/-! A residual vertex-list obstruction on the original vertex names. -/
namespace MathPapers.Combinatorics.BKWThresholdPalette
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWNineRestriction BKWThresholdDrop
variable {n m : ℕ}

def Partial (G : Multi n m) (R : Input n ℕ) (S : Nodes n) (f : Fin n → ℕ) :=
  (∀ x ∈ S, f x ∈ R.get x) ∧ ∀ x ∈ S, ∀ y ∈ S, linked G x y → f x ≠ f y

def Can (G : Multi n m) (R : Input n ℕ) (S : Nodes n) := ∃ f, Partial G R S f

theorem add (G : Multi n m) (R : Input n ℕ) (S : Nodes n) {x}
    (room : (nbr G S x).card < (pal R x).card) (sub : Can G R (S.erase x)) : Can G R S := by
  obtain ⟨f,mem,proper⟩ := sub
  have count : ((nbr G S x).image f).card < (pal R x).card := lt_of_le_of_lt card_image_le room
  obtain ⟨c,hc,fresh⟩ := exists_mem_not_mem_of_card_lt_card count
  have miss (y) (hy : y ∈ S) (link : linked G x y) : c ≠ f y :=
    fun h => fresh (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,link⟩,h.symm⟩)
  refine ⟨fun y => if y = x then c else f y,?_,?_⟩
  · intro y hy
    dsimp only; split
    next eq => subst y; exact List.mem_toFinset.mp hc
    next ne => exact mem _ (mem_erase.mpr ⟨ne,hy⟩)
  · intro y hy z hz link
    by_cases ey : y = x
    · subst y
      have ez : z ≠ x := fun e => no_self G x (e ▸ link)
      simpa only [if_pos rfl,if_neg ez] using miss z hz link
    by_cases ez : z = x
    · subst z
      simpa only [if_pos rfl,if_neg ey] using (miss y hy (swap G link)).symm
    simpa only [if_neg ey,if_neg ez] using
      proper y (mem_erase.mpr ⟨ey,hy⟩) z (mem_erase.mpr ⟨ez,hz⟩) link

theorem degree_lists (G : Multi n m) (R : Input n ℕ) (S : Nodes n) (bp : Bip G)
    (room : ∀ x ∈ S, max 2 (nbr G S x).card ≤ (pal R x).card) : Can G R S := by
  obtain ⟨b,h⟩ := bp
  have part := BKWCoreCircuits.induced_twoColor G S (b := b) fun x _ y _ => h x (mem_univ _) y (mem_univ _)
  have sizeOK (i) : BKWSupportLists.demand (induced G S) i ≤ (pal (takeInput S R) i).card := by
    unfold BKWSupportLists.demand
    rw [BKWCoreCircuits.neighbors_size]
    simpa [pal] using room _ (member S i)
  obtain ⟨v,_,good⟩ := BKWSupportLists.support_vertices _ _ ⟨_,part⟩ sizeOK
  refine ⟨fun x => if hx : x ∈ S then v.get (index S x hx) else 0,?_,?_⟩
  · intro x hx
    dsimp only; rw [dif_pos hx]
    simpa [embed_index] using good.1 (index S x hx)
  · intro x hx y hy rel
    dsimp only; rw [dif_pos hx,dif_pos hy]
    exact good.2 _ _ ((link_iff ..).mpr (by simpa [embed_index] using rel))

theorem finish (G : Multi n m) (R : Input n ℕ) (ok : Can G R univ) :
    ∃ v, vertexLegal G R v := by
  obtain ⟨f,h,p⟩ := ok
  refine ⟨Vector.ofFn f,?_,?_⟩
  · intro x; simpa [Vector.get] using h x (mem_univ _)
  · intro x y rel; simpa [Vector.get] using p x (mem_univ _) y (mem_univ _) rel

end MathPapers.Combinatorics.BKWThresholdPalette
