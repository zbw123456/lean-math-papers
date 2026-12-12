import MathPapers.Combinatorics.BKWCubicPatterns
import MathPapers.Combinatorics.BKWBalancedOrder

/-! Label both shores by Fin 4 and translate degree bounds to the two missing-edge families. -/
namespace MathPapers.Combinatorics.BKWCubicTableIndex
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder BKWRectangleSubgraphs
open BKWCubicPatterns
variable {n m : ℕ}

noncomputable def enumerate (s : Fin n → Bool) (b : Bool) (h : (shoreSet s b).card=4) : Four ≃ ↥(shoreSet s b) :=
  ((shoreSet s b).equivFin.trans (finCongr h)).symm

theorem side_of (s : Fin n → Bool) (b : Bool) (h) (i) : s (enumerate s b h i).val = b :=
  (mem_filter.mp (enumerate s b h i).property).2

theorem covered (s : Fin n → Bool) (b : Bool) (h) {x} (hx : s x=b) : ∃ i, (enumerate s b h i).val=x := by
  let v : ↥(shoreSet s b) := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨(enumerate s b h).symm v,congrArg Subtype.val ((enumerate s b h).apply_symm_apply v)⟩

theorem key_simple (G : Multi n m) (hs : simple G) : BKWSevenSurface.simple G := by
  intro v e he f hf eq
  apply hs
  exact (CGMNReplacementSimple.key_of_incident (mem_filter.mp he).2).trans
    ((congrArg (fun y => s(v,y)) eq).trans (CGMNReplacementSimple.key_of_incident (mem_filter.mp hf).2).symm)

theorem missing_count (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (h) (x) (hx : s x = !b) :
    (univ.filter (fun i : Four => ¬linked G x (enumerate s b h i).val)).card + (star G x).card = 4 := by
  let f (i : Four) := (enumerate s b h i).val
  let Q := univ.filter (fun i : Four => linked G x (f i))
  have eq : Q.image f = nbr G univ x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hy
      have adj := (mem_filter.mp hy).2
      have diff := bp x (mem_univ _) y (mem_univ _) adj
      have chosen : s y = b := by cases b <;> cases o : s y <;> simp_all
      obtain ⟨i,rfl⟩ := covered s b h chosen
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩
  have inj : Function.Injective f := Subtype.val_injective.comp (enumerate s b h).injective
  have num : Q.card = (star G x).card := (card_image_of_injective Q inj).symm.trans
    ((congrArg Finset.card eq).trans (BKWEightConfigurations.neighbor_count (key_simple G hs) x))
  rw [←num, Nat.add_comm]
  exact (filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i : Four => linked G x (f i))).trans (by decide)

def family (G : Multi n m) (a b : Four → Fin n) : Family := fun i => univ.filter (fun j => ¬linked G (a i) (b j))

theorem transpose (G : Multi n m) (a b : Four → Fin n) (j) : trans (family G a b) j = family G b a j := by
  ext i
  simp only [trans_mem,family,mem_filter,mem_univ,true_and]
  exact not_congr ⟨BKWVertexGraph.swap G,BKWVertexGraph.swap G⟩

def join (a b : Four → Fin n) : Four ⊕ Four → Fin n := Sum.elim a b

theorem join_bijective (s : Fin n → Bool) (lh rh)
    (l r : Four → Four) (li : Function.Injective l) (ri : Function.Injective r) :
    Function.Bijective (join (fun i => (enumerate s false lh (l i)).val)
      (fun j => (enumerate s true rh (r j)).val)) := by
  refine ⟨?_,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (li ((enumerate s false lh).injective (Subtype.ext h)))
    · have eq := congrArg s h
      simp [join,side_of] at eq
    · have eq := congrArg s h
      simp [join,side_of] at eq
    · exact congrArg Sum.inr (ri ((enumerate s true rh).injective (Subtype.ext h)))
  · intro x
    cases hx : s x with
    | false =>
        obtain ⟨i,hi⟩ := covered s false lh hx
        obtain ⟨z,rfl⟩ := Finite.surjective_of_injective li i
        exact ⟨.inl z,hi⟩
    | true =>
        obtain ⟨j,hj⟩ := covered s true rh hx
        obtain ⟨z,rfl⟩ := Finite.surjective_of_injective ri j
        exact ⟨.inr z,hj⟩

end MathPapers.Combinatorics.BKWCubicTableIndex
