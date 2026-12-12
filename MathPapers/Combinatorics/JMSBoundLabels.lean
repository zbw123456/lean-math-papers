import MathPapers.Combinatorics.JMSBoundSubcubic

/-! Number just the finite set of colours present in the lists. -/
namespace MathPapers.Combinatorics.JMSBoundLabels
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWSevenChoice
variable {n m k : ℕ} {C : Type*}

def ConflictFree (G : Multi n m) (V : Fin n → Finset C) (E : Fin m → Finset C)
    (v : Fin n → C) (c : Fin m → C) :=
  (∀ x, v x ∈ V x) ∧ (∀ e, c e ∈ E e) ∧
  (∀ x y, BKWVertexGraph.linked G x y → v x ≠ v y) ∧
  (∀ e f, touch G e f → c e = c f → e = f) ∧
  ∀ e, c e ≠ v (G.first.get e) ∧ c e ≠ v (G.second.get e)

noncomputable def encode (L : Fin n → Finset C) (label : C → ℕ) : Input n ℕ :=
  Vector.ofFn fun i => ((L i).image label).toList

theorem read (L : Fin n → Finset C) (label : C → ℕ) (i) :
    ((encode L label).get i).toFinset = (L i).image label := by simp [encode,Vector.get]

theorem lift (G : Multi n m) (ok : totalChoosable G k)
    (V : Fin n → Finset C) (E : Fin m → Finset C)
    (hv : ∀ i, k ≤ (V i).card) (he : ∀ i, k ≤ (E i).card) :
    ∃ v c, ConflictFree G V E v c := by
  classical
  let U := univ.biUnion V ∪ univ.biUnion E
  let e := Fintype.equivFin ↥U
  let label (x : C) := if h : x ∈ U then (e ⟨x,h⟩).val else 0
  have inj : Set.InjOn label U := by
    intro x hx y hy eq
    simp only [label,dif_pos (show x ∈ U from hx),dif_pos (show y ∈ U from hy)] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  have card (S : Finset C) (sub : S ⊆ U) : (S.image label).card = S.card :=
    card_image_of_injOn (inj.mono sub)
  have vs (i) : V i ⊆ U := fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have es (i) : E i ⊆ U := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  obtain ⟨⟨a,b⟩,av,be,both⟩ := ok (encode V label) (encode E label)
    (fun i => by rw [read,card _ (vs i)]; exact hv i)
    (fun i => by rw [read,card _ (es i)]; exact he i)
  have found (i) : a.get i ∈ (V i).image label := by
    rw [←read]; exact List.mem_toFinset.mpr (av.1 i)
  have found' (i) : b.get i ∈ (E i).image label := by
    rw [←read]; exact List.mem_toFinset.mpr (be.1 i)
  choose v vm va using fun i => mem_image.mp (found i)
  choose c cm cb using fun i => mem_image.mp (found' i)
  refine ⟨v,c,vm,cm,fun x y h eq => av.2 x y h ?_,fun i j h eq => be.2 i j h ?_,fun i => ?_⟩
  · exact (va x).symm.trans ((congrArg label eq).trans (va y))
  · exact (cb i).symm.trans ((congrArg label eq).trans (cb j))
  · exact ⟨fun eq => (both i).1 ((cb i).symm.trans ((congrArg label eq).trans (va _))),
      fun eq => (both i).2 ((cb i).symm.trans ((congrArg label eq).trans (va _)))⟩

end MathPapers.Combinatorics.JMSBoundLabels
