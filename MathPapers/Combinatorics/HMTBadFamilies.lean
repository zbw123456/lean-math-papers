import MathPapers.Combinatorics.HMTTheoremTwo

/-! A least-order bipartite graph obstruction can be read as two finite families of exact-size lists. -/
namespace MathPapers.Combinatorics.HMTBadFamilies
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWCompleteBipartite
open BKWRegularLists BKWSquareBadLists HMTPartitionLayers HMTMinimalPalette HMTTheoremTwo
variable {n m k a b : ℕ}

def familyOrder (n k : ℕ) := ∃ a b, a+b=n ∧ ∃ (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ), listsOfSize L R k ∧ ¬hits L R

theorem to_graph (h : familyOrder n k) : badOrder n k := by
  obtain ⟨a,b,rfl,L,R,sz,fail⟩ := h
  let l := fun i => (L i).sort (·≤·)
  let r := fun j => (R j).sort (·≤·)
  have size (v) : k ≤ ((joinRows l r).get v).toFinset.card := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · change k ≤ ((joinRows l r).get (left b i)).toFinset.card
      simp only [left_row,l,sort_toFinset,sz.1,le_refl]
    · change k ≤ ((joinRows l r).get (right a j)).toFinset.card
      simp only [right_row,r,sort_toFinset,sz.2,le_refl]
  refine ⟨_,graph a b,bipartite a b,fun choosable => ?_⟩
  obtain ⟨A,hL,hR⟩ := (split_iff l r).1 (choosable (joinRows l r) size)
  exact fail ⟨A,fun i => by simpa [l] using hL i,fun j => by simpa [r] using hR j⟩

theorem from_graph (h : badOrder n k) : familyOrder n k := by
  classical
  obtain ⟨m,G,⟨b,hb⟩,bad⟩ := h
  unfold vertexChoosable at bad
  push_neg at bad
  obtain ⟨V,hV,fail⟩ := bad
  choose lists subset card using (fun v => exists_subset_card_eq (s := (V.get v).toFinset) (hV v))
  let S := shore b false
  let T := shore b true
  let eS := Fintype.equivFin ↥S
  let eT := Fintype.equivFin ↥T
  let L := fun i => lists (eS.symm i).val
  let R := fun i => lists (eT.symm i).val
  have count : Fintype.card ↥S + Fintype.card ↥T = n := by
    rw [Fintype.card_coe,Fintype.card_coe]
    simpa [S,T,shore] using filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n))) (fun v => b v=false)
  refine ⟨_,_,count,L,R,⟨fun _ => card _,fun _ => card _⟩,?_⟩
  rintro ⟨A,l,r⟩
  have chooseColor (v : Fin n) : ∃ z ∈ V.get v, z ∈ A ↔ b v=false := by
    cases hv : b v with
    | false =>
      let s : ↥S := ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      obtain ⟨z,hz,za⟩ := l (eS s)
      have found : z ∈ lists v := by simpa [L,s] using hz
      exact ⟨z,List.mem_toFinset.mp (subset v found),by simp [za]⟩
    | true =>
      let t : ↥T := ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      obtain ⟨z,hz,za⟩ := r (eT t)
      have found : z ∈ lists v := by simpa [R,t] using hz
      exact ⟨z,List.mem_toFinset.mp (subset v found),by simp [za]⟩
  choose paint mem flag using chooseColor
  apply fail (Vector.ofFn paint)
  refine ⟨fun v => by simpa [BKWRegularize.row_get] using mem v,?_⟩
  intro x y adj eq
  have same : paint x = paint y := by simpa [BKWRegularize.row_get] using eq
  have flags : b x=false ↔ b y=false := (flag x).symm.trans (same ▸ flag y)
  have diff := hb x (mem_univ _) y (mem_univ _) adj
  cases hx : b x <;> cases hy : b y <;> simp_all

theorem order_iff (n k : ℕ) : badOrder n k ↔ familyOrder n k := ⟨from_graph,to_graph⟩

end MathPapers.Combinatorics.HMTBadFamilies
