import MathPapers.Combinatorics.CGMNConnectorLoss
import MathPapers.Combinatorics.BKWSevenDensity

/-! Assign a different incident edge to every vertex. Parallel edges
retain their original indices. No bipartition of the base is needed. -/
namespace MathPapers.Combinatorics.CGMNAssignedConnectors
open Finset BKWCut BKWSevenState CGMNReplacement
variable {b m t : ℕ}

theorem incident_hall (G : Multi b m) (degree_two : ∀ x,2≤(star G x).card) (S : Finset (Fin b)) :
    S.card≤(S.biUnion (star G)).card := by
  let A := S.biUnion (star G)
  have incl (x) (hx : x∈S) : star G x ⊆ A := fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
  have eq (x) (hx : x∈S) : incidentRows G A x=star G x := by
    ext e
    simp only [incidentRows,BKWCut.star,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨incl x hx (mem_filter.mpr ⟨mem_univ _,h⟩),h⟩⟩
  have room (x) (hx : x∈S) : 2≤degree G A x := by
    simpa only [degree,eq x hx] using degree_two x
  have sub : S ⊆ support G A := by intro x hx; exact mem_filter.mpr ⟨mem_univ _,by have := room x hx; omega⟩
  have lo : S.card*2≤∑ x∈S,degree G A x := by simpa using sum_le_sum (fun x hx => room x hx)
  have hi : (∑ x∈S,degree G A x)≤∑ x∈support G A,degree G A x := sum_le_sum_of_subset_of_nonneg sub (by simp)
  rw [BKWSevenDensity.handshake] at hi
  change S.card≤A.card
  omega

theorem assignment (G : Multi b m) (degree_two : ∀ x,2≤(star G x).card) :
    ∃ f : Fin b ↪ Fin m,∀ x,f x∈star G x := by
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' (star G)).1 (incident_hall G degree_two)
  exact ⟨⟨f,inj⟩,hit⟩

theorem select_ports (G : Multi b m) (s : Numbering G t) (ht : 2≤t) :
    ∃ j : Fin b → Fin t,Function.Injective (fun x => portEdge G s (x,j x)) := by
  have card (x : Fin b) : (star G x).card=t := by simpa using (Fintype.card_congr (s x)).symm
  obtain ⟨f,hit⟩ := assignment G (fun x => (card x).symm ▸ ht)
  let j := fun x => (s x).symm ⟨f x,hit x⟩
  have eq (x) : portEdge G s (x,j x)=f x := by simp [portEdge,j]
  exact ⟨j,fun x y h => f.injective ((eq x).symm.trans (h.trans (eq y)))⟩

theorem distinct_ends (G : Multi b m) (s : Numbering G t) (j : Fin b → Fin t)
    (inj : Function.Injective (fun x => portEdge G s (x,j x))) (e : Fin m) :
    ¬ ((firstPort G s e).2=j (G.first.get e) ∧ (secondPort G s e).2=j (G.second.get e)) := by
  rintro ⟨left,right⟩
  have a : (G.first.get e,j (G.first.get e))=firstPort G s e := Prod.ext rfl left.symm
  have z : (G.second.get e,j (G.second.get e))=secondPort G s e := Prod.ext rfl right.symm
  apply G.distinct e
  apply inj
  change portEdge G s (G.first.get e,j (G.first.get e))=portEdge G s (G.second.get e,j (G.second.get e))
  rw [a,z,port_first,port_second]

end MathPapers.Combinatorics.CGMNAssignedConnectors
