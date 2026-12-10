import MathPapers.Combinatorics.BKWForestLeaves

/-! A direct two-colouring of each induced vertex set. After removing a leaf
its colour is the opposite of the colour at its sole remaining neighbour. -/
namespace MathPapers.Combinatorics.BKWForestBipartite

open Finset BKWCut BKWVertexGraph BKWForestLeaves
variable {n m : ℕ}

theorem two_colour_on (G : Multi n m) (forest : IsForest G) (S : Nodes n) :
    ∃ c, twoColor G S c := by
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases nonempty : S.Nonempty
  · obtain ⟨a,ha,leaf⟩ := exists_leaf G forest S nonempty
    obtain ⟨c,ok⟩ := ih (S.erase a) (erase_ssubset ha)
    classical
    let N := nbr G S a
    let col := if h : N.Nonempty then !(c (N.min' h)) else false
    let d x := if x=a then col else c x
    have extend (x : Fin n) (hx : x ∈ S) (adj : linked G a x) : d a ≠ d x := by
      have hN : x ∈ N := mem_filter.mpr ⟨hx,adj⟩
      have non : N.Nonempty := ⟨x,hN⟩
      have one := card_le_one.mp leaf _ (N.min'_mem non) x hN
      have xa : x ≠ a := fun e => BKWVertexGraph.no_self G a (e ▸ adj)
      simp [d,xa,col,dif_pos non,one]
    refine ⟨d,fun x hx y hy adj => ?_⟩
    by_cases xa : x=a
    · exact xa ▸ extend y hy (xa ▸ adj)
    by_cases ya : y=a
    · exact ya ▸ (extend x hx (ya ▸ swap G adj)).symm
    simpa only [d,if_neg xa,if_neg ya] using
      ok x (mem_erase.mpr ⟨xa,hx⟩) y (mem_erase.mpr ⟨ya,hy⟩) adj
  · have eq := not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨fun _ => false,by simp [eq,twoColor]⟩

theorem forest_bipartite (G : Multi n m) (forest : IsForest G) : ∃ c, twoColor G univ c :=
  two_colour_on G forest univ

end MathPapers.Combinatorics.BKWForestBipartite
