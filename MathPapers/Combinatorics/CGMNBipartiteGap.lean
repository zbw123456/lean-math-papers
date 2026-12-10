import MathPapers.Combinatorics.CGMNColorGap
import MathPapers.Combinatorics.CGMNCompleteBase

/-! A local consequence of the list-edge theorem for bipartite multigraphs
and CGMN §5. The ordinary and list total parameters differ by at most one
for every bipartite multigraph, and the bipartite replacement families
from §1 attain one for every regular degree at least three. -/
namespace MathPapers.Combinatorics.CGMNBipartiteGap

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWShannon
open BKWDecomposition CGMNColorGap CGMNReplacementBounds
variable {n m : ℕ}

theorem point_lower (G : Multi n m) {k : ℕ} (possible : ordinaryColorable G k) (x : Fin n) :
    (star G x).card+1 ≤ k := by
  obtain ⟨⟨v,w⟩,ok⟩ := possible
  have mem : v.get x ∈ range k := by simpa [palette,Vector.get] using ok.1.1 x
  have bound : (star G x).card ≤ ((range k).erase (v.get x)).card := by
    apply card_le_card_of_injOn w.get _ (star_injection G ok.2.1 x)
    intro e he
    have inc := (mem_filter.mp he).2
    exact mem_erase.mpr ⟨inc.elim (fun h => h ▸ (ok.2.2 e).1) (fun h => h ▸ (ok.2.2 e).2),
      by simpa [palette,Vector.get] using ok.2.1.1 e⟩
  have eq := card_erase_add_one mem
  rw [card_range] at eq
  omega

theorem degree_plus_one (G : Multi n m) (hn : 0 < n) :
    maxDegree G + 1 ≤ totalNumber G := by
  have non : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨x,_,eq⟩ := exists_mem_eq_sup _ non (fun x => (star G x).card)
  have := point_lower G (parameters G).2.1.1 x
  change maxDegree G = _ at eq
  rwa [eq]

theorem edge_list_eq_degree (G : Multi n m) (bp : ∃ s, twoColor G univ s) :
    edgeListNumber G = maxDegree G := by
  have can : edgeChoosable G (maxDegree G) := by
    intro E he
    obtain ⟨w,_,ok⟩ := MZNCompleteBipartite.edgeStage_correct G E bp he
    exact ⟨w,ok⟩
  exact le_antisymm ((parameters G).2.2.1.2 can) (edge_lower G (parameters G).2.2.1.1)

theorem no_vertices (G : Multi 0 m) : totalListNumber G = 0 := by
  have none (e : Fin m) : False := Fin.elim0 (G.first.get e)
  have can : totalChoosable G 0 := by
    intro V E _ _
    exact ⟨(Vector.ofFn Fin.elim0,Vector.ofFn fun e => (none e).elim),
      ⟨fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩,
      ⟨fun e => (none e).elim,fun e => (none e).elim⟩,fun e => (none e).elim⟩
  exact Nat.le_zero.mp ((parameters G).2.2.2.2 can)

theorem bipartite_gap_le_one (G : Multi n m) (bp : ∃ s, twoColor G univ s) :
    totalListNumber G ≤ totalNumber G + 1 := by
  cases n with
  | zero => rw [no_vertices G]; exact Nat.zero_le _
  | succ n =>
    have upper := list_total_le G
    rw [edge_list_eq_degree G bp] at upper
    have lower := degree_plus_one G (by omega)
    omega

theorem replacement_attains (t : ℕ) (ht : 3 ≤ t) :
    (∃ χ, twoColor (CGMNCompleteBase.replacement t) univ χ) ∧
    totalListNumber (CGMNCompleteBase.replacement t) =
      totalNumber (CGMNCompleteBase.replacement t) + 1 := by
  obtain ⟨bp,ordinary,listed⟩ := CGMNCompleteBase.bipartite_gap t ht
  have h := parameters (CGMNCompleteBase.replacement t)
  exact ⟨bp,by rw [h.2.2.2.unique listed,h.2.1.unique ordinary]⟩

example : totalListNumber (CGMNCompleteBase.replacement 3) =
    totalNumber (CGMNCompleteBase.replacement 3) + 1 := (replacement_attains 3 (by decide)).2

end MathPapers.Combinatorics.CGMNBipartiteGap
