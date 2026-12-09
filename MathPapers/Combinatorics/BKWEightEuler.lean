import MathPapers.Combinatorics.BKWEightConfigurations
import MathPapers.Combinatorics.BKWSevenCycles

/-! Two uses of (13) on the original drawing: delete the 2-vertices, and
retain the bipartite graph between degrees 3–5 and their neighbours.
This accounts for face charge without adding a diagonal to a face. -/
namespace MathPapers.Combinatorics.BKWEightEuler
open Finset BKWCut BKWVertexGraph BKWSevenState BKWSevenDensity BKWSevenSurface
open BKWSevenIncidence BKWSevenGirth BKWEightConfigurations
variable {n m : ℕ}

def twos (G : Multi n m) := univ.filter fun x => deg G x=2
def middle (G : Multi n m) := univ.filter fun x => 3≤deg G x ∧ deg G x≤5
def upper (G : Multi n m) := univ.filter fun x => 9≤deg G x

theorem independent_of_five {G : Multi n m} (hv : heavy G) {U : Nodes n} (five : ∀ x∈U, deg G x≤5) :
    independent G U := by
  intro x hx y hy adj
  have := heavy_adj hv adj; have := five x hx; have := five y hy; omega

theorem incidence_count (G : Multi n m) (U : Nodes n) (ind : independent G U) :
    (rows G U).card=∑ x ∈ U, deg G x := by
  unfold deg BKWCut.star
  simp only [card_filter]
  rw [sum_comm]
  unfold rows
  rw [card_filter]
  apply sum_congr rfl
  intro e _
  have split (x : Fin n) : (if incident G x e then 1 else 0 : ℕ) =
      (if x=G.first.get e then 1 else 0)+(if x=G.second.get e then 1 else 0) := by
    have back := (G.distinct e).symm
    unfold incident; split_ifs <;> simp_all [G.distinct e]
  simp only [split,sum_add_distrib]
  have no := fun (a : G.first.get e∈U) (b : G.second.get e∈U) => ind _ a _ b (pair_adj G e)
  by_cases a : G.first.get e∈U <;> by_cases b : G.second.get e∈U <;> simp_all

theorem all_degrees (G : Multi n m) : ∑ x, deg G x = 2*m := by
  have h := BKWSevenDensity.handshake G univ
  have eq : ∑ x∈support G univ, degree G univ x = ∑ x, deg G x := by
    change ∑ x∈support G univ, deg G x = ∑ x, deg G x
    apply sum_subset (subset_univ _)
    intro x _ no
    simpa [support,deg,degree,incidentRows,BKWCut.star] using no
  simpa [eq] using h

theorem deleted_two_charge {G : Multi n m} {χ} (drawing : Drawing G χ) (sign : 0≤χ) (sg : simple G) (hv : heavy G) :
    2*m + 2*(twos G).card ≤ 6*n := by
  let U := twos G
  let R := rows G U
  have ind : independent G U := independent_of_five hv fun x hx => by have := (mem_filter.mp hx).2; omega
  have count : R.card=U.card*2 := by
    rw [incidence_count G U ind]
    calc
      _ = ∑ _x ∈ U, 2 := sum_congr rfl fun _ hx => (mem_filter.mp hx).2
      _ = _ := by simp
  have sub : support G Rᶜ ⊆ Uᶜ := by
    intro x hx
    obtain ⟨e,he,inc⟩ := (support_iff ..).mp hx
    apply mem_compl.mpr; intro xu
    apply (mem_compl.mp he)
    apply mem_filter.mpr
    rcases inc with rfl|rfl
    · exact ⟨mem_univ _,Or.inl xu⟩
    · exact ⟨mem_univ _,Or.inr xu⟩
  have eu := nonnegative_mad drawing sign (by decide : 3≤3) (simple_girth sg) Rᶜ
  have v := card_compl_add_card U
  have e := card_compl_add_card R
  simp only [Fintype.card_fin] at v e
  have le := card_le_card sub
  change 2*m+2*U.card≤6*n
  omega

theorem bipartite_girth {G : Multi n m} (sg : simple G) {U : Nodes n} (ind : independent G U)
    (B : Finset (Fin m)) (sub : B ⊆ rows G U) (ne : B.Nonempty)
    (cycle : (inc G.first.get G.second.get).mulVec (flag B)=0) : 4≤B.card := by
  have three := simple_girth sg B ne cycle
  by_contra! h
  have size : B.card=3 := by omega
  let z (x : Fin n) : K := if x∈U then 1 else 0
  have one (e) (he : e∈B) : z (G.first.get e)-z (G.second.get e)=1 := by
    have mem := (mem_filter.mp (sub he)).2
    have no := fun (a : G.first.get e∈U) (b : G.second.get e∈U) => ind _ a _ b (pair_adj G e)
    by_cases a : G.first.get e∈U <;> by_cases b : G.second.get e∈U <;> simp_all [z]
  have zero := BKWSevenCycles.gradient_sum G B cycle z
  rw [sum_congr rfl one] at zero
  simp [size] at zero
  exact (by decide : (3 : K) ≠ 0) zero

theorem bipartite_charge {G : Multi n m} {χ} (drawing : Drawing G χ) (sign : 0≤χ) (sg : simple G) (hv : heavy G) :
    (∑ x ∈ middle G, deg G x) ≤ 2*(middle G).card+2*(upper G).card := by
  let U := middle G
  let A := rows G U
  have five (x) (hx : x∈U) : deg G x≤5 := (mem_filter.mp hx).2.2
  have ind := independent_of_five hv five
  have sub : support G A ⊆ U ∪ upper G := by
    intro x hx
    obtain ⟨e,he,ix⟩ := (support_iff ..).mp hx
    have u := (mem_filter.mp he).2
    have sum := heavy_adj hv (pair_adj G e)
    rcases ix with rfl|rfl <;> rcases u with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by have := five _ h; omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by have := five _ h; omega⟩)
    · exact mem_union_left _ h
  have v := (card_le_card sub).trans (card_union_le ..)
  have bd : A.card ≤ 2*(support G A).card := by
    by_cases dense : (support G A).card<A.card
    · obtain ⟨f,eu,fc⟩ := drawing_faces_on drawing A dense (bipartite_girth sg ind)
      omega
    · omega
  rw [←incidence_count G U ind]
  change A.card ≤ 2*U.card+2*(upper G).card
  omega

end MathPapers.Combinatorics.BKWEightEuler
