import MathPapers.Combinatorics.BKWCrownBundlePaste

/-! The two endpoints and their shared rows form a clique of items.
One edge outside the clique meets every item except the far endpoint. -/
namespace MathPapers.Combinatorics.BKWCrownBundleCounts
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBrooksCut BKWShannon
variable {n m : ℕ}

def cluster (G : Multi n m) (x y : Fin n) : Active n m :=
  ({x,y} : Nodes n).disjSum (bundle G x y)

theorem cluster_card (G : Multi n m) {x y : Fin n} (ne : x ≠ y) :
    (cluster G x y).card = mult G x y + 2 := by
  simp [cluster,ne,mult,add_comm]

theorem clique (G : Multi n m) {x y} (link : linked G x y)
    {a b} (ha : a ∈ cluster G x y) (hb : b ∈ cluster G x y) (ne : a ≠ b) : conflict G a b := by
  rcases a with v|e <;> rcases b with w|f <;> simp only [cluster,inl_mem_disjSum,inr_mem_disjSum,
    mem_insert,mem_singleton,mem_bundle] at ha hb
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · contradiction
    · exact link
    · exact BKWVertexGraph.swap G link
    · contradiction
  · rcases ha with rfl|rfl
    · exact hb.1
    · exact hb.2
  · rcases hb with rfl|rfl
    · exact ha.1
    · exact ha.2
  · exact same_star G (x := x) ha.1 hb.1 ne

theorem outside_touch (G : Multi n m) {x y e} (hit : incident G x e) (far : ¬ incident G y e)
    {a} (ha : a ∈ cluster G x y) (ne : a ≠ Sum.inl y) : conflict G a (.inr e) := by
  cases a with
  | inl v =>
    have : v=x ∨ v=y := by simpa [cluster] using ha
    rcases this with rfl|rfl
    · exact hit
    · contradiction
  | inr f =>
    have pair : incident G x f ∧ incident G y f := by simpa [cluster,mem_bundle] using ha
    exact same_star G (x := x) pair.1 hit (by
      intro eq; have h : f=e := Sum.inr.inj eq; exact far (h ▸ pair.2))

theorem total_edge (G : Multi n m) (e : Fin m) :
    (neighbors G univ (.inr e)).card + mult G (G.first.get e) (G.second.get e) =
      d G (G.first.get e) + d G (G.second.get e) + 1 := by
  have eq := edge_count G e (x := G.first.get e) (Or.inl rfl)
  have cut : neighbors G (univ.erase (.inl (G.first.get e))) (.inr e) =
      (neighbors G univ (.inr e)).erase (.inl (G.first.get e)) := by ext; simp [neighbors]
  have hit : Sum.inl (G.first.get e) ∈ neighbors G univ (.inr e) :=
    mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  rw [cut] at eq
  have := card_erase_add_one hit
  omega

theorem total_bound (G : Multi n m) {x y} (ne : x ≠ y) (dx : d G x ≤ mult G x y + 1)
    (dy : d G y ≤ mult G x y + 1) {i} (hi : i ∈ cluster G x y) :
    (neighbors G univ i).card ≤ mult G x y + 3 := by
  have swap : mult G y x = mult G x y := congrArg Finset.card (bundle_swap G _ _)
  cases i with
  | inl v =>
    rw [vertex_count]
    have := distinct_bound G ne
    have := distinct_bound G ne.symm
    have either : v=x ∨ v=y := by simpa [cluster] using hi
    rcases either with rfl|rfl <;> omega
  | inr e =>
    have pair : incident G x e ∧ incident G y e := by simpa [cluster,mem_bundle] using hi
    have := total_edge G e
    rcases pair.1 with rfl|rfl <;> rcases pair.2 with rfl|rfl <;> first | contradiction | omega

theorem outside_bound (G : Multi n m) {x e} (hit : incident G x e) :
    (neighbors G univ (.inr e)).card ≤ d G x + maxDegree G := by
  have pos : 0 < mult G (G.first.get e) (G.second.get e) :=
    card_pos.mpr ⟨e,(mem_bundle G).mpr ⟨Or.inl rfl,Or.inr rfl⟩⟩
  have := total_edge G e
  have a : d G (G.first.get e) ≤ maxDegree G := star_le G _
  have b : d G (G.second.get e) ≤ maxDegree G := star_le G _
  rcases hit with rfl|rfl <;> omega

end MathPapers.Combinatorics.BKWCrownBundleCounts
