import MathPapers.Combinatorics.BKWEdgePalette

/-! Independent local palettes on the first shore, and a common edge palette without a given bipartition. -/
namespace MathPapers.Combinatorics.BKWEdgePaletteCommon
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWEdgePalette BKWShannon
variable {n m : ℕ} {C : Type*} [DecidableEq C]

theorem false_end (G : Multi n m) {side : Fin n → Bool} (bp : twoColor G univ side) (e) :
    ∃ x, side x = false ∧ incident G x e := by
  have diff := bp _ (mem_univ _) _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  cases hx : side (G.first.get e) with
  | false => exact ⟨_,hx,Or.inl rfl⟩
  | true =>
    have hy : side (G.second.get e) = false := by cases h : side (G.second.get e) <;> simp_all
    exact ⟨_,hy,Or.inr rfl⟩

theorem local_palettes (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (P : Fin n → Finset C)
    (bp : twoColor G univ side) (left : ∀ x, side x = false → ∃ c ∈ V.get x, c ∉ P x)
    (right : ∀ x, side x = true → (nbr G univ x).card < (V.get x).toFinset.card)
    (rows : ∀ x, side x = false → ∀ e, incident G x e → endpointMax G e+1 ≤ (P x).card ∧ P x ⊆ (E.get e).toFinset) :
    ∃ w, solve G side V E = some w ∧ totalLegal G V E w := by
  refine solve_correct G side V E bp ?_ right ?_
  · intro x hx
    obtain ⟨a,ma,out⟩ := left x hx
    refine ⟨a,ma,?_⟩
    intro hit
    obtain ⟨e,inc,t,member⟩ := (excluded_iff ..).mp hit
    obtain ⟨d,sub⟩ := rows x hx e inc
    have eq := eq_of_subset_of_card_le sub (t.trans d)
    exact out (eq ▸ List.mem_toFinset.mpr member)
  · intro e
    obtain ⟨x,hx,inc⟩ := false_end G bp e
    obtain ⟨d,sub⟩ := rows x hx e inc
    exact d.trans (card_le_card sub)

theorem computed_shores (G : Multi n m) (bp : ∃ b, twoColor G univ b) : twoColor G univ (partition G).get := by
  rintro x _ y _ ⟨e,⟨a,b⟩|⟨a,b⟩⟩
  · simpa [←a,←b] using partition_correct G bp e (by simp [Vector.get])
  · simpa [←a,←b] using (partition_correct G bp e (by simp [Vector.get])).symm

def solve (G : Multi n m) (V : Input n C) (E : Input m C) := BKWEdgePalette.solve G (partition G).get V E

theorem common_palette (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) {D}
    (cap : maxDegree G ≤ D) (bp : ∃ b, twoColor G univ b) (uniform : D+1 ≤ P.card)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, P ⊆ (E.get e).toFinset) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨Q,sub,card⟩ := exists_subset_card_eq uniform
  have bound (z : Fin n) : (star G z).card ≤ D := (le_sup (f := fun z => (star G z).card) (mem_univ z)).trans cap
  apply local_palettes G (partition G).get V E (fun _ => Q) (computed_shores G bp)
  · intro x _
    have notSub : ¬ (V.get x).toFinset ⊆ Q := by intro h; have := card_le_card h; have := hv x; omega
    obtain ⟨c,hc,out⟩ := not_subset.mp notSub
    exact ⟨c,List.mem_toFinset.mp hc,out⟩
  · intro x _
    have lo := (neighbor_degree G univ x).trans (bound x)
    have hi := hv x
    omega
  · intro x _ e _
    exact ⟨card ▸ Nat.add_le_add_right (max_le (bound _) (bound _)) 1,sub.trans (he e)⟩

end MathPapers.Combinatorics.BKWEdgePaletteCommon
