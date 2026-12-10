import MathPapers.Combinatorics.BKWCoreCircuits

/-! A sharper core criterion distinguishes row degree from the number of neighbours. -/
namespace MathPapers.Combinatorics.BKWCoreSparse
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreTransfer BKWCoreCircuits
open BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWNineRestriction
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def rowDegree (G : Multi n m) (S : Nodes n) (x) := ((rows G S) ∩ star G x).card

theorem induced_count (G : Multi n m) (S : Nodes n) (x) : (star (induced G S) x).card = rowDegree G S (embed S x) := by
  have eq : (star (induced G S) x).map (embed (rows G S)) = rows G S ∩ star G (embed S x) := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact mem_inter.mpr ⟨member ..,mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mp (mem_filter.mp hf).2⟩⟩
    · intro he
      obtain ⟨hr,hs⟩ := mem_inter.mp he
      let f := index (rows G S) e hr
      have eq : embed (rows G S) f = e := embed_index ..
      exact mem_map.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mpr (eq ▸ (mem_filter.mp hs).2)⟩,eq⟩
  simp only [rowDegree,←eq,card_map]

def localBound (G : Multi n m) (D : ℕ) := ∀ x ∈ core G, rowDegree G (core G) x + (nbr G (core G) x).card ≤ D+2

theorem solve_correct (G : Multi n m) (V : Input n C) (E : Input m C) {D} (cap : maxDegree G ≤ D)
    (bp : ∃ b, twoColor G (core G) b) (room : localBound G D) (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card)
    (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) : ∃ w, BKWCoreCircuits.solve G V E = some w ∧ totalLegal G V E w := by
  apply solve_of_budget G V E cap bp _ hv he
  intro x
  change (star (induced G (core G)) x).card + max 2 (nbr (induced G (core G)) univ x).card ≤ _
  rw [induced_count,neighbors_size,max_eq_right ((core_greatest G).1 _ (member ..))]
  exact room _ (member ..)

theorem mixed (G : Multi n m) {D} (cap : maxDegree G ≤ D) (bp : ∃ b, twoColor G (core G) b) (room : localBound G D) :
    mixedChoosable G (D+2) (D+1) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := solve_correct G V E cap bp room hv he
  exact ⟨w,ok⟩

theorem obstructing_vertex (G : Multi n m) {D} (cap : maxDegree G ≤ D) (bp : ∃ b, twoColor G (core G) b)
    (bad : ¬mixedChoosable G (D+2) (D+1)) : ∃ x ∈ core G, D+3 ≤ rowDegree G (core G) x + (nbr G (core G) x).card := by
  by_contra! h
  exact bad (mixed G cap bp fun x hx => by have := h x hx; omega)

end MathPapers.Combinatorics.BKWCoreSparse
