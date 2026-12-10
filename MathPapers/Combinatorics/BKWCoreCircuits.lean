import MathPapers.Combinatorics.BKWCoreTransfer
import MathPapers.Combinatorics.BKWSupportLists

/-! Bipartite cycle cores, with parallel rows and arbitrary attached trees of bundles. -/
namespace MathPapers.Combinatorics.BKWCoreCircuits
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreTransfer
open BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWNineRestriction
variable {n m : ℕ} {C : Type*} [DecidableEq C]

theorem induced_degree (G : Multi n m) (S : Nodes n) (x) : (star (induced G S) x).card ≤ (star G (embed S x)).card := by
  have sub : (star (induced G S) x).map (embed (rows G S)) ⊆ star G (embed S x) := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mp (mem_filter.mp he).2⟩
  simpa only [card_map] using card_le_card sub

theorem neighbors_size (G : Multi n m) (S : Nodes n) (x) :
    (nbr (induced G S) univ x).card = (nbr G S (embed S x)).card := by
  have eq : (nbr (induced G S) univ x).map (embed S) = nbr G S (embed S x) := by
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨member ..,(link_iff ..).mp (mem_filter.mp hw).2⟩
    · intro h
      obtain ⟨hv,rel⟩ := mem_filter.mp h
      let y := index S v hv
      have eq : embed S y = v := embed_index ..
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(link_iff ..).mpr (by rwa [eq])⟩,eq⟩
  rw [←eq,card_map]

theorem induced_twoColor (G : Multi n m) (S : Nodes n) {b} (bp : twoColor G S b) :
    twoColor (induced G S) univ (b ∘ embed S) := fun x _ y _ h => bp _ (member S x) _ (member S y) ((link_iff ..).mp h)

def solve (G : Multi n m) (V : Input n C) (E : Input m C) : Option (Vector C n × Vector C m) := do
  let (v,c) ← BKWSupportLists.solve (graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E)
  BKWCoreTransfer.solve G V E v c

theorem solve_of_budget (G : Multi n m) (V : Input n C) (E : Input m C) {D} (cap : maxDegree G ≤ D)
    (bp : ∃ b, twoColor G (core G) b)
    (room : ∀ x, (star (graph G) x).card + BKWSupportLists.demand (graph G) x ≤ D+2)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨b,hb⟩ := bp
  let S := core G
  have degBound (x) : (star (graph G) x).card ≤ D :=
    ((induced_degree G S x).trans (le_sup (f := fun z => (star G z).card) (mem_univ _))).trans cap
  have vr (x) : (star (graph G) x).card + BKWSupportLists.demand (graph G) x ≤ ((takeInput S V).get x).toFinset.card := by
    rw [take_get]; exact (room x).trans (hv _)
  have er (e) : BKWTotalColoring.endpointMax (graph G) e ≤ ((takeInput (rows G S) E).get e).toFinset.card := by
    rw [take_get]
    have := he (embed (rows G S) e)
    apply le_trans (b := D)
    · exact max_le (degBound _) (degBound _)
    · omega
  obtain ⟨⟨v,c⟩,out,legal⟩ := BKWSupportLists.solve_correct (graph G) (takeInput S V) (takeInput (rows G S) E)
    ⟨_,induced_twoColor G S hb⟩ vr er
  obtain ⟨a,d,finished,ok,_⟩ := BKWCoreTransfer.solve_correct G V E v c cap hv he legal
  exact ⟨(a,d),by change (BKWSupportLists.solve _ _ _).bind _ = _; rw [out]; exact finished,ok⟩

theorem solve_correct (G : Multi n m) (V : Input n C) (E : Input m C) {D} (cap : maxDegree G ≤ D)
    (bp : ∃ b, twoColor G (core G) b) (two : ∀ x ∈ core G, (nbr G (core G) x).card ≤ 2)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  apply solve_of_budget G V E cap bp _ hv he
  intro x
  have d : (star (graph G) x).card ≤ D := ((induced_degree G (core G) x).trans
    (le_sup (f := fun z => (star G z).card) (mem_univ _))).trans cap
  have s := (neighbors_size G (core G) x).le.trans (two _ (member ..))
  unfold BKWSupportLists.demand
  exact Nat.add_le_add d (max_le le_rfl s)

theorem mixed (G : Multi n m) (bp : ∃ b, twoColor G (core G) b)
    (two : ∀ x ∈ core G, (nbr G (core G) x).card ≤ 2) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := solve_correct G V E le_rfl bp two hv he
  exact ⟨w,ok⟩

end MathPapers.Combinatorics.BKWCoreCircuits
