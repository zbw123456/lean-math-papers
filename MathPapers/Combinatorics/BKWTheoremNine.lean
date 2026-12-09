import MathPapers.Combinatorics.BKWNineSearch
import MathPapers.Combinatorics.BKWSevenChoice

/-! BKW Theorem 9. Small vertices are restored after their incident
edges. Every other extension takes either one edge or one bipartite block. -/
namespace MathPapers.Combinatorics.BKWTheoremNine
open Finset BKWCut BKWVariableLists BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenBatch BKWSevenBlock
open BKWNineSearch BKWNineExtension BKWSevenSurface BKWDecomposition BKWTotalColoring BKWSevenChoice
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def run (G : Multi n m) (L : Item n m → List C) : ℕ → Active n m → Table n m C
  | 0,_ => table fun _ => none
  | j+1,S =>
    match choose G S with
    | .done => table fun _ => none
    | .one t => fill G L (S.erase t) t (run G L j (S.erase t))
    | .group B U => batch G L S B (sideOf U) (run G L j (S \ tags B))

theorem run_correct (G : Multi n m) (L : Item n m → List C) {χ eps D}
    (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G) (big : 12≤D) (cap : BKWShannon.maxDegree G≤D)
    (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card)
    (j : ℕ) (S : Active n m) (md : mode S eps) (pres : held G S) (fuel : S.card≤j) :
    valid G L S (run G L j S) := by
  induction j generalizing S with
  | zero =>
    have eq := card_eq_zero.mp (show S.card=0 by omega)
    simp [eq,valid]
  | succ j ih =>
    have good := choose_correct draw sign sg big cap pres md supply
    cases h : choose G S with
    | done =>
      rw [h] at good
      change S=∅ at good
      simp [good,valid]
    | one t =>
      rw [h] at good
      obtain ⟨mem,slack,keep⟩ := good
      have rec := ih (S.erase t) (fun x hx => md x (mem_of_mem_erase hx)) keep (by have := card_erase_add_one mem; omega)
      have count := (card_le_card (filter_subset_filter (conflict G t) (erase_subset t S))).trans_lt slack
      have ext := extend G L (S.erase t) t _ rec (not_mem_erase t S) count
      rw [insert_erase mem] at ext
      simpa only [run,h] using ext
    | group B U =>
      rw [h] at good
      obtain ⟨b,gone⟩ := good
      obtain ⟨sub,keep,sep,room⟩ := block_extension b pres md gone cap supply
      have lt := BKWSevenAlgorithm.smaller b.1 sub
      have rec := ih (S \ tags B) (fun x hx => md x (mem_sdiff.mp hx).1) keep (by omega)
      have color := batch_correct G L S B (sideOf U) _ rec sep room
        (fun e => by have := supply (.inr e) trivial; omega)
      simpa only [run,h] using color

def edgeAlgorithm (G : Multi n m) (E : Input m C) :=
  decode (run G (lists (Vector.replicate n []) E) (n+m) (BKWTheoremSeven.start n m 0)).2

def totalAlgorithm (G : Multi n m) (V : Input n C) (E : Input m C) := do
  let out := run G (lists V E) (n+m) (BKWTheoremSeven.start n m 1)
  let v ← decode out.1
  let e ← decode out.2
  pure (v,e)

theorem theorem_9_edges (G : Multi n m) {χ D} (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (big : 12≤D) (cap : BKWShannon.maxDegree G≤D) (E : Input m C) (he : ∀ e, D≤(E.get e).toFinset.card) :
    ∃ c, edgeAlgorithm G E=some c ∧ coloring G E c := by
  apply BKWTheoremSeven.edge_result G (Vector.replicate n []) E _ 0
  apply run_correct G _ draw sign sg big cap (eps := 0) _ _ _ (BKWTheoremSeven.initial_mode 0 (by decide))
    (BKWTheoremSeven.initial_held G 0) (BKWTheoremSeven.initial_fuel 0)
  intro t h
  cases t with | inl x => cases h | inr e => exact he e

theorem theorem_9_total (G : Multi n m) {χ D} (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (big : 12≤D) (cap : BKWShannon.maxDegree G≤D) (V : Input n C) (E : Input m C)
    (hv : ∀ x, D+1≤(V.get x).toFinset.card) (he : ∀ e, D+1≤(E.get e).toFinset.card) :
    ∃ w, totalAlgorithm G V E=some w ∧ totalLegal G V E w := by
  have supply (t : Item n m) (_ : eligible 1 t) : D+1≤((lists V E) t).toFinset.card := by
    cases t with | inl x => exact hv x | inr e => exact he e
  have ok := run_correct G (lists V E) draw sign sg big cap supply _ _
    (BKWTheoremSeven.initial_mode 1 (by decide)) (BKWTheoremSeven.initial_held G 1) (BKWTheoremSeven.initial_fuel 1)
  obtain ⟨v,e,vo,eo,legal⟩ := BKWTheoremSeven.total_result G V E _ ok
  exact ⟨(v,e),by simp [totalAlgorithm,vo,eo],legal⟩

theorem exact_at_maximum (G : Multi n m) {χ} (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (big : 12≤BKWShannon.maxDegree G) :
    IsLeast {k | edgeChoosable G k} (BKWShannon.maxDegree G) ∧
    IsLeast {k | totalChoosable G k} (BKWShannon.maxDegree G+1) := by
  constructor
  · exact ⟨fun E he => (theorem_9_edges G draw sign sg big (le_refl _) E he).imp (fun _ h => h.2),
      fun _ h => edge_lower G h⟩
  · exact ⟨fun V E hv he => (theorem_9_total G draw sign sg big (le_refl _) V E hv he).imp (fun _ h => h.2),
      fun _ h => total_lower G (by omega) h⟩

end MathPapers.Combinatorics.BKWTheoremNine
