import MathPapers.Combinatorics.HMTThirteenReduction
import MathPapers.Combinatorics.HMTNineSixSeven

/-! Hanson–MacGillivray–Toft Theorem 2: fourteen is exactly the least
order of a bipartite graph not choosable from three colours per vertex. -/
namespace MathPapers.Combinatorics.HMTTheoremTwo

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWCompleteBipartite
open BKWRegularLists BKWSectionSevenQuestions HMTPartitionLayers HMTThirteenReduction
variable {n m t : ℕ}

theorem certificate : nineCase := HMTNineSixSeven.nine_six_seven

theorem rectangles {a b : ℕ} (size : a+b ≤ 13) : vertexChoosable (graph a b) 3 :=
  complete_thirteen certificate size

def shore (b : Fin n → Bool) (x : Bool) := univ.filter (fun v => b v = x)

theorem bipartite_thirteen (G : Multi n m) (b : Fin n → Bool) (bp : twoColor G univ b) (size : n ≤ 13) :
    vertexChoosable G 3 := by
  classical
  intro V hv
  let L := shore b false
  let R := shore b true
  let eL := Fintype.equivFin ↥L
  let eR := Fintype.equivFin ↥R
  have count : Fintype.card ↥L + Fintype.card ↥R ≤ 13 := by
    have e : L.card + R.card = n := by
      simpa [L,R,shore] using filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n))) (fun x => b x = false)
    simpa only [Fintype.card_coe,e] using size
  obtain ⟨A,l,r⟩ := hits_thirteen certificate (fun i => (V.get (eL.symm i).val).toFinset)
    (fun j => (V.get (eR.symm j).val).toFinset) (fun _ => hv _) (fun _ => hv _) count
  have choice (v : Fin n) : ∃ z ∈ V.get v, z ∈ A ↔ b v = false := by
    cases h : b v with
    | false =>
        let x : ↥L := ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        obtain ⟨z,mem,inside⟩ := l (eL x)
        exact ⟨z,by simpa [x] using mem,by simp [inside]⟩
    | true =>
        let x : ↥R := ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        obtain ⟨z,mem,out⟩ := r (eR x)
        exact ⟨z,by simpa [x] using mem,by simp [out]⟩
  choose paint mem flag using choice
  refine ⟨Vector.ofFn paint,fun v => by simpa [BKWRegularize.row_get] using mem v,?_⟩
  intro x y adj eq
  have same : paint x = paint y := by simpa [BKWRegularize.row_get] using eq
  have flags : b x = false ↔ b y = false := (flag x).symm.trans (same ▸ flag y)
  have diff := bp x (mem_univ _) y (mem_univ _) adj
  cases hx : b x <;> cases hy : b y <;> simp_all

def badOrder (n k : ℕ) := ∃ (m : ℕ) (G : Multi n m), (∃ b, twoColor G univ b) ∧ ¬vertexChoosable G k

theorem fourteen : badOrder 14 3 := by
  refine ⟨7*7,graph 7 7,bipartite 7 7,?_⟩
  intro choosable
  obtain ⟨hv,he,bad⟩ := ERTSevenTriples.total_obstruction (by decide : 7 ≤ 7)
  have total := (regular_iff (graph 7 7) degree (bipartite ..)).2 choosable
  exact bad (total _ _ (fun x => (hv x).ge) (fun e => (he e).ge))

theorem theorem_2 : IsLeast {N | badOrder N 3} 14 :=
  ⟨fourteen,by
    rintro N ⟨e,G,⟨b,bp⟩,fails⟩
    by_contra! h
    exact fails (bipartite_thirteen G b bp (by omega))⟩

theorem square_three (t : ℕ) : vertexChoosable (graph t t) 3 ↔ t ≤ 6 := by
  refine ⟨?_,fun small => rectangles (by omega)⟩
  intro ok
  by_contra! large
  obtain ⟨hv,he,bad⟩ := ERTSevenTriples.total_obstruction (t := t) (by omega)
  exact bad ((regular_iff _ degree (bipartite ..)).2 ok _ _ (fun x => (hv x).ge) (fun e => (he e).ge))

theorem least_budget (low : 3 ≤ t) (high : t ≤ 6) (v : ℕ) :
    mixedChoosable (graph t t) v t ↔ t+3 ≤ v := by
  constructor
  · intro ok
    by_contra! h
    have := (BKWSquareBadLists.surplus_two_iff t).1 (ERTSevenTriples.vertex_budget_mono _ ok (by omega))
    omega
  · intro le
    exact ERTSevenTriples.vertex_budget_mono _ ((regular_iff _ degree (bipartite ..)).2 ((square_three t).2 high)) le

end MathPapers.Combinatorics.HMTTheoremTwo
