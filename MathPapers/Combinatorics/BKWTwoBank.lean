import MathPapers.Combinatorics.BKWTwoBankProjection

/-! BKW Conjecture C when on one shore each vertex either has at
most two neighbours or satisfies a direct degree-plus-support bound. -/
namespace MathPapers.Combinatorics.BKWTwoBank
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWTwoBankMatching BKWTwoBankProjection BKWSevenChoice BKWSectionSeven
open BKWSectionSevenQuestions BKWShorePrecolor
open MZNCompleteBipartite (edgeStage)
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def shape (G : Multi n m) (s : Fin n → Bool) := ∀ y, s y=true →
  (nbr G univ y).card≤2 ∨ (star G y).card+(nbr G univ y).card≤maxDegree G+1

def allocation (G : Multi n m) :=
  mate G ((edgeStage G (palette m (maxDegree G))).getD (Vector.replicate _ 0))

def plan (G : Multi n m) (V : Input n ℕ) :=
  colours G (allocation G) (fun x => (V.get x).toFinset)

def solve (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) (E : Input m ℕ) :=
  BKWShorePrecolor.solve G s V E (plan G V)

theorem covered (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) :
    covers G (allocation G) := by
  obtain ⟨w,out,h⟩ := matching G s bp
  simpa [allocation,out] using h

theorem leftover (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : shape G s) (V : Input n ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (y) (hy : s y=true) :
    (star G y).card < ((V.get y).toFinset \ neighborColors G (plan G V) y).card := by
  let A (x) := (V.get x).toFinset
  by_cases loose : (star G y).card+(nbr G univ y).card < (A y).card
  · have size : (neighborColors G (plan G V) y).card≤(nbr G univ y).card := card_image_le
    have := card_le_card_sdiff_add_card (s:=A y) (t:=neighborColors G (plan G V) y)
    change (star G y).card < (A y \ neighborColors G (plan G V) y).card
    omega
  have large (x) : maxDegree G+2≤(A x).card := hv x
  have h := large y
  have nd := neighbor_degree G univ y
  have d := degree_le_max G y
  have small := (bound y hy).resolve_right (by omega)
  have full : (star G y).card=maxDegree G := by omega
  have two : (nbr G univ y).card=2 := by omega
  obtain ⟨x,hx,eq⟩ := covered G s bp y full (by omega)
  have pos (v) : (A v).Nonempty := card_pos.mp ((by omega : 0<maxDegree G+2).trans_le (large v))
  obtain ⟨c,sub⟩ := save G (allocation G) A pos x y hx eq two (by have := large x; omega)
  have card := pred_card_le_card_erase (s:=A y) (a:=c)
  exact lt_of_lt_of_le (by omega : (star G y).card < ((A y).erase c).card) (card_le_card sub)

theorem exact_budget (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : shape G s) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e≤((E.get e).toFinset.erase (plan G V (preEnd G s e))).card) :
    ∃ t, solve G s V E=some t ∧ totalLegal G V E t ∧ ∀ x, s x=false → t.1.get x=plan G V x := by
  apply BKWShorePrecolor.solve_correct G s bp V E (plan G V) _ he (leftover G s bp bound V hv)
  intro x _
  apply List.mem_toFinset.mp
  exact allowed G (allocation G) (fun z => (V.get z).toFinset)
    (fun z => card_pos.mp ((by omega : 0<maxDegree G+2).trans_le (hv z))) x

theorem solve_correct (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : shape G s) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e+1≤(E.get e).toFinset.card) :
    ∃ t, solve G s V E=some t ∧ totalLegal G V E t := by
  have room (e) : endpointMax G e≤((E.get e).toFinset.erase (plan G V (preEnd G s e))).card := by
    have := pred_card_le_card_erase (s:=(E.get e).toFinset) (a:=plan G V (preEnd G s e))
    have := he e
    omega
  obtain ⟨t,out,legal,_⟩ := exact_budget G s bp bound V E hv room
  exact ⟨t,out,legal⟩

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (bound : shape G s) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  obtain ⟨t,_,legal⟩ := solve_correct G s bp bound V E hv
    (fun e => (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he e))
  exact ⟨t,legal⟩

theorem two (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bound : ∀ y, s y=true → (nbr G univ y).card≤2) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  mixed G s bp (fun y hy => .inl (bound y hy))

end MathPapers.Combinatorics.BKWTwoBank
