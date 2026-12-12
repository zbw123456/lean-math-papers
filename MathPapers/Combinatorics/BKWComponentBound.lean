import MathPapers.Combinatorics.BKWComponentWork

/-! Sum the actual charged search work, including one trim per input row.
The finite maximum depends only on the allowed local order. -/
namespace MathPapers.Combinatorics.BKWComponentBound
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentTables
open BKWShannon BKWTrimRows BKWComponentWork BKWBalancedOrder
variable {n m : ℕ} {C : Type*} [DecidableEq C]

theorem local_work (G : Multi n m) (S : Nodes n) (V : Input n C) (E : Input m C) (slots width : ℕ)
    (small : size S+size (rows G S)≤slots) (narrow : maxDegree (induced G S)+2≤width) :
    (block G S V E).2 ≤ ceiling slots width+
    (entries (takeInput S V)+entries (takeInput (rows G S) E))*(width+3) := by
  let d := maxDegree (induced G S)
  have w : max (d+2) (d+1)≤width := by omega
  apply (BKWPaletteCost.linear_input (induced G S) (d+2) (d+1) (takeInput S V) (takeInput (rows G S) E)).trans
  exact Nat.add_le_add (under_ceiling small w) (Nat.mul_le_mul_left _ (Nat.add_le_add_right w 3))

theorem all_components (G : Multi n m) (V : Input n C) (E : Input m C) (slots width : ℕ)
    (bound : ∀ x, let S := component G univ x; size S+size (rows G S)≤slots ∧ maxDegree (induced G S)+2≤width) :
    (BKWComponentTables.solve G V E).2 ≤ n*ceiling slots width+(entries V+entries E)*(width+3) := by
  let input (x : Fin n) := if root G x=x then entries (takeInput (component G univ x) V)+
    entries (takeInput (rows G (component G univ x)) E) else 0
  have work (x : Fin n) : ((cells G V E).get x).2 ≤ ceiling slots width+input x*(width+3) := by
    simp only [cells,cellMap,BKWRegularize.row_get,read_key,part_get,input]
    by_cases h : root G x=x
    · simpa only [h,if_true] using local_work G (component G univ x) V E slots width (bound x).1 (bound x).2
    · simp [h]
  calc (∑ x,((cells G V E).get x).2) ≤ ∑ x, (ceiling slots width+input x*(width+3)) :=
          sum_le_sum (fun x _ => work x)
       _ = n*ceiling slots width+(∑ x,input x)*(width+3) := by simp [sum_add_distrib,sum_mul]
       _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (input_once G V E)) _

theorem degree_bound (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) : maxDegree G≤n-1 := by
  apply Finset.sup_le; intro x _
  apply (degree_le_opposite G hs s bp x).trans
  have sub : shoreSet s (!(s x)) ⊆ univ.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    have eq : s y = !(s y) := (mem_filter.mp hy).2
    cases h : s y <;> rw [h] at eq <;> contradiction
  simpa using card_le_card sub

theorem nine (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component G univ x) ≤ 9) (V : Input n C) (E : Input m C) :
    (BKWComponentTables.solve G V E).2 ≤ n*ceiling 29 10+(entries V+entries E)*13 := by
  apply all_components G V E 29 10
  intro x
  let S := component G univ x
  let H := induced G S
  have si := BKWCubicSmallOrder.induced_simple G S hs
  have bi := BKWCoreCircuits.induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have a := ord x
  have b := degree_bound H si (s ∘ embed S) bi
  exact ⟨BKWMixedNineAlgorithm.objects_le H si _ bi a,by change maxDegree H+2≤10; change size S≤9 at a; omega⟩

end MathPapers.Combinatorics.BKWComponentBound
