import MathPapers.Combinatorics.BKWComponentSearch

/-! Local search work and disjointness of the input lists read by component
representatives. The charge here is the sum of the measured palette searches. -/
namespace MathPapers.Combinatorics.BKWComponentWork
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentTables
open BKWShannon BKWTrimRows
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def ceiling (slots width : ℕ) :=
  (range (slots+1)).sup fun a => (range (width+1)).sup fun b => BKWPaletteCost.parameter a b

theorem under_ceiling {a b slots width : ℕ} (ha : a≤slots) (hb : b≤width) :
    BKWPaletteCost.parameter a b ≤ ceiling slots width := by
  apply (le_sup (s:=range (width+1)) (f:=fun i => BKWPaletteCost.parameter a i) (mem_range.mpr (by omega : b<width+1))).trans
  exact le_sup (f:=fun j => (range (width+1)).sup (BKWPaletteCost.parameter j)) (mem_range.mpr (by omega))

omit [DecidableEq C] in
theorem input_subset (S : Nodes n) (V : Input n C) :
    entries (takeInput S V)=∑ x∈S,(V.get x).length := by
  unfold entries
  simp only [take_get]
  have range_eq : (univ : Finset (Fin (size S))).map (embed S)=S := by
    ext x; constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact member S i
    · intro hx
      exact mem_map.mpr ⟨index S x hx,mem_univ _,embed_index ..⟩
  calc _ = ∑ x∈univ.map (embed S),(V.get x).length := (sum_map ..).symm
       _ = _ := congrArg (fun T => ∑ x∈T,(V.get x).length) range_eq

theorem vertex_owner (G : Multi n m) (x v : Fin n)
    (key : root G x=x) (hv : v∈component G univ x) : root G v=x := by
  apply (same_root G ?_).trans key
  simpa only [part_get] using component_eq_of_mem G (mem_univ x) hv

theorem edge_owner (G : Multi n m) (x : Fin n) (e : Fin m)
    (key : root G x=x) (he : e∈rows G (component G univ x)) : root G (G.first.get e)=x :=
  vertex_owner G x _ key (mem_filter.mp he).2.1

theorem partition_bound {k : ℕ} (owner : Fin k → Fin n) (pieces : Fin n → Finset (Fin k))
    (ok : ∀ x i,i∈pieces x → owner i=x) (weight : Fin k → ℕ) :
    (∑ x, ∑ i∈pieces x,weight i)≤∑ i,weight i := by
  calc _ ≤ ∑ x : Fin n,∑ i : Fin k,if owner i=x then weight i else 0 := by
          apply sum_le_sum; intro x _
          rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi; exact mem_filter.mpr ⟨mem_univ _,ok x i hi⟩
          · simp
       _ = _ := by rw [sum_comm]; simp

def picked (G : Multi n m) (x : Fin n) (S : Finset α) := if root G x=x then S else ∅

omit [DecidableEq C] in
theorem input_once (G : Multi n m) (V : Input n C) (E : Input m C) :
    (∑ x, if root G x=x then entries (takeInput (component G univ x) V)+
      entries (takeInput (rows G (component G univ x)) E) else 0)≤entries V+entries E := by
  have v := partition_bound (root G) (fun x => picked G x (component G univ x))
    (fun x i h => by by_cases k : root G x=x
                     · exact vertex_owner G x i k (by simpa [picked,k] using h)
                     · simp [picked,k] at h) (fun i => (V.get i).length)
  have e := partition_bound (fun i => root G (G.first.get i)) (fun x => picked G x (rows G (component G univ x)))
    (fun x i h => by by_cases k : root G x=x
                     · exact edge_owner G x i k (by simpa [picked,k] using h)
                     · simp [picked,k] at h) (fun i => (E.get i).length)
  apply le_trans _ (Nat.add_le_add v e)
  rw [←sum_add_distrib]
  apply sum_le_sum; intro x _
  by_cases k : root G x=x <;> simp [picked,k,input_subset]

end MathPapers.Combinatorics.BKWComponentWork
