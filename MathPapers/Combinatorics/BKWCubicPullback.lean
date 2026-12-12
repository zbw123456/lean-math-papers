import MathPapers.Combinatorics.BKWCubicGrid
import MathPapers.Combinatorics.BKWCoreInduced

/-! Pull back a verified conflict-table list colouring along an injective map of actual graph objects. -/
namespace MathPapers.Combinatorics.BKWCubicPullback
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint BKWCubicGrid
variable {n m k : ℕ}

theorem extend_lists {A B : Type} (f : A ↪ B) (S : A → Finset ℕ) (need : B → ℕ)
    (room : ∀ i, need (f i) ≤ (S i).card) :
    ∃ T : B → Finset ℕ, (∀ b, need b ≤ (T b).card) ∧ ∀ i, T (f i)=S i := by
  classical
  let T (b : B) := if h : ∃ a, f a=b then S h.choose else range (need b)
  have old (a) : T (f a)=S a := by
    have h : ∃ b, f b=f a := ⟨a,rfl⟩
    simp [T,h,f.injective h.choose_spec]
  refine ⟨T,fun b => ?_,old⟩
  by_cases h : ∃ a, f a=b
  · obtain ⟨a,rfl⟩ := h
    simpa [old] using room a
  · simp [T,h]

theorem total_of_items (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (c : Item n m → ℕ) (mem : ∀ i, c i ∈ lists V E i) (sep : ∀ i j, conflict G i j → c i≠c j) :
    ∃ w, totalLegal G V E w := by
  let v := Vector.ofFn fun x => c (.inl x)
  let e := Vector.ofFn fun r => c (.inr r)
  refine ⟨(v,e),⟨fun x => ?_,fun x y h => ?_⟩,⟨fun r => ?_,fun r t h eq => ?_⟩,fun r => ⟨?_,?_⟩⟩
  · simpa only [v,BKWRegularize.row_get] using mem (.inl x)
  · simpa only [v,BKWRegularize.row_get] using sep (.inl x) (.inl y) h
  · simpa only [e,BKWRegularize.row_get] using mem (.inr r)
  · by_contra ne
    exact sep (.inr r) (.inr t) ⟨ne,h⟩ (by simpa only [e,BKWRegularize.row_get] using eq)
  · simpa only [e,v,BKWRegularize.row_get] using sep (.inr r) (.inl _) (Or.inl rfl)
  · simpa only [e,v,BKWRegularize.row_get] using sep (.inr r) (.inl _) (Or.inr rfl)

theorem table (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (slot : Item n m ↪ Fin k) (rank : Fin k → ℕ)
    (pairs : List (Fin k × Fin k)) (dg : pairs.length=∑ i, rank i) (hc : (poly pairs).coeff (target rank) ≠ 0)
    (proper : ∀ i j, conflict G i j → clash pairs (slot i) (slot j))
    (room : ∀ i, rank (slot i)+1 ≤ (lists V E i).toFinset.card) : ∃ w, totalLegal G V E w := by
  obtain ⟨T,large,old⟩ := extend_lists slot (fun i => (lists V E i).toFinset) (fun u => rank u+1) room
  obtain ⟨c,mem,sep⟩ := choose_slots rank pairs dg hc T large
  exact total_of_items G V E (fun i => c (slot i))
    (fun i => List.mem_toFinset.mp (old i ▸ mem (slot i))) (fun i j h => sep _ _ (proper i j h))

end MathPapers.Combinatorics.BKWCubicPullback
