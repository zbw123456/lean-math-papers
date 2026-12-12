import MathPapers.Combinatorics.BKWMixedRestChoice

namespace MathPapers.Combinatorics.BKWMixedRestSync
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestSet BKWMixedRestChoice

theorem sync (h : Setting G b) (light : Light h) (P : Item n m → Finset ℕ) (room : BKWMixedTightRoom.Room h P)
    (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    ∃ r s p q : Idx G b → ℕ, ∃ a : Idx G b → Item n m → ℕ, ∃ C : Fin n → ℕ,
      Ready h P r C ∧
      (∀ i, Good h P i (r i) (s i) (p i) (q i) (a i)) ∧
      (∀ i j, linked G (w h i) (z h j) → s i ≠ r j) ∧
      ∀ i u, u ∈ rest h → linked G (w h i) u → s i ≠ C u := by
  have localPair (i : Idx G b) := BKWMixedTightChoice.pair (P (.inl (x i))) (P (.inl (y i)))
    (P (.inl (z h i))) (P (.inr (e h i))) (P (.inr (f h i)))
    (room i).1 (room i).2.1 (room i).2.2.1 (room i).2.2.2.2.1 (room i).2.2.2.2.2.1
  choose r hr p hp pr ok using localPair
  obtain ⟨C,okC⟩ := BKWMixedRestChoice.choose h light P more r
  choose s hs adj out using fun i => BKWMixedRestChoice.reserve h i _ (room i).2.2.2.1 r C
  choose q hq qs wide using fun i => ok i (s i)
  have pick (i : Idx G b) := BKWMixedTightChoice.clique (cluster G (x i) (y i)) P
    (x := .inl (x i)) (y := .inl (y i))
    (by rw [cluster_card G (ne i),(mem i).2.2]) (by simp [cluster]) (by simp [cluster])
    (by simpa using ne i) (room i).2.2.2.2.2.2 (room i).1 (room i).2.1
    (r i) (s i) (p i) (q i) (wide i)
  choose a ha using pick
  exact ⟨r,s,p,q,a,C,okC,fun i => ⟨hr i,hs i,hp i,hq i,pr i,qs i,ha i⟩,adj,out⟩

theorem touch_rest (h : Setting G b) {i : Idx G b} {u t}
    (hu : u ∈ rest h) (ht : t ∈ pieces h i) (rel : conflict G t (.inl u)) :
    t = .inl (z h i) ∨ t = .inl (w h i) := by
  have out := ((BKWMixedRestSet.member h).mp hu).2
  rcases t with a|k
  · have p : a ∈ points h i := inl_mem_disjSum.mp ht
    simp only [points,mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|p
    · have q := saturated G h.cap (first h i) rel
      exact (out (in_cover h i (by rcases q with rfl|rfl <;> simp [points]))).elim
    · have q := saturated G h.cap (second h i) rel
      exact (out (in_cover h i (by rcases q with rfl|rfl <;> simp [points]))).elim
    exact p.imp (congrArg Sum.inl) (congrArg Sum.inl)
  exact (out (in_cover h i (row_points h (inr_mem_disjSum.mp ht) rel))).elim

end MathPapers.Combinatorics.BKWMixedRestSync
