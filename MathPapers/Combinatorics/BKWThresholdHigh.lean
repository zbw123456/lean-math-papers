import MathPapers.Combinatorics.BKWThresholdInternal

/-! Sufficient condition in terms of the graph induced by high-degree vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdHigh
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWSevenPaint
  BKWThresholdCross BKWCoreInduced BKWSectionSevenQuestions BKWNineRestriction
  BKWThresholdDrop BKWThresholdInternal
variable {n m k D : ℕ}

theorem exact_degree (G : Multi n m) (S : Nodes n) (i) :
    (star (induced G S) i).card = degree G (rows G S) (embed S i) := by
  have eq : (star (induced G S) i).map (embed (rows G S)) = incidentRows G (rows G S) (embed S i) := by
    ext e
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨member ..,(incident_equiv ..).mp (mem_filter.mp hj).2⟩
    · intro h
      obtain ⟨he,inc⟩ := mem_filter.mp h
      let j := index (rows G S) e he
      have id : embed (rows G S) j = e := embed_index ..
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mpr (by rwa [id])⟩,id⟩
  rw [degree,←eq,card_map]

theorem local_cap (G : Multi n m) {S : Nodes n} {x} (hx : x ∈ S) :
    degree G (rows G S) x ≤ maxDegree (induced G S) := by
  have h := BKWSectionSeven.degree_le_max (induced G S) (index S x hx)
  rw [exact_degree,embed_index] at h
  exact h

theorem admissible (G : Multi n m) {S : Nodes n} (half : 2*k ≤ D+1)
    (low : ∀ x ∉ S, degree G univ x ≤ k) (high : maxDegree (induced G S) + k ≤ D) :
    Admissible G D S := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have := BKWThresholdAlternating.few G x
    have := low x hx
    omega
  · intro e miss
    obtain ⟨a,b⟩ := absent G miss
    have := low _ a
    have := low _ b
    omega
  · intro e _ x y _ hx hy
    have le : degree G (cross G S) x ≤ degree G univ x :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    exact (Nat.add_le_add (le.trans (low x hx)) (local_cap G hy)).trans (by omega)

theorem split (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (pos : 1 ≤ k)
    (half : 2*k ≤ D+1) (low : ∀ x ∉ S, degree G univ x ≤ k)
    (high : maxDegree (induced G S) + k ≤ D) (bp : Bip (induced G S)) :
    mixedChoosable G (D+2) (D+1) :=
  transfer G cap (admissible G half low high) (slack _ bp (by omega))

def highSet (G : Multi n m) (k : ℕ) := univ.filter fun x => k < degree G univ x

theorem outside (G : Multi n m) (k : ℕ) (x) (hx : x ∉ highSet G k) : degree G univ x ≤ k := by
  simpa [highSet] using hx

theorem high_graph (G : Multi n m) (cap : maxDegree G ≤ D) (pos : 1 ≤ k) (half : 2*k ≤ D+1)
    (high : maxDegree (induced G (highSet G k)) + k ≤ D)
    (bp : Bip (induced G (highSet G k))) : mixedChoosable G (D+2) (D+1) :=
  split G cap pos half (outside G k) high bp

theorem bipartite (G : Multi n m) (bp : Bip G) (pos : 1 ≤ k) (half : 2*k ≤ maxDegree G + 1)
    (high : maxDegree (induced G (highSet G k)) + k ≤ maxDegree G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  obtain ⟨c,h⟩ := bp
  exact high_graph G le_rfl pos half high
    ⟨_,BKWCoreCircuits.induced_twoColor G _ (b := c) fun x _ y _ => h x (mem_univ _) y (mem_univ _)⟩

end MathPapers.Combinatorics.BKWThresholdHigh
