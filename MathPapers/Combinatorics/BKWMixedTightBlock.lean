import MathPapers.Combinatorics.BKWMixedTightChoice

namespace MathPapers.Combinatorics.BKWMixedTightBlock
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

noncomputable def points (h : Setting G b) (i : Idx G b) : Nodes n :=
  {x i,y i,z h i,w h i}

noncomputable def band (h : Setting G b) (i : Idx G b) : Nodes m :=
  insert (e h i) (insert (f h i) (bundle G (x i) (y i)))

noncomputable def pieces (h : Setting G b) (i : Idx G b) : Active n m :=
  (points h i).disjSum (band h i)

noncomputable def region (h : Setting G b) : Active n m := univ.biUnion (pieces h)

theorem mem_pieces (h : Setting G b) (i : Idx G b) (t : Item n m) :
    t ∈ pieces h i ↔ t = .inl (z h i) ∨ t = .inl (w h i) ∨ t = .inr (e h i) ∨
      t = .inr (f h i) ∨ t ∈ cluster G (x i) (y i) := by
  cases t <;> simp [pieces,points,band,cluster,or_assoc,or_left_comm,or_comm]

theorem point_in (h : Setting G b) (eq : 4*(pairs G b).card = n) (a) : Sum.inl a ∈ region h := by
  have p := show a ∈ cover h by rw [(equality h).mp eq]; exact mem_univ _
  rcases mem_union.mp p with q|q <;> rcases mem_union.mp q with t|t <;>
    obtain ⟨i,_,rfl⟩ := mem_image.mp t <;>
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [pieces,points]⟩

theorem point_unique (h : Setting G b) {i j : Idx G b} {a}
    (hi : a ∈ points h i) (hj : a ∈ points h j) : i = j := by
  obtain ⟨xi,yi,zi,wi⟩ := colors h i
  obtain ⟨xj,yj,zj,wj⟩ := colors h j
  simp only [points,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with q|q|q|q
  · exact inject_x h q
  · rw [q,yj] at xi; contradiction
  · rw [q,zj] at xi; contradiction
  · exact (disjoint_xw h i j q).elim
  · rw [q,xj] at yi; contradiction
  · exact inject_y h q
  · exact (disjoint_yz h i j q).elim
  · rw [q,wj] at yi; contradiction
  · rw [q,xj] at zi; contradiction
  · exact (disjoint_yz h j i q.symm).elim
  · exact inject_z h q
  · rw [q,wj] at zi; contradiction
  · exact (disjoint_xw h j i q.symm).elim
  · rw [q,yj] at wi; contradiction
  · rw [q,zj] at wi; contradiction
  · exact inject_w h q

theorem row_points (h : Setting G b) {i : Idx G b} {a k}
    (r : k ∈ band h i) (p : incident G a k) : a ∈ points h i := by
  simp only [band,mem_insert,mem_bundle] at r
  simp only [points,mem_insert,mem_singleton]
  rcases r with rfl|rfl|⟨a₁,a₂⟩
  · have c := first h i
    exact (endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 p).elim
      Or.inl (fun u => .inr (.inr (.inl u)))
  · have c := second h i
    exact (endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 p).elim
      (fun u => .inr (.inl u)) (fun u => .inr (.inr (.inr u)))
  exact (endpoints G (ne i) a₁ a₂ p).elim Or.inl (fun u => .inr (.inl u))

theorem piece_unique (h : Setting G b) {i j : Idx G b} {t}
    (p : t ∈ pieces h i) (q : t ∈ pieces h j) : i = j := by
  rcases t with a|k
  · exact point_unique h (inl_mem_disjSum.mp p) (inl_mem_disjSum.mp q)
  · exact point_unique h (row_points h (inr_mem_disjSum.mp p) (Or.inl rfl))
      (row_points h (inr_mem_disjSum.mp q) (Or.inl rfl))

theorem spoke_or_pair (h : Setting G b) (i : Idx G b) {k}
    (inc : incident G (x i) k ∨ incident G (y i) k) : k ∈ band h i := by
  have all {a c v t} (q : Corner G a c v t) (p : incident G c k) :
      k = t ∨ k ∈ bundle G c a := by
    have sub : insert t (bundle G c a) ⊆ BKWCut.star G c :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,q.2.2.2.2.1⟩) (filter_subset ..)
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_insert_of_not_mem (show t ∉ bundle G c a by simp [mem_bundle,far G q])]
      change (BKWCut.star G c).card ≤ mult G c a + 1
      rw [q.2.1]
      exact (star_le G c).trans h.cap)
    exact mem_insert.mp (eq.symm ▸ (show k ∈ BKWCut.star G c from mem_filter.mpr ⟨mem_univ _,p⟩))
  simp only [band,mem_insert]
  rcases inc with p|p
  · exact (all (first h i) p).elim Or.inl (fun u => .inr (.inr u))
  · have q := all (second h i) p
    rw [bundle_swap G (y i)] at q
    exact .inr q

end MathPapers.Combinatorics.BKWMixedTightBlock
