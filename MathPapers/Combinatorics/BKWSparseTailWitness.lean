import MathPapers.Combinatorics.BKWDetachLeaf

namespace MathPapers.Combinatorics.BKWSparseTailWitness
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenBlock BKWBipartitePart
open BKWNineRestriction BKWCoreTransfer BKWCoreInduced BKWRectangleSubgraphs
open BKWSevenChoice BKWCrownEdgeRows BKWCrownEdgeFill
open BKWThreeBankVolume
open BKWDetachPoints
open BKWDetachEdges
open BKWDetachSelect
open BKWFourDisjointProfile BKWFourTwoOverlap
open BKWDetachProfile BKWFourBankLists BKWFourDisjointShared
open BKWDetach
open BKWFourBankGap BKWFourDisjointCases

def tailSet (G : Multi n m) (s : Fin n → Bool) :=
  (shoreSet s true \ hard G s).filter fun y => 0<(star G y).card

def trapped (G : Multi n m) (X T : Nodes n) :=
  ∀ A⊆T, A.Nonempty → ∃ y∈A, ∃ x∈X, linked G x y ∧
    degree G (strip G A) x < (star G y).card

theorem stuck (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    trapped G (shoreSet s false) (tailSet G s) := by
  intro A hA nonempty
  have side (y) (hy : y∈A) := (mem_sdiff.mp (mem_filter.mp (hA hy)).1).1
  have dis : Disjoint A (hard G s) := disjoint_left.mpr
    (fun _ hy => (mem_sdiff.mp (mem_filter.mp (hA hy)).1).2)
  have lines : (strip G A).Nonempty := by
    obtain ⟨y,hy⟩ := nonempty
    obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp (hA hy)).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,by rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [hy]⟩⟩
  have no : ¬BKWDetach.balanced G A :=
    fun bal => bad (BKWDetach.local_lists G s bp V E hv he width num A side dis lines bal)
  unfold BKWDetach.balanced at no
  push_neg at no
  obtain ⟨y,hy,e,ie,x,ix,ne,lt⟩ := no
  have link : linked G x y := ⟨e,BKWFourBankHall.ends G x y e ne ix ie⟩
  have sep := bp x (mem_univ _) y (mem_univ _) link
  have sx : s x=false := by
    cases p : s x
    · rfl
    · exact (sep (p.trans (mem_filter.mp (side y hy)).2.symm)).elim
  exact ⟨y,hy,x,mem_filter.mpr ⟨mem_univ _,sx⟩,link,lt⟩

theorem distinct_bound (G : Multi n m) (T : Nodes n) (x) :
    (nbr G T x).card≤degree G (strip G T) x := by
  let other := fun e => if G.first.get e=x then G.second.get e else G.first.get e
  apply (Finset.card_le_card (t:=(incidentRows G (strip G T) x).image other) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨mem,e,h|h⟩ := mem_filter.mp hy
  · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr (h.2.symm ▸ mem)⟩,
      Or.inl h.1.symm⟩,by simp [other,h.1,h.2]⟩
  · have ne := G.distinct e
    rw [h.2] at ne
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl (h.1.symm ▸ mem)⟩,
      Or.inr h.2.symm⟩,by simpa only [other,if_neg ne] using h.1⟩

theorem plural (G : Multi n m) (X : Nodes n) (y) (law : trapped G X {y}) :
    2≤(nbr G univ y).card := by
  obtain ⟨z,hz,x,_,link,low⟩ := law {y} (Subset.refl _) (singleton_nonempty _)
  have zy := mem_singleton.mp hz
  subst z
  have nmem : x∈nbr G univ y := by
    obtain ⟨i,p⟩ := link
    exact mem_filter.mpr ⟨mem_univ _,i,p.symm⟩
  have many : 2≤(nbr G univ y).card := by
    by_contra! h
    have le : star G y⊆incidentRows G (strip G {y}) x := by
      intro e he'
      have inc := (mem_filter.mp he').2
      have odd := BKWSevenAlternator.ends G inc
      have m : opposite G y e∈nbr G univ y := mem_filter.mpr
        ⟨mem_univ _,e,odd.imp (fun a => ⟨a.1.symm,a.2.symm⟩) (fun a => ⟨a.2.symm,a.1.symm⟩)⟩
      have eq := card_le_one_iff.mp (show (nbr G univ y).card≤1 by omega) m nmem
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,eq ▸ (BKWSevenAlternator.reverse_end G inc).1⟩
      rcases inc with rfl|rfl <;> simp
    exact not_le_of_gt low (card_le_card le)
  exact many

theorem swap (G : Multi n m) (u v) (h : linked G u v) : linked G v u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

end MathPapers.Combinatorics.BKWSparseTailWitness
