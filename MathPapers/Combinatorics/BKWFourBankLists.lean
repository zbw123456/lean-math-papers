import MathPapers.Combinatorics.BKWFourBankHall

namespace MathPapers.Combinatorics.BKWFourBankLists
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankHall

def budget (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) :=
  (∀ x∈shoreSet s false, (star G x).card+2≤(V.get x).toFinset.card) ∧
  ∀ y∈shoreSet s true, maxDegree G+2≤(V.get y).toFinset.card

def tight (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) :=
  (hard G s).filter fun y => (V.get y).toFinset.card≤(star G y).card+2

theorem saturated (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : budget G s V) (y) (hy : y∈tight G s V) :
    (star G y).card=maxDegree G ∧ (V.get y).toFinset.card=maxDegree G+2 := by
  obtain ⟨h,a⟩ := mem_filter.mp hy
  have := hv.2 y (mem_filter.mp h).1
  have := degree_le_max G y
  omega

theorem cap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (hv : budget G s V) :
    (tight G s V).card≤4 :=
  BKWFourBankVolume.exact_degree G s bp width _ (filter_subset _ _) (fun y hy => (saturated G s V hv y hy).1)

theorem base (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : budget G s V) (x) : (star G x).card+2≤(V.get x).toFinset.card := by
  cases h : s x with
  | false => exact hv.1 x (mem_filter.mpr ⟨mem_univ _,h⟩)
  | true => exact (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv.2 x (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem greedy (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : budget G s V) (w : Vector ℕ m) (y) (hy : y∈shoreSet s true) (easy : y∉hard G s) :
    (nbr G univ y).card<((residual G V w).get y).toFinset.card := by
  have low : ¬maxDegree G+2≤(star G y).card+(nbr G univ y).card :=
    fun h => easy (mem_filter.mpr ⟨hy,h⟩)
  have := (hv.2 y hy).trans (residual_count G V w y)
  omega

theorem slack (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (w : Vector ℕ m) (y) (hy : y∈hard G s) (out : y∉tight G s V) :
    3≤((residual G V w).get y).toFinset.card := by
  have room : ¬(V.get y).toFinset.card≤(star G y).card+2 :=
    fun h => out (mem_filter.mpr ⟨hy,h⟩)
  have := residual_count G V w y
  omega

theorem separated (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (w) (hw : coloring G E w)
    (promote : ∀ y∈tight G s V, 3≤((residual G V w).get y).toFinset.card) :
    ∃ z, totalLegal G V E z := by
  have left (x) (_ : x∈shoreSet s false) : 2≤((residual G V w).get x).toFinset.card := by
    have := (base G s V hv x).trans (residual_count G V w x)
    omega
  suffices ∃ v, vertexLegal G (residual G V w) v by
    obtain ⟨v,hv'⟩ := this
    exact ⟨(v,w),extend_edges G V E v w hw hv'⟩
  by_cases few : (hard G s).card<6
  · have host : shoreChoosable (shoreSet s false).card (hard G s).card 2 3 := by
      rw [width]
      exact ACKFourPairThreshold.positive few
    exact BKWHardShore.vertices G s bp (hard G s) _ host left
      (fun y hy => if h : y∈tight G s V then promote y h else slack G s V w y hy h) (greedy G s V hv w)
  obtain ⟨d,num,rows⟩ := BKWFourBankVolume.six G s bp width (le_of_not_gt few)
  have host : shoreChoosable (shoreSet s false).card (hard G s).card 2 4 := by
    rw [width,num]
    exact small_sharp (by decide) (by decide)
  refine BKWHardShore.vertices G s bp (hard G s) _ host left ?_ (greedy G s V hv w)
  intro y hy
  have := (hv.2 y (mem_filter.mp hy).1).trans (residual_count G V w y)
  have := rows y hy
  omega

end MathPapers.Combinatorics.BKWFourBankLists
