import MathPapers.Combinatorics.BKWSparseTailWitness

namespace MathPapers.Combinatorics.BKWSparseTailCharges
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
open BKWSparseTailWitness

def weight (k : ℕ) := k^2 + 3*k

def inc (x : Fin n) (b : Fin n → ℕ) (u : Fin n) := if u=x then b u+1 else b u

theorem add_one (X : Nodes n) (x) (hx : x∈X) (b : Fin n → ℕ) :
    (∑ u ∈ X, inc x b u)=(∑ u ∈ X, b u)+1 ∧
    (∑ u ∈ X, weight (inc x b u))=(∑ u ∈ X, weight (b u))+2*(b x+2) := by
  have step (f : ℕ → ℕ) : (∑ u ∈ X.erase x, f (inc x b u))=(∑ u ∈ X.erase x, f (b u)) := by
    refine sum_congr rfl fun u hu => ?_
    simp [inc,(mem_erase.mp hu).1]
  constructor
  · rw [←add_sum_erase X _ hx,←add_sum_erase X b hx,show (∑ u ∈ X.erase x, inc x b u)=_ from step id]
    simp [inc]; omega
  · rw [←add_sum_erase X _ hx,←add_sum_erase X (fun u => weight (b u)) hx,step weight]
    simp [inc,weight]
    ring

theorem seed (G : Multi n m) (X : Nodes n) (y) (law : trapped G X {y})
    (touch : nbr G univ y⊆X) :
    ∃ b : Fin n → ℕ, (∀ u∈X, b u≤(nbr G {y} u).card) ∧ (∑ u ∈ X, b u)=2 ∧
      (∑ u ∈ X, weight (b u)) ≤ 2*(star G y).card+4 := by
  have two := plural G X y law
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(nbr G univ y).card)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<((nbr G univ y).erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne,mem⟩ := mem_erase.mp hz
  let f : Fin n → ℕ := fun _ => 0
  obtain ⟨a,b⟩ := add_one X x (touch hx) f
  obtain ⟨c,d⟩ := add_one X z (touch mem) (inc x f)
  have size := neighbor_degree G univ y
  refine ⟨inc z (inc x f),?_,by rw [c,a]; simp [f],?_⟩
  · intro u _
    have seen (v) (hv : v∈nbr G univ y) : 1≤(nbr G {y} v).card := card_pos.mpr
      ⟨y,mem_filter.mpr ⟨mem_singleton_self _,BKWSparseTailWitness.swap G y v (mem_filter.mp hv).2⟩⟩
    by_cases uz : u=z
    · subst u; simpa [f,inc,ne] using seen z mem
    by_cases ux : u=x
    · subst u; simpa [f,inc,ne.symm] using seen x hx
    simp [f,inc,ux,uz]
  rw [d,b]
  simp [weight,inc,f,ne]
  omega

theorem tally (G : Multi n m) (X T : Nodes n) (h : trapped G X T)
    (touch : ∀ y∈T, nbr G univ y⊆X) (non : T.Nonempty) :
    ∃ b : Fin n → ℕ, (∀ u∈X, b u≤(nbr G T u).card) ∧ (∑ u ∈ X, b u)=T.card+1 ∧
      (∑ u ∈ X, weight (b u)) ≤ 2*(∑ y ∈ T, (star G y).card)+4 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨y,hy,x,hx,link,low⟩ := h T (Subset.refl _) non
    by_cases empty : T.erase y=∅
    · have eq : T={y} := by rw [←insert_erase hy,empty]; rfl
      subst T
      simpa only [card_singleton,sum_singleton] using seed G X y h (touch y hy)
    obtain ⟨b,cap,eq,cost⟩ := ih (T.erase y) (erase_ssubset hy)
      (fun S hs => h S (hs.trans (erase_subset _ _))) (fun v hv => touch v (mem_of_mem_erase hv))
      (nonempty_iff_ne_empty.mpr empty)
    have eqx : (nbr G (T.erase y) x).card+1=(nbr G T x).card := by
      have e : nbr G (T.erase y) x=(nbr G T x).erase y := by
        ext t; simp [nbr,and_assoc]
      rw [e,card_erase_add_one (show y∈nbr G T x from mem_filter.mpr ⟨hy,link⟩)]
    have space := cap x hx
    have := distinct_bound G T x
    obtain ⟨one,two⟩ := add_one X x hx b
    refine ⟨inc x b,?_,one.trans (by rw [eq,card_erase_add_one hy]),?_⟩
    · intro u hu
      by_cases ux : u=x
      · subst u; simp [inc]; omega
      simp only [inc,if_neg ux]
      exact (cap u hu).trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    rw [two,←add_sum_erase T (fun y => (star G y).card) hy]
    omega

theorem quadratic (G : Multi n m) (X T : Nodes n) (h : trapped G X T) (size : X.card=4)
    (touch : ∀ y∈T, nbr G univ y⊆X) :
    T.card^2+14*T.card≤8*(∑ y ∈ T, (star G y).card)+3 := by
  by_cases empty : T=∅
  · simp [empty]
  obtain ⟨b,_,total,cost⟩ := tally G X T h touch (nonempty_iff_ne_empty.mpr empty)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℕ)) b
  simp [size,total] at cs
  rw [show (T.card+1)^2=T.card^2+2*T.card+1 by ring] at cs
  simp only [weight,sum_add_distrib,←mul_sum,total] at cost
  omega

end MathPapers.Combinatorics.BKWSparseTailCharges
