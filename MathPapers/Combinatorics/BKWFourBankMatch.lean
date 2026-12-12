import MathPapers.Combinatorics.BKWThreeBank
import MathPapers.Combinatorics.BKWTenFourOne

namespace MathPapers.Combinatorics.BKWFourBankMatch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWGreedyEdges BKWBipartitePart
variable {ι : Type} {C : Type} [DecidableEq C]

def independent (G : Multi n m) (row : ι → Fin m) :=
  ∀ i j x, incident G x (row i) → incident G x (row j) → i=j

theorem force (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (E : Input m C) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (row : ι → Fin m) (ind : independent G row) (c : ι → C) (hc : ∀ i, c i∈E.get (row i)) :
    ∃ w, coloring G E w ∧ ∀ i, w.get (row i)=c i := by
  classical
  let F := Vector.ofFn fun e => decide (¬∃ i, row i=e)
  let v : Vector (Option C) m := Vector.ofFn fun e =>
    if h : ∃ i, row i=e then some (c h.choose) else none
  let t := Vector.ofFn s
  have sep : separated G F t := by
    intro e _
    simpa [t,BKWRegularize.row_get] using bp (G.first.get e) (mem_univ _) (G.second.get e)
      (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  have off (e) : F.get e=false ↔ ∃ i, row i=e := by simp [F,BKWRegularize.row_get]
  have atRow (i) : v.get (row i)=some (c i) := by
    have h : ∃ j, row j=row i := ⟨i,rfl⟩
    have eq := ind h.choose i (G.first.get (row i)) (by rw [h.choose_spec]; exact .inl rfl) (.inl rfl)
    simp only [v,BKWRegularize.row_get,dif_pos h,eq]
  have blank (e) (h : F.get e=true) : v.get e=none := by
    have no : ¬∃ i, row i=e := fun a => by have := (off e).mpr a; simp_all
    simp [v,BKWRegularize.row_get,no]
  have old (e) (a) (h : v.get e=some a) : ∃ i, row i=e ∧ c i=a := by
    have h' : F.get e=false := by
      cases eq : F.get e
      · rfl
      · rw [blank e eq] at h; contradiction
    obtain ⟨i,rfl⟩ := (off e).mp h'
    exact ⟨i,rfl,Option.some.inj ((atRow i).symm.trans h)⟩
  have ok : ready G F E (List.finRange m) v := by
    refine ⟨⟨?_,?_⟩,blank,?_⟩
    · intro e a h
      obtain ⟨i,rfl,rfl⟩ := old e a h
      exact hc i
    · intro e f a adj ha hb
      obtain ⟨i,rfl,_⟩ := old e a ha
      obtain ⟨j,rfl,_⟩ := old f a hb
      apply congrArg row
      rcases adj with h|h
      · exact ind i j _ (.inl rfl) h
      · exact ind i j _ (.inr rfl) h
    · intro e _ h
      obtain ⟨i,rfl⟩ := (off e).mp h
      exact ⟨c i,atRow i⟩
  have one (x) : (part G F false x).card≤1 := by
    apply card_le_one.mpr
    intro e he' f hf
    obtain ⟨a,p⟩ := mem_filter.mp he'
    obtain ⟨b,q⟩ := mem_filter.mp hf
    obtain ⟨i,rfl⟩ := (off e).mp p
    obtain ⟨j,rfl⟩ := (off f).mp q
    exact congrArg row (ind i j x (mem_filter.mp a).2 (mem_filter.mp b).2)
  have room (e) : localBound G F e≤(E.get e).toFinset.card := by
    apply le_trans _ (he e)
    have := one (G.first.get e)
    have := one (G.second.get e)
    unfold localBound endpointMax
    omega
  obtain ⟨w,_,mem,pr⟩ := BKWTheoremThree.theorem_3 (bipartite G F t) (reduced G F E v).value
    (remaining_demand G F t E v ok room)
  refine ⟨w,transfer G F t sep E v ok.1 w mem pr,fun i => ?_⟩
  have a := ((reduced_mem ..).mp (mem (row i))).2
  have h : F.get (row i)=false := (off _).mpr ⟨i,rfl⟩
  simpa [h,atRow,eq_comm] using a

end MathPapers.Combinatorics.BKWFourBankMatch
