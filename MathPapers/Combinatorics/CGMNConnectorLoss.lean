import MathPapers.Combinatorics.CGMNDensityColoring
import MathPapers.Combinatorics.CGMNPartialShortBlocks

/-! Count precisely which internal edge lists lose their only extra
colour when the connector at a terminal is precoloured. -/
namespace MathPapers.Combinatorics.CGMNConnectorLoss
open Finset CGMNShortDensity CGMNColumnSelection CompleteTotalLists
variable {a t : ℕ}

def hits (N : Fin a → Fin t → Finset ℕ) (j : Fin t) (c : ℕ) : Finset (Fin a) :=
  univ.filter (fun i => (N i j).card=t+1 ∧ c∈N i j)

theorem short_iff (N : Fin a → Fin t → Finset ℕ) (c : Fin t → ℕ)
    (floor : ∀ i j,t+1≤(N i j).card) (i : Fin a) (j : Fin t) :
    j∉long (fun i j => (N i j).erase (c j)) i ↔ i∈hits N j (c j) := by
  simp only [long,hits,mem_filter,mem_univ,true_and,not_le]
  by_cases h : c j ∈ N i j
  · simp only [card_erase_of_mem h,h,and_true]; have := floor i j; omega
  · simp only [erase_eq_of_not_mem h,h,and_false,iff_false,not_lt]; exact floor i j

theorem loss_count (N : Fin a → Fin t → Finset ℕ) (c : Fin t → ℕ)
    (floor : ∀ i j,t+1≤(N i j).card) :
    shortCount (long (fun i j => (N i j).erase (c j)))=∑ j,(hits N j (c j)).card := by
  let G := long (fun i j => (N i j).erase (c j))
  have row (i : Fin a) : missing G i=∑ j : Fin t,if i∈hits N j (c j) then 1 else 0 := by
    have eq : univ \ G i=univ.filter (fun j => i∈hits N j (c j)) := by ext j; simp [G,short_iff N c floor]
    simp only [missing,eq,card_filter]
  unfold shortCount
  calc (∑ i,missing G i) = ∑ i : Fin a,∑ j : Fin t,if i∈hits N j (c j) then 1 else 0 := sum_congr rfl (fun i _ => row i)
       _ = ∑ j : Fin t,∑ i : Fin a,if i∈hits N j (c j) then 1 else 0 := sum_comm
       _ = _ := by simp

theorem residual_block (ht : 3≤t) (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin (t-1) → Fin t → Finset ℕ) (c prev : Fin t → ℕ) (hl : ∀ i,t+2≤(L i).card)
    (hm : ∀ j,t+2≤(M j).card) (hn : ∀ i j,t+1≤(N i j).card)
    (shape : CGMNDensityBoundary.hasProfile (long (fun i j => (N i j).erase (c j)))) :
    ∃ w : Coloring L M N,(∀ j,w.b j ≠ c j ∧ w.b j ≠ prev j) ∧ ∀ i j,w.e i j ≠ c j := by
  let V := fun j => ((M j).erase (c j)).erase (prev j)
  let E := fun i j => (N i j).erase (c j)
  have room (j) : t≤(V j).card := by
    have := pred_card_le_card_erase (s:=M j) (a:=c j)
    have := pred_card_le_card_erase (s:=(M j).erase (c j)) (a:=prev j)
    have := hm j
    dsimp [V]; omega
  have edges (i j) : t≤(E i j).card := by
    have := pred_card_le_card_erase (s:=N i j) (a:=c j)
    have := hn i j
    dsimp [E]; omega
  obtain ⟨w⟩ := CGMNDensityColoring.matrix (by omega : t-1<t) L V E hl room edges shape
  have vv (j) := mem_erase.mp (w.bm j)
  have ee (i j) := mem_erase.mp (w.em i j)
  exact ⟨{w with bm := fun j => (mem_erase.mp (vv j).2).2,em := fun i j => (ee i j).2},
    fun j => ⟨(mem_erase.mp (vv j).2).1,(vv j).1⟩,fun i j => (ee i j).1⟩

theorem block (ht : 3≤t) (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin (t-1) → Fin t → Finset ℕ) (c prev : Fin t → ℕ) (hl : ∀ i,t+2≤(L i).card)
    (hm : ∀ j,t+2≤(M j).card) (hn : ∀ i j,t+1≤(N i j).card)
    (budget : (∑ j,(hits N j (c j)).card)<t) :
    ∃ w : Coloring L M N,(∀ j,w.b j ≠ c j ∧ w.b j ≠ prev j) ∧ ∀ i j,w.e i j ≠ c j := by
  apply residual_block ht L M N c prev hl hm hn
  exact ⟨_,CGMNDensityProfile.total_checks _ (by omega) ((loss_count N c hn).trans_lt budget)⟩

end MathPapers.Combinatorics.CGMNConnectorLoss
