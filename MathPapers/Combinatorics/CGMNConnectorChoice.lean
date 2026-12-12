import MathPapers.Combinatorics.CGMNAssignedConnectors

/-! Independent choice on each connector: its designated end has zero
loss and its other end loses at most one short internal list. -/
namespace MathPapers.Combinatorics.CGMNConnectorChoice
open Finset BKWCut CGMNReplacement
variable {b m t : ℕ}

theorem per_edge (G : Multi b m) (s : Numbering G t) (risk : Port b t → ℕ → ℕ) (P : Fin m → Finset ℕ)
    (j : Fin b → Fin t) (distinct : Function.Injective (fun x => portEdge G s (x,j x)))
    (choice : ∀ p : Port b t,∃ c∈P (portEdge G s p),risk p c=0 ∧ risk (mate G s p) c≤1) (e : Fin m) :
    ∃ c∈P e,risk (firstPort G s e) c≤1 ∧ risk (secondPort G s e) c≤1 ∧
      ((firstPort G s e).2=j (G.first.get e) → risk (firstPort G s e) c=0) ∧
      ((secondPort G s e).2=j (G.second.get e) → risk (secondPort G s e) c=0) := by
  by_cases right : (secondPort G s e).2=j (G.second.get e)
  · obtain ⟨c,mem,z,one⟩ := choice (secondPort G s e)
    rw [port_second] at mem
    rw [mate_second] at one
    exact ⟨c,mem,one,by omega,fun left => ((CGMNAssignedConnectors.distinct_ends G s j distinct e) ⟨left,right⟩).elim,fun _ => z⟩
  · obtain ⟨c,mem,z,one⟩ := choice (firstPort G s e)
    rw [port_first] at mem
    rw [mate_first] at one
    exact ⟨c,mem,by omega,one,fun _ => z,fun h => (right h).elim⟩

theorem one_zero (f : Fin t → ℕ) (j : Fin t) (z : f j=0) (one : ∀ i,f i≤1) :
    (∑ i,f i)<t := by
  have erase := sum_erase_add univ f (mem_univ j)
  have lower := sum_le_sum (s:=univ.erase j) (fun i _ => one i)
  simp only [sum_const,smul_eq_mul,Nat.mul_one,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at lower
  have := j.isLt
  omega

theorem all_ports (G : Multi b m) (s : Numbering G t) (ht : 2≤t) (risk : Port b t → ℕ → ℕ) (P : Fin m → Finset ℕ)
    (choice : ∀ p : Port b t,∃ c∈P (portEdge G s p),risk p c=0 ∧ risk (mate G s p) c≤1) :
    ∃ c : Fin m → ℕ,(∀ e,c e∈P e) ∧ ∀ x,(∑ i : Fin t,risk (x,i) (c (portEdge G s (x,i))))<t := by
  classical
  obtain ⟨j,inj⟩ := CGMNAssignedConnectors.select_ports G s ht
  choose c mem first second fsel ssel using per_edge G s risk P j inj choice
  refine ⟨c,mem,fun x => one_zero _ (j x) ?_ ?_⟩
  · let e := portEdge G s (x,j x)
    rcases port_cases G s (x,j x) with h|h
    · change (x,j x)=firstPort G s e at h
      change risk (x,j x) (c e)=0
      rw [h]; apply fsel
      exact (congrArg Prod.snd h).symm.trans (congrArg j (congrArg Prod.fst h))
    · change (x,j x)=secondPort G s e at h
      change risk (x,j x) (c e)=0
      rw [h]; apply ssel
      exact (congrArg Prod.snd h).symm.trans (congrArg j (congrArg Prod.fst h))
  · intro i
    let e := portEdge G s (x,i)
    change risk (x,i) (c e)≤1
    rcases port_cases G s (x,i) with h|h
    · change (x,i)=firstPort G s e at h; rw [h]; exact first e
    · change (x,i)=secondPort G s e at h; rw [h]; exact second e

end MathPapers.Combinatorics.CGMNConnectorChoice
