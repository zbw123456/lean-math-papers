import MathPapers.Combinatorics.JMSRingShortest

/-! A chord or a common external neighbour closes a shorter arc. -/
namespace MathPapers.Combinatorics.JMSRingArcs
open Finset BKWCut BKWVertexGraph JMSRingShortest
variable {n m k : ℕ}

def arc (v : Circ k → Fin n) (i : Circ k) (t : ℕ) := v (i + t)

theorem index_cast (i : Circ k) : (i.val : Circ k) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem arc_inj (v : Circ k → Fin n) (inj : Function.Injective v) (i : Circ k)
    {a b : ℕ} (ha : a < k+3) (hb : b < k+3) (eq : arc v i a = arc v i b) : a = b := by
  have ab : (a : Circ k) = b := add_left_cancel (inj eq)
  have va : ((a : Circ k) : ℕ) = a := Nat.mod_eq_of_lt ha
  have vb : ((b : Circ k) : ℕ) = b := Nat.mod_eq_of_lt hb
  exact va.symm.trans ((congrArg Fin.val ab).trans vb)

theorem arc_next (G : Multi n m) {v : Circ k → Fin n} (cy : Cycle G v) (i : Circ k) (t : ℕ) :
    linked G (arc v i t) (arc v i (t+1)) := by
  simpa [arc,add_assoc] using cy.2 (i+t)

theorem arc_end (v : Circ k → Fin n) (i j : Circ k) :
    arc v i (j-i).val = v j := by simp only [arc,index_cast,add_sub_cancel]

theorem chord (G : Multi n m) {v : Circ k → Fin n} (best : Shortest G v)
    {i j} (link : linked G (v i) (v j)) : j = i+1 ∨ i = j+1 := by
  have ne : j ≠ i := by rintro rfl; exact BKWVertexGraph.no_self G _ link
  have low : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h))
  by_cases one : (j-i).val = 1
  · have eq : j-i = 1 := Fin.ext one
    exact Or.inl (by rw [←eq,add_sub_cancel])
  obtain ⟨r,len⟩ : ∃ r, (j-i).val = r+2 := ⟨(j-i).val-2,by omega⟩
  have less := (j-i).isLt
  have cy : Cycle G (fun x : Circ r => arc v i x.val) := by
    refine make G _ (fun a ha b hb => ?_) (fun t _ => arc_next G best.1 i t) ?_
    · change a < r+3 at ha
      change b < r+3 at hb
      exact arc_inj _ best.1.1 i (by omega) (by omega)
    · rw [←len,arc_end]
      simpa [arc] using BKWVertexGraph.swap G link
  have := best.2 _ _ cy
  have endVal : (j-i).val = k+2 := by omega
  have zero : j-i + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add_one]
    rw [if_pos (show j-i=Fin.last (k+2) from Fin.ext endVal)]
    rfl
  exact Or.inr (by rw [←add_sub_cancel i j,add_assoc,zero,add_zero])

end MathPapers.Combinatorics.JMSRingArcs
