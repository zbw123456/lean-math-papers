import MathPapers.Combinatorics.JMSRingArcs

/-! Common outside neighbours can occur only on triangles or opposite corners of a square. -/
namespace MathPapers.Combinatorics.JMSRingOutside
open BKWCut BKWVertexGraph JMSRingShortest JMSRingArcs
variable {n m k : ℕ}

theorem arc_length (G : Multi n m) {v : Circ k → Fin n} (best : Shortest G v)
    {z} (ext : ∀ i, z ≠ v i) {i j} (ne : i ≠ j)
    (a : linked G z (v i)) (b : linked G z (v j)) : k+1 ≤ (j-i).val := by
  have low : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
  obtain ⟨r,len⟩ : ∃ r, (j-i).val = r+1 := ⟨(j-i).val-1,by omega⟩
  have less := (j-i).isLt
  let p : ℕ → Fin n := fun t => Nat.casesOn t z (arc v i)
  have cy : Cycle G (fun x : Circ r => p x.val) := by
    refine make G p ?_ ?_ ?_
    · intro s hs t ht eq
      change s < r+3 at hs
      change t < r+3 at ht
      cases s <;> cases t
      · rfl
      · exact (ext _ eq).elim
      · exact (ext _ eq.symm).elim
      · apply congrArg Nat.succ
        exact arc_inj v best.1.1 i (by omega) (by omega) eq
    · rintro (_|t) _
      · change linked G z (arc v i 0)
        simpa [arc] using a
      · exact arc_next G best.1 i t
    · change linked G (arc v i (r+1)) z
      rw [←len,arc_end]
      exact swap G b
  have := best.2 _ _ cy
  omega

theorem lengths {i j : Circ k} (ne : i ≠ j) : (j-i).val + (i-j).val = k+3 := by
  have low : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
  have eq : ((j-i + (i-j)).val) = 0 := by simp
  rw [Fin.val_add_eq_ite] at eq
  split at eq <;> omega

theorem common (G : Multi n m) {v : Circ k → Fin n} (best : Shortest G v)
    {z} (ext : ∀ i, z ≠ v i) {i j} (ne : i ≠ j)
    (a : linked G z (v i)) (b : linked G z (v j)) :
    k = 0 ∨ (k = 1 ∧ (j-i).val = 2) := by
  have := arc_length G best ext ne a b
  have := arc_length G best ext ne.symm b a
  have := lengths ne
  omega

end MathPapers.Combinatorics.JMSRingOutside
