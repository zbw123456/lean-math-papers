import MathPapers.Combinatorics.BKWWidthPacking

/-! A common colour pays for two rows and decreases the deficit by one. -/
namespace MathPapers.Combinatorics.BKWWidthDeficit
open Finset HMTPartitionLayers ACKTransversals BKWWidthPacking
variable {a b k p : ℕ}

theorem reduce (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (hl : ∀ i, p≤(L i).card) (hr : ∀ j, a-(k+1)≤(R j).card)
    (i j : Fin a) (ne : i≠j) (z : ℕ) (hi : z∈L i) (hj : z∈L j)
    (prev : shoreChoosable (a-2) b p (a-2-k)) : hits L R := by
  let S := (univ.erase i).erase j
  have count : S.card=a-2 := by
    unfold S
    rw [card_erase_of_mem (by simp [Ne.symm ne] : j∈univ.erase i),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
    omega
  let f := S.equivFin.trans (finCongr count)
  have size (u) : a-2-k≤((R u).erase z).card := by
    have := pred_card_le_card_erase (s:=R u) (a:=z)
    have := hr u
    omega
  obtain ⟨A,hitsS,avoid⟩ := prev (fun t => L (f.symm t).val) (fun u => (R u).erase z)
    (fun _ => hl _) size
  refine ⟨insert z A,fun t => ?_,fun u => ?_⟩
  · by_cases eq : t=i
    · exact ⟨z,eq.symm ▸ hi,mem_insert_self ..⟩
    by_cases same : t=j
    · exact ⟨z,same.symm ▸ hj,mem_insert_self ..⟩
    let x : ↥S := ⟨t,by simp [S,eq,same]⟩
    obtain ⟨w,hw,hA⟩ := hitsS (f x)
    exact ⟨w,by simpa [x] using hw,mem_insert_of_mem hA⟩
  · obtain ⟨w,hw,out⟩ := avoid u
    exact ⟨w,(mem_erase.mp hw).2,by simp [out,(mem_erase.mp hw).1]⟩

theorem sufficient (hp : 0<p) (room : 2*k≤a) (few : b<p^(a-2*k)) :
    shoreChoosable a b p (a-k) := by
  induction k generalizing a with
  | zero => simpa using small_sharp hp (by simpa using few : b<p^a)
  | succ k ih =>
    intro L R hl hr
    by_cases dis : ∀ i j, i≠j → Disjoint (L i) (L j)
    · apply packed (k:=k+1) L R hp hl (fun j => by have := hr j; omega) dis
      calc
        _ < p^(a-2*(k+1))*p^(k+1) := Nat.mul_lt_mul_of_pos_right few (pow_pos hp _)
        _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right hp (by omega)
    · push_neg at dis
      obtain ⟨i,j,ne,both⟩ := dis
      obtain ⟨z,hi,hj⟩ := not_disjoint_iff.mp both
      exact reduce L R hl hr i j ne z hi hj (ih (by omega)
        (by rwa [show a-2-2*k=a-2*(k+1) by omega]))

end MathPapers.Combinatorics.BKWWidthDeficit
