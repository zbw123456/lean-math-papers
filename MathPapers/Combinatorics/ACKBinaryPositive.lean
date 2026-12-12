import MathPapers.Combinatorics.ACKBinarySplit

/-! For a+3 binary lists, fewer than 3 * 2^a opposite lists
of size a+2 always permit a separation. -/
namespace MathPapers.Combinatorics.ACKBinaryPositive
open Finset ACKTransversals HMTPartitionLayers ACKBinarySplit
variable {a b : ℕ}

theorem joined (L : Fin (a+3) → Finset ℕ) (R : Fin b → Finset ℕ)
    (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, a+2≤(R j).card)
    (bad : ¬hits L R) (i j : Fin (a+3)) (ij : i≠j) (z : ℕ) (hi : z∈L i) (hj : z∈L j) :
    3*2^a≤b := by
  let S := (univ.erase i).erase j
  have count : S.card=a+1 := by
    unfold S
    rw [card_erase_of_mem (by simp [Ne.symm ij] : j∈univ.erase i),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
    omega
  let e := S.equivFin.trans (finCongr count)
  let U (t : Fin (a+1)) := L (e.symm t).val
  have hu (t) : 2≤(U t).card := hl _
  have force (A : Finset ℕ) (one : ∃ v∈L i, v∈A) (two : ∃ v∈L j, v∈A)
      (rest : ∀ t, ∃ v∈U t, v∈A) : ∃ l, R l⊆A := by
    by_contra! no
    apply bad
    refine ⟨A,fun t => ?_,fun l => not_subset.mp (no l)⟩
    by_cases h : t=i
    · exact h.symm ▸ one
    by_cases k : t=j
    · exact k.symm ▸ two
    let x : ↥S := ⟨t,by simp [S,h,k]⟩
    simpa [U,x] using rest (e x)
  obtain ⟨c,fresh,dis⟩ := forced U R z hu hr (fun f mem =>
    force (insert z (chosen f)) ⟨z,hi,mem_insert_self ..⟩ ⟨z,hj,mem_insert_self ..⟩
      (fun t => ⟨f t,mem t,mem_insert_of_mem (mem_image.mpr ⟨t,mem_univ _,rfl⟩)⟩))
  have alt (t) : ((L t).erase z).Nonempty := by
    apply card_pos.mp
    have := pred_card_le_card_erase (s:=L t) (a:=z)
    have := hl t
    omega
  obtain ⟨x,hx⟩ := alt i
  obtain ⟨y,hy⟩ := alt j
  obtain ⟨xz,xi⟩ := mem_erase.mp hx
  obtain ⟨yz,yj⟩ := mem_erase.mp hy
  have d := other U R x y z hu hr dis (fun A _ all =>
    force (insert x (insert y A)) ⟨x,xi,mem_insert_self ..⟩ ⟨y,yj,mem_insert_of_mem (mem_insert_self ..)⟩
      (fun t => by
        obtain ⟨u,hu,ok⟩ := all t
        exact ⟨u,hu,mem_insert_of_mem (mem_insert_of_mem ok)⟩)) fresh xz yz
  rw [pow_succ] at c d
  have sum := card_add_card_compl (containing R z)
  rw [Fintype.card_fin] at sum
  omega

theorem positive (few : b<3*2^a) : shoreChoosable (a+3) b 2 (a+2) := by
  intro L R hl hr
  by_cases dis : ∀ i j, i≠j → Disjoint (L i) (L j)
  · apply BKWWidthPacking.packed (k:=1) L R (by decide : 0<2) hl (fun j => by have := hr j; omega) dis
    rw [pow_one,pow_add]
    norm_num
    omega
  · push_neg at dis
    obtain ⟨i,j,ne,both⟩ := dis
    obtain ⟨z,hi,hj⟩ := not_disjoint_iff.mp both
    by_contra bad
    exact (not_le_of_gt few) (joined L R hl hr bad i j ne z hi hj)

end MathPapers.Combinatorics.ACKBinaryPositive
