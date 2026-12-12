import MathPapers.Combinatorics.ACKBinaryPositive

/-! A single extra colour on one of the six lists breaks
the size-three binary obstruction. -/
namespace MathPapers.Combinatorics.BKWThreeBankSplit
open Finset ACKTransversals HMTPartitionLayers ACKBinarySplit
set_option Elab.async false
set_option maxHeartbeats 600000

theorem shared (L : Fin 3 → Finset ℕ) (R : Fin 3 → Finset ℕ)
    (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, 2≤(R j).card)
    (bad : ¬hits L R) (i j : Fin 3) (ij : i≠j) (z : ℕ) (hi : z∈L i) (hj : z∈L j) :
    ∀ r, 3≤(R r).card → False := by
  intro r big
  let S := (univ.erase i).erase j
  have count : S.card=1 := by
    unfold S
    rw [card_erase_of_mem (by simp [Ne.symm ij] : j∈univ.erase i),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
  classical
  let e := S.equivFin.trans (finCongr count)
  let U (t : Fin (1)) := L (e.symm t).val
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
  let T := univ.erase r
  let W (k : Fin T.card) := R (T.equivFin.symm k).val
  have countT : T.card=2 := by simp [T]
  obtain ⟨c,fresh,_⟩ := forced U W z hu (fun _ => hr _) (fun f mem => by
    obtain ⟨v,hv⟩ := force (insert z (chosen f)) ⟨z,hi,mem_insert_self ..⟩ ⟨z,hj,mem_insert_self ..⟩
      (fun t => ⟨f t,mem t,mem_insert_of_mem (mem_image.mpr ⟨t,mem_univ _,rfl⟩)⟩)
    have ne : v≠r := by
      intro eq
      subst v
      have b : (chosen f).card≤1 := (card_image_le).trans (by simp)
      have := (card_le_card hv).trans (card_insert_le ..)
      omega
    exact ⟨T.equivFin ⟨v,by simp [T,ne]⟩,by simpa [W] using hv⟩)
  have full : containing W z=univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; omega)
  have hit (v) (ne : v≠r) : z∈R v := by
    let u : ↥T := ⟨v,by simp [T,ne]⟩
    have mem : T.equivFin u∈containing W z := full.symm ▸ mem_univ _
    simpa [W,u] using (mem_filter.mp mem).2
  have alt (t) : ((L t).erase z).Nonempty := by
    apply card_pos.mp
    have := pred_card_le_card_erase (s:=L t) (a:=z)
    have := hl t
    omega
  obtain ⟨x,hx⟩ := alt i
  obtain ⟨y,hy⟩ := alt j
  obtain ⟨xz,xi⟩ := mem_erase.mp hx
  obtain ⟨yz,yj⟩ := mem_erase.mp hy
  obtain ⟨t,ht⟩ : ((R r \ {x,y})).Nonempty := by
    apply card_pos.mp
    have := card_le_card_sdiff_add_card (s:=R r) (t:={x,y})
    have k : ({x,y} : Finset ℕ).card≤2 := (card_insert_le ..).trans (by simp)
    omega
  choose g gm using fun u => (card_pos.mp (by have := hu u; have := pred_card_le_card_erase (s:=U u) (a:=t); omega : 0<((U u).erase t).card))
  obtain ⟨v,hv⟩ := force (insert x (insert y (chosen g)))
    ⟨x,xi,mem_insert_self ..⟩ ⟨y,yj,mem_insert_of_mem (mem_insert_self ..)⟩
    (fun u => ⟨g u,(mem_erase.mp (gm u)).2,mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨u,mem_univ _,rfl⟩))⟩)
  by_cases eq : v=r
  · subst v
    obtain ⟨tm,tn⟩ := mem_sdiff.mp ht
    have h := hv tm
    simp only [mem_insert,mem_singleton,not_or] at tn
    simp only [mem_insert,tn.1,tn.2,false_or] at h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact (mem_erase.mp (gm i)).1 e
  · have h := hv (hit v eq)
    simp only [mem_insert,Ne.symm xz,Ne.symm yz,false_or] at h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact fresh i (e ▸ (mem_erase.mp (gm i)).2)

theorem split (L R : Fin 3 → Finset ℕ) (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, 2≤(R j).card)
    (r) (big : 3≤(R r).card) : hits L R := by
  by_cases dis : ∀ i j, i≠j → Disjoint (L i) (L j)
  · exact BKWWidthPacking.packed (k:=1) L R (by decide : 0<2) hl
      (fun j => by have := hr j; omega) dis (by decide)
  push_neg at dis
  obtain ⟨i,j,ne,both⟩ := dis
  obtain ⟨z,hi,hj⟩ := not_disjoint_iff.mp both
  by_contra bad
  exact shared L R hl hr bad i j ne z hi hj r big

end MathPapers.Combinatorics.BKWThreeBankSplit
