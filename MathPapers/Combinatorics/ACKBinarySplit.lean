import MathPapers.Combinatorics.BKWWidthPacking

/-! A colour common to two rows splits the obstructions according
to whether they contain that colour. -/
namespace MathPapers.Combinatorics.ACKBinarySplit
open Finset HMTPartitionLayers ACKTransversals
variable {a b : ℕ}

def containing (R : Fin b → Finset ℕ) (z : ℕ) := univ.filter (fun j => z∈R j)

theorem forced (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (z : ℕ)
    (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, a+1≤(R j).card)
    (fail : ∀ f, (∀ i, f i∈L i) → ∃ j, R j⊆insert z (chosen f)) :
    2^a≤(containing R z).card ∧ (∀ i, z∉L i) ∧ ∀ i j, i≠j → Disjoint (L i) (L j) := by
  let S := containing R z
  let T (u : Fin S.card) := (R (S.equivFin.symm u).val).erase z
  have large (u) : a≤(T u).card := by
    have := hr (S.equivFin.symm u).val
    unfold T
    have h := pred_card_le_card_erase (s:=R (S.equivFin.symm u).val) (a:=z)
    omega
  have tight (f) (mem : ∀ i, f i∈L i) : z∉chosen f ∧ ∃ u, T u⊆chosen f := by
    obtain ⟨j,h⟩ := fail f mem
    have cap : (chosen f).card≤a := by simpa [chosen] using card_image_le (s:=univ) (f:=f)
    have size := hr j
    have out : z∉chosen f := by
      intro inside
      rw [insert_eq_of_mem inside] at h
      have := card_le_card h
      omega
    have hit : z∈R j := by
      by_contra no
      have sub : R j⊆chosen f := fun x hx => (mem_insert.mp (h hx)).resolve_left (fun e => no (e ▸ hx))
      have := card_le_card sub
      omega
    refine ⟨out,S.equivFin ⟨j,mem_filter.mpr ⟨mem_univ _,hit⟩⟩,?_⟩
    simp only [T,Equiv.symm_apply_apply]
    exact fun x hx => (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have bad : ¬hits L T := by
    rintro ⟨A,all,avoid⟩
    choose f mem inside using all
    obtain ⟨j,h⟩ := (tight f mem).2
    obtain ⟨z,hz,out⟩ := avoid j
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h hz)
    exact out (inside i)
  have pos (i) := card_pos.mp ((by decide : 0<2).trans_le (hl i))
  refine ⟨le_of_not_gt (fun no => bad (small_sharp (by decide : 0<2) no L T hl large)),?_,
    fun i j ne => disjoint_rows L T bad large pos ne⟩
  intro i hi
  choose f mem using pos
  let g (j) := if j=i then z else f j
  have hm (j) : g j∈L j := by
    unfold g
    split
    · rename_i h; exact h.symm ▸ hi
    · exact mem _
  exact (tight g hm).1 (mem_image.mpr ⟨i,mem_univ _,by simp [g]⟩)

theorem other (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (x y z : ℕ)
    (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, a+1≤(R j).card)
    (dis : ∀ i j, i≠j → Disjoint (L i) (L j))
    (fail : ∀ A : Finset ℕ, z∉A → (∀ i, ∃ t∈L i, t∈A) → ∃ j, R j⊆insert x (insert y A))
    (fresh : ∀ i, z∉L i) (xz : x≠z) (yz : y≠z) :
    2^a≤(containing R z)ᶜ.card*2 := by
  let S := (containing R z)ᶜ
  let T (u : Fin S.card) := ((R (S.equivFin.symm u).val).erase x).erase y
  have large (u) : a≤(T u).card+1 := by
    let j := (S.equivFin.symm u).val
    have := hr j
    have := pred_card_le_card_erase (s:=R j) (a:=x)
    have := pred_card_le_card_erase (s:=(R j).erase x) (a:=y)
    change a≤((R j).erase x |>.erase y).card+1
    omega
  by_contra! no
  obtain ⟨A,all,avoid⟩ := BKWWidthPacking.packed L T (by decide : 0<2) hl large dis (by simpa using no)
  obtain ⟨j,h⟩ := fail (A.erase z) (by simp) (fun i => by
    obtain ⟨t,ht,inside⟩ := all i
    exact ⟨t,ht,mem_erase.mpr ⟨fun e => fresh i (e ▸ ht),inside⟩⟩)
  have jS : j∈S := by
    have out : z∉R j := fun hz => (by simpa [Ne.symm xz,Ne.symm yz] using h hz)
    simpa [S,containing] using out
  obtain ⟨t,ht,out⟩ := avoid (S.equivFin ⟨j,jS⟩)
  simp only [T,Equiv.symm_apply_apply,mem_erase] at ht
  exact out (mem_erase.mp ((mem_insert.mp ((mem_insert.mp (h ht.2.2)).resolve_left ht.2.1)).resolve_left ht.1)).2

end MathPapers.Combinatorics.ACKBinarySplit
