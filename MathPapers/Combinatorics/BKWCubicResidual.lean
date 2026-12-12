import MathPapers.Combinatorics.ACKResidualShore

/-! A three-by-four vertex-list profile with one two-colour row on the larger shore. -/
namespace MathPapers.Combinatorics.BKWCubicResidual
open Finset HMTPartitionLayers ACKTransversals

theorem shared (L : Fin 3 → Finset ℕ) (R : Fin 4 → Finset ℕ) (p : Fin 4)
    (hl : ∀ i, 2 ≤ (L i).card) (short : 2 ≤ (R p).card) (long : ∀ j, j≠p → 3 ≤ (R j).card)
    (i j : Fin 3) (ij : i≠j) (x : ℕ) (xi : x∈L i) (xj : x∈L j) : hits L R := by
  have third : ∀ i j : Fin 3, i≠j → ∃ k, ∀ h, h=i ∨ h=j ∨ h=k := by decide
  obtain ⟨k,others⟩ := third i j ij
  obtain ⟨z,zr,zx⟩ := exists_mem_ne short x
  obtain ⟨y,yl,yz⟩ := exists_mem_ne (hl k) z
  let A : Finset ℕ := {x,y}
  refine ⟨A,fun u => ?_,fun v => ?_⟩
  · rcases others u with rfl|rfl|rfl
    · exact ⟨x,xi,by simp [A]⟩
    · exact ⟨x,xj,by simp [A]⟩
    · exact ⟨y,yl,by simp [A]⟩
  · by_cases eq : v=p
    · subst v; exact ⟨z,zr,by simp [A,zx,Ne.symm yz]⟩
    · by_contra! h
      have l := card_le_card h
      have cap : A.card ≤ 2 := card_le_two
      have lo := long v eq
      omega

theorem spared (L : Fin 3 → Finset ℕ) (R : Fin 4 → Finset ℕ) (p : Fin 4)
    (hl : ∀ i, 2 ≤ (L i).card) (long : ∀ j, j≠p → 3 ≤ (R j).card)
    (x : ℕ) (xr : x∈R p) (i : Fin 3) (apart : ∀ j, j≠i → x∉L j) : hits L R := by
  obtain ⟨y,yl,yx⟩ := exists_mem_ne (hl i) x
  let S := fun u : Fin 2 => L (i.succAbove u)
  let T := fun v : Fin 3 => (R (p.succAbove v)).erase y
  have tr (v) : 2 ≤ (T v).card := by
    have low := long (p.succAbove v) (p.succAbove_ne v)
    have rem := pred_card_le_card_erase (s := R (p.succAbove v)) (a := y)
    dsimp [T]
    omega
  obtain ⟨A,l,r⟩ := small_sharp (a:=2) (p:=2) (b:=3) (by decide) (by decide) S T (fun u => hl _) tr
  let B := insert y (A.erase x)
  refine ⟨B,fun j => ?_,fun q => ?_⟩
  · by_cases eq : j=i
    · subst j; exact ⟨y,yl,mem_insert_self ..⟩
    · obtain ⟨u,rfl⟩ := j.exists_succAbove_eq eq
      obtain ⟨z,hz,za⟩ := l u
      have zx : z ≠ x := fun eql => apart _ (i.succAbove_ne u) (eql ▸ hz)
      exact ⟨z,hz,mem_insert_of_mem (mem_erase.mpr ⟨zx,za⟩)⟩
  · by_cases eq : q=p
    · subst q; exact ⟨x,xr,by simp [B,Ne.symm yx]⟩
    · obtain ⟨v,rfl⟩ := q.exists_succAbove_eq eq
      obtain ⟨z,hz,out⟩ := r v
      obtain ⟨ne,mem⟩ := mem_erase.mp hz
      exact ⟨z,mem,by simp [B,ne,out]⟩

theorem three_four (L : Fin 3 → Finset ℕ) (R : Fin 4 → Finset ℕ) (p : Fin 4)
    (hl : ∀ i, 2 ≤ (L i).card) (short : 2 ≤ (R p).card) (long : ∀ j, j≠p → 3 ≤ (R j).card) : hits L R := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (R p).card)
  by_cases used : ∃ i, x∈L i
  · obtain ⟨i,xi⟩ := used
    by_cases twice : ∃ j, j≠i ∧ x∈L j
    · obtain ⟨j,ne,xj⟩ := twice
      exact shared L R p hl short long i j ne.symm x xi xj
    · exact spared L R p hl long x hx i (fun j ne h => twice ⟨j,ne,h⟩)
  · exact spared L R p hl long x hx 0 (fun j _ h => used ⟨j,h⟩)

end MathPapers.Combinatorics.BKWCubicResidual
