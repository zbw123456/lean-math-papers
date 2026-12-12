import MathPapers.Combinatorics.ACKFourPairPacking

/-! Proposition 19 of Alon–Cambie–Kang for lists of two on the shore
of four vertices. With lists of three on the other shore the precise
obstruction starts at six vertices. -/
namespace MathPapers.Combinatorics.ACKFourPairThreshold
open Finset HMTPartitionLayers ACKTransversals ACKFourPairPacking
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {b : ℕ}

def merge (i j z : Fin 7) := if z=j then i else z

theorem pair_cover (L : Fin 4 → Finset ℕ) (R : Fin b → Finset ℕ) (hr : ∀j, 3≤(R j).card)
    (x y : ℕ) (covers : ∀i, x∈L i ∨ y∈L i) : hits L R := by
  refine ⟨{x,y},fun i => ?_,fun j => ?_⟩
  · rcases covers i with h|h
    · exact ⟨x,h,by simp⟩
    · exact ⟨y,h,by simp⟩
  · apply not_subset.mp
    intro sub
    have bound := (card_le_card sub).trans (Finset.card_insert_le x {y})
    simp only [card_singleton] at bound
    have := hr j
    omega

theorem overlap (L : Fin 4 → Finset ℕ) (R : Fin b → Finset ℕ) (short : b<6) (hr : ∀j, 3≤(R j).card)
    (f : Fin 7 → ℕ) (mem : ∀ i x, x∈overlapRows i → f x∈L i)
    (inj : ∀ i, Set.InjOn f (↑(overlapRows i))) : hits L R := by
  by_contra bad
  apply bad
  apply project L R short hr overlapRows overlapSets f mem (by decide)
  apply overlap_templates
  intro i j eq
  by_contra forbidden
  have merge_eq (z) : f (merge i j z)=f z := by unfold merge; split <;> simp_all
  have options : ∀ i j : Fin 7, ¬allowed i j →
      (∃ h : Fin 4, ∃ a∈overlapRows h, ∃ b∈overlapRows h, a≠b ∧ merge i j a=merge i j b) ∨
      ∃ u v : Fin 7, ∀ h : Fin 4, ∃ z∈overlapRows h, merge i j z=u ∨ merge i j z=v := by
    intro u v
    fin_cases u <;> fin_cases v <;> unfold allowed <;> decide
  rcases options i j forbidden with ⟨h,a,ha,z,hz,ne,same⟩|⟨u,v,both⟩
  · exact ne (inj h ha hz ((merge_eq a).symm.trans ((congrArg f same).trans (merge_eq z))))
  · apply bad (pair_cover L R hr (f u) (f v) _)
    intro h
    obtain ⟨z,hz,alt⟩ := both h
    rcases alt with same|same
    · exact Or.inl (congrArg f same ▸ merge_eq z ▸ mem h z hz)
    · exact Or.inr (congrArg f same ▸ merge_eq z ▸ mem h z hz)

def slots (i : Fin 8) : Fin 4 × Fin 2 := finProdFinEquiv.symm i

def other (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

theorem positive (short : b<6) : shoreChoosable 4 b 2 3 := by
  classical
  intro L R hl hr
  let embed (i : Fin 4) : Fin 2 ↪ ↥(L i) := (Fin.castLEEmb (hl i)).trans ((L i).equivFin.symm.toEmbedding)
  let r (i : Fin 4) (j : Fin 2) := (embed i j).val
  have ri (i) : Function.Injective (r i) := Subtype.val_injective.comp (embed i).injective
  have rm (i j) : r i j∈L i := (embed i j).property
  let g (c : Fin 4 × Fin 2) := r c.1 c.2
  by_cases distinct : Function.Injective g
  · apply project L R short hr separateRows paritySets (g ∘ slots) _ (by decide)
      (disjoint_templates _ (distinct.comp (show Function.Injective slots from (@finProdFinEquiv 4 2).symm.injective)))
    have first : ∀ i x, x∈separateRows i → (slots x).1=i := by decide
    intro i x hx
    change r (slots x).1 (slots x).2 ∈ L i
    rw [←first i x hx]
    exact rm _ _
  · obtain ⟨p,q,eq,ne⟩ : ∃ p q, g p=g q ∧ p≠q := by simpa [Function.Injective] using distinct
    have diff : p.1≠q.1 := by
      intro same
      have second : p.2=q.2 := ri p.1 (by simpa only [g,←same] using eq)
      exact ne (Prod.ext same second)
    have complete : ∀ i j : Fin 4, i≠j → ∃ k l : Fin 4, Function.Bijective ![i,j,k,l] := by decide
    obtain ⟨k,l,perm⟩ := complete _ _ diff
    let order : Fin 4 → Fin 4 := ![p.1,q.1,k,l]
    let colors : Fin 7 → ℕ := ![g p,r p.1 (other p.2),r q.1 (other q.2),r k 0,r k 1,r l 0,r l 1]
    have distinctOther (i : Fin 2) : i≠other i := by fin_cases i <;> decide
    have row0 : g p≠r p.1 (other p.2) := fun h => distinctOther _ (ri _ h)
    have row1 : g p≠r q.1 (other q.2) := fun h => distinctOther _ (ri _ (eq.symm.trans h))
    have row2 : r k 0≠r k 1 := fun h => (by decide : (0 : Fin 2)≠1) (ri _ h)
    have row3 : r l 0≠r l 1 := fun h => (by decide : (0 : Fin 2)≠1) (ri _ h)
    have choose : hits (L ∘ order) R := by
      apply overlap _ _ short hr colors
      · intro i x hx
        fin_cases i <;> simp [overlapRows] at hx <;> rcases hx with rfl|rfl <;>
          first | exact rm _ _ | change g p ∈ L q.1; rw [eq]; exact rm _ _
      · intro i x hx y hy same
        fin_cases i <;> simp [overlapRows] at hx hy <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
          first | rfl | exact False.elim (row0 same) | exact False.elim (row0 same.symm) |
            exact False.elim (row1 same) | exact False.elim (row1 same.symm) |
            exact False.elim (row2 same) | exact False.elim (row2 same.symm) |
            exact False.elim (row3 same) | exact False.elim (row3 same.symm)
    obtain ⟨A,hit,avoid⟩ := choose
    exact ⟨A,fun i => by obtain ⟨j,rfl⟩ := perm.surjective i; exact hit j,avoid⟩

end MathPapers.Combinatorics.ACKFourPairThreshold
