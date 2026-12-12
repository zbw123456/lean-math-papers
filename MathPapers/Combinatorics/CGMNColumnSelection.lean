import MathPapers.Combinatorics.CGMNTailRectangle
import MathPapers.Combinatorics.BKWMatchingExtension
import Mathlib.Combinatorics.Hall.Finite

/-! A Hall test for permuting the long-list columns into the triangle.
For each prefix the allowable columns form a nested family. -/
namespace MathPapers.Combinatorics.CGMNColumnSelection
open Finset CGMNTailRectangle CompleteTotalLists
variable {a b t : ℕ}

def eligible (G : Fin a → Finset (Fin t)) (k : Fin a) : Finset (Fin t) :=
  univ.filter (fun j => ∀ i : Fin a,i.val+k.val<a → j∈G i)

theorem eligible_mono (G : Fin a → Finset (Fin t)) : Monotone (eligible G) := by
  intro k l kl j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i h => (mem_filter.mp hj).2 i ?_⟩
  change k.val≤l.val at kl
  omega

theorem nested_hall (G : Fin a → Finset (Fin t)) :
    (∀ k : Fin a,k.val+1≤(eligible G k).card) ↔
      ∃ f : Fin a ↪ Fin t,∀ k,f k ∈ eligible G k := by
  classical
  constructor
  · intro counts
    have H (s : Finset (Fin a)) : s.card ≤ (s.biUnion (eligible G)).card := by
      by_cases ne : s.Nonempty
      · let k := s.max' ne
        have mem : k ∈ s := max'_mem _ _
        have bounded : s.image Fin.val ⊆ range (k.val+1) := by
          intro v hv
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (Nat.lt_succ_of_le (le_max' s i hi))
        have sz := card_le_card bounded
        rw [card_image_of_injective _ Fin.val_injective,card_range] at sz
        exact sz.trans ((counts k).trans (card_le_card (fun j h => mem_biUnion.mpr ⟨k,mem,h⟩)))
      · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).1 H
    exact ⟨⟨f,inj⟩,mem⟩
  · rintro ⟨f,mem⟩ k
    have sub : (Iic k).image f ⊆ eligible G k := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact eligible_mono G (mem_Iic.mp hl) (mem l)
    simpa only [card_image_of_injective _ f.injective,Fin.card_Iic] using card_le_card sub

def position (k : Fin a) : Fin (b+a+1) := ⟨k.val+1,by omega⟩

theorem position_injective : Function.Injective (@position a b) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

theorem permute (f : Fin a ↪ Fin (b+a+1)) :
    ∃ p : Equiv.Perm (Fin (b+a+1)),∀ k,p (position k)=f k := by
  let M := univ.image (fun i => (position (b:=b) i,f i))
  have pairs : BKWMatchingExtension.Matching M := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ij : i≠j := fun e => ne (e ▸ rfl)
    exact ⟨position_injective.ne ij,f.injective.ne ij⟩
  obtain ⟨p,hp⟩ := BKWMatchingExtension.exists_permutation pairs
  exact ⟨p,fun k => hp _ (mem_image_of_mem _ (mem_univ k))⟩

def long (N : Fin a → Fin t → Finset ℕ) (i : Fin a) : Finset (Fin t) :=
  univ.filter (fun j => t+1≤(N i j).card)

theorem profile (L : Fin a → Finset ℕ) (M : Fin (b+a+1) → Finset ℕ)
    (N : Fin a → Fin (b+a+1) → Finset ℕ)
    (hl : ∀ i,b+a+3≤(L i).card) (hm : ∀ j,b+a+1≤(M j).card) (he : ∀ i j,b+a+1≤(N i j).card)
    (checks : ∀ k : Fin a,k.val+1≤(eligible (long N) k).card) : Nonempty (Coloring L M N) := by
  obtain ⟨f,hf⟩ := (nested_hall _).1 checks
  obtain ⟨p,hp⟩ := permute f
  apply ordered p L M N hl hm
  intro i j
  unfold extra
  split
  · rename_i h
    let k : Fin a := ⟨j.val-1,by omega⟩
    have same : position k=j := Fin.ext (by dsimp [position,k]; omega)
    have mem := (mem_filter.mp (hf k)).2 i (by dsimp [k]; omega)
    simpa only [←same,hp] using (mem_filter.mp mem).2
  · simpa only [Nat.add_zero] using he i (p j)

end MathPapers.Combinatorics.CGMNColumnSelection
