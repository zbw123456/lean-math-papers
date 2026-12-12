import MathPapers.Combinatorics.CGMNDensityProfile

/-! Characterize triangular recognition when each short column contains
at most one short cell. The obstruction below concerns the certificate. -/
namespace MathPapers.Combinatorics.CGMNDensityBoundary
open Finset CGMNShortRows CGMNColumnSelection CGMNShortDensity CGMNDensityProfile
variable {a t : ℕ}

def hasProfile (G : Fin a → Finset (Fin t)) :=
  ∃ p : Equiv.Perm (Fin a),∀ k : Fin a,k.val+1≤(eligible (G ∘ p) k).card

theorem at_zero (G : Fin a → Finset (Fin t)) (ha : 0<a) (p : Equiv.Perm (Fin a)) :
    eligible (G ∘ p) ⟨0,ha⟩=common G := by
  ext j
  simp only [eligible,common,mem_filter,mem_univ,true_and,Function.comp_apply,Nat.add_zero,Fin.is_lt,forall_const]
  exact ⟨fun h i => by simpa using h (p.symm i),fun h i => h (p i)⟩

theorem necessary (G : Fin a → Finset (Fin t)) (ha : 0<a) (found : hasProfile G) :
    (common G).Nonempty := by
  obtain ⟨p,h⟩ := found
  have pos := h ⟨0,ha⟩
  rw [at_zero] at pos
  exact card_pos.mp pos

def separated (G : Fin a → Finset (Fin t)) :=
  ∀ i j : Fin a,i≠j → Disjoint (univ \ G i) (univ \ G j)

theorem missing_columns (G : Fin a → Finset (Fin t)) :
    univ.biUnion (fun i => univ \ G i)=univ \ common G := by
  ext j
  simp [common,not_forall]

theorem separated_count (G : Fin a → Finset (Fin t)) (sep : separated G) :
    shortCount G+(common G).card=t := by
  have disjoint : (univ : Finset (Fin a)).toSet.PairwiseDisjoint (fun i => univ \ G i) :=
    fun i _ j _ ne => sep i j ne
  have card := card_biUnion disjoint
  rw [missing_columns] at card
  have all := card_sdiff_add_card_eq_card (subset_univ (common G))
  simp only [card_univ,Fintype.card_fin] at all
  change (univ \ common G).card=shortCount G at card
  omega

theorem separated_iff (G : Fin a → Finset (Fin t)) (ha : 0<a) (ht : a<t) (sep : separated G) :
    hasProfile G ↔ (common G).Nonempty := by
  refine ⟨necessary G ha, fun ne => ⟨_,total_checks G ht ?_⟩⟩
  have := separated_count G sep
  have := card_pos.mpr ne
  omega

def full_row (r : Fin a) (i : Fin a) : Finset (Fin t) := if i=r then ∅ else univ

theorem full_row_count (r : Fin a) : shortCount (full_row (t:=t) r)=t := by
  have f (i : Fin a) : missing (full_row (t:=t) r) i = if i=r then t else 0 := by
    by_cases h : i=r <;> simp [missing,full_row,h]
  simp [shortCount,f]

theorem full_row_fails (r : Fin a) : ¬hasProfile (full_row (t:=t) r) := by
  intro found
  obtain ⟨j,hj⟩ := necessary _ (Nat.zero_lt_of_lt r.isLt) found
  have no := (mem_filter.mp hj).2 r
  simp [full_row] at no

end MathPapers.Combinatorics.CGMNDensityBoundary
