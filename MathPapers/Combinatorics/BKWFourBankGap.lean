import MathPapers.Combinatorics.BKWFourBankCases

namespace MathPapers.Combinatorics.BKWFourBankGap
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankCases

def gap (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (T : Nodes n) (k : ℕ) :=
  ∀ S : Finset ↥T, S.card≤(S.biUnion fun y => exits G V E y.val).card+k

theorem single (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (T : Nodes n)
    (bound : gap G V E T 1) : hall G V E T ∨ ∃ a∈T, hall G V E (T.erase a) := by
  let F (i : ↥T) := exits G V E i.val
  let U (i : ↥T) := insert (none : Option (Fin n)) ((F i).image some)
  have size (S : Finset ↥T) : S.card≤(S.biUnion U).card := by
    by_cases h : S.Nonempty
    · have eq : S.biUnion U=insert none ((S.biUnion F).image some) := by
        ext u
        cases u with
        | none => obtain ⟨i,hi⟩ := h; exact iff_of_true (mem_biUnion.mpr ⟨i,hi,mem_insert_self ..⟩) (mem_insert_self ..)
        | some x => simp [U]
      rw [eq,card_insert_of_not_mem (by simp),card_image_of_injective _ (Option.some_injective _)]
      exact bound S
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' U).mp size
  have restrict (A : Nodes n) (sub : A⊆T)
      (live : ∀ i : ↥A, f ⟨i.val,sub i.property⟩≠none) : hall G V E A := by
    let j (i : ↥A) : ↥T := ⟨i.val,sub i.property⟩
    have ask (i : ↥A) : ∃ x∈exits G V E i.val, some x=f (j i) :=
      mem_image.mp ((mem_insert.mp (mem (j i))).resolve_left (live i))
    choose g good eq using ask
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥A => exits G V E y.val)).mpr
    exact ⟨g,fun i k same => Subtype.ext (congrArg (fun u : ↥T => u.val)
      (inj ((eq i).symm.trans ((congrArg some same).trans (eq k))))),good⟩
  by_cases miss : ∃ a, f a=none
  · obtain ⟨a,ha⟩ := miss
    refine .inr ⟨a.val,a.property,restrict _ (erase_subset _ _) ?_⟩
    intro i hi
    exact (mem_erase.mp i.property).1 (congrArg Subtype.val (inj (hi.trans ha.symm)))
  · exact .inl (restrict T (Subset.refl _) (fun i hi => miss ⟨i,hi⟩))

def allowance (G : Multi n m) (s : Fin n → Bool) := if (hard G s).card≤3 then 1 else 0

theorem by_gap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (allow : gap G V E (tight G s V) (allowance G s)) : ∃ t, totalLegal G V E t := by
  unfold allowance at allow
  split at allow
  · rename_i few
    rcases single G V E _ allow with cover | ⟨a,ha,cover⟩
    · exact matched G s bp width V E hv he cover
    · exact one_free G s bp width V E hv he a
        (by rw [card_erase_of_mem (mem_filter.mp ha).1]; omega) cover
  · exact matched G s bp width V E hv he allow

end MathPapers.Combinatorics.BKWFourBankGap
