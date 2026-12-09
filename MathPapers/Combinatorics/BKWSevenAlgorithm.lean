import MathPapers.Combinatorics.BKWSevenSearch

/-! Theorem 7(b): the recursion returns a table of colours, with one recursive
call on fewer items for either a light item or an alternating subgraph. -/
namespace MathPapers.Combinatorics.BKWSevenAlgorithm
open Finset BKWCut BKWSevenState BKWSevenPaint BKWSevenPeel BKWSevenSearch
open BKWSevenBatch BKWSevenRegular BKWSevenDensity BKWSevenThreshold
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def run (G : Multi n m) (L : Item n m → List C) (N eps : ℕ) : ℕ → Active n m → Table n m C
  | 0,_ => table fun _ => none
  | j+1,S =>
    match first G L S with
    | some t => fill G L (S.erase t) t (run G L N eps j (S.erase t))
    | none =>
      if 3*maxOn G S/2+2*eps ≤ N-1+eps then fallback G L S eps else
      match search G L S N with
      | none => table fun _ => none
      | some d =>
        let c := candidate G S N d
        batch G L S c.1 c.2 (run G L N eps j (S \ tags c.1))

theorem smaller {S : Active n m} {B : Finset (Fin m)} (ne : B.Nonempty) (sub : tags B ⊆ S) :
    (S \ tags B).card < S.card := by
  obtain ⟨e,he⟩ := ne
  have hit := (mem_tags B e (n := n)).mpr he
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩)
  intro eq
  have inside : (Sum.inr e : Item n m) ∈ S \ tags B := eq.symm ▸ sub hit
  exact (mem_sdiff.mp inside).2 hit

theorem run_correct (G : Multi n m) (L : Item n m → List C) {eps D k p : ℕ}
    (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    (pos : 0<k) (hp : 2 ≤ p) (bit : eps ≤ 1) (allowed : eps=1 → totalAllowed D k p)
    (big : k+p ≤ D) (maxD : BKWShannon.maxDegree G ≤ D) (mad : madLE G (numerator k p) (q p))
    (j : ℕ) (S : Active n m) (md : mode S eps) (pres : held G S) (fuel : S.card ≤ j) :
    valid G L S (run G L (D+k) eps j S) := by
  induction j generalizing S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this,valid]
  | succ j ih =>
    by_cases active : S.Nonempty
    · cases h : first G L S with
      | some t =>
        obtain ⟨mem,slack,keep⟩ := found h
        have sub := ih _ (fun x hx => md x (mem_of_mem_erase hx)) keep (by have := card_erase_add_one mem; omega)
        have bound := (card_le_card (filter_subset_filter (conflict G t) (erase_subset t S))).trans_lt slack
        have ext := extend G L (S.erase t) t _ sub (not_mem_erase t S) bound
        rw [insert_erase mem] at ext
        simpa only [run,h] using ext
      | none =>
        by_cases short : 3*maxOn G S/2+2*eps ≤ D+k-1+eps
        · simp only [run,h,if_pos short]
          exact fallback_correct G L S bit md pres (fun x => Finset.le_sup (f := degree G (edges S)) (mem_univ x)) (fun t e => short.trans (budget t e))
        · obtain ⟨d,out,ne,sub,keep,sep,room⟩ := search_correct pres md budget h active pos hp bit allowed big maxD mad short
          let c := candidate G S (D+k) d
          have rec := ih (S \ tags c.1) (fun x hx => md x (mem_sdiff.mp hx).1) keep (by have := smaller ne sub; change (S \ tags c.1).card < S.card at this; omega)
          simpa only [run,h,if_neg short,out] using batch_correct G L S c.1 c.2 _ rec sep room
            (fun e => by have := budget (.inr e) trivial; omega)
    · have eq := not_nonempty_iff_eq_empty.mp active
      simp [eq,valid]

end MathPapers.Combinatorics.BKWSevenAlgorithm
