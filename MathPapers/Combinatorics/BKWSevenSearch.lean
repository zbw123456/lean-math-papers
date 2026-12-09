import MathPapers.Combinatorics.BKWSevenBlock
import MathPapers.Combinatorics.BKWSevenParameters
import MathPapers.Combinatorics.BKWSevenRegular

/-! Finite alternating-subgraph search. Each trial discards at most n high
vertices. The search ranges over integer degree cutoffs, never over subsets. -/
namespace MathPapers.Combinatorics.BKWSevenSearch
open Finset BKWCut BKWSevenState BKWSevenPaint BKWSevenPeel BKWSevenAlternator BKWSevenPrune
open BKWSevenBatch BKWSevenBlock BKWSevenDensity BKWSevenThreshold BKWBipartitePart
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def candidate (G : Multi n m) (S : Active n m) (N d : ℕ) :=
  let A := edges S
  let W := prune G A N d n (high G A N d)
  let U := inside G A d W
  (rows G A U,sideOf U)

def usable (G : Multi n m) (L : Item n m → List C) (S : Active n m) (c : Finset (Fin m) × Vector Bool n) :=
  c.1.Nonempty ∧ tags c.1 ⊆ S ∧ held G (S \ tags c.1) ∧ separated G (mark c.1) c.2 ∧ enough G L S c.1

instance (G : Multi n m) (L : Item n m → List C) (S c) : Decidable (usable G L S c) := by
  unfold usable separated enough; infer_instance

def search (G : Multi n m) (L : Item n m → List C) (S : Active n m) (N : ℕ) :=
  (List.range (m+1)).find? fun d => decide (usable G L S (candidate G S N d))

def maxOn (G : Multi n m) (S : Active n m) := univ.sup (degree G (edges S))

theorem search_correct {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D k p : ℕ}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    (none : first G L S = Option.none) (active : S.Nonempty) (pos : 0<k) (hp : 2 ≤ p) (bit : eps ≤ 1)
    (allowed : eps=1 → totalAllowed D k p) (big : k+p ≤ D) (maxD : BKWShannon.maxDegree G ≤ D)
    (mad : madLE G (numerator k p) (q p)) (hard : ¬3*maxOn G S/2+2*eps ≤ D+k-1+eps) :
    ∃ d, search G L S (D+k)=some d ∧ usable G L S (candidate G S (D+k) d) := by
  let A := edges S
  have cap (x) := (degree_le G A x).trans maxD
  have nonempty : A.Nonempty := by
    by_contra h
    obtain ⟨t,ht⟩ := isolated pres (L := L) (fun t ht => by
      have e : eligible eps t := by cases t with | inl x => exact md x ht | inr _ => trivial
      have := budget t e; omega) (not_nonempty_iff_eq_empty.mp h) active
    exact absent none _ ht
  have supp : (support G A).Nonempty := by
    obtain ⟨e,he⟩ := nonempty
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩⟩⟩
  have minimum (x) (hx : x ∈ support G A) : k+1 ≤ degree G A x := by
    have nonzero := (mem_filter.mp hx).2
    by_contra! h
    change degree G (edges S) x < k+1 at h
    obtain ⟨t,ht⟩ := low_vertex pres md budget maxD nonzero (by omega) (by omega)
    exact absent none _ ht
  rcases BKWSevenBalance.measure G A hp big cap minimum mad supp with ⟨all,rr⟩|⟨j,hj,lowNe,bal⟩
  · have reduce := BKWSevenParameters.regular_room pos hp big bit allowed rr
    have mx : maxOn G S ≤ k+q p := Finset.sup_le (fun x _ => all x)
    omega
  · let d := k+j
    let N := D+k
    let Y := high G A N d
    have bound := BKWSevenParameters.admissible_half hp big bit allowed
    have half : 2*d+eps ≤ N := by dsimp [d,N]; omega
    have whole : inside G A d Y = low G A d := full_high pres md budget half none
    have insideNe : (inside G A d Y).Nonempty := whole.symm ▸ lowNe
    obtain ⟨x,hx⟩ := insideNe
    have supportX := (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp supportX).2
    have neY : Y.Nonempty := ⟨_,(mem_filter.mp hx).2 e he⟩
    obtain ⟨sub,ne,_,good⟩ := prune_correct G A (show 2*d ≤ N by omega)
      (fun x hx => (by have := minimum x hx; omega)) n Y Subset.rfl neY (by rwa [whole])
      (Y.card_le_univ.trans_eq (Fintype.card_fin n))
    have valid : usable G L S (candidate G S N d) := certificate pres md budget none half pos maxD sub ne good
    obtain ⟨v,hv⟩ := neY
    have highDegree := (mem_filter.mp hv).2
    change 0 < degree G A v+d-N at highDegree
    have size : degree G A v ≤ m := (incidentRows G A v).card_le_univ.trans_eq (Fintype.card_fin m)
    have inRange : d ∈ List.range (m+1) := List.mem_range.mpr (by omega)
    cases h : search G L S N with
    | none => exact (List.find?_eq_none.mp h d inRange (decide_eq_true valid)).elim
    | some t => exact ⟨t,rfl,of_decide_eq_true (List.find?_some (p := fun j => decide (usable G L S (candidate G S N j))) h)⟩

end MathPapers.Combinatorics.BKWSevenSearch
