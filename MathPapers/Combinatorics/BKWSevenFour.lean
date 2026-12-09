import Mathlib.Data.Fintype.Powerset
import MathPapers.Combinatorics.BKWSevenDiamond

/-! Restore the four items from arbitrary lists. Subtract the colours seen
outside the diamond, then use the verified degree-list construction on it. -/
namespace MathPapers.Combinatorics.BKWSevenFour
open Finset BKWCut BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenDiamond BKWVariableLists
open BKWVertexGraph
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def index? (a : Vector (Item n m) 4) (x) := (List.finRange 4).find? fun i => decide (a.get i=x)

theorem index_mem (a : Vector (Item n m) 4) {x} (h : x ∈ members a) : ∃ i, index? a x=some i ∧ a.get i=x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  cases h : index? a (a.get j) with
  | none => exact (List.find?_eq_none.mp h j (List.mem_finRange j) (decide_eq_true rfl)).elim
  | some i => exact ⟨i,rfl,of_decide_eq_true (List.find?_some (p := fun i => decide (a.get i=a.get j)) h)⟩

def replace4 (w : Table n m C) (a : Vector (Item n m) 4) (p : Vector (Option C) 4) :=
  table fun x => match index? a x with | none => entry w x | some i => p.get i

def subLists (G : Multi n m) (L : Item n m → List C) (S : Active n m) (a : Vector (Item n m) 4) (w : Table n m C) :
    Input 4 C := Vector.ofFn fun i => free G L (S \ members a) w (a.get i)

def restore (G : Multi n m) (L : Item n m → List C) (S : Active n m) (a : Vector (Item n m) 4) (w : Table n m C) :=
  replace4 w a (BKWVertexTheorem.corePaint diamond univ 0 (subLists G L S a w))

set_option synthInstance.maxSize 4096 in
theorem diamond_robust : robust diamond univ := by unfold robust connected; decide
theorem diamond_nonclique : ¬ clique diamond univ := by unfold clique; decide
theorem diamond_nonodd : ¬ oddCycle diamond univ := by
  intro h; exact (by decide : (nbr diamond univ 1).card ≠ 2) (h.1 1 (mem_univ _))

theorem restore_correct (G : Multi n m) (L : Item n m → List C) (S : Active n m) {u e f}
    (occ : occurs G S u e f) (D : BKWShannon.maxDegree G ≤ 2) (four : ∀ t, 4 ≤ (L t).toFinset.card)
    (w : Table n m C) (ok : valid G L (S \ members (tile G u e f)) w) :
    valid G L S (restore G L S (tile G u e f) w) := by
  let a := tile G u e f
  let R := S \ members a
  let K := subLists G L S a w
  have Kget (i) : K.get i=free G L R w (a.get i) := by simp [K,subLists,R,Vector.get]
  have inj := tile_injective G S occ
  have enough (i) : (nbr diamond univ i).card ≤ (BKWVertexPaint.pal K i).card := by
    let A := (nbr diamond univ i).image a.get
    let B := neighbors G R (a.get i)
    have ca : A.card=(nbr diamond univ i).card := card_image_of_injective _ inj
    have dj : Disjoint A B := by
      apply disjoint_left.mpr
      intro z za zb
      obtain ⟨j,_,rfl⟩ := mem_image.mp za
      exact (mem_sdiff.mp (mem_filter.mp zb).1).2 (member_tile a j)
    have sub : A ∪ B ⊆ neighbors G univ (a.get i) := by
      apply union_subset
      · intro t ht; obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
        exact mem_filter.mpr ⟨mem_univ _,(tile_rel G S occ i j).mpr (mem_filter.mp hj).2⟩
      · exact filter_subset_filter _ (subset_univ _)
    have cap := (card_le_card sub).trans (neighbor_cap G D _)
    rw [card_union_of_disjoint dj,ca] at cap
    have h := free_card G L R w (a.get i)
    change _ ≤ (K.get i).toFinset.card
    rw [Kget]; change _ ≤ _+B.card at h
    have := four (a.get i); omega
  let p := BKWVertexTheorem.corePaint diamond univ 0 K
  have painted := BKWVertexTheorem.core_correct diamond diamond_robust diamond_nonclique diamond_nonodd (mem_univ 0) K (fun i _ => enough i)
  let z := replace4 w a p
  have newval (i) : entry z (a.get i) = p.get i := by
    obtain ⟨j,h,same⟩ := index_mem a (member_tile a i)
    have eq := inj same; subst j
    simp [z,replace4,lookup,h]
  have old {t} (ht : t ∈ R) : entry z t = entry w t := by
    have no : index? a t=none := by
      cases h : index? a t with
      | none => rfl
      | some i =>
        have same := of_decide_eq_true (List.find?_some (p := fun i => decide (a.get i=t)) h)
        exact ((mem_sdiff.mp ht).2 (same ▸ member_tile a i)).elim
    simp [z,replace4,lookup,no]
  have color (i) : ∃ c ∈ L (a.get i), c ∉ seen G R w (a.get i) ∧ p.get i=some c := by
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp (painted.1 i (mem_univ _))
    rw [Kget] at hc
    exact ⟨c,(List.mem_filter.mp hc).1,of_decide_eq_true (List.mem_filter.mp hc).2,eq.symm⟩
  have mixed (i) {t} (ht : t ∈ R) (link : conflict G (a.get i) t) : entry z (a.get i) ≠ entry z t := by
    obtain ⟨c,_,no,val⟩ := color i
    rw [newval,val,old ht]
    exact fun eq => no (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,link⟩,by simp [←eq]⟩)
  change valid G L S z
  constructor
  · intro t ht
    by_cases inside : t ∈ members a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp inside
      obtain ⟨c,hc,_,val⟩ := color i
      exact ⟨c,hc,(newval i).trans val⟩
    · have h := mem_sdiff.mpr ⟨ht,inside⟩
      rw [old h]; exact ok.1 _ h
  · intro t ht v hv rel
    by_cases ti : t ∈ members a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ti
      by_cases vi : v ∈ members a
      · obtain ⟨j,_,rfl⟩ := mem_image.mp vi
        rw [newval,newval]; exact painted.2 i (mem_univ _) j (mem_univ _) ((tile_rel G S occ i j).mp rel)
      · exact mixed i (mem_sdiff.mpr ⟨hv,vi⟩) rel
    · have tr := mem_sdiff.mpr ⟨ht,ti⟩
      by_cases vi : v ∈ members a
      · obtain ⟨j,_,rfl⟩ := mem_image.mp vi
        exact (mixed j tr (flip_conflict G rel)).symm
      · have vr := mem_sdiff.mpr ⟨hv,vi⟩
        rw [old tr,old vr]; exact ok.2 _ tr _ vr rel

def triples (n m : ℕ) := (List.finRange n).flatMap fun u => (List.finRange m).flatMap fun e =>
  (List.finRange m).map fun f => (u,e,f)

def single (G : Multi n m) (S : Active n m) := (items n m).find? fun t => decide (t ∈ S ∧ (neighbors G S t).card < 4)

def findTile (G : Multi n m) (S : Active n m) := (triples n m).find? fun (u,e,f) => decide (occurs G S u e f)

def run (G : Multi n m) (L : Item n m → List C) : ℕ → Active n m → Table n m C
  | 0,_ => table fun _ => none
  | j+1,S => match single G S with
    | some t => fill G L (S.erase t) t (run G L j (S.erase t))
    | none => match findTile G S with
      | none => table fun _ => none
      | some (u,e,f) =>
        let a := tile G u e f
        restore G L S a (run G L j (S \ members a))

theorem four_lists (G : Multi n m) (L : Item n m → List C) (cap : BKWShannon.maxDegree G ≤ 2)
    (four : ∀ t, 4 ≤ (L t).toFinset.card) (j : ℕ) (S : Active n m) (fuel : S.card ≤ j) :
    valid G L S (run G L j S) := by
  induction j generalizing S with
  | zero =>
    have : S=∅ := card_eq_zero.mp (by omega)
    simp [this,valid]
  | succ j ih =>
    by_cases ne : S.Nonempty
    · cases h : single G S with
      | some t =>
        obtain ⟨mem,small⟩ := of_decide_eq_true (List.find?_some (p := fun t => decide (t ∈ S ∧ (neighbors G S t).card<4)) h)
        have rec := ih (S.erase t) (by have := card_erase_add_one mem; omega)
        have le := card_le_card (filter_subset_filter (conflict G t) (erase_subset t S))
        have bound : (neighbors G (S.erase t) t).card < (L t).toFinset.card := le.trans_lt (small.trans_le (four t))
        have ext := extend G L _ t _ rec (not_mem_erase t S) bound
        simpa [run,h,insert_erase mem] using ext
      | none =>
        have sat (t) (ht : t ∈ S) : 4 ≤ (neighbors G S t).card := by
          by_contra! less
          exact List.find?_eq_none.mp h t (member t) (decide_eq_true ⟨ht,less⟩)
        cases ht : findTile G S with
        | none =>
          obtain ⟨u,e,f,ok⟩ := exists_tile G S cap ne sat
          exact (List.find?_eq_none.mp ht (u,e,f) (by simp [triples]) (decide_eq_true ok)).elim
        | some c =>
          obtain ⟨u,e,f⟩ := c
          have ok := of_decide_eq_true (List.find?_some (p := fun z : Fin n × Fin m × Fin m => decide (occurs G S z.1 z.2.1 z.2.2)) ht)
          let a := tile G u e f
          have hit := member_tile a 0
          have less : (S \ members a).card < S.card := by
            apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩)
            intro eq
            exact (mem_sdiff.mp (eq.symm ▸ ok.2.2.2 hit)).2 hit
          have rec := ih (S \ members a) (by omega)
          simpa only [run,h,ht] using restore_correct G L S ok cap four _ rec
    · simp [not_nonempty_iff_eq_empty.mp ne,valid]

end MathPapers.Combinatorics.BKWSevenFour
