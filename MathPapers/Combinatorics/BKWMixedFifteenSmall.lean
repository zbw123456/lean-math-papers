import MathPapers.Combinatorics.BKWMixedTenExample

namespace MathPapers.Combinatorics.BKWMixedFifteenSmall
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
  BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
  BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse BKWBalancedOrder
variable {n m : ℕ} {G : Multi n m} {b : Fin n → Bool}


def Colorable (G : Multi n m) (P : Fin n → Finset ℕ) (S : Nodes n) :=
  ∃ C : Fin n → ℕ, (∀ a ∈ S, C a ∈ P a) ∧
    ∀ a ∈ S, ∀ c ∈ S, linked G a c → C a ≠ C c

theorem small (side : twoColor G univ b) (P : Fin n → Finset ℕ) (S : Nodes n)
    (room : ∀ a ∈ S, 2 ≤ (P a).card) (min : minTwo G S) (few : S.card ≤ 5) :
    Colorable G P S := by
  by_cases ne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => 0,by simp,by simp⟩
  let shore (t : Bool) := S.filter (fun a => b a = t)
  have both (t : Bool) : 2 ≤ (shore t).card := by
    have low (a) (ha : a ∈ S) (p : b a ≠ t) : 2 ≤ (shore t).card := by
      apply (min a ha).trans
      apply card_le_card
      intro c hc
      obtain ⟨u,l⟩ := mem_filter.mp hc
      have neq := side _ (mem_univ _) _ (mem_univ _) l
      exact mem_filter.mpr ⟨u,by cases t <;> cases x : b a <;> cases y : b c <;> simp [x,y] at p neq ⊢⟩
    obtain ⟨a,ha⟩ := ne
    by_cases q : b a = t
    · obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (min a ha))
      obtain ⟨u,l⟩ := mem_filter.mp hc
      exact low c u (q ▸ (side _ (mem_univ _) _ (mem_univ _) l).symm)
    exact low a ha q
  have count : (shore false).card + (shore true).card = S.card := by
    have dis : Disjoint (shore false) (shore true) := disjoint_left.mpr fun _ l r => by
      have := (mem_filter.mp l).2.symm.trans (mem_filter.mp r).2
      contradiction
    rw [← card_union_of_disjoint dis]
    congr 1
    ext x
    cases t : b x <;> simp [shore,t]
  have := both false
  have := both true
  obtain ⟨t,sz,le⟩ : ∃ t, (shore t).card = 2 ∧ (shore (!t)).card ≤ 3 := by
    by_cases q : (shore false).card = 2
    · exact ⟨false,q,show (shore true).card ≤ 3 by omega⟩
    exact ⟨true,by omega,show (shore false).card ≤ 3 by omega⟩
  let A := shore t
  let B := shore (!t)
  let L (k : Fin A.card) := P (A.equivFin.symm k).val
  let R (k : Fin B.card) := P (B.equivFin.symm k).val
  obtain ⟨T,ls,rs⟩ := ACKTransversals.small_sharp (a:=A.card) (p:=2) (by decide)
    (show B.card < 2 ^ A.card by rw [show A.card = 2 from sz]; exact lt_of_le_of_lt le (by decide)) L R
    (fun k => room _ (mem_filter.mp (A.equivFin.symm k).property).1)
    (fun k => sz.le.trans (room _ (mem_filter.mp (B.equivFin.symm k).property).1))
  have pick (a : Fin n) : ∃ z, a ∈ S → z ∈ P a ∧ (z ∈ T ↔ b a = t) := by
    by_cases p : a ∈ S
    · by_cases q : b a = t
      · let u : ↥A := ⟨a,mem_filter.mpr ⟨p,q⟩⟩
        obtain ⟨z,hz,ins⟩ := ls (A.equivFin u)
        exact ⟨z,fun _ => ⟨by simpa [L,u] using hz,by simp [ins,q]⟩⟩
      have bt : b a = !t := by cases t <;> cases y : b a <;> simp [y] at q ⊢
      let u : ↥B := ⟨a,mem_filter.mpr ⟨p,bt⟩⟩
      obtain ⟨z,hz,out⟩ := rs (B.equivFin u)
      exact ⟨z,fun _ => ⟨by simpa [R,u] using hz,by simp [out,q]⟩⟩
    exact ⟨0,fun j => (p j).elim⟩
  choose C ok using pick
  refine ⟨C,fun a p => (ok a p).1,?_⟩
  intro a ha c hc rel eq
  have diff := side _ (mem_univ _) _ (mem_univ _) rel
  have wa := (ok a ha).2
  rw [eq,(ok c hc).2] at wa
  cases t <;> cases i : b a <;> cases j : b c <;> simp [i,j] at wa diff

end MathPapers.Combinatorics.BKWMixedFifteenSmall
