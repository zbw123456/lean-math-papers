import MathPapers.Combinatorics.BKWMixedHoldFinish

namespace MathPapers.Combinatorics.BKWMixedHoldFour
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}

open BKWMixedHoldLate

theorem single (h : Setting G b) (t : Bool)
    (tiny : ((rest h).filter (fun a => b a = t)).card ≤ 1) (P : Item n m → Finset ℕ)
    (room : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    ∃ C : Fin n → ℕ, (∀ a ∈ rest h, C a ∈ P (.inl a)) ∧
      ∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c := by
  let A := (rest h).filter (fun a => b a = t)
  have pick (a : Fin n) : ∃ c, a ∈ rest h → c ∈ P (.inl a) := by
    by_cases q : a ∈ rest h
    · obtain ⟨c,p⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (room a q))
      exact ⟨c,fun _ => p⟩
    exact ⟨0,fun j => (q j).elim⟩
  choose L p using pick
  have next (a : Fin n) : ∃ c, a ∈ rest h → c ∈ P (.inl a) ∧ ∀ u ∈ A, c ≠ L u := by
    by_cases q : a ∈ rest h
    · obtain ⟨c,d⟩ := BKWTwoHighShore.unused (P (.inl a)) A L (lt_of_le_of_lt tiny (room a q))
      exact ⟨c,fun _ => d⟩
    exact ⟨0,fun j => (q j).elim⟩
  choose R q using next
  refine ⟨fun a => if b a = t then L a else R a,?_,?_⟩
  · intro a ha
    dsimp only
    split
    · exact p a ha
    exact (q a ha).1
  intro a ha c hc rel
  have neq := h.side _ (mem_univ _) _ (mem_univ _) rel
  dsimp only
  split_ifs with k l l
  · exact (neq (k.trans l.symm)).elim
  · exact ((q c hc).2 a (mem_filter.mpr ⟨ha,k⟩)).symm
  · exact (q a ha).2 c (mem_filter.mpr ⟨hc,l⟩)
  cases t <;> cases u : b a <;> cases v : b c <;> simp [u,v] at k l neq

theorem paint (h : Setting G b) (small : (rest h).card ≤ 4) (P : Item n m → Finset ℕ)
    (room : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    ∃ C : Fin n → ℕ, (∀ a ∈ rest h, C a ∈ P (.inl a)) ∧
      ∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c := by
  let A := (rest h).filter (fun a => b a = false)
  let B := (rest h).filter (fun a => b a = true)
  by_cases a : A.card ≤ 1
  · exact single h false a P room
  by_cases d : B.card ≤ 1
  · exact single h true d P room
  have eq : A.card + B.card = (rest h).card := by
    have dis : Disjoint A B := disjoint_left.mpr fun _ l r => by
      have := (mem_filter.mp l).2.symm.trans (mem_filter.mp r).2
      contradiction
    rw [← card_union_of_disjoint dis]
    congr 1
    ext x
    cases t : b x <;> simp [A,B,t]
  have sizeA : A.card = 2 := by omega
  have sizeB : B.card = 2 := by omega
  let L (k : Fin A.card) := P (.inl (A.equivFin.symm k).val)
  let R (k : Fin B.card) := P (.inl (B.equivFin.symm k).val)
  obtain ⟨S,ls,rs⟩ := ACKTransversals.small_sharp (a:=A.card) (p:=2) (by decide)
    (show B.card < 2 ^ A.card by rw [sizeA,sizeB]; decide) L R
    (fun k => room _ (mem_filter.mp (A.equivFin.symm k).property).1)
    (fun k => sizeA.le.trans (room _ (mem_filter.mp (B.equivFin.symm k).property).1))
  have pick (a : Fin n) : ∃ t, a ∈ rest h → t ∈ P (.inl a) ∧ (t ∈ S ↔ b a = false) := by
    by_cases p : a ∈ rest h
    · cases q : b a
      · let u : ↥A := ⟨a,mem_filter.mpr ⟨p,q⟩⟩
        obtain ⟨t,ht,ins⟩ := ls (A.equivFin u)
        exact ⟨t,fun _ => ⟨by simpa [L,u] using ht,by simp [ins,q]⟩⟩
      · let u : ↥B := ⟨a,mem_filter.mpr ⟨p,q⟩⟩
        obtain ⟨t,ht,out⟩ := rs (B.equivFin u)
        exact ⟨t,fun _ => ⟨by simpa [R,u] using ht,by simp [out,q]⟩⟩
    exact ⟨0,fun j => (p j).elim⟩
  choose C ok using pick
  refine ⟨C,fun a p => (ok a p).1,?_⟩
  intro a ha c hc rel eq
  have diff := h.side _ (mem_univ _) _ (mem_univ _) rel
  have wa := (ok a ha).2
  rw [eq,(ok c hc).2] at wa
  cases s : b a <;> cases t : b c <;> simp [s,t] at wa diff

theorem one (h : Setting G b) (i : Idx G b) (u : (pairs G b).card = 1)
    (small : (rest h).card ≤ 4) : Flexible h i := by
  intro P room r
  obtain ⟨C,p,q⟩ := paint h small P room
  exact ⟨C,p,q,fun _ _ j k => (k (Subtype.ext (card_le_one.mp u.le _ j.property _ i.property))).elim⟩

end MathPapers.Combinatorics.BKWMixedHoldFour
