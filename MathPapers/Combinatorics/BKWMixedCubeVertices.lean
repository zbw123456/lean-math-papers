import MathPapers.Combinatorics.BKWMixedCubePalette

namespace MathPapers.Combinatorics.BKWMixedCubeVertices
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeArm BKWMixedCubePalette

theorem paint (g : Cubic h i) (P : Item n m → Finset ℕ)
    (room : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    ∃ C : Fin n → ℕ, (∀ a ∈ rest h, C a ∈ P (.inl a)) ∧
      ∀ a ∈ rest h, ∀ c ∈ rest h, linked G a c → C a ≠ C c := by
  let A := (rest h).filter (fun a => b a = false)
  let B := (rest h).filter (fun a => b a = true)
  have sizeA : A.card = 2 := two g false
  have sizeB : B.card = 2 := two g true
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

theorem sync (g : Cubic h i) (P : Item n m → Finset ℕ)
    (room : BKWMixedTightRoom.Room h P) (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card)
    (safe : Robust h i P) :
    ∃ r s p q a, ∃ C : Fin n → ℕ, Good h P i r s p q a ∧
      (∀ u ∈ rest h, C u ∈ P (.inl u)) ∧
      (∀ u ∈ rest h, ∀ v ∈ rest h, linked G u v → C u ≠ C v) ∧
      (∀ u ∈ rest h, linked G (z h i) u → r ≠ C u) ∧
      ∀ u ∈ rest h, linked G (w h i) u → s ≠ C u := by
  obtain ⟨C,memC,ok⟩ := paint g P more
  obtain ⟨r,hr,avoidR⟩ := BKWTwoHighShore.unused (P (.inl (z h i)))
    ((rest h).filter (fun a => b a = false)) C (by rw [two g]; exact (room i).2.2.1)
  obtain ⟨s,hs,avoidS⟩ := BKWTwoHighShore.unused (P (.inl (w h i)))
    ((rest h).filter (fun a => b a = true)) C (by rw [two g]; exact (room i).2.2.2.1)
  obtain ⟨p,hp,q,hq,pr,qs,wide⟩ := safe r s
  obtain ⟨a,k⟩ := BKWMixedTightChoice.clique (cluster G (x i) (y i)) P
    (x := .inl (x i)) (y := .inl (y i))
    (by rw [cluster_card G (ne i),(mem i).2.2]) (by simp [cluster]) (by simp [cluster])
    (by simpa using ne i) (room i).2.2.2.2.2.2 (room i).1 (room i).2.1 r s p q wide
  refine ⟨r,s,p,q,a,C,⟨hr,hs,hp,hq,pr,qs,k⟩,memC,ok,?_,?_⟩
  · intro u hu l
    have d := h.side _ (mem_univ _) _ (mem_univ _) l
    rw [(colors h i).2.2.1] at d
    exact avoidR _ (mem_filter.mpr ⟨hu,by cases v : b u <;> simp [v] at d ⊢⟩)
  · intro u hu l
    have d := h.side _ (mem_univ _) _ (mem_univ _) l
    rw [(colors h i).2.2.2] at d
    exact avoidS _ (mem_filter.mpr ⟨hu,by cases v : b u <;> simp [v] at d ⊢⟩)

end MathPapers.Combinatorics.BKWMixedCubeVertices
