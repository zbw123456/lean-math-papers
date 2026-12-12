import MathPapers.Combinatorics.JMSPasteConflicts

/-! A five-list partial colouring outside a shortest cubic cycle always extends. -/
namespace MathPapers.Combinatorics.JMSPasteFill
open Finset JMSRingShortest JMSRingFrame JMSRingRows JMSCyclePolynomial BKWCut
  BKWSevenPaint JMSPasteLayout JMSPatternBudget JMSCycleGrid JMSPasteExternal
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)
  (L : Item n m → List ℕ) (w : Table n m ℕ)

def choices (a : Fin 3) (i : Circ k) := (free G L (deleted F)ᶜ w (item F (i,a))).toFinset

theorem budget (supply : ∀ i, 5 ≤ (L i).toFinset.card) :
    (∀ i, 4 ≤ (choices F L w 0 i).card) ∧ (∀ i, 5 ≤ (choices F L w 1 i).card) ∧
    Budget F.z (choices F L w 2) := by
  have room (i) := (supply i).trans (free_card G L (deleted F)ᶜ w i)
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have := room (.inl (F.v i))
    have := vertex_count F i
    change 4 ≤ (free G L (deleted F)ᶜ w (.inl (F.v i))).toFinset.card
    omega
  · have := room (.inr (F.e i))
    rw [rim_count,add_zero] at this
    exact this
  · have := room (.inr (F.t i))
    have := spoke_count F i
    change _ ≤ (free G L (deleted F)ᶜ w (.inr (F.t i))).toFinset.card
    omega

theorem extend (supply : ∀ i, 5 ≤ (L i).toFinset.card) (validOutside : valid G L (deleted F)ᶜ w) :
    ∃ v, valid G L univ v := by
  obtain ⟨a,b,c⟩ := budget F L w supply
  obtain ⟨f,mem,ok,extra⟩ := JMSPatternColor.frame_color F _ _ _ a b c
  let g := f ∘ Function.invFun (item F)
  have read (p) : g (item F p) = f p := congrArg f (Function.leftInverse_invFun (inj F) p)
  apply BKWCrownBundlePaste.paste G L (deleted F) w validOutside g
  · intro x hx
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hx
    rw [read]
    fin_cases t
    · exact (mem i).1
    · exact (mem i).2.1
    · exact (mem i).2.2
  · intro x hx y hy link
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    rw [read,read]
    exact JMSPasteConflicts.proper F ok extra p q link

end MathPapers.Combinatorics.JMSPasteFill
