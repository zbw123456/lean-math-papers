import MathPapers.Combinatorics.BKWCrownCoreExamples
import MathPapers.Combinatorics.BKWForestSharp

/-! Ordinary palettes commute with restriction to the simple-support core. -/
namespace MathPapers.Combinatorics.BKWCrownNumbersPalette
open Finset BKWCut BKWSevenChoice BKWShannon BKWForestBundles BKWForestSharp
  BKWCoreTransfer BKWCoreInduced BKWCoreSets BKWCrownCoreLeaf BKWCrownCoreTransfer
  BKWNineRestriction BKWVertexGraph CGMNReplacementBounds
variable {n m k l : ℕ}

theorem palette_restrict (S : Nodes n) (k : ℕ) :
    takeInput S (palette n k) = palette (size S) k := by
  apply Vector.ext
  intro i hi
  change (takeInput S _).get ⟨i,hi⟩ = _
  rw [take_get]
  simp [palette,Vector.get]

theorem ordinary_induced (G : Multi n m) (S : Nodes n) (h : ordinaryColorable G k) :
    ordinaryColorable (induced G S) k := by
  obtain ⟨⟨a,b⟩,ok⟩ := h
  exact ⟨_,by simpa only [palette_restrict] using legal_restrict G S _ _ a b ok⟩

theorem ordinary_lift (G : Multi n m) (cap : maxDegree G ≤ k) (room : Reserve G k)
    (h : ordinaryColorable (graph G) (k+1)) : ordinaryColorable G (k+1) := by
  obtain ⟨⟨a,b⟩,ok⟩ := h
  obtain ⟨u,v,_,good,_⟩ := solve_uniform G (palette n (k+1)) (palette m (k+1)) a b cap room
    (by simp [palette_get]) (by simp [palette_get]) (by simpa only [palette_restrict] using ok)
  exact ⟨(u,v),good⟩

theorem ordinary_mono (G : Multi n m) (h : ordinaryColorable G k) (le : k ≤ l) :
    ordinaryColorable G l := by
  obtain ⟨⟨a,b⟩,⟨⟨v,p⟩,⟨e,q⟩,r⟩⟩ := h
  refine ⟨(a,b),⟨fun x => ?_,p⟩,⟨fun f => ?_,q⟩,r⟩
  · have hx := v x
    simp [palette,Vector.get] at hx ⊢
    exact lt_of_lt_of_le hx le
  · have hf := e f
    simp [palette,Vector.get] at hf ⊢
    exact lt_of_lt_of_le hf le

theorem lists_mono (G : Multi n m) (h : totalChoosable G k) (le : k ≤ l) :
    totalChoosable G l :=
  fun V E hv he => h V E (fun x => le.trans (hv x)) (fun e => le.trans (he e))

theorem cap_room (G : Multi n m) (vertices : 0 < n) (bound : number G ≤ k) :
    ∃ D, k = D+1 ∧ maxDegree G ≤ D ∧ Reserve G D := by
  unfold number at bound
  rw [if_neg vertices.ne'] at bound
  by_cases zero : m = 0
  · subst m
    rw [if_pos rfl] at bound
    refine ⟨k-1,by omega,?_,?_⟩
    · exact Finset.sup_le fun v _ => (Finset.card_le_univ (BKWCut.star G v)).trans (by simp)
    · rintro x y ⟨e,_⟩
      exact Fin.elim0 e
  rw [if_neg zero] at bound
  have cap : maxDegree G+1 ≤ k := by split at bound <;> omega
  refine ⟨k-1,by omega,by omega,?_⟩
  intro x y h
  have le := bundle_le G x y
  have ne : x ≠ y := by rintro rfl; exact no_self G x h
  by_cases big : MaxBundle G
  · rw [if_pos big] at bound
    omega
  · have neq : (bundle G x y).card ≠ maxDegree G := fun eq => big ⟨x,y,ne,eq⟩
    omega

end MathPapers.Combinatorics.BKWCrownNumbersPalette
