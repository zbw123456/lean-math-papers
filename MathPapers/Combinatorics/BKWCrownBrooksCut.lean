import MathPapers.Combinatorics.BKWCrownEdge

/-! A connected endpoint graph has a connected total conflict graph after deleting any one item. -/
namespace MathPapers.Combinatorics.BKWCrownBrooksCut
open Finset BKWCut BKWSevenPaint BKWVertexGraph
variable {n m : ℕ}

def hits (G : Multi n m) (x : Fin n) : Item n m → Prop
  | .inl y => x = y
  | .inr e => incident G x e

theorem same_star (G : Multi n m) {x : Fin n} {a b : Item n m}
    (ha : hits G x a) (hb : hits G x b) (ne : a ≠ b) : conflict G a b := by
  rcases a with v|e <;> rcases b with w|f <;> simp only [hits,conflict] at *
  · exact (ne (congrArg Sum.inl (ha.symm.trans hb))).elim
  · exact ha ▸ hb
  · exact hb ▸ ha
  · refine ⟨fun eq => ne (congrArg Sum.inr eq),?_⟩
    rcases ha with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb

theorem closed_all (G : Multi n m) (con : connected G univ) (z : Item n m)
    (S : Active n m) (ne : S.Nonempty)
    (closed : ∀ a ∈ S, ∀ b, b ≠ z → conflict G a b → b ∈ S) :
    ∀ a, a ≠ z → a ∈ S := by
  classical
  let P (x : Fin n) := ∃ i ∈ S, hits G x i
  have inside {x i} (hx : P x) (hi : hits G x i) (nz : i ≠ z) : i ∈ S := by
    obtain ⟨j,hj,h⟩ := hx
    by_cases eq : j=i
    · exact eq ▸ hj
    exact closed _ hj _ nz (same_star G h hi eq)
  have non : (univ.filter P).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    cases i with
    | inl v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,_,hi,rfl⟩⟩
    | inr e => exact ⟨G.first.get e,mem_filter.mpr ⟨mem_univ _,_,hi,Or.inl rfl⟩⟩
  have all : univ.filter P = univ := by
    by_contra proper
    obtain ⟨x,hx,y,_,out,link⟩ := con _ (subset_univ _) non proper
    apply out
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have px := (mem_filter.mp hx).2
    obtain ⟨e,he⟩ := link
    by_cases eq : Sum.inr e = z
    · subst z
      have xx := inside px (i := .inl x) rfl (by simp)
      exact ⟨.inl y,closed _ xx _ (by simp) ⟨e,he⟩,rfl⟩
    · have a : incident G x e := he.imp (fun t => t.1.symm) (fun t => t.2.symm)
      have b : incident G y e := he.symm.imp (fun t => t.1.symm) (fun t => t.2.symm)
      exact ⟨.inr e,inside px a eq,b⟩
  have cover (x) : P x := (mem_filter.mp (show x ∈ univ.filter P by rw [all]; simp)).2
  rintro (v|e) h
  · exact inside (cover v) rfl h
  · exact inside (cover (G.first.get e)) (Or.inl rfl) h

end MathPapers.Combinatorics.BKWCrownBrooksCut
