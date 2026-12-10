import MathPapers.Combinatorics.ERTTotal
import MathPapers.Combinatorics.BKWCompleteBipartite

/-! Exact two-choosability threshold of the vertex lists of K₂,ₜ, and the
stronger local BKW edge budget on K₂,₃. -/
namespace MathPapers.Combinatorics.ERTTwoByMany

open Finset ERTCoreLists BKWCompleteBipartite BKWVertexGraph
open BKWShannon BKWTotalColoring

def slot (t : ℕ) : Fin (2+t) → ERTTheta.Point 1 :=
  Fin.addCases (fun i => .inl (if i=0 then 0 else 2))
    (fun j => if j.val=0 then .inl 1 else .inr (decide (2 ≤ j.val)))

theorem small_layout (t : ℕ) (small : t ≤ 3) : Function.Injective (slot t) ∧
    ∀ x y, linked (graph 2 t) x y → (ERTTheta.theta 1).Adj (slot t x) (slot t y) := by
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem two_small (t : ℕ) (h : t ≤ 3) : twoOn (graph 2 t) univ := by
  obtain ⟨inj,edges⟩ := small_layout t h
  let f : (univ : Finset (Fin (2+t))) ↪ Σ _ : Unit, ERTTheta.Point 1 :=
    ⟨fun x => ⟨(),slot t x.val⟩,fun _ _ eq => Subtype.ext (inj (congrArg (fun p : Σ _ : Unit, ERTTheta.Point 1 => p.2) eq))⟩
  apply theta_components _ _ (fun _ : Unit => 1) (fun _ => (by decide : (1+1)%2=0)) f
  intro x y edge
  exact ⟨(),_,_,rfl,rfl,edges _ _ edge⟩

def rowList (i : Fin 2) : Finset ℕ := {2*i.val,2*i.val+1}

def colList {t : ℕ} (j : Fin t) : Finset ℕ := {j.val/2%2,2+j.val%2}

def lists (t : ℕ) : Fin (2+t) → Finset ℕ := Fin.addCases rowList colList

theorem lists_size (t : ℕ) (v : Fin (2+t)) : (lists t v).card = 2 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) v
  · simp [lists,rowList,show 2*i.val ≠ 2*i.val+1 by omega]
  · have ne : j.val/2%2 ≠ 2+j.val%2 := by omega
    simp [lists,colList,ne]

theorem four_obstruction (t : ℕ) (four : 4 ≤ t) : ¬twoOn (graph 2 t) univ := by
  intro ok
  obtain ⟨c,mem,proper⟩ := ok (lists t) (fun x _ => (lists_size t x).ge)
  let a := c (left t (0 : Fin 2))
  let b := c (left t (1 : Fin 2))
  have ha : a=0 ∨ a=1 := by simpa [lists,left,rowList,a] using mem (left t (0 : Fin 2)) (mem_univ _)
  have hb : b=2 ∨ b=3 := by simpa [lists,left,rowList,b] using mem (left t (1 : Fin 2)) (mem_univ _)
  let j : Fin t := ⟨2*a+(b-2),by omega⟩
  have fst : j.val/2%2=a := by dsimp [j]; omega
  have snd : 2+j.val%2=b := by dsimp [j]; omega
  have bad : c (right 2 j) = a ∨ c (right 2 j) = b := by
    simpa [lists,right,colList,fst,snd] using mem (right 2 j) (mem_univ _)
  exact bad.elim (fun h => proper _ (mem_univ _) _ (mem_univ _) (cross_linked (0 : Fin 2) j) h.symm)
    (fun h => proper _ (mem_univ _) _ (mem_univ _) (cross_linked (1 : Fin 2) j) h.symm)

theorem iff_three (t : ℕ) : twoOn (graph 2 t) univ ↔ t ≤ 3 :=
  ⟨fun h => by_contra fun ng => four_obstruction _ (by omega) h, two_small t⟩

theorem five_three : BKWSectionSevenQuestions.mixedChoosable (graph 2 3) 5 3 := by
  have bound : maxDegree (graph 2 3)=3 := by decide
  have ok := ERTTotal.core_budget (graph 2 3) ((core_iff _).mpr (two_small _ (by decide)))
  simpa only [bound] using ok

end MathPapers.Combinatorics.ERTTwoByMany
