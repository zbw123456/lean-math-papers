import MathPapers.Combinatorics.BKWTheoremCCounterexamples
import MathPapers.Examples.BKWTotalColoring

namespace MathPapers.Examples.BKWSectionSeven

open MathPapers.Combinatorics BKWCut BKWVariableLists BKWTotalColoring BKWTotalTime
open MathPapers.Examples.BKWTotalColoring (check)
open BKWSevenChoice (palette)

def squareIsolate : Multi 5 4 := ⟨#v[0,1,2,3],#v[1,2,3,0],by decide⟩

-- The two branches use exact budgets, and raw duplicate colours are harmless.
#guard let V := #v[[0,1,1],[0,1],[0,1],[0,1],[8,9]]
       let E := palette 4 4
       check squareIsolate V E ((execute true squareIsolate V E).value)

def parallelPair : Multi 2 2 := ⟨#v[0,1],#v[1,0],by decide⟩
#guard check parallelPair (palette 2 2) (palette 2 5)
  (solve false parallelPair (palette 2 2) (palette 2 5))

-- Two copies of K4 with one subdivided edge apiece, joined at the new vertices.
def cubicBridge : Multi 10 15 :=
  ⟨#v[0,1,0,0,1,1,2,5,6,5,5,6,6,7,4],#v[4,4,2,3,2,3,3,9,9,7,8,7,8,8,9],by decide⟩
#guard (List.finRange 10).all (fun x => (star cubicBridge x).card == 3)
#guard check cubicBridge (palette 10 3) (palette 15 6)
  (solve false cubicBridge (palette 10 3) (palette 15 6))

def completeFour : Multi 4 6 := ⟨#v[0,0,0,1,1,2],#v[1,2,3,2,3,3],by decide⟩
def pentagon : Multi 5 5 := ⟨#v[0,1,2,3,4],#v[1,2,3,4,0],by decide⟩
#guard check completeFour (palette 4 6) (palette 6 6)
  (solve false completeFour (palette 4 6) (palette 6 6))
#guard check pentagon (palette 5 5) (palette 5 5) (solve false pentagon (palette 5 5) (palette 5 5))

/-- Uniform short vertex lists already prevent a total colouring on these
exceptions, independently of the size and contents of the edge lists. -/
theorem short_complete {n m : ℕ} (G : Multi n m) (cl : BKWVertexGraph.clique G Finset.univ)
    {k : ℕ} (short : k < n) (E : Input m ℕ) : ¬ ∃ w, totalLegal G (palette n k) E w := by
  rintro ⟨w,ok⟩
  let colours := Finset.univ.image w.1.get
  have inj : Set.InjOn w.1.get (Finset.univ : Finset (Fin n)) := by
    intro x hx y hy same
    by_contra ne
    exact ok.1.2 x y (cl x hx y hy ne) same
  have sub : colours ⊆ Finset.range k := by
    intro c hc
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc
    have := ok.1.1 x
    simpa [palette,Vector.get] using this
  have bound := Finset.card_le_card sub
  simp only [colours,Finset.card_image_of_injOn inj,Finset.card_univ,Fintype.card_fin,Finset.card_range] at bound
  omega

theorem short_odd_cycle {n m : ℕ} (G : Multi n m) (odd : BKWVertexGraph.oddCycle G Finset.univ)
    (E : Input m ℕ) : ¬ ∃ w, totalLegal G (palette n 2) E w := by
  rintro ⟨w,ok⟩
  apply odd.2
  refine ⟨fun x => decide (w.1.get x = 0),?_⟩
  intro x _ y _ adj same
  have low (z : Fin n) : w.1.get z < 2 := by simpa [palette,Vector.get] using ok.1.1 z
  have diff := ok.1.2 x y adj
  have eq : (w.1.get x = 0) ↔ (w.1.get y = 0) := decide_eq_decide.mp same
  have := low x
  have := low y
  omega

-- The D uniform bound also covers the isolated vertex and the empty graph.
#guard let G : Multi 1 0 := ⟨#v[],#v[],by decide⟩
       check G (palette 1 2) #v[] (solve false G (palette 1 2) #v[])
#guard let G : Multi 0 0 := ⟨#v[],#v[],by decide⟩
       check G #v[] #v[] (solve false G (#v[] : Input 0 ℕ) #v[])

-- K₂ at Δ=1 also explains the degree hypothesis of C.
example (E : Input 1 ℕ) : ¬ ∃ w, totalLegal
    (⟨#v[0],#v[1],by decide⟩ : Multi 2 1) (palette 2 1) E w := by
  apply short_complete _ _ (by decide)
  unfold BKWVertexGraph.clique
  decide

example (E : Input 6 ℕ) : ¬ ∃ w, totalLegal completeFour (palette 4 3) E w := by
  apply short_complete _ _ (by decide)
  unfold BKWVertexGraph.clique
  decide

example (E : Input 5 ℕ) : ¬ ∃ w, totalLegal pentagon (palette 5 2) E w := by
  apply short_odd_cycle
  constructor
  · decide
  · rintro ⟨b,h⟩
    have cycle : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
      intro a b c d e
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    apply cycle (b 0) (b 1) (b 2) (b 3) (b 4) <;> apply h <;> decide

-- c=0 and c=1 pad to the four-cycle. For c=2 the two shores of K₃,₃
-- each carry the three pairs drawn from the extra colours 3, 4, 5.
open BKWCounterPalettes BKWTheoremCCounterexamples BKWCompleteBipartite

#guard [side 0,side 1,side 2,side 3] == [2,2,3,10]
#guard row 0 ⟨1,by decide⟩ == [0,1] && row 1 ⟨1,by decide⟩ == [0,1,2]
#guard let rows := (List.finRange (side 2)).map (fun i => (row 2 i).toFinset)
       rows.toFinset == {({0,1,2,3,4} : Finset ℕ),{0,1,2,3,5},{0,1,2,4,5}}
#guard (List.finRange 6).all (fun x => (star (graph 3 3) x).card == 3)

example : ¬ ∃ w, totalLegal (graph 3 3) (vertices 2) (palette 9 3) w :=
  mixed_impossible 2

example : ¬ BKWSevenChoice.totalChoosable (graph 2 2) 3 := by
  simpa only [maximum] using uniform_failure 2 (by decide)

-- The nonempty-shore hypothesis in the uniform obstruction is necessary.
example : BKWSevenChoice.totalChoosable (graph 0 0) 1 := by
  intro V E _ _
  refine ⟨(#v[],#v[]),⟨(fun x => Fin.elim0 x),(fun x => Fin.elim0 x)⟩,
    ⟨(fun e => Fin.elim0 e),(fun e => Fin.elim0 e)⟩,(fun e => Fin.elim0 e)⟩

end MathPapers.Examples.BKWSectionSeven
