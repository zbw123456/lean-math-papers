import MathPapers.Combinatorics.BKWElevenFiveTriangleSlots
import MathPapers.Combinatorics.BKWElevenFiveReduction

/-! The three edges of column zero in the last table go to three
different holes. Keep their mutual conflicts and restore the vertex last. -/
namespace MathPapers.Combinatorics.BKWElevenFiveFinal
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWRectangleSubgraphs BKWShannon BKWPartialHost
open BKWFiveOrbit BKWFiveNorm BKWElevenFiveDelta BKWElevenFiveTriangle
open BKWElevenFiveTriangleGrid BKWElevenFiveTriangleSlots BKWElevenFiveHosts
open BKWElevenFiveSplice (Tag)
open BKWElevenFiveSplice.Tag

def slot : Item 11 25 → Tag
  | .inl x => ![l 0,l 1,l 2,l 3,l 4,r 0,r 0,r 1,r 2,r 3,r 4] x
  | .inr z =>
    let p := (finProdFinEquiv.symm z : I × I)
    e p.1 (if p.1=4 then ![2,0,1,3,4] p.2 else if p.1=3 then Equiv.swap 0 1 p.2 else p.2)

def orig : Tag → Item 11 25
  | l x => .inl ⟨x.val,by omega⟩
  | r x => .inl ⟨x.val+6,by omega⟩
  | e x y => .inr (finProdFinEquiv (x,if x=4 then ![1,2,0,3,4] y else if x=3 then Equiv.swap 0 1 y else y))

def index (i : Fin 2) (j : Fin 3) : Cell → Item 11 25 :=
  let p : I → I := ![![2,1,3,4,0],![2,0,3,1,4],![2,4,3,0,1]] j
  let q : I → I := ![![0,3,1,2,4],![3,0,1,2,4]] i
  BKWFiveLists.slots (fun x => orig (l (p x))) (fun y => orig (r (q y))) (fun x y => orig (e (p x) (q y)))

theorem back : ∀ i j x, x≠.inl 5 → index i j (cell i j (slot x))=x := by decide

theorem room : ∀ i j u, high u < need 7 6 (index i j u) := by decide

theorem compat : ∀ x y, x≠.inl 5 → y≠.inl 5 → conflict (host 5) x y → clash (slot x) (slot y) := by decide

theorem last : mixedChoosable (host 5) 7 6 := by
  intro V E hv he
  obtain ⟨i,j,nz⟩ := some_test
  let S (u) := (lists V E (index i j u)).toFinset
  have large (u) : high u < (S u).card := by
    apply (room i j u).trans_le
    unfold S
    cases index i j u with
    | inl x => exact hv x
    | inr e => exact he e
  obtain ⟨f,mem,g⟩ := pick i j nz S large
  apply one_last (host 5) V E (.inl 5) (fun x => f (cell i j (slot x)))
  · constructor
    · intro x hx
      simpa only [S,back i j x (mem_erase.mp hx).1] using mem (cell i j (slot x))
    · exact fun x hx y hy rel => good i j f g _ _ (compat x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 rel)
  · exact lt_of_lt_of_le (by decide : (neighbors (host 5) univ (.inl 5)).card<7) (hv 5)

theorem mixed {n m : ℕ} (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (d : maxDegree G=5) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rw [d]
  exact BKWElevenFiveReduction.equivalence.mpr last n m G hs s bp ord d

end MathPapers.Combinatorics.BKWElevenFiveFinal
