import MathPapers.Combinatorics.BKWMixedNine

/-! Extend a colouring on an induced endpoint table by a fixed list of
uncoloured objects. Each step checks the number of earlier conflicts. -/
namespace MathPapers.Combinatorics.BKWCubicTenPeel
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreSets BKWCoreCircuits BKWCubicSmallOrder
variable {n m : ℕ}

def passes (G : Multi n m) (v e : ℕ) (S : Active n m) : List (Item n m) → Bool
  | [] => decide (S=univ)
  | x :: xs =>
      decide (x∉S ∧ (neighbors G S x).card<BKWPartialHost.need v e x) &&
      passes G v e (insert x S) xs

def restore (G : Multi n m) (L : Item n m → List ℕ) (S : Active n m) (w : Table n m ℕ) :
    List (Item n m) → Table n m ℕ
  | [] => w
  | x :: xs => restore G L (insert x S) (fill G L S x w) xs

theorem restore_valid (G : Multi n m) (v e : ℕ) (L : Item n m → List ℕ)
    (room : ∀ i, BKWPartialHost.need v e i≤(L i).toFinset.card)
    (S : Active n m) (w : Table n m ℕ) (ok : valid G L S w) (xs)
    (check : passes G v e S xs) : valid G L univ (restore G L S w xs) := by
  induction xs generalizing S w with
  | nil =>
      have all : S=univ := of_decide_eq_true check
      exact all ▸ ok
  | cons x xs ih =>
      obtain ⟨step,later⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨fresh,lt⟩ := of_decide_eq_true step
      exact ih (insert x S) (fill G L S x w)
        (extend G L S x w ok fresh (lt.trans_le (room x))) later

theorem peel (G : Multi n m) (S : Nodes n) (v e : ℕ) (xs : List (Item n m))
    (check : passes G v e (active G S) xs) (old : mixedChoosable (induced G S) v e) :
    mixedChoosable G v e := by
  intro V E hv he
  obtain ⟨⟨a,b⟩,ok⟩ := old (takeInput S V) (takeInput (rows G S) E)
    (fun x => by simpa using hv (embed S x)) (fun x => by simpa using he (embed (rows G S) x))
  have room (i) : BKWPartialHost.need v e i≤(lists V E i).toFinset.card := by
    cases i with
    | inl i => exact hv i
    | inr i => exact he i
  have good := restore_valid G v e (lists V E) room _ _ (seed_valid G S V E a b ok) xs check
  obtain ⟨a',b',_,_,legal⟩ := BKWTheoremSeven.total_result G V E _ (by simpa [BKWTheoremSeven.start] using good)
  exact ⟨(a',b'),legal⟩

theorem from_eight (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (S : Nodes n) (ord : size S≤8) (xs)
    (check : passes G 5 4 (active G S) xs) : mixedChoosable G 5 4 := by
  apply peel G S 5 4 xs check
  have h := (BKWSmallComponents.induced_cap G S).trans cap
  apply BKWCubicNineOrder.subcubic (induced G S) (induced_simple G S hs) (s ∘ embed S)
    (induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) h
  omega

end MathPapers.Combinatorics.BKWCubicTenPeel
