import MathPapers.Combinatorics.JMSBoundSpokes

/-! Juvan–Mohar–Škrekovski, Theorem 3.1, pp. 187–188. -/
namespace MathPapers.Combinatorics.JMSBoundTheorem
open Finset BKWCut BKWShannon JMSBoundSpokes JMSBoundLabels JMSBoundSubcubic
variable {n m h : ℕ} {C : Type*}

theorem ordinary_cap (G : Multi n m) (host : Fin h → Fin n) (cap : Subcubic G host) :
    maxDegree G ≤ 3 := Finset.sup_le fun x _ => (Nat.le_add_right _ _).trans (cap x)

theorem mixed (G : Multi n m) (host : Fin h → Fin n) (cap : Subcubic G host)
    (V : Fin n → Finset C) (E : Fin m → Finset C) (H : Fin h → Finset C)
    (hv : ∀ i, 5 ≤ (V i).card) (he : ∀ i, 5 ≤ (E i).card) (hh : ∀ i, 4 ≤ (H i).card) :
    ∃ v c a, ConflictFree G V E v c ∧ Fit G host H v c a := by
  obtain ⟨v,c,ok⟩ := JMSBoundLabels.lift G (subcubic G (ordinary_cap G host cap)) V E hv he
  obtain ⟨a,good⟩ := fill G host cap H hh v c
  exact ⟨v,c,a,ok,good⟩

theorem theorem_3_1 (G : Multi n m) (host : Fin h → Fin n) (cap : Subcubic G host)
    (V : Fin n → Finset C) (E : Fin m → Finset C) (H : Fin h → Finset C)
    (hv : ∀ i, 5 ≤ (V i).card) (he : ∀ i, 5 ≤ (E i).card) (hh : ∀ i, 5 ≤ (H i).card) :
    ∃ v c a, ConflictFree G V E v c ∧ Fit G host H v c a :=
  mixed G host cap V E H hv he (fun i => (by decide : 4 ≤ 5).trans (hh i))

example : (fan (fun _ : Fin 3 => (0 : Fin 1)) 0).card = 3 := by decide
example : (fan (fun _ : Fin 0 => (0 : Fin 1)) 0).card = 0 := by decide

end MathPapers.Combinatorics.JMSBoundTheorem
