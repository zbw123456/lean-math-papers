import MathPapers.Combinatorics.BKWCrownCatalogue

/-! The row and column permutation signs are products over the ten ordered
index pairs. This description uses just the entries of a raw grid. -/
namespace MathPapers.Combinatorics.BKWCrownLatinSign

open BKWCrownLatin BKWCrownCatalogue Finset
open scoped BigOperators

def inversionSign (r : I → I) : ℤˣ :=
  ∏ j, ∏ i ∈ Iio j, if r i < r j then 1 else -1

def score (b : Grid) : ℤˣ :=
  (∏ i : I, inversionSign (read b i)) * ∏ j : I, inversionSign (fun i => read b i j)

theorem score_encode (a : Idempotent) : score (encode a.val.val) = squareSign a := by
  simp only [score, read_encode, squareSign, BKWLatinSign.sign]
  congr 1
  · exact prod_congr rfl fun i _ => (BKWLatinBorder.rowPerm a.val i).sign_eq_prod_prod_Iio.symm
  · exact prod_congr rfl fun j _ => (BKWLatinBorder.colPerm a.val j).sign_eq_prod_prod_Iio.symm

theorem sum_over_grid {A M : Type} [Fintype A] [AddCommMonoid M]
    (s : Finset Grid) (g : A → Grid) (f : Grid → M)
    (to_mem : ∀ a, g a ∈ s) (inj : Function.Injective g)
    (surj : ∀ b ∈ s, ∃ a, g a = b) :
    (∑ a, f (g a)) = ∑ b ∈ s, f b := by
  refine sum_bij (fun a _ => g a) (fun a _ => to_mem a)
    (fun _ _ _ _ eq => inj eq) ?_ (fun _ _ => rfl)
  intro b hb
  obtain ⟨a, ha⟩ := surj b hb
  exact ⟨a, mem_univ _, ha⟩

theorem score_sum {M : Type} [AddCommMonoid M] (f : ℤˣ → M)
    (h : ∀ b ∈ squares, valid b) :
    (∑ a : Idempotent, f (squareSign a)) = ∑ b ∈ squares.toFinset, f (score b) := by
  refine Eq.trans (sum_congr rfl fun a _ => congrArg f (score_encode a).symm) ?_
  apply sum_over_grid squares.toFinset (fun a : Idempotent => encode a.val.val)
    (fun b => f (score b)) (fun a => List.mem_toFinset.mpr (encode_mem a))
  · intro a a' eq
    apply Subtype.ext
    apply Subtype.ext
    simpa only [read_encode] using congrArg read eq
  · intro b hb
    have ok := h b (List.mem_toFinset.mp hb)
    exact ⟨decode b ok, ok.1⟩

theorem indicator_card {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    Fintype.card {a // p a} = ∑ a, if p a then (1 : ℕ) else 0 := by
  classical
  rw [←Finset.sum_filter, Finset.sum_subtype (F := inferInstanceAs (Fintype (Subtype p))) (p := p) _ (fun _ => by simp)]
  simp

theorem count_sign (u : ℤˣ) (h : ∀ b ∈ squares, valid b) :
    Fintype.card {a : Idempotent // squareSign a = u} =
      ∑ b ∈ squares.toFinset, if score b = u then 1 else 0 :=
  (indicator_card (fun a : Idempotent => squareSign a = u)).trans
    (score_sum (fun w => if w = u then (1 : ℕ) else 0) h)

end MathPapers.Combinatorics.BKWCrownLatinSign
