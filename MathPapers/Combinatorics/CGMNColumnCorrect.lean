import MathPapers.Combinatorics.CGMNColumnAlgorithm

/-! The greedy nested-family assignment succeeds exactly when the
ordered triangle fits. The counter bounds oracle comparisons for all
inputs, including early failure. -/
namespace MathPapers.Combinatorics.CGMNColumnCorrect
open Finset CGMNColumnAlgorithm CGMNColumnSelection
variable {a t n : ℕ}

theorem fresh (G : Fin a → Finset (Fin t)) (h : n<a) (prev : Fin n → Fin t)
    (room : n+1≤(eligible G ⟨n,h⟩).card) :
    ∃ j,(first (probe G ⟨n,h⟩ prev) (List.finRange t)).1=some j := by
  let used := univ.image prev
  have size : used.card≤n := (card_image_le).trans (by simp)
  obtain ⟨j,hj,out⟩ := exists_mem_not_mem_of_card_lt_card (show used.card<(eligible G ⟨n,h⟩).card by omega)
  have ok := (probe_spec G ⟨n,h⟩ prev j).1.mpr ⟨hj,fun x eq => out (eq ▸ mem_image_of_mem prev (mem_univ x))⟩
  cases found : (first (probe G ⟨n,h⟩ prev) (List.finRange t)).1 with
  | none => exact Bool.noConfusion (ok.symm.trans (((first_spec ..).2.mp found) j (List.mem_finRange j)))
  | some j => exact ⟨j,rfl⟩

theorem sound (G : Fin a → Finset (Fin t)) (n : ℕ) (h : n≤a) (f : Fin n → Fin t)
    (found : (scan G n h).1=some f) : valid G h f := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [scan] at found
    cases prev : (scan G n (by omega)).1 with
    | none => simp [prev] at found
    | some old =>
      cases hit : (first (probe G ⟨n,h⟩ old) (List.finRange t)).1 with
      | none => simp [prev,hit] at found
      | some j =>
        simp only [prev,hit,Option.map,Option.some.injEq] at found
        subst f
        exact push_valid G h (ih _ _ prev) ((first_spec ..).1 j hit)

theorem complete (G : Fin a → Finset (Fin t)) (sizes : ∀ k : Fin a,k.val+1≤(eligible G k).card)
    (n : ℕ) (h : n≤a) : ∃ f,(scan G n h).1=some f := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨prev,found⟩ := ih (by omega)
    obtain ⟨j,hit⟩ := fresh G h prev (sizes ⟨n,h⟩)
    exact ⟨Fin.lastCases j prev,by simp only [scan,found,hit,Option.map]⟩

theorem decision (G : Fin a → Finset (Fin t)) :
    (scan G a le_rfl).1.isSome=true ↔ ∀ k : Fin a,k.val+1≤(eligible G k).card := by
  constructor
  · intro yes
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨inj,mem⟩ := sound G a le_rfl f found
    exact (nested_hall G).2 ⟨⟨f,inj⟩,mem⟩
  · intro sizes
    exact Option.isSome_iff_exists.mpr (complete G sizes a le_rfl)

theorem time (G : Fin a → Finset (Fin t)) (n : ℕ) (h : n≤a) :
    (scan G n h).2≤n*(t*(2*a+1)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have prev := ih (by omega)
    rw [scan,Nat.succ_mul]
    cases old : (scan G n (by omega)).1 with
    | none => exact prev.trans (Nat.le_add_right ..)
    | some f =>
      have bound := first_cost (probe G ⟨n,h⟩ f) (List.finRange t) (2*a)
        (fun j => ((probe_spec ..).2).trans (show a+n≤2*a by omega))
      simp only [List.length_finRange] at bound
      exact Nat.add_le_add prev bound

example : (scan (a:=2) (t:=4) (fun _ => {2,3}) 2 le_rfl).1.isSome := (decision _).2 (by decide)
example : (scan (a:=2) (t:=3) (fun _ => {2}) 2 le_rfl).1.isNone := by
  let G : Fin 2 → Finset (Fin 3) := fun _ => {2}
  have no := mt (decision G).1 (by decide : ¬∀ k : Fin 2,k.val+1≤(eligible G k).card)
  change (scan G 2 le_rfl).1.isNone=true
  cases h : (scan G 2 le_rfl).1 <;> simp_all

end MathPapers.Combinatorics.CGMNColumnCorrect
