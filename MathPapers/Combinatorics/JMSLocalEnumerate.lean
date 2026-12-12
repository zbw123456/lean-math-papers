import MathPapers.Combinatorics.JMSBoundTheorem

/-! Finite enumeration for a deleted block of bounded size. -/
namespace MathPapers.Combinatorics.JMSLocalEnumerate
open Finset BKWSevenPaint
variable {n m : ℕ} {I : Type} [DecidableEq I]

def all (L : I → List ℕ) : List I → List (I → ℕ)
  | [] => [fun _ => 0]
  | i::is =>
    let tail := all L is
    (L i).flatMap fun c => tail.map fun f j => if j=i then c else f j

theorem cover (L : I → List ℕ) (xs : List I) (f : I → ℕ)
    (mem : ∀ i ∈ xs, f i ∈ L i) : ∃ g ∈ all L xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i xs ih =>
    obtain ⟨g,hg,eq⟩ := ih (fun j hj => mem j (List.mem_cons_of_mem _ hj))
    refine ⟨fun j => if j=i then f i else g j,List.mem_flatMap.mpr ?_,?_⟩
    · exact ⟨f i,mem i (by simp),List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    · intro j hj
      by_cases same : j=i
      · simp [same]
      · exact (if_neg same).trans (eq j ((List.mem_cons.mp hj).resolve_left same))

theorem length (L : I → List ℕ) (xs : List I) {q : ℕ} (width : ∀ i, (L i).length ≤ q) :
    (all L xs).length ≤ q^xs.length := by
  induction xs with
  | nil => simp [all]
  | cons i xs ih =>
    have bound (ys : List ℕ) :
        (ys.flatMap fun c => (all L xs).map fun f j => if j=i then c else f j).length =
          ys.length * (all L xs).length := by
      induction ys with
      | nil => simp
      | cons c ys h => simp [h,Nat.succ_mul,add_comm]
    rw [all,bound,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (width i) ih

def indices (D : Active n m) :=
  (((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) : List (Item n m)).filter
    (fun i => decide (i ∈ D))

theorem mem_indices (D : Active n m) (i) : i ∈ indices D ↔ i ∈ D := by
  cases i <;> simp [indices]

theorem size (D : Active n m) : (indices D).length = D.card := by
  have nd : (indices D).Nodup := by
    apply List.Nodup.filter
    apply List.nodup_append.mpr
    exact ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective,by simp [List.disjoint_iff_ne]⟩
  have eq : (indices D).toFinset = D := by ext; simp [mem_indices]
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)

theorem trials (D : Active n m) (L : Item n m → List ℕ) (small : D.card ≤ 5)
    {q : ℕ} (width : ∀ i, (L i).length ≤ q) : (all L (indices D)).length ≤ (q+1)^5 := by
  have le := length L (indices D) width
  rw [size] at le
  exact le.trans ((Nat.pow_le_pow_left (Nat.le_succ q) _).trans (Nat.pow_le_pow_right (by omega) small))

end MathPapers.Combinatorics.JMSLocalEnumerate
