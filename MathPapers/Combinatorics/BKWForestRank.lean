import MathPapers.Combinatorics.BKWForestLeaves

/-! Give the last rank to the first leaf in the current vertex set and
recurse. Reading the ranks in increasing order puts each parent before
its children and gives every vertex at most one earlier neighbour. -/
namespace MathPapers.Combinatorics.BKWForestRank

open Finset BKWCut BKWVertexGraph BKWForestLeaves
variable {n m : ℕ}

def leaf? (G : Multi n m) (S : Nodes n) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide (v ∈ S ∧ (nbr G S v).card ≤ 1)

theorem picked {G : Multi n m} {S : Nodes n} {a : Fin n} (h : leaf? G S = some a) :
    a ∈ S ∧ (nbr G S a).card ≤ 1 :=
  of_decide_eq_true (List.find?_some (p := fun v => decide (v ∈ S ∧ (nbr G S v).card ≤ 1)) h)

theorem pick_exists (G : Multi n m) (forest : IsForest G) (S : Nodes n) (nonempty : S.Nonempty) :
    ∃ a, leaf? G S = some a := by
  obtain ⟨v,hv,small⟩ := exists_leaf G forest S nonempty
  cases h : leaf? G S with
  | none => exact False.elim (List.find?_eq_none.mp h v (List.mem_finRange v) (decide_eq_true ⟨hv,small⟩))
  | some a => exact ⟨a,rfl⟩

def rankOn (G : Multi n m) : ℕ → Nodes n → Fin n → ℕ
  | 0,_,_ => 0
  | k+1,S,v => match leaf? G S with
    | none => 0
    | some a => if v = a then S.card else rankOn G k (S.erase a) v

structure Ranked (G : Multi n m) (S : Nodes n) (r : Fin n → ℕ) : Prop where
  bound : ∀ x ∈ S, r x ≤ S.card
  injective : Set.InjOn r S
  unique : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, linked G x y → linked G x z →
    r y < r x → r z < r x → y = z

theorem ranked (G : Multi n m) (forest : IsForest G) (k : ℕ) (S : Nodes n) (fuel : S.card ≤ k) :
    Ranked G S (rankOn G k S) := by
  induction k generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    exact ⟨by simp,by simp,by simp⟩
  | succ k ih =>
    by_cases nonempty : S.Nonempty
    · obtain ⟨a,pick⟩ := pick_exists G forest S nonempty
      obtain ⟨ha,leaf⟩ := picked pick
      have count := card_erase_add_one ha
      have old := ih (S.erase a) (by omega)
      have low (x) (hx : x ∈ S.erase a) : rankOn G k (S.erase a) x < S.card := by
        have := old.bound x hx
        omega
      have at_new : rankOn G (k+1) S a = S.card := by simp [rankOn,pick]
      have at_old (x) (hx : x ∈ S.erase a) : rankOn G (k+1) S x = rankOn G k (S.erase a) x := by
        simp [rankOn,pick,(mem_erase.mp hx).1]
      refine ⟨?_,?_,?_⟩
      · intro x hx
        by_cases eq : x=a
        · simp only [eq,at_new,le_refl]
        · have hs := mem_erase.mpr ⟨eq,hx⟩
          exact (at_old x hs).trans_le (low x hs).le
      · intro x hx y hy eq
        by_cases xa : x=a <;> by_cases ya : y=a
        · exact xa.trans ya.symm
        · have ys := mem_erase.mpr ⟨ya,hy⟩
          rw [xa,at_new,at_old y ys] at eq
          exact ((low y ys).ne' eq).elim
        · have xs := mem_erase.mpr ⟨xa,hx⟩
          rw [ya,at_new,at_old x xs] at eq
          exact ((low x xs).ne eq).elim
        · have xs := mem_erase.mpr ⟨xa,hx⟩
          have ys := mem_erase.mpr ⟨ya,hy⟩
          exact old.injective xs ys ((at_old x xs).symm.trans (eq.trans (at_old y ys)))
      · intro x hx y hy z hz xy xz ybefore zbefore
        by_cases xa : x=a
        · subst x
          exact card_le_one.mp leaf y (mem_filter.mpr ⟨hy,xy⟩) z (mem_filter.mpr ⟨hz,xz⟩)
        · have xs := mem_erase.mpr ⟨xa,hx⟩
          have nearOld (v) (hv : v ∈ S) (before : rankOn G (k+1) S v < rankOn G (k+1) S x) :
              v ∈ S.erase a := by
            refine mem_erase.mpr ⟨?_,hv⟩
            intro eq
            rw [eq,at_new,at_old x xs] at before
            exact (low x xs).asymm before
          have ys := nearOld y hy ybefore
          have zs := nearOld z hz zbefore
          exact old.unique x xs y ys z zs xy xz (by rwa [←at_old y ys,←at_old x xs])
            (by rwa [←at_old z zs,←at_old x xs])
    · have eq := not_nonempty_iff_eq_empty.mp nonempty
      subst S
      exact ⟨by simp,by simp,by simp⟩

def rank (G : Multi n m) := rankOn G n univ

theorem rank_bound (G : Multi n m) (forest : IsForest G) (x) : rank G x ≤ n := by
  simpa only [rank,card_univ,Fintype.card_fin] using
    (ranked G forest n univ (by simp)).bound x (mem_univ _)

theorem rank_injective (G : Multi n m) (forest : IsForest G) : Function.Injective (rank G) :=
  fun _ _ eq => (ranked G forest n univ (by simp)).injective (mem_univ _) (mem_univ _) eq

theorem unique_parent (G : Multi n m) (forest : IsForest G) (x y z : Fin n)
    (xy : linked G x y) (xz : linked G x z) (yr : rank G y < rank G x)
    (zr : rank G z < rank G x) : y = z :=
  (ranked G forest n univ (by simp)).unique x (mem_univ _) y (mem_univ _) z (mem_univ _) xy xz yr zr

end MathPapers.Combinatorics.BKWForestRank
