import MathPapers.Combinatorics.BKWSevenPeel
import MathPapers.Combinatorics.BKWSevenDensity

/-! The two shores and the pruning invariant behind (5)–(7).
Neighbour vertices and incident edge rows are counted separately. -/
namespace MathPapers.Combinatorics.BKWSevenAlternator
open Finset BKWCut BKWSevenPaint BKWSevenState BKWSevenPeel
variable {n m : ℕ}

def low (G : Multi n m) (A : Finset (Fin m)) (d : ℕ) := (support G A).filter fun x => degree G A x ≤ d

def excess (G : Multi n m) (A : Finset (Fin m)) (N d : ℕ) (x) := degree G A x+d-N

def high (G : Multi n m) (A : Finset (Fin m)) (N d : ℕ) :=
  Finset.univ.filter fun x => 0 < excess G A N d x

def inside (G : Multi n m) (A : Finset (Fin m)) (d : ℕ) (W : Finset (Fin n)) :=
  (low G A d).filter fun x => ∀ e ∈ incidentRows G A x, opposite G x e ∈ W

def rows (G : Multi n m) (A : Finset (Fin m)) (U : Finset (Fin n)) :=
  A.filter fun e => G.first.get e ∈ U ∨ G.second.get e ∈ U

theorem ends (G : Multi n m) {x e} (inc : incident G x e) :
    (x=G.first.get e ∧ opposite G x e=G.second.get e) ∨ (x=G.second.get e ∧ opposite G x e=G.first.get e) := by
  rcases inc with rfl|rfl <;> simp [opposite,G.distinct e]

theorem reverse_end (G : Multi n m) {x e} (inc : incident G x e) :
    incident G (opposite G x e) e ∧ opposite G (opposite G x e) e = x := by
  rcases inc with rfl|rfl <;> simp [opposite,incident,G.distinct e,(G.distinct e).symm]

theorem separation (G : Multi n m) (A : Finset (Fin m)) {N d} (half : 2*d ≤ N)
    {W : Finset (Fin n)} (sub : W ⊆ high G A N d) {x} (hx : x ∈ inside G A d W) : x ∉ W := by
  intro xw
  have sm := (mem_filter.mp (mem_filter.mp hx).1).2
  have lg := (mem_filter.mp (sub xw)).2
  unfold excess at lg; omega

theorem shores (G : Multi n m) (A : Finset (Fin m)) (d) (W : Finset (Fin n)) {e}
    (mem : e ∈ rows G A (inside G A d W)) :
    (G.first.get e ∈ inside G A d W ∧ G.second.get e ∈ W) ∨
    (G.second.get e ∈ inside G A d W ∧ G.first.get e ∈ W) := by
  obtain ⟨ea,h|h⟩ := mem_filter.mp mem
  · have other := (mem_filter.mp h).2 e (mem_filter.mpr ⟨ea,Or.inl rfl⟩)
    exact Or.inl ⟨h,by simpa [opposite] using other⟩
  · have other := (mem_filter.mp h).2 e (mem_filter.mpr ⟨ea,Or.inr rfl⟩)
    exact Or.inr ⟨h,by simpa [opposite,G.distinct e] using other⟩

theorem full_rows (G : Multi n m) (A : Finset (Fin m)) {U : Finset (Fin n)} {x} (hx : x ∈ U) :
    incidentRows G (rows G A U) x = incidentRows G A x := by
  ext e
  constructor
  · intro h; obtain ⟨r,i⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨(mem_filter.mp r).1,i⟩
  · intro h
    obtain ⟨a,i⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by rcases i with rfl|rfl <;> simp [hx]⟩,i⟩

theorem full_high {G : Multi n m} {L : Item n m → List C} [DecidableEq C] {S : Active n m} {D k d eps : ℕ}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    (half : 2*d+eps ≤ D+k) (none : first G L S = Option.none) :
    inside G (edges S) d (high G (edges S) (D+k) d) = low G (edges S) d := by
  apply Subset.antisymm (filter_subset ..)
  intro x hx
  refine mem_filter.mpr ⟨hx,fun e he => ?_⟩
  obtain ⟨row,inc⟩ := (mem_rows ..).mp he
  have small := (mem_filter.mp hx).2
  have pair : D+k < degree G (edges S) x + degree G (edges S) (opposite G x e) := by
    by_contra! h
    obtain ⟨t,ht⟩ := light pres md budget row (ends G inc) (by omega) h
    exact absent none _ ht
  apply mem_filter.mpr; unfold excess; exact ⟨mem_univ _,by omega⟩

theorem inside_mono (G : Multi n m) (A : Finset (Fin m)) (d) {W W' : Finset (Fin n)} (sub : W ⊆ W') :
    inside G A d W ⊆ inside G A d W' := by
  intro x hx
  obtain ⟨lo,all⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨lo,fun e he => sub (all e he)⟩

/-- Deleting a high vertex can lose at most the number of incident rows of F,
even if several of those rows join the very same low vertex to it. -/
theorem loss (G : Multi n m) (A : Finset (Fin m)) (d) (W : Finset (Fin n)) (w) :
    (inside G A d W).card ≤ (inside G A d (W.erase w)).card +
      degree G (rows G A (inside G A d W)) w := by
  let U := inside G A d W
  let U' := inside G A d (W.erase w)
  let R := incidentRows G (rows G A U) w
  have sub : U ⊆ U' ∪ R.image (fun e => opposite G w e) := by
    intro x hx
    by_cases keep : x ∈ U'
    · exact mem_union_left _ keep
    · obtain ⟨lo,all⟩ := mem_filter.mp hx
      have ex : ∃ e ∈ incidentRows G A x, opposite G x e=w := by
        by_contra! miss
        exact keep (mem_filter.mpr ⟨lo,fun e he => mem_erase.mpr ⟨miss e he,all e he⟩⟩)
      obtain ⟨e,he,rfl⟩ := ex
      obtain ⟨ea,inc⟩ := mem_filter.mp he
      obtain ⟨rev,back⟩ := reverse_end G inc
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr
        ⟨ea,by rcases inc with rfl|rfl <;> simp [hx]⟩,rev⟩,back⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem singleton_rows (G : Multi n m) (A : Finset (Fin m)) {N d} (half : 2*d ≤ N) (w)
    (sub : {w} ⊆ high G A N d) (minimum : ∀ x ∈ support G A, 2 ≤ degree G A x) :
    2*(inside G A d {w}).card ≤ degree G (rows G A (inside G A d {w})) w := by
  let U := inside G A d {w}
  let B := rows G A U
  have inc : ∀ e ∈ B, incident G w e := by
    intro e he
    rcases shores G A d {w} he with h|h
    · exact Or.inr (mem_singleton.mp h.2).symm
    · exact Or.inl (mem_singleton.mp h.2).symm
  have all : incidentRows G B w = B := filter_true_of_mem inc
  let owner (e : Fin m) := if G.first.get e ∈ U then G.first.get e else G.second.get e
  have maps : B.toSet.MapsTo owner U := by
    intro e he
    rcases (mem_filter.mp he).2 with h|h
    · simp [owner,h]
    · dsimp [owner]; split <;> assumption
  have count := card_eq_sum_card_fiberwise maps
  have bound : ∀ x ∈ U, degree G A x ≤ (B.filter fun e => owner e=x).card := by
    intro x hx; apply card_le_card
    intro e he
    have row : e ∈ B := (mem_filter.mp ((full_rows G A hx).symm ▸ he)).1
    obtain ⟨ea,i⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨row,?_⟩
    rcases i with rfl|rfl
    · simp [owner,hx]
    · have h := (mem_filter.mp hx).2 e (mem_filter.mpr ⟨ea,Or.inr rfl⟩)
      have same : G.first.get e = w := mem_singleton.mp (by simpa [opposite,G.distinct e] using h)
      have miss : G.first.get e ∉ U := fun hit => separation G A half sub hit (mem_singleton.mpr same)
      simp [owner,miss]
  change 2*U.card ≤ (incidentRows G B w).card
  rw [all,count]
  simpa [Nat.mul_comm] using sum_le_sum (s := U) (f := fun _ => 2)
    (fun x hx => (minimum x (mem_filter.mp (mem_filter.mp hx).1).1).trans (bound x hx))

end MathPapers.Combinatorics.BKWSevenAlternator
