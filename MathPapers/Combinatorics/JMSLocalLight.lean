import MathPapers.Combinatorics.JMSLocalPaint

/-! Restore one edge and then its endpoint of degree at most two. -/
namespace MathPapers.Combinatorics.JMSLocalLight
open Finset BKWCut BKWSevenPaint BKWSevenState BKWShannon BKWForestBundles
variable {n m : ℕ}

def kept (x : Fin n) (e : Fin m) : Active n m := (univ.erase (.inl x)).erase (.inr e)

theorem hold (G : Multi n m) {x e} (hit : incident G x e) : held G (kept x e) :=
  held_edge G _ (held_vertex G univ (fun _ _ _ => mem_univ _) x) hit (not_mem_erase _ _)

theorem smaller (x : Fin n) (e : Fin m) : edges (kept x e) ≠ univ := by
  intro eq
  have he : e ∈ edges (kept x e) := by rw [eq]; exact mem_univ _
  simp [edges,kept] at he

def add (G : Multi n m) (L : Item n m → List ℕ) (S : Active n m) (i) (w : Table n m ℕ) :=
  fill G L (S.erase i) i w

theorem restore (G : Multi n m) (L : Item n m → List ℕ) (S : Active n m) {i}
    (mem : i ∈ S) (slack : (neighbors G S i).card < (L i).toFinset.card)
    (w : Table n m ℕ) (good : valid G L (S.erase i) w) : valid G L S (add G L S i w) := by
  have sub : neighbors G (S.erase i) i ⊆ neighbors G S i :=
    filter_subset_filter _ (erase_subset ..)
  have ex := extend G L (S.erase i) i w good (not_mem_erase _ _)
    (lt_of_le_of_lt (card_le_card sub) slack)
  rw [insert_erase mem] at ex
  exact ex

def solve (G : Multi n m) (L : Item n m → List ℕ) (x : Fin n) (e : Fin m) (w : Table n m ℕ) :=
  add G L univ (.inl x) (add G L (univ.erase (.inl x)) (.inr e) w)

theorem correct (G : Multi n m) (L : Item n m → List ℕ) (supply : ∀ i, 5 ≤ (L i).toFinset.card)
    {x e} (hit : incident G x e) (low : (BKWCut.star G x).card ≤ 2) (cap : maxDegree G ≤ 3)
    (w : Table n m ℕ) (good : valid G L (kept x e) w) : valid G L univ (solve G L x e w) := by
  let U : Active n m := univ
  let S := U.erase (Sum.inl x)
  have hu : held G U := fun _ _ _ => mem_univ _
  have hx : Sum.inl x ∉ S := not_mem_erase _ _
  have ee : Sum.inr e ∈ S := by simp [S,U]
  have us : edges U = univ := by simp [edges,U]
  have ss : edges S = univ := by simp [edges,S,U]
  have pair : degree G univ (G.first.get e) + degree G univ (G.second.get e) ≤ 5 := by
    change (BKWCut.star G _).card + (BKWCut.star G _).card ≤ 5
    have := (star_le G (G.first.get e)).trans cap
    have := (star_le G (G.second.get e)).trans cap
    rcases hit with rfl|rfl <;> omega
  have edge : (neighbors G S (.inr e)).card < (L (.inr e)).toFinset.card := by
    have bound := edge_neighbors G S ee
    rw [ss] at bound
    have one := other_one S hit hx
    have := supply (.inr e)
    omega
  have vertex : (neighbors G U (.inl x)).card < (L (.inl x)).toFinset.card := by
    have bound := vertex_neighbors G U hu (x := x) (mem_univ _)
    rw [us] at bound
    exact lt_of_le_of_lt bound (lt_of_lt_of_le (by change 2*(BKWCut.star G x).card < 5; omega)
      (supply (.inl x)))
  exact restore G L U (mem_univ _) vertex _ (restore G L S ee edge w good)

end MathPapers.Combinatorics.JMSLocalLight
