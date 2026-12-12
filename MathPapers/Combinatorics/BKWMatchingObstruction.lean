import MathPapers.Combinatorics.BKWMatchingBudget
import Mathlib.Data.Finset.Prod

/-! If edges with the smaller lists need not form a matching, two left stars
and one right star suffice for explicit bad lists at every order n≥2. -/
namespace MathPapers.Combinatorics.BKWMatchingObstruction

open Finset CompleteTotalLists BKWMatchingExtension

def stars {n : ℕ} (u v r : Fin n) : Finset (Pair n) :=
  (({u,v} : Finset (Fin n)) ×ˢ univ) ∪ ((univ \ {u,v}) ×ˢ {r})

theorem stars_mem {n : ℕ} (u v r i j : Fin n) :
    (i,j) ∈ stars u v r ↔ i=u ∨ i=v ∨ j=r := by
  simp [stars]
  tauto

theorem stars_card {n : ℕ} (u v r : Fin n) (ne : u≠v) : (stars u v r).card=3*n-2 := by
  classical
  have two : ({u,v} : Finset (Fin n)).card=2 := by simp [ne]
  have lt : 2≤n := by simpa [two] using card_le_card (subset_univ ({u,v} : Finset (Fin n)))
  have dis : Disjoint (({u,v} : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))) ((univ \ {u,v}) ×ˢ {r}) := by
    apply disjoint_left.mpr
    intro x h g
    exact (mem_sdiff.mp (mem_product.mp g).1).2 (mem_product.mp h).1
  rw [stars,card_union_of_disjoint dis,card_product,card_product,card_sdiff (subset_univ _),two]
  simp
  omega

def leftList {n : ℕ} (u i : Fin n) := insert (if i=u then n else n+1) (range n)

def edgeList {n : ℕ} (u v r i j : Fin n) := if (i,j)∈stars u v r then range n else range (n+1)

theorem sizes {n : ℕ} (u v r : Fin n) :
    (∀ i, (leftList u i).card=n+1) ∧ (range (n+2)).card=n+2 ∧
    ∀ i j, (edgeList u v r i j).card=if (i,j) ∈ stars u v r then n else n+1 := by
  refine ⟨?_,card_range _,?_⟩
  · intro i
    by_cases h : i=u <;> simp [leftList,h]
  · intro i j
    by_cases h : (i,j)∈stars u v r <;> simp [edgeList,h]

theorem avoids_full_star {n : ℕ} (e : Fin n → ℕ) (inj : Function.Injective e)
    (allowed : ∀ i, e i ∈ range n) (x : ℕ) (apart : ∀ i, e i≠x) : x ∉ range n := by
  have sub : univ.image e ⊆ range n := by
    intro y h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact allowed i
  have eq : univ.image e = range n := eq_of_subset_of_card_le sub (by simp [card_image_of_injective _ inj])
  intro hx
  obtain ⟨i,_,hi⟩ := mem_image.mp (eq ▸ hx)
  exact apart i hi

theorem impossible {n : ℕ} (u v r : Fin n) (ne : u≠v) :
    ¬Nonempty (Coloring (leftList u) (fun _ : Fin n => range (n+2)) (edgeList u v r)) := by
  rintro ⟨c⟩
  have left (i : Fin n) (active : i=u ∨ i=v) : c.l i=if i=u then n else n+1 := by
    have out := avoids_full_star (c.e i) (c.inRow i) (fun j => by
      have inside := (stars_mem u v r i j).2 (active.elim Or.inl (fun eq => Or.inr (Or.inl eq)))
      simpa only [edgeList,if_pos inside] using c.em i j) (c.l i) (c.atLeft i)
    exact (mem_insert.mp (c.lm i)).resolve_right out
  have lu : c.l u=n := by simpa using left u (Or.inl rfl)
  have lv : c.l v=n+1 := by simpa [ne.symm] using left v (Or.inr rfl)
  have away := avoids_full_star (fun i => c.e i r) (c.inColumn r) (fun i => by
    have inside := (stars_mem u v r i r).2 (Or.inr (Or.inr rfl))
    simpa only [edgeList,if_pos inside] using c.em i r) (c.b r) (fun i => c.atRight i r)
  have lo : n≤c.b r := Nat.le_of_not_gt (fun h => away (mem_range.mpr h))
  have hi : c.b r<n+2 := mem_range.mp (c.bm r)
  have a := c.across u r
  have b := c.across v r
  rw [lu] at a
  rw [lv] at b
  omega

theorem all_orders {n : ℕ} (hn : 2≤n) : ∃ S : Finset (Pair n),
    S.card=3*n-2 ∧ ∃ (L R : Fin n → Finset ℕ) (E : Fin n → Fin n → Finset ℕ),
      (∀ i, (L i).card=n+1) ∧ (∀ j, (R j).card=n+2) ∧
      (∀ i j, (E i j).card=if (i,j)∈S then n else n+1) ∧ ¬Nonempty (Coloring L R E) := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have ne : u≠v := fun eq => (by decide : (0:ℕ)≠1) (congrArg Fin.val eq)
  have size := sizes u v u
  exact ⟨stars u v u,stars_card u v u ne,leftList u,fun _ => range (n+2),edgeList u v u,
    size.1,fun _ => size.2.1,size.2.2,impossible u v u ne⟩

end MathPapers.Combinatorics.BKWMatchingObstruction
