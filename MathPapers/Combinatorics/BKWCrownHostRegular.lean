import MathPapers.Combinatorics.BKWCrownHostEmbedding
import MathPapers.Combinatorics.BKWCubicShores
import MathPapers.Combinatorics.BKWCubicTableIndex

/-! Regularity balances the shores even with arbitrary edge orientations.
Simplicity makes the unique missing neighbor on each opposite shore a matching. -/
namespace MathPapers.Combinatorics.BKWCrownHostRegular

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon
variable {n m d : ℕ}

def Regular (G : Multi n m) (d : ℕ) := ∀ x, (star G x).card = d

theorem degree_sum (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (reg : Regular G d) (b : Bool) : (shoreSet s b).card * d = m := by
  unfold Regular at reg
  simpa only [reg,sum_const,smul_eq_mul] using BKWCubicShores.shore_degree_sum G s bp b

theorem balanced (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (reg : Regular G d) (pos : 0 < d) (size : n=2*(d+1)) :
    ∀ b, (shoreSet s b).card = d+1 := by
  have eq := Nat.eq_of_mul_eq_mul_right pos
    ((degree_sum G s bp reg false).trans (degree_sum G s bp reg true).symm)
  have both := shore_sum s
  intro b
  cases b <;> omega

theorem maximum (G : Multi n m) (reg : Regular G d) (size : n=2*(d+1)) :
    maxDegree G = d := by
  let x : Fin n := ⟨0,by omega⟩
  apply le_antisymm (Finset.sup_le fun v _ => (reg v).le)
  exact (reg x).ge.trans (Finset.le_sup (f := fun z => (star G z).card) (mem_univ _))

theorem unique_missing (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (reg : Regular G d) (sizes : ∀ b, (shoreSet s b).card = d+1)
    (b : Bool) (x : Side s b) : ∃! y : Side s (!b), ¬linked G x.val y.val := by
  have subset : nbr G univ x.val ⊆ shoreSet s (!b) := by
    intro y hy
    have ne := bp x.val (mem_univ _) y (mem_univ _) (mem_filter.mp hy).2
    rw [side_of x] at ne
    exact mem_filter.mpr ⟨mem_univ y,by cases b <;> cases h : s y <;> simp_all⟩
  have deg : (nbr G univ x.val).card = d :=
    (BKWEightConfigurations.neighbor_count (BKWCubicTableIndex.key_simple G hs) x.val).trans (reg _)
  have one : (shoreSet s (!b) \ nbr G univ x.val).card = 1 := by
    rw [card_sdiff subset,sizes,deg]
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp one
  have mem := mem_sdiff.mp (show y ∈ shoreSet s (!b) \ nbr G univ x.val by rw [hy]; simp)
  refine ⟨⟨y,mem.1⟩,fun h => mem.2 (mem_filter.mpr ⟨mem_univ _,h⟩),?_⟩
  intro z hz
  have h : z.val ∈ shoreSet s (!b) \ nbr G univ x.val :=
    mem_sdiff.mpr ⟨z.property,fun e => hz (mem_filter.mp e).2⟩
  rw [hy,mem_singleton] at h
  exact Subtype.ext h

theorem partition (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (reg : Regular G d) (size : n=2*(d+1)) :
    ∃ t, twoColor G univ t ∧ ∀ b, (shoreSet t b).card = d+1 := by
  obtain ⟨s,h⟩ := bp
  by_cases pos : 0 < d
  · exact ⟨s,h,balanced G s h reg pos size⟩
  have zero : d=0 := by omega
  subst d
  have no := degree_sum G s h reg false
  rw [Nat.mul_zero] at no
  subst n
  refine ⟨fun x => decide (x.val = 0),?_,by decide⟩
  intro x _ y _ link
  obtain ⟨e,_⟩ := link
  have := e.isLt
  omega

theorem matching (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (reg : Regular G d) (sizes : ∀ b, (shoreSet s b).card = d+1) :
    MissingMatching G s := by
  have left : ∀ x : Side s false, ∃! y : Side s true, ¬linked G x.val y.val :=
    unique_missing G hs s bp reg sizes false
  have right : ∀ y : Side s true, ∃! x : Side s false, ¬linked G y.val x.val :=
    unique_missing G hs s bp reg sizes true
  choose f hf using fun x => (left x).exists
  choose g hg using fun y => (right y).exists
  have gf (x) : g (f x) = x := (right (f x)).unique (hg _) (fun h => hf x (BKWVertexGraph.swap G h))
  have fg (y) : f (g y) = y := (left (g y)).unique (hf _) (fun h => hg y (BKWVertexGraph.swap G h))
  exact ⟨⟨f,g,gf,fg⟩,hf⟩

end MathPapers.Combinatorics.BKWCrownHostRegular
