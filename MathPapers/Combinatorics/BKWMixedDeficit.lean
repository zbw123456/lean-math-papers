import MathPapers.Combinatorics.BKWThresholdStable

/-! Compact the joining rows for all deficient vertices, retaining their true multiplicity. -/
namespace MathPapers.Combinatorics.BKWMixedDeficit
open Finset BKWCut BKWNineRestriction BKWRegularize
variable {n m : ℕ}

def missing (G : Multi n m) (D : ℕ) (x) := D - (star G x).card

def slots (G : Multi n m) (D : ℕ) := univ.filter fun i : Fin (n*D) =>
  let p : Fin n × Fin D := finProdFinEquiv.symm i
  p.2.val < missing G D p.1

def source (G : Multi n m) (D : ℕ) (i : Fin (size (slots G D))) : Fin n :=
  (finProdFinEquiv.symm (embed (slots G D) i) : Fin n × Fin D).1

def pos (G : Multi n m) (D : ℕ) (i : Fin (size (slots G D))) : Fin D :=
  (finProdFinEquiv.symm (embed (slots G D) i) : Fin n × Fin D).2

theorem pos_lt (G : Multi n m) (D : ℕ) (i) :
    (pos G D i).val < missing G D (source G D i) :=
  (mem_filter.mp (member (slots G D) i)).2

theorem inject (G : Multi n m) (D : ℕ) {i j}
    (a : source G D i = source G D j) (b : pos G D i = pos G D j) : i = j :=
  (embed (slots G D)).injective
    ((finProdFinEquiv (m := n) (n := D)).symm.injective (Prod.ext a b))

theorem onto (G : Multi n m) (D : ℕ) (x) (j : Fin (missing G D x)) :
    ∃ i, source G D i = x ∧ (pos G D i).val = j.val := by
  let k := Fin.castLE (show missing G D x ≤ D by unfold missing; omega) j
  let row : Fin (n*D) := finProdFinEquiv (x,k)
  have h : row ∈ slots G D := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp [row,k]
  refine ⟨index (slots G D) row h,?_⟩
  simp [source,pos,embed_index,row,k]

theorem count (G : Multi n m) (D : ℕ) (x) :
    weight (fun i => x = source G D i) = missing G D x := by
  unfold weight
  rw [←Fintype.card_fin (missing G D x),←card_univ]
  apply card_bij (fun i hi => (⟨(pos G D i).val,by
    have := pos_lt G D i
    rwa [←(mem_filter.mp hi).2] at this⟩ : Fin (missing G D x)))
  · intro i _; exact mem_univ _
  · intro i hi j hj eq
    exact inject G D ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
      (Fin.ext (congrArg (fun r : Fin (missing G D x) => r.val) eq))
  · intro j _
    obtain ⟨i,a,b⟩ := onto G D x j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,a.symm⟩,Fin.ext b⟩

theorem size_bound (G : Multi n m) (D : ℕ) : size (slots G D) ≤ n*D := size_le _

end MathPapers.Combinatorics.BKWMixedDeficit
