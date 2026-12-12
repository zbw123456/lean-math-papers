import MathPapers.Combinatorics.JMSHalfAvailable

/-! A strict vector of partial colours prevents re-running earlier calls at lookup. -/
namespace MathPapers.Combinatorics.JMSHalfGreedy
open Finset BKWCut BKWVariableLists JMSBoundSpokes JMSHalfAvailable
variable {n m h : ℕ} (G : Multi n m) (host : Fin h → Fin n) (H : Input h ℕ)
  (v : Vector ℕ n) (c : Vector ℕ m)

def step (a : Vector ℕ h) (i : Fin h) : Vector ℕ h :=
  let x := JMSHalfAvailable.next G host H v c a i
  Vector.ofFn fun j => if j=i then x else a.get j

def run : ℕ → Vector ℕ h
  | 0 => Vector.replicate h 0
  | t+1 =>
    let a := run t
    if lt : t < h then step G host H v c a ⟨t,lt⟩ else a

def Partial (t : ℕ) (a : Vector ℕ h) :=
  ∀ i : Fin h, i.val < t → a.get i ∈ H.get i ∧ a.get i ∉ blocked G host v c a i

theorem read (a : Vector ℕ h) (i j) :
    (step G host H v c a i).get j =
      if j=i then JMSHalfAvailable.next G host H v c a i else a.get j := by simp [step,Vector.get]

theorem same (a : Vector ℕ h) (i j) (le : j ≤ i) :
    blocked G host v c (step G host H v c a i) j = blocked G host v c a j := by
  unfold blocked
  have eq : (earlier host j).image (step G host H v c a i).get = (earlier host j).image a.get := by
    apply image_congr
    intro x hx
    rw [read,if_neg (ne_of_lt (lt_of_lt_of_le (mem_filter.mp hx).2 le))]
  rw [eq]

theorem prefix_ok (cap : Subcubic G host) (enough : Enough H) (t : ℕ) :
    Partial G host H v c t (run G host H v c t) := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    rw [run]
    split
    next ht =>
      intro j hj
      let i : Fin h := ⟨t,ht⟩
      have le : j ≤ i := Nat.le_of_lt_succ hj
      rw [same G host H v c _ i j le,read]
      split
      next eq =>
        subst j
        exact allowed G host H v c cap enough _ _
      next ne =>
        exact ih j (show j < i from lt_of_le_of_ne le ne)
    next ht => exact fun j _ => ih j (by omega)

theorem correct (cap : Subcubic G host) (enough : Enough H) :
    Fit G host (fun i => (H.get i).toFinset) v.get c.get (run G host H v c h).get := by
  let a := run G host H v c h
  have good (i : Fin h) := prefix_ok G host H v c cap enough h i i.isLt
  have diff (i j : Fin h) (lt : i < j) (eq : host i = host j) : a.get i ≠ a.get j := by
    intro e
    have mem : i ∈ earlier host j := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,lt⟩
    exact (good j).2 (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i,mem,e⟩)))
  refine ⟨fun i => List.mem_toFinset.mpr (good i).1,fun i eq => ?_,fun i e hit eq => ?_,?_⟩
  · exact (good i).2 (mem_insert.mpr (Or.inl eq))
  · exact (good i).2 (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hit⟩,eq.symm⟩)))
  · intro i j eq sameColor
    exact le_antisymm (le_of_not_gt fun lt => diff j i lt eq.symm sameColor.symm)
      (le_of_not_gt fun lt => diff i j lt eq sameColor)

end MathPapers.Combinatorics.JMSHalfGreedy
