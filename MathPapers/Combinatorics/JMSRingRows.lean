import MathPapers.Combinatorics.JMSRingFrame

/-! Incidence, row disjointness and exhaustion of all three cycle-vertex slots. -/
namespace MathPapers.Combinatorics.JMSRingRows
open BKWCut BKWVertexGraph JMSRingShortest JMSRingFrame Finset
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)

theorem endpoints {x y w e} (h : Ends G e x y) : incident G w e ↔ w=x ∨ w=y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact or_comm

theorem along (i j) : incident G (F.v i) (F.e j) ↔ i=j ∨ i=j+1 := by
  rw [endpoints (F.along j),F.best.1.1.eq_iff,F.best.1.1.eq_iff]

theorem spoke (i j) : incident G (F.v i) (F.t j) ↔ i=j := by
  rw [endpoints (F.spoke j),F.best.1.1.eq_iff,or_iff_left (F.outside j i).symm]

theorem spoke_inj : Function.Injective F.t := by
  intro i j eq
  apply (spoke F i j).mp
  rw [←eq]
  exact (spoke F i i).mpr rfl

theorem disjoint (i j) : F.e i ≠ F.t j := by
  intro eq
  have h := (endpoints (w := F.z j) (F.spoke j)).mpr (Or.inr rfl)
  rw [←eq,endpoints (F.along i)] at h
  exact h.elim (F.outside j _) (F.outside j _)

theorem no_double (i : Circ k) : i ≠ i+1+1 := by
  intro eq
  have two : (0 : Circ k) = 1+1 := add_left_cancel
    (show i+0=i+(1+1) by rw [add_zero,←add_assoc]; exact eq)
  have := congrArg Fin.val two
  change 0 = (1+1) % (k+3) at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem edge_inj : Function.Injective F.e := by
  intro i j eq
  have a := (along F i i).mpr (Or.inl rfl)
  have b := (along F j j).mpr (Or.inl rfl)
  rw [eq,along F] at a
  rw [←eq,along F] at b
  rcases a with h|h
  · exact h
  rcases b with rfl|u
  · rfl
  · exact (no_double i (h.trans (congrArg (· + 1) u))).elim

theorem star_rows (i) : star G (F.v i) = {F.e (i-1),F.e i,F.t i} := by
  symm
  apply eq_of_subset_of_card_le
  · intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [BKWCut.star,along,spoke]
  · rw [F.degree]
    simp [disjoint F,(edge_inj F).eq_iff]

end MathPapers.Combinatorics.JMSRingRows
