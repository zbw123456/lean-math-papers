import MathPapers.Combinatorics.BKWSevenSurface
import MathPapers.Combinatorics.BKWSevenChoice

/-! BKW, Section 5, printed pp. 197–198. The thresholds apply to the actual
maximum degree in the equalities. Geometry is a proof input only. -/
namespace MathPapers.Combinatorics.BKWSevenCorollaries
open BKWCut BKWVariableLists BKWShannon BKWSevenSurface BKWSevenGirth BKWSevenDensity BKWSevenThreshold
open BKWTheoremSeven BKWSevenChoice BKWDecomposition BKWTotalColoring
variable {n m : ℕ} {C : Type*} [DecidableEq C]

inductive Row | three | four | five | six | ten deriving DecidableEq, Repr

def girth : Row → ℕ | .three => 3 | .four => 4 | .five => 5 | .six => 6 | .ten => 10
def param : Row → ℕ | .three => 15 | .four => 6 | .five => 4 | .six => 3 | .ten => 2
def edgeDegree (i : Row) := param i+1
def totalDegree : Row → ℕ | .three => 16 | .four => 7 | .five => 6 | .six => 5 | .ten => 4

theorem row_facts (i : Row) : 3≤girth i ∧ 2≤param i ∧ edgeDegree i≤totalDegree i ∧
    2*girth i*q (param i) ≤ numerator 1 (param i)*(girth i-2) := by cases i <;> decide

theorem row_total (i : Row) {D} (hi : totalDegree i ≤ D) : totalAllowed D 1 (param i) := by
  cases i <;> simp [param,totalDegree,totalAllowed] at * <;> omega

theorem row_mad {G : Multi n m} {χ} (d : Drawing G χ) (hχ : 0≤χ) (i : Row) (gr : girthAtLeast G (girth i)) :
    madLE G (numerator 1 (param i)) (q (param i)) := by
  obtain ⟨hg,_,_,ratio⟩ := row_facts i
  exact hereditary_ratio G (nonnegative_mad d hχ hg gr) ratio (by omega)

theorem corollary_7_1_edges {G : Multi n m} {χ} (d : Drawing G χ) (hχ : 0≤χ) (i : Row) (gr : girthAtLeast G (girth i))
    (big : edgeDegree i ≤ maxDegree G) (E : Input m C) (h : ∀ e, maxDegree G ≤ (E.get e).toFinset.card) :
    ∃ w, edgeAlgorithm true G E (maxDegree G) 1=some w ∧ coloring G E w := by
  exact theorem_7b_edges G E le_rfl (by decide) (row_facts i).2.1 (by simpa [edgeDegree,Nat.add_comm] using big) (row_mad d hχ i gr) (by simpa using h)

theorem corollary_7_1_total {G : Multi n m} {χ} (d : Drawing G χ) (hχ : 0≤χ) (i : Row) (gr : girthAtLeast G (girth i))
    (big : totalDegree i ≤ maxDegree G) (V : Input n C) (E : Input m C) (hv : ∀ x, maxDegree G+1 ≤ (V.get x).toFinset.card)
    (he : ∀ e, maxDegree G+1 ≤ (E.get e).toFinset.card) :
    ∃ w, totalAlgorithm true G V E (maxDegree G) 1=some w ∧ totalLegal G V E w := by
  apply theorem_7b_total G V E le_rfl (by decide) (row_facts i).2.1 _ (row_total i big) (row_mad d hχ i gr) hv he
  simpa [edgeDegree,Nat.add_comm] using (row_facts i).2.2.1.trans big

theorem triangle_mad {G : Multi n m} {c : ℕ} (d : Drawing G (-(c:ℤ))) (sg : simple G) :
    madLE G (numerator 1 ((surfaceT c).choose 2)) (q ((surfaceT c).choose 2)) := by
  have six := (surfaceT_spec c).1
  obtain ⟨a,b⟩ := threshold_triangle (show 2≤surfaceT c by omega)
  apply hereditary_ratio G (negative_mad d sg) _ (by decide)
  rw [numerator,a,b]
  generalize surfaceT c=t at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le six
  simp; ring_nf; omega

theorem triangle_large (c : ℕ) : 15 ≤ (surfaceT c).choose 2 := Nat.choose_le_choose 2 (surfaceT_spec c).1

theorem corollary_7_2_edges {G : Multi n m} {c : ℕ} (d : Drawing G (-(c:ℤ))) (sg : simple G)
    (big : (surfaceT c).choose 2+1 ≤ maxDegree G) (E : Input m C) (he : ∀ e, maxDegree G ≤ (E.get e).toFinset.card) :
    ∃ w, edgeAlgorithm true G E (maxDegree G) 1=some w ∧ coloring G E w := by
  have := triangle_large c
  exact theorem_7b_edges G E le_rfl (by decide) (by omega) (by omega) (triangle_mad d sg) (by simpa using he)

theorem corollary_7_2_total {G : Multi n m} {c : ℕ} (d : Drawing G (-(c:ℤ))) (sg : simple G)
    (big : (surfaceT c).choose 2+1 ≤ maxDegree G) (V : Input n C) (E : Input m C)
    (hv : ∀ x, maxDegree G+1 ≤ (V.get x).toFinset.card) (he : ∀ e, maxDegree G+1 ≤ (E.get e).toFinset.card) :
    ∃ w, totalAlgorithm true G V E (maxDegree G) 1=some w ∧ totalLegal G V E w := by
  have := triangle_large c
  exact theorem_7b_total G V E le_rfl (by decide) (by omega) (by omega) (Or.inl (by omega)) (triangle_mad d sg) hv he

theorem corollary_7_1 {G : Multi n m} {χ} (d : Drawing G χ) (hχ : 0≤χ) (i : Row) (gr : girthAtLeast G (girth i)) :
    (edgeDegree i ≤ maxDegree G → IsLeast {l | edgeChoosable G l} (maxDegree G)) ∧
    (totalDegree i ≤ maxDegree G → IsLeast {l | totalChoosable G l} (maxDegree G+1)) := by
  constructor
  · intro big
    exact ⟨fun E h => (corollary_7_1_edges d hχ i gr big E h).imp (fun _ x => x.2),fun _ h => edge_lower G h⟩
  · intro big
    have pos : 0 < maxDegree G := by have := (row_facts i).2.2.1; unfold edgeDegree at this; omega
    exact ⟨fun V E hv he => (corollary_7_1_total d hχ i gr big V E hv he).imp (fun _ x => x.2),fun _ h => total_lower G pos h⟩

theorem corollary_7_2 {G : Multi n m} {c : ℕ} (d : Drawing G (-(c:ℤ))) (sg : simple G)
    (big : (surfaceT c).choose 2+1 ≤ maxDegree G) :
    IsLeast {l | edgeChoosable G l} (maxDegree G) ∧ IsLeast {l | totalChoosable G l} (maxDegree G+1) :=
  ⟨⟨fun E h => (corollary_7_2_edges d sg big E h).imp (fun _ x => x.2),fun _ h => edge_lower G h⟩,
   ⟨fun V E hv he => (corollary_7_2_total d sg big V E hv he).imp (fun _ x => x.2),fun _ h => total_lower G (by omega) h⟩⟩

end MathPapers.Combinatorics.BKWSevenCorollaries
