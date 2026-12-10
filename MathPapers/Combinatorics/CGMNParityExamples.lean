import MathPapers.Combinatorics.CGMNSingleClique
import MathPapers.Combinatorics.CGMNCliqueParity

namespace MathPapers.Combinatorics.CGMNParityExamples

open CGMNTournament CGMNParity

-- The two labelled directions of the triangle with all three local scores one.
def triangle : Draw 3 where
  arc x y := decide (x+1=y)
  loop := by decide
  reverse := by decide

theorem triangle_scores (x : Fin 3) : degree triangle x = 1 := by revert x; decide

theorem triangle_cycle : ¬ordered triangle := by
  intro h
  have eq := (ordered_iff _).1 h ((triangle_scores 0).trans (triangle_scores 1).symm)
  exact (by decide : (0 : Fin 3) ≠ 1) eq

example : backwards triangle = 1 ∧ backwards (relabel triangle (Equiv.swap 0 1)) = 2 := by decide

example : (∀ x, degree (relabel triangle (Equiv.swap 0 1)) x = 1) ∧
    sign (relabel triangle (Equiv.swap 0 1)) = -sign triangle := by decide

-- With no cliques there is one orientation, also in the presence of isolated vertices.
theorem empty_cliques (n : ℕ) :
    |((orientations (b:=0) (k:=fun _ => 0) (fun i => Fin.elim0 i) (fun _ : Fin n => 0) 0).card : ℤ)
     - (orientations (b:=0) (k:=fun _ => 0) (fun i => Fin.elim0 i) (fun _ : Fin n => 0) 1).card| = 1 := by
  apply corollary_unique
  refine ⟨fun i => Fin.elim0 i,⟨?_,fun i => Fin.elim0 i⟩,fun d _ => funext (fun i => Fin.elim0 i)⟩
  funext v
  simp [totalDegree]


open CGMNCliqueDirections CGMNSingleClique Finset

def bitRows (n : ℕ) (ρ : Fin n → ℕ) (p : ℕ) : Finset (Finset (Edge (fun _ : Fin 1 => n))) :=
  univ.filter (fun S => (∀ x, totalDegree (oneClique n) (fromFlips S) x = ρ x) ∧ totalBackwards (fromFlips S) % 2 = p)

theorem one_count (n : ℕ) (ρ : Fin n → ℕ) (p : ℕ) :
    (orientations (oneClique n) ρ p).card = (bitRows n ρ p).card := by
  apply card_bij' (fun d _ => flips d) (fun S _ => fromFlips S)
  · intro d hd
    obtain ⟨eq,hp⟩ := (mem_orientations _ _ _ _).1 hd
    simp [bitRows,fromFlips_flips,eq,hp]
  · intro S h
    obtain ⟨eq,hp⟩ := (mem_filter.mp h).2
    exact (mem_orientations _ _ _ _).2 ⟨funext eq,hp⟩
  · intro d _
    exact fromFlips_flips d
  · intro S _
    exact flips_fromFlips S

theorem k3_counts :
    (orientations (oneClique 3) (fun _ => 1) 0).card = 1 ∧
    (orientations (oneClique 3) (fun _ => 1) 1).card = 1 := by
  rw [one_count,one_count]
  decide

theorem k2_counts :
    (orientations (oneClique 2) (fun x => if x = 0 then 1 else 0) 0).card = 1 ∧
    (orientations (oneClique 2) (fun x => if x = 0 then 1 else 0) 1).card = 0 := by
  rw [one_count,one_count]
  decide

theorem k3_nontransitive (p : ℕ) (hp : p < 2) :
    (nontransitive (oneClique 3) (fun _ => 1) p).card = 1 := by
  have eq : nontransitive (oneClique 3) (fun _ => 1) p = orientations (oneClique 3) (fun _ => 1) p := by
    ext d
    rw [mem_nontransitive,mem_orientations]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    intro ht
    have sc (x) : degree (d 0) x = 1 := (one_degree 3 d x).symm.trans (congrFun h.1 x)
    exact (by decide : (0 : Fin 3) ≠ 1) (((ordered_iff _).1 (ht 0)) ((sc 0).trans (sc 1).symm))
  rw [eq]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact k3_counts.1
  · exact k3_counts.2

theorem k2_nontransitive :
    (nontransitive (oneClique 2) (fun x => if x = 0 then 1 else 0) 0).card = 0 ∧
    (nontransitive (oneClique 2) (fun x => if x = 0 then 1 else 0) 1).card = 0 := by
  have sub (n : ℕ) (ρ : Fin n → ℕ) (p : ℕ) :
      nontransitive (oneClique n) ρ p ⊆ orientations (oneClique n) ρ p := fun d hd =>
    (mem_orientations _ _ _ _).2 ((mem_nontransitive _ _ _ _).1 hd).1
  have le := card_le_card (sub 2 (fun x => if x = 0 then 1 else 0) 1)
  have no := k2_counts.2
  rw [lemma_10]
  omega

theorem k2_reversed :
    (CGMNCliqueParity.directions (oneClique 2) (fun x => if x = 0 then 1 else 0) univ 0 false).card = 0 ∧
    (CGMNCliqueParity.directions (oneClique 2) (fun x => if x = 0 then 1 else 0) univ 1 false).card = 1 := by
  have one : (univ : Finset (Edge (fun _ : Fin 1 => 2))).card = 1 := by decide
  rw [CGMNCliqueParity.reference_count _ _ _ (by decide : 0 < 2),
      CGMNCliqueParity.reference_count _ _ _ (by decide : 1 < 2)]
  simpa only [one,zero_add,reduceCtorEq,if_false,Nat.reduceAdd,Nat.reduceMod] using And.intro k2_counts.2 k2_counts.1

theorem k3_any_reference (R : Finset (Edge (fun _ : Fin 1 => 3))) (p : ℕ) (hp : p < 2) :
    (CGMNCliqueParity.directions (oneClique 3) (fun _ => 1) R p true).card = 1 := by
  rw [CGMNCliqueParity.reference_count _ _ _ hp]
  exact k3_nontransitive _ (Nat.mod_lt _ (by decide))

end MathPapers.Combinatorics.CGMNParityExamples
