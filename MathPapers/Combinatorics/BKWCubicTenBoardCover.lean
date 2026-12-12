import MathPapers.Combinatorics.BKWCubicTenBoardProof

/-! Interpret certificates for sorted degree patterns as injections of
the original two shores into a fixed host. -/
namespace MathPapers.Combinatorics.BKWCubicTenBoardCover
open Finset BKWCubicTenBoardData BKWCubicTenBoardProof

def Checked := ∀ mode : Fin 3, ∀ b : Fin 10, slice mode.val b.val=true

theorem test (checked : Checked) (mode b c d e : ℕ) (hm : mode<3) (hb : b<10)
    (hc : c<10) (hd : d<10) (he : e<10) (ord : (mode=2 ∨ b≤c) ∧ c≤d ∧ d≤e) :
    accept (prepared mode b c d e)=true := by
  have h := checked ⟨mode,hm⟩ ⟨b,hb⟩
  change slice mode b=true at h
  simp only [slice,List.all_eq_true,List.mem_range] at h
  simpa only [if_pos ord] using h c hc d hd e he

theorem sorted_test (checked : Checked) (v : Fin 5 → ℕ) (mono : Monotone v) (cap : ∀ i, v i<20)
    (first : v 0=0 ∨ v 0=10) (full : 10≤v 2) : accept v = true := by
  have a := mono (by decide : (0 : Fin 5)≤1)
  have b := mono (by decide : (1 : Fin 5)≤2)
  have c := mono (by decide : (2 : Fin 5)≤3)
  have d := mono (by decide : (3 : Fin 5)≤4)
  have use (m x : ℕ) (hm : m<3) (hx : x<10)
      (zero : v 0=(if m=0 then 10 else 0)) (one : v 1=(if m=2 then x else 10+x))
      (sorted : m=2 ∨ x≤v 2-10) : accept v = true := by
    have eq : v=prepared m x (v 2-10) (v 3-10) (v 4-10) := by
      funext i
      fin_cases i
      · exact zero
      · exact one
      · change v 2=10+(v 2-10); omega
      · change v 3=10+(v 3-10); omega
      · change v 4=10+(v 4-10); omega
    rw [eq]
    exact test checked _ _ _ _ _ hm hx (by have := cap 2; omega)
      (by have := cap 3; omega) (by have := cap 4; omega) ⟨sorted,by omega,by omega⟩
  by_cases short : v 1<10
  · exact use 2 (v 1) (by decide) short (by simp; omega) (by simp) (Or.inl rfl)
  · rcases first with z|z
    · exact use 1 (v 1-10) (by decide) (by have := cap 1; omega) (by simpa using z)
        (by simp; omega) (Or.inr (by omega))
    · exact use 0 (v 1-10) (by decide) (by have := cap 1; omega) (by simpa using z)
        (by simp; omega) (Or.inr (by omega))

theorem read (v : Fin 5 → ℕ) (good : accept v=true) (degrees : valid v=true) :
    Function.Injective (row v) ∧ Function.Injective (col v) ∧
      ∀ i j, bit (v i) j=true → target (host v) (row v i) (col v j)=true := by
  simp only [accept,degrees,if_true] at good
  have cell (i j) := (all_iff _).mp ((all_iff _).mp good i) j
  refine ⟨fun i j eq => ?_,fun i j eq => ?_,fun i j adj => ?_⟩
  · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cell i j)).1).1) eq
  · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cell i j)).1).2) eq
  · simpa only [adj,Bool.not_true,Bool.false_or] using (Bool.and_eq_true_iff.mp (cell i j)).2

theorem cover (checked : Checked) (R : Board)
    (rows : ∀ i, count (R i)=2 ∨ count (R i)=3)
    (columns : ∀ j, 2≤count (fun i => R i j) ∧ count (fun i => R i j)≤3)
    (large : 3≤count (fun i => decide (count (R i)=3))) :
    ∃ (h : Fin 5) (l r : Fin 5 → Fin 5), Function.Injective l ∧ Function.Injective r ∧
      ∀ i j, R i j=true → target h (l i) (r j)=true := by
  obtain ⟨e,t,bits,sizes,first⟩ := select R rows
  let g := sortedEquiv t
  let v (i : Fin 5) := (t (g.symm i)).val
  have monotone : Monotone v := sorted t
  have zero : v 0=0 ∨ v 0=10 := by
    rcases first with ⟨i,hi⟩|⟨⟨i,hi⟩,lo⟩
    · have h := monotone (show (0 : Fin 5)≤g i from Fin.zero_le _)
      have eq : v (g i)=0 := by simpa [v] using hi
      exact Or.inl (by omega)
    · have h := monotone (show (0 : Fin 5)≤g i from Fin.zero_le _)
      have eq : v (g i)=10 := by simpa [v] using hi
      have lower : 10≤v 0 := lo _
      exact Or.inr (by omega)
  have deg : valid v=true := by
    apply (all_iff _).mpr
    intro j
    obtain ⟨u,rfl⟩ := e.surjective j
    have eq : (fun i => bit (v i) (e u))=(fun i => R i u) ∘ g.symm := funext (fun i => bits (g.symm i) u)
    change decide (2≤count (fun i => bit (v i) (e u)) ∧ count (fun i => bit (v i) (e u))≤3)=true
    rw [eq,count_comp]
    exact decide_eq_true (columns u)
  have countHigh : 3≤(univ.filter (fun i => 10≤v i)).card := by
    have eq : (fun i => decide (10≤v i)) = (fun i => decide (count (R i)=3)) ∘ g.symm := by
      funext i
      simp only [Function.comp_apply,v,decide_eq_decide]
      exact sizes _
    have bound : 3≤count (fun i => decide (10≤v i)) := by rwa [eq,count_comp]
    simpa only [count_eq,decide_eq_true_eq] using bound
  have full : 10≤v 2 := by
    by_contra! less
    have sub : univ.filter (fun i => 10≤v i) ⊆ ({3,4} : Finset (Fin 5)) := by
      intro i hi
      have high := (mem_filter.mp hi).2
      by_cases last : i≤2
      · have := monotone last; omega
      · fin_cases i <;> simp_all
    have small := (card_le_card sub).trans (by decide : ({3,4} : Finset (Fin 5)).card≤2)
    omega
  obtain ⟨li,ri,sub⟩ := read v (sorted_test checked v monotone (fun i => (t _).isLt) zero full) deg
  refine ⟨host v,(row v) ∘ g,(col v) ∘ e,li.comp g.injective,ri.comp e.injective,fun i j adj => ?_⟩
  apply sub (g i) (e j)
  simpa [v] using (bits i j).trans adj

end MathPapers.Combinatorics.BKWCubicTenBoardCover
