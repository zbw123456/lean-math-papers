import MathPapers.Combinatorics.BKWElevenFourFrame
import MathPapers.Combinatorics.BKWElevenFourStep0
import MathPapers.Combinatorics.BKWElevenFourStep1
import MathPapers.Combinatorics.BKWElevenFourStep2
import MathPapers.Combinatorics.BKWElevenFourStep3
import MathPapers.Combinatorics.BKWElevenFourStep4

/-! Build a canonical pattern one full row at a time, then handle
the possibly deficient last row using maximality. -/
namespace MathPapers.Combinatorics.BKWElevenFourNormalize
open Finset BKWElevenFourData BKWElevenFourFrame BKWTenFourMaximal
set_option Elab.async false
set_option maxHeartbeats 800000

def state {t : ℕ} (X : Board 5 6) (k : ℕ) (T : Fin t → Pattern) :=
  ∃ (h : Fin t) (r : I ≃ I) (c : J ≃ J), (∀ i j, i.val < k → reads X r c i j = T h i j) ∧
    ∀ i, i.val < 4 → (row X (r i)).card=4

theorem advance {t u : ℕ} (X : Board 5 6) (a : I) (lt : a.val < 4)
    (U : Fin t → Pattern) (T : Fin u → Pattern)
    (checked : ∀ h n, ∃ w, works a (add (U h) a (pair n)) T w)
    (prev : state X a.val U) : state X (a.val+1) T := by
  obtain ⟨h,r,c,eq,sat⟩ := prev
  obtain ⟨n,y⟩ := two_label (reads X r c a) (by rw [row_count,sat a lt])
  obtain ⟨w,fr,fc,sm,fix,ok⟩ := checked h n
  let R := Equiv.ofBijective w.r (Finite.injective_iff_bijective.mp (fun _ _ => fr _ _))
  let C := Equiv.ofBijective w.c (Finite.injective_iff_bijective.mp (fun _ _ => fc _ _))
  refine ⟨w.tag,R.trans r,C.trans c,?_,?_⟩
  · intro i j ij
    have le : i≤a := Nat.le_of_lt_succ ij
    change reads X r c (w.r i) (w.c j) = _
    rw [ok i j le,add]
    split
    · rename_i e
      rw [e,y]
    · have := sm i le
      exact eq _ _ (show w.r i < a from lt_of_le_of_ne this (by assumption))
  · intro i hi
    apply sat (w.r i)
    rcases le_or_gt i a with l|l
    · have := sm i l
      exact Nat.lt_of_le_of_lt this lt
    · rwa [fix i l]

theorem four (X : Board 5 6) (mx : maximal 4 X) : state X 4 stage4 := by
  obtain ⟨r,h⟩ := arrange X mx
  have b : state X 0 stage0 := ⟨0,r,Equiv.refl _,fun _ _ h => by omega,h⟩
  have c := advance X 0 (by decide) stage0 stage1 (fun i j => ⟨_,BKWElevenFourStep0.checked i j⟩) b
  have d := advance X 1 (by decide) stage1 stage2 (fun i j => ⟨_,BKWElevenFourStep1.checked i j⟩) c
  have e := advance X 2 (by decide) stage2 stage3 (fun i j => ⟨_,BKWElevenFourStep2.checked i j⟩) d
  exact advance X 3 (by decide) stage3 stage4 (fun i j => ⟨_,BKWElevenFourStep3.checked i j⟩) e

theorem below : ∀ i : I, i≠4 → i.val < 4 := by decide

theorem last_label (X : Board 5 6) (mx : maximal 4 X) (r : I ≃ I) (c : J ≃ J)
    (D : Pattern) (eq : ∀ i j, i.val < 4 → reads X r c i j = D i j) :
    ∃ n, last D n=reads X r c 4 := by
  by_cases sat : (row X (r 4)).card=4
  · obtain ⟨n,y⟩ := two_label (reads X r c 4) (by rw [row_count,sat])
    exact ⟨⟨n.val,by omega⟩,by simp [last,n.isLt,y]⟩
  refine ⟨15,?_⟩
  change extra D=_
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [extra,decide_eq_true_eq,reads,decide_eq_true_eq]
  constructor
  · intro no m
    have e : col X (c j)=univ := by
      ext z
      obtain ⟨i,rfl⟩ := r.surjective z
      by_cases i4 : i=4
      · simp [col,i4,m]
      have h := no i i4
      rw [← eq i j (below i i4)] at h
      simpa [reads,col] using h
    have h := mx.1.2 (c j)
    simp [e] at h
  · intro m i i4
    rw [← eq i j (below i i4)]
    have d := lonely X mx sat (show r 4≠r i from r.injective.ne i4.symm)
    have h := disjoint_left.mp d (show c j ∈ (row X (r 4))ᶜ by simp [row,m])
    simpa [reads,row] using h

theorem normalized (X : Board 5 6) (mx : maximal 4 X) (low : ∀ j, 2≤(col X j).card) :
    ∃ h r c, reads X r c=host h := by
  obtain ⟨h,r,c,eq,_⟩ := four X mx
  obtain ⟨n,y⟩ := last_label X mx r c (stage4 h) eq
  have E : add (stage4 h) 4 (last (stage4 h) n)=reads X r c := by
    funext i j
    rw [add,y]
    split
    · subst i; rfl
    · exact (eq i j (below i (by assumption))).symm
  have val : valid (add (stage4 h) 4 (last (stage4 h) n)) := by
    rw [E]
    constructor
    · rw [row_count]
      have := mx.1.1 (r 4)
      omega
    · intro j
      rw [col_count]
      have := mx.1.2 (c j)
      have := low (c j)
      omega
  let w := BKWElevenFourStep4.move h n
  obtain ⟨fr,fc,_,_,ok⟩ := BKWElevenFourStep4.checked h n val
  let R := Equiv.ofBijective w.r (Finite.injective_iff_bijective.mp (fun _ _ => fr _ _))
  let C := Equiv.ofBijective w.c (Finite.injective_iff_bijective.mp (fun _ _ => fc _ _))
  refine ⟨w.tag,R.trans r,C.trans c,?_⟩
  funext i j
  rw [E] at ok
  exact (ok i j ((by decide : ∀ i : I, i≤4) i)).symm

end MathPapers.Combinatorics.BKWElevenFourNormalize
