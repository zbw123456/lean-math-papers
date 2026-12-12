import MathPapers.Combinatorics.JMSWalkWord

/-! A repeated vertex in a nonbacktracking word cuts out a strictly shorter simple cycle. -/
namespace MathPapers.Combinatorics.JMSWalkRepeat
open JMSRingShortest JMSRingArcs JMSWalkWord BKWCut BKWVertexGraph
variable {n m k : ℕ}

theorem first {v : Circ k → Fin n} (dup : ¬ Function.Injective v) :
    ∃ i j : ℕ, i < j ∧ j < k+3 ∧ v i = v j ∧ Set.InjOn (fun a : ℕ => v a) {a | a < j} := by
  let S := {j : ℕ | j < k+3 ∧ ∃ i : ℕ, i < j ∧ v i = v j}
  have meet : S.Nonempty := by
    unfold Function.Injective at dup
    push_neg at dup
    obtain ⟨x,y,h,ne⟩ := dup
    have d : x.val ≠ y.val := fun e => ne (Fin.ext e)
    rw [←index_cast x,←index_cast y] at h
    rcases lt_or_gt_of_ne d with lt|lt
    · exact ⟨y.val,y.isLt,x.val,lt,h⟩
    · exact ⟨x.val,x.isLt,y.val,lt,h.symm⟩
  have pick : sInf S ∈ S := Nat.sInf_mem meet
  obtain ⟨low,i,hi,eq⟩ := pick
  refine ⟨i,sInf S,hi,low,eq,?_⟩
  intro a ha b hb same
  change a < sInf S at ha
  change b < sInf S at hb
  rcases lt_trichotomy a b with lt|lt|lt
  · exact (not_le_of_gt hb (Nat.sInf_le (show b ∈ S from ⟨by omega,a,lt,same⟩))).elim
  · exact lt
  · exact (not_le_of_gt ha (Nat.sInf_le (show a ∈ S from ⟨by omega,b,lt,same.symm⟩))).elim

theorem skip (G : Multi n m) {v : Circ k → Fin n} (word : Word G v)
    {i j : ℕ} (lt : i < j) (eq : v i = v j) : i+3 ≤ j := by
  by_contra! h
  have gap : j = i+1 ∨ j = i+1+1 := by omega
  rcases gap with rfl|rfl
  · rw [Nat.cast_succ] at eq
    have link := (word i).1
    rw [←eq] at link
    exact no_self G _ link
  · rw [Nat.cast_succ,Nat.cast_succ] at eq
    exact (word i).2 eq

theorem shorter (G : Multi n m) {v : Circ k → Fin n} (word : Word G v)
    (dup : ¬ Function.Injective v) : ∃ r < k, ∃ p : Circ r → Fin n, Cycle G p := by
  obtain ⟨i,j,lt,low,eq,inj⟩ := first dup
  have := skip G word lt eq
  obtain ⟨r,len⟩ : ∃ r, j = i+r+3 := ⟨j-i-3,by omega⟩
  let a (s : ℕ) := v (i+s : ℕ)
  refine ⟨r,by omega,_,make G a ?_ ?_ ?_⟩
  · intro x hx y hy same
    change x < r+3 at hx
    change y < r+3 at hy
    exact Nat.add_left_cancel (inj (show i+x < j by omega) (show i+y < j by omega) same)
  · intro x _
    simpa [a,add_assoc] using (word (i+x : ℕ)).1
  · have link := (word (i+(r+2) : ℕ)).1
    rw [←Nat.cast_succ,show (i+(r+2)).succ = j by omega,←eq] at link
    simpa only [a,add_zero] using link

theorem minimal (G : Multi n m) {j : ℕ} {u : Circ j → Fin n} (best : Shortest G u)
    {v : Circ k → Fin n} (word : Word G v) (le : k ≤ j) : Shortest G v := by
  have inj : Function.Injective v := by
    by_contra dup
    obtain ⟨r,lt,p,cy⟩ := shorter G word dup
    have := best.2 _ _ cy
    omega
  exact ⟨⟨inj,fun i => (word i).1⟩,fun r p cy => le.trans (best.2 r p cy)⟩

end MathPapers.Combinatorics.JMSWalkRepeat
