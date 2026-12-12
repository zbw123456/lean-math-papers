import MathPapers.Combinatorics.BKWTenFiveFrame

/-! Inspect the remaining two-by-two corner after fixing the centres
and the four leaves. -/
namespace MathPapers.Combinatorics.BKWTenFiveShape
open Finset BKWTenFourMaximal BKWTenFiveFrame

def absent (h : I) : List (I × I) :=
  [(0,1),(0,2),(1,0),(2,0)] ++
    ![[(3,0),(4,0),(0,3),(0,4)],[(3,3),(0,4),(4,0)],[(3,3),(3,4),(4,0)],
      [(3,3),(4,3),(0,4)],[(3,3),(4,4)]] h

def contained (X : Board 5 5) (u v : I ≃ I) (h : I) :=
  ∀ p ∈ absent h, (u p.1,v p.2)∉X

theorem corner (X : Board 5 5) (mx : maximal 4 X) (u v : I ≃ I) (ok : frame X u v) :
    (∀ i, i≠0 → (u i,v 3)∈X → (u i,v 4)∈X → (u i,v 0)∉X) ∧
    (∀ j, j≠0 → (u 3,v j)∈X → (u 4,v j)∈X → (u 0,v j)∉X) := by
  obtain ⟨r,c,_⟩ := five_by_five X mx
  obtain ⟨_,_,_,_,a,b⟩ := ok
  constructor
  · intro i ne h k z
    obtain ⟨y,hy⟩ := r (u i)
    obtain ⟨j,rfl⟩ := v.surjective y
    have bad : (u i,v j)∉X := by simpa [row] using hy
    obtain ⟨l,m⟩ := a i ne
    fin_cases j <;> contradiction
  · intro j ne h k z
    obtain ⟨y,hy⟩ := c (v j)
    obtain ⟨i,rfl⟩ := u.surjective y
    have bad : (u i,v j)∉X := by simpa [col] using hy
    obtain ⟨l,m⟩ := b j ne
    fin_cases i <;> contradiction

def rev (v : I ≃ I) := (Equiv.swap (3 : I) 4).trans v

theorem marked (X : Board 5 5) (mx : maximal 4 X) (u v : I ≃ I) (ok : frame X u v)
    (miss : (u 3,v 3)∉X) : ∃ u v h, contained X u v h := by
  obtain ⟨r,c⟩ := corner X mx u v ok
  obtain ⟨a,b,d,e,_,_⟩ := ok
  by_cases z : (u 4,v 4)∈X
  · by_cases y : (u 4,v 3)∈X
    · have R := r 4 (by decide) y z
      by_cases w : (u 3,v 4)∈X
      · have C := c 4 (by decide) w z
        exact ⟨u,v,1,by simp [contained,absent,a,b,d,e,miss,C,R]⟩
      · exact ⟨u,v,2,by simp [contained,absent,a,b,d,e,miss,w,R]⟩
    · by_cases w : (u 3,v 4)∈X
      · have C := c 4 (by decide) w z
        exact ⟨u,v,3,by simp [contained,absent,a,b,d,e,miss,y,C]⟩
      · exact ⟨u,rev v,4,by simp [contained,absent,rev,y,w]; exact ⟨a,b,d,e⟩⟩
  · exact ⟨u,v,4,by simp [contained,absent,a,b,d,e,miss,z]⟩

theorem shapes (X : Board 5 5) (mx : maximal 4 X) (u v : I ≃ I) (ok : frame X u v) :
    ∃ u v h, contained X u v h := by
  obtain ⟨r,c⟩ := corner X mx u v ok
  have move (s t : I ≃ I) (hs : s 0=u 0 ∧ s 1=u 1 ∧ s 2=u 2)
      (ht : t 0=v 0 ∧ t 1=v 1 ∧ t 2=v 2) : frame X s t := by
    obtain ⟨a,b,d,e,H,K⟩ := ok
    simp only [frame,hs.1,hs.2.1,hs.2.2,ht.1,ht.2.1,ht.2.2]
    refine ⟨a,b,d,e,?_,?_⟩
    · intro i ne
      obtain ⟨k,h⟩ := u.surjective (s i)
      rw [←h]
      exact H k (by rintro rfl; exact ne (s.injective (h.symm.trans hs.1.symm)))
    · intro i ne
      obtain ⟨k,h⟩ := v.surjective (t i)
      rw [←h]
      exact K k (by rintro rfl; exact ne (t.injective (h.symm.trans ht.1.symm)))
  by_cases A : (u 3,v 3)∈X
  · by_cases B : (u 3,v 4)∈X
    · by_cases C : (u 4,v 3)∈X
      · by_cases D : (u 4,v 4)∈X
        · have R := r 3 (by decide) A B
          have S := r 4 (by decide) C D
          have T := c 3 (by decide) A C
          have U := c 4 (by decide) B D
          obtain ⟨a,b,d,e,_,_⟩ := ok
          exact ⟨u,v,0,by simp [contained,absent,a,b,d,e,R,S,T,U]⟩
        · exact marked X mx (rev u) (rev v) (move _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩) D
      · exact marked X mx (rev u) v (move _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩) C
    · exact marked X mx u (rev v) (move _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩) B
  · exact marked X mx u v ok A

end MathPapers.Combinatorics.BKWTenFiveShape
