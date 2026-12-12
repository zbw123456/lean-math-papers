import MathPapers.Combinatorics.BKWTenFourBoardGraph

/-! A missing perfect matching, or two disjoint two-leaf stars in the complement. -/
namespace MathPapers.Combinatorics.BKWTenFiveFrame
open Finset BKWTenFourMaximal
abbrev I := Fin 5

theorem order (x a b : I) (xa : x≠a) (xb : x≠b) (ab : a≠b) :
    ∃ f : I ≃ I, f 0=x ∧ f 1=a ∧ f 2=b := by
  obtain ⟨c,d,h⟩ := (by decide : ∀ i j k : I, i≠j → i≠k → j≠k →
    ∃ c d : I, ∀ u v : I, ![i,j,k,c,d] u = ![i,j,k,c,d] v → u=v) x a b xa xb ab
  exact ⟨Equiv.ofBijective ![x,a,b,c,d]
    (Finite.injective_iff_bijective.mp (fun {u v} => h u v)),rfl,rfl,rfl⟩

def frame (X : Board 5 5) (u v : I ≃ I) :=
    (u 0,v 1)∉X ∧ (u 0,v 2)∉X ∧ (u 1,v 0)∉X ∧ (u 2,v 0)∉X ∧
    (∀ i, i≠0 → (u i,v 1)∈X ∧ (u i,v 2)∈X) ∧
    (∀ j, j≠0 → (u 1,v j)∈X ∧ (u 2,v j)∈X)

theorem fork (X : Board 5 5) (mx : maximal 4 X) :
    (∃ f : I ≃ I, ∀ i, (i,f i)∉X) ∨ ∃ u v, frame X u v := by
  obtain ⟨rows,cols,leaf⟩ := five_by_five X mx
  choose f hf using rows
  choose g hg using cols
  simp [row] at hf
  simp [col] at hg
  by_cases a : Function.Injective f
  · exact .inl ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp a),hf⟩
  by_cases b : Function.Injective g
  · let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp b)
    left
    refine ⟨e.symm,fun i => ?_⟩
    have z : (e (e.symm i),e.symm i)∉X := hg _
    rwa [e.apply_symm_apply] at z
  unfold Function.Injective at a b
  push_neg at a b
  obtain ⟨p,q,h,pq⟩ := a
  obtain ⟨r,s,k,rs⟩ := b
  have P := hf p
  have Q := hf q
  rw [←h] at Q
  have R := hg r
  have S := hg s
  rw [←k] at S
  have many {A : Finset I} {x y : I} (ne : x≠y) (xA : x∈A) (yA : y∈A) : A.card≠1 := by
    intro eq
    obtain ⟨z,hz⟩ := card_eq_one.mp eq
    exact ne ((mem_singleton.mp (hz ▸ xA : x∈{z})).trans (mem_singleton.mp (hz ▸ yA : y∈{z})).symm)
  have hc : (col X (f p))ᶜ.card≠1 := many pq (by simp_all [col]) (by simp_all [col])
  have hr : (row X (g r))ᶜ.card≠1 := many rs (by simp_all [row]) (by simp_all [row])
  have meet : (g r,f p)∈X := by
    by_contra miss
    exact hr ((leaf _ _ miss).resolve_right hc)
  obtain ⟨u,u0,u1,u2⟩ := order (g r) p q (fun e => P (e ▸ meet)) (fun e => Q (e ▸ meet)) pq
  obtain ⟨v,v0,v1,v2⟩ := order (f p) r s (fun e => R (e ▸ meet)) (fun e => S (e ▸ meet)) rs
  refine .inr ⟨u,v,?_⟩
  simp only [frame,u0,u1,u2,v0,v1,v2]
  refine ⟨R,S,P,Q,?_,?_⟩
  · intro i ne
    have hit (j) (miss : (g r,j)∉X) : (u i,j)∈X := by
      by_contra out
      exact many (show u i≠g r by rw [←u0]; exact u.injective.ne ne)
        (show u i∈(col X j)ᶜ by simp_all [col]) (by simp_all [col]) ((leaf _ _ miss).resolve_left hr)
    exact ⟨hit _ R,hit _ S⟩
  · intro j ne
    have hit (i) (miss : (i,f p)∉X) : (i,v j)∈X := by
      by_contra out
      exact many (show v j≠f p by rw [←v0]; exact v.injective.ne ne)
        (show v j∈(row X i)ᶜ by simp_all [row]) (by simp_all [row]) ((leaf _ _ miss).resolve_right hc)
    exact ⟨hit _ P,hit _ Q⟩

end MathPapers.Combinatorics.BKWTenFiveFrame
