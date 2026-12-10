import MathPapers.Combinatorics.ERTThetaPairs
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The positive theta-family direction in Erdős–Rubin–Taylor, pp. 130–131.
The spine has n internal vertices. Two further independent vertices each
join the two ends of the spine. -/
namespace MathPapers.Combinatorics.ERTTheta

open Finset ERTPathLists ERTThetaPairs
variable {C : Type*}

abbrev Point (n : ℕ) := Fin (n+2) ⊕ Bool

def adjacent (n : ℕ) : Point n → Point n → Prop
  | .inl x,.inl y => x.val+1=y.val ∨ y.val+1=x.val
  | .inl x,.inr _ | .inr _,.inl x => x=0 ∨ x=Fin.last (n+1)
  | .inr _,.inr _ => False

def theta (n : ℕ) : SimpleGraph (Point n) where
  Adj := adjacent n
  symm := by rintro (x|x) (y|y) h <;> first | exact h | exact h.symm
  loopless := by rintro (x|x) h <;> simp [adjacent] at h

instance (n : ℕ) : DecidableRel (theta n).Adj := fun u v => by
  rcases u with u | u <;> rcases v with v | v <;> unfold theta adjacent <;> infer_instance

theorem palette_of_list (L : Finset C) (h : 2 ≤ L.card) : ∃ P : Palette C, ∀ b, P b ∈ L := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp h
  let f : Bool → C := fun i => if i then b else a
  have inj : Function.Injective f := by
    intro x y e
    cases x <;> cases y <;> simp_all [f]
  exact ⟨⟨f,inj⟩,by intro i; cases i <;> simp [f,ha,hb]⟩

theorem spine_proper {n : ℕ} (c : Fin (n+2) → C)
    (h : ∀ a : Fin (n+1), c a.castSucc ≠ c a.succ) {x y : Fin (n+2)}
    (adj : x.val+1=y.val ∨ y.val+1=x.val) : c x ≠ c y := by
  have forward (u v : Fin (n+2)) (eq : u.val+1=v.val) : c u ≠ c v := by
    let a : Fin (n+1) := ⟨u.val,by have := v.isLt; omega⟩
    have ex : a.castSucc = u := Fin.ext rfl
    have ey : a.succ = v := Fin.ext eq
    simpa [ex,ey] using h a
  exact adj.elim (forward x y) (fun e => (forward y x e).symm)

theorem theta_two_choosable (n : ℕ) (even : (n+1)%2=0) (L : Point n → Finset C)
    (two : ∀ v, 2 ≤ (L v).card) :
    ∃ c : Point n → C, (∀ v, c v ∈ L v) ∧ ∀ u v, (theta n).Adj u v → c u ≠ c v := by
  classical
  choose p hp using fun v => palette_of_list (L v) (two v)
  let A (x : Fin (n+2)) := p (.inl x)
  obtain ⟨i,j,h₀,h₁,path⟩ := ends (A 0) (A (Fin.last (n+1))) (p (.inr false)) (p (.inr true))
    (middle n A) (by rwa [middle_length])
  obtain ⟨k₀,l₀,r₀⟩ := h₀
  obtain ⟨k₁,l₁,r₁⟩ := h₁
  obtain ⟨d,mem,first,last,near⟩ := realize n A path
  let s : Bool → C := fun b => if b then p (.inr true) k₁ else p (.inr false) k₀
  have away (x : Fin (n+2)) (b : Bool) (endpt : x=0 ∨ x=Fin.last (n+1)) : d x ≠ s b := by
    rcases endpt with rfl | rfl
    · rw [first]
      cases b
      · exact l₀
      · exact l₁
    · rw [last]
      cases b
      · exact r₀.symm
      · exact r₁.symm
  refine ⟨Sum.elim d s,?_,?_⟩
  · rintro (x|b)
    · obtain ⟨v,hv⟩ := mem x
      change d x ∈ L (.inl x)
      rw [← hv]
      exact hp (.inl x) v
    · cases b
      · exact hp _ k₀
      · exact hp _ k₁
  · rintro (x|b) (y|a) h
    · exact spine_proper d near h
    · exact away x a h
    · exact (away y b h).symm
    · exact h.elim

theorem ert_theta (m : ℕ) (hm : 1 ≤ m) (L : Point (2*m-1) → Finset C)
    (two : ∀ v, 2 ≤ (L v).card) :
    ∃ c : Point (2*m-1) → C, (∀ v, c v ∈ L v) ∧ ∀ u v, (theta (2*m-1)).Adj u v → c u ≠ c v :=
  theta_two_choosable _ (by omega) L two

end MathPapers.Combinatorics.ERTTheta
