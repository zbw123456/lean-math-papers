import MathPapers.Combinatorics.ACKBinaryPositive

/-! A triangle followed by disjoint binary pairs gives the matching obstruction. -/
namespace MathPapers.Combinatorics.ACKBinaryExact
open Finset ACKTransversals HMTPartitionLayers ACKBinaryPositive
variable {a b q t : ℕ}

theorem fewer (ok : shoreChoosable a b 2 q) (le : t≤b) : shoreChoosable a t 2 q := by
  intro L R hl hr
  let T (u : Fin b) := if h : u.val<t then R ⟨u.val,h⟩ else range q
  have large (u) : q≤(T u).card := by unfold T; split; exact hr _; simp
  obtain ⟨A,hit,avoid⟩ := ok L T hl large
  refine ⟨A,hit,fun j => ?_⟩
  have eq : T (Fin.castLE le j)=R j := by simp [T,j.isLt]
  simpa only [eq] using avoid (Fin.castLE le j)

theorem shrink (ok : shoreChoosable (a+1) (b*2) 2 (q+1)) : shoreChoosable a b 2 q := by
  intro L R hl hr
  let f (z : ℕ) := z+2
  have inj : Function.Injective f := by intro x y h; unfold f at h; omega
  let U : Fin (a+1) → Finset ℕ := Fin.cons {0,1} (fun i => (L i).image f)
  let pair : Fin (b*2) ≃ Fin b × Fin 2 := finProdFinEquiv.symm
  let T (u : Fin (b*2)) := insert (pair u).2.val ((R (pair u).1).image f)
  have size (i) : 2≤(U i).card := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U]
    · simpa [U,card_image_of_injective _ inj] using hl j
  have room (u) : q+1≤(T u).card := by
    have out : (pair u).2.val∉(R (pair u).1).image f := by
      intro h
      obtain ⟨x,_,e⟩ := mem_image.mp h
      unfold f at e
      omega
    unfold T; rw [card_insert_of_not_mem out,card_image_of_injective _ inj]
    exact Nat.add_le_add_right (hr _) 1
  obtain ⟨A,hit,avoid⟩ := ok U T size room
  obtain ⟨z,hz,inside⟩ := hit 0
  have zsmall : z<2 := by simp [U] at hz; omega
  let C := (A.filter (2≤·)).image (fun z => z-2)
  refine ⟨C,fun i => ?_,fun j => ?_⟩
  · obtain ⟨y,hy,yes⟩ := hit i.succ
    simp only [U,Fin.cons_succ] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,mem_image.mpr ⟨f x,mem_filter.mpr ⟨yes,by simp [f]⟩,by simp [f]⟩⟩
  · obtain ⟨y,hy,no⟩ := avoid (pair.symm (j,⟨z,zsmall⟩))
    simp only [T,Equiv.apply_symm_apply,mem_insert] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hy.resolve_left (fun e => no (e.symm ▸ inside)))
    refine ⟨x,hx,fun bad => ?_⟩
    obtain ⟨u,hu,eq⟩ := mem_image.mp bad
    exact no ((show u=f x by have := (mem_filter.mp hu).2; unfold f; omega) ▸ (mem_filter.mp hu).1)

def triangle : Fin 3 → Finset ℕ := ![{0,1},{1,2},{2,0}]

theorem triangle_bad : ¬shoreChoosable 3 3 2 2 := by
  intro good
  have size : ∀ i, 2≤(triangle i).card := by decide
  obtain ⟨A,hits,avoid⟩ := good triangle triangle size size
  have both (i : Fin 3) : (∃ x∈triangle i, x∈A) ∧ (∃ x∈triangle i, x∉A) := ⟨hits i,avoid i⟩
  have h := both 0
  have k := both 1
  have l := both 2
  simp [triangle] at h k l
  tauto

theorem obstruction (a : ℕ) : ¬shoreChoosable (a+3) (3*2^a) 2 (a+2) := by
  induction a with
  | zero => exact triangle_bad
  | succ a ih =>
    rw [pow_succ,←Nat.mul_assoc]
    exact fun good => ih (shrink good)

theorem exact_threshold : shoreChoosable (a+3) b 2 (a+2) ↔ b<3*2^a := by
  refine ⟨fun good => ?_,positive⟩
  by_contra! long
  exact obstruction a (fewer good long)

theorem five_rows : shoreChoosable 5 11 2 4 ∧ ¬shoreChoosable 5 12 2 4 :=
  ⟨(exact_threshold (a:=2)).2 (by decide),obstruction 2⟩

end MathPapers.Combinatorics.ACKBinaryExact
