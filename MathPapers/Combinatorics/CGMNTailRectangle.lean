import MathPapers.Combinatorics.CGMNAugmentedDirections

/-! Restrict the exact profile of CGMN Proposition 12 to any ordered
selection of rows. Placing the rows last makes the number of long
edge lists independent of the larger shore. -/
namespace MathPapers.Combinatorics.CGMNTailRectangle
open Finset Function CompleteTotalLists
variable {a b r : ℕ}

noncomputable def fill (place : Fin a ↪ Fin r) (L : Fin a → Finset ℕ) (size : ℕ) : Fin r → Finset ℕ :=
  Function.extend place L (fun _ => range size)

theorem read (place : Fin a ↪ Fin r) (L : Fin a → Finset ℕ) (size) (i : Fin a) :
    fill place L size (place i) = L i := place.injective.extend_apply ..

theorem fill_room (place : Fin a ↪ Fin r) (L : Fin a → Finset ℕ) (size : ℕ) (need : Fin r → ℕ)
    (old : ∀ i,need (place i) ≤ (L i).card) (extra : ∀ x,need x≤size) (x : Fin r) :
    need x ≤ (fill place L size x).card := by
  by_cases h : ∃ i,place i=x
  · obtain ⟨i,rfl⟩ := h
    simpa only [read] using old i
  · simpa only [fill,Function.extend_apply' _ _ _ h,card_range] using extra x

theorem embedded (place : Fin a ↪ Fin r) (col : Equiv.Perm (Fin (r+1)))
    (L : Fin a → Finset ℕ) (M : Fin (r+1) → Finset ℕ) (N : Fin a → Fin (r+1) → Finset ℕ)
    (hl : ∀ i,r+3≤(L i).card) (hm : ∀ j,r+1≤(M j).card)
    (he : ∀ i j,r+1+JanssenRectangle.high (place i) j ≤ (N i (col j)).card) :
    Nonempty (Coloring L M N) := by
  let V := fill place L (r+3)
  let E := fun i j => fill place (fun x => N x (col j)) (r+2) i
  have large (i : Fin r) (j : Fin (r+1)) : r+1+JanssenRectangle.high i j ≤ (E i j).card := by
    apply fill_room place _ _ (fun x => r+1+JanssenRectangle.high x j) (fun x => he x j)
    intro x
    unfold JanssenRectangle.high
    split <;> omega
  obtain ⟨w⟩ := CGMNAugmentedDirections.profile_coloring V (M ∘ col) E
    (fill_room place L _ (fun _ => r+3) hl (fun _ => le_rfl)) (fun j => hm (col j)) large
  refine ⟨⟨fun i => w.l (place i),fun j => w.b (col.symm j),fun i j => w.e (place i) (col.symm j),
    ?_,?_,?_,fun i j => w.across _ _,fun i j => w.atLeft _ _,fun i j => w.atRight _ _,
    fun i => (w.inRow (place i)).comp col.symm.injective,fun j => (w.inColumn (col.symm j)).comp place.injective⟩⟩
  · intro i
    simpa only [V,read] using w.lm (place i)
  · intro j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using w.bm (col.symm j)
  · intro i j
    simpa only [E,read,Equiv.apply_symm_apply] using w.em (place i) (col.symm j)

def tail (b : ℕ) : Fin a ↪ Fin (b+a) :=
  ⟨fun i => ⟨b+i.val,Nat.add_lt_add_left i.isLt b⟩,fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

def extra (i : Fin a) (j : Fin (b+a+1)) : ℕ :=
  if j.val≠0 ∧ i.val+j.val<a+1 then 1 else 0

theorem tail_high (i : Fin a) (j : Fin (b+a+1)) : JanssenRectangle.high (tail b i) j=extra i j := by
  simp only [JanssenRectangle.high,extra,tail,Function.Embedding.coeFn_mk]
  split <;> split <;> omega

theorem ordered (col : Equiv.Perm (Fin (b+a+1))) (L : Fin a → Finset ℕ)
    (M : Fin (b+a+1) → Finset ℕ) (N : Fin a → Fin (b+a+1) → Finset ℕ)
    (hl : ∀ i,b+a+3≤(L i).card) (hm : ∀ j,b+a+1≤(M j).card)
    (he : ∀ i j,b+a+1+extra i j ≤ (N i (col j)).card) : Nonempty (Coloring L M N) :=
  embedded (tail b) col L M N hl hm (fun i j => by simpa only [tail_high] using he i j)

theorem count (i : Fin a) :
    (univ.filter (fun j : Fin (b+a+1) => extra i j=1)).card=a-i.val := by
  let set := univ.filter (fun j : Fin (b+a+1) => extra i j=1)
  have interval : set.image Fin.val=Ico 1 (a+1-i.val) := by
    ext j
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hj).2
      unfold extra at this
      split at this <;> simp_all only [mem_Ico,zero_ne_one]
      omega
    · intro h
      obtain ⟨lo,hi⟩ := mem_Ico.mp h
      let col : Fin (b+a+1) := ⟨j,by omega⟩
      have h : col.val≠0 ∧ i.val+col.val<a+1 := by dsimp [col]; omega
      exact mem_image.mpr ⟨col,mem_filter.mpr ⟨mem_univ _,if_pos h⟩,rfl⟩
  have ac := congrArg Finset.card interval
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ac
  change set.card=a-i.val
  omega

theorem total (a b : ℕ) :
    2*(∑ i : Fin a,(univ.filter (fun j : Fin (b+a+1) => extra i j=1)).card)=a*(a+1) := by
  simp_rw [count]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [Nat.mul_add,ih]
    ring

end MathPapers.Combinatorics.CGMNTailRectangle
