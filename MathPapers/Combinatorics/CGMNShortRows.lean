import MathPapers.Combinatorics.CGMNColumnSelection

/-! Sufficient conditions for the triangular lists on a rectangular
complete bipartite graph. Several short edges may share a column. -/
namespace MathPapers.Combinatorics.CGMNShortRows
open Finset CGMNColumnSelection CompleteTotalLists
variable {a b t : ℕ}

def prefixRows (k : Fin a) : Finset (Fin a) := univ.filter (fun i => i.val+k.val<a)

theorem prefix_size (k : Fin a) : (prefixRows k).card=a-k.val := by
  have eq : (prefixRows k).image Fin.val=range (a-k.val) := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    · intro h
      have hx := mem_range.mp h
      exact mem_image.mpr ⟨⟨x,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,rfl⟩
  simpa only [card_image_of_injective _ Fin.val_injective,card_range] using congrArg Finset.card eq

theorem excluded (G : Fin a → Finset (Fin t)) (k : Fin a) :
    univ \ eligible G k=(prefixRows k).biUnion (fun i => univ \ G i) := by
  ext j
  simp [eligible,prefixRows,not_forall]

theorem union_test (G : Fin a → Finset (Fin t)) (k : Fin a) :
    k.val+1≤(eligible G k).card ↔ ((prefixRows k).biUnion (fun i => univ \ G i)).card+k.val+1≤t := by
  have count := card_sdiff_add_card_eq_card (subset_univ (eligible G k))
  rw [excluded] at count
  simp only [card_univ,Fintype.card_fin] at count
  omega

theorem at_most_one (G : Fin a → Finset (Fin t)) (ht : a<t) (small : ∀ i,(univ \ G i).card≤1) :
    ∀ k : Fin a,k.val+1≤(eligible G k).card := by
  intro k
  apply (union_test G k).2
  have cap := card_biUnion_le_card_mul (prefixRows k) (fun i => univ \ G i) 1 (fun i _ => small i)
  rw [prefix_size,Nat.mul_one] at cap
  omega

theorem common_columns (G : Fin a → Finset (Fin t)) (C : Finset (Fin t)) (sz : a≤C.card) (all_rows : ∀ i,C⊆G i) :
    ∀ k : Fin a,k.val+1≤(eligible G k).card := by
  intro k
  have sub : C ⊆ eligible G k := fun j hj => mem_filter.mpr ⟨mem_univ _,fun i _ => all_rows i hj⟩
  exact (Nat.succ_le_of_lt k.isLt).trans (sz.trans (card_le_card sub))

theorem rectangle (a t : ℕ) (ht : a<t) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) (hl : ∀ i,t+2≤(L i).card) (hm : ∀ j,t≤(M j).card)
    (he : ∀ i j,t≤(N i j).card) (counts : ∀ k : Fin a,k.val+1≤(eligible (long N) k).card) :
    Nonempty (Coloring L M N) := by
  let b := t-(a+1)
  have size : t=b+a+1 := by dsimp [b]; omega
  clear_value b
  subst t
  exact profile L M N hl hm he counts

theorem short_per_row (ht : a<t) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) (hl : ∀ i,t+2≤(L i).card) (hm : ∀ j,t≤(M j).card)
    (he : ∀ i j,t≤(N i j).card) (short : ∀ i,(univ \ long N i).card≤1) : Nonempty (Coloring L M N) :=
  rectangle a t ht L M N hl hm he (at_most_one _ ht short)

theorem shared_long (ht : a<t) (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) (hl : ∀ i,t+2≤(L i).card) (hm : ∀ j,t≤(M j).card)
    (he : ∀ i j,t≤(N i j).card) (C : Finset (Fin t)) (hc : a≤C.card) (good : ∀ i,C⊆long N i) :
    Nonempty (Coloring L M N) :=
  rectangle a t ht L M N hl hm he (common_columns _ C hc good)

example : ∀ k : Fin 2,k.val+1≤(eligible (t:=4) (fun _ => {2,3}) k).card := by decide
example : ¬ (∀ k : Fin 2,k.val+1≤(eligible (t:=3) (fun _ => {2}) k).card) := by decide

end MathPapers.Combinatorics.CGMNShortRows
