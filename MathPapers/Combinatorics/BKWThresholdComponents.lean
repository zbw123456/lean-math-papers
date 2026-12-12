import MathPapers.Combinatorics.BKWThresholdFive

/-! Two-choosable components of the high support suffice independently. -/
namespace MathPapers.Combinatorics.BKWThresholdComponents
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  ERTCoreLists BKWSectionSevenQuestions BKWThresholdHigh BKWThresholdPressure
  BKWThresholdSparse BKWThresholdSides
variable {n m k D : ℕ}

theorem opposite_size (G : Multi n m) {side} (bp : twoColor G univ side)
    (S : Nodes n) (x) : (nbr G S x).card ≤ (shore side S (!(side x))).card := by
  apply card_le_card
  intro y h
  obtain ⟨hy,e⟩ := mem_filter.mp h
  have ne := bp x (mem_univ _) y (mem_univ _) e
  exact mem_filter.mpr ⟨hy,by cases t : side x <;> cases u : side y <;> simp_all⟩

theorem small (G : Multi n m) (bp : Bip G) (S : Nodes n) (few : S.card ≤ 5) : twoOn G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases leaf : ∃ x ∈ S, (nbr G S x).card ≤ 1
    · obtain ⟨x,hx,h⟩ := leaf
      exact replace_leaf G x h (ih _ (erase_ssubset hx) ((card_le_card (erase_subset ..)).trans few))
    push_neg at leaf
    by_cases nil : S = ∅
    · subst S; intro L _; exact ⟨fun _ => 0,by simp,by simp⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr nil
    obtain ⟨side,part⟩ := bp
    obtain ⟨y,hy⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) (leaf x hx))
    obtain ⟨hy,link⟩ := mem_filter.mp hy
    have ne := part x (mem_univ _) y (mem_univ _) link
    have a := (leaf x hx).trans_le (opposite_size G part S x)
    have b := (leaf y hy).trans_le (opposite_size G part S y)
    have sz := sizes side S
    have two : 2 ≤ (shore side S false).card ∧ 2 ≤ (shore side S true).card := by
      cases h : side x <;> cases t : side y <;> simp [h,t] at a b ne <;> omega
    by_cases s : (shore side S false).card ≤ 2
    · exact BKWThresholdTwo.layout G part S false s (by simp; omega)
    · exact BKWThresholdTwo.layout G part S true (by omega) (by simp; omega)

theorem glue (G : Multi n m) (S : Nodes n) (each : ∀ x ∈ S, twoOn G (component G S x)) :
    twoOn G S := by
  classical
  intro L width
  have choose (T : Nodes n) : ∃ f : Fin n → ℕ, (∃ x ∈ S, T = component G S x) →
      (∀ x ∈ T, f x ∈ L x) ∧ ∀ x ∈ T, ∀ y ∈ T, linked G x y → f x ≠ f y := by
    by_cases p : ∃ x ∈ S, T = component G S x
    · obtain ⟨x,hx,rfl⟩ := p
      obtain ⟨f,mem,ok⟩ := each x hx L (fun y hy => width y ((component_spec G S hx).2.1 hy))
      exact ⟨f,fun _ => ⟨mem,ok⟩⟩
    · exact ⟨fun _ => 0,fun h => (p h).elim⟩
  choose f good using choose
  refine ⟨fun x => f (component G S x) x,?_,?_⟩
  · intro x hx
    exact (good _ ⟨x,hx,rfl⟩).1 x (component_spec G S hx).1
  · intro x hx y hy rel
    have h := component_spec G S hx
    have mem := h.2.2 x h.1 y hy rel
    dsimp only
    rw [component_eq_of_mem G hx mem]
    exact (good _ ⟨x,hx,rfl⟩).2 x h.1 y mem rel

theorem high_lists (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (ok : twoOn G (highSet G k)) :
    mixedChoosable G (D+2) (maxDegree G) :=
  BKWThresholdFive.strong G bp cap (fun _ ex => restrict_lists G (contained G ex half) ok)

theorem five_each (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (few : ∀ x ∈ highSet G k, (component G (highSet G k) x).card ≤ 5) :
    mixedChoosable G (D+2) (maxDegree G) :=
  high_lists G bp cap half (glue G _ fun x hx => small G bp _ (few x hx))

open BKWVariableLists BKWTotalColoring

theorem extend_five_each (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (few : ∀ x ∈ highSet G k, (component G (highSet G k) x).card ≤ 5)
    (V : Input n ℕ) (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card)
    (E : Input m ℕ) (w : Vector ℕ m) (good : BKWDecomposition.coloring G E w) :
    ∃ v, totalLegal G V E (v,w) :=
  BKWThresholdFive.extend G bp cap
    (fun _ ex => restrict_lists G (contained G ex half) (glue G _ fun x hx => small G bp _ (few x hx)))
    V hv E w good

end MathPapers.Combinatorics.BKWThresholdComponents
