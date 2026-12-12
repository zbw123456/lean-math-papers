import MathPapers.Combinatorics.BKWThresholdPalette

/-! A weighted induced-subgraph condition with edge lists of size D. -/
namespace MathPapers.Combinatorics.BKWThresholdPressure
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWNineRestriction BKWThresholdDrop BKWThresholdPalette
  BKWSectionSevenQuestions MZNCompleteBipartite
variable {n m D : ℕ}

def weight (G : Multi n m) (S : Nodes n) (x) := (star G x).card + (nbr G S x).card

def Excess (G : Multi n m) (D : ℕ) (S : Nodes n) :=
  (∀ x ∈ S, D+2 ≤ weight G S x) ∧ ∃ x ∈ S, D+2 < weight G S x

theorem obstruction (G : Multi n m) (bp : Bip G) (R : Input n ℕ)
    (two : ∀ x, 2 ≤ (pal R x).card) (budget : ∀ x, D+2 ≤ (pal R x).card + (star G x).card)
    (S : Nodes n) (bad : ¬ Can G R S) : ∃ T ⊆ S, Excess G D T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : ∃ x ∈ S, weight G S x < D+2
    · obtain ⟨x,hx,low⟩ := small
      have b := budget x
      unfold weight at low
      have no := mt (add G R S (x := x) (by omega)) bad
      obtain ⟨T,sub,ex⟩ := ih _ (erase_ssubset hx) no
      exact ⟨T,sub.trans (erase_subset ..),ex⟩
    push_neg at small
    refine ⟨S,Subset.refl _,small,?_⟩
    by_contra! h
    apply bad
    apply degree_lists G R S bp
    intro x hx
    have := h x hx
    unfold weight at this
    have := two x
    have := budget x
    omega

theorem extend (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (no : ∀ S, ¬ Excess G D S) (V : Input n ℕ)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card)
    (E : Input m ℕ) (w : Vector ℕ m) (good : BKWDecomposition.coloring G E w) :
    ∃ v, totalLegal G V E (v,w) := by
  let R := residual G V w
  have budget (x) : D+2 ≤ (pal R x).card + (star G x).card :=
    (hv x).trans (residual_count G V w x)
  have two (x) : 2 ≤ (pal R x).card := by
    have := (BKWSectionSeven.degree_le_max G x).trans cap
    have := budget x
    omega
  have ok : Can G R univ := by
    by_contra h
    obtain ⟨T,_,ex⟩ := obstruction G bp R two budget univ h
    exact no T ex
  obtain ⟨v,hv⟩ := finish G R ok
  exact ⟨v,extend_edges G V E v w good hv⟩

theorem strong (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (no : ∀ S, ¬ Excess G D S) : mixedChoosable G (D+2) (maxDegree G) := by
  intro V E hv he
  obtain ⟨w,_,good⟩ := edgeStage_correct G E bp he
  obtain ⟨v,ok⟩ := extend G bp cap no V hv E w good
  exact ⟨(v,w),ok⟩

theorem necessary (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (bad : ¬ mixedChoosable G (D+2) (D+1)) : ∃ S, Excess G D S := by
  by_contra! no
  exact bad (BKWCoreReduction.monotone_lists G (strong G bp cap no) le_rfl (by omega))

end MathPapers.Combinatorics.BKWThresholdPressure
