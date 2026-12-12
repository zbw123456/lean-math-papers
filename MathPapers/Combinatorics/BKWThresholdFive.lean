import MathPapers.Combinatorics.BKWThresholdTwo

/-! The ERT improvement to five high vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdFive
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWThresholdDrop BKWThresholdPalette ERTCoreLists
  BKWSectionSevenQuestions MZNCompleteBipartite BKWThresholdHigh BKWThresholdPressure
  BKWThresholdSparse BKWThresholdSides
variable {n m k D : ℕ}

theorem obstruction (G : Multi n m) (bp : Bip G) (R : Input n ℕ)
    (two : ∀ x, 2 ≤ (pal R x).card) (budget : ∀ x, D+2 ≤ (pal R x).card + (star G x).card)
    (S : Nodes n) (bad : ¬ Can G R S) : ∃ T ⊆ S, Excess G D T ∧ ¬ twoOn G T := by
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
    refine ⟨S,Subset.refl _,⟨small,?_⟩,?_⟩
    · by_contra! h
      apply bad
      apply degree_lists G R S bp
      intro x hx
      have := h x hx
      unfold weight at this
      have := two x
      have := budget x
      omega
    · intro ok
      obtain ⟨f,mem,good⟩ := ok (pal R) (fun x _ => two x)
      exact bad ⟨f,fun x hx => List.mem_toFinset.mp (mem x hx),good⟩

theorem extend (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (no : ∀ S, Excess G D S → twoOn G S) (V : Input n ℕ)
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
    obtain ⟨T,_,ex,noTwo⟩ := obstruction G bp R two budget univ h
    exact noTwo (no T ex)
  obtain ⟨v,hv⟩ := finish G R ok
  exact ⟨v,extend_edges G V E v w good hv⟩

theorem strong (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (no : ∀ S, Excess G D S → twoOn G S) : mixedChoosable G (D+2) (maxDegree G) := by
  intro V E hv he
  obtain ⟨w,_,good⟩ := edgeStage_correct G E bp he
  obtain ⟨v,ok⟩ := extend G bp cap no V hv E w good
  exact ⟨(v,w),ok⟩

theorem criterion (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (few : (highSet G k).card ≤ 5) :
    ∀ S, Excess G D S → twoOn G S := by
  intro S ex
  obtain ⟨side,part⟩ := bp
  obtain ⟨b,h,l⟩ := rectangle G part cap half ex
  have sz := sizes side (highSet G k)
  apply restrict_lists G (contained G ex half)
  apply BKWThresholdTwo.layout G part _ b
  · cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  · cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem five (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (few : (highSet G k).card ≤ 5) :
    mixedChoosable G (D+2) (maxDegree G) :=
  strong G bp cap (criterion G bp cap half few)

end MathPapers.Combinatorics.BKWThresholdFive
