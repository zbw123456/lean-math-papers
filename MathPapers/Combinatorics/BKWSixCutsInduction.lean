import MathPapers.Combinatorics.BKWBridgeGlue
import MathPapers.Combinatorics.BKWRegularBridge

/-! Colour compact induced subgraphs on either side of a cut of size at most one.
The induction parameter counts vertices, including isolated vertices. -/
namespace MathPapers.Combinatorics.BKWSixCutsInduction
open BKWCut BKWRegularize BKWSixRemainder BKWInducedTotal BKWBridgeGlue BKWVertexGraph
open BKWTutteGadget (cutEdges)
variable {n m : ℕ}

def splittable (G : Multi n m) := ∃ s : Fin n → Bool,
  (∀ b, ∃ x, s x = b) ∧ (BKWTutteGadget.cutEdges G s).card ≤ 1

theorem core (G : Multi n m) (h : ¬splittable G) :
    connected G Finset.univ ∧ ∀ s, crossing G s ≠ 1 := by
  constructor
  · intro K _ kn ks
    obtain ⟨y,hy⟩ : ∃ y, y ∉ K := by
      by_contra! all
      exact ks (Finset.eq_univ_of_forall all)
    obtain ⟨x,hx⟩ := kn
    let s (z : Fin n) := decide (z ∈ K)
    have both : ∀ b, ∃ z, s z = b := by
      intro b; cases b
      · exact ⟨y,by simp [s,hy]⟩
      · exact ⟨x,by simp [s,hx]⟩
    have big : 1 < (BKWTutteGadget.cutEdges G s).card := by
      by_contra! le
      exact h ⟨s,both,le⟩
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (BKWTutteGadget.cutEdges G s).card)
    have diff := (Finset.mem_filter.mp he).2
    by_cases a : G.first.get e ∈ K <;> by_cases b : G.second.get e ∈ K
    · simp [s,a,b] at diff
    · exact ⟨_,a,_,Finset.mem_univ _,b,e,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,b,_,Finset.mem_univ _,a,e,Or.inr ⟨rfl,rfl⟩⟩
    · simp [s,a,b] at diff
  · intro s one
    change (BKWTutteGadget.cutEdges G s).card = 1 at one
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (BKWTutteGadget.cutEdges G s).card)
    have diff := (Finset.mem_filter.mp he).2
    apply h ⟨s,_,one.le⟩
    intro b
    by_cases a : s (G.first.get e) = b
    · exact ⟨_,a⟩
    · exact ⟨G.second.get e,by cases b <;> cases aa : s (G.first.get e) <;> cases bb : s (G.second.get e) <;> simp_all⟩

theorem anchors (G : Multi n m) (s : Fin n → Bool) (both : ∀ b, ∃ x, s x = b)
    (one : (BKWTutteGadget.cutEdges G s).card ≤ 1) :
    ∃ a : Bool → Fin n, (∀ e, ¬sameSide G s e → ∀ x, incident G x e → x = a (s x)) ∧
      ∀ e f, ¬sameSide G s e → ¬sameSide G s f → e = f := by
  have uniq (e f) (a : ¬sameSide G s e) (b : ¬sameSide G s f) : e = f :=
    Finset.card_le_one.mp one _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)
  by_cases h : ∃ t, ¬sameSide G s t
  · obtain ⟨t,ht⟩ := h
    let a := fun b => if s (G.first.get t) = b then G.first.get t else G.second.get t
    refine ⟨a,?_,uniq⟩
    intro e he x hx
    obtain rfl := uniq t e ht he
    rcases hx with rfl | rfl
    · simp [a]
    · exact (if_neg ht).symm
  · exact ⟨fun b => (both b).choose,fun e he => (h ⟨e,he⟩).elim,uniq⟩

theorem reduce (D : ℕ) (two : 2 ≤ D)
    (base : ∀ {i j} (H : Multi i j), (∀ x, (star H x).card ≤ D) → connected H Finset.univ →
      (∀ s, crossing H s ≠ 1) → ∃ w : Colors i j (budget D), ordinary H w)
    (G : Multi n m) (bound : ∀ x, (star G x).card ≤ D) :
    ∃ w : Colors n m (budget D), ordinary G w := by
  classical
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases can : splittable G
    · obtain ⟨s,both,one⟩ := can
      have halves (b : Bool) : ∃ w : Colors n m (budget D), locally G (shore s b) w := by
        obtain ⟨x,hx⟩ := both (!b)
        have smaller := fewer (shore s b) (x := x) (by cases b <;> simp_all [shore])
        obtain ⟨w,ok⟩ := ih _ smaller (induced G (shore s b)) (fun z => (degree_le G _ z).trans (bound _))
        exact ⟨_,lift_correct G _ ⟨0,by unfold budget; omega⟩ ok⟩
      obtain ⟨a,c,u⟩ := anchors G s both one
      exact glue G s (fun b => (halves b).choose) (fun b => (halves b).choose_spec)
        (by unfold budget; omega) (fun x => by have := bound x; unfold budget; omega) a c u
    · exact base G bound (core G can).1 (core G can).2

theorem at_least_four (G : Multi n m) (D : ℕ) (four : 4 ≤ D) (bound : ∀ x, (star G x).card ≤ D) :
    ∃ w : Colors n m (budget D), ordinary G w := by
  apply reduce D (by omega) _ G bound
  intro i j H le con free
  let d := BKWSixCompletion.deficit H D
  obtain ⟨T,fac⟩ := BKWRegularBridge.two_factor_completion H D (by omega) le con free
  have reg := BKWSixCompletion.complete_regular H D le
  obtain ⟨w,_,pw⟩ := BKWSixEvenColor.colorFactor_correct (BKWSixCompletion.complete H d) D four
    (fun x => (reg x).le) fac
  exact ⟨_,BKWSixCompletion.restrict_correct H d pw⟩

end MathPapers.Combinatorics.BKWSixCutsInduction
