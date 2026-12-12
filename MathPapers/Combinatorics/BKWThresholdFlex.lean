import MathPapers.Combinatorics.BKWThresholdPiece

/-! The outside may contain tight components if they have a circuit in their simple support. -/
namespace MathPapers.Combinatorics.BKWThresholdFlex
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWThresholdDrop BKWThresholdPalette
  BKWThresholdPiece BKWThresholdValent BKWThresholdValentSlack BKWThresholdPressure
variable {n m D c : ℕ}

def Flexible (G : Multi n m) (D c : ℕ) :=
  ∀ x ∈ outside G D, (∃ y ∈ component G (outside G D) x, weight G univ y < D+c) ∨
    Circuit G (component G (outside G D) x)

theorem loss (G : Multi n m) (R : Input n ℕ) (p : Paint n ℕ) (x)
    (budget : D+c ≤ (pal R x).card + (star G x).card) :
    D+c + (nbr G (outside G D) x).card ≤
      (pal (residual G (top G D) R p) x).card + weight G univ x := by
  have split := nbr_split G univ (top G D) (subset_univ _) x
  have seen := used_le G (top G D) p x
  have le : (pal R x).card ≤ (pal R x \ used G (top G D) p x).card + (used G (top G D) p x).card := card_le_card_sdiff_add_card
  rw [pal_residual]
  unfold weight outside
  omega

theorem fill (G : Multi n m) (bp : Bip G) (R : Input n ℕ)
    (budget : ∀ x, D+c ≤ (pal R x).card + (star G x).card)
    (weak : ∀ x ∉ top G D, weight G univ x ≤ D+c) (flex : Flexible G D c) (p : Paint n ℕ) :
    ∃ q, valid G (outside G D) (residual G (top G D) R p) q := by
  let L := residual G (top G D) R p
  apply BKWThresholdPiece.glue
  intro x hx
  let S := component G (outside G D) x
  have sub : S ⊆ outside G D := (component_spec G _ hx).2.1
  have bound (y) : D+c + (nbr G S y).card ≤ (pal L y).card + weight G univ y :=
    (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _).trans
      (loss G R p y (budget y))
  apply BKWThresholdPiece.piece G bp _ _ (component_connected G _ _)
  · intro y hy
    have := bound y
    have := weak y (mem_sdiff.mp (sub hy)).2
    change (nbr G S y).card ≤ (pal L y).card
    omega
  · rcases flex x hx with ⟨y,hy,small⟩|circ
    · have := bound y
      exact Or.inl ⟨y,hy,show (nbr G S y).card < (pal L y).card by omega⟩
    · exact Or.inr circ

theorem complete (G : Multi n m) (bp : Bip G) (R : Input n ℕ)
    (budget : ∀ x, D+c ≤ (pal R x).card + (star G x).card)
    (weak : ∀ x ∉ top G D, weight G univ x ≤ D+c) (flex : Flexible G D c)
    (ok : Choose G (top G D) c) : ∃ v, vertexLegal G R v := by
  have room (x) (hx : x ∈ top G D) : c ≤ (pal R x).card := by
    have h := budget x
    rw [(mem_filter.mp hx).2] at h
    omega
  obtain ⟨f,mem,good⟩ := ok (pal R) room
  obtain ⟨p,hp⟩ := to_paint G R (top G D) ⟨f,fun x hx => List.mem_toFinset.mp (mem x hx),good⟩
  obtain ⟨q,hq⟩ := fill G bp R budget weak flex p
  have all := merge_valid G _ _ _ _ _ hp hq
  have eq : top G D ∪ outside G D = univ := union_sdiff_of_subset (subset_univ _)
  rw [eq] at all
  obtain ⟨v,_,legal⟩ := decode_valid G R _ all
  exact ⟨v,legal⟩

end MathPapers.Combinatorics.BKWThresholdFlex
