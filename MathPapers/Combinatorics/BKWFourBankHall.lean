import MathPapers.Combinatorics.BKWFourBankVolume

namespace MathPapers.Combinatorics.BKWFourBankHall
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWFourBankMatch

def exits (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (y : Fin n) :=
  univ.filter fun x => x≠y ∧ ∃ e, incident G x e ∧ incident G y e ∧
    ((E.get e).toFinset \ (V.get y).toFinset).Nonempty

def hall (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (T : Nodes n) :=
  ∀ S : Finset ↥T, S.card≤(S.biUnion fun y => exits G V E y.val).card

theorem ends (G : Multi n m) (x y : Fin n) (e) (ne : x≠y) (a : incident G x e) (b : incident G y e) :
    (G.first.get e=x ∧ G.second.get e=y) ∨ (G.first.get e=y ∧ G.second.get e=x) := by
  rcases a with h|h <;> rcases b with h'|h'
  · exact (ne (h.trans h'.symm)).elim
  · exact .inl ⟨h.symm,h'.symm⟩
  · exact .inr ⟨h'.symm,h.symm⟩
  · exact (ne (h.trans h'.symm)).elim

theorem extra (G : Multi n m) (V : Input n ℕ) (w : Vector ℕ m) (y) (e)
    (hy : incident G y e) (out : w.get e∉(V.get y).toFinset)
    (room : (star G y).card+2≤(V.get y).toFinset.card) :
    3≤((residual G V w).get y).toFinset.card := by
  let P := (V.get y).toFinset
  let Q := used G w y
  have eq : ((residual G V w).get y).toFinset=P \ Q := by
    ext c
    simp [P,Q,residual_mem]
  rw [eq]
  have sum := card_sdiff_add_card_inter P Q
  have deg : Q.card≤(star G y).card := card_image_le
  have strict : (P ∩ Q).card<Q.card := card_lt_card ⟨inter_subset_right,fun sub =>
    out (mem_inter.mp (sub (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩))).1⟩
  change _≤P.card at room
  omega

theorem escape (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (T : Nodes n) (side : T⊆shoreSet s true)
    (hv : ∀ y∈T, (star G y).card+2≤(V.get y).toFinset.card)
    (cover : hall G V E T) :
    ∃ w, coloring G E w ∧ ∀ y∈T, 3≤((residual G V w).get y).toFinset.card := by
  obtain ⟨x,inj,hx⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun y : ↥T => exits G V E y.val)).mp cover
  have pair (y : ↥T) : ∃ e, incident G (x y) e ∧ incident G y.val e ∧
      ((E.get e).toFinset \ (V.get y.val).toFinset).Nonempty := (mem_filter.mp (hx y)).2.2
  choose row ax ay fresh using pair
  choose c good using fresh
  have eq (y : ↥T) := ends G (x y) y.val (row y) (mem_filter.mp (hx y)).2.1 (ax y) (ay y)
  have right (y : ↥T) : s y.val=true := (mem_filter.mp (side y.property)).2
  have diff (y z : ↥T) : x y≠z.val := fun h =>
    bp _ (mem_univ _) _ (mem_univ _) ⟨row y,eq y⟩ ((congrArg s h).trans ((right z).trans (right y).symm))
  have which (y : ↥T) (u) (h : incident G u (row y)) : u=x y ∨ u=y.val := by
    rcases eq y with ⟨a,b⟩|⟨a,b⟩ <;> simp only [incident,a,b] at h <;> tauto
  have ind : independent G row := by
    intro y z u hy hz
    rcases which y u hy with a|a <;> rcases which z u hz with b|b
    · exact inj (a.symm.trans b)
    · exact (diff y z (a.symm.trans b)).elim
    · exact (diff z y (b.symm.trans a)).elim
    · exact Subtype.ext (a.symm.trans b)
  obtain ⟨w,ok,assigned⟩ := force G s bp E he row ind c (fun y =>
    List.mem_toFinset.mp (mem_sdiff.mp (good y)).1)
  exact ⟨w,ok,fun y hy => extra G V w y _ (ay ⟨y,hy⟩)
    (by rw [assigned]; exact (mem_sdiff.mp (good ⟨y,hy⟩)).2) (hv y hy)⟩

end MathPapers.Combinatorics.BKWFourBankHall
