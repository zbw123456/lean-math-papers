import MathPapers.Combinatorics.BKWThresholdStable

/-! A nonempty stable set at mixed budgets must contain a heavy edge. -/
namespace MathPapers.Combinatorics.BKWThresholdHeavy
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenState
  BKWThresholdKernel BKWThresholdPeel BKWThresholdSupport BKWForestBundles
variable {n m D : ℕ}

theorem excluding (G : Multi n m) {S : Nodes n} {x} (hx : x ∈ S) (y) (hne : x ≠ y) :
    (nbr G S x).card ≤ (atVertex G S x \ atVertex G S y).card + 1 := by
  let T := atVertex G S x \ atVertex G S y
  have sub : nbr G S x ⊆ insert y (T.image (opposite G x)) := by
    intro z h
    by_cases hz : z = y
    · exact mem_insert.mpr (.inl hz)
    apply mem_insert.mpr
    right
    obtain ⟨hit,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp h
    · refine mem_image.mpr ⟨e,mem_sdiff.mpr ⟨(BKWThresholdRoom.mem_rows G ..).mpr
        ⟨hx,hit,Or.inl rfl⟩,fun p => ?_⟩,by simp [opposite]⟩
      exact ((BKWThresholdRoom.mem_rows G ..).mp p).2.2.elim hne.symm (Ne.symm hz)
    · refine mem_image.mpr ⟨e,mem_sdiff.mpr ⟨(BKWThresholdRoom.mem_rows G ..).mpr
        ⟨hit,hx,Or.inr rfl⟩,fun p => ?_⟩,by simp [opposite,G.distinct]⟩
      exact ((BKWThresholdRoom.mem_rows G ..).mp p).2.2.elim (Ne.symm hz) hne.symm
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

theorem heavy (G : Multi n m) {S : Nodes n} (non : S.Nonempty)
    (ok : Stable G (D+2) (D+1) S) :
    ∃ e ∈ rows G S, D+1 ≤ (pair G S e).card := by
  obtain ⟨x,hx,least⟩ := exists_min_image S (fun z => (atVertex G S z).card) non
  by_contra! h
  have light (e) (he : addRow G S x e) : (pair G S e).card < D+1 :=
    h e (mem_filter.mpr ⟨mem_univ _,he.1,he.2.1⟩)
  apply ok x hx
  refine ⟨?_,light⟩
  by_cases nil : atVertex G S x = ∅
  · have := neighbors G S hx
    rw [nil,card_empty] at *
    omega
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr nil
  have hr := (BKWThresholdRoom.mem_rows G ..).mp he
  let y := opposite G x e
  have ne : x ≠ y := by
    rcases BKWSevenAlternator.ends G hr.2.2 with ⟨u,v⟩|⟨u,v⟩
    · exact fun eq => G.distinct e (u.symm.trans (eq.trans v))
    · exact fun eq => G.distinct e (u.symm.trans (eq.trans v)).symm
  have small := least y (mem_filter.mp (other_mem G hr)).1
  have count := excluding G hx y ne
  have top := light e hr
  rw [pair_eq G S hr.2.2] at top
  change (atVertex G S x ∪ atVertex G S y).card < _ at top
  have sum := card_sdiff_add_card_inter (atVertex G S x) (atVertex G S y)
  have := card_union_add_card_inter (atVertex G S x) (atVertex G S y)
  omega

open BKWSectionSevenQuestions BKWThresholdTransfer BKWNineRestriction

theorem empty (G : Multi n m) (light : ∀ e, (pair G univ e).card ≤ D) :
    kernel G (D+2) (D+1) = ∅ := by
  by_contra bad
  obtain ⟨e,_,h⟩ := heavy G (nonempty_iff_ne_empty.mpr bad) (greatest G (D+2) (D+1)).1
  exact Nat.not_succ_le_self D (h.trans ((card_le_card (pair_mono G (subset_univ _) e)).trans (light e)))

theorem vacuous (G : Multi n m) (zero : n = 0) (a b) : mixedChoosable G a b := by
  subst n
  have none (e : Fin m) : False := Fin.elim0 (G.first.get e)
  intro V E _ _
  exact ⟨(Vector.ofFn Fin.elim0,Vector.ofFn fun e => (none e).elim),
    ⟨fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩,
    ⟨fun e => (none e).elim,fun e => (none e).elim⟩,fun e => (none e).elim⟩

theorem light_graph (G : Multi n m) (light : ∀ e, (pair G univ e).card ≤ D) :
    mixedChoosable G (D+2) (D+1) := by
  apply (iff_kernel ..).mpr
  apply vacuous
  rw [empty G light]
  simp [size,ids]

end MathPapers.Combinatorics.BKWThresholdHeavy
