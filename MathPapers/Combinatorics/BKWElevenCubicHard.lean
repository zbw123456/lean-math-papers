import MathPapers.Combinatorics.BKWElevenCubicCover
import MathPapers.Combinatorics.BKWElevenCubicProfile
import MathPapers.Combinatorics.BKWElevenCubicCases
import MathPapers.Combinatorics.BKWCubicTenTransfer

/-! Transfer the nonuniform table budgets through both vertex and edge relabellings. -/
namespace MathPapers.Combinatorics.BKWElevenCubicHard
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWFourFiveTransfer
open BKWCubicTenBoardProof BKWCubicTenTransfer BKWElevenCubicTables BKWSevenPaint BKWCubicPullback
open BKWShorePrecolor
variable {n m : ℕ}

theorem transferProfile (G : Multi n m) (hs : simple G) (t : Fin n → Bool) (edges : m=9)
    (h : Fin 7) (v : Fin n ↪ Fin 8) (left : ∀ x, (v x).val<5 ↔ t x=false)
    (links : ∀ x y, linked G x y → linked (graph h) (v x) (v y)) :
    BKWElevenCubicProfile.admits G t := by
  classical
  intro V E hv he
  let H := graph h
  obtain ⟨r,ends⟩ := BKWCubicSubgraph.rows G H v hs links
  have onto : Function.Surjective r := by
    subst m
    exact Finite.surjective_of_injective r.injective
  have bound (x) : (star H (v x)).card ≤ (star G x).card := by
    have sub : star H (v x) ⊆ (star G x).map r := by
      intro f hf
      obtain ⟨e,rfl⟩ := onto f
      have mem : v x ∈ s(H.first.get (r e),H.second.get (r e)) := Sym2.mem_iff.mpr (mem_filter.mp hf).2
      rw [ends] at mem
      exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(Sym2.mem_iff.mp mem).imp
        (fun a => v.injective a) (fun a => v.injective a)⟩,rfl⟩
    exact (card_le_card sub).trans_eq (card_map _)
  have orient : ∀ a : Fin 7, ∀ e, ((graph a).first.get e).val<5 ∧ 5≤((graph a).second.get e).val := by decide
  have start (e) : H.first.get (r e)=v (preEnd G t e) := by
    have o : (H.first.get (r e)).val<5 ∧ 5≤(H.second.get (r e)).val := orient h _
    rcases Sym2.eq_iff.mp (ends e) with ⟨a,_⟩|⟨a,b⟩
    · have eq := (left (G.first.get e)).mp (a ▸ o.1)
      simpa [preEnd,eq] using a
    · have ne : t (G.first.get e)≠false := fun eq => (not_lt.mpr o.2) (b.symm ▸ (left _).mpr eq)
      simpa [preEnd,Bool.eq_true_of_not_eq_false ne] using a
  have rv (x) : vNeed H (v x) ≤ (V.get x).toFinset.card := by
    apply le_trans _ (hv x)
    unfold vNeed
    simp only [left]
    cases t x <;> simp [bound x]
  have re (e) : eNeed H (r e) ≤ (E.get e).toFinset.card := by
    unfold eNeed
    rw [start]
    exact (Nat.add_le_add_right (bound _) 1).trans (he e)
  obtain ⟨S,sv,oldV⟩ := extend_lists v (fun x => (V.get x).toFinset) (vNeed H) rv
  obtain ⟨T,te,oldE⟩ := extend_lists r (fun e => (E.get e).toFinset) (eNeed H) re
  let VS := Vector.ofFn fun x => (S x).sort (·≤·)
  let ET := Vector.ofFn fun e => (T e).sort (·≤·)
  obtain ⟨⟨u,w⟩,legal⟩ := BKWElevenCubicCases.lists h VS ET (fun x => by simpa [VS,BKWRegularize.row_get] using sv x)
    (fun e => by simpa [ET,BKWRegularize.row_get] using te e)
  have old := BKWCoreInduced.legal_on_items H VS ET u w legal
  have inc (x e) (h : incident G x e) : incident H (v x) (r e) := by
    have mem : v x ∈ s(v (G.first.get e),v (G.second.get e)) := Sym2.mem_iff.mpr (h.imp (congrArg v) (congrArg v))
    exact Sym2.mem_iff.mp ((ends e).symm ▸ mem)
  have touching (e f) (h : touch G e f) : touch H (r e) (r f) := by
    obtain first|second := h
    · have h' := inc _ _ (Or.inl rfl : incident G (G.first.get e) e)
      rcases h' with eq|eq
      · exact Or.inl (eq ▸ inc _ _ first)
      · exact Or.inr (eq ▸ inc _ _ first)
    · have h' := inc _ _ (Or.inr rfl : incident G (G.second.get e) e)
      rcases h' with eq|eq
      · exact Or.inl (eq ▸ inc _ _ second)
      · exact Or.inr (eq ▸ inc _ _ second)
  let c : Item n m → ℕ := Sum.elim (fun x => u.get (v x)) (fun e => w.get (r e))
  apply total_of_items G V E c
  · rintro (x|e)
    · have found : u.get (v x) ∈ S (v x) := by simpa [VS,BKWRegularize.row_get] using legal.1.1 (v x)
      exact List.mem_toFinset.mp (oldV x ▸ found)
    · have found : w.get (r e) ∈ T (r e) := by simpa [ET,BKWRegularize.row_get] using legal.2.1.1 (r e)
      exact List.mem_toFinset.mp (oldE e ▸ found)
  · rintro (x|e) (y|f) h
    · exact old.2 (.inl _) (.inl _) (links x y h)
    · exact old.2 (.inl _) (.inr _) (inc x f h)
    · exact old.2 (.inr _) (.inl _) (inc y e h)
    · exact old.2 (.inr _) (.inr _) ⟨fun eq => h.1 (r.injective eq),touching e f h.2⟩

theorem hard (H : Multi n m) (hs : simple H) (t : Fin n → Bool) (bp : twoColor H univ t)
    (l : (shoreSet t false).card=5) (r : (shoreSet t true).card=3)
    (deg : ∀ y∈shoreSet t true, (star H y).card=3) : BKWElevenCubicProfile.admits H t := by
  have edges : m=9 := by
    rw [←BKWCubicShores.shore_degree_sum H t bp true,sum_congr rfl deg]
    simp [r]
  let a := fun i => (number t false l i).val
  let b := fun i => (number t true r i).val
  let A (j : Fin 3) (i : Fin 5) := decide (linked H (b j) (a i))
  have degrees (j) : (univ.filter (fun i => A j i=true)).card=3 := by
    rw [←count_eq]
    exact (degree_count H hs t bp false l (b j) (side_of t true r j)).trans
      (deg _ (number t true r j).property)
  obtain ⟨h,rows,cols,cells⟩ := BKWElevenCubicCover.cover A degrees
  let iso := Equiv.ofBijective (Sum.elim a b) (joined t 5 3 l r)
  let dest : Fin 5 ⊕ Fin 3 ≃ Fin 8 := (Equiv.sumCongr rows cols).trans finSumFinEquiv
  let embed := iso.symm.trans dest
  have inv (u) : embed (iso u)=dest u := by simp [embed]
  have left (x) : (embed x).val<5 ↔ t x=false := by
    obtain ⟨u,rfl⟩ := iso.surjective x
    rw [inv]
    rcases u with i|j
    · change (rows i).val<5 ↔ t (a i)=false
      exact iff_of_true (rows i).isLt (side_of t false l i)
    · change 5+(cols j).val<5 ↔ t (b j)=false
      rw [show t (b j)=true from side_of t true r j]
      simp
  have ok (i j) (rel : linked H (a i) (b j)) :
      linked (graph h) (dest (.inl i)) (dest (.inr j)) := by
    obtain ⟨e,x,y⟩ := (cells j i).mp (decide_eq_true (BKWVertexGraph.swap H rel))
    exact ⟨e,Or.inl ⟨Fin.ext x,Fin.ext (y.trans (Nat.add_comm _ _))⟩⟩
  apply transferProfile H hs t edges h embed.toEmbedding left
  intro x y rel
  obtain ⟨u,rfl⟩ := iso.surjective x
  obtain ⟨v,rfl⟩ := iso.surjective y
  change linked _ (embed (iso u)) (embed (iso v))
  rw [inv,inv]
  rcases u with i|i <;> rcases v with j|j
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of t false l i).trans (side_of t false l j).symm)).elim
  · exact ok i j rel
  · exact BKWVertexGraph.swap _ (ok j i (BKWVertexGraph.swap H rel))
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of t true r i).trans (side_of t true r j).symm)).elim

end MathPapers.Combinatorics.BKWElevenCubicHard
