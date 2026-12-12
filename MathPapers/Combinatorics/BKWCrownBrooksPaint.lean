import MathPapers.Combinatorics.BKWCrownBrooksPeel

/-! Precolour and peel, or inject a common ordinary palette. -/
namespace MathPapers.Combinatorics.BKWCrownBrooksPaint
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWCrownBrooksCut BKWCrownBrooksPeel
  BKWSevenChoice BKWCoreInduced CGMNReplacementBounds BKWCrownEdgeFill
variable {n m k : ℕ}

theorem residual (G : Multi n m) (con : connected G univ) (L : Item n m → List ℕ)
    (z y : Item n m) (c : ℕ) (rel : conflict G y z) (miss : c ∉ L y)
    (bound : ∀ a, (neighbors G univ a).card ≤ (L a).toFinset.card)
    (S : Active n m) (sub : S ⊆ univ.erase z) : ∃ w, valid G (trim G L z c) S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨table (fun _ => none),by simp [valid]⟩
    obtain ⟨a,ha,slack⟩ := peel G con L z y c rel miss bound S sub ne
    exact restore G _ S ha slack (ih _ (erase_ssubset ha) ((erase_subset ..).trans sub))

theorem precolour (G : Multi n m) (con : connected G univ) (L : Item n m → List ℕ)
    (z y : Item n m) (c : ℕ) (rel : conflict G y z) (miss : c ∉ L y) (has : c ∈ L z)
    (bound : ∀ a, (neighbors G univ a).card ≤ (L a).toFinset.card) :
    ∃ w, valid G L univ w := by
  obtain ⟨w,ok⟩ := residual G con L z y c rel miss bound _ (Subset.refl _)
  let t := table fun x => if x=z then some c else entry w x
  have keep (x) (hx : x ≠ z) : entry t x = entry w x := by simp [t,lookup,hx]
  have put : entry t z = some c := by simp [t,lookup]
  have proper (x) (h : conflict G x z) : entry t x ≠ entry t z := by
    have ne : x ≠ z := by rintro rfl; exact BKWSevenPaint.no_self G _ h
    obtain ⟨d,hd,eq⟩ := ok.1 x (by simp [ne])
    rw [keep x ne,put,eq]
    exact fun e => (mem_trim ..).mp hd |>.2 h (Option.some.inj e)
  refine ⟨t,?_,?_⟩
  · intro x _
    by_cases ne : x=z
    · subst x; exact ⟨_,has,put⟩
    obtain ⟨d,hd,eq⟩ := ok.1 x (by simp [ne])
    exact ⟨d,((mem_trim ..).mp hd).1,(keep x ne).trans eq⟩
  · intro x _ a _ h
    by_cases hx : x=z
    · subst x; exact (proper a (flip_conflict G h)).symm
    by_cases ha : a=z
    · subst a; exact proper x h
    rw [keep x hx,keep a ha]
    exact ok.2 x (by simp [hx]) a (by simp [ha]) h

theorem common (G : Multi n m) (L : Item n m → List ℕ) (ordinary : ordinaryColorable G k)
    (P : Finset ℕ) (size : P.card = k) (supply : ∀ x, P ⊆ (L x).toFinset) :
    ∃ w, valid G L univ w := by
  obtain ⟨⟨a,b⟩,ok⟩ := ordinary
  obtain ⟨mem,proper⟩ := legal_on_items G _ _ a b ok
  let f := Sum.elim a.get b.get
  have bound (x) : f x < k := by
    have hx := mem x
    cases x <;> simpa [f,lists,palette,Vector.get] using hx
  let e : Fin k ≃ ↥P := Fintype.equivOfCardEq (by simp [size])
  let g (x) := e ⟨f x,bound x⟩
  refine ⟨table (fun x => some (g x).val),?_,?_⟩
  · intro x _
    exact ⟨_,List.mem_toFinset.mp (supply x (g x).property),lookup ..⟩
  · intro x _ y _ link eq
    rw [lookup,lookup] at eq
    have same : g x = g y := Subtype.ext (Option.some.inj eq)
    exact proper x y link (congrArg Fin.val (e.injective same))

theorem colour (G : Multi n m) (con : connected G univ) (L : Item n m → List ℕ)
    (z : Item n m) (ordinary : ordinaryColorable G k) (size : k ≤ (L z).toFinset.card)
    (bound : ∀ a, (neighbors G univ a).card ≤ (L a).toFinset.card) : ∃ w, valid G L univ w := by
  by_cases diff : ∃ a b c, conflict G b a ∧ c ∉ L b ∧ c ∈ L a
  · obtain ⟨a,b,c,h,miss,has⟩ := diff
    exact precolour G con L a b c h miss has bound
  obtain ⟨P,sub,eq⟩ := exists_subset_card_eq size
  refine common G L ordinary P eq ?_
  intro x c hc
  by_cases hx : x=z
  · subst x; exact sub hc
  let S := univ.filter (fun i => c ∈ L i)
  have ne : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mp (sub hc)⟩⟩
  have all := closed_all G con z S ne (by
    intro i hi j _ rel
    exact mem_filter.mpr ⟨mem_univ _,by_contradiction fun no =>
      diff ⟨i,j,c,flip_conflict G rel,no,(mem_filter.mp hi).2⟩⟩)
  exact List.mem_toFinset.mpr (mem_filter.mp (all x hx)).2

end MathPapers.Combinatorics.BKWCrownBrooksPaint
