import MathPapers.Combinatorics.BKWForestColoring
import MathPapers.Combinatorics.CGMNReplacementBounds

/-! A bundle contains the original row identities incident with both endpoints.
It reaches the maximum degree only when neither endpoint has another
neighbour, so the two vertices form an isolated connected component. -/
namespace MathPapers.Combinatorics.BKWForestBundles

open Finset BKWCut BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWShannon CGMNReplacementBounds
variable {n m : ℕ} (G : Multi n m)

def bundle (x y : Fin n) := (star G x).filter (incident G y)

def MaxBundle := ∃ x y : Fin n, x ≠ y ∧ (bundle G x y).card = maxDegree G

instance : Decidable (MaxBundle G) := by unfold MaxBundle; infer_instance

theorem mem_bundle {x y : Fin n} {e : Fin m} :
    e ∈ bundle G x y ↔ incident G x e ∧ incident G y e := by simp [bundle,BKWCut.star]

theorem bundle_swap (x y : Fin n) : bundle G x y = bundle G y x := by ext; simp [mem_bundle,and_comm]

theorem star_le (x : Fin n) : (star G x).card ≤ maxDegree G :=
  Finset.le_sup (f := fun z => (star G z).card) (mem_univ x)

theorem bundle_le (x y : Fin n) : (bundle G x y).card ≤ maxDegree G :=
  (card_le_card (filter_subset ..)).trans (star_le G x)

theorem positive_degree (edges : 0 < m) : 0 < maxDegree G := by
  let e : Fin m := ⟨0,edges⟩
  apply lt_of_lt_of_le _ (star_le G (G.first.get e))
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩

theorem shared_link {x y : Fin n} (xy : x ≠ y) {e : Fin m} (xe : incident G x e) (ye : incident G y e) :
    linked G x y := by
  refine ⟨e,?_⟩
  rcases xe with xa | xb <;> rcases ye with ya | yb
  · exact (xy (xa.trans ya.symm)).elim
  · exact Or.inl ⟨xa.symm,yb.symm⟩
  · exact Or.inr ⟨ya.symm,xb.symm⟩
  · exact (xy (xb.trans yb.symm)).elim

theorem full_stars {x y : Fin n} (eq : (bundle G x y).card = maxDegree G) :
    bundle G x y = star G x ∧ bundle G x y = star G y := by
  constructor
  · exact eq_of_subset_of_card_le (filter_subset ..) ((star_le G x).trans_eq eq.symm)
  · rw [bundle_swap]
    exact eq_of_subset_of_card_le (filter_subset ..) ((star_le G y).trans_eq ((bundle_swap G x y) ▸ eq.symm))

theorem isolated_pair {x y : Fin n} (xy : x ≠ y) (eq : (bundle G x y).card = maxDegree G)
    (edges : 0 < m) : linked G x y ∧
    (∀ z, linked G x z → z = y) ∧ (∀ z, linked G y z → z = x) := by
  obtain ⟨sx,sy⟩ := full_stars G eq
  have pos := positive_degree G edges
  obtain ⟨e,he⟩ := card_pos.mp (eq ▸ pos : 0 < (bundle G x y).card)
  have both := (mem_bundle G).mp he
  have only (a b : Fin n) (ab : a ≠ b) (same : star G a = star G b) (z : Fin n) (az : linked G a z) : z = b := by
    obtain ⟨f,⟨af,zf⟩ | ⟨zf,af⟩⟩ := az
    · have h : f ∈ star G b := same ▸ mem_filter.mpr ⟨mem_univ _,Or.inl af.symm⟩
      rcases (mem_filter.mp h).2 with ba | bz
      · exact (ab (af.symm.trans ba.symm)).elim
      · exact zf.symm.trans bz.symm
    · have h : f ∈ star G b := same ▸ mem_filter.mpr ⟨mem_univ _,Or.inr af.symm⟩
      rcases (mem_filter.mp h).2 with bz | ba
      · exact zf.symm.trans bz.symm
      · exact (ab (af.symm.trans ba.symm)).elim
  exact ⟨shared_link G xy both.1 both.2,only x y xy (sx.symm.trans sy),only y x xy.symm (sy.symm.trans sx)⟩

theorem component_iff (edges : 0 < m) :
    MaxBundle G ↔ ∃ x y : Fin n, x ≠ y ∧ (star G x).card = maxDegree G ∧
      linked G x y ∧ (∀ z, linked G x z → z = y) ∧ (∀ z, linked G y z → z = x) := by
  constructor
  · rintro ⟨x,y,xy,eq⟩
    exact ⟨x,y,xy,(congrArg card (full_stars G eq).1).symm.trans eq,isolated_pair G xy eq edges⟩
  · rintro ⟨x,y,xy,deg,_,only,_⟩
    have eq : bundle G x y = star G x := by
      apply Subset.antisymm (filter_subset ..)
      intro e he
      have inc := (mem_filter.mp he).2
      rcases inc with xa | xb
      · have opp := only (G.second.get e) ⟨e,Or.inl ⟨xa.symm,rfl⟩⟩
        exact mem_filter.mpr ⟨he,Or.inr opp.symm⟩
      · have opp := only (G.first.get e) ⟨e,Or.inr ⟨rfl,xb.symm⟩⟩
        exact mem_filter.mpr ⟨he,Or.inl opp.symm⟩
    exact ⟨x,y,xy,(congrArg card eq).trans deg⟩

theorem ordinary_of_lists {k : ℕ} (h : totalChoosable G k) : ordinaryColorable G k :=
  h (palette n k) (palette m k) (by simp [palette_get]) (by simp [palette_get])

theorem star_lower {k : ℕ} (h : ordinaryColorable G k) (x : Fin n) : (star G x).card+1 ≤ k := by
  obtain ⟨⟨v,w⟩,ok⟩ := h
  have hc : v.get x ∈ range k := by simpa [palette,Vector.get] using ok.1.1 x
  have le : (star G x).card ≤ ((range k).erase (v.get x)).card := by
    apply card_le_card_of_injOn w.get _ (star_injection G ok.2.1 x)
    intro e he
    have inc := (mem_filter.mp he).2
    exact mem_erase.mpr ⟨inc.elim (fun h => h ▸ (ok.2.2 e).1) (fun h => h ▸ (ok.2.2 e).2),
      by simpa [palette,Vector.get] using ok.2.1.1 e⟩
  simpa only [card_range] using (Nat.add_le_add_right le 1).trans_eq (card_erase_add_one hc)

theorem bundle_lower {k : ℕ} (h : ordinaryColorable G k) {x y : Fin n}
    (linked : linked G x y) : (bundle G x y).card+2 ≤ k := by
  obtain ⟨⟨v,w⟩,ok⟩ := h
  have xc : v.get x ∈ range k := by simpa [palette,Vector.get] using ok.1.1 x
  have yc : v.get y ∈ (range k).erase (v.get x) := mem_erase.mpr ⟨(ok.1.2 x y linked).symm,
    by simpa [palette,Vector.get] using ok.1.1 y⟩
  have avoids (e) (a) (inc : incident G a e) : w.get e ≠ v.get a :=
    inc.elim (fun eq => eq ▸ (ok.2.2 e).1) (fun eq => eq ▸ (ok.2.2 e).2)
  have le : (bundle G x y).card ≤ (((range k).erase (v.get x)).erase (v.get y)).card := by
    apply card_le_card_of_injOn w.get _ ((star_injection G ok.2.1 x).mono (filter_subset ..))
    intro e he
    obtain ⟨xe,ye⟩ := (mem_bundle G).mp he
    exact mem_erase.mpr ⟨avoids e y ye,mem_erase.mpr ⟨avoids e x xe,
      by simpa [palette,Vector.get] using ok.2.1.1 e⟩⟩
  have h₁ := card_erase_add_one xc
  have h₂ := card_erase_add_one yc
  rw [card_range] at h₁
  omega

end MathPapers.Combinatorics.BKWForestBundles
