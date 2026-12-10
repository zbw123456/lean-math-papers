import MathPapers.Combinatorics.CGMNColorGap

/-! Edgeless graphs and bundles of parallel edges distinguish the empty
graph convention and show sharpness of the two colours in the comparison. -/
namespace MathPapers.Combinatorics.CGMNColorGapBoundary

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWShannon
open BKWDecomposition CGMNColorGap CGMNReplacementBounds

def edgeless (n : ℕ) : Multi n 0 :=
  ⟨Vector.ofFn Fin.elim0,Vector.ofFn Fin.elim0,fun e => Fin.elim0 e⟩

theorem edgeless_parameters (n : ℕ) :
    edgeNumber (edgeless n) = 0 ∧ edgeListNumber (edgeless n) = 0 ∧
    totalNumber (edgeless n) = (if n = 0 then 0 else 1) ∧
    totalListNumber (edgeless n) = (if n = 0 then 0 else 1) := by
  let G := edgeless n
  let d := if n = 0 then 0 else 1
  have can : edgeChoosable G 0 := fun _ _ => ⟨Vector.ofFn Fin.elim0,fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩
  have list0 : edgeListNumber G = 0 := Nat.le_zero.mp ((parameters G).2.2.1.2 can)
  have e0 : edgeNumber G = 0 := Nat.le_zero.mp ((ordinary_le_list G).1.trans list0.le)
  have small : totalChoosable G d := by
    intro V E hv _
    have room (x : Fin n) : (∅ : Finset ℕ).card < (V.get x).toFinset.card := by
      have := hv x
      have xn := x.isLt
      simp only [d,if_neg (by omega : n ≠ 0)] at this
      exact this
    obtain ⟨v,_,ok⟩ := MZNCompleteBipartite.pickRows_correct V.get ∅ room
    exact ⟨(v,Vector.ofFn Fin.elim0),⟨fun x => (ok x).1,fun _ _ ⟨e,_⟩ => Fin.elim0 e⟩,
      ⟨fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩,fun e => Fin.elim0 e⟩
  have upper : totalListNumber G ≤ d := (parameters G).2.2.2.2 small
  have lower : d ≤ totalNumber G := by
    dsimp only [d]
    split
    · exact Nat.zero_le _
    · rename_i h
      obtain ⟨z,ok⟩ := (parameters G).2.1.1
      have mem := ok.1.1 (⟨0,by omega⟩ : Fin n)
      have lt : z.1.get (⟨0,by omega⟩ : Fin n) < totalNumber G := by simpa [palette,Vector.get] using mem
      exact Nat.zero_lt_of_lt lt
  have mid := (ordinary_le_list G).2
  exact ⟨e0,list0,le_antisymm (mid.trans upper) lower,le_antisymm upper (lower.trans mid)⟩

def bundle (r : ℕ) : Multi 2 r :=
  ⟨Vector.replicate r 0,Vector.replicate r 1,fun _ => by simp [Vector.get]⟩

theorem bundle_star (r : ℕ) (x : Fin 2) : star (bundle r) x = univ := by
  fin_cases x <;> ext e <;> simp [BKWCut.star,incident,bundle,Vector.get]

theorem bundle_max (r : ℕ) : maxDegree (bundle r) = r := by
  apply le_antisymm
  · unfold maxDegree
    apply Finset.sup_le
    intro x _
    simp only [bundle_star,card_univ,Fintype.card_fin,le_refl]
  · simpa only [bundle_star,card_univ,Fintype.card_fin] using BKWSectionSeven.degree_le_max (bundle r) 0

theorem bundle_edges (r : ℕ) : edgeChoosable (bundle r) r := by
  intro E he
  have bp : ∃ s, twoColor (bundle r) univ s := by
    refine ⟨fun x => decide (x = 0),?_⟩
    rintro x _ y _ ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [bundle,Vector.get]
  obtain ⟨w,_,ok⟩ := MZNCompleteBipartite.edgeStage_correct _ E bp (by simpa only [bundle_max] using he)
  exact ⟨w,ok⟩

theorem bundle_lower (r : ℕ) (hr : 0 < r) {k : ℕ} (colorable : ordinaryColorable (bundle r) k) :
    r+2 ≤ k := by
  obtain ⟨⟨v,w⟩,ok⟩ := colorable
  have entry (x : Fin 2) : v.get x ∈ range k := by simpa [palette,Vector.get] using ok.1.1 x
  have ne : v.get 0 ≠ v.get 1 := ok.1.2 0 1 ⟨⟨0,hr⟩,Or.inl (by simp [bundle,Vector.get])⟩
  let S := ((range k).erase (v.get 0)).erase (v.get 1)
  have bound : (univ : Finset (Fin r)).card ≤ S.card := by
    apply card_le_card_of_injOn w.get
    · intro e _
      have ends := ok.2.2 e
      simp [bundle,Vector.get] at ends
      exact mem_erase.mpr ⟨ends.2,mem_erase.mpr ⟨ends.1,by simpa [palette,Vector.get] using ok.2.1.1 e⟩⟩
    · rw [← bundle_star r 0]
      exact star_injection _ ok.2.1 _
  have x := card_erase_add_one (entry 0)
  have y := card_erase_add_one (mem_erase.mpr ⟨ne.symm,entry 1⟩)
  dsimp only [S] at bound
  simp only [card_univ,Fintype.card_fin,card_range] at *
  omega

theorem bundle_parameters (r : ℕ) (hr : 0 < r) :
    edgeNumber (bundle r) = r ∧ edgeListNumber (bundle r) = r ∧
    totalNumber (bundle r) = r+2 ∧ totalListNumber (bundle r) = r+2 := by
  let G := bundle r
  have listUpper : edgeListNumber G ≤ r := (parameters G).2.2.1.2 (bundle_edges r)
  have edgeLower : r ≤ edgeNumber G := by
    obtain ⟨w,ok⟩ := (parameters G).1.1
    have le : (star G 0).card ≤ (range (edgeNumber G)).card :=
      card_le_card_of_injOn w.get (fun e _ => by simpa [palette,Vector.get] using ok.1 e) (star_injection _ ok 0)
    simpa only [G,bundle_star,card_univ,Fintype.card_fin,card_range] using le
  have totalLower := bundle_lower r hr (parameters G).2.1.1
  have edgeCompare := (ordinary_le_list G).1
  have totalCompare := (ordinary_le_list G).2
  have totalUpper := list_total_le G
  change r+2 ≤ totalNumber G at totalLower
  change edgeNumber G = r ∧ edgeListNumber G = r ∧ totalNumber G = r+2 ∧ totalListNumber G = r+2
  exact ⟨by omega,by omega,by omega,by omega⟩

example : totalListNumber (bundle 2) = 4 ∧ edgeListNumber (bundle 2) = 2 := by
  obtain ⟨_,e,_,v⟩ := bundle_parameters 2 (by decide)
  exact ⟨v,e⟩

end MathPapers.Combinatorics.CGMNColorGapBoundary
