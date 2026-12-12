import MathPapers.Combinatorics.BKWMixedCubeArm

namespace MathPapers.Combinatorics.BKWMixedCubeReserve
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeArm BKWMixedCubePair BKWMixedChainRoom

def Pick (L : Fin m → Finset ℕ) (A : Nodes m) (U : Finset ℕ) (c : Fin m → ℕ) :=
  Set.InjOn c A ∧ ∀ k ∈ A, c k ∈ L k ∧ c k ∉ U

theorem two_rows (L : Fin m → Finset ℕ) (A : Nodes m) (two : A.card = 2)
    (X D E : Finset ℕ) (x : 5 ≤ X.card) (d : 3 ≤ D.card)
    (e : 4 ≤ E.card) (s : ∀ k, 4 ≤ (L k).card) :
    ∃ U : Finset ℕ, U.card = 2 ∧ U ⊆ E ∧ 4 ≤ ((X \ U) ∪ D).card ∧ ∃ c, Pick L A U c := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  obtain ⟨r,hr,t,ht,rt,U,sz,sub,wide⟩ := reserve X D E (L a) (L b) x d e (s a) (s b)
  have miss : r ∉ U := fun p => not_mem_erase _ _ (mem_of_mem_erase (sub p))
  have miss' : t ∉ U := fun p => not_mem_erase _ _ (sub p)
  let c (k : Fin m) := if k = a then r else t
  refine ⟨U,sz,fun _ p => mem_of_mem_erase (mem_of_mem_erase (sub p)),wide,c,?_,?_⟩
  · intro j hj k hk eq
    simp only [mem_coe,mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      simp [c,ab.symm,rt,rt.symm] at eq ⊢
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · simpa [c] using And.intro hr miss
    · simpa [c,ab.symm] using And.intro ht miss'

noncomputable def leftArm (h : Setting G b) (i : Idx G b) := arm G (z h i) (e h i)
noncomputable def rightArm (h : Setting G b) (i : Idx G b) := arm G (w h i) (f h i)

def Protect (h : Setting G b) (i : Idx G b) (L : Item n m → List ℕ)
    (U V : Finset ℕ) (c : Fin m → ℕ) :=
  U.card = 2 ∧ V.card = 2 ∧ U ⊆ (L (.inr (e h i))).toFinset ∧ V ⊆ (L (.inr (f h i))).toFinset ∧
  4 ≤ (((L (.inl (x i))).toFinset \ U) ∪ ((L (.inl (y i))).toFinset \ V)).card ∧
  Pick (fun k => (L (.inr k)).toFinset) (leftArm h i) U c ∧
  Pick (fun k => (L (.inr k)).toFinset) (rightArm h i) V c

theorem protect (g : Cubic h i) (L : Item n m → List ℕ) (s : Supply L) :
    ∃ U V c, Protect h i L U V c := by
  let A (k) := (L (.inr k)).toFinset
  let X := (L (.inl (x i))).toFinset
  let Y := (L (.inl (y i))).toFinset
  obtain ⟨V,sv,subv,_,r,ir,cr⟩ := two_rows A (rightArm h i)
    (size g (second h i).2.2.2.2.2) X Y _ (s.1 _) (le_trans (by decide : 3 ≤ 5) (s.1 _))
    (s.2 (f h i)) s.2
  have large : 3 ≤ (Y \ V).card := by
    have := card_le_card_sdiff_add_card (s := Y) (t := V)
    have b : 5 ≤ Y.card := s.1 _
    omega
  obtain ⟨U,su,subu,wide,l,il,cl⟩ := two_rows A (leftArm h i)
    (size g (first h i).2.2.2.2.2) X _ _ (s.1 _) large (s.2 (e h i)) s.2
  let c := fun k => if k ∈ leftArm h i then l k else r k
  have left {k} (p : k ∈ leftArm h i) : c k = l k := if_pos p
  have right {k} (p : k ∈ rightArm h i) : c k = r k :=
    if_neg (fun m => BKWMixedCubeArm.split g m p (.inl rfl) (.inl rfl))
  refine ⟨U,V,c,su,sv,subu,subv,wide,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro k hk j hj eq
    rw [left hk,left hj] at eq
    exact il hk hj eq
  · intro k hk; rw [left hk]; exact cl _ hk
  · intro k hk j hj eq
    rw [right hk,right hj] at eq
    exact ir hk hj eq
  · intro k hk; rw [right hk]; exact cr _ hk

end MathPapers.Combinatorics.BKWMixedCubeReserve
