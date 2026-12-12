import MathPapers.Combinatorics.BKWElevenFivePair

/-! A square with two extra edge conflicts. The added cell comparisons
involve three different rows and exactly two columns. -/
namespace MathPapers.Combinatorics.BKWElevenFiveLists
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph BKWFiveLists
open BKWElevenFiveSwap BKWElevenFiveDelta BKWElevenFivePair CompleteTotalLists

theorem pick (i : Test) (nz : (poly i).coeff M ≠ 0) (S : Cell → Finset ℕ)
    (room : ∀ u, high u < (S u).card) :
    ∃ f : Cell → ℕ, (∀ u, f u∈S u) ∧ (∀ u v, Clash u v → f u≠f v) ∧
      f (var (a i))≠f (var (c i)) ∧ f (var (b i))≠f (var (c i)) := by
  let A (u : Cell) := (S u).image Int.ofNat
  have large (u : Cell) : M u < (A u).card := by
    rw [M_apply,show A u=(S u).image Int.ofNat from rfl,card_image_of_injective _ Int.ofNat_injective]
    exact room u
  have le (u v : Cell) : (X u-X v : Poly).totalDegree≤1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have deg : (poly i).totalDegree=M.degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr nz))
    change (poly i).totalDegree ≤ M.degree
    simp only [M,Finsupp.degree_add,Finsupp.degree_single,target_degree]
    exact (totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add degree_bound (le _ _))) (le _ _))
  obtain ⟨x,mem,ne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ nz deg A large
  let f (u : Cell) := (x u).toNat
  have valid (u : Cell) : f u∈S u ∧ (f u : ℤ)=x u := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem u)
    dsimp [f]; rw [←eq]; exact ⟨hz,rfl⟩
  have diff {u v} (h : x u≠x v) : f u≠f v :=
    fun e => h ((valid u).2.symm.trans ((congrArg Int.ofNat e).trans (valid v).2))
  simp only [poly,map_mul,map_sub,eval_X,mul_ne_zero_iff,sub_ne_zero] at ne
  exact ⟨f,fun u => (valid u).1,fun _ _ h => diff (separate x ne.1.1 h),diff ne.1.2,diff ne.2⟩

theorem positions : ∀ i : Test, ∃ r s t u v : I,
    (∀ x y : I, ![r,s,(b i).1,(a i).1,(c i).1] x = ![r,s,(b i).1,(a i).1,(c i).1] y → x=y) ∧
    (∀ x y : I, ![(a i).2,(c i).2,t,u,v] x = ![(a i).2,(c i).2,t,u,v] y → x=y) ∧ (a i).2=(b i).2 := by
  intro i
  fin_cases i
  · exact ⟨3,4,2,3,4,by decide⟩
  · exact ⟨1,4,2,3,4,by decide⟩
  · exact ⟨0,4,1,2,4,by decide⟩
  · exact ⟨3,4,1,2,4,by decide⟩
  · exact ⟨3,4,0,2,4,by decide⟩
  · exact ⟨0,4,0,2,4,by decide⟩

theorem stronger (L R : I → Finset ℕ) (N : I → I → Finset ℕ)
    (hl : ∀ i, 7≤(L i).card) (hr : ∀ j, 7≤(R j).card) (he : ∀ i j, 6≤(N i j).card) :
    ∃ w : Coloring L R N, w.e 3 0 ≠ w.e 4 1 ∧ w.e 2 0 ≠ w.e 4 1 := by
  obtain ⟨i,nz⟩ := some_test
  obtain ⟨r,s,t,u,v,h,k,hb⟩ := positions i
  let p := Equiv.ofBijective ![r,s,(b i).1,(a i).1,(c i).1] (Finite.injective_iff_bijective.mp (fun {_ _} => h _ _))
  let q := Equiv.ofBijective ![(a i).2,(c i).2,t,u,v] (Finite.injective_iff_bijective.mp (fun {_ _} => k _ _))
  let S := slots (L ∘ p.symm) (R ∘ q.symm) (fun x y => N (p.symm x) (q.symm y))
  have room (x : Cell) : high x < (S x).card := by
    rcases cell_cases x with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,k,rfl⟩
    · exact lt_of_le_of_lt ((by decide : ∀ j, high (left j)≤6) j) (hl _)
    · exact lt_of_le_of_lt ((by decide : ∀ j, high (right j)≤6) j) (hr _)
    · unfold S
      rw [at_edge]
      exact lt_of_le_of_lt ((by decide : ∀ j k, high (edge j k)≤5) j k) (he _ _)
  obtain ⟨f,mem,sep,ac,bc⟩ := pick i nz S room
  have em (j k) : f (edge (p j) (q k))∈N j k := by simpa [S,at_edge] using mem (edge (p j) (q k))
  refine ⟨⟨fun j => f (left (p j)),fun j => f (right (q j)),fun j k => f (edge (p j) (q k)),
    fun j => by simpa [S,at_left] using mem (left (p j)), fun j => by simpa [S,at_right] using mem (right (q j)),
    em,fun _ _ => sep _ _ (all_conflicts.1 _ _),fun _ _ => sep _ _ (all_conflicts.2.1 _ _).1,
    fun _ _ => sep _ _ (all_conflicts.2.1 _ _).2,?_,?_⟩,ac,?_⟩
  · intro j k l eq
    exact Classical.byContradiction (fun h => sep _ _ (all_conflicts.2.2 _ _ _ (q.injective.ne h)).1 eq)
  · intro j k l eq
    exact Classical.byContradiction (fun h => sep _ _ (all_conflicts.2.2 _ _ _ (p.injective.ne h)).2 eq)
  · change f (edge (b i).1 (a i).2)≠f (var (c i))
    rw [hb]
    exact bc

end MathPapers.Combinatorics.BKWElevenFiveLists
