import MathPapers.Combinatorics.BKWElevenFiveTriangle

/-! The grid witness keeps all row comparisons, the retained column
comparisons and the four differences introduced by the cyclic identity. -/
namespace MathPapers.Combinatorics.BKWElevenFiveTriangleGrid
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph
open BKWElevenFiveSwap BKWElevenFiveDelta BKWElevenFiveCut BKWElevenFiveTriangle

def allowed (k : I) (a b : Fin 6) := a≠b ∧ (k,a,b)∉removed ∧ (k,b,a)∉removed
instance (k : I) (a b : Fin 6) : Decidable (allowed k a b) := by unfold allowed; infer_instance

structure Good (i : Fin 2) (j : Fin 3) (f : Cell → ℕ) : Prop where
  across : ∀ a b, f (left a)≠f (right b)
  row : ∀ k a b, a≠b → f (shift k (rowNodes a))≠f (shift k (rowNodes b))
  col : ∀ k a b, allowed k a b → f (node k a)≠f (node k b)
  kept : f (third j)≠f (second j)
  one : f (pivot j)≠f (Y i)
  two : f (pivot j)≠f Z
  three : f (Y i)≠f Z

theorem pick (i : Fin 2) (j : Fin 3) (nz : (poly i j).coeff M ≠ 0) (S : Cell → Finset ℕ)
    (room : ∀ u, high u < (S u).card) :
    ∃ f : Cell → ℕ, (∀ u, f u∈S u) ∧ Good i j f := by
  let T (u : Cell) := (S u).image Int.ofNat
  have large (u : Cell) : M u < (T u).card := by
    rw [M_apply,show T u=(S u).image Int.ofNat from rfl,card_image_of_injective _ Int.ofNat_injective]
    exact room u
  have deg : (poly i j).totalDegree=M.degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr nz))
    change (poly i j).totalDegree≤M.degree
    simpa only [M,Finsupp.degree_add,Finsupp.degree_single,target_degree] using bound i j
  obtain ⟨x,mem,ne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ nz deg T large
  let f (u : Cell) := (x u).toNat
  have valid (u : Cell) : f u∈S u ∧ (f u : ℤ)=x u := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem u)
    dsimp [f]; rw [←eq]; exact ⟨hz,rfl⟩
  have diff {u v} (h : x u≠x v) : f u≠f v :=
    fun e => h ((valid u).2.symm.trans ((congrArg Int.ofNat e).trans (valid v).2))
  simp only [poly,map_mul,map_sub,eval_X,mul_ne_zero_iff,sub_ne_zero] at ne
  obtain ⟨⟨⟨⟨⟨rest,p⟩,q⟩,r⟩,s⟩,_⟩ := ne
  simp only [residual,map_mul,map_prod,mul_ne_zero_iff] at rest
  obtain ⟨⟨rr,cc⟩,xx⟩ := rest
  refine ⟨f,fun u => (valid u).1,?_,?_,?_,diff p,diff q,diff r,diff s⟩
  · intro a b
    have hz := prod_ne_zero_iff.mp xx a (mem_univ _)
    simp only [cross,map_prod,map_sub,eval_X] at hz
    exact (diff (sub_ne_zero.mp (prod_ne_zero_iff.mp hz b (mem_univ _)))).symm
  · intro k a b hab
    have hz := prod_ne_zero_iff.mp rr k (mem_univ _)
    simp only [rows,clique,map_prod,map_sub,rename_X,eval_X] at hz
    have lt (u v : Fin 6) (h : u<v) : f (shift k (rowNodes v))≠f (shift k (rowNodes u)) :=
      diff (sub_ne_zero.mp (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hz u (mem_univ _)) v (mem_Ioi.mpr h)))
    exact (lt_or_gt_of_ne hab).elim (fun h => (lt a b h).symm) (lt b a)
  · intro k a b hab
    have lt (u v : Fin 6) (h : u<v) (out : (k,u,v)∉removed) : f (node k v)≠f (node k u) := by
      have hz := prod_ne_zero_iff.mp cc (k,u,v) (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,out⟩)
      simp only [factor,map_sub,eval_X,sub_ne_zero] at hz
      exact diff hz
    exact (lt_or_gt_of_ne hab.1).elim (fun h => (lt a b h hab.2.1).symm) (fun h => lt b a h hab.2.2)

end MathPapers.Combinatorics.BKWElevenFiveTriangleGrid
