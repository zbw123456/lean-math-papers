import MathPapers.Combinatorics.BKWTenFiveShape
import MathPapers.Combinatorics.BKWTenFiveHosts
import MathPapers.Combinatorics.BKWCrown

/-! Transfer from the concrete tables without assuming any particular
ordering or orientation for the input edges. -/
namespace MathPapers.Combinatorics.BKWTenFiveTransfer
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWFourFiveTransfer BKWTenFourBoardGraph BKWTenFiveFrame BKWTenFiveShape BKWTenFiveHosts
variable {n m k t b a : ℕ}

def embeds (G : Multi n m) (H : Multi k t) :=
  ∃ f : Fin n ↪ Fin k, ∀ x y, linked G x y → linked H (f x) (f y)

theorem compose {G : Multi n m} {H : Multi k t} {K : Multi b a}
    (i : embeds G H) (j : embeds H K) : embeds G K := by
  obtain ⟨e,he⟩ := i
  obtain ⟨f,hf⟩ := j
  exact ⟨e.trans f,fun x y h => hf _ _ (he x y h)⟩

theorem restrict {G : Multi n m} {H : Multi k t} (hs : simple G) (i : embeds G H)
    (ok : mixedChoosable H a b) : mixedChoosable G a b := by
  obtain ⟨f,hf⟩ := i
  exact BKWCubicSubgraph.subgraph G H f hs hf ok

theorem relabel (X : Board 5 5) (u v : I ≃ I) (H : Multi 10 t)
    (links : ∀ i j, (u i,v j)∈X → linked H (place (.inl i : I ⊕ I)) (place (.inr j : I ⊕ I))) :
    embeds (graph X) H := by
  let p : I ⊕ I ≃ Fin 10 := place
  let e := (p.symm.trans (Equiv.sumCongr u.symm v.symm)).trans p
  have main (z : Fin X.card) : linked H (e ((graph X).first.get z)) (e ((graph X).second.get z)) := by
    let i := (cells X z).val.1
    let j := (cells X z).val.2
    have mem : (u (u.symm i),v (v.symm j))∈X := by simp [i,j]
    simp only [graph,BKWRegularize.row_get]
    change linked H (e (p (.inl i))) (e (p (.inr j)))
    simpa [e,p] using links _ _ mem
  refine ⟨e.toEmbedding,?_⟩
  rintro x y ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact main z
  · exact BKWVertexGraph.swap _ (main z)

theorem crown (X : Board 5 5) (f : I ≃ I) (miss : ∀ i, (i,f i)∉X) :
    mixedChoosable (graph X) 6 5 := by
  have incl := relabel X (Equiv.refl _) f BKWCrown.graph (fun i j h =>
    BKWCrown.link i j (by rintro rfl; exact miss i h))
  intro V E hv he
  exact restrict (simple_graph X) incl BKWCrown.lists V E (fun i => (by decide : 5≤6).trans (hv i)) he

def count : I → ℕ := ![17,18,18,18,19]

def table : (h : I) → Multi 10 (count h)
  | ⟨0,_⟩ => host0
  | ⟨1,_⟩ => host1
  | ⟨2,_⟩ => host2
  | ⟨3,_⟩ => host3
  | ⟨4,_⟩ => host4

theorem edges : ∀ h i j : I, (i,j)∉absent h →
    linked (table h) (place (.inl i : I ⊕ I)) (place (.inr j : I ⊕ I)) := by decide

theorem maximal_case (X : Board 5 5) (mx : maximal 4 X) :
    mixedChoosable (graph X) 6 5 ∨ embeds (graph X) host4 := by
  rcases fork X mx with ⟨f,h⟩|⟨u,v,F⟩
  · exact .inl (crown X f h)
  obtain ⟨w,z,h,ok⟩ := shapes X mx u v F
  have inc := relabel X w z (table h) (fun i j e => edges h i j (fun bad => ok (i,j) bad e))
  fin_cases h
  · exact .inl (restrict (simple_graph X) inc lists0)
  · exact .inl (restrict (simple_graph X) inc lists1)
  · exact .inl (restrict (simple_graph X) inc lists2)
  · exact .inl (restrict (simple_graph X) inc lists3)
  · exact .inr inc

end MathPapers.Combinatorics.BKWTenFiveTransfer
