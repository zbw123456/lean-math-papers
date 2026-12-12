import MathPapers.Combinatorics.BKWElevenFivePartitions

/-! Seven concrete maximal hosts. Every row omits exactly one column. -/
namespace MathPapers.Combinatorics.BKWElevenFiveHosts
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWTenFourBoardGraph BKWTenFiveTransfer BKWElevenFivePartitions
variable {n m : ℕ}

def host : Kind → Multi 11 25
  | ⟨0,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,6,7,8,9,10],by decide⟩
  | ⟨1,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,5,7,8,9,10],by decide⟩
  | ⟨2,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,5,7,8,9,10,5,7,8,9,10],by decide⟩
  | ⟨3,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,6,7,8,9,10,5,7,8,9,10,5,6,8,9,10],by decide⟩
  | ⟨4,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,5,7,8,9,10,5,7,8,9,10,5,6,8,9,10],by decide⟩
  | ⟨5,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,6,7,8,9,10,5,7,8,9,10,5,6,8,9,10,5,6,7,9,10],by decide⟩
  | ⟨6,_⟩ => ⟨#v[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4],
    #v[6,7,8,9,10,5,7,8,9,10,5,6,8,9,10,5,6,7,9,10,5,6,7,8,10],by decide⟩

def side (x : Fin 11) := decide (5≤x.val)

theorem bipartite (h : Kind) : twoColor (host h) univ side := by
  have cross := (by decide : ∀ a e, side ((host a).first.get e)≠side ((host a).second.get e)) h
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact cross e
  · exact (cross e).symm

set_option maxHeartbeats 1600000 in
theorem facts : ∀ h, simple (host h) ∧ maxDegree (host h)=5 := by
  unfold simple Function.Injective
  decide

theorem edges : ∀ h i j, j≠missing h i →
    linked (host h) (place (.inl i : I ⊕ J)) (place (.inr j : I ⊕ J)) := by decide

theorem relabel (X : Board 5 6) (h : Kind) (r : I ≃ I) (c : J ≃ J)
    (ok : ∀ i j, (r i,c j)∈X → j≠missing h i) : embeds (graph X) (host h) := by
  let p : I ⊕ J ≃ Fin 11 := place
  let e := (p.symm.trans (Equiv.sumCongr r.symm c.symm)).trans p
  have main (z : Fin X.card) : linked (host h) (e ((graph X).first.get z)) (e ((graph X).second.get z)) := by
    let i := (cells X z).val.1
    let j := (cells X z).val.2
    have mem : (r (r.symm i),c (c.symm j))∈X := by simp [i,j]
    simp only [graph,BKWRegularize.row_get]
    change linked (host h) (e (p (.inl i))) (e (p (.inr j)))
    simpa [e,p] using edges h _ _ (ok _ _ mem)
  refine ⟨e.toEmbedding,?_⟩
  rintro x y ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact main z
  · exact BKWVertexGraph.swap _ (main z)

theorem reduce (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (l : (shoreSet s false).card=5) (r : (shoreSet s true).card=6) (cap : maxDegree G≤5) :
    ∃ h, embeds G (host h) := by
  let X := data G s l r
  have ok : bounded 5 X := data_bounded G s l r (fun x => (BKWSectionSeven.degree_le_max G x).trans cap)
  obtain ⟨h,a,b,good⟩ := cover X ok
  exact ⟨h,compose (inclusion G s bp l r X Subset.rfl) (relabel X h a b good)⟩

end MathPapers.Combinatorics.BKWElevenFiveHosts
