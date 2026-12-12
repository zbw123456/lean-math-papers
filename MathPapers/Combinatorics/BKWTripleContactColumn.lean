import MathPapers.Combinatorics.BKWTripleContactFlags

namespace MathPapers.Combinatorics.BKWTripleContactColumn
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap
open BKWTripleContactCross
open BKWTripleContactRows
open BKWTripleContactFlags

theorem enough (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (size : X.card=4) (hx : x∈X) (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (ha : 3≤A.card) (hb : 2≤B.card) (hc : 2≤C.card) (h : flagged G y z t X R A B C)
    : (∃ j∈X, ∃ k∈X, j≠x ∧ k≠x ∧ j≠k ∧ allThree G y z t j ∧ allThree G y z t k) ∧
      ∀ w∈X, w≠x → linked G w z ∧ linked G w t := by
  have bad := projection _ _ _ _ _ _ _ _ _ h
  have dj := apart X R A B C x size hx room large ha hb hc bad
  obtain ⟨⟨b,bb,ba⟩,⟨c,cc,ca⟩⟩ := crossing X R A B C x size hx room large ha hb hc bad
  obtain ⟨u,mu,ub⟩ := twice B hb b
  obtain ⟨v,mv,vc⟩ := twice C hc c
  obtain ⟨i,j,k,eq,ri,rj,rk,jx,kx,jk⟩ := row_ids X R A B C x size hx room large bad
    b u c v ba ca bb mu cc mv ub vc dj
  obtain ⟨a,ma,out⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({b,c} : Finset ℕ).card<A.card from lt_of_le_of_lt Finset.card_le_two ha)
  simp only [mem_insert,mem_singleton,not_or] at out
  have ab := Ne.symm (Ne.symm out.1)
  have ac := Ne.symm (Ne.symm out.2)
  have bc : b≠c := fun e => disjoint_left.mp dj (e ▸ bb) cc
  have uc : u≠c := fun e => disjoint_left.mp dj (e ▸ mu) cc
  have vb : v≠b := fun e => disjoint_left.mp dj bb (e ▸ mv)
  obtain ⟨rx,au,av,uv⟩ := special X R A B C x i j k large bad
    a b u c v ma mu mv ab ac ub vc uc vb eq ri rj rk
  have fj := force_row G y z t X R A B C h x i j k a b u c v ma ca mu cc mv
      ab ac ub vc uc vb bc au av uv eq rx ri rj rk
  have p := force_row G y t z X R A C B (BKWTripleContactFlags.swap _ _ _ _ _ _ _ _ _ h)
    x i k j a c v b u ma ba mv bb mu ac ab vc ub vb uc bc.symm av au uv.symm
    (by rw [eq,pair_comm k j]) (by rw [rx,pair_comm v u]) (by rw [ri,pair_comm])
    (by rw [rk,pair_comm]) (by rw [rj,pair_comm])
  refine ⟨⟨j,by simp [eq],k,by simp [eq],jx,kx,jk,fj,p.1,p.2.2,p.2.1⟩,?_⟩
  intro w hw wx
  rw [eq] at hw
  simp only [mem_insert,mem_singleton,wx,false_or] at hw
  rcases hw with e|e|e
  · subst w
    obtain ⟨r,hr,sub,hit⟩ := h a ma b bb c cc
    rw [eq] at hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with e|e|e|e
    · subst r
      have mem := sub (show u∈R x by simp [rx])
      simp [au.symm,ub,uc] at mem
    · subst r
      exact ⟨by simpa [ab.symm,bc] using hit b (by simp [ri]),
        by simpa [ac.symm,bc.symm] using hit c (by simp [ri])⟩
    · subst r
      have mem := sub (show u∈R j by simp [rj])
      simp [au.symm,ub,uc] at mem
    · subst r
      have mem := sub (show v∈R k by simp [rk])
      simp [av.symm,vb,vc] at mem
  · subst w; exact fj.2
  · subst w; exact ⟨p.2.2,p.2.1⟩

end MathPapers.Combinatorics.BKWTripleContactColumn
