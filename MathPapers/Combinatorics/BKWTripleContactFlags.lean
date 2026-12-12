import MathPapers.Combinatorics.BKWTripleContactRows

namespace MathPapers.Combinatorics.BKWTripleContactFlags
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

def flagged (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) :=
  ∀ a∈A, ∀ b∈B, ∀ c∈C,
    ∃ i∈X, R i⊆{a,b,c} ∧ ∀ d∈R i,
      (d=a ∧ linked G i y) ∨ (d=b ∧ linked G i z) ∨ (d=c ∧ linked G i t)

theorem projection (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (h : flagged G y z t X R A B C) : blocks X R A B C := by
  intro a ma b mb c mc
  obtain ⟨i,hi,sub,_⟩ := h a ma b mb c mc
  exact ⟨i,hi,sub⟩

theorem swap (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (h : flagged G y z t X R A B C) : flagged G y t z X R A C B := by
  intro a ma c mc b mb
  obtain ⟨i,hi,sub,p⟩ := h a ma b mb c mc
  refine ⟨i,hi,by rw [pair_comm c b]; exact sub,fun d hd => ?_⟩
  rcases p d hd with q|q|q
  · exact .inl q
  · exact .inr (.inr q)
  · exact .inr (.inl q)

def allThree (G : Multi n m) (y z t : Fin n) (i : Fin n) :=
  linked G i y ∧ linked G i z ∧ linked G i t

theorem force_row (G : Multi n m) (y z t : Fin n) (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (h : flagged G y z t X R A B C)
    (x i j k) (a b u c v) (ma : a∈A) (ca : c∈A) (mu : u∈B) (mc : c∈C) (mv : v∈C)
    (ab : a≠b) (ac : a≠c) (ub : u≠b) (vc : v≠c) (uc : u≠c) (vb : v≠b)
    (bc : b≠c) (au : a≠u) (av : a≠v) (uv : u≠v)
    (eq : X={x,i,j,k}) (rx : R x={a,u,v}) (ri : R i={b,c}) (rj : R j={u,c}) (rk : R k={b,v}) :
    allThree G y z t j := by
  have pick (d) (md : d∈A) (e) (me : e∈C) (db : d≠b) (eb : e≠b)
      (notX : ¬R x⊆{d,u,e}) :
      ∀ p∈R j, (p=d ∧ linked G j y) ∨ (p=u ∧ linked G j z) ∨ (p=e ∧ linked G j t) := by
    obtain ⟨w,hw,sub,hit⟩ := h d md u mu e me
    rw [eq] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with r|r|r|r
    · subst w; exact (notX sub).elim
    · subst w
      have mem := sub (show b∈R i by simp [ri])
      simp [db.symm,ub.symm,eb.symm] at mem
    · subst w; exact hit
    · subst w
      have mem := sub (show b∈R k by simp [rk])
      simp [db.symm,ub.symm,eb.symm] at mem
  have first := pick a ma c mc ab bc.symm (fun p => by
    have mem := p (show v∈R x by simp [rx])
    simp [av.symm,uv.symm,vc] at mem)
  have second := pick c ca v mv bc.symm vb (fun p => by
    have mem := p (show a∈R x by simp [rx])
    simp [ac,au,av] at mem)
  have cc : c∈R j := by simp [rj]
  exact ⟨by simpa [uc.symm,vc.symm] using second c cc,
    by simpa [au.symm,uc] using first u (by simp [rj]),
    by simpa [ac.symm,uc.symm] using first c cc⟩

end MathPapers.Combinatorics.BKWTripleContactFlags
