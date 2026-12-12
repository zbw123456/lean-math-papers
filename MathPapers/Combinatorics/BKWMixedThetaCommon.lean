import MathPapers.Combinatorics.BKWMixedThetaMissing

namespace MathPapers.Combinatorics.BKWMixedThetaCommon
open Finset

open BKWMixedThetaShared BKWMixedThetaMissing BKWMixedThetaPath

variable {A B C D U V L R X Y E F T : Finset ℕ} {u v : ℕ}

theorem avoid (l : 2 ≤ L.card) (uv : u ≠ v) :
    ∃ a ∈ L, ∃ b ∈ L, u ≠ a ∧ v ≠ b ∧ a ≠ b := by
  obtain ⟨a,p,h⟩ := other l u
  obtain ⟨b,q,k⟩ := other l a
  by_cases bv : b = v
  · subst b
    exact ⟨v,q,a,p,uv,k,k⟩
  exact ⟨a,p,b,q,h.symm,Ne.symm bv,k.symm⟩

theorem solve (l : 2 ≤ A.card) (r : 2 ≤ B.card) (g : 2 ≤ C.card) (h : 2 ≤ D.card)
    (x : 3 ≤ U.card) (y : 3 ≤ V.card) (ll : 2 ≤ L.card) (rr : 2 ≤ R.card)
    (xx : 5 ≤ X.card) (yy : 5 ≤ Y.card) (ee : 4 ≤ E.card) (ff : 4 ≤ F.card) (s : 4 ≤ T.card) :
    ∃ a ∈ L, ∃ b ∈ R, Joint X Y E F T a b ∧
      ∃ u ∈ U, ∃ v ∈ V, u ≠ a ∧ v ≠ b ∧ Paint A B C D u v := by
  by_contra neg
  have row (a) (ha : a ∈ L) : ∃ b ∈ R, ¬ Joint X Y E F T a b := by
    obtain ⟨u,p,v,q,k⟩ := fixed_side l r g h (BKWMixedThetaSolve.size x a) y
    obtain ⟨b,hb,bv⟩ := other rr v
    exact ⟨b,hb,fun j => neg ⟨a,ha,b,hb,j,u,mem_of_mem_erase p,v,q,(mem_erase.mp p).1,bv.symm,k⟩⟩
  have col (b) (hb : b ∈ R) : ∃ a ∈ L, ¬ Joint X Y E F T a b := by
    obtain ⟨v,q,u,p,k⟩ := fixed_side g h l r (BKWMixedThetaSolve.size y b) x
    obtain ⟨a,ha,au⟩ := other ll u
    exact ⟨a,ha,fun j => neg ⟨a,ha,b,hb,j,u,p,v,mem_of_mem_erase q,au.symm,
      (mem_erase.mp q).1,BKWMixedThetaMissing.flip k⟩⟩
  have diag (a b) (bad : ¬ Joint X Y E F T a b) : a = b := by
    obtain ⟨c,hc,ca⟩ := other ll a
    obtain ⟨d,hd,db⟩ := other rr b
    obtain ⟨i,_,ci⟩ := row c hc
    obtain ⟨j,_,jd⟩ := col d hd
    exact BKWMixedThetaDiagonal.obstruction xx yy ee ff s bad ci ca
      (BKWMixedThetaDiagonal.full xx yy ee ff s bad jd db)
      (BKWMixedThetaDiagonal.full yy xx ff ee s (a:=b) (b:=a) (c:=i) (d:=c)
        (fun p => bad (BKWMixedThetaShared.flip p)) (fun p => ci (BKWMixedThetaShared.flip p)) ca)
  obtain ⟨u,p,v,q,k,uv⟩ := separate l r g h x y
  obtain ⟨a,ha,b,hb,ua,vb,ab⟩ := avoid ll uv
  obtain ⟨j,hj,bj⟩ := row b hb
  have jnt : Joint X Y E F T a b := Classical.byContradiction fun z => ab (diag _ _ z)
  exact neg ⟨a,ha,b,(diag b j bj).symm ▸ hj,jnt,u,p,v,q,ua,vb,k⟩

end MathPapers.Combinatorics.BKWMixedThetaCommon
