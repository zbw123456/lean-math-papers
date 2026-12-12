import MathPapers.Combinatorics.BKWMixedThetaPath

namespace MathPapers.Combinatorics.BKWMixedThetaRigidity
open Finset

open BKWMixedThetaPath

variable {A B U V W X : Finset ℕ} {a b : ℕ}

theorem obstruction (_u : 2 ≤ U.card) (_v : 2 ≤ V.card) (w : 2 ≤ W.card) (x : 2 ≤ X.card)
    (bad : ¬ Good A B U V W X) (p : a ∈ A) (q : b ∈ B) (ab : a ≠ b)
    {c d : ℕ} (r : c ∈ A) (s : d ∈ B) (cd : c ≠ d) (diff : ¬ (a = c ∧ b = d)) :
    ¬ Pass U V a b ∨ ¬ Pass U V c d := by
  by_contra! h
  exact diff (fixed w x ab (fun k => bad ⟨_,p,_,q,ab,h.1,k⟩) cd
    (fun k => bad ⟨_,r,_,s,cd,h.2,k⟩))

theorem third (u : 2 ≤ U.card) (v : 2 ≤ V.card) (w : 2 ≤ W.card) (x : 2 ≤ X.card)
    (bad : ¬ Good A B U V W X) (p : a ∈ A) (q : b ∈ B) (ab : a ≠ b)
    {c d : ℕ} (r : c ∈ A) (s : d ∈ B) (cd : c ≠ d) (diff : ¬ (a = c ∧ b = d))
    {e f : ℕ} (t : e ∈ A) (z : f ∈ B) (ef : e ≠ f)
    (da : ¬ (a = e ∧ b = f)) (dc : ¬ (c = e ∧ d = f)) : False := by
  have one := obstruction u v w x bad p q ab r s cd diff
  have two := obstruction u v w x bad p q ab t z ef da
  have three := obstruction u v w x bad r s cd t z ef dc
  rcases one with j|j
  · rcases three with k|k
    · exact diff (fixed u v ab j cd k)
    exact da (fixed u v ab j ef k)
  rcases two with k|k
  · exact diff (fixed u v ab k cd j)
  exact dc (fixed u v cd j ef k)

theorem swap (l : 2 ≤ A.card) (r : 2 ≤ B.card) (u : 2 ≤ U.card) (v : 2 ≤ V.card)
    (w : 2 ≤ W.card) (x : 2 ≤ X.card) (bad : ¬ Good A B U V W X)
    (p : a ∈ A) (q : b ∈ B) (ab : a ≠ b) : b ∈ A ∧ a ∈ B := by
  obtain ⟨c,hc,ca⟩ := other l a
  obtain ⟨d,hd,db⟩ := other r b
  constructor
  · by_contra out
    obtain ⟨e,he,ed⟩ := other l d
    exact third u v w x bad p q ab hc q (by rintro rfl; contradiction)
      (fun h => ca h.1.symm) he hd ed (fun h => db h.2.symm) (fun h => db h.2.symm)
  by_contra out
  obtain ⟨e,he,ec⟩ := other r c
  exact third u v w x bad p q ab p hd (by rintro rfl; contradiction)
    (fun h => db h.2.symm) hc he ec.symm (fun h => ca h.1.symm) (fun h => ca h.1.symm)

theorem same {T : Finset ℕ} (u : 2 ≤ U.card) (v : 2 ≤ V.card) (t : 2 ≤ T.card)
    (ab : a ≠ b) (bad : ¬ Pass U V a b)
    (bad' : ¬ Pass T V a b ∨ ¬ Pass T V b a) : U = T := by
  obtain ⟨k,ka,_,p,q⟩ := failed u v bad
  rcases bad' with n|n
  · obtain ⟨j,_,jb,r,s⟩ := failed t v n
    have mem : j ∈ V := by simp [s]
    simp [q,jb] at mem
    rw [p,r,mem]
  obtain ⟨j,_,_,_,s⟩ := failed t v n
  have mem : a ∈ V := by simp [s]
  simp [q,ab,ka.symm] at mem

theorem rigid {T Y : Finset ℕ}
    (l : 2 ≤ A.card) (r : 2 ≤ B.card) (u : 2 ≤ U.card) (v : 2 ≤ V.card)
    (w : 2 ≤ W.card) (x : 2 ≤ X.card) (t : 2 ≤ T.card) (y : 2 ≤ Y.card)
    (bad : ¬ Good A B U V W X) (bad' : ¬ Good A B T V Y X) : U = T := by
  obtain ⟨a,p,_⟩ := other l 0
  obtain ⟨b,q,ba⟩ := other r a
  obtain ⟨s,j⟩ := swap l r u v w x bad p q ba.symm
  have z := obstruction t v y x bad' p q ba.symm s j ba (fun h => ba h.2)
  rcases obstruction u v w x bad p q ba.symm s j ba (fun h => ba h.2) with k|k
  · exact same u v t ba.symm k z
  exact same u v t ba k z.symm

end MathPapers.Combinatorics.BKWMixedThetaRigidity
