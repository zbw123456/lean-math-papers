import MathPapers.Combinatorics.JMSRingOutside
import MathPapers.Combinatorics.BKWCubicTableIndex

/-! A shortest cycle together with its actual outgoing rows and remaining spokes. -/
namespace MathPapers.Combinatorics.JMSRingFrame
open BKWCut BKWVertexGraph JMSRingShortest Finset
variable {n m k : ℕ}

def Ends (G : Multi n m) (e : Fin m) (x y : Fin n) :=
  (G.first.get e = x ∧ G.second.get e = y) ∨ (G.first.get e = y ∧ G.second.get e = x)

structure Frame (G : Multi n m) (k : ℕ) where
  v : Circ k → Fin n
  z : Circ k → Fin n
  e : Circ k → Fin m
  t : Circ k → Fin m
  best : Shortest G v
  outside : ∀ i j, z i ≠ v j
  along : ∀ i, Ends G (e i) (v i) (v (i+1))
  spoke : ∀ i, Ends G (t i) (v i) (z i)
  degree : ∀ x, (star G x).card = 3

theorem third (G : Multi n m) {v : Circ k → Fin n} (best : Shortest G v)
    (many : ∀ x, 3 ≤ (nbr G univ x).card) (i : Circ k) :
    ∃ z, linked G (v i) z ∧ ∀ j, z ≠ v j := by
  by_contra! h
  have sub : nbr G univ (v i) ⊆ {v (i+1),v (i-1)} := by
    intro z hz
    have link := (mem_filter.mp hz).2
    obtain ⟨j,rfl⟩ := h z link
    rcases JMSRingArcs.chord G best link with rfl|eq
    · simp
    · exact mem_insert_of_mem (mem_singleton.mpr (congrArg v (eq_sub_of_add_eq eq.symm)))
  have le := (many _).trans (card_le_card sub)
  have := card_insert_le (v (i+1)) ({v (i-1)} : Finset _)
  rw [card_singleton] at this
  omega

theorem construct (G : Multi n m) (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (star G x).card = 3) : ∃ k, Nonempty (Frame G k) := by
  have many : ∀ x, 3 ≤ (nbr G univ x).card := fun x =>
    ((BKWEightConfigurations.neighbor_count (BKWCubicTableIndex.key_simple G hs) x).trans (reg x)).ge
  obtain ⟨k,v,best⟩ := shortest G non (fun x _ => Nat.le_trans (by decide : 2 ≤ 3) (many x))
  choose z link ext using third G best many
  choose e along using best.1.2
  choose t spoke using link
  exact ⟨k,⟨⟨v,z,e,t,best,ext,along,spoke,reg⟩⟩⟩

end MathPapers.Combinatorics.JMSRingFrame
