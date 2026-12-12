import MathPapers.Combinatorics.BKWCrownCoreTransfer

/-! A mixed-threshold deletion rule on induced vertex sets, counting parallel rows exactly. -/
namespace MathPapers.Combinatorics.BKWThresholdPeel
open Finset BKWCut BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenState
variable {n m a b : ℕ}

def atVertex (G : Multi n m) (S : Nodes n) (x) := incidentRows G (rows G S) x

def pair (G : Multi n m) (S : Nodes n) (e) :=
  atVertex G S (G.first.get e) ∪ atVertex G S (G.second.get e)

def Safe (G : Multi n m) (a b : ℕ) (S : Nodes n) (x) :=
  (nbr G S x).card + (atVertex G S x).card < a ∧
  ∀ e, addRow G S x e → (pair G S e).card < b

instance (G : Multi n m) (a b S x) : Decidable (Safe G a b S x) := by
  unfold Safe
  infer_instance

def Stable (G : Multi n m) (a b : ℕ) (S : Nodes n) := ∀ x ∈ S, ¬ Safe G a b S x

def pick (G : Multi n m) (a b : ℕ) (S : Nodes n) :=
  (List.finRange n).find? fun x => decide (x ∈ S ∧ Safe G a b S x)

theorem picked {G : Multi n m} {S x} (eq : pick G a b S = some x) :
    x ∈ S ∧ Safe G a b S x := by
  have found := List.find?_some eq
  exact of_decide_eq_true found

theorem terminal {G : Multi n m} {S} (eq : pick G a b S = Option.none) :
    Stable G a b S := fun x hx ok =>
  List.find?_eq_none.mp eq x (List.mem_finRange x) (decide_eq_true ⟨hx,ok⟩)

theorem vertex_mono (G : Multi n m) {T S : Nodes n} (sub : T ⊆ S) (x) :
    atVertex G T x ⊆ atVertex G S x := by
  apply filter_subset_filter
  intro e he
  obtain ⟨_,u,v⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _,sub u,sub v⟩

theorem pair_mono (G : Multi n m) {T S : Nodes n} (sub : T ⊆ S) (e) :
    pair G T e ⊆ pair G S e := union_subset_union (vertex_mono G sub _) (vertex_mono G sub _)

theorem safe_mono (G : Multi n m) {T S : Nodes n} (sub : T ⊆ S) {x}
    (ok : Safe G a b S x) : Safe G a b T x := by
  have le : nbr G T x ⊆ nbr G S x := filter_subset_filter _ sub
  exact ⟨lt_of_le_of_lt (Nat.add_le_add (card_le_card le) (card_le_card (vertex_mono G sub x))) ok.1,
    fun e he => lt_of_le_of_lt (card_le_card (pair_mono G sub e))
      (ok.2 e ⟨sub he.1,sub he.2.1,he.2.2⟩)⟩

theorem overlap (G : Multi n m) (S : Nodes n) (e) :
    (pair G S e).card +
      (atVertex G S (G.first.get e) ∩ atVertex G S (G.second.get e)).card =
    (atVertex G S (G.first.get e)).card + (atVertex G S (G.second.get e)).card :=
  card_union_add_card_inter ..

end MathPapers.Combinatorics.BKWThresholdPeel
