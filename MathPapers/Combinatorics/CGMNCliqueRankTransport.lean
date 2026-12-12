import MathPapers.Combinatorics.CGMNCliqueParity
import MathPapers.Combinatorics.CliqueRankPolynomial

/-! Transport a clique-rank certificate to the orientations of CGMN §4.
The clique, vertex and slot labels are arbitrary finite types. -/
namespace MathPapers.Combinatorics.CGMNCliqueRankTransport

open Finset CGMNTournament CGMNParity CGMNCliqueDirections CGMNCliqueParity
open scoped Sym2

variable {I V : Type*} [Fintype I] [Fintype V] {K : I → Type*} [∀ i,Fintype (K i)]
variable (index : Fin (Fintype.card I) ≃ I) (vertex : V ≃ Fin (Fintype.card V))
variable (rank : ∀ i, K i ≃ Fin (Fintype.card (K i))) (embed : ∀ i, K i ↪ V)

abbrev widths (j : Fin (Fintype.card I)) := Fintype.card (K (index j))

def numberedNode (i : Fin (Fintype.card I)) : Fin (widths (K:=K) index i) ↪ Fin (Fintype.card V) :=
  ((rank (index i)).symm.toEmbedding.trans (embed (index i))).trans vertex.toEmbedding

def asDraw (p : CliqueRankPolynomial.Orders K) : Family (widths (K:=K) index) :=
  fun i => ofOrder (((rank (index i)).symm.trans (p (index i))).trans (rank (index i)))

theorem draw_degree (p : CliqueRankPolynomial.Orders K) (j : Fin (Fintype.card I))
    (x : Fin (widths (K:=K) index j)) :
    degree (asDraw index rank p j) x = (rank (index j) (p (index j) ((rank (index j)).symm x))).val := by
  apply degree_ofOrder

theorem draw_ordered (p : CliqueRankPolynomial.Orders K) : transitive (asDraw index rank p) := by
  intro i
  exact ⟨_,fun _ _ => rfl⟩

theorem draw_total (p : CliqueRankPolynomial.Orders K) (v : V) :
    totalDegree (numberedNode index vertex rank embed) (asDraw index rank p) (vertex v) =
      CliqueRankPolynomial.powers (fun i => embed i) (fun i x => (rank i x).val) p v := by
  classical
  simp only [totalDegree,profile,draw_degree,CliqueRankPolynomial.powers,Finsupp.finset_sum_apply,
    Finsupp.single_apply,numberedNode,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    vertex.injective.eq_iff]
  calc
    _ = ∑ i, ∑ x : K (index i),
        if embed (index i) x = v then (rank (index i) (p (index i) x)).val else 0 := by
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp (rank (index i)).symm (fun x => if embed (index i) x = v then (rank (index i) (p (index i) x)).val else 0)
    _ = _ := Equiv.sum_comp index (fun i => ∑ x, if embed i x = v then (rank i (p i x)).val else 0)

theorem all_ordered (d : Family (widths (K:=K) index)) (h : transitive d) :
    ∃ p : CliqueRankPolynomial.Orders K, asDraw index rank p = d := by
  choose order hc using h
  let q (j : Fin (Fintype.card I)) : Equiv.Perm (K (index j)) :=
    ((rank (index j)).trans (order j)).trans (rank (index j)).symm
  let p := index.piCongrLeft (fun i => Equiv.Perm (K i)) q
  refine ⟨p,?_⟩
  funext j
  apply Draw.ext
  funext x y
  rw [hc j x y]
  have pj : p (index j) = q j := Equiv.piCongrLeft_apply_apply ..
  simp [asDraw,ofOrder,pj,q]


theorem unique_orientation (p : CliqueRankPolynomial.Orders K)
    (unique : ∀ q, CliqueRankPolynomial.powers (fun i => embed i) (fun i x => (rank i x).val) q =
      CliqueRankPolynomial.powers (fun i => embed i) (fun i x => (rank i x).val) p → q=p) :
    ∃! d : Family (widths (K:=K) index),
      totalDegree (numberedNode index vertex rank embed) d =
        totalDegree (numberedNode index vertex rank embed) (asDraw index rank p) ∧ transitive d := by
  refine ⟨asDraw index rank p,⟨rfl,draw_ordered index rank p⟩,?_⟩
  rintro d ⟨eq,h⟩
  obtain ⟨q,rfl⟩ := all_ordered index rank d h
  have same := unique q (by
    ext v
    simpa only [draw_total] using congrFun eq (vertex v))
  rw [same]

/-- Distinct cliques share at most one vertex. -/
def linearSystem {I V : Type*} {K : I → Type*} (embed : ∀ i, K i ↪ V) :=
  ∀ i j x y z w, x ≠ y → embed i x = embed j z → embed i y = embed j w → i = j

theorem numbered_linear (h : linearSystem embed) : linearSystem (numberedNode index vertex rank embed) := by
  intro i j x y z w ne first second
  apply index.injective
  apply h _ _ ((rank _).symm x) ((rank _).symm y) ((rank _).symm z) ((rank _).symm w)
  · exact (rank _).symm.injective.ne ne
  · exact vertex.injective first
  · exact vertex.injective second

variable {b n : ℕ} {k : Fin b → ℕ}

noncomputable def edgeLabel (node : ∀ i, Fin (k i) ↪ Fin n) (e : Edge k) :
    (AlonTarsi.underlying (reference node)).edgeSet :=
  ⟨s(node e.1 e.2.1,node e.1 e.2.2.val),(SimpleGraph.mem_edgeSet _).mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem edge_bijective (node : ∀ i, Fin (k i) ↪ Fin n) (h : linearSystem node) :
    Function.Bijective (edgeLabel node) := by
  constructor
  · rintro ⟨i,x,y,lt⟩ ⟨j,z,w,lt'⟩ eq
    obtain same | rev := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    · obtain rfl := h i j x y z w lt.ne same.1 same.2
      obtain rfl := (node i).injective same.1
      obtain rfl := (node i).injective same.2
      rfl
    · obtain rfl := h i j x y w z lt.ne rev.1 rev.2
      have hx : x = w := (node i).injective rev.1
      have hy : y = z := (node i).injective rev.2
      exact False.elim (lt_asymm lt (hx ▸ hy ▸ lt'))
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨e,h⟩ := (SimpleGraph.mem_edgeSet _).mp he
    exact ⟨e,Subtype.ext (Sym2.eq_iff.mpr h)⟩

noncomputable def partition (node : ∀ i, Fin (k i) ↪ Fin n) (linear : linearSystem node) :
    Partition (AlonTarsi.underlying (reference node)) k where
  node := node
  label := Equiv.ofBijective _ (edge_bijective node linear)
  endpoints _ := rfl

theorem clique_adj (node : ∀ i, Fin (k i) ↪ Fin n) (i : Fin b) {x y : Fin (k i)} (ne : x ≠ y) :
    (AlonTarsi.underlying (reference node)).Adj (node i x) (node i y) := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨⟨i,x,y,lt⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨i,y,x,lt⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem choose {Color : Type*} (linear : linearSystem embed) (p : CliqueRankPolynomial.Orders K)
    (unique : ∃! d : Family (widths (K:=K) index), totalDegree (numberedNode index vertex rank embed) d =
      totalDegree (numberedNode index vertex rank embed) (asDraw index rank p) ∧ transitive d)
    (L : V → Finset Color) (large : ∀ v, CliqueRankPolynomial.powers (fun i => embed i)
      (fun i x => (rank i x).val) p v < (L v).card) :
    ∃ c : V → Color, (∀ v, c v ∈ L v) ∧ ∀ i, Function.Injective (fun x => c (embed i x)) := by
  let node := numberedNode index vertex rank embed
  let P := partition node (numbered_linear index vertex rank embed linear)
  let ρ := totalDegree node (asDraw index rank p)
  have size (w : Fin (Fintype.card V)) : ρ w < (L (vertex.symm w)).card := by
    obtain ⟨v,rfl⟩ := vertex.surjective w
    simpa [ρ,node,draw_total] using large v
  obtain ⟨c,lists,proper⟩ := corollary_11 P ρ unique
    (fun w => L (vertex.symm w)) size
  refine ⟨fun v => c (vertex v), fun v => by simpa using lists (vertex v),?_⟩
  rintro i x y same
  obtain ⟨j,rfl⟩ := index.surjective i
  by_contra ne
  have adj := clique_adj node j ((rank _).injective.ne ne)
  apply proper _ _ adj
  simpa [node,numberedNode] using same

end MathPapers.Combinatorics.CGMNCliqueRankTransport
