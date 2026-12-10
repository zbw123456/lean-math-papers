import MathPapers.Combinatorics.CGMNReplacementBounds

/-! CGMN, arXiv:2611.37707v1, §5 p. 10. Comparison of the four
chromatic parameters of a finite loopless multigraph. All lists have
arbitrary natural labels, and their budgets count distinct colours. -/
namespace MathPapers.Combinatorics.CGMNColorGap

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWVertexPaint
open BKWSevenChoice BKWDecomposition BKWShannon CGMNReplacementBounds
variable {n m : ℕ}

def ordinaryEdge (G : Multi n m) (k : ℕ) := ∃ w, coloring G (palette m k) w

theorem greedy_vertices (G : Multi n m) (V : Input n ℕ)
    (room : ∀ x, maxDegree G < (pal V x).card) :
    ∃ v, decode (drain G V n univ) = some v ∧ vertexLegal G V v := by
  apply decode_valid
  apply drain_correct _ _ _ _ (by simp)
  intro T _ nonempty
  obtain ⟨x,hx⟩ := nonempty
  exact ⟨x,hx,(neighbor_degree G T x).trans_lt ((BKWSectionSeven.degree_le_max G x).trans_lt (room x))⟩

/-- Only the edge lists lose two colours. Vertex budgets here are local
to the vertex stage and do not have to reach k+2. -/
theorem trimmed_extension (G : Multi n m) {k : ℕ} (available : edgeChoosable G k)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G < (pal V x).card)
    (he : ∀ e, k+2 ≤ (E.get e).toFinset.card) : ∃ z, totalLegal G V E z := by
  obtain ⟨v,_,ok⟩ := greedy_vertices G V hv
  obtain ⟨w,ew⟩ := available (trim G E v) (fun e => by
    have := (he e).trans (trim_card G E v e)
    omega)
  exact ⟨(v,w),assemble G V E v w ok ew⟩

theorem list_extension (G : Multi n m) {k : ℕ} (available : edgeChoosable G k) : totalChoosable G (k+2) := by
  intro V E hv he
  have hd := edge_lower G available
  exact trimmed_extension G available V E (fun x => lt_of_lt_of_le (by omega) (hv x)) he

theorem restrict_edges (G : Multi n m) {k : ℕ} : ordinaryColorable G k → ordinaryEdge G k :=
  fun ⟨z,ok⟩ => ⟨z.2,ok.2.1⟩

theorem common_edges (G : Multi n m) {k} (h : edgeChoosable G k) : ordinaryEdge G k :=
  h (palette m k) (fun e => (palette_get e k) ▸ (card_range k).ge)

theorem common_total (G : Multi n m) {k} (h : totalChoosable G k) : ordinaryColorable G k :=
  h (palette n k) (palette m k) (by simp [palette_get]) (by simp [palette_get])

theorem edge_feasible (G : Multi n m) : ∃ k, edgeChoosable G k := by
  refine ⟨3*maxDegree G/2,fun E he => ?_⟩
  obtain ⟨w,_,ok⟩ := shannon_list_bound G E he
  exact ⟨w,ok⟩

noncomputable def edgeNumber (G : Multi n m) := sInf {k | ordinaryEdge G k}
noncomputable def totalNumber (G : Multi n m) := sInf {k | ordinaryColorable G k}
noncomputable def edgeListNumber (G : Multi n m) := sInf {k | edgeChoosable G k}
noncomputable def totalListNumber (G : Multi n m) := sInf {k | totalChoosable G k}

theorem parameters (G : Multi n m) :
    IsLeast {k | ordinaryEdge G k} (edgeNumber G) ∧
    IsLeast {k | ordinaryColorable G k} (totalNumber G) ∧
    IsLeast {k | edgeChoosable G k} (edgeListNumber G) ∧
    IsLeast {k | totalChoosable G k} (totalListNumber G) := by
  obtain ⟨k,h⟩ := edge_feasible G
  have least (S : Set ℕ) (nonempty : S.Nonempty) : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem nonempty,fun _ hk => Nat.sInf_le hk⟩
  have total := list_extension G h
  exact ⟨least _ ⟨k,common_edges G h⟩,least _ ⟨k+2,common_total G total⟩,
    least _ ⟨k,h⟩,least _ ⟨k+2,total⟩⟩

theorem list_total_le (G : Multi n m) : totalListNumber G ≤ edgeListNumber G + 2 :=
  (parameters G).2.2.2.2 (list_extension G (parameters G).2.2.1.1)

theorem edge_le_total (G : Multi n m) : edgeNumber G ≤ totalNumber G :=
  (parameters G).1.2 (restrict_edges G (parameters G).2.1.1)

theorem ordinary_le_list (G : Multi n m) :
    edgeNumber G ≤ edgeListNumber G ∧ totalNumber G ≤ totalListNumber G :=
  ⟨(parameters G).1.2 (common_edges G (parameters G).2.2.1.1),
   (parameters G).2.1.2 (common_total G (parameters G).2.2.2.1)⟩

theorem gap_three (G : Multi n m) (gap : totalNumber G + 3 ≤ totalListNumber G) :
    edgeNumber G < edgeListNumber G := by
  have := list_total_le G
  have := edge_le_total G
  omega

/-- A concrete list assignment of exactly the ordinary chromatic index
witnesses failure of edge choosability under the paper's gap hypothesis. -/
theorem bad_edge_lists (G : Multi n m) (gap : totalNumber G + 3 ≤ totalListNumber G) :
    ∃ E : Input m ℕ, (∀ e, (E.get e).toFinset.card = edgeNumber G) ∧ ¬ ∃ w, coloring G E w := by
  classical
  have bad : ¬edgeChoosable G (edgeNumber G) := fun h =>
    (not_lt_of_ge ((parameters G).2.2.1.2 h)) (gap_three G gap)
  unfold edgeChoosable at bad
  push_neg at bad
  obtain ⟨E,large,impossible⟩ := bad
  choose S sub size using fun e => exists_subset_card_eq (large e)
  let K : Input m ℕ := Vector.ofFn fun e => (S e).toList
  have eq (e) : (K.get e).toFinset = S e := by simp [K,BKWRegularize.row_get]
  refine ⟨K,fun e => (congrArg card (eq e)).trans (size e),?_⟩
  rintro ⟨w,ok⟩
  apply impossible w
  refine ⟨fun e => List.mem_toFinset.mp (sub e ?_),ok.2⟩
  rw [← eq e]
  exact List.mem_toFinset.mpr (ok.1 e)

/-- The list edge-colouring conjecture would preclude gaps of three. -/
theorem gap_at_most_two_of_edge_equality (G : Multi n m) (h : edgeListNumber G = edgeNumber G) :
    totalListNumber G ≤ totalNumber G + 2 := by
  have := list_total_le G
  have := edge_le_total G
  omega

/-- The paper's finite simple graph convention applies to its open question. -/
def gap_two_question := ∃ (n m : ℕ) (G : Multi n m),
  Function.Injective (fun e => s(G.first.get e,G.second.get e)) ∧ totalNumber G + 2 ≤ totalListNumber G

/-- The comparison proofs above also apply to loopless multigraphs. -/
def gap_two_multigraph_question := ∃ (n m : ℕ) (G : Multi n m), totalNumber G + 2 ≤ totalListNumber G

end MathPapers.Combinatorics.CGMNColorGap
