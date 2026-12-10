import MathPapers.Combinatorics.CGMNConnectivityPorts
import MathPapers.Combinatorics.CGMNConnectivityCore

/-! A label preserved by surviving edges is propagated through the undamaged
blocks of the base graph and then through every surviving replacement vertex. -/
namespace MathPapers.Combinatorics.CGMNConnectivityBlocks

open Finset BKWCut BKWVertexGraph CGMNReplacement CGMNConnectivityCore CGMNConnectivityPorts
variable {b m t : ℕ} (G : Multi b m) (s : Numbering G t)

def Along (D : Finset (Vertex b t)) (c : Vertex b t → Bool) : Prop :=
  ∀ e : Edge b m t, start G s e ∉ D → stop G s e ∉ D → c (start G s e) = c (stop G s e)

theorem connector_label {D : Finset (Vertex b t)} {c : Vertex b t → Bool} (hc : Along G s D c)
    (p : Port b t) (hp : term p ∉ D) (hq : term (mate G s p) ∉ D) :
    c (term p) = c (term (mate G s p)) := by
  let e := portEdge G s p
  rcases port_cases G s p with h | h
  · have eq : p = firstPort G s e := h
    rw [eq,mate_first] at hq ⊢
    rw [eq] at hp
    exact hc (.inr e) hp hq
  · have eq : p = secondPort G s e := h
    rw [eq,mate_second] at hq ⊢
    rw [eq] at hp
    exact (hc (.inr e) hq hp).symm

theorem block_label {D : Finset (Vertex b t)} {c : Vertex b t → Bool} (hc : Along G s D c)
    (x : Fin b) (i : Fin (t-1)) (hi : priv x i ∉ D) (j : Fin t) (hj : term (x,j) ∉ D)
    (v : Vertex b t) (vx : v.1 = x) (hv : v ∉ D) : c v = c (term (x,j)) := by
  obtain ⟨y,a | k⟩ := v
  · subst x
    exact hc (.inl (y,a,j)) hv hj
  · subst x
    exact (hc (.inl (y,i,k)) hi hv).symm.trans (hc (.inl (y,i,j)) hi hj)

theorem clean_label {D : Finset (Vertex b t)} {c : Vertex b t → Bool} (hc : Along G s D c)
    (ht : 2 ≤ t) (x : Fin b) (clean : x ∉ damaged D) (j : Fin t)
    (v : Vertex b t) (vx : v.1 = x) : c v = c (term (x,j)) := by
  let i : Fin (t-1) := ⟨0,by omega⟩
  exact block_label G s hc x i (clean_vertex _ clean) j (clean_vertex _ clean) v vx
    (clean_vertex _ (vx ▸ clean))

theorem reaches_clean {D : Finset (Vertex b t)} {c : Vertex b t → Bool} (hc : Along G s D c)
    (simple : BKWSevenSurface.simple G) (small : D.card < t) (ht : 2 ≤ t)
    (j₀ : Fin t) (v : Vertex b t) (hv : v ∉ D) :
    ∃ x ∉ damaged D, c v = c (term (x,j₀)) := by
  classical
  by_cases has : ∃ i : Fin (t-1), priv v.1 i ∉ D
  · obtain ⟨i,hi⟩ := has
    obtain ⟨j,hj,clean⟩ := surviving_exit G s simple D small v.1
    let p : Port b t := (v.1,j)
    let q := mate G s p
    have qsurv : term q ∉ D := clean_vertex _ clean
    refine ⟨q.1,clean,?_⟩
    exact (block_label G s hc _ i hi j hj v rfl hv).trans
      ((connector_label G s hc p hj qsurv).trans (clean_label G s hc ht _ clean j₀ _ rfl))
  · push_neg at has
    have del := private_deletion small v.1 has
    obtain ⟨x,a | j⟩ := v
    · exact False.elim (hv (has a))
    · let p : Port b t := (x,j)
      let q := mate G s p
      have clean : q.1 ∉ damaged D := by
        intro h
        obtain ⟨w,hw,eq⟩ := mem_image.mp h
        rw [del] at hw
        obtain ⟨i,_,rfl⟩ := mem_image.mp hw
        exact mate_cross G s p eq.symm
      exact ⟨_,clean,(connector_label G s hc p hv (clean_vertex _ clean)).trans
        (clean_label G s hc ht _ clean j₀ _ rfl)⟩

theorem surviving_constant (simple : BKWSevenSurface.simple G) (ht : 2 ≤ t)
    (D : Finset (Vertex b t)) (small : D.card < t) (con : connected G (univ \ damaged D))
    (c : Vertex b t → Bool) (hc : Along G s D c) {u v : Vertex b t} (hu : u ∉ D) (hv : v ∉ D) :
    c u = c v := by
  let j₀ : Fin t := ⟨0,by omega⟩
  let a := fun x => c (term (x,j₀))
  have along (e : Fin m) (hf : G.first.get e ∈ univ \ damaged D)
      (hs : G.second.get e ∈ univ \ damaged D) : a (G.first.get e) = a (G.second.get e) := by
    have fc := (mem_sdiff.mp hf).2
    have sc := (mem_sdiff.mp hs).2
    let p := firstPort G s e
    let q := secondPort G s e
    have join : c (term p) = c (term q) := hc (.inr e) (clean_vertex _ fc) (clean_vertex _ sc)
    exact (clean_label G s hc ht _ fc j₀ (term p) rfl).symm.trans
      (join.trans (clean_label G s hc ht _ sc j₀ (term q) rfl))
  have allv := (connected_iff_edges G _).mp con a along
  obtain ⟨x,hx,ux⟩ := reaches_clean G s hc simple small ht j₀ u hu
  obtain ⟨y,hy,vy⟩ := reaches_clean G s hc simple small ht j₀ v hv
  exact ux.trans ((allv x (mem_sdiff.mpr ⟨mem_univ _,hx⟩) y (mem_sdiff.mpr ⟨mem_univ _,hy⟩)).trans vy.symm)

end MathPapers.Combinatorics.CGMNConnectivityBlocks
