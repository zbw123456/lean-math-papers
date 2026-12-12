import MathPapers.Combinatorics.BKWElevenSingleRoot

/-! A local coefficient on the four-row remainder suffices for an
anchored degree-two column. -/
namespace MathPapers.Combinatorics.BKWElevenSingleProof
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenCubicFinish
open BKWElevenSingleRoot
open BKWCubicGrid (poly target clash)
set_option maxHeartbeats 1300000
set_option Elab.async false
variable (G : Multi 11 20) (rank : Fin 24 → ℕ) (pairs : List (Fin 24 × Fin 24))
  (slot : Fin 24 → Obj) (position : Obj → Fin 24)
  (v : Fin 11) (e a b d f : Fin 20)

def body := univ.image slot

def starSet := seed (.inl v) a b d

def hard := starSet v a b d ∪ body slot

def tailSet := insert (Sum.inr f) (hard slot v a b d)

theorem grid (inv : ∀ i, position (slot i)=i)
    (conf : ∀ i j, conflict G (slot i) (slot j) → clash pairs i j)
    (deg : pairs.length=∑ i, rank i) (coeff : (poly pairs).coeff (target rank) ≠ 0)
    (L : Obj → List ℕ) (room : ∀ i, rank i < (L (slot i)).toFinset.card) :
    ∃ t, valid G L (body slot) t := by
  obtain ⟨col,mem,sep⟩ := BKWCubicGrid.choose_slots rank pairs deg coeff
    (fun i => (L (slot i)).toFinset) room
  let t := table (fun i => some (col (position i)))
  have read (i) : entry t (slot i)=some (col i) := by simp [t,lookup,inv]
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,List.mem_toFinset.mp (mem i),read i⟩
  · intro x hx y hy rel
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [read,read,ne_eq,Option.some.injEq]
    exact sep i j (conf i j rel)

theorem solve (inv : ∀ i, position (slot i)=i)
    (conf : ∀ i j, conflict G (slot i) (slot j) → clash pairs i j)
    (deg : pairs.length=∑ i, rank i) (coeff : (poly pairs).coeff (target rank) ≠ 0)
    (irr : ¬ conflict G (.inl v) (.inl v))
    (ok1 : ready G {.inl v} a) (ok2 : ready G (insert (.inr a) {.inl v}) b)
    (ok3 : ready G (insert (.inr b) (insert (.inr a) {.inl v})) d)
    (cap : ∀ i, slot i≠.inl v ∧ rank i + (neighbors G (starSet v a b d) (slot i)).card <
      BKWPartialHost.need 6 5 (slot i))
    (dis : Disjoint (starSet v a b d) (body slot))
    (ok4 : ready G (hard slot v a b d) f)
    (fresh : Sum.inr e ∉ tailSet slot v a b d f)
    (touches : Sum.inl v ∈ neighbors G (tailSet slot v a b d f) (.inr e))
    (bound : (neighbors G (tailSet slot v a b d f) (.inr e)).card ≤ 5)
    (edges : ∀ j, Sum.inr j ∈ tailSet slot v a b d f ∪ {.inr e})
    (small : ∀ x, Sum.inl x ∉ tailSet slot v a b d f ∪ {.inr e} → (star G x).card≤2) :
    mixedChoosable G 6 5 := by
  intro V E hv he
  let L := lists V E
  obtain ⟨c,m,h⟩ := BKWElevenSingleRoot.choose (.inl v) (.inr e) L (hv v)
  obtain ⟨w,old⟩ := BKWElevenSingleRoot.start G (.inl v) L c a b d he irr (fun _ => by simp) ok1 ok2 ok3
  let T := trim (.inl v) L c
  let S := starSet v a b d
  have room (x) : BKWPartialHost.need 6 5 x≤(L x).toFinset.card := by
    cases x with
    | inl i => exact hv i
    | inr j => exact he j
  have enough (i) : rank i < (free G T S w (slot i)).toFinset.card := by
    obtain ⟨ne,d'⟩ := cap i
    have same : T (slot i)=L (slot i) := if_neg ne
    have z := free_card G T S w (slot i)
    rw [same] at z
    have := room (slot i)
    unfold S at *
    omega
  obtain ⟨t,new⟩ := grid G rank pairs slot position inv conf deg coeff _ enough
  obtain ⟨u,good⟩ := merge G T S (body slot) w t dis old new
  have hf : 5≤(T (.inr f)).toFinset.card := by simpa [T,BKWElevenSingleRoot.trim,L,lists] using he f
  have extended := BKWSevenPaint.extend G T (hard slot v a b d) (.inr f) u good ok4.1 (ok4.2.trans_le hf)
  obtain ⟨p,ready'⟩ := BKWElevenSingleRoot.last G (.inl v) (.inr e) L c m h (he e)
    (tailSet slot v a b d f) _ extended (fun rel => rel.1 rfl) fresh touches bound
  apply fill_vertices G V E _ p ready' edges
  intro x out
  have := small x out
  have := hv x
  omega

end MathPapers.Combinatorics.BKWElevenSingleProof
