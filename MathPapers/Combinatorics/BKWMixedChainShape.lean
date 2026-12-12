import MathPapers.Combinatorics.BKWMixedChainChoice

/-! Two disjoint parallel pairs, linked by a single row between their inner endpoints. -/
namespace MathPapers.Combinatorics.BKWMixedChainShape
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
variable {n m : ℕ}

def Corner (G : Multi n m) (x y z : Fin n) (e : Fin m) :=
  linked G y x ∧ mult G y x = 2 ∧ x ≠ z ∧ y ≠ z ∧ incident G y e ∧ incident G z e

def Bridge (G : Multi n m) (x y u v : Fin n) (e : Fin m) :=
  Corner G x y v e ∧ Corner G u v y e ∧ x ≠ u

def area (G : Multi n m) (x y u v : Fin n) (e : Fin m) : Active n m :=
  insert (.inr e) (cluster G y x ∪ cluster G v u)

theorem endpoints (G : Multi n m) {x y w e} (ne : x ≠ y) (a : incident G x e)
    (b : incident G y e) (p : incident G w e) : w = x ∨ w = y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | contradiction | exact p | exact Or.symm p

theorem corner_ne (G : Multi n m) {x y z e} (c : Corner G x y z e) : y ≠ x :=
  fun eq => BKWVertexGraph.no_self G x (eq ▸ c.1)

theorem far (G : Multi n m) {x y z e} (c : Corner G x y z e) : ¬ incident G x e := by
  have ne := corner_ne G c; obtain ⟨_,_,a,b,h,k⟩ := c
  intro hit
  exact (endpoints G b h k hit).elim (Ne.symm ne) a

theorem row_out (G : Multi n m) {x y z e} (c : Corner G x y z e) :
    Sum.inr e ∉ cluster G y x := by simp [cluster,mem_bundle,far G c]

theorem unused (G : Multi n m) {x y z e} (c : Corner G x y z e) :
    Sum.inl z ∉ cluster G y x := by
  simp [cluster,Ne.symm c.2.2.1,Ne.symm c.2.2.2.1]

theorem row_hits (G : Multi n m) {x y z e} (c : Corner G x y z e) {i}
    (hi : i ∈ (cluster G y x).erase (.inl x)) : conflict G (.inr e) i :=
  flip_conflict G (outside_touch G c.2.2.2.2.1 (far G c) (mem_erase.mp hi).2 (mem_erase.mp hi).1)

theorem flip (G : Multi n m) {x y u v e} (c : Bridge G x y u v e) : Bridge G u v x y e :=
  ⟨c.2.1,c.1,Ne.symm c.2.2⟩

theorem distinct (G : Multi n m) {x y u v e} (c : Bridge G x y u v e) {a b}
    (ha : a = x ∨ a = y) (hb : b = u ∨ b = v) : a ≠ b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact c.2.2
  · exact c.1.2.2.1
  · exact Ne.symm c.2.1.2.2.1
  · exact c.1.2.2.2.1

theorem disjoint (G : Multi n m) {x y u v e} (c : Bridge G x y u v e) :
    Disjoint (cluster G y x) (cluster G v u) := by
  apply disjoint_left.mpr
  rintro (a|a) h k
  · exact distinct G c (Or.symm (by simpa [cluster] using h)) (Or.symm (by simpa [cluster] using k)) rfl
  · have l := (mem_bundle G).mp (inr_mem_disjSum.mp h)
    have r := (mem_bundle G).mp (inr_mem_disjSum.mp k)
    exact distinct G c (endpoints G (Ne.symm (corner_ne G c.1)) l.2 l.1 r.1) (Or.inr rfl) rfl

theorem no_triangle (G : Multi n m) (bp : Bip G) {a b c} (x : linked G a b)
    (y : linked G b c) : ¬ linked G a c := by
  obtain ⟨s,h⟩ := bp
  intro z
  have one := h _ (mem_univ _) _ (mem_univ _) x
  have two := h _ (mem_univ _) _ (mem_univ _) y
  have three := h _ (mem_univ _) _ (mem_univ _) z
  cases h₁ : s a <;> cases h₂ : s b <;> cases h₃ : s c <;> simp [h₁,h₂,h₃] at one two three

theorem cross (G : Multi n m) (bp : Bip G) {x y u v e} (c : Bridge G x y u v e)
    {i j} (hi : i ∈ cluster G y x) (hj : j ∈ cluster G v u) (rel : conflict G i j) :
    (i = .inl y ∧ j = .inl v) ∨ (i = .inl x ∧ j = .inl u ∧ linked G x u) := by
  have mid := shared_link G c.1.2.2.2.1 c.1.2.2.2.2.1 c.1.2.2.2.2.2
  rcases i with a|f <;> rcases j with b|g <;> simp only [cluster,inl_mem_disjSum,inr_mem_disjSum,
    mem_insert,mem_singleton,mem_bundle] at hi hj
  · rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact (no_triangle G bp mid c.2.1.1 rel).elim
    · exact (no_triangle G bp (swap G c.1.1) mid rel).elim
    · exact Or.inr ⟨rfl,rfl,rel⟩
  · exact (distinct G c hi.symm (endpoints G (Ne.symm (corner_ne G c.2.1)) hj.2 hj.1 rel) rfl).elim
  · exact (distinct G c (endpoints G (Ne.symm (corner_ne G c.1)) hi.2 hi.1 rel) hj.symm rfl).elim
  · have link (w) (a : incident G w f) (b : incident G w g) : False :=
      distinct G c (endpoints G (Ne.symm (corner_ne G c.1)) hi.2 hi.1 a)
        (endpoints G (Ne.symm (corner_ne G c.2.1)) hj.2 hj.1 b) rfl
    exact (rel.2.elim (link _ (Or.inl rfl)) (link _ (Or.inr rfl))).elim

end MathPapers.Combinatorics.BKWMixedChainShape
