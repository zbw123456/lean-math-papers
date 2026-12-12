import MathPapers.Combinatorics.BKWTheoremCCounterexamples

/-! In a common palette of d+1 colours the d edges at a regular vertex
use exactly the colours other than its vertex colour. Counting the edges
of a fixed colour gives equally many vertices of that colour on the two
shores of an equibipartite regular endpoint graph. -/
namespace MathPapers.Combinatorics.BKWRegularShoreEquality
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice
variable {n m k d : ℕ}

theorem missing (G : Multi n m) {w} (ok : totalLegal G (palette n (d+1)) (palette m (d+1)) w)
    {x} (reg : (star G x).card=d) :
    (star G x).image w.2.get = (range (d+1)).erase (w.1.get x) := by
  have inV : w.1.get x∈range (d+1) := by simpa [palette,Vector.get] using ok.1.1 x
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨BKWTheoremCCounterexamples.avoids_incident ok he,by simpa [palette,Vector.get] using ok.2.1.1 e⟩
  · rw [card_erase_of_mem inV,card_range,card_image_of_injOn (star_injection _ ok.2.1 x),reg]
    omega

theorem matched (G : Multi n m) {w} (ok : totalLegal G (palette n (d+1)) (palette m (d+1)) w)
    (reg : ∀ x, (star G x).card=d) (p : Fin k → Fin n) (f : Fin m → Fin k)
    (ends : ∀ i e, incident G (p i) e ↔ f e=i) {z : ℕ} (hz : z∈range (d+1)) :
    (univ.filter (fun i => w.1.get (p i)≠z)).card=(univ.filter (fun e => w.2.get e=z)).card := by
  let T := univ.filter (fun e => w.2.get e=z)
  have on (e) : e∈star G (p (f e)) := mem_filter.mpr ⟨mem_univ _,(ends ..).mpr rfl⟩
  have inj : Set.InjOn f T := by
    intro a ha b hb eq
    apply star_injection G ok.2.1 (p (f a)) (on a) (eq.symm ▸ on b)
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have image : T.image f = univ.filter (fun i => w.1.get (p i)≠z) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      refine mem_filter.mpr ⟨mem_univ _,fun eq => ?_⟩
      exact BKWTheoremCCounterexamples.avoids_incident ok (on e) ((mem_filter.mp he).2.trans eq.symm)
    · intro hi
      have mem : z ∈ (range (d+1)).erase (w.1.get (p i)) := mem_erase.mpr ⟨(mem_filter.mp hi).2.symm,hz⟩
      rw [←missing G ok (reg _)] at mem
      obtain ⟨e,he,eq⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,(ends i e).mp (mem_filter.mp he).2⟩
  rw [←image,card_image_of_injOn inj]

theorem balanced (G : Multi n m) {w} (ok : totalLegal G (palette n (d+1)) (palette m (d+1)) w)
    (reg : ∀ x, (star G x).card=d) (p q : Fin k → Fin n) (f g : Fin m → Fin k)
    (hp : ∀ i e, incident G (p i) e ↔ f e=i) (hq : ∀ i e, incident G (q i) e ↔ g e=i)
    {z : ℕ} (hz : z∈range (d+1)) :
    (univ.filter (fun i => w.1.get (p i)=z)).card=(univ.filter (fun i => w.1.get (q i)=z)).card := by
  have a := (matched G ok reg p f hp hz).trans (matched G ok reg q g hq hz).symm
  have add (side : Fin k → Fin n) : (univ.filter (fun i => w.1.get (side i)=z)).card+
      (univ.filter (fun i => w.1.get (side i)≠z)).card=k := by
    simpa only [ne_eq,card_univ,Fintype.card_fin] using
      (univ : Finset (Fin k)).filter_card_add_filter_neg_card_eq_card (fun i => w.1.get (side i)=z)
  have b := add p
  rw [a] at b
  exact Nat.add_right_cancel (b.trans (add q).symm)

theorem rectangle (G : Multi n m) {w} (ok : totalLegal G (palette n (d+1)) (palette m (d+1)) w)
    (reg : ∀ x, (star G x).card=d) (p q : Fin k → Fin n) (f g : Fin m → Fin k)
    (hp : ∀ i e, incident G (p i) e ↔ f e=i) (hq : ∀ i e, incident G (q i) e ↔ g e=i)
    (large : d+1<k) : ∃ i j u v, i≠j ∧ u≠v ∧
      ¬linked G (p i) (q u) ∧ ¬linked G (p i) (q v) ∧ ¬linked G (p j) (q u) ∧ ¬linked G (p j) (q v) := by
  have listed (x) : w.1.get x∈range (d+1) := by simpa [palette,Vector.get] using ok.1.1 x
  let label (i : Fin k) : Fin (d+1) := ⟨w.1.get (p i),mem_range.mp (listed _)⟩
  have noninj : ¬Function.Injective label := fun inj => (Nat.not_le_of_lt large) (by simpa using Fintype.card_le_of_injective label inj)
  simp only [Function.Injective,not_forall,Classical.not_imp] at noninj
  obtain ⟨i,j,same,ij⟩ := noninj
  let z := w.1.get (p i)
  have same' : w.1.get (p j)=z := (congrArg Fin.val same).symm
  have two : 1<(univ.filter (fun a => w.1.get (p a)=z)).card := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,j,mem_filter.mpr ⟨mem_univ _,same'⟩,ij⟩
  rw [balanced G ok reg p q f g hp hq (listed _)] at two
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp two
  have U := (mem_filter.mp hu).2
  have V := (mem_filter.mp hv).2
  exact ⟨i,j,u,v,ij,uv,fun e => ok.1.2 _ _ e U.symm,fun e => ok.1.2 _ _ e V.symm,
    fun e => ok.1.2 _ _ e (same'.trans U.symm),fun e => ok.1.2 _ _ e (same'.trans V.symm)⟩

end MathPapers.Combinatorics.BKWRegularShoreEquality
