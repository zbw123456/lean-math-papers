import MathPapers.Combinatorics.JMSCodecPalette

/-! No default colour is needed, even for an empty type. -/
namespace MathPapers.Combinatorics.JMSCodecRestore
open BKWCut BKWVariableLists BKWTotalColoring BKWTrimRows BKWColorLabels JMSCodecPalette
  JMSBoundSpokes
variable {n m h : ℕ} {C : Type*} [DecidableEq C]

abbrev Output (C : Type*) (n m h : ℕ) := Vector C n × Vector C m × Vector C h

def Legal (G : Multi n m) (host : Fin h → Fin n) (V : Input n C) (E : Input m C) (H : Input h C)
    (w : Output C n m h) :=
  totalLegal G V E (w.1,w.2.1) ∧ Fit G host (fun i => (H.get i).toFinset)
    w.1.get w.2.1.get w.2.2.get

def decode (G : Multi n m) (host : Fin h → Fin n) (V : Input n C) (E : Input m C) (H : Input h C)
    (S : List C) (vs : support (table 5 V) ⊆ S) (es : support (table 5 E) ⊆ S)
    (hs : support (table 4 H) ⊆ S) (w : JMSHalfAPI.Output n m h)
    (ok : JMSHalfAPI.Legal G host (number S 5 V) (number S 5 E) (number S 4 H) w) :
    Output C n m h :=
  (BKWColorLabels.decode S _ vs w.1 ok.1.1.1,
   BKWColorLabels.decode S _ es w.2.1 ok.1.2.1.1,
   BKWColorLabels.decode S _ hs w.2.2 (fun i => List.mem_toFinset.mp (ok.2.1 i)))

theorem correct (G : Multi n m) (host : Fin h → Fin n) (V : Input n C) (E : Input m C) (H : Input h C)
    (S : List C) (vs : support (table 5 V) ⊆ S) (es : support (table 5 E) ⊆ S)
    (hs : support (table 4 H) ⊆ S) (w : JMSHalfAPI.Output n m h)
    (ok : JMSHalfAPI.Legal G host (number S 5 V) (number S 5 E) (number S 4 H) w) :
    Legal G host V E H (decode G host V E H S vs es hs w ok) := by
  have old := BKWColorLabels.restore G _ _ S vs es ok.1
  have v := decoded_row S _ vs w.1 ok.1.1.1
  have e := decoded_row S _ es w.2.1 ok.1.2.1.1
  have a := decoded_row S _ hs w.2.2 (fun i => List.mem_toFinset.mp (ok.2.1 i))
  refine ⟨⟨⟨fun i => originally 5 V i (v i).1,old.1.2⟩,
    ⟨fun i => originally 5 E i (e i).1,old.2.1.2⟩,old.2.2⟩,
    fun i => List.mem_toFinset.mpr (originally 4 H i (a i).1),?_,?_,?_⟩
  · intro i eq
    exact ok.2.2.1 i ((a i).2.symm.trans ((congrArg (code S) eq).trans (v _).2))
  · intro i j inc eq
    exact ok.2.2.2.1 i j inc ((a i).2.symm.trans ((congrArg (code S) eq).trans (e j).2))
  · intro i j same eq
    exact ok.2.2.2.2 i j same ((a i).2.symm.trans ((congrArg (code S) eq).trans (a j).2))

end MathPapers.Combinatorics.JMSCodecRestore
