import MathPapers.Combinatorics.BKWGridDifference

/-! Twenty sequential grid variables. The four starting history entries
represent fixed colours. Repeated backward references square their differences. -/
namespace MathPapers.Combinatorics.BKWFourSchedule

open BKWGridDifference

def leftRows : List Row :=
  [(3,[]),
   (3,[0, 0]),
   (3,[1, 1, 0, 0]),
   (3,[2, 2, 1, 1, 0, 0])]

def firstRow : List Row :=
  [(4,[3, 4, 4]),
   (4,[4, 0, 6, 6]),
   (4,[5, 1, 0, 8, 8]),
   (4,[6, 2, 1, 0, 10, 10])]

def suffix : List Row :=
  [(4,[6, 3, 8, 8]),
   (4,[7, 0, 3, 10, 10]),
   (4,[8, 1, 0, 3, 12, 12]),
   (4,[9, 2, 1, 0, 3, 14, 14]),
   (4,[9, 7, 3, 12, 12]),
   (4,[10, 0, 7, 3, 14, 14]),
   (4,[11, 1, 0, 7, 3, 16, 16]),
   (4,[12, 2, 1, 0, 7, 3, 18, 18]),
   (4,[12, 11, 7, 3, 16, 16]),
   (4,[13, 0, 11, 7, 3, 18, 18]),
   (4,[14, 1, 0, 11, 7, 3, 20, 20]),
   (4,[15, 2, 1, 0, 11, 7, 3, 22, 22])]

def edgeRows := firstRow ++ suffix

def rows := leftRows ++ edgeRows

def anchors : List ℤ := [0,1,2,3]

end MathPapers.Combinatorics.BKWFourSchedule
