import MathPapers.Combinatorics.BKWElevenSingleGrid6Blocks5

namespace MathPapers.Combinatorics.BKWElevenSingleGrid6Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data360 : List (Entry (tail 18)) :=
  [⟨16588800,[5,2,3,0,3,0,2,4,1,2,2,4,3,1,3,2,1,0],-859963392000,by decide +kernel⟩,
   ⟨-9953280,[0,2,0,3,3,0,2,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6635520,[5,2,0,3,3,0,2,4,1,2,2,4,3,1,3,2,1,0],2149908480000,by decide +kernel⟩,
   ⟨-49766400,[3,2,3,0,5,0,2,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨49766400,[0,2,0,3,5,0,2,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩]

theorem join360 : scan (tail 13) [0,2,4,1,2,2,4,3,1,3,2,1,0] = -28531521434419200000 :=
  (assemble ((tail 13).take 5) (tail 18) _ data360 (by decide +kernel)).trans (by decide +kernel)

private def data361 : List (Entry (tail 18)) :=
  [⟨-9953280,[3,2,3,0,0,3,2,4,1,2,2,4,3,1,3,2,1,0],-1074954240000,by decide +kernel⟩,
   ⟨16588800,[5,2,3,0,0,3,2,4,1,2,2,4,3,1,3,2,1,0],-2149908480000,by decide +kernel⟩,
   ⟨-6635520,[5,2,0,3,0,3,2,4,1,2,2,4,3,1,3,2,1,0],3762339840000,by decide +kernel⟩,
   ⟨9953280,[3,2,3,0,5,3,2,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-9953280,[0,2,0,3,5,3,2,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩]

theorem join361 : scan (tail 13) [3,2,4,1,2,2,4,3,1,3,2,1,0] = -49930162510233600000 :=
  (assemble ((tail 13).take 5) (tail 18) _ data361 (by decide +kernel)).trans (by decide +kernel)

private def data362 : List (Entry (tail 16)) :=
  [⟨-13824,[3,0,0,2,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨9216,[0,2,0,2,3,4,1,2,2,4,3,1,3,2,1,0],2708884684800000,by decide +kernel⟩,
   ⟨4608,[3,2,0,2,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-20736,[3,0,5,2,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨13824,[0,2,5,2,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨6912,[3,2,5,2,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩]

theorem join362 : scan (tail 13) [2,3,4,1,2,2,4,3,1,3,2,1,0] = 24965081255116800000 :=
  (assemble ((tail 13).take 3) (tail 16) _ data362 (by decide +kernel)).trans (by decide +kernel)

private def data363 : List (Entry (tail 13)) :=
  [⟨-192,[2,0,4,1,2,2,4,3,1,3,2,1,0],14265760717209600000,join359⟩,
   ⟨96,[3,0,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨192,[0,2,4,1,2,2,4,3,1,3,2,1,0],-28531521434419200000,join360⟩,
   ⟨-48,[3,2,4,1,2,2,4,3,1,3,2,1,0],-49930162510233600000,join361⟩,
   ⟨-96,[0,3,4,1,2,2,4,3,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨48,[2,3,4,1,2,2,4,3,1,3,2,1,0],24965081255116800000,join362⟩]

theorem join363 : scan (tail 11) [4,1,2,2,4,3,1,3,2,1,0] = -4622106472375910400000 :=
  (assemble ((tail 11).take 2) (tail 13) _ data363 (by decide +kernel)).trans (by decide +kernel)

private def data364 : List (Entry (tail 11)) :=
  [⟨-12,[0,0,2,2,4,3,1,3,2,1,0],-253017532080429465600000,join340⟩,
   ⟨48,[3,0,2,2,4,3,1,3,2,1,0],-287426546930339020800000,join346⟩,
   ⟨-36,[4,0,2,2,4,3,1,3,2,1,0],-294102922945993113600000,join353⟩,
   ⟨12,[0,1,2,2,4,3,1,3,2,1,0],-18317236760897126400000,join355⟩,
   ⟨-48,[3,1,2,2,4,3,1,3,2,1,0],-8045889044506214400000,join358⟩,
   ⟨36,[4,1,2,2,4,3,1,3,2,1,0],-4622106472375910400000,join363⟩]

theorem join364 : scan (tail 9) [2,2,4,3,1,3,2,1,0] = -172558641635367321600000 :=
  (assemble ((tail 9).take 2) (tail 11) _ data364 (by decide +kernel)).trans (by decide +kernel)

private def data365 : List (Entry (tail 9)) :=
  [⟨-6912,[0,4,3,2,1,3,2,1,0],123256172596690944000000,join56⟩,
   ⟨6912,[3,4,3,2,1,3,2,1,0],86279320817683660800000,join101⟩,
   ⟨6912,[0,3,4,2,1,3,2,1,0],-123256172596690944000000,join164⟩,
   ⟨-6912,[3,3,4,2,1,3,2,1,0],-86279320817683660800000,join217⟩,
   ⟨5184,[0,4,2,3,1,3,2,1,0],246512345193381888000000,join263⟩,
   ⟨-5184,[2,4,2,3,1,3,2,1,0],172558641635367321600000,join289⟩,
   ⟨-5184,[0,2,4,3,1,3,2,1,0],-246512345193381888000000,join335⟩,
   ⟨5184,[2,2,4,3,1,3,2,1,0],-172558641635367321600000,join364⟩]

theorem join365 : scan (tail 5) [1,3,2,1,0] = 255583999496498341478400000 :=
  (assemble ((tail 5).take 4) (tail 9) _ data365 (by decide +kernel)).trans (by decide +kernel)

private def data366 : List (Entry (tail 5)) :=
  [⟨24,[1,3,2,1,0],255583999496498341478400000,join365⟩]

theorem join366 : scan (tail 0) [] = 6134015987915960195481600000 :=
  (assemble ((tail 0).take 5) (tail 5) _ data366 (by decide +kernel)).trans (by decide +kernel)

theorem numerical : scan schedule [] = 6134015987915960195481600000 := join366

end MathPapers.Combinatorics.BKWElevenSingleGrid6Blocks
