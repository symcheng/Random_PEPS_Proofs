import PEPSProofs.CheckerboardStarPlanarWitnessTable

/-! The first sixteen blocks of the white opposite-arm witness.
Each row was exported with the integer allowance and the references it
uses. The kernel recomputes all prices in these blocks against the same
table of lower-depth nodes. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

private def node1 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1)}, ↑([(1,2)] : List StarPoint)⟩, 565856218, 1, 2⟩, (1,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,2)}, .starRestart, .starRestart⟩,
    ⟨{(0,2)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2)}, .starRestart, .starRestart⟩,
    ⟨{(1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2), (1,3)}, .starRestart, .starRestart⟩
  ]⟩


private def node2 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (1,1), (1,2), (1,3)}, ↑([(0,1), (1,0), (2,3)] : List StarPoint)⟩, 259881239, 1, 2⟩, (2,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4), (2,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node3 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,4)] : List StarPoint)⟩, 259881239, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node4 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 187727614, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node5 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1)}, ↑([(0,0), (0,3), (1,2)] : List StarPoint)⟩, 53614581, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .reference 2 ⟨false, true, true, (1,3)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 3 ⟨false, true, false, (1,1)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 4 ⟨false, true, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node6 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,0), (1,1)}, ↑([(1,2)] : List StarPoint)⟩, 565856218, 1, 2⟩, (1,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,2)}, .starRestart, .starRestart⟩,
    ⟨{(0,2)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2)}, .starRestart, .starRestart⟩,
    ⟨{(1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .starRestart, .starRestart⟩,
    ⟨{(2,2), (0,2), (1,3)}, .starRestart, .starRestart⟩
  ]⟩


private def node7 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,0), (2,1)}, ↑([(1,2), (3,1)] : List StarPoint)⟩, 2333494853, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node8 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,0), (1,1)}, ↑([(0,2), (1,2)] : List StarPoint)⟩, 6305771278, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2), (-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2), (-1,2), (0,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node9 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,0), (2,1)}, ↑([(1,2), (2,2), (3,1)] : List StarPoint)⟩, 2317044279, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node10 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1)}, ↑([(0,3), (1,2)] : List StarPoint)⟩, 328526984, 2, 2⟩, (1,2), .mixed, [
    ⟨∅, .reference 6 ⟨false, true, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(2,2)}, .reference 7 ⟨false, false, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 8 ⟨false, true, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .reference 9 ⟨false, false, false, (1,-1)⟩, .starRestart⟩
  ]⟩


private def node11 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 22070527, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node12 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,1), (1,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 3794899, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node13 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (3,2), (3,4)] : List StarPoint)⟩, 13261419, 2, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .reference 11 ⟨true, true, false, (5,-1)⟩, .starRestart⟩,
    ⟨{(2,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4), (3,5)}, .reference 12 ⟨true, true, false, (5,-1)⟩, .starRestart⟩
  ]⟩


private def node14 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (3,2), (4,3)] : List StarPoint)⟩, 227509603, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node15 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (0,2), (3,2), (4,3)] : List StarPoint)⟩, 39009961, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node16 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,3), (4,1), (5,0)] : List StarPoint)⟩, 225885524, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node17 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,1), (1,3), (4,1), (5,0)] : List StarPoint)⟩, 38814075, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node18 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (3,4)] : List StarPoint)⟩, 115959037, 2, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .reference 14 ⟨true, true, true, (4,4)⟩, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4)}, .reference 15 ⟨true, true, true, (4,4)⟩, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .reference 16 ⟨true, true, false, (5,-1)⟩, .starRestart⟩,
    ⟨{(2,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4), (3,5)}, .reference 17 ⟨true, true, false, (5,-1)⟩, .starRestart⟩
  ]⟩


private def node19 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,2), (2,0)}, ↑([(0,3), (3,0)] : List StarPoint)⟩, 2649373211, 1, 2⟩, (0,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node20 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1), (1,2), (2,0)}, ↑([(0,3), (2,2), (3,0)] : List StarPoint)⟩, 1146691866, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3), (2,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node21 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1), (1,2), (2,0)}, ↑([(0,3), (1,3), (3,0)] : List StarPoint)⟩, 4572944862, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node22 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1), (1,2), (2,0)}, ↑([(0,3), (1,3), (2,2), (3,0)] : List StarPoint)⟩, 1105048869, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,3), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,2), (2,3), (2,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node23 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1), (2,0)}, ↑([(0,3), (1,2), (3,0)] : List StarPoint)⟩, 185257025, 2, 2⟩, (1,2), .mixed, [
    ⟨∅, .reference 19 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,2)}, .reference 20 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 21 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .reference 22 ⟨false, false, false, (0,0)⟩, .starRestart⟩
  ]⟩


private def node24 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (0,3), (1,0), (1,1), (2,0)}, ↑([(1,2), (2,1), (3,0)] : List StarPoint)⟩, 25599064, 1, 2⟩, (1,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node25 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,0), (1,2), (2,3), (3,4)] : List StarPoint)⟩, 22231042, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node26 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (0,3), (1,0), (1,1), (2,0)}, ↑([(1,2), (1,3), (2,1), (3,0)] : List StarPoint)⟩, 67635197, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (1,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,3), (1,4), (1,2)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node27 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (0,3), (1,3), (1,4), (2,4)}, ↑([(0,0), (1,2), (2,3), (3,4)] : List StarPoint)⟩, 69058905, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node28 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,0), (0,2), (1,2), (2,3), (3,4)] : List StarPoint)⟩, 22070527, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node29 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3), (4,3)}, ↑([(1,0), (2,1), (3,2), (4,4), (5,3)] : List StarPoint)⟩, 22070527, 1, 2⟩, (4,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(5,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (3,4), (4,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node30 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (0,3), (1,3), (1,4), (2,4)}, ↑([(0,0), (1,1), (1,2), (2,3), (3,4)] : List StarPoint)⟩, 66582300, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,1), (1,2), (1,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node31 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3), (4,3)}, ↑([(1,0), (2,1), (3,2), (4,2), (4,4), (5,3)] : List StarPoint)⟩, 21958873, 1, 2⟩, (4,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(5,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (4,5)}, .generalStop false, .starRestart⟩,
    ⟨{(5,4), (3,4), (4,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node32 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1), (2,0)}, ↑([(0,3), (1,2), (2,1), (3,0)] : List StarPoint)⟩, 32986992, 2, 2⟩, (0,3), .mixed, [
    ⟨∅, .reference 24 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 26 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,3)}, .reference 25 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .reference 28 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(0,4)}, .reference 27 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .reference 30 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(-1,3), (0,4)}, .reference 29 ⟨true, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .reference 31 ⟨true, false, true, (1,3)⟩, .starRestart⟩
  ]⟩


private def node33 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 25536503, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node34 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,2), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 8232519, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node35 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 44629035, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node36 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (0,2), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 7682136, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node37 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,1), (2,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 8167054, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1), (1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node38 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (2,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 50413779, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node39 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,1), (1,2)}, ↑([(0,2)] : List StarPoint)⟩, 83203871, 1, 1⟩, (0,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(-1,2)}, .starRestart, .starRestart⟩,
    ⟨{(0,3)}, .starRestart, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .starRestart, .starRestart⟩
  ]⟩


private def node40 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,3), (2,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 44287958, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node41 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,2), (2,1), (2,2), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,1), (1,3), (2,3), (3,2), (4,1), (5,0)] : List StarPoint)⟩, 7640915, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node42 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 15219441, 2, 2⟩, (0,1), .mixed, [
    ⟨∅, .reference 33 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1)}, .reference 38 ⟨false, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(0,2)}, .reference 34 ⟨false, false, false, (0,0)⟩, .reference 39 ⟨true, true, true, (2,2)⟩⟩,
    ⟨{(-1,1), (0,2)}, .reference 37 ⟨false, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(0,0)}, .reference 35 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .reference 40 ⟨false, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .reference 36 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .reference 41 ⟨false, false, true, (1,3)⟩, .starRestart⟩
  ]⟩


private def node43 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,3), (3,2), (3,3)}, ↑([(0,1), (1,0), (4,3)] : List StarPoint)⟩, 1907408827, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node44 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,2), (3,3)}, ↑([(0,1), (1,0), (3,1), (4,3)] : List StarPoint)⟩, 799916330, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (2,1), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node45 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,2), (3,3)}, ↑([(0,1), (1,0), (4,2), (4,3)] : List StarPoint)⟩, 3333688122, 1, 2⟩, (4,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(5,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (4,3), (4,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node46 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,2), (3,3)}, ↑([(0,1), (1,0), (3,1), (4,2), (4,3)] : List StarPoint)⟩, 793977419, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (2,1), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node47 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 132801519, 2, 2⟩, (3,2), .mixed, [
    ⟨∅, .reference 43 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,2)}, .reference 45 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,1)}, .reference 44 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,2), (3,1)}, .reference 46 ⟨false, false, false, (0,0)⟩, .starRestart⟩
  ]⟩


private def node48 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (2,2), (3,2)}, ↑([(1,2)] : List StarPoint)⟩, 54455397, 1, 2⟩, (1,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(0,2)}, .starRestart, .starRestart⟩,
    ⟨{(1,3)}, .starRestart, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .starRestart, .starRestart⟩
  ]⟩


private def node49 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,1), (1,2)}, ↑([(0,2)] : List StarPoint)⟩, 83203871, 1, 0⟩, (0,2), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(-1,2)}, .starRestart, .starRestart⟩,
    ⟨{(0,3)}, .starRestart, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .starRestart, .starRestart⟩
  ]⟩


private def node50 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (2,2), (3,2)}, ↑([(1,2), (2,0)] : List StarPoint)⟩, 150357268, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node51 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3)}, ↑([(0,0), (2,1)] : List StarPoint)⟩, 321242931, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node52 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2), (2,3)}, ↑([(0,0), (0,2), (2,1)] : List StarPoint)⟩, 55002979, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node53 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (1,3), (2,3)}, ↑([(0,0), (0,3), (1,1)] : List StarPoint)⟩, 149172444, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node54 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (1,3), (2,3)}, ↑([(0,0), (0,3)] : List StarPoint)⟩, 966113222, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node55 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (1,1), (1,2), (2,1)}, ↑([(0,1), (2,0), (3,1)] : List StarPoint)⟩, 319009419, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node56 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (1,1), (1,2), (2,1)}, ↑([(0,1), (2,0), (2,2), (3,1)] : List StarPoint)⟩, 54733783, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node57 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (2,2)}, ↑([(1,2), (3,2)] : List StarPoint)⟩, 162485584, 2, 1⟩, (3,2), .mixed, [
    ⟨∅, .reference 48 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,2)}, .reference 54 ⟨true, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(3,3)}, .reference 51 ⟨false, true, true, (3,3)⟩, .starRestart⟩,
    ⟨{(4,2), (3,3)}, .reference 55 ⟨false, false, true, (-1,3)⟩, .starRestart⟩,
    ⟨{(3,1)}, .reference 50 ⟨true, true, true, (3,3)⟩, .reference 49 ⟨true, false, false, (-1,-1)⟩⟩,
    ⟨{(4,2), (3,1)}, .reference 53 ⟨true, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(3,3), (3,1)}, .reference 52 ⟨false, true, true, (3,3)⟩, .starRestart⟩,
    ⟨{(4,2), (3,3), (3,1)}, .reference 56 ⟨false, false, true, (-1,3)⟩, .starRestart⟩
  ]⟩


private def node58 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (2,2)}, ↑([(0,0), (2,1), (3,2)] : List StarPoint)⟩, 90155926, 3, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 10 ⟨true, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .reference 18 ⟨true, true, true, (3,3)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 13 ⟨true, true, true, (3,3)⟩, .reference 57 ⟨false, true, true, (2,2)⟩⟩,
    ⟨{(0,-1)}, .reference 23 ⟨true, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .reference 32 ⟨true, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 47 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 42 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node59 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,1), (1,2)}, ↑([(1,0)] : List StarPoint)⟩, 54455397, 1, 1⟩, (1,0), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,0)}, .starRestart, .starRestart⟩,
    ⟨{(1,-1)}, .starRestart, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .starRestart, .starRestart⟩
  ]⟩


private def node60 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (3,2), (3,4)] : List StarPoint)⟩, 25536503, 1, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4), (3,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node61 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (3,4)] : List StarPoint)⟩, 259881239, 1, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (2,4), (3,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node62 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 18503088, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node63 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 187727614, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node64 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,1)}, ↑([(0,3), (1,2), (2,0)] : List StarPoint)⟩, 135210739, 2, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .reference 59 ⟨true, false, true, (0,2)⟩⟩,
    ⟨{(3,0), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .reference 61 ⟨false, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .reference 63 ⟨true, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(2,1), (2,-1)}, .reference 60 ⟨false, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(3,0), (2,1), (2,-1)}, .reference 62 ⟨true, false, true, (1,3)⟩, .starRestart⟩
  ]⟩


private def node65 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)}, ↑([(0,3), (1,0), (2,1), (3,2)] : List StarPoint)⟩, 25536503, 1, 2⟩, (0,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node66 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,4), (2,3), (3,0), (3,2)] : List StarPoint)⟩, 18503088, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node67 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}, ↑([(0,1), (1,2), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 18503088, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0), (3,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node68 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,4), (2,3), (3,0)] : List StarPoint)⟩, 187727614, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node69 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}, ↑([(0,1), (1,2), (3,0), (3,4)] : List StarPoint)⟩, 187727614, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0), (3,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node70 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (1,4), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 13479127, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node71 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (1,0), (1,4), (3,2), (4,3)] : List StarPoint)⟩, 136407344, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node72 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (2,2)}, ↑([(0,0), (0,3), (2,1), (3,2)] : List StarPoint)⟩, 78578873, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 2 ⟨true, false, true, (-1,3)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 65 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 68 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 66 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 69 ⟨false, true, true, (3,3)⟩, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .reference 67 ⟨false, true, true, (3,3)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 71 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 70 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node73 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,3), (3,2)] : List StarPoint)⟩, 25536503, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node74 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,3), (3,0), (3,2)] : List StarPoint)⟩, 18503088, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node75 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}, ↑([(0,1), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 187727614, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (2,0), (3,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node76 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,3), (3,0)] : List StarPoint)⟩, 187727614, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node77 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,3), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 13479127, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node78 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,3), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 136407344, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node79 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2)}, ↑([(1,0), (1,4), (2,3), (3,1)] : List StarPoint)⟩, 78578873, 2, 2⟩, (3,1), .mixed, [
    ⟨∅, .reference 3 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(4,1)}, .reference 75 ⟨false, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(3,2)}, .reference 73 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨true, false, true, (-1,3)⟩⟩,
    ⟨{(4,1), (3,2)}, .reference 67 ⟨false, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(3,0)}, .reference 76 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .reference 78 ⟨true, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .reference 74 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .reference 77 ⟨true, false, true, (0,4)⟩, .starRestart⟩
  ]⟩


private def node80 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,0), (1,4), (2,3), (3,2)] : List StarPoint)⟩, 18503088, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node81 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,0), (1,4), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 13479127, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node82 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 13479127, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node83 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,0), (1,4), (2,3), (4,1)] : List StarPoint)⟩, 136407344, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node84 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (3,2), (4,1)] : List StarPoint)⟩, 136407344, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node85 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (1,4), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 9863182, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node86 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (1,4), (3,2), (4,1)] : List StarPoint)⟩, 99603516, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node87 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2)}, ↑([(0,1), (1,0), (1,4), (2,3), (3,1)] : List StarPoint)⟩, 54568615, 2, 2⟩, (3,1), .mixed, [
    ⟨∅, .reference 4 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(4,1)}, .reference 83 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,2)}, .reference 80 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨true, false, true, (-1,3)⟩⟩,
    ⟨{(4,1), (3,2)}, .reference 81 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,0)}, .reference 84 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .reference 86 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .reference 82 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .reference 85 ⟨true, false, false, (0,0)⟩, .starRestart⟩
  ]⟩


private def node88 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1)}, ↑([(0,0), (0,3), (1,2), (2,0)] : List StarPoint)⟩, 16055601, 3, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 64 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,0)}, .reference 72 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 79 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 87 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node89 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)}, ↑([(1,1)] : List StarPoint)⟩, 7999971, 1, 1⟩, (1,1), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,1)}, .starRestart, .starRestart⟩
  ]⟩


private def node90 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)}, ↑([(0,3), (1,1), (1,4)] : List StarPoint)⟩, 18689353, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node91 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,2), (0,5), (1,4)] : List StarPoint)⟩, 6758026, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node92 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)}, ↑([(0,3), (1,1), (1,4), (2,0)] : List StarPoint)⟩, 18539172, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node93 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,5), (1,4)] : List StarPoint)⟩, 227509603, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node94 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (1,0), (1,3), (1,5), (2,4)] : List StarPoint)⟩, 6724009, 1, 2⟩, (1,5), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5), (1,6)}, .generalStop false, .starRestart⟩
  ]⟩


private def node95 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,3), (1,1), (1,2), (1,3)}, ↑([(0,2), (0,4)] : List StarPoint)⟩, 97330362, 1, 1⟩, (0,4), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (-1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,4), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (-1,4), (0,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node96 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)}, ↑([(0,3), (1,4), (2,0)] : List StarPoint)⟩, 699814011, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,1), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node97 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)}, ↑([(1,1), (2,0)] : List StarPoint)⟩, 204387808, 1, 1⟩, (1,1), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node98 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (1,0), (1,5), (2,4)] : List StarPoint)⟩, 225885524, 1, 2⟩, (1,5), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5), (1,6)}, .generalStop false, .starRestart⟩
  ]⟩


private def node99 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,3)}, ↑([(2,2), (2,4), (3,3)] : List StarPoint)⟩, 97522136, 1, 1⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .generalStop false, .starRestart⟩
  ]⟩


private def node100 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,4)] : List StarPoint)⟩, 61539235, 2, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .reference 96 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,1)}, .reference 90 ⟨false, false, false, (0,0)⟩, .reference 89 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(2,0), (1,1)}, .reference 92 ⟨false, false, false, (0,0)⟩, .reference 97 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(1,-1)}, .reference 93 ⟨false, true, false, (1,1)⟩, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .reference 98 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,1), (1,-1)}, .reference 91 ⟨false, true, false, (1,1)⟩, .reference 95 ⟨false, true, true, (1,3)⟩⟩,
    ⟨{(2,0), (1,1), (1,-1)}, .reference 94 ⟨false, false, true, (0,4)⟩, .reference 99 ⟨false, false, true, (1,3)⟩⟩
  ]⟩


private def node101 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (3,1), (3,2), (4,2)}, ↑([(2,0), (4,1), (5,2)] : List StarPoint)⟩, 33492629, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node102 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0)}, ↑([(1,1)] : List StarPoint)⟩, 83203871, 1, 1⟩, (1,1), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,1)}, .starRestart, .starRestart⟩,
    ⟨{(1,2)}, .starRestart, .starRestart⟩,
    ⟨{(2,1), (1,2)}, .starRestart, .starRestart⟩
  ]⟩


private def node103 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (1,1), (3,2), (4,3)] : List StarPoint)⟩, 33231657, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node104 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,0), (0,2), (1,4), (2,5)] : List StarPoint)⟩, 33231657, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node105 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,0), (1,4), (2,5)] : List StarPoint)⟩, 227509603, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node106 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,0), (3,2), (4,3)] : List StarPoint)⟩, 699814011, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node107 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,3), (2,2), (4,1), (5,0)] : List StarPoint)⟩, 33050170, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node108 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,2), (1,3), (4,1), (5,0)] : List StarPoint)⟩, 225885524, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node109 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,0)}, ↑([(1,1), (2,0)] : List StarPoint)⟩, 407394561, 1, 1⟩, (1,1), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node110 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,2)}, ↑([(1,1), (1,3)] : List StarPoint)⟩, 407394561, 1, 1⟩, (1,1), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node111 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,2)}, ↑([(1,1), (1,3), (2,2)] : List StarPoint)⟩, 407030790, 1, 1⟩, (1,1), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node112 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4)}, ↑([(1,0), (2,1), (3,4)] : List StarPoint)⟩, 94136265, 2, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .reference 106 ⟨true, true, true, (4,4)⟩, .starRestart⟩,
    ⟨{(3,5)}, .reference 105 ⟨false, true, true, (3,5)⟩, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .reference 108 ⟨true, true, false, (5,-1)⟩, .starRestart⟩,
    ⟨{(3,3)}, .reference 101 ⟨true, true, true, (5,3)⟩, .reference 102 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(4,4), (3,3)}, .reference 103 ⟨true, true, true, (4,4)⟩, .reference 109 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(3,5), (3,3)}, .reference 104 ⟨false, true, true, (3,5)⟩, .reference 110 ⟨false, false, false, (-2,-2)⟩⟩,
    ⟨{(4,4), (3,5), (3,3)}, .reference 107 ⟨true, true, false, (5,-1)⟩, .reference 111 ⟨false, false, false, (-2,-2)⟩⟩
  ]⟩


private def node113 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,0), (1,2)}, ↑([(1,1)] : List StarPoint)⟩, 7999971, 1, 2⟩, (1,1), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,1)}, .starRestart, .starRestart⟩
  ]⟩


private def node114 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (1,1), (1,2)}, ↑([(0,0), (0,2)] : List StarPoint)⟩, 97330362, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node115 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,0), (2,1)}, ↑([(0,2), (1,1)] : List StarPoint)⟩, 204387808, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .blackStarStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node116 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,2)}, ↑([(1,1), (1,3), (2,2)] : List StarPoint)⟩, 97522136, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node117 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,2)}, ↑([(1,0)] : List StarPoint)⟩, 180712745, 2, 1⟩, (1,0), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,0)}, .starRestart, .starRestart⟩,
    ⟨{(1,1)}, .reference 113 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,0), (1,1)}, .reference 115 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,-1)}, .starRestart, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .starRestart, .starRestart⟩,
    ⟨{(1,1), (1,-1)}, .reference 114 ⟨false, true, false, (1,1)⟩, .starRestart⟩,
    ⟨{(2,0), (1,1), (1,-1)}, .reference 116 ⟨false, false, true, (0,2)⟩, .starRestart⟩
  ]⟩


private def node118 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2)}, ↑([(0,5), (1,0)] : List StarPoint)⟩, 2649373211, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node119 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (3,0), (3,1), (4,0), (4,1)}, ↑([(0,1), (4,2), (5,0)] : List StarPoint)⟩, 1660421712, 1, 2⟩, (4,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(5,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (3,2), (4,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node120 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (0,3), (0,4), (1,1), (1,2)}, ↑([(0,0), (0,5), (1,0)] : List StarPoint)⟩, 4572944862, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node121 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (3,0), (3,1), (4,0), (4,1)}, ↑([(0,1), (4,2), (5,0), (5,1)] : List StarPoint)⟩, 1648431574, 1, 2⟩, (4,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(5,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(5,2), (3,2), (4,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node122 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2)}, ↑([(0,1), (0,5), (1,0)] : List StarPoint)⟩, 239091367, 2, 2⟩, (0,1), .mixed, [
    ⟨∅, .reference 118 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1)}, .reference 119 ⟨true, true, true, (5,1)⟩, .starRestart⟩,
    ⟨{(0,0)}, .reference 120 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .reference 121 ⟨true, true, true, (5,1)⟩, .starRestart⟩
  ]⟩


private def node123 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (3,0), (3,1), (4,0)}, ↑([(1,2), (2,0), (4,1), (5,0)] : List StarPoint)⟩, 13941989, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node124 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,2), (0,5), (1,4), (2,1)] : List StarPoint)⟩, 4839409, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node125 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (1,1), (2,1), (3,0), (3,1), (4,0)}, ↑([(1,2), (4,1), (5,0)] : List StarPoint)⟩, 259881239, 1, 2⟩, (1,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (0,2), (1,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node126 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,0), (0,3), (1,1), (3,2), (4,1)] : List StarPoint)⟩, 13829905, 1, 2⟩, (1,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node127 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,5), (1,4), (2,1)] : List StarPoint)⟩, 162584002, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node128 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,3), (2,4)}, ↑([(0,1), (1,4), (2,0), (2,2), (2,5), (3,1)] : List StarPoint)⟩, 4814537, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node129 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,0), (0,3), (3,2), (4,1)] : List StarPoint)⟩, 509674693, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node130 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,3), (2,4)}, ↑([(0,1), (1,4), (2,0), (2,5), (3,1)] : List StarPoint)⟩, 161397727, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node131 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4)}, ↑([(1,0), (1,4), (2,1), (3,4)] : List StarPoint)⟩, 41861562, 2, 2⟩, (1,4), .mixed, [
    ⟨∅, .reference 125 ⟨true, true, false, (5,-1)⟩, .starRestart⟩,
    ⟨{(0,4)}, .reference 129 ⟨true, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(1,5)}, .reference 127 ⟨false, false, true, (-1,5)⟩, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .reference 130 ⟨false, true, true, (3,5)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 123 ⟨true, true, false, (5,-1)⟩, .reference 89 ⟨false, true, true, (2,4)⟩⟩,
    ⟨{(0,4), (1,3)}, .reference 126 ⟨true, true, false, (4,0)⟩, .reference 97 ⟨false, true, true, (2,4)⟩⟩,
    ⟨{(1,5), (1,3)}, .reference 124 ⟨false, false, true, (-1,5)⟩, .reference 95 ⟨false, false, false, (-1,-1)⟩⟩,
    ⟨{(0,4), (1,5), (1,3)}, .reference 128 ⟨false, true, true, (3,5)⟩, .reference 99 ⟨false, true, false, (3,-1)⟩⟩
  ]⟩


private def node132 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,2), (0,5), (1,0), (1,4)] : List StarPoint)⟩, 13941989, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node133 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,5), (1,0), (1,4)] : List StarPoint)⟩, 259881239, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node134 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,2), (0,5), (1,0), (1,4)] : List StarPoint)⟩, 13492097, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node135 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (0,5), (1,0), (1,3), (2,4)] : List StarPoint)⟩, 13829905, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node136 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,5), (1,0), (1,4)] : List StarPoint)⟩, 451492924, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node137 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (0,5), (1,0), (1,3), (1,5), (2,4)] : List StarPoint)⟩, 13420009, 1, 2⟩, (1,5), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5), (1,6)}, .generalStop false, .starRestart⟩
  ]⟩


private def node138 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (0,5), (1,0), (2,4)] : List StarPoint)⟩, 509674693, 1, 2⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5), (2,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node139 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,4)}, ↑([(0,1), (0,5), (1,0), (1,5), (2,4)] : List StarPoint)⟩, 448061810, 1, 2⟩, (1,5), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(0,5), (1,6)}, .generalStop false, .starRestart⟩,
    ⟨{(2,5), (0,5), (1,6)}, .generalStop false, .starRestart⟩
  ]⟩


private def node140 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2)}, ↑([(0,1), (0,5), (1,0), (1,4)] : List StarPoint)⟩, 86898271, 2, 2⟩, (1,4), .mixed, [
    ⟨∅, .reference 133 ⟨false, true, true, (1,5)⟩, .starRestart⟩,
    ⟨{(2,4)}, .reference 138 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,5)}, .reference 136 ⟨false, true, true, (1,5)⟩, .starRestart⟩,
    ⟨{(2,4), (1,5)}, .reference 139 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 132 ⟨false, true, true, (1,5)⟩, .reference 89 ⟨false, false, true, (0,4)⟩⟩,
    ⟨{(2,4), (1,3)}, .reference 135 ⟨false, false, false, (0,0)⟩, .reference 97 ⟨false, false, true, (0,4)⟩⟩,
    ⟨{(1,5), (1,3)}, .reference 134 ⟨false, true, true, (1,5)⟩, .reference 95 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(2,4), (1,5), (1,3)}, .reference 137 ⟨false, false, false, (0,0)⟩, .reference 99 ⟨false, false, false, (1,-1)⟩⟩
  ]⟩


private def node141 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,2), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 24698734, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node142 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(1,0), (1,4), (2,5)] : List StarPoint)⟩, 259881239, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node143 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,1), (1,3), (2,2), (4,1), (5,0)] : List StarPoint)⟩, 24505037, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node144 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,0), (0,2), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 24505037, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node145 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,0), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 451492924, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node146 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,1), (1,3), (4,1), (5,0)] : List StarPoint)⟩, 509674693, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node147 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,1), (0,2), (1,3), (2,2), (4,1), (5,0)] : List StarPoint)⟩, 24370336, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node148 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,1), (0,2), (1,3), (4,1), (5,0)] : List StarPoint)⟩, 448061810, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node149 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 103631555, 2, 2⟩, (0,1), .mixed, [
    ⟨∅, .reference 142 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1)}, .reference 146 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,2)}, .reference 141 ⟨false, false, false, (0,0)⟩, .reference 102 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(-1,1), (0,2)}, .reference 143 ⟨true, false, true, (0,2)⟩, .reference 109 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(0,0)}, .reference 145 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .reference 148 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .reference 144 ⟨false, false, false, (0,0)⟩, .reference 110 ⟨false, true, true, (1,3)⟩⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .reference 147 ⟨true, false, true, (0,2)⟩, .reference 111 ⟨false, true, true, (1,3)⟩⟩
  ]⟩


private def node150 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,2), (0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 10402299, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node151 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 187727614, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (0,0), (1,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node152 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,2), (0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 9868627, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node153 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,2), (2,5), (3,1)] : List StarPoint)⟩, 10318641, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node154 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 329884359, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node155 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,1), (3,2), (4,2)}, ↑([(0,1), (0,2), (1,0), (1,3), (2,2), (4,1), (5,2)] : List StarPoint)⟩, 9815358, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node156 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,5), (3,1)] : List StarPoint)⟩, 372871779, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node157 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (3,1), (3,2), (4,2)}, ↑([(0,1), (0,2), (1,0), (1,3), (4,1), (5,2)] : List StarPoint)⟩, 327350179, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node158 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 62176990, 2, 2⟩, (0,1), .mixed, [
    ⟨∅, .reference 151 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1)}, .reference 156 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(0,2)}, .reference 150 ⟨false, false, false, (0,0)⟩, .reference 89 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(-1,1), (0,2)}, .reference 153 ⟨false, true, false, (2,0)⟩, .reference 97 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(0,0)}, .reference 154 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .reference 157 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .reference 152 ⟨false, false, false, (0,0)⟩, .reference 95 ⟨false, false, true, (0,4)⟩⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .reference 155 ⟨true, false, true, (0,2)⟩, .reference 99 ⟨false, true, true, (2,4)⟩⟩
  ]⟩


private def node159 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,4)] : List StarPoint)⟩, 162736483, 3, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 10 ⟨false, true, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 100 ⟨false, false, false, (0,0)⟩, .reference 117 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 112 ⟨false, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 131 ⟨false, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 122 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .reference 140 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 149 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 158 ⟨false, true, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node160 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(1,0), (1,4), (2,3), (3,0)] : List StarPoint)⟩, 25536503, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1), (3,-1)}, .generalStop false, .starRestart⟩
  ]⟩


private def node161 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4)}, ↑([(1,0), (2,1), (3,4)] : List StarPoint)⟩, 259881239, 1, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5), (3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5), (3,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node162 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 18503088, 1, 2⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node163 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 187727614, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node164 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,4)] : List StarPoint)⟩, 135210739, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .reference 59 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 161 ⟨false, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 160 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 163 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 162 ⟨false, true, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node165 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 25536503, 1, 2⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node166 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (3,2), (4,1)] : List StarPoint)⟩, 18503088, 1, 2⟩, (0,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .generalStop false, .starRestart⟩
  ]⟩


private def node167 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,3)] : List StarPoint)⟩, 18503088, 1, 2⟩, (2,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4), (2,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node168 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(0,1), (1,4), (2,3), (3,0)] : List StarPoint)⟩, 187727614, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node169 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (2,3)] : List StarPoint)⟩, 187727614, 1, 2⟩, (2,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4), (2,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node170 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,1), (2,5), (3,2)] : List StarPoint)⟩, 13479127, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node171 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,5), (3,2)] : List StarPoint)⟩, 136407344, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node172 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,4), (2,1)] : List StarPoint)⟩, 78578873, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 2 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 165 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 168 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 166 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 169 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .reference 167 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 171 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 170 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node173 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(1,0), (1,4), (1,4), (2,1), (3,4)] : List StarPoint)⟩, 148962883, 1, 2⟩, (3,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,5), (3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,4), (3,5), (3,3)}, .generalStop false, .starRestart⟩
  ]⟩


private def node174 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,1), (2,1), (2,5)] : List StarPoint)⟩, 107934631, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node175 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,0), (1,4)] : List StarPoint)⟩, 257037704, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .reference 59 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 160 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 173 ⟨false, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 162 ⟨false, true, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 174 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node176 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 148962883, 1, 2⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node177 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(0,1), (1,0), (1,0), (1,4), (2,3), (3,0)] : List StarPoint)⟩, 107934631, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node178 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (1,4), (2,3)] : List StarPoint)⟩, 107934631, 1, 2⟩, (2,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,3), (2,4), (2,2)}, .generalStop false, .starRestart⟩
  ]⟩


private def node179 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,1), (2,1), (2,5), (3,2)] : List StarPoint)⟩, 78628182, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .starRestart⟩
  ]⟩


private def node180 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,0), (1,4), (2,1)] : List StarPoint)⟩, 151219735, 2, 2⟩, (0,0), .mixed, [
    ⟨∅, .reference 165 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 176 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨false, false, false, (0,0)⟩⟩,
    ⟨{(-1,0)}, .reference 166 ⟨true, false, true, (0,2)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .reference 177 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(0,-1)}, .reference 167 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .reference 178 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .reference 170 ⟨false, false, false, (1,1)⟩, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .reference 179 ⟨false, false, false, (1,1)⟩, .starRestart⟩
  ]⟩


private def node181 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,2), (1,3)}, ↑([(0,0), (0,3), (1,1), (1,4)] : List StarPoint)⟩, 38680291, 3, 2⟩, (1,1), .mixed, [
    ⟨∅, .reference 164 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,1)}, .reference 172 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 175 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,1), (1,0)}, .reference 180 ⟨false, false, false, (0,0)⟩, .starRestart⟩
  ]⟩


private def node182 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3)}, ↑([(1,0), (1,4), (2,1), (3,2), (3,4)] : List StarPoint)⟩, 1467040, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node183 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3)}, ↑([(1,0), (1,4), (2,1), (3,2)] : List StarPoint)⟩, 14917790, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node184 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,1), (0,3), (1,0), (1,4), (2,1), (2,5)] : List StarPoint)⟩, 1064487, 1, 2⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node185 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (1,1)}, ↑([(1,0)] : List StarPoint)⟩, 54455397, 1, 1⟩, (1,0), .signed, [
    ⟨∅, .starRestart, .starRestart⟩,
    ⟨{(2,0)}, .starRestart, .starRestart⟩,
    ⟨{(1,-1)}, .starRestart, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .starRestart, .starRestart⟩
  ]⟩


private def node186 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,3)] : List StarPoint)⟩, 10792701, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node187 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,0), (2,1), (2,2), (3,1)}, ↑([(1,2), (3,2)] : List StarPoint)⟩, 212249283, 1, 1⟩, (1,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (1,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,3), (1,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,2), (1,3), (1,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node188 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,3)}, ↑([(0,1), (1,0), (2,1)] : List StarPoint)⟩, 151946658, 1, 1⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node189 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (2,4), (3,2)] : List StarPoint)⟩, 9721901, 2, 2⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .reference 185 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(1,4)}, .reference 183 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4)}, .reference 182 ⟨false, false, false, (0,0)⟩, .reference 187 ⟨false, false, false, (0,-2)⟩⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .reference 186 ⟨false, false, true, (-1,5)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .reference 184 ⟨false, true, true, (3,5)⟩, .reference 188 ⟨false, true, true, (3,5)⟩⟩
  ]⟩


private def node190 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3)}, ↑([(1,0), (1,4), (2,1), (3,4)] : List StarPoint)⟩, 14917790, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node191 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,0), (0,1), (0,2), (1,2), (1,3)}, ↑([(0,3), (1,0), (1,4)] : List StarPoint)⟩, 151946658, 1, 2⟩, (1,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,0), (1,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,1), (1,-1)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,0), (1,1), (1,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node192 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (1,3), (2,3), (2,4)}, ↑([(0,1), (1,0), (1,4), (2,1), (2,5)] : List StarPoint)⟩, 10792701, 1, 2⟩, (2,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (2,0)}, .generalStop false, .starRestart⟩,
    ⟨{(2,2), (2,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,1), (2,2), (2,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node193 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2)}, ↑([(0,1), (0,5), (1,0), (1,4)] : List StarPoint)⟩, 109578695, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node194 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (2,4)] : List StarPoint)⟩, 101152742, 2, 2⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .reference 185 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(1,4)}, .reference 191 ⟨false, true, true, (2,4)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4)}, .reference 190 ⟨false, false, false, (0,0)⟩, .reference 187 ⟨false, false, false, (0,-2)⟩⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .reference 193 ⟨false, true, false, (2,0)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .reference 192 ⟨false, true, true, (3,5)⟩, .reference 188 ⟨false, true, true, (3,5)⟩⟩
  ]⟩


private def node195 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,3), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 1064487, 1, 2⟩, (0,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node196 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,0), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (1,2), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 10792701, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (3,-1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,0), (3,1), (3,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node197 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,3), (3,2)] : List StarPoint)⟩, 776373, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node198 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,3), (3,2)] : List StarPoint)⟩, 7852367, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node199 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (1,2), (2,0), (2,3), (3,4)] : List StarPoint)⟩, 6771407, 2, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .reference 196 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .reference 185 ⟨false, true, false, (2,0)⟩⟩,
    ⟨{(3,0), (1,0)}, .reference 195 ⟨true, false, false, (0,0)⟩, .reference 187 ⟨false, true, true, (4,2)⟩⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .reference 198 ⟨false, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .reference 197 ⟨false, true, false, (3,1)⟩, .reference 188 ⟨false, false, false, (-1,1)⟩⟩
  ]⟩


private def node200 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,3), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 10792701, 1, 2⟩, (0,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (0,4)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,3), (0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3), (-1,3), (0,4)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node201 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,0), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 109578695, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (3,-1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,0), (3,1), (3,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node202 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (3,2)] : List StarPoint)⟩, 7852367, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node203 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (3,2)] : List StarPoint)⟩, 79512599, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node204 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (2,0), (2,3), (3,4)] : List StarPoint)⟩, 70007795, 2, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .reference 201 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .reference 185 ⟨false, true, false, (2,0)⟩⟩,
    ⟨{(3,0), (1,0)}, .reference 200 ⟨true, false, false, (0,0)⟩, .reference 187 ⟨false, true, true, (4,2)⟩⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .reference 203 ⟨false, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .reference 202 ⟨false, true, false, (3,1)⟩, .reference 188 ⟨false, false, false, (-1,1)⟩⟩
  ]⟩


private def node205 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3)}, ↑([(1,0), (1,4), (2,1), (3,2), (3,4), (3,4)] : List StarPoint)⟩, 8557704, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node206 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,1), (2,3)] : List StarPoint)⟩, 6209476, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node207 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (2,4), (3,2), (3,4)] : List StarPoint)⟩, 18461170, 2, 2⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .reference 185 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(1,4)}, .reference 182 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4)}, .reference 205 ⟨false, false, false, (0,0)⟩, .reference 187 ⟨false, false, false, (0,-2)⟩⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .reference 184 ⟨false, true, true, (3,5)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .reference 206 ⟨false, false, true, (-1,5)⟩, .reference 188 ⟨false, true, true, (3,5)⟩⟩
  ]⟩


private def node208 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3)}, ↑([(1,0), (1,4), (2,1), (3,4), (3,4)] : List StarPoint)⟩, 87020402, 1, 2⟩, (1,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(0,4)}, .generalStop false, .starRestart⟩,
    ⟨{(1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,4), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,5), (1,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,4), (1,5), (1,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node209 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,1)] : List StarPoint)⟩, 62957386, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node210 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(1,0), (2,1), (2,4), (3,4)] : List StarPoint)⟩, 189064984, 2, 2⟩, (2,4), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .reference 185 ⟨false, false, true, (-2,4)⟩⟩,
    ⟨{(1,4)}, .reference 190 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4)}, .reference 208 ⟨false, false, false, (0,0)⟩, .reference 187 ⟨false, false, false, (0,-2)⟩⟩,
    ⟨{(2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .generalStop false, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .reference 192 ⟨false, true, true, (3,5)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .reference 209 ⟨false, false, true, (-1,5)⟩, .reference 188 ⟨false, true, true, (3,5)⟩⟩
  ]⟩


private def node211 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,0), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (1,0), (1,0), (1,2), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 6209476, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (3,-1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,0), (3,1), (3,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node212 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,1), (2,3), (3,2)] : List StarPoint)⟩, 4528805, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node213 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,2), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 13228953, 2, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .reference 195 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .reference 197 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .reference 185 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .reference 211 ⟨true, false, false, (0,0)⟩, .reference 187 ⟨true, true, true, (4,2)⟩⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .reference 212 ⟨true, true, false, (3,1)⟩, .reference 188 ⟨true, false, false, (-1,1)⟩⟩
  ]⟩


private def node214 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,0), (2,1), (2,2), (3,2), (3,3)}, ↑([(0,1), (1,0), (1,0), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 62957386, 1, 2⟩, (3,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(4,0), (3,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,1), (3,-1)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,0), (3,1), (3,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node215 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,3), (0,4), (1,1), (1,2), (1,3), (2,2)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,1), (3,2)] : List StarPoint)⟩, 45805429, 1, 2⟩, (0,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,1), (0,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,2), (0,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,1), (0,2), (0,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node216 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,2), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 134926031, 2, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .reference 200 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .reference 202 ⟨true, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .reference 185 ⟨false, true, false, (1,-1)⟩⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .reference 214 ⟨true, false, false, (0,0)⟩, .reference 187 ⟨true, true, true, (4,2)⟩⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .reference 215 ⟨true, true, false, (3,1)⟩, .reference 188 ⟨true, false, false, (-1,1)⟩⟩
  ]⟩


private def node217 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,0), (1,1)}, ↑([(0,3), (1,2)] : List StarPoint)⟩, 328526984, 2, 1⟩, (1,2), .mixed, [
    ⟨∅, .reference 6 ⟨false, true, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(2,2)}, .reference 7 ⟨false, false, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(1,3)}, .reference 8 ⟨false, true, false, (1,-1)⟩, .starRestart⟩,
    ⟨{(2,2), (1,3)}, .reference 9 ⟨false, false, false, (1,-1)⟩, .starRestart⟩
  ]⟩


private def node218 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3)}, ↑([(1,0), (2,1), (2,4), (3,3)] : List StarPoint)⟩, 77748292, 3, 2⟩, (3,3), .mixed, [
    ⟨∅, .reference 194 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,3)}, .reference 204 ⟨false, true, true, (4,4)⟩, .starRestart⟩,
    ⟨{(3,4)}, .reference 210 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,3), (3,4)}, .reference 216 ⟨true, true, true, (4,4)⟩, .starRestart⟩,
    ⟨{(3,2)}, .reference 189 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨true, true, true, (3,3)⟩⟩,
    ⟨{(4,3), (3,2)}, .reference 199 ⟨false, true, true, (4,4)⟩, .reference 217 ⟨true, true, false, (3,-1)⟩⟩,
    ⟨{(3,4), (3,2)}, .reference 207 ⟨false, false, false, (0,0)⟩, .reference 57 ⟨true, false, false, (-1,-1)⟩⟩,
    ⟨{(4,3), (3,4), (3,2)}, .reference 213 ⟨true, true, true, (4,4)⟩, .starRestart⟩
  ]⟩


private def node219 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(1,0), (1,4), (2,3), (3,1)] : List StarPoint)⟩, 7159492, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node220 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(1,0), (2,1), (3,3)] : List StarPoint)⟩, 73959243, 1, 2⟩, (3,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (3,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,3), (3,4), (3,2)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node221 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,2)] : List StarPoint)⟩, 5051402, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,2), (2,3), (2,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node222 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,0), (2,1), (3,0), (3,1), (4,0)}, ↑([(0,1), (2,2), (4,1), (5,0)] : List StarPoint)⟩, 51903968, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (1,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(1,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (1,2), (2,3)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node223 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(1,0), (1,4), (2,3), (3,0), (3,1)] : List StarPoint)⟩, 13684500, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node224 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(1,0), (2,1), (3,3), (3,4)] : List StarPoint)⟩, 139141868, 1, 2⟩, (3,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,4), (3,2)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,3), (3,4), (3,2)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node225 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (0,3), (0,4), (1,1), (1,2), (1,3)}, ↑([(0,1), (0,5), (1,0), (1,4), (2,1), (2,2)] : List StarPoint)⟩, 9930877, 1, 2⟩, (2,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (2,1)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (2,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,2), (2,3), (2,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node226 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (0,2), (1,0), (1,4), (2,5)] : List StarPoint)⟩, 100681683, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node227 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3)}, ↑([(1,0), (2,1), (2,4), (3,3)] : List StarPoint)⟩, 62386710, 2, 2⟩, (2,4), .mixed, [
    ⟨∅, .reference 220 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,4)}, .reference 224 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,4)}, .reference 219 ⟨false, false, true, (0,4)⟩, .reference 59 ⟨false, true, true, (2,4)⟩⟩,
    ⟨{(3,4), (1,4)}, .reference 223 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(2,5)}, .reference 222 ⟨true, true, false, (5,-1)⟩, .starRestart⟩,
    ⟨{(3,4), (2,5)}, .reference 226 ⟨false, true, true, (3,5)⟩, .starRestart⟩,
    ⟨{(1,4), (2,5)}, .reference 221 ⟨false, false, true, (-1,5)⟩, .starRestart⟩,
    ⟨{(3,4), (1,4), (2,5)}, .reference 225 ⟨false, false, true, (-1,5)⟩, .starRestart⟩
  ]⟩


private def node228 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,1), (1,0), (1,3), (3,2), (4,1)] : List StarPoint)⟩, 5051402, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node229 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(0,1), (1,4), (2,3), (3,1)] : List StarPoint)⟩, 51903968, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node230 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (4,2)}, ↑([(0,1), (1,2), (2,0), (2,3), (4,1), (5,2)] : List StarPoint)⟩, 3598298, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node231 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (4,2)}, ↑([(0,1), (1,2), (3,0), (3,3), (5,2)] : List StarPoint)⟩, 36804500, 1, 2⟩, (3,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (2,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (3,4)}, .generalStop false, .starRestart⟩,
    ⟨{(4,3), (2,3), (3,4)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node232 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,2), (1,1), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,3), (1,0), (1,3), (3,2), (4,1)] : List StarPoint)⟩, 9930877, 1, 2⟩, (1,3), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(2,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .generalStop false, .generalStop false⟩,
    ⟨{(1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .generalStop false, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node233 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,0), (2,1), (2,2)}, ↑([(0,1), (1,4), (2,3), (3,0), (3,1)] : List StarPoint)⟩, 100681683, 1, 2⟩, (3,1), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(4,1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,2)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(4,1), (3,2), (3,0)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node234 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (0,2), (1,0), (1,4), (2,1), (2,5), (3,2)] : List StarPoint)⟩, 7243805, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node235 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (2,4)}, ↑([(0,1), (0,2), (1,0), (1,4), (2,5), (3,2)] : List StarPoint)⟩, 73261566, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node236 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2)}, ↑([(0,1), (1,4), (2,0), (2,3), (3,1)] : List StarPoint)⟩, 41872800, 2, 2⟩, (2,0), .mixed, [
    ⟨∅, .reference 229 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(3,0)}, .reference 233 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,0)}, .reference 228 ⟨true, false, false, (0,0)⟩, .reference 59 ⟨false, true, false, (2,0)⟩⟩,
    ⟨{(3,0), (1,0)}, .reference 232 ⟨true, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,-1)}, .reference 231 ⟨true, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .reference 235 ⟨false, true, false, (3,1)⟩, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .reference 230 ⟨true, false, true, (1,3)⟩, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .reference 234 ⟨false, true, false, (3,1)⟩, .starRestart⟩
  ]⟩


private def node237 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,0), (2,3), (3,2)] : List StarPoint)⟩, 13684500, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node238 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,0), (2,3)] : List StarPoint)⟩, 139141868, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node239 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}, ↑([(0,1), (1,2), (2,0), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 9930877, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node240 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}, ↑([(0,1), (2,0), (2,3), (3,0), (3,4)] : List StarPoint)⟩, 100681683, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node241 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,0), (2,3), (3,0), (3,2)] : List StarPoint)⟩, 28395319, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node242 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(1,0), (1,4), (2,0), (2,3), (3,0)] : List StarPoint)⟩, 286304119, 1, 2⟩, (2,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(3,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0)}, .generalStop false, .generalStop false⟩,
    ⟨{(2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (2,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(3,0), (1,0), (2,-1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node243 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,2), (0,3), (1,0), (2,1), (3,2), (4,3)] : List StarPoint)⟩, 20911277, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node244 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)}, ↑([(0,1), (0,2), (0,3), (1,0), (3,2), (4,3)] : List StarPoint)⟩, 210534553, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node245 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2)}, ↑([(1,0), (1,4), (2,0), (2,3), (3,1)] : List StarPoint)⟩, 102495308, 2, 2⟩, (3,1), .mixed, [
    ⟨∅, .reference 238 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1)}, .reference 240 ⟨false, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(3,2)}, .reference 237 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨true, false, true, (-1,3)⟩⟩,
    ⟨{(4,1), (3,2)}, .reference 239 ⟨false, true, false, (4,0)⟩, .starRestart⟩,
    ⟨{(3,0)}, .reference 242 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,0)}, .reference 244 ⟨true, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(3,2), (3,0)}, .reference 241 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(4,1), (3,2), (3,0)}, .reference 243 ⟨true, false, true, (0,4)⟩, .starRestart⟩
  ]⟩


private def node246 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (1,0), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 9930877, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node247 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (1,0), (3,2), (4,1)] : List StarPoint)⟩, 100681683, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node248 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (1,0), (1,4), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 7243805, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node249 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (1,0), (1,4), (3,2), (4,1)] : List StarPoint)⟩, 73261566, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node250 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (0,3), (1,0), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 20911277, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node251 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (0,3), (1,0), (3,2), (4,1)] : List StarPoint)⟩, 210534553, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node252 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (0,3), (1,0), (1,4), (2,3), (3,2), (4,1)] : List StarPoint)⟩, 15439087, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node253 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (0,3), (1,0), (1,4), (3,2), (4,1)] : List StarPoint)⟩, 155253374, 1, 2⟩, (0,2), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(-1,2)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,3)}, .generalStop false, .starRestart⟩,
    ⟨{(0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,2), (0,1)}, .generalStop false, .starRestart⟩,
    ⟨{(0,3), (0,1)}, .generalStop false, .generalStop false⟩,
    ⟨{(-1,2), (0,3), (0,1)}, .generalStop false, .generalStop false⟩
  ]⟩


private def node254 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,1), (2,2), (3,1)}, ↑([(0,1), (0,2), (1,0), (1,3), (3,2), (4,1)] : List StarPoint)⟩, 72256741, 2, 2⟩, (1,3), .mixed, [
    ⟨∅, .reference 247 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,3)}, .reference 246 ⟨false, false, false, (0,0)⟩, .reference 59 ⟨false, false, true, (-1,3)⟩⟩,
    ⟨{(0,3)}, .reference 251 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,3), (0,3)}, .reference 250 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(1,4)}, .reference 249 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,3), (1,4)}, .reference 248 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .reference 253 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(2,3), (0,3), (1,4)}, .reference 252 ⟨false, false, false, (0,0)⟩, .starRestart⟩
  ]⟩


private def node255 : PlanarWitnessNode :=
  ⟨⟨⟨{(1,1), (1,2), (2,2), (2,3)}, ↑([(1,0), (1,3), (2,1), (2,4), (3,3)] : List StarPoint)⟩, 18498755, 3, 2⟩, (1,3), .mixed, [
    ⟨∅, .reference 227 ⟨false, false, false, (0,0)⟩, .starRestart⟩,
    ⟨{(0,3)}, .reference 236 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(1,4)}, .reference 245 ⟨false, false, true, (0,4)⟩, .starRestart⟩,
    ⟨{(0,3), (1,4)}, .reference 254 ⟨true, true, false, (4,0)⟩, .starRestart⟩
  ]⟩


private def node256 : PlanarWitnessNode :=
  ⟨⟨⟨{(0,1), (0,2), (1,1), (1,2)}, ↑([(0,0), (0,3)] : List StarPoint)⟩, 2333494853, 1, 2⟩, (0,0), .mixed, [
    ⟨∅, .generalStop false, .starRestart⟩,
    ⟨{(1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0)}, .generalStop false, .starRestart⟩,
    ⟨{(0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(-1,0), (0,-1)}, .generalStop false, .starRestart⟩,
    ⟨{(1,0), (-1,0), (0,-1)}, .generalStop false, .starRestart⟩
  ]⟩


def oppositeWitnessPrefix : PlanarWitnessTable :=
  ⟨16, #[
  #[node1, node2, node3, node4, node5, node6, node7, node8, node9, node10, node11, node12, node13, node14, node15, node16],
  #[node17, node18, node19, node20, node21, node22, node23, node24, node25, node26, node27, node28, node29, node30, node31, node32],
  #[node33, node34, node35, node36, node37, node38, node39, node40, node41, node42, node43, node44, node45, node46, node47, node48],
  #[node49, node50, node51, node52, node53, node54, node55, node56, node57, node58, node59, node60, node61, node62, node63, node64],
  #[node65, node66, node67, node68, node69, node70, node71, node72, node73, node74, node75, node76, node77, node78, node79, node80],
  #[node81, node82, node83, node84, node85, node86, node87, node88, node89, node90, node91, node92, node93, node94, node95, node96],
  #[node97, node98, node99, node100, node101, node102, node103, node104, node105, node106, node107, node108, node109, node110, node111, node112],
  #[node113, node114, node115, node116, node117, node118, node119, node120, node121, node122, node123, node124, node125, node126, node127, node128],
  #[node129, node130, node131, node132, node133, node134, node135, node136, node137, node138, node139, node140, node141, node142, node143, node144],
  #[node145, node146, node147, node148, node149, node150, node151, node152, node153, node154, node155, node156, node157, node158, node159, node160],
  #[node161, node162, node163, node164, node165, node166, node167, node168, node169, node170, node171, node172, node173, node174, node175, node176],
  #[node177, node178, node179, node180, node181, node182, node183, node184, node185, node186, node187, node188, node189, node190, node191, node192],
  #[node193, node194, node195, node196, node197, node198, node199, node200, node201, node202, node203, node204, node205, node206, node207, node208],
  #[node209, node210, node211, node212, node213, node214, node215, node216, node217, node218, node219, node220, node221, node222, node223, node224],
  #[node225, node226, node227, node228, node229, node230, node231, node232, node233, node234, node235, node236, node237, node238, node239, node240],
  #[node241, node242, node243, node244, node245, node246, node247, node248, node249, node250, node251, node252, node253, node254, node255, node256]
  ]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block0 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 0 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block1 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 1 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block2 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 2 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block3 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 3 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block4 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 4 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block5 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 5 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block6 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 6 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block7 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 7 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block8 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 8 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block9 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 9 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block10 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 10 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block11 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 11 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block12 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 12 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block13 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 13 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block14 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 14 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem oppositeWitnessPrefix_block15 :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) 15 = true := by
  decide +kernel

/-- All 256 rows in the exported prefix pass the exact checker. -/
theorem oppositeWitnessPrefix_checked (block : ℕ) (hBlock : block < oppositeWitnessPrefix.blocks.size) :
    oppositeWitnessPrefix.checkBlock (starPlanarBlack true) block = true := by
  change block < 16 at hBlock
  interval_cases block <;> first
  | exact oppositeWitnessPrefix_block0
  | exact oppositeWitnessPrefix_block1
  | exact oppositeWitnessPrefix_block2
  | exact oppositeWitnessPrefix_block3
  | exact oppositeWitnessPrefix_block4
  | exact oppositeWitnessPrefix_block5
  | exact oppositeWitnessPrefix_block6
  | exact oppositeWitnessPrefix_block7
  | exact oppositeWitnessPrefix_block8
  | exact oppositeWitnessPrefix_block9
  | exact oppositeWitnessPrefix_block10
  | exact oppositeWitnessPrefix_block11
  | exact oppositeWitnessPrefix_block12
  | exact oppositeWitnessPrefix_block13
  | exact oppositeWitnessPrefix_block14
  | exact oppositeWitnessPrefix_block15

end PEPSProofs.ReadoutBorn.CheckerboardStar
