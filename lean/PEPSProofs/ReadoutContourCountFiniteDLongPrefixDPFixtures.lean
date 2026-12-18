import PEPSProofs.ReadoutContourCountFiniteDLongPrefixDPChecks
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPerimeterEighteen

/-! Check the strip transfer on a cached rectangle and compare the
strip totals with direct enumeration for small perimeters. -/

namespace PEPSProofs.ReadoutBorn.Strip

set_option warningAsError true

private def smallRectangleCache : List TransferTable :=
  [
    unpackTable 64 4 [(1, 0, 1), (4160, 37, 1)],
    unpackTable 64 4 [(1, 0, 1), (4290, 36, 1), (4225, 53, 1), (4289, 53, 1)],
    unpackTable 64 4 [(1, 0, 1), (4419, 54, 1), (4417, 71, 1), (4289, 53, 1)],
    unpackTable 64 4 [(1, 0, 1), (4550, 33, 1), (4419, 54, 1), (18637123, 87, 1), (4485, 87, 1), (4549, 87, 1), (4483, 69, 1), (4547, 69, 1)],
    unpackTable 64 4 [(1, 0, 1), (4680, 32, 1), (4615, 49, 1), (4679, 49, 1), (4613, 70, 1), (4677, 70, 1), (4549, 87, 2), (4613, 103, 1), (4677, 103, 1), (19169733, 119, 1), (0, 69, 1), (4615, 85, 1), (4679, 85, 1)],
    unpackTable 64 4 [(1, 0, 1), (4809, 50, 1), (4807, 67, 1), (4679, 49, 1), (0, 70, 1), (4809, 86, 1), (4807, 103, 3), (0, 103, 1), (4809, 119, 1), (4679, 119, 1), (0, 69, 1), (4679, 85, 1)],
    unpackTable 64 4 [(1, 0, 1), (4809, 50, 1), (4875, 91, 1), (4873, 73, 1), (0, 70, 1), (4809, 86, 1), (4875, 127, 3), (0, 103, 1), (4809, 119, 1), (4873, 143, 1), (0, 69, 1), (4873, 109, 1)],
    unpackTable 64 4 [(1, 0, 1), (5003, 74, 1), (5003, 107, 1), (0, 73, 1), (0, 70, 1), (5003, 110, 1), (5003, 143, 4), (0, 103, 1), (0, 143, 1), (0, 69, 1), (0, 109, 1)],
    unpackTable 64 4 [(1, 0, 1), (0, 74, 1), (0, 107, 1), (0, 73, 1), (0, 70, 1), (0, 110, 1), (0, 143, 5), (0, 103, 1), (0, 69, 1), (0, 109, 1)]
  ]

/-- The cached transfer for the 2-by-2 rectangle certifies five contours
of perimeter eight touching all four sides. -/
theorem rectangleCountList_two_two_eight : rectangleCountList 2 2 8 = 5 :=
  rectangleCountList_eq_of_checked (rows := smallRectangleCache) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
/-- The full transparent strip transfer recovers the verified direct
count at perimeter fourteen. -/
theorem polygonCountList_fourteen : polygonCountList 14 = elementaryPolygonCount 5 := by
  rw [elementaryPolygonCount_five]
  decide +kernel

-- Executable consistency checks against the three direct-enumeration certificates.
#eval show IO Unit from do
  let expected := [588, 2938, 15268]
  let perimeters := [14, 16, 18]
  unless perimeters.map polygonCount = expected do
    throw (IO.userError "The hash-map strip totals disagree with the checked direct counts")
  unless perimeters.map polygonCountList = expected do
    throw (IO.userError "The association-list strip totals disagree with the checked direct counts")

end PEPSProofs.ReadoutBorn.Strip
