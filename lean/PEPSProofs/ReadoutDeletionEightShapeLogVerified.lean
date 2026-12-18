import PEPSProofs.ReadoutDeletionEightShapeLogCheck

/-! Every outward interval used by the fully traced window certificate
is checked against the rational remainder, using kernel reduction. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_log_table :
    readoutEightShapeCheckRange readoutEightShapeLogWitnessCheck 0 820 = true := by
  decide +kernel

theorem readoutEight_shapeLogWitnessCheck_all (i : ℕ) (hi : i < 820) :
    readoutEightShapeLogWitnessCheck i = true :=
  readoutEight_shapeCheckRange_sound _ checked_log_table (Nat.zero_le i) (by simpa using hi)

end PEPSProofs.ReadoutBorn
