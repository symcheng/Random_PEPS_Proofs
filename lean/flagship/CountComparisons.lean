import PEPSProofs.LowCornerTableCheck

/-! Count all the comparisons in the finite check. Each fitting neighborhood
contributes one tail comparison and one for each shorter spectator bag.
The count is an additional diagnostic. The proof of all inequalities is
checkGrade_eq, already part of both new proof trees. -/
namespace PEPSProofs.LowCorner

def contactCount (D : ℕ) : ℕ :=
  ((List.range 4).map fun t ↦
    ((bags (4 - cutCount t) (legLimit t)).map fun a ↦
      if fits t a then 1 + (shorter (quota D a) t).length else 0).sum).sum

set_option maxHeartbeats 4000000 in
theorem number_of_comparisons :
    contactCount 3 = 509 ∧ contactCount 4 = 78 ∧ contactCount 2 = 78 ∧
    contactCount 3 + contactCount 4 + contactCount 2 = 665 := by
  decide +kernel

end PEPSProofs.LowCorner

#print axioms PEPSProofs.LowCorner.number_of_comparisons
#print axioms PEPSProofs.LowCorner.checkGrade_eq
