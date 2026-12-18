import PEPSProofs.CheckerboardSevenBondMoments

/-! Independent parent batches for checking candidate moments against actual orbits and testing all caps. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 20000

local notation "OI" => WickEightSixOrbitIndex

abbrev MomentData := Array (Array (ℕ × ℕ))

def readMoments (data : MomentData) (a b : OI) : ℕ × ℕ :=
  (data.getD a.val #[]).getD b.val (0, 0)

def parentChecks (data : MomentData) (a : Fin 148) : Prop :=
  (∀ b : Fin 148, pairCheck (readMoments data) a b = true) ∧
    spinRowTest (readMoments data) a = true

theorem spinChecks_of_parents {data : MomentData}
    (hc : ∀ b, wickEightSixCachedOrbit b = orbitWords b)
    (h : ∀ a, parentChecks data a) : SpinChecks := by
  exact spinChecks_of_packed (M := readMoments data) hc (fun a ↦ (h a).1) (fun a ↦ (h a).2)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
