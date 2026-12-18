import PEPSProofs.CheckerboardWardPairs

/-! Mixed moments for independent white rotations. Here the density
and the signal may be unrelated and the input may be entangled across
all three sites. -/

open Matrix TensorPower MeasureTheory ManyBody
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L) (S M : CbWardWhiteOp L)

abbrev CbWardUnitaries (L : Type*) := L → unitaryGroup CbWardWhite ℂ

open HigherWard

def cbWardDouble {p : ℕ} (N : Op L p) : Fin 2 → Op L p := fun _ ↦ N

def cbWardFourDensity := Fin.append (cbWardDouble S) (cbWardDouble S)
def cbWardFirstInput := Fin.append (cbWardDouble S) (cbWardDouble M)
def cbWardSecondInput := Fin.append (cbWardFourDensity S) (cbWardDouble M)

def cbWardRawH (N : CbWardWhiteOp L) :=
  cbWardEval (cbWardDouble N) (fun _ ↦ cbWardDensityProbe cbWardPair)

def cbWardRawX {p : ℕ} (N : Op L p) :=
  cbWardTest J (cbWardDouble N) (pairProbe p) 1

theorem cbWard_average_signal :
    let X := fun U : CbWardUnitaries L ↦ cbWardRawX J (cbWardSpin U M)
    Integrable X (cbWardHaar L CbWardWhite) ∧
    (∫ U, X U ∂cbWardHaar L CbWardWhite) = cbWardTest2 J M := by
  refine ⟨cbWard_integrable_test J (cbWardDouble M) cbWardSignalProbe 1, ?_⟩
  have h := cbWard_average_test J (cbWardDouble M) cbWardSignalProbe 1
  rw [cbWard_twirl_one] at h
  exact h

theorem cbWard_average_first :
    let HX := fun U : CbWardUnitaries L ↦ cbWardRawH (cbWardSpin U S) * cbWardRawX J (cbWardSpin U M)
    Integrable HX (cbWardHaar L CbWardWhite) ∧
    (∫ U, HX U ∂cbWardHaar L CbWardWhite) = cbWardTest4 J (cbWardFirstInput S M) := by
  rw [cbWardTest4, cbWard_probe_four_join]
  exact cbWard_average_join J (cbWardDouble S) (cbWardDouble M)
    (cbWardDensityProbe cbWardPair) cbWardSignalProbe

theorem cbWard_raw_square (U : CbWardUnitaries L) :
    cbWardEval (fun v ↦ cbWardSpin U (cbWardFourDensity S v))
      (fun _ ↦ cbWardWhiteProbe cbWardAll4 cbWardDensity4 0) = cbWardRawH (cbWardSpin U S) ^ 2 := by
  simp only [cbWardFourDensity, cbWard_spin_append, cbWard_density_four, cbWard_eval_join, sq]
  rfl

theorem cbWard_average_second :
    let F := fun U : CbWardUnitaries L ↦
      cbWardRawH (cbWardSpin U S) ^ 2 * cbWardRawX J (cbWardSpin U M)
    Integrable F (cbWardHaar L CbWardWhite) ∧
    (∫ U, F U ∂cbWardHaar L CbWardWhite) = cbWardTest6 J (cbWardSecondInput S M) := by
  rw [cbWardTest6, cbWard_probe_six_join]
  have h := cbWard_average_join J (cbWardFourDensity S) (cbWardDouble M)
    (cbWardWhiteProbe cbWardAll4 cbWardDensity4 0) cbWardSignalProbe
  simp only [cbWard_raw_square] at h
  exact h

def CbWardLocalZero {p : ℕ} (M : Op L p) : Prop := ∀ l ∈ J, regionMatrix M ({l}ᶜ : Finset L) = 0

theorem cbWard_first_input (hp : S.PosSemidef) (ht : S.trace = 1) (hz : CbWardLocalZero J M) :
    CbWardSignalInput J 2 3 (cbWardFirstInput S M) := by
  refine ⟨by decide, rfl, ?_, hz⟩
  intro v ha hb
  fin_cases v
  · exact ⟨hp, ht⟩
  · exact ⟨hp, ht⟩
  · exact False.elim (ha rfl)
  · exact False.elim (hb rfl)

theorem cbWard_second_input (hp : S.PosSemidef) (ht : S.trace = 1) (hz : CbWardLocalZero J M) :
    CbWardSignalInput J 4 5 (cbWardSecondInput S M) := by
  refine ⟨by decide, rfl, ?_, hz⟩
  intro v ha hb
  fin_cases v
  · exact ⟨hp, ht⟩
  · exact ⟨hp, ht⟩
  · exact ⟨hp, ht⟩
  · exact ⟨hp, ht⟩
  · exact False.elim (ha rfl)
  · exact False.elim (hb rfl)

theorem cbWard_raw_moments (hL : Fintype.card L = 3) (hp : S.PosSemidef) (ht : S.trace = 1)
    (hm : M.IsHermitian) (hz : CbWardLocalZero J M) :
    let μ := cbWardHaar L CbWardWhite
    let H := fun U : CbWardUnitaries L ↦ cbWardRawH (cbWardSpin U S)
    let X := fun U : CbWardUnitaries L ↦ cbWardRawX J (cbWardSpin U M)
    ‖∫ U, H U * X U ∂μ‖ ≤ cbWardLegPrice false J.card * (∫ U, X U ∂μ).re ∧
    ‖∫ U, H U ^ 2 * X U ∂μ‖ ≤ cbWardLegPrice true J.card * (∫ U, X U ∂μ).re := by
  dsimp only
  rw [(cbWard_average_signal J M).2, (cbWard_average_first J S M).2,
    (cbWard_average_second J S M).2]
  exact cbWard_white_prices J hL _ _ (cbWard_first_input J S M hp ht hz)
    (cbWard_second_input J S M hp ht hz) rfl hm

end PEPSProofs.ReadoutBorn
