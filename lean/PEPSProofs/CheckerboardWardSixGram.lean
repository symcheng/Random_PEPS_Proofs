import PEPSProofs.CheckerboardWardSixData

/-! The right-hand side is checked separately for all 720 permutations.
Cycle counts include fixed points. The two signal positions are 4 and 5. -/

open Matrix PermutationRepresentation TensorPower
noncomputable section

namespace PEPSProofs.ReadoutBorn

def cbWardCachedCycles6 (σ : Equiv.Perm (Fin 6)) : ℕ :=
  (0x6912a369369129329145a45a8da45a44a45a6912916916a36916918da4da8da8ec8da8da6912916916a36916914ca45c4da4ca45a44a2932937132932912934ca44a4ca4dc4ca4ca7136937137257137134ca44a4ca4dc4ca4ca2916936a329169169144a4da4dc44a4ca4ca2916912936937112934da8da4dc8dc95a4dc2916912936937112934ca44a45a45a45a8da69129129329329371345a44a4ca44a4da4dc6a369371369372372545a44a4ca44a4da4dc6912916916a36916914ca44a4ca4dc4ca4ca29169129369371129345a44a4ca44a4da4dc6a36937136937237258da4da8da8ec8da8da7136937137257137134da8da4dc8dc95a4dc6a36937136937237258ec8dc95c8dc96c96e >>> (3 * cbWardRank6 σ)) % 8

set_option maxHeartbeats 4000000 in
theorem cbWard_table6_cycles : ∀ π : Equiv.Perm (Fin 6), cbWardCount π = cbWardCachedCycles6 π := by
  decide +kernel

abbrev cbWardDensity6 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3
abbrev cbWardAll6 : Equiv.Perm (Fin 6) := cbWardDensity6 * Equiv.swap 4 5

set_option maxHeartbeats 2400000 in
theorem cbWard_table6_rhs (π : Equiv.Perm (Fin 6)) :
    cbWardStep6 π = (125147880 : ℤ) *
      ((6 * 6 ^ cbWardCount (π⁻¹ * cbWardAll6) - 1 * 6 ^ cbWardCount (π⁻¹ * cbWardDensity6)) *
        2 ^ cbWardCount π) := by
  simp only [cbWard_table6_cycles]
  revert π
  decide +kernel

theorem cbWard_six_gram :
    cbWardWhiteGram cbWardAll6 cbWardDensity6 (1 / 6) (cbWardNumerator cbWardStep0 125147880) := by
  have he : ∀ π, (∑ σ, cbWardStep0 σ * 12 ^ cbWardCount (π⁻¹ * σ)) =
      (125147880 : ℤ) * ((6 * 6 ^ cbWardCount (π⁻¹ * cbWardAll6) -
        1 * 6 ^ cbWardCount (π⁻¹ * cbWardDensity6)) * 2 ^ cbWardCount π) := by
    intro π
    have hs := cbWard_gram_sweep 12 cbWardStep0 π
    rw [cbWard_table6_sweep] at hs
    exact hs.trans (cbWard_table6_rhs π)
  simpa only [Int.cast_one] using
    cbWard_integer_gram cbWardAll6 cbWardDensity6 1 cbWardStep0 125147880 (by decide) he

theorem cbWard_six_twirl :
    unitaryTwirl (cbWardWhiteProbe cbWardAll6 cbWardDensity6 (1 / 6)) =
      ∑ σ, cbWardNumerator cbWardStep0 125147880 σ • permOp (copyPerm CbWardWhite 6) σ := by
  exact (cbWard_white_twirl (by decide) _ _ _ _).mp cbWard_six_gram

theorem cbWard_six_price :
    (∑ σ, if cbWardKeep6 σ then ‖cbWardNumerator cbWardStep0 125147880 σ‖ else 0) /
      (70 / 143) = 20876959 / 45945900 := by
  rw [cbWard_numerator_sum, cbWard_table6_sum]
  norm_num

end PEPSProofs.ReadoutBorn
