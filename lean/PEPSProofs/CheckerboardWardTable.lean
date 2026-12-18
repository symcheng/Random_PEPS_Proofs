import PEPSProofs.CheckerboardWardSixGram

/-! The four factors of the product estimate are absolute sums of
coefficients of actual Haar averages. Every surviving permutation is
included. The separate contraction estimate must justify the removal
of terms fixing either signal position. -/

open Matrix PermutationRepresentation TensorPower
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {k : ℕ}

def cbWardWhiteWord (hk : k ≤ 12) : Fin k ↪ CbWardWhite :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [CbWardWhite, Fintype.card_prod] using hk))

def cbWardHaarCoeff (hk : k ≤ 12) (τ ρ : Equiv.Perm (Fin k)) (s : ℂ)
    (σ : Equiv.Perm (Fin k)) : ℂ :=
  let a := cbWardWhiteWord hk
  unitaryTwirl (cbWardWhiteProbe τ ρ s) (copyPerm CbWardWhite k σ a) a

theorem cbWard_haar_coeff (hk : k ≤ 12) (τ ρ : Equiv.Perm (Fin k)) (s : ℂ)
    (c : Equiv.Perm (Fin k) → ℂ)
    (he : unitaryTwirl (cbWardWhiteProbe τ ρ s) = ∑ σ, c σ • permOp (copyPerm CbWardWhite k) σ) :
    cbWardHaarCoeff hk τ ρ s = c := by
  funext σ
  rw [cbWardHaarCoeff, he]
  exact cbWard_orbit_coeff (copyPerm CbWardWhite k) _ (cbWard_free_orbit (cbWardWhiteWord hk)) c σ

theorem cbWard_haar_expansion (hk : k ≤ 12) (τ ρ : Equiv.Perm (Fin k)) (s : ℂ) :
    unitaryTwirl (cbWardWhiteProbe τ ρ s) =
      ∑ σ, cbWardHaarCoeff hk τ ρ s σ • permOp (copyPerm CbWardWhite k) σ := by
  obtain ⟨c, hc, -⟩ := cbWard_white_unique hk τ ρ s
  have he := (cbWard_white_twirl hk τ ρ s c).mp hc
  rw [cbWard_haar_coeff hk τ ρ s c he]
  exact he

theorem cbWard_haar_pair (s : ℂ) :
    cbWardHaarCoeff (by decide) cbWardPair 1 s = cbWardPairCoeff s := by
  apply cbWard_haar_coeff
  exact (cbWard_white_twirl (by decide) _ _ _ _).mp (cbWard_pair_gram s)

def cbWardSignalFactor := ‖cbWardHaarCoeff (by decide) cbWardPair 1 (1 / 6) cbWardPair‖

theorem cbWard_signal_factor : cbWardSignalFactor = 70 / 143 := by
  rw [cbWardSignalFactor, cbWard_haar_pair, cbWard_pair_prices.2]
  norm_num

def cbWardHaarPrice : Bool → Bool → ℝ
  | false, false => ∑ σ, ‖cbWardHaarCoeff (by decide) cbWardPair 1 0 σ‖
  | false, true => (∑ σ, if cbWardKeep4 true σ then
      ‖cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 (1 / 6) σ‖ else 0) / cbWardSignalFactor
  | true, false => ∑ σ, ‖cbWardHaarCoeff (by decide) cbWardAll4 cbWardDensity4 0 σ‖
  | true, true => (∑ σ, if cbWardKeep6 σ then
      ‖cbWardHaarCoeff (by decide) cbWardAll6 cbWardDensity6 (1 / 6) σ‖ else 0) / cbWardSignalFactor

theorem cbWard_haar_table :
    cbWardHaarPrice false false = 8 / 13 ∧ cbWardHaarPrice false true = 109 / 168 ∧
    cbWardHaarPrice true false = 512 / 1287 ∧ cbWardHaarPrice true true = 20876959 / 45945900 := by
  have hf := cbWard_haar_coeff (by decide) _ _ _ _ (cbWard_four_twirl false)
  have ht := cbWard_haar_coeff (by decide) _ _ _ _ (cbWard_four_twirl true)
  have hs := cbWard_haar_coeff (by decide) _ _ _ _ cbWard_six_twirl
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  rw [cbWardHaarPrice, cbWardHaarPrice, cbWardHaarPrice, cbWardHaarPrice,
    cbWard_haar_pair, hf, ht, hs, cbWard_signal_factor]
  exact ⟨cbWard_pair_prices.1, cbWard_four_prices.2, cbWard_four_prices.1, cbWard_six_price⟩

end PEPSProofs.ReadoutBorn
