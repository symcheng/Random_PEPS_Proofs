import PEPSProofs.AmplitudeFinitePowersEmbed
import PEPSProofs.AmplitudeFinitePowersRestrict

/-! Transport logarithmic monomials, their exact rational coefficients and their values. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable (f : G ↪g H) (A B : Finset V)

abbrev Term (V : Type*) := Σ _ : ℕ, Finset V →₀ ℕ

def moveTerm (f : G ↪g H) (a : Term V) : Term W :=
  ⟨a.1, a.2.mapDomain (Finset.map f.toEmbedding)⟩

theorem moveTerm_injective : Function.Injective (moveTerm f) := by
  rintro ⟨n, d⟩ ⟨m, e⟩ he
  have hnm : n = m := congrArg Sigma.fst he
  subst m
  have heq : d.mapDomain (Finset.map f.toEmbedding) = e.mapDomain (Finset.map f.toEmbedding) :=
    congrArg (fun t : Term W ↦ t.2) he
  rw [Finsupp.mapDomain_injective (Finset.map_injective _) heq]

variable [Fintype V] [Fintype W] [LinearOrder V] [LinearOrder W]
variable [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {w : Finset V → ℕ} {w' : Finset W → ℕ}

theorem log_series_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S)
    (hp : ∀ B ⊆ A, B.Nonempty → 0 < w B) :
    logOf (hardSeries H (A.map f.toEmbedding) w') =
      PowerSeries.map (patchRename f) (logOf (hardSeries G A w)) := by
  rw [map_logOf _ (hardSeries_constant G hp)]
  unfold hardSeries
  rw [← Polynomial.polynomial_map_coe, hardCore_map f A hw]

theorem log_coefficient_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S)
    (hp : ∀ B ⊆ A, B.Nonempty → 0 < w B) (a : Term V) :
    (coeff a.1 (logOf (hardSeries H (A.map f.toEmbedding) w'))).coeff (moveTerm f a).2 =
      (coeff a.1 (logOf (hardSeries G A w))).coeff a.2 := by
  rw [log_series_map f A hw hp, coeff_map]
  exact MvPolynomial.coeff_rename_mapDomain _ (Finset.map_injective f.toEmbedding) _ a.2

theorem retainedTerms_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S)
    (hp : ∀ B ⊆ A, B.Nonempty → 0 < w B) (h : ℕ) :
    retainedTerms (hardSeries H (A.map f.toEmbedding) w') h =
      (retainedTerms (hardSeries G A w) h).image (moveTerm f) := by
  ext a
  constructor
  · intro ha
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp ha
    rw [log_series_map f A hw hp, coeff_map, MvPolynomial.mem_support_iff] at hd
    obtain ⟨d, he, hh⟩ := MvPolynomial.coeff_rename_ne_zero (Finset.map f.toEmbedding)
      (coeff a.1 (logOf (hardSeries G A w))) a.2 hd
    refine Finset.mem_image.mpr ⟨⟨a.1, d⟩, Finset.mem_sigma.mpr
      ⟨hn, MvPolynomial.mem_support_iff.mpr hh⟩, ?_⟩
    simp only [moveTerm, he]
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp hb
    refine Finset.mem_sigma.mpr ⟨hn, MvPolynomial.mem_support_iff.mpr ?_⟩
    exact (log_coefficient_map f A hw hp b).trans_ne (MvPolynomial.mem_support_iff.mp hd)

theorem logValue_map (hw : ∀ S, w' (S.map f.toEmbedding) = w S)
    (hp : ∀ B ⊆ A, B.Nonempty → 0 < w B) (z : Finset W → ℝ) (a : Term V) :
    logValue (hardSeries H (A.map f.toEmbedding) w') z (moveTerm f a) =
      logValue (hardSeries G A w) (z ∘ Finset.map f.toEmbedding) a := by
  have he := log_coefficient_map f A hw hp a
  simp only [logValue, moveTerm] at he ⊢
  rw [he, ← MvPolynomial.rename_monomial, MvPolynomial.eval₂Hom_rename]

end PEPSProofs.AmplitudeFinitePowers
