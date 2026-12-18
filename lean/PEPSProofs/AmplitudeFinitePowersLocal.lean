import PEPSProofs.AmplitudeFinitePowersChart
import PEPSProofs.AmplitudeFinitePowersRestrict
import PEPSProofs.AmplitudeFinitePowersGrading
import PEPSProofs.TorusGuardBox

/-! Local correction terms in `amp:thm:finitepowers` have uniformly bounded connected support. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {A U Λ : Finset (TorusVertex L L)} {h : ℕ}
variable {d : Finset (TorusVertex L L) →₀ ℕ}
variable {a : Σ _ : ℕ, Finset (TorusVertex L L) →₀ ℕ}

omit [Fact (2 < L)] in
/-- On any set admitting both seams, the original half-perimeter polynomial
is unchanged, including its coefficients of degree at least h. -/
theorem FitsChart.hardCore_eq (hc : FitsChart Λ) (h : ℕ) :
    hardCore TG Λ (localWeight h) = hardCore TG Λ halfPerimeter := by
  unfold hardCore
  refine Finset.sum_congr rfl fun B hb ↦ ?_
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
  rw [familyWeight_patches, familyWeight_patches]
  have he : ∑ T ∈ patches TG B, localWeight h T = ∑ T ∈ patches TG B, halfPerimeter T :=
    Finset.sum_congr rfl fun T ht ↦ (hc.mono ((mem_patches.mp ht).1.trans hs)).weight_eq h
  rw [he]

theorem local_sites_card (hwt : Finsupp.weight (localWeight h) d < h) :
    (sites d).card ≤ (2 * Finsupp.weight (localWeight h) d) ^ 2 := by
  let cost (B : Finset TV) := d B * localWeight h B
  have he : Finsupp.weight (localWeight h) d = ∑ B ∈ d.support, cost B := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, cost]
  refine Finset.card_biUnion_le.trans ?_
  rw [he, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _)
  refine Finset.sum_le_sum fun B hB ↦ ?_
  have hp := Finsupp.mem_support_iff.mp hB
  have hc := fitsChart_of_localWeight_lt ((Finsupp.le_weight_of_ne_zero' _ hp).trans_lt hwt)
  refine hc.card_le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ?_) _)
  rw [← hc.weight_eq h]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp)

omit [Fact (2 < L)] in
theorem connected_subset_ball (hc : ((TG).induce (A : Set TV)).Connected)
    {v : TV} (hv : v ∈ A) {r : ℕ} (hr : A.card ≤ r) : A ⊆ torusPrefixBall v r := by
  intro u hu
  obtain ⟨p, hp⟩ := hc.exists_isPath ⟨v, hv⟩ ⟨u, hu⟩
  have hl := hp.length_lt
  change p.length < Fintype.card ↥A at hl
  rw [Fintype.card_coe] at hl
  have hd := (p.map (SimpleGraph.Embedding.induce (G := TG) (A : Set TV)).toHom).edist_le
  rw [SimpleGraph.Walk.length_map] at hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans (by exact_mod_cast hl.le.trans hr)⟩

/-- Monomials retained by the local correction on a periodic domain. -/
def localTerms (Λ : Finset TV) (h : ℕ) :=
  retainedTerms (hardSeries TG Λ (localWeight h)) h

theorem local_retained (hh : 0 < h) (ha : a ∈ localTerms Λ h) :
    sites a.2 ⊆ Λ ∧ ((TG).induce (sites a.2 : Set TV)).Connected ∧
      Finsupp.weight (localWeight h) a.2 = a.1 ∧ a.1 < h ∧
      (sites a.2).card ≤ (2 * a.1) ^ 2 := by
  have hw : ∀ B ⊆ Λ, B.Nonempty → 0 < localWeight h B :=
    fun B _ ↦ localWeight_pos hh B
  have h₀ := hardSeries_constant TG hw
  have ht := (Finset.mem_sigma.mp ha).2
  have he := (hardCore_tracksWeight TG Λ (localWeight h)).retained h₀ ha
  have hn := (retained_weight _ h₀ ha).2
  exact ⟨hard_log_sites_subset hw ht, hard_log_connected hw ht, he, hn,
    by rw [← he]; exact local_sites_card (he.trans_lt hn)⟩

def patchRadius (h : ℕ) := (2 * h) ^ 2

theorem local_card_le (hh : 0 < h) (ha : a ∈ localTerms Λ h) :
    (sites a.2).card ≤ patchRadius h := by
  obtain ⟨_, _, _, hn, hc⟩ := local_retained hh ha
  exact hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hn.le) _)

theorem local_ball (hh : 0 < h) (ha : a ∈ localTerms Λ h)
    {v : TV} (hv : v ∈ sites a.2) : sites a.2 ⊆ torusPrefixBall v (patchRadius h) := by
  exact connected_subset_ball (local_retained hh ha).2.1 hv (local_card_le hh ha)

theorem local_log_coeff (hh : 0 < h) (hs : sites d ⊆ Λ) (hc : FitsChart (sites d))
    (n : ℕ) :
    (coeff n (logOf (hardSeries TG Λ (localWeight h)))).coeff d =
      (coeff n (logOf (hardSeries TG (sites d) halfPerimeter))).coeff d := by
  rw [hard_log_coeff_local TG (fun A _ ↦ localWeight_pos hh A) hs (Finset.Subset.refl _)]
  unfold hardSeries
  rw [hc.hardCore_eq]

/-- On large tori the list can be recovered from the half-perimeter
polynomial on each small support without inspecting the exterior. -/
theorem mem_localTerms_iff (hh : 0 < h) (hL : patchRadius h < L) :
    a ∈ localTerms Λ h ↔ sites a.2 ⊆ Λ ∧ (sites a.2).card ≤ patchRadius h ∧
      a ∈ retainedTerms (hardSeries TG (sites a.2) halfPerimeter) h := by
  constructor
  · intro ha
    have hs := (local_retained hh ha).1
    have he := local_card_le hh ha
    refine ⟨hs, he, ?_⟩
    simp only [localTerms, retainedTerms, Finset.mem_sigma, MvPolynomial.mem_support_iff] at ha ⊢
    rwa [← local_log_coeff hh hs (fitsChart_of_card_lt (he.trans_lt hL))]
  · rintro ⟨hs, he, ha⟩
    simp only [localTerms, retainedTerms, Finset.mem_sigma, MvPolynomial.mem_support_iff] at ha ⊢
    rwa [local_log_coeff hh hs (fitsChart_of_card_lt (he.trans_lt hL))]

/-- The locally selected factors actually correct the normalized p = 1
contraction. The divisibility refers to the new marking, not to the
probabilistic asymptotics in the inverse bond dimension. -/
theorem local_torus_correction {D j : ℕ} (T : SquareTorusRows L D 1) (hD : D ≠ 0)
    (hne : ∀ u ∈ Λ, partialContraction T {u} ≠ 0) (hh : 0 < h) (hj : h ≤ j)
    (heven : Even j) :
    let P := hardCore TG Λ (localWeight h)
    let z := patchCoeff (unitPatchNorm T)
    let W := markedCorrection P z h j
    let Q := P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z) * W
    Polynomial.X ^ h ∣ Q - 1 ∧ 0 < W.eval 1 ∧
      Q.eval 1 = unitPatchNorm T Λ * correctionWeight j (localTerms Λ h) (logValue P z) := by
  exact finite_patch_correction T hD Λ hne (localWeight h)
    (fun A _ ↦ localWeight_pos hh A) hh hj heven

end PEPSProofs.AmplitudeFinitePowers
