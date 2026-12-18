import PEPSProofs.AmplitudeFinitePowersTaylor
import PEPSProofs.AmplitudeFinitePowersTemplates
import PEPSProofs.AmplitudeFinitePowersDomains

/-! Identify the local correction on the actual last punctured diamond. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {Λ : Finset (TorusVertex L L)} {r h j : ℕ}

omit [Fact (2 < L)] in
theorem last_fitsChart (hr : 1 ≤ r) (hfit : 4 * r < L) :
    FitsChart (localRowMajorPrefix (lastIndex L) r) := by
  have hL : 2 * r + 3 ≤ L := by omega
  rw [last_local_prefix]
  exact (window_fitsChart hL (lastSite L)).mono
    ((Finset.erase_subset _ _).trans (ball_subset_window hL _))

/-- Restrict the ambient local rule to active templates in Λ. -/
def localFactor (Λ : Finset TV) (h j : ℕ) : Observable L ℝ := fun _ x ↦
  correctionWeight j (localTerms Λ h)
    (logValue (hardSeries TG Finset.univ (localWeight h)) (patchValues x))

theorem localFactor_pos (Λ : Finset TV) (h : ℕ) (hj : Even j) (D : ℕ) (x : Draw L D) :
    0 < localFactor Λ h j D x := by
  exact correctionWeight_pos hj _ _

theorem localFactor_eq (Λ : Finset TV) (hh : 0 < h) (j D : ℕ) (x : Draw L D) :
    localFactor Λ h j D x =
      correctionWeight j (localTerms Λ h) (logValue (hardSeries TG Λ (localWeight h)) (patchValues x)) := by
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  rw [logValue_ambient hh (local_retained hh ha).1]

def localPartition (Λ : Finset TV) (h j : ℕ) : Observable L ℝ := fun D x ↦
  unitPatchNorm (gaussianGraphRows x) Λ * localFactor Λ h j D x

theorem localPartition_eq (hc : FitsChart Λ) (hh : 0 < h) (j : ℕ) :
    localPartition Λ h j = fixedPartition Λ h j := by
  funext D x
  rw [localPartition, localFactor_eq Λ hh]
  simp only [localTerms, hardSeries, hc.hardCore_eq, fixedPartition]

theorem diamond_error (hr : 1 ≤ r) (hfit : 4 * r < L) (hh : 0 < h) (hj : h ≤ j) :
    Decays h (L := L) (fun D x ↦ localPartition (localRowMajorPrefix (lastIndex L) r) h j D x - 1) := by
  rw [localPartition_eq (last_fitsChart hr hfit) hh]
  exact fixed_error (v := lastSite L) (by rw [last_local_prefix]; simp) hh hj

theorem diamond_log_taylor (hr : 1 ≤ r) (hfit : 4 * r < L) (hh : 0 < h) (hj : h ≤ j) (m : ℕ)
    {F : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesAt F P 0)
    (he : ∀ᶠ D : ℕ in atTop, F (D : ℂ)⁻¹ =
      (Real.log (∫ x, localPartition (localRowMajorPrefix (lastIndex L) r) h j D x ^ m
        ∂gaussianGraphLaw TG D 1) : ℂ)) :
    ∀ n < h, P.coeff n = 0 := by
  rw [localPartition_eq (last_fitsChart hr hfit) hh] at he
  exact fixed_log_taylor (Λ := localRowMajorPrefix (lastIndex L) r) (v := lastSite L)
    (by rw [last_local_prefix]; simp) hh hj m ha he

end PEPSProofs.AmplitudeFinitePowers
