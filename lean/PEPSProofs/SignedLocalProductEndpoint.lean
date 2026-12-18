import PEPSProofs.ReadoutClosedRows
import PEPSProofs.SignedLocalProductTemplate
import PEPSProofs.SignedLocalProductTransfer

/-! The endpoint sign symmetry on the original independent Gaussian
samples of the native torus. No coordinate outside a chosen site moves. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory QICLean.ComplexGaussian
open ReadoutBorn (reindexSample reindexSample_measurePreserving coordinate_reindexSample)
open TNLean.PEPS (TorusVertex)

noncomputable section

def endpointBall (left sign : Bool) (ρ : ℝ) : Set (Sample TubeIndex) :=
  {ω | endpointError left sign (fun i ↦ coordinate i ω) ≤ ρ}

theorem measurableSet_endpointBall (left sign : Bool) (ρ : ℝ) :
    MeasurableSet (endpointBall left sign ρ) := by
  refine measurableSet_le ?_ measurable_const
  unfold endpointError
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  unfold coordinate linearField realField
  fun_prop

/-- The exact swap of the occupied coordinates exchanges the two
Frobenius balls for each of the two orientations of the wire. -/
theorem flip_preimage (left sign : Bool) (ρ : ℝ) :
    reindexSample (flipIndex left) ⁻¹' endpointBall left (!sign) ρ =
      endpointBall left sign ρ := by
  ext ω
  simp only [endpointBall, Set.mem_preimage, Set.mem_ofPred_eq, coordinate_reindexSample]
  rw [endpointError_flip left sign (fun i ↦ coordinate i ω)]

theorem endpointBall_eq_mass (left sign : Bool) (ρ : ℝ) :
    law TubeIndex (endpointBall left sign ρ) = law TubeIndex (endpointBall left (!sign) ρ) := by
  rw [← flip_preimage left sign ρ]
  exact (reindexSample_measurePreserving _).measure_preimage
    (measurableSet_endpointBall _ _ _).nullMeasurableSet

/-- Any fixed pattern of entry permutations preserves the joint law. -/
def permuteSites {L : ℕ} (σ : TorusVertex L L → Equiv.Perm TubeIndex)
    (ω : nativeTorusSamples L 2 2) : nativeTorusSamples L 2 2 :=
  fun v ↦ reindexSample (σ v) (ω v)

theorem permuteSites_preserving {L : ℕ} [NeZero L]
    (σ : TorusVertex L L → Equiv.Perm TubeIndex) :
    MeasurePreserving (permuteSites σ) (nativeTorusLaw L 2 2) (nativeTorusLaw L 2 2) :=
  measurePreserving_pi (fun _ : TorusVertex L L ↦ law TubeIndex) (fun _ ↦ law TubeIndex)
    (f := fun v ↦ reindexSample (σ v)) (fun v ↦ reindexSample_measurePreserving (σ v))

theorem permuteSites_entry {L : ℕ} [NeZero L]
    (σ : TorusVertex L L → Equiv.Perm TubeIndex) (ω : nativeTorusSamples L 2 2)
    (v : TorusVertex L L) (s : Fin 2) (i : TorusLegs (Fin 2)) :
    nativeTorusGaussianRows (permuteSites σ ω) v s i = coordinate ((σ v).symm (s,i)) (ω v) :=
  coordinate_reindexSample _ _ _

end

end PEPSProofs.SignedLocalProduct
