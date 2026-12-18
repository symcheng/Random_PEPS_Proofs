import PEPSProofs.CheckerboardSevenOpenMoment
import PEPSProofs.CheckerboardSevenRetainedFactor

/-! Rotation of the joint physical and marked indices preserves all other slice weights. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]

/-- B labels the other outgoing edges of this block. J contains its remaining
purification. The physical and marked indices are rotated as one space. -/
abbrev Bundle (B J : Type*) (D : ℕ) := Input B (J × Leg D)

def strand (ψ : Bundle B J D) (b : B) (j : J) : EuclideanSpace ℂ (Leg D) :=
  WithLp.toLp 2 fun i ↦ ψ (b, j, i)

def spin (U : Rotation D) (ψ : Bundle B J D) : Input (B × Fin D) (Fin 2 × J) :=
  WithLp.toLp 2 fun t ↦ starAction U (strand ψ t.1.1 t.2.2) (t.2.1, t.1.2)

theorem spin_norm (U : Rotation D) (ψ : Bundle B J D) : ‖spin U ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, spin, PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h (j : J) := EuclideanSpace.norm_sq_eq (starAction U (strand ψ b j))
  simp only [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    strand] at h
  simp_rw [h]
  simp only [strand]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset J))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [Fintype B] [Fintype J] in
theorem strand_smul (a : ℝ) (ψ : Bundle B J D) (b : B) (j : J) :
    strand (a • ψ) b j = a • strand ψ b j := by
  rfl

omit [Fintype B] [Fintype J] in
theorem spin_smul (U : Rotation D) (a : ℝ) (ψ : Bundle B J D) :
    spin U (a • ψ) = a • spin U ψ := by
  ext t
  simp only [spin, PiLp.toLp_apply, strand_smul, map_smul, PiLp.smul_apply]

omit [Fintype B] [Fintype J] in
theorem spin_part (U : Rotation D) (f : B → I) (i : I) (ψ : Bundle B J D) :
    spin U (part f i ψ) = part (fun p ↦ f p.1) i (spin U ψ) := by
  have he (b : B) (j : J) :
      strand (part f i ψ) b j = if f b = i then strand ψ b j else 0 := by
    ext t
    split <;> simp_all [strand, part]
  ext ⟨⟨b,d⟩,p,j⟩
  change starAction U (strand (part f i ψ) b j) (p, d) =
    if f b = i then starAction U (strand ψ b j) (p, d) else 0
  rw [he]
  split <;> simp

theorem spin_weight (U : Rotation D) (f : B → I) (ψ : Bundle B J D) (i : I) :
    weight (fun p ↦ f p.1) (spin U ψ) i = weight f ψ i := by
  rw [weight, ← spin_part, spin_norm, weight]

theorem spin_slice (U : Rotation D) (f : B → I) (ψ : Bundle B J D) (i : I) :
    slice (fun p ↦ f p.1) (spin U ψ) i = spin U (slice f ψ i) := by
  rw [slice, ← spin_part, spin_norm, slice, spin_smul]

omit [Fintype B] [Fintype J] in
theorem strand_continuous (b : B) (j : J) :
    Continuous (fun ψ : Bundle B J D ↦ strand ψ b j) := by
  unfold strand
  apply (PiLp.continuous_toLp 2 (fun _ : Leg D ↦ ℂ)).comp
  exact continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (b, j, i)

omit [Fintype B] [Fintype J] in
theorem rotated_strand (b : B) (j : J) :
    Continuous (fun t : Rotation D × Bundle B J D ↦ starAction t.1 (strand t.2 b j)) := by
  let g : Rotation D × Bundle B J D → Rotation D × EuclideanSpace ℂ (Leg D) :=
    fun t ↦ (t.1, strand t.2 b j)
  have hg : Continuous g := continuous_fst.prodMk ((strand_continuous b j).comp continuous_snd)
  change Continuous ((fun y : unitaryGroup (Leg D) ℂ × EuclideanSpace ℂ (Leg D) ↦
    starAction y.1 y.2) ∘ g)
  exact (continuous_readoutStarAction (ι := Leg D)).comp hg

omit [Fintype B] [Fintype J] in
theorem continuous_spin :
    Continuous (fun t : Rotation D × Bundle B J D ↦ spin t.1 t.2) := by
  unfold spin
  apply (PiLp.continuous_toLp 2 (fun _ : (B × Fin D) × (Fin 2 × J) ↦ ℂ)).comp
  apply continuous_pi
  intro x
  exact (PiLp.continuous_apply 2 (fun _ : Leg D ↦ ℂ) (x.2.1, x.1.2)).comp
    (rotated_strand x.1.1 x.2.2)

end PEPSProofs.ReadoutBorn.SevenBoundary
