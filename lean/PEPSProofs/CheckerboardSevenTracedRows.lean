import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientAngular
import PEPSProofs.ReadoutDeletionEightDimerDimensionRows

/-! Leave-one-out identities for the physical rows of either endpoint. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder Kronecker Matrix MatrixOrder
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

variable {I : Type*} [Fintype I] {n : ℕ}

def deleteRow (i : Fin (n + 1)) (x : Sample (Fin (n + 1) × I)) :
    Sample (Fin n × I) :=
  WithLp.toLp 2 fun k ↦ x ((i.succAbove k.1.1, k.1.2), k.2)

theorem deleteRow_preserving (i : Fin (n + 1)) :
    MeasurePreserving (deleteRow (I := I) i) (law (Fin (n+1) × I)) (law (Fin n × I)) := by
  let E (k : ℕ) : Fin k × I ≃ Fin (Fintype.card I) × Fin k :=
    (Equiv.prodComm _ _).trans ((Fintype.equivFin I).prodCongr (Equiv.refl _))
  let R (x : Sample (Fin (Fintype.card I) × Fin (n+1))) : Sample (Fin (Fintype.card I) × Fin n) :=
    WithLp.toLp 2 fun k ↦ x ((k.1.1, i.succAbove k.1.2), k.2)
  have hR : MeasurePreserving R (law (Fin (Fintype.card I) × Fin (n+1)))
      (law (Fin (Fintype.card I) × Fin n)) :=
    restrictGaussian_measurePreserving _ i.succAboveEmb
  have h := (reindexSample_measurePreserving (E n).symm).comp
    (hR.comp (reindexSample_measurePreserving (E (n+1))))
  convert h using 1
  funext x
  ext k
  simp [deleteRow, R, reindexSample, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', E]

theorem matrix_leave (hn : 0 < n) (x : Sample (Fin (n + 1) × I)) :
    gaussianProbeMatrix x = ∑ i : Fin (n + 1), (n + 1 : ℝ)⁻¹ • gaussianProbeMatrix (deleteRow i x) := by
  ext u v
  let f (k : Fin (n+1)) := coordinate (k, u) x * conj (coordinate (k, v) x)
  have hc (i : Fin (n+1)) (k : Fin n) (l : I) :
      coordinate (k, l) (deleteRow i x) = coordinate (i.succAbove k, l) x := by
    simp only [coordinate_apply, deleteRow]
  simpa only [Matrix.sum_apply, Matrix.smul_apply, gaussianProbeMatrix_apply, gaussianSiteEntry,
    hc, f, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Nat.cast_add, Nat.cast_one, div_eq_inv_mul] using dimer_leaveOne_mean hn f

variable {K Y : Type*} [Fintype K] [MeasurableSpace Y]
  {a b : ℕ} {ν : Measure Y} {B : Y → Matrix K K ℂ}

abbrev Draw (K Y : Type*) [Fintype K] (a b : ℕ) :=
  (Sample (Fin b × Fin 7) × Y) × Sample (Fin a × (Fin 7 × K))

abbrev drawLaw (K : Type*) [Fintype K] (ν : Measure Y) (a b : ℕ) : Measure (Draw K Y a b) :=
  ((law (Fin b × Fin 7)).prod ν).prod (law (Fin a × (Fin 7 × K)))

/-- Move the independent white radius back into the covariance. This makes
the numerator linear in the empirical Gram matrix at either end. -/
def energy (B : Y → Matrix K K ℂ) (z : Draw K Y a b) : ℝ :=
  gaussianProbeTrace (gaussianProbeMatrix z.1.1 ⊗ₖ B z.1.2) z.2 / 7

theorem measurable_energy (hm : ∀ i j, Measurable (fun y ↦ B y i j)) :
    Measurable (energy (a := a) (b := b) B) := by
  refine (measurable_probeTrace_joint (a := a) (A := fun y : Sample (Fin b × Fin 7) × Y ↦
    gaussianProbeMatrix y.1 ⊗ₖ B y.2) ?_).div_const 7
  intro i j
  exact ((measurable_dimerProbeMatrix_entry i.1 j.1).comp measurable_fst).mul
    ((hm i.2 j.2).comp measurable_snd)

omit [MeasurableSpace Y] in
theorem energy_nonneg [DecidableEq K] (hb : ∀ y, (B y).PosSemidef) (z : Draw K Y a b) :
    0 ≤ energy B z := by
  have h := (gaussianProbeMatrix_posSemidef z.1.1).kronecker (hb z.1.2)
  exact div_nonneg (Complex.nonneg_iff.mp
    (h.trace_mul_nonneg (gaussianProbeMatrix_posSemidef z.2))).1 (by norm_num)

omit [MeasurableSpace Y] in
theorem black_mean (ha : 0 < a) (z : Draw K Y (a+1) b) :
    energy B z = ∑ i : Fin (a+1), (a+1 : ℝ)⁻¹ * energy B (z.1, deleteRow i z.2) := by
  unfold energy gaussianProbeTrace
  rw [matrix_leave ha z.2]
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sum,
    Complex.real_smul, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_div, mul_div_assoc]

omit [MeasurableSpace Y] in
theorem white_mean (hb : 0 < b) (z : Draw K Y a (b+1)) :
    energy B z = ∑ i : Fin (b+1), (b+1 : ℝ)⁻¹ * energy B ((deleteRow i z.1.1, z.1.2), z.2) := by
  have h : gaussianProbeMatrix z.1.1 ⊗ₖ B z.1.2 =
      ∑ i : Fin (b+1), (b+1 : ℝ)⁻¹ • (gaussianProbeMatrix (deleteRow i z.1.1) ⊗ₖ B z.1.2) := by
    rw [matrix_leave hb z.1.1]
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Finset.sum_mul,
      smul_mul_assoc]
  unfold energy gaussianProbeTrace
  rw [h]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sum,
    Complex.real_smul, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_div, mul_div_assoc]

def moment (ν : Measure Y) (B : Y → Matrix K K ℂ) (r : ℝ) (a b : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, readoutInverseEnergy r (energy B z) ∂drawLaw K ν a b

variable [DecidableEq K] [SFinite ν] {r : ℝ}

theorem black_succ (hm : ∀ i j, Measurable (fun y ↦ B y i j)) (hp : ∀ y, (B y).PosSemidef)
    (hr : 1 ≤ r) (ha : 0 < a) :
    moment ν B r (a+1) b ≤ moment ν B r a b := by
  let e (i : Fin (a+1)) (z : Draw K Y (a+1) b) := (z.1, deleteRow i z.2)
  have he (i : Fin (a+1)) : MeasurePreserving (e i) (drawLaw K ν (a+1) b) (drawLaw K ν a b) :=
    (MeasurePreserving.id _).prod (deleteRow_preserving i)
  refine le_of_le_of_eq (lintegral_mono fun z ↦ ?_) (dimer_lintegral_uniform_marginal e he
    (fun z ↦ readoutInverseEnergy r (energy B z)) ((measurable_readoutInverseEnergy r).comp (measurable_energy hm)))
  rw [black_mean ha]
  exact readoutInverseEnergy_finset_jensen hr _ _ (fun _ ↦ by positivity) (dimerUniformWeight_sum a)
    (fun _ ↦ energy_nonneg hp _)

theorem white_succ (hm : ∀ i j, Measurable (fun y ↦ B y i j)) (hp : ∀ y, (B y).PosSemidef)
    (hr : 1 ≤ r) (hb : 0 < b) :
    moment ν B r a (b+1) ≤ moment ν B r a b := by
  let e (i : Fin (b+1)) (z : Draw K Y a (b+1)) := ((deleteRow i z.1.1, z.1.2), z.2)
  have he (i : Fin (b+1)) : MeasurePreserving (e i) (drawLaw K ν a (b+1)) (drawLaw K ν a b) :=
    ((deleteRow_preserving i).prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _)
  refine le_of_le_of_eq (lintegral_mono fun z ↦ ?_) (dimer_lintegral_uniform_marginal e he
    (fun z ↦ readoutInverseEnergy r (energy B z)) ((measurable_readoutInverseEnergy r).comp (measurable_energy hm)))
  rw [white_mean hb]
  exact readoutInverseEnergy_finset_jensen hr _ _ (fun _ ↦ by positivity) (dimerUniformWeight_sum b)
    (fun _ ↦ energy_nonneg hp _)

/-- The other legs may have an arbitrary jointly distributed positive covariance. -/
theorem moment_mono {a₀ b₀ : ℕ} (hm : ∀ i j, Measurable (fun y ↦ B y i j))
    (hp : ∀ y, (B y).PosSemidef) (hr : 1 ≤ r)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
    moment ν B r a b ≤ moment ν B r a₀ b₀ := by
  refine le_trans (b := moment ν B r a₀ b) ?_ ?_
  · induction ha with
    | refl => exact le_rfl
    | step h ih => exact (black_succ hm hp hr (ha₀.trans_le h)).trans ih
  · induction hb with
    | refl => exact le_rfl
    | step h ih => exact (white_succ hm hp hr (hb₀.trans_le h)).trans ih

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
