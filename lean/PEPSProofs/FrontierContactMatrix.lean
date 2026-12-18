import PEPSProofs.FrontierRootNumbering
import PEPSProofs.GaussianDeletionMatrix
import PEPSProofs.FrontierExteriorCoordinates
import PEPSProofs.FrontierCharges
import PEPSProofs.FrontierGaussianReadout

/-! The matrix part of the local contact estimate on the actual PEPS cut. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive.Cut

open FrontierMatrixSectors FrontierParseval

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

section SpectatorReadout

variable {I O S : Type*} [Fintype I] [Fintype O] [Fintype S]

private theorem readRight_eq_sum_slices {X : Type*} (K : Matrix (X × S) (X × S) ℂ) (F : Matrix S S ℂ) :
    readRight K F = ∑ r : S, ∑ s : S, F s r • Matrix.bipartiteSlice K r s := by
  ext i j
  simp only [readRight_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.bipartiteSlice, smul_eq_mul, mul_comm]

omit [Fintype I] [Fintype O] in
/-- Pull the trace coordinate of a spectator through the root's linear
channel. Both expressions operate on the same incoming matrix. -/
theorem readRight_tensorMapId (L : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) (K : Matrix (I × S) (I × S) ℂ)
    (F : Matrix S S ℂ) : readRight (Matrix.tensorMapId L K) F = L (readRight K F) := by
  rw [readRight_eq_sum_slices, readRight_eq_sum_slices, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  rfl

/-- Pair a matrix against the product of its root and spectator observables. -/
theorem trace_tensor_observable (K : Matrix (O × S) (O × S) ℂ) (H : Matrix O O ℂ) (F : Matrix S S ℂ) :
    (K * (H ⊗ₖ F)).trace = (readRight K F * H).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, readRight_apply]
  refine Fintype.sum_congr _ _ fun o => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun q => ?_
  simp only [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun r => Fintype.sum_congr _ _ fun s => ?_
  change K (o, r) (q, s) * (H q o * F s r) = K (o, r) (q, s) * F s r * H q o
  ring

omit [Fintype I] in
/-- Root-and-spectator coordinate of the actual linear root output. -/
theorem trace_tensorMapId_observable (L : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ)
    (K : Matrix (I × S) (I × S) ℂ) (H : Matrix O O ℂ) (F : Matrix S S ℂ) :
    (Matrix.tensorMapId L K * (H ⊗ₖ F)).trace = (L (readRight K F) * H).trace := by
  rw [trace_tensor_observable, readRight_tensorMapId]

omit [Fintype I] in
theorem trace_tensorMapId_eq_partialTrace [DecidableEq O] [DecidableEq S]
    (L : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) (K : Matrix (I × S) (I × S) ℂ) :
    (Matrix.tensorMapId L K).trace = (L (Matrix.partialTraceRight K)).trace := by
  simpa only [Matrix.one_kronecker_one, Matrix.mul_one, readRight_one] using
    trace_tensorMapId_observable L K (1 : Matrix O O ℂ) (1 : Matrix S S ℂ)

end SpectatorReadout

section GaussianContact

variable {I S Λ : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype Λ]

private def gaussianBathIndex (a b : ℕ) : Fin b × Fin a ≃ Fin (a * b) :=
  (Equiv.prodComm (Fin b) (Fin a)).trans finProdFinEquiv

/-- Gaussian root rows with the exposed label first and the bath label
second, in the normalization of the deletion estimate. -/
def gaussianBathRows {a b : ℕ} (g : Sample (Fin (a * b) × I)) : Matrix (Fin b × Fin a) I ℂ :=
  (Real.sqrt (a * b : ℕ))⁻¹ • (deletionGaussianRows g).submatrix (gaussianBathIndex a b) id

omit [DecidableEq I] in
private theorem gaussianBathRows_gram {a b : ℕ} (hk : 0 < a * b) (K : Matrix I I ℂ)
    (g : Sample (Fin (a * b) × I)) :
    gaussianBathRows g * K * (gaussianBathRows g)ᴴ =
      (deletionRowOutput K g).submatrix (gaussianBathIndex a b) (gaussianBathIndex a b) := by
  let k := a * b
  let e := gaussianBathIndex a b
  let G := deletionGaussianRows g
  let s := (Real.sqrt k)⁻¹
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs : s * s = (k : ℝ)⁻¹ := by
    unfold s
    rw [← mul_inv, Real.mul_self_sqrt hk'.le]
  change (s • G.submatrix e id) * K * (s • G.submatrix e id)ᴴ = ((k : ℝ)⁻¹ • (G * K * Gᴴ)).submatrix e e
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  congr 1

omit [DecidableEq I] in
theorem trace_gaussianBathRows_pairing {a b : ℕ} (hk : 0 < a * b) (K : Matrix I I ℂ)
    (g : Sample (Fin (a * b) × I)) (H : Matrix (Fin b) (Fin b) ℂ) :
    (bathChannel (gaussianBathRows g) K * H).trace =
      (deletionRowOutput K g * FrontierHaar.bathLift a H).trace := by
  change (Matrix.partialTraceRight (gaussianBathRows g * K * (gaussianBathRows g)ᴴ) * H).trace = _
  rw [gaussianBathRows_gram hk K g, Matrix.trace_partialTraceRight_mul]
  let e := gaussianBathIndex a b
  have hLift : (FrontierHaar.bathLift a H).submatrix e e = H ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    change ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ H)
      (finProdFinEquiv.symm (finProdFinEquiv (r,i))) (finProdFinEquiv.symm (finProdFinEquiv (s,j))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact mul_comm _ _
  rw [← hLift, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

omit [DecidableEq I] in
private theorem deletionRowOutput_trace_eq_probe {k : ℕ} (T : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    (deletionRowOutput T g).trace = (Tᵀ * gaussianProbeMatrix g).trace := by
  have h := deletionRowOutput_pairing (1 : Matrix (Fin k) (Fin k) ℂ) T g
  have hCoeff : deletionRowCoefficient (fun r : Fin k × Fin k => (1 : Matrix (Fin k) (Fin k) ℂ) r.2 r.1)
      (fun j : I × I => T j.1 j.2) =
      deletionRowCoefficient (fun r : Fin k × Fin k => if r.1 = r.2 then 1 else 0)
        (fun j : I × I => Tᵀ j.2 j.1) := by
    funext j
    simp only [deletionRowCoefficient, Matrix.one_apply, Matrix.transpose_apply, eq_comm]
  rw [hCoeff, Matrix.mul_one] at h
  exact h.symm.trans (deletionScalarQuadratic_eq_trace_probe Tᵀ g)

omit [DecidableEq I] in
/-- The actual scalar normalization of the local channel in the numbered
Gaussian rows is precisely the covariance trace for the fresh marginal. -/
theorem trace_gaussianBathRows_tensorMap {a b : ℕ} (hk : 0 < a * b)
    (T : Matrix (I × S) (I × S) ℂ) (g : Sample (Fin (a * b) × I)) :
    (Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re =
      gaussianProbeTrace (Matrix.partialTraceRight T)ᵀ g := by
  rw [trace_tensorMapId_eq_partialTrace, ← Matrix.mul_one (bathChannel (gaussianBathRows g) (Matrix.partialTraceRight T)),
    trace_gaussianBathRows_pairing hk]
  have hLift : FrontierHaar.bathLift a (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
    rw [FrontierHaar.bathLift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [hLift, Matrix.mul_one, deletionRowOutput_trace_eq_probe, gaussianProbeTrace]

/-- The conditional A charge with arbitrary spectator trace coordinates. The
incoming insertion, density denominator, and spectator observables are fixed
while taking the Gaussian expectation. -/
theorem conditional_contact_matrix_charge_at (D a o : ℕ) [NeZero D] (ho : 0 < o) (hk : 2 < a * D ^ o)
    (X T : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) (hTrace : T.trace = 1)
    (F : Λ → Matrix S S ℂ) :
    let k := a * D ^ o
    let H := fun j : Fin o → (FrontierTracelessBasis.Direction D) => FrontierTracelessBasis.numberedObservable j
    let f := fun g : Sample (Fin k × I) => ∑ q : (Fin o → (FrontierTracelessBasis.Direction D)) × Λ,
      Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X * (H q.1 ⊗ₖ F q.2)).trace /
        ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) *
        ∑ l : Λ, ‖readRight X (F l)‖ ^ 2 := by
  intro k H f
  have hk₀ : 0 < a * D ^ o := Nat.zero_lt_of_lt hk
  have hTraceP : (Matrix.partialTraceRight T).trace = 1 := by rw [Matrix.trace_partialTraceRight, hTrace]
  have h := deletion_matrix_integral (D := D) ho hk (fun l => readRight X (F l))
    (Matrix.partialTraceRight T) hT.partialTraceRight hTraceP
  simpa only [f, H, trace_tensorMapId_observable, trace_gaussianBathRows_pairing hk₀,
    trace_gaussianBathRows_tensorMap hk₀, Matrix.frobenius_norm_sq_eq_sum,
    Fintype.sum_prod_type, Complex.normSq_eq_norm_sq] using h

theorem conditional_contact_matrix_charge (a o : ℕ) (ho : 0 < o) (hk : 2 < a * 5 ^ o)
    (X T : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) (hTrace : T.trace = 1)
    (F : Λ → Matrix S S ℂ) :
    let k := a * 5 ^ o
    let H := fun j : Fin o → FrontierFiveBasis.Direction => FrontierFiveBasis.numberedObservable j
    let f := fun g : Sample (Fin k × I) => ∑ q : (Fin o → FrontierFiveBasis.Direction) × Λ,
      Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X * (H q.1 ⊗ₖ F q.2)).trace /
        ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / 25) ^ o / (a : ℝ)) *
        ∑ l : Λ, ‖readRight X (F l)‖ ^ 2 := by
  intro k H f
  rw [show (1 - 1 / 25 : ℝ) = 1 - 1 / ((5 : ℕ) : ℝ) ^ 2 by norm_num]
  exact conditional_contact_matrix_charge_at 5 a o ho hk X T hT hTrace F

end GaussianContact

section ContactAverage

variable {Ω I S Λ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
variable [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype Λ]

/-- Average the conditional matrix charge over the common exterior sample.
The same root draw is used for the matrix insertion and its normalizer. -/
theorem integral_contact_matrix_charge_at (D a o : ℕ) [NeZero D] (ho : 0 < o) (hk : 2 < a * D ^ o)
    (X T : Ω → Matrix (I × S) (I × S) ℂ) (F : Λ → Matrix S S ℂ)
    (hPos : ∀ᵐ x ∂μ, (T x).PosSemidef) (hTrace : ∀ᵐ x ∂μ, (T x).trace = 1)
    (hMass : Integrable (fun x => ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2) μ)
    (hMeas : let k := a * D ^ o
      AEStronglyMeasurable (fun q : Ω × Sample (Fin k × I) =>
        ∑ s : (Fin o → (FrontierTracelessBasis.Direction D)) × Λ,
          Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (X q.1) *
            (FrontierTracelessBasis.numberedObservable s.1 ⊗ₖ F s.2)).trace /
              ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (T q.1)).trace.re : ℂ)))
        (μ.prod (law (Fin k × I)))) :
    let k := a * D ^ o
    let f := fun q : Ω × Sample (Fin k × I) => ∑ s : (Fin o → (FrontierTracelessBasis.Direction D)) × Λ,
      Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (X q.1) *
        (FrontierTracelessBasis.numberedObservable s.1 ⊗ₖ F s.2)).trace /
          ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (T q.1)).trace.re : ℂ))
    Integrable f (μ.prod (law (Fin k × I))) ∧
      (∫ q, f q ∂(μ.prod (law (Fin k × I)))) ≤
        (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) *
          ∫ x, ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2 ∂μ := by
  intro k f
  let ν := law (Fin k × I)
  let A := (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ))
  have hf₀ (x : Ω) (g : Sample (Fin k × I)) : 0 ≤ f (x,g) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hSlice : ∀ᵐ x ∂μ, Integrable (fun g => f (x,g)) ν ∧
      (∫ g, f (x,g) ∂ν) ≤ A * ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2 := by
    filter_upwards [hPos, hTrace] with x hx hx'
    exact conditional_contact_matrix_charge_at D a o ho hk (X x) (T x) hx hx' F
  have hAvgNorm : Integrable (fun x => ∫ g, ‖f (x,g)‖ ∂ν) μ := by
    apply (hMass.const_mul A).mono' hMeas.norm.integral_prod_right'
    filter_upwards [hSlice] with x hx
    change ‖(∫ g, ‖f (x,g)‖ ∂ν)‖ ≤ A * ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2
    simp_rw [Real.norm_of_nonneg (hf₀ x _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hf₀ x))]
    exact hx.2
  have hInt : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hMeas).mpr ⟨hSlice.mono fun x hx => hx.1, hAvgNorm⟩
  refine ⟨hInt, ?_⟩
  calc
    _ = ∫ x, ∫ g, f (x,g) ∂ν ∂μ := integral_prod f hInt
    _ ≤ ∫ x, A * ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2 ∂μ :=
      integral_mono_ae hInt.integral_prod_left (hMass.const_mul A) (hSlice.mono fun x hx => hx.2)
    _ = _ := integral_const_mul _ _

theorem integral_contact_matrix_charge (a o : ℕ) (ho : 0 < o) (hk : 2 < a * 5 ^ o)
    (X T : Ω → Matrix (I × S) (I × S) ℂ) (F : Λ → Matrix S S ℂ)
    (hPos : ∀ᵐ x ∂μ, (T x).PosSemidef) (hTrace : ∀ᵐ x ∂μ, (T x).trace = 1)
    (hMass : Integrable (fun x => ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2) μ)
    (hMeas : let k := a * 5 ^ o
      AEStronglyMeasurable (fun q : Ω × Sample (Fin k × I) =>
        ∑ s : (Fin o → FrontierFiveBasis.Direction) × Λ,
          Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (X q.1) *
            (FrontierFiveBasis.numberedObservable s.1 ⊗ₖ F s.2)).trace /
              ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (T q.1)).trace.re : ℂ)))
        (μ.prod (law (Fin k × I)))) :
    let k := a * 5 ^ o
    let f := fun q : Ω × Sample (Fin k × I) => ∑ s : (Fin o → FrontierFiveBasis.Direction) × Λ,
      Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (X q.1) *
        (FrontierFiveBasis.numberedObservable s.1 ⊗ₖ F s.2)).trace /
          ((Matrix.tensorMapId (bathChannel (gaussianBathRows q.2)) (T q.1)).trace.re : ℂ))
    Integrable f (μ.prod (law (Fin k × I))) ∧
      (∫ q, f q ∂(μ.prod (law (Fin k × I)))) ≤
        (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / 25) ^ o / (a : ℝ)) *
          ∫ x, ∑ l : Λ, ‖readRight (X x) (F l)‖ ^ 2 ∂μ := by
  intro k f
  rw [show (1 - 1 / 25 : ℝ) = 1 - 1 / ((5 : ℕ) : ℝ) ^ 2 by norm_num]
  exact integral_contact_matrix_charge_at 5 a o ho hk X T F hPos hTrace hMass hMeas

end ContactAverage

section FreshSectors

variable {S Λ : Type*} [Fintype S] [Fintype Λ]

open FrontierTracelessBasis (Direction observable)

private abbrev contactLeg (D : ℕ) := @FrontierParseval.legObservable D

theorem sectorObservable_entries (n : ℕ) (choose : Fin n → Bool) (j : ∀ i, LegDirection 5 (choose i))
    (r s : Register 5 n) : sectorObservable n choose j r s =
      ∏ i : Fin n, contactLeg 5 (choose i) (j i) (registerLabels n r i) (registerLabels n s i) :=
  FrontierParseval.sectorObservable_entries n choose j r s

/-- With no residual spectator register, the sector coordinates are
ordinary complex trace pairings with mixed-sector observables. -/
theorem projectedMarginalSquared_eq_scalarCoordinates [NeZero D] (n : ℕ) (X : Matrix (Register D n) (Register D n) ℂ)
    (choose : Fin n → Bool) :
    projectedMarginalSquared n Unit (X.submatrix (Equiv.uniqueProd (Register D n) Unit)
      (Equiv.uniqueProd (Register D n) Unit)) choose =
      ∑ j : (∀ i, LegDirection D (choose i)), ‖(X * sectorObservable n choose j).trace‖ ^ 2 := by
  rw [projectedMarginalSquared_eq_coordinates]
  refine Fintype.sum_congr _ _ fun j => ?_
  simp only [Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_unique]
  rfl

private def splitContactLegLabels {m n : ℕ} {R : Type*} (e : Fin m ⊕ R ≃ Fin n)
    (choose : Fin n → Bool) (h : ∀ r : R, choose (e (Sum.inr r)) = true) :
    ((i : Fin n) → LegDirection D (choose i)) ≃
      ((i : Fin m) → LegDirection D (choose (e (Sum.inl i)))) × (R → (Direction D)) :=
  ((Equiv.piCongrLeft (fun i => LegDirection D (choose i)) e).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => LegDirection D (choose (e i))))).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun r => Equiv.cast (congrArg (LegDirection D) (h r))))

private def splitContactIndex {m n : ℕ} {R : Type*} (e : Fin m ⊕ R ≃ Fin n) :
    Register D n ≃ Register D m × (R → Fin D) :=
  ((registerLabels n).trans (Equiv.arrowCongr e.symm (Equiv.refl (Fin D)))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((registerLabels m).symm.prodCongr (Equiv.refl _)))

private theorem contactLeg_eq_observable {b : Bool} (h : b = true) (j : LegDirection D b) :
    contactLeg D b j = observable (cast (congrArg (LegDirection D) h) j) := by
  subst b
  rfl

/-- Under a split of the exposed legs, a mixed full-sector observable is
the tensor product of its fresh mixed and old spectator traceless factors. -/
theorem sectorObservable_contact_split {m n : ℕ} {R : Type*} [Fintype R] (e : Fin m ⊕ R ≃ Fin n)
    (choose : Fin n → Bool) (h : ∀ r : R, choose (e (Sum.inr r)) = true)
    (j : (i : Fin n) → LegDirection D (choose i)) :
    let J := splitContactLegLabels e choose h j
    let d := splitContactIndex (D := D) e
    sectorObservable n choose j =
      ((sectorObservable m (fun i => choose (e (Sum.inl i))) J.1) ⊗ₖ indexedObservable J.2).submatrix d d := by
  intro J d
  ext r s
  change sectorObservable n choose j r s =
    sectorObservable m (fun i => choose (e (Sum.inl i))) J.1 (d r).1 (d s).1 * indexedObservable J.2 (d r).2 (d s).2
  simp only [FrontierParseval.sectorObservable_entries, indexedObservable]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun i _ => ?_
    change contactLeg D (choose (e (Sum.inl i))) (j (e (Sum.inl i))) (registerLabels n r (e (Sum.inl i)))
      (registerLabels n s (e (Sum.inl i))) =
        contactLeg D (choose (e (Sum.inl i))) (j (e (Sum.inl i)))
          (registerLabels m ((registerLabels m).symm (fun k => registerLabels n r (e (Sum.inl k)))) i)
          (registerLabels m ((registerLabels m).symm (fun k => registerLabels n s (e (Sum.inl k)))) i)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact congrFun (congrFun (contactLeg_eq_observable (h i) (j (e (Sum.inr i)))) _) _

/-- Keeping every spectator in a sector is exactly the sum over its
traceless product readouts of the corresponding fresh-sector mass. -/
theorem projectedMarginalSquared_contact_split [NeZero D] {m n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin m ⊕ R ≃ Fin n) (choose : Fin n → Bool)
    (h : ∀ r : R, choose (e (Sum.inr r)) = true)
    (X : Matrix (Register D m × (R → Fin D)) (Register D m × (R → Fin D)) ℂ) :
    let d := (Equiv.uniqueProd (Register D n) Unit).trans (splitContactIndex (D := D) e)
    let f := Equiv.uniqueProd (Register D m) Unit
    projectedMarginalSquared n Unit (X.submatrix d d) choose =
      ∑ r : R → (Direction D), projectedMarginalSquared m Unit
        ((readRight X (indexedObservable r)).submatrix f f) (fun i => choose (e (Sum.inl i))) := by
  intro d f
  let eL := splitContactLegLabels (D := D) e choose h
  let eI := splitContactIndex (D := D) e
  let b := fun i : Fin m => choose (e (Sum.inl i))
  change projectedMarginalSquared n Unit
    ((X.submatrix eI eI).submatrix (Equiv.uniqueProd (Register D n) Unit) (Equiv.uniqueProd (Register D n) Unit)) choose =
      ∑ r : R → (Direction D), projectedMarginalSquared m Unit ((readRight X (indexedObservable r)).submatrix
        (Equiv.uniqueProd (Register D m) Unit) (Equiv.uniqueProd (Register D m) Unit)) b
  simp_rw [projectedMarginalSquared_eq_scalarCoordinates]
  rw [← eL.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun k => ?_
  have hJ : eL (eL.symm (k,j)) = (k,j) := eL.apply_symm_apply _
  have hO := sectorObservable_contact_split e choose h (eL.symm (k,j))
  change sectorObservable n choose (eL.symm (k,j)) =
    (sectorObservable m b (eL (eL.symm (k,j))).1 ⊗ₖ indexedObservable (eL (eL.symm (k,j))).2).submatrix eI eI at hO
  rw [hJ] at hO
  rw [hO, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv, trace_tensor_observable]

private theorem omittedCount_contact_split {m n : ℕ} {R : Type*} (e : Fin m ⊕ R ≃ Fin n)
    (choose : Fin n → Bool) (h : ∀ r : R, choose (e (Sum.inr r)) = true) :
    omittedCount choose = omittedCount (fun i => choose (e (Sum.inl i))) := by
  let i : Fin m ↪ Fin n := (Function.Embedding.inl : Fin m ↪ Fin m ⊕ R).trans e.toEmbedding
  have hi : (Finset.univ.filter (fun j => choose (e (Sum.inl j)) = false)).map i =
      Finset.univ.filter (fun j => choose j = false) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, i,
      Function.Embedding.trans_apply, Function.Embedding.inl_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact hk
    · intro hj
      obtain ⟨k,rfl⟩ := e.surjective j
      rcases k with k | k
      · exact ⟨k,hj,rfl⟩
      · simp [h k] at hj
  unfold omittedCount
  rw [← hi, Finset.card_map]

/-- Read the old spectator coordinate and then trace an omitted fresh label,
or perform the same two contractions in the other order. -/
theorem readRight_marginalFresh {I P Q : Type*} [Fintype Q]
    (e : P × Q → I) (X : Matrix (I × S) (I × S) ℂ) (F : Matrix S S ℂ) :
    let u := fun r : (P × S) × Q => (e (r.1.1, r.2), r.1.2)
    readRight (Matrix.partialTraceRight (X.submatrix u u)) F =
      Matrix.partialTraceRight ((readRight X F).submatrix e e) := by
  intro u
  ext i j
  simp only [readRight_apply, Matrix.partialTraceRight_apply, Matrix.submatrix_apply, u, Finset.sum_mul]
  let h (r s : S) (q : Q) := X (e (i,q), r) (e (j,q), s) * F s r
  change (∑ r, ∑ s, ∑ q, h r s q) = ∑ q, ∑ r, ∑ s, h r s q
  calc
    _ = ∑ r, ∑ q, ∑ s, h r s q := Fintype.sum_congr _ _ fun _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem readRight_reindex_fresh {I J : Type*} (e : J ≃ I)
    (X : Matrix (I × S) (I × S) ℂ) (F : Matrix S S ℂ) :
    let d := e.prodCongr (Equiv.refl S)
    readRight (X.submatrix d d) F = (readRight X F).submatrix e e := by
  intro d
  ext i j
  simp only [readRight_apply, Matrix.submatrix_apply, d, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

/-- The remaining Hilbert–Schmidt mass after selecting the old spectator
observables is the sum over every fresh-input sector, including the exact
`1/D` factor per omitted fresh leg. -/
theorem sum_readRight_fresh_sectors [NeZero D] (n : ℕ) (X : Matrix (Register D n × S) (Register D n × S) ℂ)
    (F : Λ → Matrix S S ℂ) :
    let e := Equiv.uniqueProd (Register D n) Unit
    (∑ l : Λ, ‖readRight X (F l)‖ ^ 2) = ∑ choose : Fin n → Bool, (1 / (D : ℝ)) ^ omittedCount choose *
      ∑ l : Λ, projectedMarginalSquared n Unit ((readRight X (F l)).submatrix e e) choose := by
  intro e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun l => ?_
  simpa only [sectorSquared_eq_projMarginal, Matrix.frobenius_norm_submatrix_equiv] using
    (sum_sectorSquared_eq n ((readRight X (F l)).submatrix e e)).symm

end FreshSectors

section NumberedRoot

private abbrev SelectedRootRows (c : Cut G) (x : V) (D p : ℕ) :=
  (c.RootSelectedEdge x → Fin D) × ((c.RootTracedEdge x → Fin D) × Fin p)

private abbrev FreshConfig (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D

/-- The real isometry from the original native site sample to a numbered
root Gaussian, preserving the original draw at every entry. -/
def numberedContactSample {k : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (rows : Fin k ≃ SelectedRootRows c x D p) :
    gaussianGraphSiteSample G D p x ≃ₗᵢ[ℝ] Sample (Fin k × FreshConfig c x D) :=
  let e := (rows.prodCongr (Equiv.refl (FreshConfig c x D))).trans (c.selectedRootSampleIndex x hx)
  (c.endpointSampleIsometry ⟨x,hx⟩).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((e.prodCongr (Equiv.refl (Fin 2))).symm))

theorem numberedContactSample_measurePreserving {k : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (rows : Fin k ≃ SelectedRootRows c x D p) :
    MeasurePreserving (c.numberedContactSample x hx rows) (gaussianGraphSiteLaw G D p x)
      (law (Fin k × FreshConfig c x D)) :=
  ⟨(c.numberedContactSample x hx rows).continuous.measurable, stdGaussian_map _⟩

/-- Numbering the root Gaussian also preserves its independence from the
exterior sample that determines both incoming cut states. -/
theorem numberedContactSample_independent {k : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (rows : Fin k ≃ SelectedRootRows c x D p) :
    MeasurePreserving (fun z : gaussianGraphSamples G D p =>
      ((gaussianGraphSplit G D p x z).1, c.numberedContactSample x hx rows (z x)))
      (gaussianGraphLaw G D p) ((gaussianGraphOutsideLaw G D p x).prod (law (Fin k × FreshConfig c x D))) :=
  ((MeasurePreserving.id (gaussianGraphOutsideLaw G D p x)).prod
    (c.numberedContactSample_measurePreserving x hx rows)).comp (gaussianGraphSplit_measurePreserving x)

private theorem numberedContactSample_coordinate {k : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (rows : Fin k ≃ SelectedRootRows c x D p) (z : gaussianGraphSiteSample G D p x) (r : Fin k)
    (i : FreshConfig c x D) : coordinate (r,i) (c.numberedContactSample x hx rows z) =
      coordinate (c.selectedRootSampleIndex x hx (rows r, i)) (c.endpointSampleIsometry ⟨x,hx⟩ z) := by
  simp only [numberedContactSample, coordinate_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_symm, Equiv.prodCongr_apply]
  rfl

/-- With the selected output and bath labels explicitly numbered, the
actual active channel rows are a common scalar times the numbered Gaussian
bath rows. The scalar cancels in the normalized deletion estimate. -/
theorem selectedRootRows_numbered_gaussian [NeZero D] {a b : ℕ} (hk : 0 < a * b) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p)) (z : gaussianGraphSamples G D p) :
    let rows := (gaussianBathIndex a b).symm.trans (out.prodCongr bath)
    let g := c.numberedContactSample x hx rows (z x)
    (c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))).submatrix (out.prodCongr bath) id =
      ((Real.sqrt p)⁻¹ * Real.sqrt (a * b : ℕ)) • gaussianBathRows g := by
  intro rows g
  ext r i
  rw [Matrix.submatrix_apply, id_eq, c.selectedRootRows_gaussian_coordinate]
  have h : rows (gaussianBathIndex a b r) = (out.prodCongr bath) r := by
    simp only [rows, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hG := c.numberedContactSample_coordinate x hx rows (z x) (gaussianBathIndex a b r) i
  rw [h] at hG
  simp only [gaussianBathRows, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_smul,
    deletionGaussianRows]
  rw [← hG, show (Real.sqrt p)⁻¹ * Real.sqrt (a * b : ℕ) * (Real.sqrt (a * b : ℕ))⁻¹ = (Real.sqrt p)⁻¹ from by
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne', mul_one]]
  rw [Complex.real_smul, Complex.ofReal_inv]

end NumberedRoot

section ChildMasks

open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)

/-- Fresh incident bonds at the root correspond to the surviving neighbours
in the combinatorial choice of a child. -/
def freshEdgeNeighborEquiv (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.FreshEdge x ≃ c.freshNeighbors x := by
  let e := incidentEdgeEquivNeighborFinset G x
  have hInternal (j : IncidentEdge G x) : c.IsInternal j.val ↔ (e j).val ∉ c.removed := by
    change c.IsInternal j.val ↔ IncidentEdge.other G j ∉ c.removed
    by_cases h : j.val.val.1 = x
    · simp [IncidentEdge.other, h, IsInternal, hx]
    · have hr := j.property.resolve_left h
      simp [IncidentEdge.other, h, hr, IsInternal, hx]
  let er : c.ContractedAt ⟨x,hx⟩ ≃ {j : G.neighborFinset x // j.val ∉ c.removed} :=
    e.subtypeEquiv hInternal
  let es : {j : G.neighborFinset x // j.val ∉ c.removed} ≃ c.freshNeighbors x :=
    { toFun := fun j => ⟨j.val.val, Finset.mem_sdiff.mpr ⟨j.val.property, j.property⟩⟩
      invFun := fun j => ⟨⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩, (Finset.mem_sdiff.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (c.freshContractedEquiv x hx).trans (er.trans es)

/-- Each matrix child is obtained by retaining the selected old spectator
legs and forgetting only some of the fresh legs of the full deletion. -/
theorem child_selected_subset_fullDeletion (c : Cut G) (x : V) (J : Finset V) :
    (c.child x J true).selected ⊆ (c.fullDeletion x).selected := by
  intro e he
  simp only [child, eraseRoot, ite_true, Finset.inter_self, Finset.mem_union] at he ⊢
  refine he.elim Or.inl fun h => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
  exact Or.inr (Finset.mem_image.mpr ⟨z, (Finset.mem_inter.mp hz).2, rfl⟩)

/-- The actual matrix child is a restriction of the same deleted network. -/
theorem child_eq_restrict_fullDeletion (c : Cut G) (x : V) (J : Finset V) :
    c.child x J true = (c.fullDeletion x).restrict (c.child x J true).selected
      (c.child_selected_subset_fullDeletion x J) := by
  rfl

/-- Restricting a matrix child is literal partial tracing, with no trace
renormalization between the child selections. -/
theorem matrixChild_selectedState (c : Cut G) (x : V) (J : Finset V)
    (A : SiteRows G D p) (U : Finset V) :
    let full := c.fullDeletion x
    let e := full.splitSelected (c.child x J true).selected (c.child_selected_subset_fullDeletion x J)
    (c.child x J true).selectedState A U = Matrix.partialTraceRight
      ((full.selectedState A U).submatrix e.symm e.symm) := by
  exact (c.fullDeletion x).selectedState_restrict _ (c.child_selected_subset_fullDeletion x J) A U

/-- Keep every old spectator bond and exactly the chosen new bonds. -/
def matrixChildMask (c : Cut G) (x : V) {n : ℕ} (order : Fin n ≃ (c.fullDeletion x).selected)
    (J : Finset V) (i : Fin n) : Bool :=
  decide ((order i).val.2 ≠ x ∨ (order i).val.1 ∈ J)

private theorem matrixChild_mem_selected_iff (c : Cut G) (x : V) (hx : x ∉ c.removed) (J : Finset V)
    (e : V × V) : e ∈ (c.child x J true).selected ↔
      e ∈ (c.fullDeletion x).selected ∧ (e.2 ≠ x ∨ e.1 ∈ J) := by
  have hOld (h : e ∈ c.selected.filter fun e => e.1 ≠ x) : e.2 ≠ x := by
    intro hEq
    exact hx (hEq ▸ (c.valid e (Finset.mem_filter.mp h).1).2.2)
  have hNew (S : Finset V) : e ∈ S.image (fun v => (v,x)) ↔ e.1 ∈ S ∧ e.2 = x := by
    rcases e with ⟨v,w⟩
    simp [and_left_comm, eq_comm]
  simp only [child, eraseRoot, ite_true, Finset.inter_self, Finset.mem_union, hNew, Finset.mem_inter]
  constructor
  · rintro (h | ⟨⟨hj,hf⟩,rfl⟩)
    · exact ⟨Or.inl h, Or.inl (hOld h)⟩
    · exact ⟨Or.inr ⟨hf,rfl⟩, Or.inr hj⟩
  · rintro ⟨h | ⟨hf,hx'⟩, hkeep⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨hkeep.resolve_left (fun h => h hx'),hf⟩,hx'⟩

/-- The contact's actual child is the corresponding sector mask of the
full deleted frontier, in any ordering of its selected boundary. -/
theorem matrixChild_eq_maskCut (c : Cut G) (x : V) (hx : x ∉ c.removed) (J : Finset V)
    {n : ℕ} (order : Fin n ≃ (c.fullDeletion x).selected) :
    c.child x J true = (c.fullDeletion x).maskCut order (c.matrixChildMask x order J) := by
  rw [c.child_eq_restrict_fullDeletion x J]
  congr 1
  ext e
  rw [c.matrixChild_mem_selected_iff x hx J]
  have hsubset := (c.fullDeletion x).maskSelection_subset order (c.matrixChildMask x order J)
  by_cases he : e ∈ (c.fullDeletion x).selected
  · obtain ⟨i, hi⟩ := order.surjective ⟨e,he⟩
    have hit : (order i).val = e := congrArg Subtype.val hi
    simp only [he, true_and]
    rw [← hit, (c.fullDeletion x).maskSelection_mem_iff order (c.matrixChildMask x order J) i]
    simp [matrixChildMask]
  · simp [he]
    exact fun h => he (hsubset h)

/-- In the actual contact child, the projected energy is the corresponding
sector of the original full child's same-sample state difference. -/
theorem matrixChild_observedErrorAt_eq_sector [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (J : Finset V) {n : ℕ} (order : Fin n ≃ (c.fullDeletion x).selected) (A : SiteRows G D p)
    (U U' : Finset V) :
    (c.child x J true).observedErrorAt A U U' = projectedMarginalSquared n Unit
      (exteriorRegisterMatrix n ((c.fullDeletion x).numberedExteriorState order A U' -
        (c.fullDeletion x).numberedExteriorState order A U)) (c.matrixChildMask x order J) := by
  rw [c.matrixChild_eq_maskCut x hx J order]
  exact (c.fullDeletion x).mask_observedErrorAt_eq_uniform_sector order _ A U U'

private theorem fullDeletion_freshPair (c : Cut G) (x : V) (hx : x ∉ c.removed) (v : V) :
    (v,x) ∈ (c.fullDeletion x).selected ↔ v ∈ c.freshNeighbors x := by
  have hOld : (v,x) ∉ c.selected := fun h => hx (c.valid _ h).2.2
  simp [child, eraseRoot, hOld]

/-- Each missed fresh neighbour contributes precisely one omitted bond in
the mask, and no old spectator contributes to this count. -/
theorem matrixChild_omittedCount (c : Cut G) (x : V) (hx : x ∉ c.removed) (J : Finset V)
    {n : ℕ} (order : Fin n ≃ (c.fullDeletion x).selected) :
    omittedCount (c.matrixChildMask x order J) = (c.freshNeighbors x \ J).card := by
  let e := order.toEmbedding.trans (Function.Embedding.subtype fun q => q ∈ (c.fullDeletion x).selected)
  let s := Finset.univ.filter fun i => c.matrixChildMask x order J i = false
  have hImage : s.map e = (c.freshNeighbors x \ J).image (fun v => (v,x)) := by
    ext ⟨v,w⟩
    constructor
    · intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp h
      change (order i).val = (v,w) at he
      have hkeep : w = x ∧ v ∉ J := by
        change i ∈ Finset.univ.filter (fun i => c.matrixChildMask x order J i = false) at hi
        simpa [matrixChildMask, he] using (Finset.mem_filter.mp hi).2
      obtain ⟨hw, hj⟩ := hkeep
      rw [hw] at he ⊢
      have hv : v ∈ c.freshNeighbors x := (c.fullDeletion_freshPair x hx v).mp (he ▸ (order i).property)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,hj⟩,rfl⟩
    · intro h
      obtain ⟨y,hy,hq⟩ := Finset.mem_image.mp h
      have hf := (Finset.mem_sdiff.mp hy).1
      have hj := (Finset.mem_sdiff.mp hy).2
      let q : (c.fullDeletion x).selected := ⟨(y,x), (c.fullDeletion_freshPair x hx y).mpr hf⟩
      let i := order.symm q
      have hi : order i = q := order.apply_symm_apply q
      refine Finset.mem_map.mpr ⟨i, ?_, ?_⟩
      · simp [s, matrixChildMask, hi, q, hj]
      · exact (congrArg Subtype.val hi).trans hq
  change s.card = _
  rw [← Finset.card_map e, hImage, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- Pointwise equality of the combinatorial child charge and the same
sector written in matrix coordinates, including its exact omission weight. -/
theorem matrixChild_weighted_observedErrorAt_eq_sector [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (J : Finset V) {n : ℕ} (order : Fin n ≃ (c.fullDeletion x).selected) (A : SiteRows G D p)
    (U U' : Finset V) :
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt A U U' =
      (1 / (D : ℝ)) ^ omittedCount (c.matrixChildMask x order J) * projectedMarginalSquared n Unit
        (exteriorRegisterMatrix n ((c.fullDeletion x).numberedExteriorState order A U' -
          (c.fullDeletion x).numberedExteriorState order A U)) (c.matrixChildMask x order J) := by
  rw [c.matrixChild_observedErrorAt_eq_sector x hx J order A U U', c.matrixChild_omittedCount x hx J order]

end ChildMasks

section BathReindex

variable {I O B O' B' S : Type*} [Fintype I] [Fintype B] [Fintype B']

private theorem bathChannel_reindex (e : O' ≃ O) (d : B' ≃ B)
    (L : Matrix (O × B) I ℂ) (K : Matrix I I ℂ) :
    (bathChannel L K).submatrix e e = bathChannel (L.submatrix (e.prodCongr d) id) K := by
  ext i j
  simp only [Matrix.submatrix_apply, bathChannel_apply, Equiv.prodCongr_apply, Prod.map_apply, id_eq]
  exact (d.sum_comp fun b => ∑ r : I, ∑ s : I, L (e i, b) s * K s r * conj (L (e j, b) r)).symm

omit [Fintype B'] in
private theorem bathChannel_scale (scale : ℝ) (L : Matrix (O × B) I ℂ) (K : Matrix I I ℂ) :
    bathChannel (scale • L) K = (scale * scale) • bathChannel L K := by
  change Matrix.partialTraceRight ((scale • L) * K * (scale • L)ᴴ) =
    (scale * scale) • Matrix.partialTraceRight (L * K * Lᴴ)
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.partialTraceRight_real_smul]

/-- On the numbered selected output the actual active root channel equals
the numbered Gaussian bath channel times one deterministic factor. -/
theorem numberedRootBathChannel_eq_gaussian [NeZero D] {a b : ℕ} (hk : 0 < a * b)
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p)) (z : gaussianGraphSamples G D p)
    (K : Matrix (FreshConfig c x D) (FreshConfig c x D) ℂ) :
    let rows := (gaussianBathIndex a b).symm.trans (out.prodCongr bath)
    let g := c.numberedContactSample x hx rows (z x)
    let s := (Real.sqrt p)⁻¹ * Real.sqrt (a * b : ℕ)
    (bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))) K).submatrix out out =
      (s * s) • bathChannel (gaussianBathRows g) K := by
  intro rows g s
  rw [bathChannel_reindex out bath,
    c.selectedRootRows_numbered_gaussian hk x hx out bath z, bathChannel_scale]

end BathReindex

section NumberedOutput

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- The numbered joint output is the same Gaussian root channel tensored
with the identity on the retained spectator state. -/
theorem numberedRootOutput_eq_gaussian [NeZero D] {a b : ℕ} (hk : 0 < a * b)
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p)) (z : gaussianGraphSamples G D p)
    (T : Matrix (FreshConfig c x D × S) (FreshConfig c x D × S) ℂ) :
    let rows := (gaussianBathIndex a b).symm.trans (out.prodCongr bath)
    let g := c.numberedContactSample x hx rows (z x)
    let s := (Real.sqrt p)⁻¹ * Real.sqrt (a * b : ℕ)
    let e := out.prodCongr (Equiv.refl S)
    (Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))))
      T).submatrix e e = (s * s) • Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T := by
  intro rows g s e
  apply Matrix.ext
  rintro ⟨i,r⟩ ⟨j,t⟩
  simp only [Matrix.submatrix_apply, Matrix.tensorMapId_apply, Matrix.smul_apply, e, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  have h := congrFun (congrFun (c.numberedRootBathChannel_eq_gaussian hk x hx out bath z
    (Matrix.bipartiteSlice T r t)) i) j
  simpa only [Matrix.submatrix_apply, Matrix.smul_apply, g, s] using h

/-- The actual cut numerator and denominator carry the same positive
rescaling of the endpoint Gaussian. Their quotient is exactly the one used
by the conditional Wick bound. -/
theorem numberedRootOutput_ratio_eq_gaussian [NeZero D] [NeZero p] {a b : ℕ} (hk : 0 < a * b)
    (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p)) (z : gaussianGraphSamples G D p)
    (X T : Matrix (FreshConfig c x D × S) (FreshConfig c x D × S) ℂ)
    (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix S S ℂ) :
    let rows := (gaussianBathIndex a b).symm.trans (out.prodCongr bath)
    let g := c.numberedContactSample x hx rows (z x)
    let L := bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z)))
    let e := out.prodCongr (Equiv.refl S)
    ((Matrix.tensorMapId L X).submatrix e e * (H ⊗ₖ F)).trace /
        ((Matrix.tensorMapId L T).trace.re : ℂ) =
      (Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X * (H ⊗ₖ F)).trace /
        ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re : ℂ) := by
  intro rows g L e
  let s := (Real.sqrt p)⁻¹ * Real.sqrt (a * b : ℕ)
  have hScale : (s * s : ℝ) ≠ 0 := by
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hk' : (0 : ℝ) < (a * b : ℕ) := Nat.cast_pos.mpr hk
    unfold s
    positivity
  have hX : (Matrix.tensorMapId L X).submatrix e e =
      (s * s) • Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X :=
    c.numberedRootOutput_eq_gaussian hk x hx out bath z X
  have hT : (Matrix.tensorMapId L T).submatrix e e =
      (s * s) • Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T :=
    c.numberedRootOutput_eq_gaussian hk x hx out bath z T
  have hTr : (Matrix.tensorMapId L T).trace = ((Matrix.tensorMapId L T).submatrix e e).trace :=
    (Matrix.trace_submatrix_equiv e _).symm
  rw [hX, hTr, hT, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul]
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast hScale)

end NumberedOutput

section ActualContact

open Classical
open FrontierTracelessBasis (Direction numberedObservable)

local instance (c : Cut G) (x : V) : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

/-- The full child's retained and newly exposed indices are grouped as
fresh inputs and old spectator inputs in the local channel order. -/
def contactInput (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p) (U : Finset V) :=
  ((c.fullDeletion x).selectedState A U).submatrix (c.splitDeletionSelected x hx).symm
    (c.splitDeletionSelected x hx).symm

private def contactDomain (c : Cut G) (x : V) (hx : x ∉ c.removed) :
    c.FreshEdge x ⊕ c.OtherSelectedEdge x ≃ (c.fullDeletion x).SelectedEdge :=
  (Equiv.sumCongr (c.deletionSelectedFreshEquiv x hx).symm (c.deletionSelectedOtherEquiv x hx).symm).trans
    (Equiv.sumCompl fun e : (c.fullDeletion x).SelectedEdge => AtVertex x e.val.val)

private def contactFreshIndex (c : Cut G) (x : V) {m : ℕ} (fresh : Fin m ≃ c.FreshEdge x) :
    Register D m × (c.OtherSelectedEdge x → Fin D) ≃
      (c.FreshEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D) :=
  ((registerLabels m).trans (fresh.arrowCongr (Equiv.refl (Fin D)))).prodCongr (Equiv.refl _)

private def contactFullIndex (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected) :
    Fin m ⊕ c.OtherSelectedEdge x ≃ Fin n :=
  ((fresh.sumCongr (Equiv.refl _)).trans (c.contactDomain x hx)).trans
    ((c.fullDeletion x).selectedOrder order).symm

private theorem contactFullIndex_to_split (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected) (r : Register D n) :
    let e := (c.fullDeletion x).selectedOrder order
    c.contactFreshIndex (D := D) x fresh ((splitContactIndex (D := D) (c.contactFullIndex x hx fresh order)) r) =
      c.splitDeletionSelected x hx ((e.arrowCongr (Equiv.refl (Fin D))) (registerLabels n r)) := by
  intro e
  apply Prod.ext
  · funext i
    obtain ⟨j, rfl⟩ := fresh.surjective i
    change registerLabels m ((registerLabels m).symm (fun k => registerLabels n r
      (e.symm ((c.deletionSelectedFreshEquiv x hx).symm (fresh k)).val))) (fresh.symm (fresh j)) =
        registerLabels n r (e.symm ((c.deletionSelectedFreshEquiv x hx).symm (fresh j)).val)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rfl

private theorem contactInput_reindex (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected)
    (A : SiteRows G D p) (U : Finset V) :
    let f := c.contactFreshIndex (D := D) x fresh
    let d := (Equiv.uniqueProd (Register D n) Unit).trans (splitContactIndex (D := D) (c.contactFullIndex x hx fresh order))
    ((c.contactInput x hx A U).submatrix f f).submatrix d d =
      exteriorRegisterMatrix n ((c.fullDeletion x).numberedExteriorState order A U) := by
  intro f d
  ext ⟨_,r⟩ ⟨_,s⟩
  simp only [Matrix.submatrix_apply, contactInput, exteriorRegisterMatrix, numberedExteriorState, numberedExteriorIndex,
    Equiv.trans_apply, Equiv.symm_apply_apply, d, Equiv.uniqueProd_apply]
  have h (b : Register D n) := congrArg (c.splitDeletionSelected (D := D) x hx).symm
    (c.contactFullIndex_to_split x hx fresh order b)
  simp only [Equiv.symm_apply_apply] at h
  rw [h r, h s]

/-- Spectator positions of the full deletion are kept by every matrix
choice, including a choice which traces all fresh inputs. -/
theorem matrixChildMask_keeps_other (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected) (J : Finset V)
    (y : c.OtherSelectedEdge x) :
    c.matrixChildMask x order J (c.contactFullIndex x hx fresh order (Sum.inr y)) = true := by
  let q := ((c.deletionSelectedOtherEquiv x hx).symm y).val
  have hn := ((c.deletionSelectedOtherEquiv x hx).symm y).property
  have hOrder : order (c.contactFullIndex x hx fresh order (Sum.inr y)) =
      (c.fullDeletion x).selectedEdgeEquiv.symm q := order.apply_symm_apply _
  simp only [matrixChildMask, hOrder]
  apply decide_eq_true
  left
  let t := (c.fullDeletion x).selectedEdgeEquiv.symm q
  have hAdj := ((c.fullDeletion x).valid t.val t.property).1
  have hs : ManyBody.Edge.ofAdj hAdj = q.val.val :=
    congrArg (fun a : (c.fullDeletion x).SelectedEdge => a.val.val)
      ((c.fullDeletion x).selectedEdgeEquiv.apply_symm_apply q)
  rcases ManyBody.Edge.ofAdj_endpoints hAdj with hl | hr
  · rw [hs] at hl
    exact fun h => hn (Or.inr (hl.2.trans h))
  · rw [hs] at hr
    exact fun h => hn (Or.inl (hr.1.trans h))

private theorem matrixChildMask_fresh_apply (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected) (J : Finset V)
    (i : Fin m) :
    c.matrixChildMask x order J (c.contactFullIndex x hx fresh order (Sum.inl i)) =
      decide ((c.freshEdgeNeighborEquiv x hx (fresh i)).val ∈ J) := by
  let q := ((c.deletionSelectedFreshEquiv x hx).symm (fresh i)).val
  have hInc : AtVertex x q.val.val := ((c.deletionSelectedFreshEquiv x hx).symm (fresh i)).property
  let t := (c.fullDeletion x).selectedEdgeEquiv.symm q
  have hOrder : order (c.contactFullIndex x hx fresh order (Sum.inl i)) = t := order.apply_symm_apply _
  have hAdj := ((c.fullDeletion x).valid t.val t.property).1
  have hs : ManyBody.Edge.ofAdj hAdj = q.val.val :=
    congrArg (fun a : (c.fullDeletion x).SelectedEdge => a.val.val)
      ((c.fullDeletion x).selectedEdgeEquiv.apply_symm_apply q)
  have hFirst : t.val.1 ≠ x := fun h => ((c.fullDeletion x).valid _ t.property).2.1
    (h.symm ▸ Finset.mem_insert_self _ _)
  have hSecond : t.val.2 = x := by
    rcases ManyBody.Edge.ofAdj_endpoints hAdj with hl | hr
    · rw [hs] at hl
      exact hl.2.symm.trans (hInc.resolve_left (fun h => hFirst (hl.1.symm.trans h)))
    · rw [hs] at hr
      exact hr.1.symm.trans (hInc.resolve_right (fun h => hFirst (hr.2.symm.trans h)))
  have hNeighbor : t.val.1 = (c.freshEdgeNeighborEquiv x hx (fresh i)).val := by
    change t.val.1 = TNLean.PEPS.IncidentEdge.other G
      (⟨q.val.val, hInc⟩ : TNLean.PEPS.IncidentEdge G x)
    rcases ManyBody.Edge.ofAdj_endpoints hAdj with hl | hr
    · rw [hs] at hl
      have h : q.val.val.val.1 ≠ x := fun h => hFirst (hl.1.symm.trans h)
      simpa only [TNLean.PEPS.IncidentEdge.other, h, ite_false] using hl.1.symm
    · rw [hs] at hr
      have h : q.val.val.val.1 = x := hr.1.trans hSecond
      simpa only [TNLean.PEPS.IncidentEdge.other, h, ite_true] using hr.2.symm
  simp [matrixChildMask, hOrder, hSecond, hNeighbor]

/-- Boolean masks in a fixed numbering of the fresh legs are in bijection
with subsets of the actual fresh neighbours. -/
def contactChoiceEquiv {m : ℕ} {S : Finset V} (e : Fin m ≃ S) : (Fin m → Bool) ≃ S.powerset where
  toFun b := ⟨(Finset.univ.filter fun i => b i = true).map
    (e.toEmbedding.trans (Function.Embedding.subtype fun v => v ∈ S)), Finset.mem_powerset.mpr (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact (e i).property)⟩
  invFun J i := decide ((e i).val ∈ J.val)
  left_inv b := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Function.Embedding.subtype_apply, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨j, hj, h⟩ => (e.injective (Subtype.ext h)) ▸ hj, fun h => ⟨i,h,rfl⟩⟩
  right_inv J := by
    apply Subtype.ext
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Function.Embedding.trans_apply, Function.Embedding.subtype_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, (Finset.mem_powerset.mp J.property) hv⟩
      exact ⟨i, hi.symm ▸ hv, congrArg Subtype.val hi⟩

set_option maxHeartbeats 2000000 in
/-- A fresh mask can be evaluated directly on all the spectator-paired
matrix coordinates in the A estimate. -/
theorem weighted_matrixChild_eq_contact_coordinates [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed) {m n : ℕ}
    (fresh : Fin m ≃ c.FreshEdge x) (order : Fin n ≃ (c.fullDeletion x).selected) (J : Finset V)
    (A : SiteRows G D p) (U U' : Finset V) :
    let e := c.contactFullIndex x hx fresh order
    let f := c.contactFreshIndex (D := D) x fresh
    let X := (c.contactInput x hx A U' - c.contactInput x hx A U).submatrix f f
    let b := fun i => c.matrixChildMask x order J (e (Sum.inl i))
    let s := Equiv.uniqueProd (Register D m) Unit
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt A U U' =
      (1 / (D : ℝ)) ^ omittedCount b * ∑ j : c.OtherSelectedEdge x → (Direction D),
        projectedMarginalSquared m Unit ((readRight X (indexedObservable j)).submatrix s s) b := by
  intro e f X b s
  let d := (Equiv.uniqueProd (Register D n) Unit).trans (splitContactIndex (D := D) e)
  let Z := fun W => (c.fullDeletion x).numberedExteriorState order A W
  have hX : X.submatrix d d = exteriorRegisterMatrix n (Z U' - Z U) := by
    have h (W : Finset V) : ((c.contactInput x hx A W).submatrix f f).submatrix d d = exteriorRegisterMatrix n (Z W) :=
      c.contactInput_reindex x hx fresh order A W
    apply Matrix.ext
    intro i j
    have hEntry (W : Finset V) := congrFun (congrFun (h W) i) j
    simp only [X, exteriorRegisterMatrix, Matrix.submatrix_apply, Matrix.sub_apply] at hEntry ⊢
    exact congrArg₂ (· - ·) (hEntry U') (hEntry U)
  have hKeep := c.matrixChildMask_keeps_other x hx fresh order J
  rw [c.matrixChild_weighted_observedErrorAt_eq_sector x hx J order A U U']
  change (1 / (D : ℝ)) ^ omittedCount (c.matrixChildMask x order J) *
    projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Z U' - Z U)) (c.matrixChildMask x order J) = _
  rw [← hX, omittedCount_contact_split e _ hKeep, projectedMarginalSquared_contact_split e _ hKeep X]

private theorem reindex_contact_choices {m : ℕ} {J R : Type*} [Fintype J] [Fintype R]
    (E : (Fin m → Bool) ≃ J) (f : J → ℝ) (v : (Fin m → Bool) → R → ℝ)
    (h : ∀ b, f (E b) = (1 / (D : ℝ)) ^ omittedCount b * ∑ j, v b j) :
    (∑ b, (1 / (D : ℝ)) ^ omittedCount b * ∑ j, v b j) = ∑ J, f J := by
  rw [← E.sum_comp]
  exact Finset.sum_congr rfl (fun b _ => (h b).symm)

private theorem sum_contact_mass_of_reindex [NeZero D] {m : ℕ} {I S Λ J : Type*} [Fintype I] [Fintype S]
    [Fintype Λ] [Fintype J] (d : Register D m ≃ I) (X : Matrix (I × S) (I × S) ℂ)
    (F : Λ → Matrix S S ℂ) (E : (Fin m → Bool) ≃ J) (f : J → ℝ)
    (h : let Z := X.submatrix (d.prodCongr (Equiv.refl S)) (d.prodCongr (Equiv.refl S))
      let e := Equiv.uniqueProd (Register D m) Unit
      ∀ b, f (E b) = (1 / (D : ℝ)) ^ omittedCount b *
        ∑ l : Λ, projectedMarginalSquared m Unit ((readRight Z (F l)).submatrix e e) b) :
    (∑ l : Λ, ‖readRight X (F l)‖ ^ 2) = ∑ J, f J := by
  let Z := X.submatrix (d.prodCongr (Equiv.refl S)) (d.prodCongr (Equiv.refl S))
  have hRead (l : Λ) : readRight Z (F l) = (readRight X (F l)).submatrix d d := readRight_reindex_fresh d X (F l)
  let err (b : Fin m → Bool) (j : Λ) := projectedMarginalSquared m Unit ((readRight Z (F j)).submatrix
    (Equiv.uniqueProd (Register D m) Unit) (Equiv.uniqueProd (Register D m) Unit)) b
  calc
    _ = ∑ l : Λ, ‖readRight Z (F l)‖ ^ 2 := by simp_rw [hRead, Matrix.frobenius_norm_submatrix_equiv]
    _ = ∑ b : Fin m → Bool, (1 / (D : ℝ)) ^ omittedCount b * ∑ j, err b j := sum_readRight_fresh_sectors m Z F
    _ = _ := reindex_contact_choices E f err h

set_option maxHeartbeats 900000 in
/-- The complete projected spectator mass of the actual full deletion is
the weighted sum of all actual matrix children, pointwise in the tensors. -/
theorem sum_contact_spectator_mass_eq_children [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) :
    let X := c.contactInput x hx A U' - c.contactInput x hx A U
    (∑ j : c.OtherSelectedEdge x → (Direction D), ‖readRight X (indexedObservable j)‖ ^ 2) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt A U U' := by
  intro X
  let m := Fintype.card (c.FreshEdge x)
  let fresh : Fin m ≃ c.FreshEdge x := (Fintype.equivFin _).symm
  let order : Fin (Fintype.card (c.fullDeletion x).selected) ≃ (c.fullDeletion x).selected :=
    (Fintype.equivFin _).symm
  let f := c.contactFreshIndex (D := D) x fresh
  let Z := X.submatrix f f
  let d := (registerLabels m).trans (fresh.arrowCongr (Equiv.refl (Fin D)))
  let E := contactChoiceEquiv (fresh.trans (c.freshEdgeNeighborEquiv x hx))
  let err (b : Fin m → Bool) (j : c.OtherSelectedEdge x → (Direction D)) :=
    projectedMarginalSquared m Unit ((readRight Z (indexedObservable j)).submatrix
      (Equiv.uniqueProd (Register D m) Unit) (Equiv.uniqueProd (Register D m) Unit)) b
  let weight (J : (c.freshNeighbors x).powerset) := (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J.val).card *
    (c.child x J.val true).observedErrorAt A U U'
  have hChoice (b : Fin m → Bool) : weight (E b) = (1 / (D : ℝ)) ^ omittedCount b * ∑ j, err b j := by
    have hChoiceAt (i : Fin m) : decide ((c.freshEdgeNeighborEquiv x hx (fresh i)).val ∈ (E b).val) = b i :=
      congrFun (E.symm_apply_apply b) i
    have hMask : (fun i => c.matrixChildMask x order (E b).val
        (c.contactFullIndex x hx fresh order (Sum.inl i))) = b := by
      funext i
      rw [c.matrixChildMask_fresh_apply x hx fresh order]
      exact hChoiceAt i
    let B (i : Fin m) := c.matrixChildMask x order (E b).val (c.contactFullIndex x hx fresh order (Sum.inl i))
    let M (q : Fin m → Bool) := (1 / (D : ℝ)) ^ omittedCount q * ∑ j, err q j
    have h : weight (E b) = M B := c.weighted_matrixChild_eq_contact_coordinates x hx fresh order (E b).val A U U'
    exact h.trans (congrArg M hMask)
  have hSum : (∑ j : c.OtherSelectedEdge x → (Direction D), ‖readRight X (indexedObservable j)‖ ^ 2) =
      ∑ J, weight J := sum_contact_mass_of_reindex d X (indexedObservable (ι := c.OtherSelectedEdge x)) E weight hChoice
  have hAttach : (∑ J, weight J) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt A U U' := by
    exact Finset.sum_coe_sort (c.freshNeighbors x).powerset
      (fun J => (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt A U U')
  exact hSum.trans hAttach

/-- The first term in the deletion identity evaluated on the actual site
tensor and the two full child states. -/
def contactMatrixEnergy (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) : ℝ :=
  let A := gaussianGraphRows z
  let T := c.contactInput x hx A U'
  let X := T - c.contactInput x hx A U
  let L := bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A))
  let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl _)
  ∑ q : (Fin (c.profile x).1 → (Direction D)) × (c.OtherSelectedEdge x → (Direction D)),
    Complex.normSq (((Matrix.tensorMapId L X).submatrix e e *
      (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace /
        ((Matrix.tensorMapId L T).trace.re : ℂ))

/-- Each actual term equals its numbered independent Gaussian counterpart
using precisely the same tensor for both profiles and for the denominator. -/
theorem contactMatrixEnergy_eq_gaussian [NeZero D] [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) :
    let a := p * D ^ (c.profile x).2
    let o := (c.profile x).1
    let rows := (gaussianBathIndex a (D ^ o)).symm.trans
      ((c.rootSelectedNumberingAt x hx D).prodCongr (c.rootBathNumberingAt x hx D p))
    let g := c.numberedContactSample x hx rows (z x)
    let A := gaussianGraphRows z
    let T := c.contactInput x hx A U'
    let X := T - c.contactInput x hx A U
    c.contactMatrixEnergy x hx z U U' =
      ∑ q : (Fin o → (Direction D)) × (c.OtherSelectedEdge x → (Direction D)),
        Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X *
          (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace /
            ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re : ℂ)) := by
  intro a o rows g A T X
  have hk : 0 < a * D ^ o := by
    have hp : 0 < p := NeZero.pos p
    have hD : 0 < D := NeZero.pos D
    dsimp only [a]
    positivity
  unfold contactMatrixEnergy
  dsimp only
  refine Fintype.sum_congr _ _ fun q => congrArg Complex.normSq ?_
  exact c.numberedRootOutput_ratio_eq_gaussian hk x hx (c.rootSelectedNumberingAt x hx D)
    (c.rootBathNumberingAt x hx D p) z X T (numberedObservable q.1) (indexedObservable q.2)

/-- With the root deleted, the input depends only on the exterior
coordinates. Fill the unused root position by zero to realize this map. -/
def contactInputOutside (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphOutsideSamples G D p x) (U : Finset V) :=
  c.contactInput x hx (gaussianGraphRows ((gaussianGraphSplit G D p x).symm (z,0))) U

theorem contactInputOutside_split (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U : Finset V) :
    c.contactInputOutside x hx (gaussianGraphSplit G D p x z).1 U = c.contactInput x hx (gaussianGraphRows z) U := by
  let e := gaussianGraphSplit G D p x
  have h := (c.fullDeletion x).gaussianSelectedState_split_deleted U x
    (Finset.mem_insert_self x c.removed) (e z).1 0 (e z).2
  have he : e.symm ((e z).1, (e z).2) = z := e.symm_apply_apply z
  change (c.fullDeletion x).selectedState (gaussianGraphRows (e.symm ((e z).1, 0))) U =
    (c.fullDeletion x).selectedState (gaussianGraphRows (e.symm ((e z).1, (e z).2))) U at h
  rw [he] at h
  exact congrArg (fun T => T.submatrix (c.splitDeletionSelected x hx).symm (c.splitDeletionSelected x hx).symm) h

set_option maxHeartbeats 600000 in
theorem measurable_contactInputOutside (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) :
    Measurable (fun z : gaussianGraphOutsideSamples G D p x => c.contactInputOutside x hx z U) := by
  let e := gaussianGraphSplit G D p x
  have hs := (c.fullDeletion x).measurable_gaussianSelectedState (D := D) (p := p) U
  have he : Measurable (fun z : gaussianGraphOutsideSamples G D p x => e.symm (z,0)) :=
    e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [contactInputOutside, contactInput, Matrix.submatrix_apply]
  exact (measurable_pi_apply ((c.splitDeletionSelected (D := D) x hx).symm j)).comp
    ((measurable_pi_apply ((c.splitDeletionSelected (D := D) x hx).symm i)).comp (hs.comp he))

private theorem contactOutside_measurePreserving (x : V) :
    MeasurePreserving (fun z : gaussianGraphSamples G D p => (gaussianGraphSplit G D p x z).1)
      (gaussianGraphLaw G D p) (gaussianGraphOutsideLaw G D p x) :=
  (measurePreserving_fst (μ := gaussianGraphOutsideLaw G D p x) (ν := gaussianGraphSiteLaw G D p x)).comp
    (gaussianGraphSplit_measurePreserving x)

private theorem measurable_gaussianBathRows {I : Type*} [Fintype I] {a b : ℕ} :
    Measurable (gaussianBathRows : Sample (Fin (a * b) × I) → Matrix (Fin b × Fin a) I ℂ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun g => (Real.sqrt (a * b : ℕ))⁻¹ • coordinate (gaussianBathIndex a b i,j) g)
  simp only [coordinate_apply]
  fun_prop

/-- Joint measurability of the bath channel in the local rows and the
incoming matrix, with spectator indices carried unchanged. -/
theorem measurable_tensorMapId_bath {Ω I O B S : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype B] (L : Ω → Matrix (O × B) I ℂ) (X : Ω → Matrix (I × S) (I × S) ℂ)
    (hL : Measurable L) (hX : Measurable X) :
    Measurable (fun x => Matrix.tensorMapId (bathChannel (L x)) (X x)) := by
  apply Measurable.of_eval
  rintro ⟨i,r⟩
  apply Measurable.of_eval
  rintro ⟨j,s⟩
  simp only [Matrix.tensorMapId_apply, bathChannel_apply, Matrix.bipartiteSlice_apply]
  refine Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun u _ =>
    Finset.measurable_fun_sum _ fun v _ => ?_
  have hRow (q : O × B) (t : I) : Measurable (fun x => L x q t) :=
    (measurable_pi_apply t).comp ((measurable_pi_apply q).comp hL)
  have hMat : Measurable (fun x => X x (v,r) (u,s)) :=
    (measurable_pi_apply (u,s)).comp ((measurable_pi_apply (v,r)).comp hX)
  exact ((hRow (i,b) v).mul hMat).mul (Complex.continuous_conj.measurable.comp (hRow (j,b) u))

private def contactGaussianEnergy {I S Λ : Type*} [Fintype I] [Fintype S] [Fintype Λ] {a o : ℕ}
    (X T : Matrix (I × S) (I × S) ℂ) (F : Λ → Matrix S S ℂ)
    (g : Sample (Fin (a * D ^ o) × I)) : ℝ :=
  ∑ q : (Fin o → (Direction D)) × Λ,
    Complex.normSq ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) X *
      (numberedObservable q.1 ⊗ₖ F q.2)).trace /
        ((Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace.re : ℂ))

private theorem measurable_contactGaussianEnergy {Ω I S Λ : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype S] [Fintype Λ] {a o : ℕ}
    (X T : Ω → Matrix (I × S) (I × S) ℂ) (F : Λ → Matrix S S ℂ)
    (hX : Measurable X) (hT : Measurable T) :
    Measurable (fun q : Ω × Sample (Fin (a * D ^ o) × I) =>
      contactGaussianEnergy (D := D) (a := a) (o := o) (X q.1) (T q.1) F q.2) := by
  let L := fun q : Ω × Sample (Fin (a * D ^ o) × I) => gaussianBathRows (b := D ^ o) q.2
  have hL : Measurable L := measurable_gaussianBathRows.comp measurable_snd
  have hmX := measurable_tensorMapId_bath L (X ∘ Prod.fst) hL (hX.comp measurable_fst)
  have hmT := measurable_tensorMapId_bath L (T ∘ Prod.fst) hL (hT.comp measurable_fst)
  unfold contactGaussianEnergy
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact Complex.continuous_normSq.measurable.comp
    ((continuous_id.matrix_mul continuous_const).matrix_trace.measurable.comp hmX |>.div
      (((Complex.continuous_ofReal.comp Complex.continuous_re).comp continuous_id.matrix_trace).measurable.comp hmT))

private theorem measurable_spectator_mass {Ω I S Λ : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype S] [Fintype Λ] (X : Ω → Matrix (I × S) (I × S) ℂ)
    (F : Λ → Matrix S S ℂ) (hX : Measurable X) :
    Measurable (fun x => ∑ j : Λ, ‖readRight (X x) (F j)‖ ^ 2) := by
  refine Finset.measurable_fun_sum _ fun l _ => ?_
  have h : Measurable (fun x => readRight (X x) (F l)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [readRight_apply]
    refine Finset.measurable_fun_sum _ fun r _ => Finset.measurable_fun_sum _ fun s _ => ?_
    exact ((measurable_pi_apply (j,s)).comp ((measurable_pi_apply (i,r)).comp hX)).mul measurable_const
  simp only [Matrix.frobenius_norm_sq_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)).norm.pow_const 2

private theorem empty_matrixChild_selected (c : Cut G) (x : V) (h : c.spectatorSites x = ∅) :
    (c.child x ∅ true).selected = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hs : e ∈ c.selected.filter (fun q => q.1 ≠ x) := by simpa [child, eraseRoot] using he
  obtain ⟨hSelected, hx⟩ := Finset.mem_filter.mp hs
  have hPositive : 0 < (c.profile e.1).1 := Finset.card_pos.mpr ⟨e.2, mem_selectedAt.mpr hSelected⟩
  have hMem : e.1 ∈ c.spectatorSites x := by simp [spectatorSites, hx, hPositive]
  simp [h] at hMem

/-- If there are no old spectator legs, the empty fresh subset has zero
energy. The remaining terms are exactly the active matrix choices. -/
theorem all_matrixChild_means_eq_matrixChoices [NeZero D] (c : Cut G) (x : V) (hp : 1 < p)
    (U U' : Finset V) :
    (∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
      (c.child x J true).gaussianErrorMean (D := D) (p := p) U U') =
    ∑ J ∈ c.matrixChoices x, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
      (c.child x J true).gaussianErrorMean (D := D) (p := p) U U' := by
  by_cases h : c.spectatorSites x = ∅
  · rw [matrixChoices, ite_eq_left h, scalarChoices]
    have hEmpty := (c.child x ∅ true).gaussianErrorMean_empty (D := D) hp U U'
      (c.empty_matrixChild_selected x h)
    have hSum := Finset.sum_erase_add (c.freshNeighbors x).powerset
      (fun J => (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J true).gaussianErrorMean (D := D) (p := p) U U')
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simpa only [hEmpty, mul_zero, add_zero] using hSum.symm
  · simp only [matrixChoices, ite_eq_right h]

theorem all_matrixChild_means_eq_childErrors (c : Cut G) (x : V) (hp : 1 < p) (U U' : Finset V) :
    (∑ J ∈ (c.freshNeighbors x).powerset, (c.choiceCoefficient x J : ℝ) *
      (c.child x J true).observedErrorMean (p := p) U U') =
        c.childErrors x (c.matrixChoices x) true (fun d => d.observedErrorMean (p := p) U U') := by
  by_cases h : c.spectatorSites x = ∅
  · rw [childErrors, matrixChoices, ite_eq_left h, scalarChoices]
    have hEmpty := (c.child x ∅ true).observedErrorMean_empty hp U U' (c.empty_matrixChild_selected x h)
    have hSum := Finset.sum_erase_add (c.freshNeighbors x).powerset
      (fun J => (c.choiceCoefficient x J : ℝ) * (c.child x J true).observedErrorMean (p := p) U U')
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simpa only [hEmpty, mul_zero, add_zero] using hSum.symm
  · simp [childErrors, matrixChoices, h]

private theorem integrable_of_exterior_reindex {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} {ν : Measure Ω} (e : Z → Ω) (mass : Ω → ℝ) (weighted : Z → ℝ)
    (hOut : MeasurePreserving e μ ν) (hMeas : Measurable mass) (hWeighted : Integrable weighted μ)
    (hMassE : ∀ z, mass (e z) = weighted z) : Integrable mass ν := by
  have hEq : weighted =ᵐ[μ] mass ∘ e := ae_of_all μ fun z => (hMassE z).symm
  exact (hOut.integrable_comp hMeas.aestronglyMeasurable).mp (hWeighted.congr hEq)

private theorem integral_of_contact_reindex {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} {ν : Measure Ω} (e : Z → Ω) (C : Ω → ℝ) (f : Z → ℝ)
    (hOut : MeasurePreserving e μ ν) (hC : Integrable C ν) (hEq : ∀ z, f z = C (e z)) :
    Integrable f μ ∧ (∫ z, f z ∂μ) = ∫ q, C q ∂ν := by
  have hMap := integral_map hOut.aemeasurable (hOut.map_eq.symm ▸ hC.aestronglyMeasurable)
  exact ⟨(hOut.integrable_comp_of_integrable hC).congr (ae_of_all μ fun z => (hEq z).symm),
    (integral_congr_ae (ae_of_all μ hEq)).trans (hOut.map_eq ▸ hMap).symm⟩

set_option maxHeartbeats 2500000 in
/-- The actual same-sample squared A term is bounded by the exact matrix
charge times the weighted expected energies of the actual children. -/
theorem integral_actual_contact_matrix_charge_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V) :
    let a := p * D ^ (c.profile x).2
    let o := (c.profile x).1
    let k := a * D ^ o
    let μ := gaussianGraphLaw G D p
    Integrable (fun z => c.contactMatrixEnergy x hx z U U') μ ∧
      (∫ z, c.contactMatrixEnergy x hx z U U' ∂μ) ≤ (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) *
        ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
          (c.child x J true).gaussianErrorMean (D := D) (p := p) U U' := by
  intro a o k μ
  let _ : NeZero p := ⟨by omega⟩
  let Ω := gaussianGraphOutsideSamples G D p x
  let ν := gaussianGraphOutsideLaw G D p x
  let e := gaussianGraphSplit G D p x
  let I := FreshConfig c x D
  let S := c.OtherSelectedEdge x → Fin D
  let F := indexedObservable (ι := c.OtherSelectedEdge x) (D := D)
  let T (z : Ω) := c.contactInputOutside (p := p) x hx z U'
  let R (z : Ω) := c.contactInputOutside (p := p) x hx z U
  let X := fun z : Ω => T z - R z
  let mass := fun z : Ω => ∑ j : c.OtherSelectedEdge x → (Direction D), ‖readRight (X z) (F j)‖ ^ 2
  let outside := fun z : gaussianGraphSamples G D p => (e z).1
  let weighted := fun z : gaussianGraphSamples G D p => ∑ J ∈ (c.freshNeighbors x).powerset,
    (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * (c.child x J true).observedErrorAt (gaussianGraphRows z) U U'
  let A := fun z : Ω × Sample (Fin (a * D ^ o) × I) => contactGaussianEnergy (D := D) (a := a) (o := o) (X z.1) (T z.1) F z.2
  have hT : Measurable T := c.measurable_contactInputOutside x hx U'
  have hR : Measurable R := c.measurable_contactInputOutside x hx U
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR))
  have hA : Measurable A := measurable_contactGaussianEnergy (D := D) (a := a) (o := o) X T F hX hT
  have hOut : MeasurePreserving outside μ ν :=
    contactOutside_measurePreserving (D := D) (p := p) (G := G) x
  have hPos : ∀ᵐ z ∂ν, (T z).PosSemidef := ae_of_all _ fun z =>
    ((c.fullDeletion x).selectedState_posSemidef _ _).submatrix _
  have hTr : ∀ᵐ z ∂ν, (T z).trace = 1 := by
    rw [← hOut.map_eq]
    have ht : Measurable (fun z : Ω => (T z).trace) := continuous_id.matrix_trace.measurable.comp hT
    have hSet : MeasurableSet {z : Ω | (T z).trace = 1} := measurableSet_eq_fun ht measurable_const
    apply (ae_map_iff hOut.aemeasurable hSet).2
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (by omega) hp] with z hz
    change (c.contactInputOutside x hx (e z).1 U').trace = 1
    rw [c.contactInputOutside_split x hx z U', contactInput, Matrix.trace_submatrix_equiv]
    exact (c.fullDeletion x).selectedState_trace _ _ (hz (c.fullDeletion x) U')
  have hWeighted : Integrable weighted μ := integrable_finsetSum _ fun J _ =>
    ((c.child x J true).integrable_gaussianErrorAt (D := D) hp U U').const_mul _
  have hXE (z : gaussianGraphSamples G D p) : X (e z).1 =
      c.contactInput x hx (gaussianGraphRows z) U' - c.contactInput x hx (gaussianGraphRows z) U := by
    exact congrArg₂ (· - ·) (c.contactInputOutside_split x hx z U') (c.contactInputOutside_split x hx z U)
  have hMassE (z : gaussianGraphSamples G D p) : mass (outside z) = weighted z := by
    let project (M : Matrix (I × S) (I × S) ℂ) := ∑ j : c.OtherSelectedEdge x → (Direction D), ‖readRight M (F j)‖ ^ 2
    exact (congrArg project (hXE z)).trans (c.sum_contact_spectator_mass_eq_children x hx (gaussianGraphRows z) U U')
  have hMassMeas : Measurable mass := measurable_spectator_mass (I := I) (S := S) X F hX
  have hMass : Integrable mass ν := integrable_of_exterior_reindex outside mass weighted hOut hMassMeas hWeighted hMassE
  have hk : 2 < a * D ^ o := by
    have hd : 0 < D := NeZero.pos D
    have ha : p ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : D ≤ D ^ o := by
      simpa only [pow_one] using Nat.pow_le_pow_right hd (Nat.succ_le_of_lt ho)
    exact (by decide : 2 < 2 * 2).trans_le (Nat.mul_le_mul ((Nat.succ_le_of_lt hp).trans ha) (hD.trans hb))
  obtain ⟨hInt, hBound⟩ := integral_contact_matrix_charge_at D a o ho hk X T F hPos hTr hMass hA.aestronglyMeasurable
  let rows := (gaussianBathIndex a (D ^ o)).symm.trans
    ((c.rootSelectedNumberingAt x hx D).prodCongr (c.rootBathNumberingAt x hx D p))
  let g := fun z : gaussianGraphSamples G D p => ((e z).1, c.numberedContactSample x hx rows (z x))
  have hm : MeasurePreserving g μ (ν.prod (law (Fin (a * D ^ o) × I))) :=
    c.numberedContactSample_independent x hx rows
  have hSame (z : gaussianGraphSamples G D p) : c.contactMatrixEnergy x hx z U U' = A (g z) := by
    let Z := c.contactInput x hx (gaussianGraphRows z) U'
    let W := c.contactInput x hx (gaussianGraphRows z) U
    have hEnergy : c.contactMatrixEnergy x hx z U U' = contactGaussianEnergy (D := D) (a := a) (o := o) (Z - W) Z F (g z).2 :=
      c.contactMatrixEnergy_eq_gaussian x hx z U U'
    have hInput : T (e z).1 = Z := c.contactInputOutside_split x hx z U'
    exact hEnergy.trans (congrArg₂ (fun Y B => contactGaussianEnergy (D := D) (a := a) (o := o) Y B F (g z).2) (hXE z).symm hInput.symm)
  have hIntA : Integrable A (ν.prod (law (Fin (a * D ^ o) × I))) := hInt
  obtain ⟨hEnergyInt, hIntegral⟩ := integral_of_contact_reindex g A (fun z => c.contactMatrixEnergy x hx z U U') hm hIntA hSame
  have hMassIntegral := (integral_of_contact_reindex outside mass weighted hOut hMass (fun z => (hMassE z).symm)).2.symm
  refine ⟨hEnergyInt, ?_⟩
  rw [hIntegral]
  change (∫ q, A q ∂(ν.prod (law _))) ≤ _ at hBound
  rw [hMassIntegral] at hBound
  unfold weighted at hBound
  rw [integral_finsetSum _ (fun J _ => ((c.child x J true).integrable_gaussianErrorAt (D := D) hp U U').const_mul _)] at hBound
  simpa only [integral_const_mul, gaussianErrorMean] using hBound

set_option maxHeartbeats 2500000 in
/-- The actual same-sample squared A term is bounded by the exact matrix
charge times the weighted expected energies of the actual children. -/
theorem integral_actual_contact_matrix_charge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V) :
    let μ := gaussianGraphLaw G 5 p
    Integrable (fun z => c.contactMatrixEnergy x hx z U U') μ ∧
      (∫ z, c.contactMatrixEnergy x hx z U U' ∂μ) ≤ matrixChargeAt p (c.profile x).1 (c.profile x).2 *
        c.childErrors x (c.matrixChoices x) true (fun d => d.observedErrorMean (p := p) U U') := by
  intro μ
  obtain ⟨hInt, hBound⟩ := c.integral_actual_contact_matrix_charge_at (D := 5) (by decide) x hx hp ho U U'
  refine ⟨hInt, ?_⟩
  rw [← c.all_matrixChild_means_eq_childErrors x hp U U']
  simpa only [choiceCoefficient, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    observedErrorMean, matrixChargeAt, inverseSecondAt, allRows, bathRows, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, show (5 : ℝ) ^ 2 = 25 by norm_num] using hBound

end ActualContact

end

end PEPSProofs.FrontierFive.Cut
