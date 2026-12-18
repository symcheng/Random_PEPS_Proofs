import PEPSProofs.ReadoutDeletionEightDimerDimensionNative

/-! Collapse repeated physical rows of a measured dimer before projecting its Gaussian law. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {V : Type*} [LinearOrder V]

def mark (H : Finset V) (v : V) : ℕ := if v ∈ H then 1 else 0

def pick (H : Finset V) (y : H → Fin 2) (v : V) (u : Fin 2) : Fin 2 :=
  if hv : v ∈ H then y ⟨v, hv⟩ else u

def select {C : Type*} (H : Finset V) (y : H → Fin 2) (v : V) (x : Fin 2 × C) : Fin 2 × C :=
  (pick H y v x.1, x.2)

theorem select_rows (H : Finset V) (y : H → Fin 2) (v : V) (C : Type*) [Fintype C] :
    let a := (2 - mark H v) * Fintype.card C
    ∃ (e : Fin a ↪ Fin 2 × C) (t : ℕ), 0 < t ∧ Fintype.card (Fin 2 × C) = t * a ∧
      ∀ f : Fin 2 × C → ℝ, (∑ i, f (select H y v i)) = t * ∑ k, f (e k) := by
  dsimp only
  by_cases h : v ∈ H
  · have ha : (2 - mark H v) * Fintype.card C = Fintype.card C := by simp [mark, h]
    rw [ha]
    let g := (Fintype.equivFin C).symm
    refine ⟨g.toEmbedding.trans (Function.Embedding.sectR (y ⟨v, h⟩) C), 2, by decide, by simp, ?_⟩
    intro f
    change _ = (2 : ℕ) * ∑ k, f (y ⟨v, h⟩, g k)
    rw [g.sum_comp (fun c ↦ f (y ⟨v, h⟩, c))]
    simp [Fintype.sum_prod_type, select, pick, h, two_mul]
  let g := (Fintype.equivFin (Fin 2 × C)).symm
  have ha : (2 - mark H v) * Fintype.card C = Fintype.card (Fin 2 × C) := by simp [mark, h]
  rw [ha]
  refine ⟨g.toEmbedding, 1, by decide, by simp, ?_⟩
  intro f
  simp only [select, pick, dite_eq_right h, Prod.mk.eta, Nat.cast_one, one_mul, Equiv.coe_toEmbedding]
  exact (g.sum_comp f).symm

variable {E F I J K A : Type*} [Fintype E] [Fintype F] [Fintype I] [Fintype J]
  [Fintype K] [Fintype A] {a b t u : ℕ}

def liftRows (E K : Type*) (e : Fin a ↪ I) : E × (Fin a × K) ↪ E × (I × K) :=
  (Function.Embedding.refl E).prodMap (e.prodMap (Function.Embedding.refl K))

def replicateRows (f : I → I) (x : EuclideanSpace ℂ (E × (I × K))) :
    EuclideanSpace ℂ (E × (I × K)) :=
  WithLp.toLp 2 fun z ↦ x (z.1, f z.2.1, z.2.2)

theorem row_energy (f : I → I) (g : J → J) (e : Fin a ↪ I) (d : Fin b ↪ J)
    (hf : ∀ l : I → ℝ, (∑ i, l (f i)) = t * ∑ k, l (e k))
    (hg : ∀ l : J → ℝ, (∑ j, l (g j)) = u * ∑ k, l (d k))
    (ψ : E × (F × A) → ℂ) (x : EuclideanSpace ℂ (E × (I × K)))
    (y : EuclideanSpace ℂ (F × (J × K))) :
    ‖readoutDimerVector ψ 1 (replicateRows f x) (replicateRows g y)‖ ^ 2 =
      (t : ℝ) * u * ‖readoutDimerVector ψ 1
        (dimerGaussianSubarray (liftRows E K e) x) (dimerGaussianSubarray (liftRows F K d) y)‖ ^ 2 := by
  let L (i : I) (j : J) := ∑ r : A, ‖readoutDimerVector ψ 1 x y (i, j, r)‖ ^ 2
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ j, L (f i) (g j)) = (t : ℝ) * u * ∑ i, ∑ j, L (e i) (d j)
  rw [hf (fun i ↦ ∑ j, L i (g j)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hg (L (e i))

theorem projected_norm (f : I → I) (g : J → J) (e : Fin a ↪ I) (d : Fin b ↪ J)
    (ht : 0 < t) (hu : 0 < u) (hc : Fintype.card I = t * a) (hd : Fintype.card J = u * b)
    (hf : ∀ l : I → ℝ, (∑ i, l (f i)) = t * ∑ k, l (e k))
    (hg : ∀ l : J → ℝ, (∑ j, l (g j)) = u * ∑ k, l (d k))
    (ψ : E × (F × A) → ℂ) (D : ℕ) (x : EuclideanSpace ℂ (E × (I × K)))
    (y : EuclideanSpace ℂ (F × (J × K))) :
    ‖readoutDimerVector ψ (readoutDimerScale (Fintype.card I) (Fintype.card J) D)
        (replicateRows f x) (replicateRows g y)‖ ^ 2 =
      ‖readoutDimerVector ψ (readoutDimerScale a b D)
        (dimerGaussianSubarray (liftRows E K e) x) (dimerGaussianSubarray (liftRows F K d) y)‖ ^ 2 := by
  rw [readoutDimerVector_norm_sq_scale, readoutDimerVector_norm_sq_scale ψ (readoutDimerScale a b D),
    ReadoutGraphDimer.squared_dimerScale, ReadoutGraphDimer.squared_dimerScale,
    row_energy f g e d hf hg, hc, hd]
  push_cast
  rw [show 4 * ((t : ℝ) * a) * (u * (b : ℝ)) * D =
    (4 * (a : ℝ) * b * D) * (t * (u : ℝ)) by ring, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ (by positivity : (t : ℝ) * u ≠ 0)]

variable [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq I] [DecidableEq J]

theorem projected_moment {r : ℝ} (hr : 1 ≤ r) (D : ℕ) (e : Fin a ↪ I) (d : Fin b ↪ J)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℂ (F × (J × Fin D)) × EuclideanSpace ℂ (E × (I × Fin D))}
    (hX : MeasurePreserving X μ ((stdGaussian _).prod (stdGaussian _)))
    (ψ : EuclideanSpace ℂ (E × (F × A))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z,
      readoutInverseEnergy r (‖readoutDimerVector ψ.ofLp (readoutDimerScale a b D)
        (dimerGaussianSubarray (liftRows E (Fin D) e) (X z).2)
        (dimerGaussianSubarray (liftRows F (Fin D) d) (X z).1)‖ ^ 2)
      ∂μ) ≤ readoutDimerDimensionMoment a b D r := by
  let test (z : EuclideanSpace ℂ (F × (Fin b × Fin D)) × EuclideanSpace ℂ (E × (Fin a × Fin D))) :=
    readoutInverseEnergy r (‖readoutDimerVector ψ.ofLp (readoutDimerScale a b D) z.2 z.1‖ ^ 2)
  have hm : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  let μR := stdGaussian (EuclideanSpace ℂ (F × (J × Fin D)))
  let μL := stdGaussian (EuclideanSpace ℂ (E × (I × Fin D)))
  have hsR : IsFiniteMeasure μR := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have hsL : IsFiniteMeasure μL := ⟨by rw [isProbabilityMeasure_stdGaussian.measure_univ]; exact ENNReal.one_lt_top⟩
  have sR := @instSFiniteOfSigmaFinite _ _ μR (@IsFiniteMeasure.toSigmaFinite _ _ μR hsR)
  have sL := @instSFiniteOfSigmaFinite _ _ μL (@IsFiniteMeasure.toSigmaFinite _ _ μL hsL)
  have hp := @MeasurePreserving.prod _ _ _ _ _ _ _ _ μR _ μL _ sR sL _ _
    (dimerGaussianSubarray_measurePreserving (liftRows F (Fin D) d))
    (dimerGaussianSubarray_measurePreserving (liftRows E (Fin D) e))
  refine ((hp.comp hX).lintegral_comp hm).le.trans ?_
  apply readoutDimerMoment_le_pure hr ψ hψ
  intro φ hφ
  simp_rw [readoutDimerPure_norm_dimensionEnergy φ hφ]
  exact le_rfl

theorem selected_moment {r : ℝ} (hr : 1 ≤ r) (H : Finset V) (y : H → Fin 2) (v w : V)
    (D : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℂ (F × ((Fin 2 × J) × Fin D)) ×
      EuclideanSpace ℂ (E × ((Fin 2 × I) × Fin D))}
    (hX : MeasurePreserving X μ ((stdGaussian _).prod (stdGaussian _)))
    (ψ : EuclideanSpace ℂ (E × (F × A))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z, readoutInverseEnergy r (‖readoutDimerVector ψ.ofLp
        (readoutDimerScale (Fintype.card (Fin 2 × I)) (Fintype.card (Fin 2 × J)) D)
        (replicateRows (select H y v) (X z).2) (replicateRows (select H y w) (X z).1)‖ ^ 2) ∂μ) ≤
      readoutDimerDimensionMoment ((2 - mark H v) * Fintype.card I)
        ((2 - mark H w) * Fintype.card J) D r := by
  obtain ⟨e, t, ht, hc, hf⟩ := select_rows H y v I
  obtain ⟨d, u, hu, hd, hg⟩ := select_rows H y w J
  simp_rw [projected_norm _ _ e d ht hu hc hd hf hg]
  exact projected_moment hr D e d hX ψ hψ

end PEPSProofs.ReadoutBorn.CheckerboardNine
