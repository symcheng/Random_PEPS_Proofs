import PEPSProofs.AmplitudeFinitePowersAngular
import PEPSProofs.AmplitudeFinitePowersDerangement

/-! Tensorization of the one-site angular identity for Gaussian graph patches. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

variable {X J : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Matched.sum [Fintype J] {f g : J → X → ℂ} (h : ∀ j, Matched μ (f j) (g j)) :
    Matched μ (fun x ↦ ∑ j, f j x) (fun x ↦ ∑ j, g j x) := by
  refine ⟨integrable_finsetSum _ (fun j _ ↦ (h j).left),
    integrable_finsetSum _ (fun j _ ↦ (h j).right), ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ (h j).left), integral_finsetSum _ (fun j _ ↦ (h j).right)]
  exact Finset.sum_congr rfl fun j _ ↦ (h j).eq

theorem Matched.div {f g : X → ℂ} (h : Matched μ f g) (z : ℂ) :
    Matched μ (fun x ↦ f x / z) (fun x ↦ g x / z) := by
  exact ⟨h.left.div_const _, h.right.div_const _, by rw [integral_div, integral_div, h.eq]⟩

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

abbrev Tests (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :=
  (v : V) → gaussianGraphSiteSample G D 1 v → ℂ

def testProd (W : Tests G D) (x : gaussianGraphSamples G D 1) : ℂ := ∏ v, W v (x v)

omit [NeZero D] in
theorem match_prod {f g : Tests G D}
    (h : ∀ v, Matched (gaussianGraphSiteLaw G D 1 v) (f v) (g v)) :
    Matched (gaussianGraphLaw G D 1) (testProd f) (testProd g) := by
  unfold gaussianGraphLaw testProd
  refine ⟨Integrable.fintype_prod_dep (f := f) (fun v ↦ (h v).left),
    Integrable.fintype_prod_dep (f := g) (fun v ↦ (h v).right), ?_⟩
  rw [integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl fun v _ ↦ (h v).eq

abbrev Labels (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) := Edge G → Fin D

def rawTest (A : Finset V) (a b : Labels G D) : Tests G D := fun v x ↦
  let e := Fintype.equivFin (SiteIndex G D v)
  if v ∈ A then (gaussianProbeMatrix x - 1) (e (atSite v a)) (e (atSite v b))
    else (1 : Matrix _ _ ℂ) (atSite v a) (atSite v b)

def dirTest (A : Finset V) (a b : Labels G D) : Tests G D := fun v x ↦
  if v ∈ A then siteFluctuation v x (atSite v a) (atSite v b)
    else (1 : Matrix _ _ ℂ) (atSite v a) (atSite v b)

omit [NeZero D] in
theorem dirTest_angular (A : Finset V) (a b : Labels G D) (v : V) :
    Angular (dirTest A a b v) := by
  unfold dirTest
  by_cases h : v ∈ A
  · simp only [h, ite_true, siteFluctuation, Matrix.submatrix_apply]
    exact angular_fluctuation _ _
  · simp only [h, ite_false]
    exact Angular.const _

omit [NeZero D] in
theorem raw_expansion (A : Finset V) (x : gaussianGraphSamples G D 1) :
    (rawCoeff A x : ℂ) = (∑ a : Labels G D, ∑ b, testProd (rawTest A a b) x) /
      (D : ℂ) ^ Fintype.card (Edge G) := by
  rw [rawCoeff_eq, doubleContraction]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ A <;> simp [rawTest, profile, hv, gram_numbering, Matrix.one_apply]

theorem dir_expansion (A : Finset V) (x : gaussianGraphSamples G D 1) :
    (randomCoeff A x : ℂ) = (∑ a : Labels G D, ∑ b, testProd (dirTest A a b) x) /
      (D : ℂ) ^ Fintype.card (Edge G) := by
  rw [randomCoeff_eq, doubleContraction]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ A <;> simp [dirTest, profile, hv]

theorem match_labels (A : Finset V) (a b : Labels G D) (W : Tests G D)
    (h : ∀ v, Angular (W v)) :
    Matched (gaussianGraphLaw G D 1)
      (fun x ↦ testProd W x * testProd (rawTest A a b) x)
      (fun x ↦ testProd W x * testProd (dirTest A a b) x) := by
  simp only [testProd, ← Finset.prod_mul_distrib]
  apply match_prod (f := fun v t ↦ W v t * rawTest A a b v t) (g := fun v t ↦ W v t * dirTest A a b v t)
  intro v
  by_cases hv : v ∈ A
  · simp only [rawTest, dirTest, hv, ite_true, siteFluctuation, Matrix.submatrix_apply]
    exact project_centered (h v) _ _
  · simp only [rawTest, dirTest, hv, ite_false]
    have hi := (h v).integrable_mul (integrable_const ((1 : Matrix _ _ ℂ) (atSite v a) (atSite v b)))
    exact ⟨hi, hi, rfl⟩

def Projects (f g : gaussianGraphSamples G D 1 → ℂ) : Prop :=
  ∀ W : Tests G D, (∀ v, Angular (W v)) → Matched (gaussianGraphLaw G D 1)
    (fun x ↦ testProd W x * f x) (fun x ↦ testProd W x * g x)

theorem project_patch (A : Finset V) :
    Projects (G := G) (D := D) (fun x ↦ (rawCoeff A x : ℂ)) (fun x ↦ (randomCoeff A x : ℂ)) := by
  intro W h
  simp_rw [raw_expansion, dir_expansion, ← mul_div_assoc, Finset.mul_sum]
  exact (Matched.sum (fun a ↦ Matched.sum (fun b ↦ match_labels A a b W h))).div _

theorem Projects.mul_coeff {f g : gaussianGraphSamples G D 1 → ℂ} (p : Projects f g)
    (A : Finset V) :
    Projects (fun x ↦ (randomCoeff A x : ℂ) * f x) (fun x ↦ (randomCoeff A x : ℂ) * g x) := by
  intro W h
  have step (a b : Labels G D) : Matched (gaussianGraphLaw G D 1)
      (fun x ↦ (testProd W x * testProd (dirTest A a b) x) * f x)
      (fun x ↦ (testProd W x * testProd (dirTest A a b) x) * g x) := by
    simpa only [testProd, Finset.prod_mul_distrib] using
      p (fun v t ↦ W v t * dirTest A a b v t) (fun v ↦ (h v).mul (dirTest_angular A a b v))
  simp_rw [dir_expansion, ← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
  exact (Matched.sum (fun a ↦ Matched.sum (step a))).div _

omit [NeZero D] in
theorem Projects.matched {f g : gaussianGraphSamples G D 1 → ℂ} (p : Projects f g) :
    Matched (gaussianGraphLaw G D 1) f g := by
  simpa only [testProd, Finset.prod_const_one, one_mul] using
    p (fun _ _ ↦ 1) (fun _ ↦ Angular.const _)

theorem project_power (A : Finset V) (k : ℕ) :
    Projects (G := G) (D := D) (fun x ↦ (↑(randomCoeff A x ^ k * rawCoeff A x) : ℂ))
      (fun x ↦ (↑(randomCoeff A x ^ (k + 1)) : ℂ)) := by
  induction k with
  | zero => simpa using project_patch (G := G) (D := D) A
  | succ k ih =>
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, pow_succ', mul_assoc] using ih.mul_coeff A

theorem mixed_moment (A : Finset V) (k : ℕ) :
    let μ := gaussianGraphLaw G D 1
    Integrable (fun x ↦ randomCoeff A x ^ k * rawCoeff A x) μ ∧
      Integrable (fun x ↦ randomCoeff A x ^ (k + 1)) μ ∧
      (∫ x, randomCoeff A x ^ k * rawCoeff A x ∂μ) = (∫ x, randomCoeff A x ^ (k + 1) ∂μ) := by
  have h := (project_power (G := G) (D := D) A k).matched
  refine ⟨h.left.re, h.right.re, Complex.ofReal_injective ?_⟩
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact h.eq

end PEPSProofs.AmplitudeFinitePowers
