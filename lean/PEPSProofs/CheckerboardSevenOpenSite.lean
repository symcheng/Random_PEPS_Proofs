import PEPSProofs.CheckerboardSevenOpenGraph

/-! Extract exactly one active standard Gaussian without changing the other rows. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : FrontierFive.Cut G} {B K R : Type*}

abbrev Index (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (u : V) :=
  Fin 2 × Fin (Fintype.card (SiteIndex G D u))

def indexTag {u : V} (t : IncidentEdge G u) (j : Index G D u) : Fin D :=
  (Fintype.equivFin (SiteIndex G D u)).symm j.2 t

def siteCoeff {u : V} (w : V → Fin 2 → ℝ) (a : Fin 2 ⊕ SiteIndex G D u)
    (i : SiteIndex G D u) (j : Index G D u) : ℂ :=
  match a with
  | .inl p => if (p, Fintype.equivFin _ i) = j then
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt (2 * w u p) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) else 0
  | .inr _ => 0

theorem siteCoeff_support {u : V} (t : IncidentEdge G u) (w : V → Fin 2 → ℝ)
    (a : Fin 2 ⊕ SiteIndex G D u) (i : SiteIndex G D u) (j : Index G D u)
    (hne : i t ≠ indexTag t j) : siteCoeff w a i j = 0 := by
  cases a with
  | inr => rfl
  | inl p =>
    have h : (p, Fintype.equivFin _ i) ≠ j := by
      rintro rfl
      exact hne (by simp [indexTag])
    exact ite_eq_right h

theorem site_expand {u : V} (w : V → Fin 2 → ℝ) (U : Finset V) (hu : u ∈ U)
    (a : Fin 2 ⊕ SiteIndex G D u) (i : SiteIndex G D u)
    (y : gaussianGraphOutsideSamples G D 2 u) (x : gaussianGraphSiteSample G D 2 u) :
    partialAmplitude (weightedRows (gaussianGraphRows
      ((gaussianGraphSplit G D 2 u).symm (y, x))) w) U u a i =
        ∑ j, siteCoeff w a i j * sampleEquiv x j := by
  cases a with
  | inr => simp [partialAmplitude, hu, siteCoeff]
  | inl p =>
    have he : coordinate (p, Fintype.equivFin _ i) x =
        (Real.sqrt 2 : ℂ)⁻¹ * sampleEquiv x (p, Fintype.equivFin _ i) :=
      congrFun (coordinate_eq x) _
    simp [partialAmplitude, hu, siteCoeff, weightedRows, gaussianGraphRows,
      gaussianGraphSplit, splitFreshVertex_symm_root, he, ite_mul, mul_assoc]

def residual (v : c.Remaining) (w : V → Fin 2 → ℝ) (U : Finset V)
    (y : gaussianGraphOutsideSamples G D 2 v.val) (σ : c.CutRows D 2)
    (a : c.BoundaryEdge → Fin D) (η : c.InternalEdge → Fin D) : ℂ :=
  ∏ u ∈ Finset.univ.erase v,
    partialAmplitude (weightedRows (gaussianGraphRows
      ((gaussianGraphSplit G D 2 v.val).symm (y, 0))) w)
        U u.val (σ u) (c.cutAtSite u η a)

theorem residual_eq (v : c.Remaining) (w : V → Fin 2 → ℝ) (U : Finset V)
    (y : gaussianGraphOutsideSamples G D 2 v.val) (x : gaussianGraphSiteSample G D 2 v.val)
    (σ : c.CutRows D 2) (a : c.BoundaryEdge → Fin D) (η : c.InternalEdge → Fin D) :
    (∏ u ∈ Finset.univ.erase v,
      partialAmplitude (weightedRows (gaussianGraphRows
        ((gaussianGraphSplit G D 2 v.val).symm (y, x))) w)
          U u.val (σ u) (c.cutAtSite u η a)) = residual v w U y σ a η := by
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have h : u.val ≠ v.val := fun e ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext e)
  have he := (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2)
    v.val (y, x) ⟨u.val, h⟩).trans
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2)
      v.val (y, 0) ⟨u.val, h⟩).symm
  simp only [partialAmplitude, weightedRows, gaussianGraphRows, gaussianGraphSplit, he]

def coefficient (v : c.Remaining) (L : K → B → c.BoundaryEdge → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (o : K × c.CutRows D 2) (b : B) (j : Index G D v.val) : ℂ :=
  s * ∑ η : c.InternalEdge → Fin D,
    siteCoeff w (o.2 v) (c.cutAtSite v η (L o.1 b)) j * residual v w U y o.2 (L o.1 b) η

theorem coefficient_support (v : c.Remaining) (t : IncidentEdge G v.val)
    (L : K → B → c.BoundaryEdge → Fin D) (f : B → Fin D)
    (hl : ∀ k b η, c.cutAtSite v η (L k b) t = f b)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (y : gaussianGraphOutsideSamples G D 2 v.val)
    (o : K × c.CutRows D 2) (b : B) (j : Index G D v.val)
    (hne : f b ≠ indexTag t j) : coefficient v L s w U y o b j = 0 := by
  unfold coefficient
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η _ ↦ ?_)
  rw [siteCoeff_support t _ _ _ _ (by rw [hl]; exact hne), zero_mul]

theorem kernel_expand (v : c.Remaining) (L : K → B → c.BoundaryEdge → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (hv : v.val ∈ U)
    (y : gaussianGraphOutsideSamples G D 2 v.val) (x : gaussianGraphSiteSample G D 2 v.val)
    (o : K × c.CutRows D 2) (b : B) :
    kernel c L s w U ((gaussianGraphSplit G D 2 v.val).symm (y, x)) o b =
      ∑ j, coefficient v L s w U y o b j * sampleEquiv x j := by
  simp only [kernel, cutAmplitude, Matrix.of_apply, coefficient, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Index G D v.val)))]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), residual_eq, site_expand w U hv,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end PEPSProofs.ReadoutBorn.SevenBoundary
