import PEPSProofs.CheckerboardSignedBlockPrice

/-! The one-block and measured physical-block representations of the signed ray. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {p k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Treat an unmeasured sample as a single block without changing its rows. -/
theorem cbSigned_one_block {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g ν (law (Fin k × I))) :
    ∃ P : Ω → Sample (Fin 1 × (Fin k × I)),
      MeasurePreserving P ν (law (Fin 1 × (Fin k × I))) ∧
      ∀ ω, g ω = closedRowBlock 0 (P ω) := by
  let e : Fin k × I ≃ Fin 1 × (Fin k × I) :=
    ⟨fun q ↦ (0, q), Prod.snd, fun _ ↦ rfl, fun q ↦ Prod.ext (Subsingleton.elim _ _) rfl⟩
  refine ⟨reindexSample e ∘ g, (reindexSample_measurePreserving e).comp hg, ?_⟩
  intro ω
  ext ⟨q, j⟩
  simp only [Function.comp_apply, closedRowBlock, gaussianArrayColumns, reindexSample,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  simp
  change (g ω) (q, j) = (g ω) (((Fintype.equivFin (Fin k × I)).symm ((Fintype.equivFin _) q)), j)
  rw [Equiv.symm_apply_apply]

def CbSignedRay (ν : Measure Ω) (r : Fin p) (g : Ω → Sample (Fin k × I)) (z z₀ z' : Ω → ℝ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      ∃ (P : Ω → Sample (Fin p × (Fin k × I))) (T : Fin p → Matrix I I ℂ),
        MeasurePreserving P ν (law (Fin p × (Fin k × I))) ∧
        (∀ ω, g ω = closedRowBlock r (P ω)) ∧
        (∀ v, (T v).PosSemidef) ∧ 0 < (T r).trace.re ∧
        ∀ ω, checkerboardLaplaceRayReadout z z₀ z' s u ω =
          ∑ v, gaussianProbeTrace (T v) (closedRowBlock v (P ω))

theorem cbSigned_full_ray {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g ν (law (Fin k × I)))
    (A A₀ A' : Matrix I I ℂ) (hA : A.PosSemidef) (hA₀ : A₀.PosSemidef) (hA' : A'.PosSemidef)
    (ha : A.trace = 1) (ha₀ : A₀.trace = 1) (ha' : A'.trace = 1) :
    CbSignedRay ν (0 : Fin 1) g (gaussianProbeTrace A ∘ g) (gaussianProbeTrace A₀ ∘ g)
      (gaussianProbeTrace A' ∘ g) := by
  intro s hs u hu
  obtain ⟨P, hP, he⟩ := cbSigned_one_block hg
  let T := s • A + (1 - s) • (u • A₀ + (1 - u) • A')
  have hT : T.PosSemidef := (hA.smul hs.1.le).add
    (((hA₀.smul hu.1.le).add (hA'.smul (sub_nonneg.mpr hu.2.le))).smul (sub_nonneg.mpr hs.2.le))
  refine ⟨P, fun _ ↦ T, hP, he, fun _ ↦ hT, ?_, ?_⟩
  · simp only [T, Matrix.trace_add, Matrix.trace_smul, ha, ha₀, ha', Complex.real_smul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.one_re]
    linarith
  intro ω
  simp only [checkerboardLaplaceRayReadout, Function.comp_apply, he, Fin.sum_univ_one, T,
    gaussianProbeTrace, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.add_re]

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
  (c : Cut G) (x : V) (hx : x ∉ c.removed)

/-- With a projected root, the ordinary readout includes all physical rows
and the other two readouts use the same selected outcome. -/
theorem cbSigned_slice_ray (r : Fin p) (A A₀ : SiteRows G D p) (U U₀ U' : Finset V)
    (hU : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram A₀ U₀).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram A U').trace ≠ 0) :
    let d := c.fullDeletion x
    let K := checkerboardRootInputCoefficient c x hx (D := D)
    let g := checkerboardSliceSample c x hx (D := D) r
    let g₀ := checkerboardFullSample c x hx (D := D) (p := p)
    CbSignedRay (gaussianGraphSiteLaw G D p x) r g
      (gaussianProbeTrace (K (d.cutState A U)) ∘ g)
      (gaussianProbeTrace (K (d.cutState A₀ U₀)) ∘ g₀)
      (gaussianProbeTrace (K (d.cutState A U')) ∘ g) := by
  intro d K g g₀ s hs u hu
  let β := (1 - s) * u
  let γ := (1 - s) * (1 - u)
  have hβ : 0 < β := mul_pos (sub_pos.mpr hs.2) hu.1
  have hγ : 0 < γ := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hu.2)
  obtain ⟨P, hP, hg, hY⟩ := checkerboardGraphRootRay_slice c x hx r
    (d.cutState A U) (d.cutState A₀ U₀) (d.cutState A U') s β γ
  have hp (B : SiteRows G D p) (W : Finset V) : (K (d.cutState B W)).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef _ _)
  refine ⟨P, _, hP, hg, checkerboardRootRayBlocks_posSemidef r _ _ _
    (hp A U) (hp A₀ U₀) (hp A U') hs.1.le hβ.le hγ.le, ?_, ?_⟩
  · simp only [checkerboardRootRayBlocks, ite_true, K, d, Matrix.trace_add, Matrix.trace_smul,
      checkerboardRootInputCoefficient_trace c x hx A U hU,
      checkerboardRootInputCoefficient_trace c x hx A₀ U₀ hU₀,
      checkerboardRootInputCoefficient_trace c x hx A U' hU', Complex.real_smul, Complex.add_re,
      Complex.re_ofReal_mul, Complex.one_re]
    have hs' := hs.1
    positivity
  intro ω
  refine Eq.trans ?_ (hY ω)
  simp only [checkerboardLaplaceRayReadout, Function.comp_apply, K, g, g₀, β, γ]
  ring

end PEPSProofs.ReadoutBorn
