import PEPSProofs.GaugeGroupingFiniteGluing
import PEPSProofs.CheckerboardSevenOpenLabels

/-! Identify the cut amplitude with TNLean's actual open-region network. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}

abbrev RegionCut (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :=
  seedCut (G := G) Rᶜ

abbrev Rim (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :=
  {e : Edge G // IsRegionBoundaryEdge R e}

abbrev Core (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :=
  {e : Edge G // e.val.1 ∈ R ∧ e.val.2 ∈ R}

abbrev Output (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (R : Finset V) :=
  (v : R) → Fin 2 ⊕ SiteIndex G D v.val

def sitesIn (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    R ≃ (RegionCut G R).Remaining :=
  Equiv.subtypeEquivRight fun _ ↦ by simp [RegionCut, seedCut]

def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    Core G R ≃ (RegionCut G R).InternalEdge :=
  Equiv.subtypeEquivRight fun _ ↦ by simp [IsInternal, RegionCut, seedCut]

def rowsIn (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (R : Finset V) :
    Output G D R ≃ (RegionCut G R).CutRows D 2 :=
  Equiv.piCongrLeft' (fun v : R ↦ Fin 2 ⊕ SiteIndex G D v.val) (sitesIn G R)

theorem rowsIn_site (σ : Output G D R) (v : R) :
    rowsIn G D R σ (sitesIn G R v) = σ v := by
  rfl

theorem local_labels (η : Core G R → Fin D) (θ : Rim G R → Fin D) (v : R) :
    (RegionCut G R).cutAtSite (sitesIn G R v)
      (η ∘ (edgesIn G R).symm) (θ ∘ (seedBoundaryEquiv R).symm) =
      fun e ↦ (graphRegionIncidentConfigEquiv R).symm (η, θ)
        ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩ := by
  funext e
  have he := (graphRegionIncidentConfigEquiv R).apply_symm_apply (η, θ)
  unfold cutAtSite
  split
  · rename_i hi
    let k := (edgesIn G R).symm ⟨e.val, hi⟩
    have h := congrFun (congrArg Prod.fst he) k
    rw [graphRegionIncidentConfigEquiv_apply_internal] at h
    exact h.symm
  · rename_i hb
    let k : Rim G R := (seedBoundaryEquiv R).symm
      ⟨e.val, (RegionCut G R).boundary_of_not_internal (sitesIn G R v) e hb⟩
    have h := congrFun (congrArg Prod.snd he) k
    rw [graphRegionIncidentConfigEquiv_apply_boundary] at h
    exact h.symm

def physicalField (A : SiteRows G D 2) (U : Finset V) (v : V) (i : SiteIndex G D v)
    (o : Fin 2 ⊕ SiteIndex G D v) := partialAmplitude A U v o i

/-- Active physical rows and inactive identity rows share the same alphabet. -/
theorem cut_region (A : SiteRows G D 2) (U : Finset V)
    (θ : Rim G R → Fin D) (σ : Output G D R) :
    (RegionCut G R).cutAmplitude A U (rowsIn G D R σ) (θ ∘ (seedBoundaryEquiv R).symm) =
      graphOpenRegionNetwork (physicalField A U) R θ σ := by
  rw [graphOpenRegionNetwork_eq_sum_internal, cutAmplitude, Matrix.of_apply,
    ← ((edgesIn G R).arrowCongr (Equiv.refl (Fin D))).sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← (sitesIn G R).prod_comp]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [rowsIn_site]
  exact congrArg (partialAmplitude A U v.val (σ v)) (local_labels η θ v)

variable {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

def port (L : K → B → Rim G R → Fin D) (k : K) (b : B) :=
  L k b ∘ (seedBoundaryEquiv R).symm

def net (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (o : K × Output G D R) (b : B) :=
  s * graphOpenRegionNetwork (physicalField (weightedRows (gaussianGraphRows z) w) U)
    R (L o.1 b) o.2

omit [Fintype K] [Fintype B] in
theorem net_entry (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (o : K × Output G D R) (b : B) :
    net R L s w U z o b =
      kernel (RegionCut G R) (port L) s w U z (o.1, rowsIn G D R o.2) b := by
  unfold net kernel port
  rw [cut_region]

omit [Fintype K] [Fintype B] in
theorem net_measurable (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (o : K × Output G D R) (b : B) :
    Measurable (fun z ↦ net R L s w U z o b) := by
  simp_rw [net_entry]
  exact kernel_measurable _ _ _ _ _ _

theorem net_energy (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) :
    energy (net R L s w U z) ψ =
      energy (kernel (RegionCut G R) (port L) s w U z) ψ := by
  rw [energy_eq, energy_eq, ← ((Equiv.refl K).prodCongr (rowsIn G D R)).sum_comp]
  simp_rw [net_entry]
  rfl

theorem net_moment (R : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (r : ℝ) (ψ : Input B J) :
    moment (gaussianGraphLaw G D 2) (net R L s w U) r ψ =
      moment (gaussianGraphLaw G D 2) (kernel (RegionCut G R) (port L) s w U) r ψ := by
  exact lintegral_congr fun z ↦ congrArg _ (net_energy R L s w U z ψ)

end PEPSProofs.ReadoutBorn.SevenBoundary
