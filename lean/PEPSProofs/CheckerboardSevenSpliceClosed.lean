import PEPSProofs.CheckerboardSevenSpliceBudget

/-! Identify the fixed open column and keep all bonds to the earlier vertices as outputs. -/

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
variable {W : Finset V}

attribute [local instance] closedLabels openLabels labelPair labelOutput

abbrev Records (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (R T : Finset V) :=
  ↥(bonds G R T) → Fin D

def start [NeZero D] (R T : Finset V) (k : Records G D R T) (_ : Unit) (e : Rim G R) :=
  if h : e.val ∈ bonds G R T then k ⟨e.val,h⟩ else (0 : Fin D)

def recordsIn (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (T W : Finset V) :
    Records G D (W \ T) T ≃ ClosedBoundary (earlier G T W) D :=
  (earlierEquiv G T W).symm.arrowCongr (Equiv.refl _)

omit [DecidableRel G.Adj] in
theorem labels_closed (A : Finset (seedCut (G := G) R).BoundaryEdge)
    (e : ↥A) (k : ClosedBoundary A D) (b : OpenBoundary A D) :
    labels A D k b (seedBoundaryEquiv R e.val) = k e := by
  have he := congrFun (congrArg Prod.fst ((splitDimerBoundary A D).apply_symm_apply (k,b))) e
  simpa [labels, reorder] using
    (show (splitDimerBoundary A D).symm (k,b) e.val = k e from he)

theorem start_labels [NeZero D] (k : Records G D (W \ T) T) :
    labels (earlier G T W) D (recordsIn G D T W k) (fun _ ↦ 0) =
      port (start (W \ T) T) k () := by
  funext a
  obtain ⟨e, rfl⟩ := (seedBoundaryEquiv (G := G) (W \ T)).surjective a
  refine Eq.trans (b := start (W \ T) T k () e) ?_
    (congrArg (fun a : (seedCut (G := G) (W \ T)).BoundaryEdge ↦ start (W \ T) T k () a)
      ((seedBoundaryEquiv (G := G) (W \ T)).symm_apply_apply e).symm)
  change _ = if h : e.val ∈ bonds G (W \ T) T then k ⟨e.val,h⟩ else 0
  by_cases he : e ∈ earlier G T W
  · rw [labels_closed _ ⟨e,he⟩, dite_eq_left ((mem_earlier e).mp he)]
    rfl
  · rw [labels_open _ ⟨e,he⟩, dite_eq_right (mt (mem_earlier e).mpr he)]

def vacuum : Input Unit Unit := WithLp.toLp 2 fun _ ↦ 1

theorem vacuum_norm : ‖vacuum‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [vacuum]

theorem start_energy [NeZero D] (T W : Finset V)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2) :
    (∑ o, ‖testKernel (earlier G T W) D w U z o (fun _ ↦ 0)‖ ^ 2) =
      energy (net (W \ T) (start (W \ T) T) (scaleAt D (powers G (W \ T) T)) w U z) vacuum := by
  rw [column_energy _ vacuum_norm () (fun _ _ ↦ Subsingleton.elim _ _)]
  rw [← ((recordsIn G D T W).prodCongr (rowsIn G D (W \ T))).sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [net_entry]
  change ‖(Real.sqrt (denominator (earlier G T W) D) : ℂ)⁻¹ *
    (RegionCut G (W \ T)).cutAmplitude (weightedRows (gaussianGraphRows z) w) U
      (rowsIn G D (W \ T) o.2) (labels (earlier G T W) D (recordsIn G D T W o.1) (fun _ ↦ 0))‖ ^ 2 = _
  rw [start_labels, denominator_powers]
  rfl

def initial (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) [NeZero D]
    (R T : Finset V) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :=
  moment (gaussianGraphLaw G D 2)
    (net R (start R T) (scaleAt D (powers G R T)) w U) r vacuum

theorem charge_initial (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V)
    (h : V → Option (Fin 2)) (U : Finset V) :
    charge G T W h U = initial G 7 (W \ T) T (effectWeight 0 h) U (8 / 3) := by
  exact lintegral_congr fun z ↦ congrArg (readoutInverseEnergy (8 / 3))
    (start_energy T W (effectWeight 0 h) U z)

end PEPSProofs.ReadoutBorn.SevenBoundary
