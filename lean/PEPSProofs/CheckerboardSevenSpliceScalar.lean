import PEPSProofs.CheckerboardSevenSpliceCollect
import PEPSProofs.CheckerboardSevenSpliceCharge
import PEPSProofs.CheckerboardSevenSpliceDrop

/-! A genuine subregion integral pays the entire unmarked block. -/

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

local instance joinedOutputs (G : SimpleGraph V) [DecidableRel G.Adj] (R S T : Finset V) (D : ℕ) :
    Fintype (SeamLabels G R S D × (Records G D R T × Output G D R)) :=
  instFintypeProd _ _

theorem expose_energy [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2) :
    energy (expose (net R (feed R S (start R T)) s w U z)) vacuum =
      energy (net R (start R (S ∪ T)) s w U z) vacuum := by
  let e : (SeamLabels G R S D × (Records G D R T × Output G D R)) ≃
      (Records G D R (S ∪ T) × Output G D R) :=
    (Equiv.prodAssoc _ _ _).symm.trans ((gather hr hs hd).prodCongr (Equiv.refl _))
  rw [column_energy _ vacuum_norm () (fun _ _ ↦ Subsingleton.elim _ _),
    column_energy _ vacuum_norm () (fun _ _ ↦ Subsingleton.elim _ _), ← e.sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rcases o with ⟨μ,k,σ⟩
  change ‖net R (feed R S (start R T)) s w U z (k,σ) (μ,())‖ ^ 2 =
    ‖net R (start R (S ∪ T)) s w U z (gather hr hs hd (μ,k),σ) ()‖ ^ 2
  simp only [net, feed, start_gather]

local instance blockRecords (G : SimpleGraph V) [DecidableRel G.Adj] (R T : Finset V) (D : ℕ) :
    Fintype ((Records G D R T × Output G D R) × Unit) := instFintypeProd _ _

theorem block_norm [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (w : V → Fin 2 → ℝ) (U : Finset V) (z : gaussianGraphSamples G D 2) :
    ‖blockOutput G D R S T w U z‖ ^ 2 =
      energy (net R (start R (S ∪ T)) (scaleAt D (powers G R (S ∪ T))) w U z) vacuum := by
  rw [blockOutput, launch, emission_norm, expose_energy hr hs hd, powers_collect hr hs hd]

theorem cost_initial [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) :
    blockCost (G := G) (D := D) R S (start R T)
      (scaleAt D (powers G R T + (bonds G R S).card)) w U r vacuum =
      initial G D R (S ∪ T) w U r := by
  exact lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) (block_norm hr hs hd w U z)

theorem initial_product [NeZero D] (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S)
    (w : V → Fin 2 → ℝ) (U : Finset V)
    {r : ℝ} (h : 1 ≤ r) :
    initial G D (R ∪ S) T w U r ≤
      initial G D R (S ∪ T) w U r * initial G D S T w U r := by
  let s := scaleAt D (powers G R T + (bonds G R S).card)
  let t := scaleAt D (powers G S T)
  have hd' := drop_block (G := G) (D := D) hd (start R T) (start S T) s t w U
    h vacuum vacuum vacuum_norm (start_zero hr hs hd)
  rw [← net_moment, ← net_moment, cost_initial hr hs hd] at hd'
  refine le_trans (le_of_eq ?_) hd'
  unfold initial
  rw [scaleAt_union hr hs hd]
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  have he := initial_energy hr hs hd w U z
  rw [scaleAt_union hr hs hd] at he
  exact he

/-- Dropping every outgoing direction works across any intermediate cut. No
extra factor is needed for the physical rows or for inactive vertices. -/
theorem charge_chain {M W : Finset V} (ht : T ⊆ M) (hm : M ⊆ W)
    (h : V → Option (Fin 2)) (U : Finset V) :
    charge G T W h U ≤ charge G M W h U * charge G T M h U := by
  have hd : Disjoint (W \ M) (M \ T) :=
    Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  have he : W \ T = (W \ M) ∪ (M \ T) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have h₁ : v ∈ T → v ∈ M := fun hv ↦ ht hv
    have h₂ : v ∈ M → v ∈ W := fun hv ↦ hm hv
    tauto
  have h' := initial_product (G := G) (D := 7) (Finset.sdiff_disjoint.mono_right ht)
    Finset.sdiff_disjoint hd (effectWeight 0 h) U (by norm_num : (1 : ℝ) ≤ 8 / 3)
  rw [Finset.sdiff_union_of_subset ht, ← he] at h'
  simpa only [charge_initial] using h'

end PEPSProofs.ReadoutBorn.SevenBoundary
