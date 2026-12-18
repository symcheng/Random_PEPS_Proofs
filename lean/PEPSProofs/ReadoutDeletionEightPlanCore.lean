import PEPSProofs.ReadoutDeletionEightCostSeed
import PEPSProofs.ReadoutDeletionEightDimerDimensionBlock
import PEPSProofs.ReadoutDeletionNearHalfPlan

/-! Geometry gives the order and the previously closed labels.
The same certified core order serves both active sets. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]

attribute [local instance] ReadoutGraphDimer.endpointClosedFintype

/-- One geometric deletion class, indexed by the previously removed
set and the vertices of the new block. -/
inductive ReadoutEightCoreBlock (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    Finset V → Type _
  | seed (P : ReadoutGraphDimer G) : ReadoutEightCoreBlock G R P.sites
  | startup (v : V) (S : Finset (IncidentEdge G v))
      (hS : ReadoutEightClosedLegs G v R S) (hi : 1 ≤ S.card) :
      ReadoutEightCoreBlock G R {v}
  | singleton (v : V) (S : Finset (IncidentEdge G v))
      (hS : ReadoutEightClosedLegs G v R S) (hi : 2 ≤ S.card) (hi' : S.card ≤ 4) :
      ReadoutEightCoreBlock G R {v}
  | dimer (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
      (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
      (hcL : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
      (hcR : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
      (hS : ∀ e ∈ S, ∀ v : P.outside.Remaining,
        (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∈ R) :
      ReadoutEightCoreBlock G R P.sites

variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

def ReadoutEightCoreBlock.tariff {R C : Finset V} (block : ReadoutEightCoreBlock G R C) : ℝ≥0∞ :=
  match block with
  | .seed _ => readoutEightStartupDimerMoment ^ (3 / 4 : ℝ)
  | .startup .. => readoutEightStartupSingletonMoment ^ (3 / 4 : ℝ)
  | .singleton _ S .. => ENNReal.ofReal (readoutEightSingletonTariff S.card)
  | .dimer _ _ i j .. => ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ)

private theorem startup_rpow_cancel (u : ℝ≥0∞) :
    (u ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = u := by
  rw [← ENNReal.rpow_mul, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, ENNReal.rpow_one]

/-- Every geometric block gives its moment on the exact noisy-row
contraction. Only its fresh block has to be traced. -/
theorem ReadoutEightCoreBlock.moment {R C : Finset V} (block : ReadoutEightCoreBlock G R C)
    (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (U : Finset V) (hRU : Disjoint R U)
    (hTr : ∀ v ∈ C, h v = none) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) (8 / 3)
      (block.tariff ^ (4 / 3 : ℝ)) := by
  cases block with
  | seed P =>
    simpa only [ReadoutEightCoreBlock.tariff, startup_rpow_cancel] using
      (P.readoutCut_traced_seed_moment hD hq hq₁ h U
        (hTr _ (by simp [ReadoutGraphDimer.sites])) (hTr _ (by simp [ReadoutGraphDimer.sites])))
  | startup v S hS hi =>
    simpa only [ReadoutEightCoreBlock.tariff, startup_rpow_cancel] using
      (readoutCut_traced_startup_singleton_moment hD hq hq₁ h U v (hTr _ (by simp)) R hRU S hS hi)
  | singleton v S hS hi hi' =>
    exact readoutCut_traced_ordinary_singleton_moment hD hq hq₁ h U v (hTr _ (by simp)) R hRU S hS hi hi'
  | dimer P S i j hi hij hj hcL hcR hS =>
    exact P.readoutCut_traced_dimer_tariff hD hq hq₁ h U
      (hTr _ (by simp [ReadoutGraphDimer.sites])) (hTr _ (by simp [ReadoutGraphDimer.sites]))
      S hi hij hj hcL hcR (fun e he v hv ↦ Finset.disjoint_left.mp hRU (hS e he v hv))

/-- A sequence of disjoint blocks where each block can use labels
closed by the previous blocks. -/
inductive ReadoutEightCoreOrder (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V → Finset V → Type _
  | done (R : Finset V) : ReadoutEightCoreOrder G R ∅
  | step {R A C : Finset V} (block : ReadoutEightCoreBlock G R A)
      (hAC : Disjoint A C) (tail : ReadoutEightCoreOrder G (R ∪ A) C) :
      ReadoutEightCoreOrder G R (A ∪ C)

def ReadoutEightCoreOrder.tariff {R C : Finset V} (order : ReadoutEightCoreOrder G R C) : ℝ≥0∞ :=
  match order with
  | .done _ => 1
  | .step block _ tail => block.tariff * tail.tariff

omit [Fintype V] in
private theorem readoutEight_disjoint_after_delete {R A U : Finset V} (hRU : Disjoint R U) :
    Disjoint (R ∪ A) (U \ A) := by
  apply Finset.disjoint_left.mpr
  intro v hv hU
  rw [Finset.mem_union] at hv
  rcases Finset.mem_sdiff.mp hU with ⟨hU, hA⟩
  exact hv.elim (fun hR ↦ Finset.disjoint_left.mp hRU hR hU) hA

/-- Compile the geometric order into the existing conditional deletion
plan at exponent 8/3. -/
def ReadoutEightCoreOrder.compile {R C : Finset V} (order : ReadoutEightCoreOrder G R C)
    (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (U : Finset V) (hRU : Disjoint R U) (hTr : ∀ v ∈ C, h v = none) :
    ReadoutCutRatioPlan (G := G) (D := D) q h (8 / 3) U C := by
  induction order generalizing U with
  | done R => exact .done _
  | @step R A C block hAC tail ih =>
    exact .delete hAC (block.tariff ^ (4 / 3 : ℝ))
      (block.moment hD hq hq₁ h U hRU (fun v hv ↦ hTr v (Finset.mem_union_left _ hv)))
      (ih (U \ A) (readoutEight_disjoint_after_delete hRU)
        (fun v hv ↦ hTr v (Finset.mem_union_right _ hv)))

theorem ReadoutEightCoreOrder.compile_cost {R C : Finset V} (order : ReadoutEightCoreOrder G R C)
    (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (U : Finset V) (hRU : Disjoint R U) (hTr : ∀ v ∈ C, h v = none) :
    (order.compile hD hq hq₁ h U hRU hTr).cost = order.tariff ^ (4 / 3 : ℝ) := by
  induction order generalizing U with
  | done R =>
    simp [ReadoutEightCoreOrder.compile, ReadoutCutRatioPlan.cost, ReadoutEightCoreOrder.tariff]
  | @step R A C block hAC tail ih =>
    change block.tariff ^ (4 / 3 : ℝ) *
      (tail.compile hD hq hq₁ h (U \ A) (readoutEight_disjoint_after_delete hRU)
        (fun v hv ↦ hTr v (Finset.mem_union_right _ hv))).cost =
      (block.tariff * tail.tariff) ^ (4 / 3 : ℝ)
    rw [ih, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The same geometric order bounds the actual core moment for each
active set with the same product of numerical factors. -/
theorem ReadoutEightCoreOrder.moment {R C : Finset V} (order : ReadoutEightCoreOrder G R C)
    (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (U : Finset V) (hRU : Disjoint R U) (hTr : ∀ v ∈ C, h v = none) :
    ReadoutCutRatioMoment (G := G) (D := D) C q h U (U \ C) (8 / 3)
      (order.tariff ^ (4 / 3 : ℝ)) := by
  rw [← order.compile_cost hD hq hq₁ h U hRU hTr]
  exact readoutCutRatioPlan_moment hq hq₁ (by omega : D ≠ 0) h (by norm_num)
    (order.compile hD hq hq₁ h U hRU hTr)

end PEPSProofs.ReadoutBorn
