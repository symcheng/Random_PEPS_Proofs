import PEPSProofs.ReadoutDeletionFiniteSupport
import PEPSProofs.ReadoutDeletionWideUniform
import PEPSProofs.ReadoutContourCountFiniteDSixteen

/-! Pass from the sharp finite-D support weights to the actual weighted
per-step error, uniformly in torus size and ordering. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- A contour-tail certificate for the manuscript's sharp finite-D
charges. -/
def ReadoutFiniteTail (d q ρ : ℝ) : Prop :=
  ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (root : TorusVertex L L) (R : ℕ) (sizes : Finset ℕ),
      L₀ ≤ L → (∀ n ∈ sizes, R ≤ n) →
      ∑ n ∈ sizes, ∑ S : RootedTorusSupport root n,
        readoutFiniteSeamCharge d ^ ((n : ℝ) / L) *
          readoutWideSizeCharge d q ^ n * edgeCharge d ^ supportBoundaryCount (torusGraph L L) S.val ≤ C * ρ ^ R

set_option maxHeartbeats 1000000 in
/-- Transfer any certified sharp contour-tail rate to the Gaussian
PEPS readout per-step bound, using the centered moment. -/
theorem finiteBond_torusStepError_uniform_of_sharpMoment
    (d : ℕ) (hd : 4 < d) {q ρ : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hMoment : TorusWideSharpMomentBound d q)
    (hContour : ReadoutFiniteTail ((d + 1 : ℕ) : ℝ) q ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError (d + 1) q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  obtain ⟨L₀, C, hC, hTail⟩ := hContour
  let D := ((d + 1 : ℕ) : ℝ)
  have hD : 4 < D := by
    change (4 : ℝ) < ((d + 1 : ℕ) : ℝ)
    exact_mod_cast (show 4 < d + 1 by omega)
  have hD2 : 4 < D ^ 2 := by nlinarith
  have hc : 0 ≤ cavityCharge D := zero_le_one.trans (one_le_cavityCharge_of_large hD)
  have hc2 : 0 ≤ cavityCharge (D ^ 2) := zero_le_one.trans (one_le_cavityCharge_of_large hD2)
  let K := (nativePathConditionalCost (d + 1)).toReal ^ (1 / 4 : ℝ) * (Real.sqrt 96 * cavityCharge D ^ (4 : ℕ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine torusStepError_uniform_of_large (Nat.succ_ne_zero d) hq hq₁ hρ hρ₁
    (C₀ := (K + 1) * C) (by positivity) L₀ ?_
  intro L _ _ _ hL H v R hv
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  let Q := torusGraph L L
  let B := torusPrefixBall v R
  let U := exteriorRootComponents Q B v
  let b := fun S : Finset (TorusVertex L L) ↦ supportBoundaryCount Q S
  let f (S : Finset (TorusVertex L L)) :=
    readoutFiniteSeamCharge D ^ ((S.card : ℝ) / L) * readoutWideSizeCharge D q ^ S.card * edgeCharge D ^ b S
  have hf (S : Finset (TorusVertex L L)) : 0 ≤ f S := by
    unfold f readoutFiniteSeamCharge readoutWideSizeCharge edgeCharge
    have hK' : 0 ≤ spinCharge D := zero_le_one.trans (deletion_spinCharge_one_le (by linarith))
    positivity
  have h4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hStep := readoutStep_integral_le_support_sum (G := Q) hq hq₁ (Nat.succ_ne_zero d) H B v hv
    (by simp [B, torusPrefixBall]) (fun S ↦ K * f S) (fun S _ ↦ mul_nonneg hK (hf S)) (by
      intro h a S hS
      obtain ⟨hvS, _, hSB⟩ := (mem_exteriorRootComponents Q B v S).mp hS
      have hConn := connected_of_mem_exteriorRootComponents Q hS
      exact torus_finite_sharpExteriorContribution_charge hq hq₁ h4 d hd
        (history H h) B S v a hvS (by simp [history, hv]) hConn hSB
        (hMoment L h4 H v R hv h a S hvS hConn hSB))
  have hSmall := readoutExterior_sum_le_rooted_torus_sum v R f hf
  let sizes := Finset.Icc (R + 2) (Fintype.card (TorusVertex L L))
  have hTail' := hTail L v R sizes ((le_max_right _ _).trans hL)
    (fun n hn ↦ (show R ≤ R + 2 by omega).trans (Finset.mem_Icc.mp hn).1)
  have hSum : (∑ n ∈ sizes, ∑ S : RootedTorusSupport v n, f S.val) ≤ C * ρ ^ R := by
    refine le_trans ?_ hTail'
    apply le_of_eq
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [f, b, Q, D, S.property.2.1]
  change torusStepError (d + 1) q H v R ≤ _
  calc
    _ ≤ (1 - 2 * q) / 2 * ∑ S ∈ U, K * f S := hStep
    _ = ((1 - 2 * q) / 2 * K) * ∑ S ∈ U, f S := by
      rw [← Finset.mul_sum]
      exact (mul_assoc _ K _).symm
    _ ≤ ((1 - 2 * q) / 2 * K) * (C * ρ ^ R) :=
      mul_le_mul_of_nonneg_left (hSmall.trans hSum) (mul_nonneg (by linarith) hK)
    _ ≤ _ := by
      have hk : (1 - 2 * q) / 2 * K ≤ (K + 1) * (1 - 2 * q) := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * q by linarith) hK]
      convert mul_le_mul_of_nonneg_right hk (mul_nonneg hC.le (pow_nonneg hρ.le _)) using 1
      ring

/-- The D≥16 and q≥1/16 row uses the certified sharp contour rate. -/
theorem sixteen_torusStepError_uniform_of_sharpMoment
    (d : ℕ) (hd : 16 ≤ d + 1) {q ρ : ℝ} (hq : 1 / 16 ≤ q) (hq₁ : q < 1 / 2)
    (hρ₀ : 99858 / 100000 < ρ) (hρ₁ : ρ < 1) (hMoment : TorusWideSharpMomentBound d q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)]
        (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
        torusStepError (d + 1) q H v R ≤ C * (1 - 2 * q) * ρ ^ R := by
  refine finiteBond_torusStepError_uniform_of_sharpMoment d (by omega) (by linarith : 0 < q)
    hq₁ (by linarith : 0 < ρ) hρ₁.le hMoment ?_
  exact finiteD_sixteen_weighted_rootedTorusSupportTail_manuscript (by exact_mod_cast hd) hq hq₁.le hρ₀ hρ₁

end PEPSProofs.ReadoutBorn
