import PEPSProofs.CheckerboardDirectHolder
import PEPSProofs.CheckerboardDirectActivity

/-! One binary exterior component at D ≥ 10. The marked vertex v is in
the independent set K, while the first deletion r is outside the mask. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)

def deletion (root : ℝ≥0∞) (l e : ℝ) (m N z : ℕ) :=
  let A := ENNReal.ofReal single ^ l
  let F := ENNReal.ofReal extra ^ l
  let C := ENNReal.ofReal base ^ l
  root * (A * F) ^ 4 * (A ^ e * F ^ m * C ^ N * (ENNReal.ofReal premium ^ l) ^ z)

theorem deletion_power (root : ℝ≥0∞) {l e : ℝ} (hl : 0 < l) (he : 0 ≤ e) (m N z : ℕ) :
    deletion root l e m N z ^ (1 / l) =
      root ^ (1 / l) * ENNReal.ofReal ((single * extra) ^ (4 : ℕ) *
        (single ^ e * extra ^ m * base ^ N * premium ^ z)) := by
  have hInv : 0 ≤ 1 / l := by positivity
  have aux (x : ℝ≥0∞) (t : ℝ) : ((x ^ l) ^ t) ^ (1 / l) = x ^ t := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  have auxN (x : ℝ≥0∞) (k : ℕ) : ((x ^ l) ^ k) ^ (1 / l) = x ^ k := by
    rw [← ENNReal.rpow_natCast, aux, ENNReal.rpow_natCast]
  have ha := zero_le_one.trans costs.1
  have hf := zero_le_one.trans costs.2.1
  have hc := zero_le_one.trans costs.2.2.1
  have hp := zero_le_one.trans costs.2.2.2
  dsimp only [deletion]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hl.le, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    ENNReal.mul_rpow_of_nonneg _ _ hInv, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    ENNReal.mul_rpow_of_nonneg _ _ hInv, ENNReal.mul_rpow_of_nonneg _ _ hInv,
    auxN, aux, auxN, auxN, auxN,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (mul_nonneg ha hf),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hf, ENNReal.ofReal_pow hc, ENNReal.ofReal_pow hp,
    ← ENNReal.ofReal_rpow_of_nonneg ha he, mul_assoc]

def componentPrice (D L : ℕ) (s : ℝ) (n b m e z : ℕ) : ℝ :=
  let c := CheckerboardWeighted.ten
  (42 * (((1 / 2 : ℝ) ^ m * (D : ℝ)⁻¹ ^ b) *
    (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (n : ℝ) / L) * c.bulk ^ n))) ^ (s / 2) *
  ((single * extra) ^ 4 * (single ^ ((b : ℝ) / 2 + 2 * (n : ℝ) / L) *
    extra ^ e * base ^ (n + b) * premium ^ z))

variable {D L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

set_option maxHeartbeats 600000 in
theorem support (hD : 10 ≤ D) (H K : Finset TV) (y : H → Fin 2)
    (hHK : H ⊆ K) (hK : ∀ x ∈ K, ∀ z ∈ K, ¬(Γ).Adj x z)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K) (hf : v ∉ H)
    (r : TV) (hr : r ∈ S) (hrB : r ∉ B)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let W := closedSupportNeighborhood Γ S
    let b := supportBoundaryCount Γ S
    let e := ((S \ K).filter fun x ↦ supportDegree Γ S x ≤ 1).card
    (∫⁻ z, term H y B S v a s z ∂gaussianGraphLaw Γ D 2) ≤
      rootCost 2 s ^ (1 / l) * ENNReal.ofReal
        (componentPrice D L s S.card b (S \ K).card e (W ∩ K).card) := by
  intro l W b e
  have hC := cavity hD (by decide : 1 < 2) S B H K y hHK r hr hrB hS hK hs hs₁
  have he : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun x y : TV ↦ LinearOrder.toDecidableEq x y) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq TV ↦ @supportBoundaryCount TV _ d Γ _ S) he
  have hDiff := congrArg (fun d : DecidableEq TV ↦ @SDiff.sdiff (Finset TV)
    (@Finset.instSDiff _ d) S K) he
  have hPaid := congrArg (fun d : DecidableEq TV ↦ @Inter.inter (Finset TV)
    (@Finset.instInter _ d) (@closedSupportNeighborhood TV _ d Γ _ S) K) he
  dsimp only [CheckerboardPlan.leaves] at hC
  rw [← hBoundary, ← hDiff, ← hPaid] at hC
  have hl : 0 < l := (denseBath_holder_bounds hs₁.le).1
  have hm := activity hD H K y hHK hK B S v hv hvK hS a
  refine (holder (G := Γ) (by omega : D ≠ 0) H y B S v a hv hf hs hs₁).trans ?_
  refine le_trans (mul_le_mul' (ENNReal.rpow_le_rpow hm (by positivity : 0 ≤ s / 2))
    (ENNReal.rpow_le_rpow hC (by positivity : 0 ≤ 1 / l))) ?_
  let c := CheckerboardWeighted.ten
  let M := 42 * (((1 / 2 : ℝ) ^ (S \ K).card * (D : ℝ)⁻¹ ^ b) *
    (c.ratio ^ ((b : ℝ) / 2) * c.seam ^ (2 * (S.card : ℝ) / L) * c.bulk ^ S.card))
  have hM : 0 ≤ M := by
    have ht := zero_le_one.trans c.prices.1
    have hu := zero_le_one.trans c.prices.2
    have hw : 0 ≤ c.seam := mul_nonneg (by norm_num) hu
    unfold M
    positivity
  change ENNReal.ofReal M ^ (s / 2) * deletion (rootCost 2 s) l
    ((b : ℝ) / 2 + 2 * (S.card : ℝ) / L) e (S.card + b) (W ∩ K).card ^ (1 / l) ≤ _
  rw [deletion_power _ hl (by positivity), mul_left_comm,
    ENNReal.ofReal_rpow_of_nonneg hM (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
  exact le_rfl

end PEPSProofs.ReadoutBorn.CheckerboardDirect
