import PEPSProofs.CheckerboardJointSampling
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! Paper-scale bounds for ext:thm:checkerboardsixqubits. The two samplers
use a single accuracy radius. Their counted arithmetic costs are bounded
by the same monomial, with integer degree independent of the torus size,
the choice of color, the protocol and the accuracy parameters. -/

open TNLean.PEPS (TorusVertex torusGraph)
open MeasureTheory

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV)

variable {L D p : ℕ}

def checkerboardScale (L : ℕ) (ε η : ℝ) : ℝ := ((L * L : ℕ) : ℝ) / (ε * η)

theorem checkerboardScale_bounds (hL : 4 ≤ L) {ε η : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    2 ≤ checkerboardScale L ε η ∧ ((L * L : ℕ) : ℝ) ≤ checkerboardScale L ε η := by
  have hn : 2 ≤ ((L * L : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ L * L from le_trans (by decide : 2 ≤ 4 * 4) (Nat.mul_le_mul hL hL))
  have hprod : ε * η ≤ 1 := (mul_le_of_le_one_left hη.le hε₁).trans hη₁
  have hx := le_div_self (Nat.cast_nonneg (α := ℝ) (L * L)) (mul_pos hε hη) hprod
  exact ⟨hn.trans hx, hx⟩

def checkerboardLogFactor (C β : ℝ) : ℝ :=
  (1 + 4 / β * Real.log (prefixRadiusFactor (C * Real.exp β) β)) / Real.log 2 + 4 / β

theorem checkerboard_logFactor_pos (C : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < checkerboardLogFactor C β := by
  have hlog := Real.log_nonneg (show 1 ≤ prefixRadiusFactor (C * Real.exp β) β from le_max_left _ _)
  unfold checkerboardLogFactor
  positivity

theorem checkerboard_radius_log [NeZero L] [Fact (1 < L)]
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hL : 4 ≤ L)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    (sharpSparseSamplingRadius L 1 1 (C * Real.exp β) (Real.exp (-β)) ε η : ℝ) ≤
      checkerboardLogFactor C β * Real.log (checkerboardScale L ε η) := by
  let F := prefixRadiusFactor (C * Real.exp β) β
  let X := checkerboardScale L ε η
  have hF : 1 ≤ F := le_max_left _ _
  have hX : 2 ≤ X := (checkerboardScale_bounds hL hε hε₁ hη hη₁).1
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hf : 0 < F := zero_lt_one.trans_le hF
  have hr := sharpSparseSamplingRadius_le_log (L := L) (k := 1) (p := 1)
    (by decide) (by decide) (mul_pos hC (Real.exp_pos β)) (Real.exp_pos (-β))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)) hε hε₁ hη hη₁
  simp only [Real.log_exp, neg_neg, one_mul, mul_div_assoc] at hr
  have hlog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 := Real.log_nonneg hF
  have habsorb := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (1 + 4 / β * Real.log F) / Real.log 2 by positivity)
  rw [div_mul_cancel₀ _ h2.ne'] at habsorb
  refine hr.trans ?_
  change 1 + 4 / β * Real.log (F * X) ≤
    ((1 + 4 / β * Real.log F) / Real.log 2 + 4 / β) * Real.log X
  rw [Real.log_mul hf.ne' hx.ne']
  linarith only [habsorb]

theorem checkerboard_real_power {x n t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hx : 1 ≤ x) (hnx : n ≤ x) (he : n / t = x) :
    (n ^ 2 / t) ^ a ≤ x ^ ⌈2 * a⌉₊ := by
  have hx₀ := zero_le_one.trans hx
  have harg : n ^ 2 / t ≤ x ^ (2 : ℕ) := by
    rw [sq, mul_div_assoc, he, sq]
    exact mul_le_mul_of_nonneg_right hnx hx₀
  calc
    _ ≤ (x ^ (2 : ℕ)) ^ a := Real.rpow_le_rpow (by positivity) harg ha
    _ = x ^ (2 * a) := by rw [← Real.rpow_natCast_mul hx₀]; norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)

/-- Account for one rotation of the full basis array for a fixed order,
or up to one rotation per measurement for an adaptive transcript. -/
theorem checkerboard_two_costs {m n x b w W : ℝ} {k : ℕ}
    (hm : 0 ≤ m) (hmn : m ≤ n) (hnx : n ≤ x) (hx : 1 ≤ x)
    (hb : 0 ≤ b) (hW : 0 ≤ W) (hw : w ≤ W * x ^ k) :
    b * n + m * w ≤ (b + W) * x ^ (k + 2) ∧
      m * (b * n + w) ≤ (b + W) * x ^ (k + 2) := by
  have hx₀ := zero_le_one.trans hx
  have hn : n ≤ x ^ (k + 1) :=
    hnx.trans (le_self_pow₀ hx (by omega))
  have hw' := hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega : k ≤ k + 1)) hW)
  have hmul (r : ℝ) (hrx : r ≤ x) :
      r * (b * n) ≤ b * x ^ (k + 2) := by
    rw [pow_succ, ← mul_assoc b _ x, mul_comm _ x]
    exact mul_le_mul hrx (mul_le_mul_of_nonneg_left hn hb)
      (mul_nonneg hb (hm.trans hmn)) hx₀
  have hmW : m * w ≤ W * x ^ (k + 2) := by
    rw [pow_succ, ← mul_assoc W _ x, mul_comm _ x]
    exact (mul_le_mul_of_nonneg_left hw' hm).trans
      (mul_le_mul_of_nonneg_right (hmn.trans hnx) (by positivity))
  rw [add_mul, mul_add]
  exact ⟨add_le_add (by simpa only [one_mul] using hmul 1 hx) hmW,
    add_le_add (hmul m (hmn.trans hnx)) hmW⟩

def checkerboardDegree (D : ℕ) (β : ℝ) : ℕ :=
  ⌈2 * (32 * Real.log D / β)⌉₊ + 2

def checkerboardRunConstant (D p : ℕ) (C β : ℝ) : ℝ :=
  let a := 32 * Real.log D / β
  let F := prefixRadiusFactor (C * Real.exp β) β
  2 * (p : ℝ) ^ 2 * D ^ 4 + p * ((3 * p + 10) * ((D : ℝ) ^ (824 : ℕ) * F ^ a) + 4)

theorem checkerboard_runConstant_pos (D : ℕ) (hp : 1 < p) (C β : ℝ) :
    0 < checkerboardRunConstant D p C β := by
  have hp₀ : 0 < p := by omega
  have hf : 0 ≤ prefixRadiusFactor (C * Real.exp β) β := zero_le_one.trans (le_max_left _ _)
  unfold checkerboardRunConstant
  dsimp only
  positivity

theorem checkerboard_polynomial_cost {m : ℕ} (hD : 6 ≤ D) (p : ℕ)
    (hL : 4 ≤ L) (hm : m ≤ L * L) (C : ℝ) {β ε η : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let a := 32 * Real.log D / β
    let F := prefixRadiusFactor (C * Real.exp β) β
    let X := checkerboardScale L ε η
    let P := checkerboardRunConstant D p C β * X ^ checkerboardDegree D β
    let v := (3 * (p : ℝ) + 10) * (((D : ℝ) ^ (824 : ℕ) * F ^ a) *
      (((L * L : ℕ) : ℝ) ^ 2 / (ε * η)) ^ a) + 4
    (denseBathBasisRowsCount L D p : ℝ) + (m : ℝ) * p * v ≤ P ∧
      (m : ℝ) * (denseBathBasisRowsCount L D p + p * v) ≤ P := by
  intro a F X P v
  let b := 2 * (p : ℝ) ^ 2 * D ^ 4
  let W := (p : ℝ) * ((3 * p + 10) * ((D : ℝ) ^ (824 : ℕ) * F ^ a) + 4)
  have hF : 0 ≤ F := zero_le_one.trans (le_max_left _ _)
  have hlog := Real.log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast (by omega : 1 ≤ D))
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨hx,hn⟩ := checkerboardScale_bounds hL hε hε₁ hη hη₁
  have hX : 1 ≤ X := le_trans (by norm_num : (1 : ℝ) ≤ 2) hx
  have hpw := checkerboard_real_power (mul_pos hε hη) ha hX hn rfl
  have hw : (p : ℝ) * v ≤ W * X ^ ⌈2 * a⌉₊ := by
    unfold W v
    rw [mul_assoc (p : ℝ) _ (X ^ _), add_mul _ 4 (X ^ _), mul_assoc _ _ (X ^ _)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw (by positivity)) (by positivity)
    · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hX)
  have hB : (denseBathBasisRowsCount L D p : ℝ) = b * ((L * L : ℕ) : ℝ) := by
    unfold denseBathBasisRowsCount b
    push_cast
    ring
  rw [hB, mul_assoc (m : ℝ) (p : ℝ) v]
  exact checkerboard_two_costs (b := b) (W := W) (Nat.cast_nonneg m) (by exact_mod_cast hm) hn hX
    (by unfold b; positivity) (by unfold W; positivity) hw

/-- At a given size, color and accuracy, one radius works for *every*
fixed order and *every* stopping protocol. The Gaussian bad event is
taken separately for each such choice, as in the manuscript. -/
def CheckerboardPaperAt (L D p : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]
    (color : Set (TorusVertex L L)) (H B : ℝ) (d : ℕ) (ε η : ℝ) : Prop :=
  let G := torusGraph L L
  let μ := gaussianGraphLaw G D p
  let X := checkerboardScale L ε η
  ∃ r : ℕ, (r : ℝ) ≤ H * Real.log X ∧
    (∀ m (e : Fin m ↪ TorusVertex L L), (∀ i, e i ∈ color) →
      ∀ b : TorusVertex L L → OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)),
      let ν := Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)
      let run (A : SquareTorusRows L D p) (u : Fin m → unitInterval) :=
        (countedCheckerboardTranscriptInBasis b A e r u).run
      μ.real {z | ε < finiteTV (denseBathOrderedBasisHistoryMass b (gaussianGraphRows z) e)
        (fun h ↦ ν.real {u | (run (gaussianGraphRows z) u).1 = h})} ≤ η ∧
      ∀ A u, ((run A u).2.toAdd : ℝ) ≤ B * X ^ d) ∧
    (∀ m, m ≤ L * L → ∀ Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color,
      let P (z : gaussianGraphSamples G D p) := checkerboardStoppedBorn Q (gaussianGraphRows z)
      let R (z : gaussianGraphSamples G D p) (s : Σ t : Fin (m + 1), Fin t.val → Fin p) :=
        (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).real
          {u | (Q.countedRun (gaussianGraphRows z) r u).run.1 = s}
      μ.real {z | ε < finiteTV (P z) (R z)} ≤ η ∧
      ∀ (A : SquareTorusRows L D p) u, ((Q.countedRun A r u).run.2.toAdd : ℝ) ≤ B * X ^ d)

theorem checkerboard_paper_at [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]
    {C β ε η : ℝ} {color : Set (TorusVertex L L)}
    (hD : 6 ≤ D) (hL : 4 ≤ L) (hC : 0 < C) (hβ : 0 < β)
    (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1)
    (joint : CheckerboardJointGuarantee L D p color C β) :
    CheckerboardPaperAt L D p color (checkerboardLogFactor C β)
      (checkerboardRunConstant D p C β) (checkerboardDegree D β) ε η := by
  obtain ⟨fixed, adaptive⟩ := joint ε η hε hε₁.le hη hη₁.le
  refine ⟨_, checkerboard_radius_log hC hβ hL hε hε₁.le hη hη₁.le, ?_, ?_⟩
  · intro m e he b
    have hm : m ≤ L * L := by
      simpa [TorusVertex] using Fintype.card_le_of_embedding e
    obtain ⟨hprob, _, hcost⟩ := fixed m e he b
    exact ⟨hprob, fun A u ↦ (hcost A u).trans
      (checkerboard_polynomial_cost hD p hL hm C hβ hε hε₁.le hη hη₁.le).1⟩
  · intro m hm Q
    obtain ⟨hprob, _, hcost⟩ := adaptive m hm Q
    exact ⟨hprob, fun A u ↦ (hcost A u).trans
      (checkerboard_polynomial_cost hD p hL hm C hβ hε hε₁.le hη hη₁.le).2⟩

/-- The manuscript quantifiers. The only hypotheses on dimensions are
the two thresholds and the even side length of at least four. -/
def CheckerboardPaperStatement : Prop :=
  ∀ (D p : ℕ), 6 ≤ D → ∀ hp : 2 ≤ p,
    letI : NeZero p := ⟨by omega⟩
    ∃ H B : ℝ, ∃ d : ℕ, 0 < H ∧ 0 < B ∧
      ∀ (L : ℕ) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2),
        letI : NeZero L := ⟨by omega⟩
        letI : Fact (1 < L) := ⟨by omega⟩
        letI : Fact (2 < L) := ⟨by omega⟩
        ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
          CheckerboardPaperAt L D p {v | checkerboardSevenBlack he phase v = true} H B d ε η

theorem checkerboard_paper_of_joint
    (joint : ∀ {D p : ℕ} [NeZero p], 1 < p → 6 ≤ D →
      ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
        ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)],
          ∀ (he : 2 ∣ n) (phase : ZMod 2),
            CheckerboardJointGuarantee n D p {v | checkerboardSevenBlack he phase v = true} C β) :
    CheckerboardPaperStatement := by
  intro D p hD hp
  have : NeZero p := ⟨by omega⟩
  obtain ⟨C, β, hC, hβ, hjoint⟩ := joint hp hD
  refine ⟨checkerboardLogFactor C β, checkerboardRunConstant D p C β, checkerboardDegree D β,
    checkerboard_logFactor_pos C hβ, checkerboard_runConstant_pos D hp C β, ?_⟩
  intro L hL he phase
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have : Fact (2 < L) := ⟨by omega⟩
  intro ε η hε hε₁ hη hη₁
  exact checkerboard_paper_at hD hL hC hβ hε hε₁ hη hη₁ (hjoint L he phase)

end PEPSProofs.ReadoutBorn
