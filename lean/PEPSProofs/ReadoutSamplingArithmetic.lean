import PEPSProofs.ReadoutSampling
import PEPSProofs.ReadoutSamplingContraction
import PEPSProofs.PrefixRadius

/-! The counted transition for noisy Born readout and its polynomial cost
at the radius used in the accuracy proof. -/

open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind)

namespace PEPSProofs.ReadoutBorn

open TorusArithmetic (torusActivityCount torusActivityCount_le)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private noncomputable def storedEffect (q qbar : ℝ) (h : TorusVertex L L → Option (Fin 2))
    (v : TorusVertex L L) (s : Fin 2) : ℝ :=
  (h v).elim (1 / 2) (fun a ↦ if a = s then qbar else q)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem storedEffect_eq (q : ℝ) (h : TorusVertex L L → Option (Fin 2)) :
    storedEffect q (1 - q) h = effectWeight q h := rfl

/-- Precompute the binary channel's two weights, then evaluate the two
contractions. The fixed allowance covers the final zero test, multiply and
divide, including the branch that returns the default fair coin. -/
noncomputable def readoutConditionalArithmetic (A : SquareTorusRows L D 2) (q : ℝ)
    (h : TorusVertex L L → Option (Fin 2)) (v : TorusVertex L L) (a : Fin 2) (R : ℕ) : Arithmetic ℝ := do
  let qbar ← WriterT.mk (1 - q, Multiplicative.ofAdd 1)
  let den ← weightedBallArithmetic A (storedEffect q qbar h) v R
  let num ← weightedBallArithmetic A (storedEffect q qbar (extendReport h v a)) v R
  WriterT.mk ((if den = 0 then 1 / 2 else num / (2 * den)), Multiplicative.ofAdd 3)

def readoutConditionalCount (L D R : ℕ) : ℕ := 2 * torusActivityCount (min L (2 * R + 3)) D 2 + 4

theorem run_readoutConditionalArithmetic (A : SquareTorusRows L D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (h : TorusVertex L L → Option (Fin 2))
    (v : TorusVertex L L) (a : Fin 2) (R : ℕ) :
    (readoutConditionalArithmetic A q h v a R).run =
      (conditionalReport A q h (torusPrefixBall v R) v a, Multiplicative.ofAdd (readoutConditionalCount L D R)) := by
  have hden := run_weightedBallArithmetic A (effectWeight q h) (effectWeight_nonneg hq hq₁ h) hD v R
  have hnum := run_weightedBallArithmetic A (effectWeight q (extendReport h v a))
    (effectWeight_nonneg hq hq₁ _) hD v R
  simp only [readoutConditionalArithmetic, run_bind, WriterT.run_mk, storedEffect_eq, hden, hnum,
    conditionalReport, contraction]
  congr 1
  let K := torusActivityCount (min L (2 * R + 3)) D 2
  change 1 + (K + (K + 3)) = 2 * K + 4
  omega

/-- One step of the ball sampler computes the probability of the first bit.
The other probability is its complement because the site is fresh. -/
noncomputable def orderedReadoutArithmetic {k : ℕ} (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (n : ℕ) (h : Fin n → Fin 2) : Arithmetic ℝ :=
  if hn : n < k then
    readoutConditionalArithmetic A q (orderedReport (orderedPrefix e ⟨n, hn⟩) h) (e ⟨n, hn⟩) 0 R
  else pure (1 / 2)

theorem run_orderedReadoutArithmetic {k : ℕ} (A : SquareTorusRows L D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin k ↪ TorusVertex L L)
    (R n : ℕ) (hn : n < k) (h : Fin n → Fin 2) :
    (orderedReadoutArithmetic A q e R n h).run =
      (orderedReadoutKernel A q e (fun i ↦ torusPrefixBall (e i) R) n h 0,
        Multiplicative.ofAdd (readoutConditionalCount L D R)) := by
  rw [orderedReadoutArithmetic, orderedReadoutKernel, dite_eq_left hn, dite_eq_left hn,
    run_readoutConditionalArithmetic A hq hq₁ hD]

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem readoutConditionalCount_le (hD : 2 ≤ D) (R : ℕ) :
    readoutConditionalCount L D R + 1 ≤ 37 * D ^ (16 * R + 32) := by
  let M := min L (2 * R + 3)
  have hM : 0 < M := lt_min (NeZero.pos L) (by omega)
  have hMle : M ≤ 2 * R + 3 := min_le_right _ _
  have hexp : D ^ (8 * M + 8) ≤ D ^ (16 * R + 32) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hK := (torusActivityCount_le (p := 2) hM hD).trans (Nat.mul_le_mul_left (3 * 2 + 10) hexp)
  have h1 : 1 ≤ D ^ (16 * R + 32) := Nat.one_le_pow _ _ (by omega)
  change 2 * torusActivityCount M D 2 + 4 + 1 ≤ _
  omega

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The explicit cost of one sample at the logarithmic radius. The extra
operation per step is the comparison with an independent uniform draw. -/
theorem orderedReadoutCount_polynomial {k : ℕ} (hk : 0 < k) (hD : 2 ≤ D) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let R := prefixRadius k C (2 * β) ε η
    let a := 2 * 16 * Real.log D / (2 * β)
    ((k * (readoutConditionalCount L D R + 1) : ℕ) : ℝ) ≤
      (37 * (D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor C (2 * β) ^ a) *
        (k : ℝ) * ((k : ℝ) / (ε * η)) ^ a := by
  intro R a
  have hcd : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hpow := prefix_radius_power_le hk hC (show 0 < 2 * β by positivity) hε hε₁ hη hη₁ hcd 16 32
  have hc : ((readoutConditionalCount L D R + 1 : ℕ) : ℝ) ≤ 37 * (D : ℝ) ^ (16 * R + 32) := by
    exact_mod_cast (readoutConditionalCount_le (L := L) hD R)
  calc
    _ ≤ (k : ℝ) * (37 * (D : ℝ) ^ (16 * R + 32)) := by rw [Nat.cast_mul]; gcongr
    _ ≤ (k : ℝ) * (37 * (((D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor C (2 * β) ^ a) *
        ((k : ℝ) / (ε * η)) ^ a)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = _ := by ring

end PEPSProofs.ReadoutBorn
