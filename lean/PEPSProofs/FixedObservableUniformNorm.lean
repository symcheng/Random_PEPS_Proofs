import PEPSProofs.CircuitNorm
import PEPSProofs.FiveFullProjector

/-! Recover actual-prefix norm estimation from singleton exterior decay. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

theorem gaussianCavityDistance_eq_singletonCut (v : V) (U W : Finset V)
    (x : gaussianGraphSamples G D p) :
    gaussianCavityDistance U W v x = (exteriorCut G {v}).gaussianCutStateDistance W U x := by
  let c := exteriorCut G {v}
  let A := gaussianGraphRows x
  let e := (Fintype.equivFin (SiteIndex G D v)).symm
  let f := e.trans (c.oneHoleIndexEquiv (D := D) v rfl)
  have h (S : Finset V) : gaussianGraphCavityState A S v = (c.cutState A S).submatrix f f := by
    unfold gaussianGraphCavityState
    rw [← c.cutState_oneHole v rfl A S, Matrix.submatrix_submatrix]
    rfl
  unfold gaussianCavityDistance Cut.gaussianCutStateDistance
  rw [h W, h U, ← Matrix.rectangularTraceNorm_square]
  change Matrix.rectangularTraceNorm (Matrix.reindex f.symm f.symm (c.cutState A W - c.cutState A U)) = _
  rw [Matrix.rectangularTraceNorm_reindex]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem prefixLocality_of_exteriorDecay {m : ℕ} {C β : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p m C β) :
    TorusActualPrefixLocality L D p ((L * L : ℕ) * C) β := by
  intro i r _ _
  let v := (rowMajorIndex L).symm i
  let P := rowMajorPrefix L i
  let U := localRowMajorPrefix i r
  let W := P \ U
  let c := exteriorCut (torusGraph L L) {v}
  have hvU : v ∉ U := root_not_mem_localRowMajorPrefix i r
  have hvP : v ∉ P := root_not_mem_rowMajorPrefix L i
  have hvW : v ∉ W := fun h ↦ hvP (Finset.mem_sdiff.mp h).1
  have hU : U ⊆ P := fun _ h ↦ (Finset.mem_inter.mp h).1
  have hUP : U ∪ W = P := Finset.union_sdiff_of_subset hU
  have haway (w : TorusVertex L L) (hw : w ∈ W) : w ∉ torusMultiBall {v} r := by
    obtain ⟨hwP, hwU⟩ := Finset.mem_sdiff.mp hw
    simp only [torusMultiBall, Finset.singleton_biUnion]
    exact fun h ↦ hwU (Finset.mem_inter.mpr ⟨hwP, h⟩)
  let b := C * Real.exp (-β * (r : ℝ))
  have hb : 0 ≤ b := mul_nonneg hC (Real.exp_nonneg _)
  have hrestore := c.gaussianCutStateDistance_restore (D := D) (p := p) U W
    (show Disjoint U ({v} : Finset _) from Finset.disjoint_singleton_right.mpr hvU)
    (show Disjoint W ({v} : Finset _) from Finset.disjoint_singleton_right.mpr hvW) b hb
    (fun S w hS hwW hwS ↦ hlocal {v} S w (by simpa only [Finset.card_singleton] using hm) hS hwS
      (fun hw ↦ hvW ((Finset.mem_singleton.mp hw) ▸ hwW)) r
      (torusMultiBall_complement_distance {v} r w (haway w hwW)))
  rw [hUP] at hrestore
  have hcard : (W.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [TorusVertex] using W.card_le_univ : W.card ≤ L * L)
  change (∫ x, gaussianCavityDistance P U v x ∂gaussianGraphLaw (torusGraph L L) D p) ≤ _
  simp_rw [gaussianCavityDistance_eq_singletonCut]
  calc
    _ ≤ W.card * b := hrestore
    _ ≤ ((L * L : ℕ) : ℝ) * b := mul_le_mul_of_nonneg_right hcard hb
    _ ≤ _ := by
      dsimp only [b]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (by positivity)

noncomputable def uniformNormCostBound (N D p : ℕ) (C β ε η : ℝ) : ℝ :=
  let K := ((p : ℝ) / (p - 1)) * C
  let exponent := 64 * Real.log D / β
  ((6 * p + 27) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ exponent) *
    N * ((N : ℝ) / (ε * η)) ^ (2 * exponent)

theorem norm_of_exteriorDecay (hD : 2 ≤ D) (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) {C β ε η : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hlocal : FixedExteriorDecay (torusGraph L L) D p m C β) :
    ∃ evaluate : SquareTorusRows L D p → Arithmetic ℝ,
      Circuit.NormEval evaluate ∧
      (∀ A, ((evaluate A).run.2.toAdd : ℝ) ≤ uniformNormCostBound (L * L) D p C β ε η) ∧
      (gaussianGraphLaw (torusGraph L L) D p).real {x |
        |(evaluate (gaussianGraphRows x)).run.1 - graphSquaredNorm (gaussianGraphRows x)| >
          ε * graphSquaredNorm (gaussianGraphRows x)} ≤ η := by
  let N := L * L
  let K := ((p : ℝ) / (p - 1)) * C
  let exponent := 64 * Real.log D / β
  let x := (N : ℝ) / (ε * η)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hC' : 0 < (N : ℝ) * C := mul_pos (zero_lt_one.trans_le hN) hC
  obtain ⟨evaluate, hcircuit, hcount, hprob⟩ := thmA_regular_torus hD hp hC' hβ hε hε1 hη hη1
    (prefixLocality_of_exteriorDecay hm hC.le hlocal)
  refine ⟨evaluate, hcircuit, fun A ↦ (hcount A).trans ?_, hprob⟩
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hexp : 0 ≤ exponent := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hDR)) hβ.le
  have hNx : (N : ℝ) ≤ x := by
    apply (le_div_iff₀ (mul_pos hε hη)).2
    have he : ε * η ≤ 1 := by simpa using mul_le_mul hε1.le hη1.le hη.le (zero_le_one : (0 : ℝ) ≤ 1)
    simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)
  have hR : 0 ≤ prefixRadiusFactor K β := zero_le_one.trans (le_max_left _ _)
  have hfactor : prefixRadiusFactor (((p : ℝ) / (p - 1)) * (N * C)) β ^ exponent ≤
      (N : ℝ) ^ exponent * prefixRadiusFactor K β ^ exponent := by
    rw [show ((p : ℝ) / (p - 1)) * (N * C) = K * N by dsimp only [K]; ring,
      ← Real.mul_rpow (zero_le_one.trans hN) hR]
    apply Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _ hexp
    unfold prefixRadiusFactor
    apply max_le
    · exact hN.trans (le_mul_of_one_le_right (zero_le_one.trans hN) (le_max_left _ _))
    · rw [show 2 * (K * N) * (4 + 8 / (Real.exp 1 * β)) =
          (N : ℝ) * (2 * K * (4 + 8 / (Real.exp 1 * β))) by ring]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hN)
  change ((6 * (p : ℝ) + 27) * (D : ℝ) ^ (64 : ℕ) *
    prefixRadiusFactor (((p : ℝ) / (p - 1)) * (N * C)) β ^ exponent) * N * x ^ exponent ≤ _
  calc
    _ ≤ ((6 * (p : ℝ) + 27) * (D : ℝ) ^ (64 : ℕ) * (x ^ exponent * prefixRadiusFactor K β ^ exponent)) *
        N * x ^ exponent := by
      have hNx' := Real.rpow_le_rpow (zero_le_one.trans hN) hNx hexp
      gcongr
      exact hfactor.trans (mul_le_mul_of_nonneg_right hNx' (Real.rpow_nonneg hR _))
    _ = _ := by
      unfold uniformNormCostBound
      change _ = ((6 * (p : ℝ) + 27) * (D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor K β ^ exponent) *
        N * x ^ (2 * exponent)
      rw [two_mul, Real.rpow_add (zero_lt_one.trans_le (hN.trans hNx))]
      ring

end PEPSProofs.FrontierFive
