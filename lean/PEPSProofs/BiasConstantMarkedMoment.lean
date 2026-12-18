import PEPSProofs.BiasConstantDoubleReduction

/-! Reality and the second moment of the signed connected sum.
This part of `bias:prop:partialsix` does not require its identification
with the recursively defined coefficient. -/

open SimpleGraph QICLean.ComplexGaussian MeasureTheory
open TNLean.PEPS (TorusVertex)
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

variable {V : Type*} {G : SimpleGraph V}

def exchangeBits (V : Type*) : SingleConfig V ≃ SingleConfig V where
  toFun a := (a.1, fun e ↦ (a.2 e).swap)
  invFun a := (a.1, fun e ↦ (a.2 e).swap)
  left_inv _ := rfl
  right_inv _ := rfl

def exchangeBoth (V : Type*) : DoubleConfig V ≃ DoubleConfig V :=
  (exchangeBits V).prodCongr (exchangeBits V)

theorem exchange_marks [Fintype V] (a : DoubleConfig V) :
    doubleMarks (exchangeBoth V a) = doubleMarks a := by
  have hz (p : PairBit) : p.swap = 0 ↔ p = 0 :=
    ⟨fun h ↦ congrArg Prod.swap h, fun h ↦ by rw [h]; rfl⟩
  ext e
  simp [doubleMarks, exchangeBoth, exchangeBits, hz]

variable (P : Ports G) (r : ℂ)

theorem copyGram_conj (a : SingleConfig V) (v : V) (x : Sample ReplicaIndex) :
    conj (copyGram P r a v x) = copyGram P r (exchangeBits V a) v x := by
  rw [copyGram, map_mul, starRingEnd_self_apply, mul_comm]
  rfl

variable [DecidableEq V] (H : Finset V)

theorem doubleGram_conj (a : DoubleConfig V) (v : V) (x : Sample ReplicaIndex) :
    conj (doubleGram P H r a v x) = doubleGram P H r (exchangeBoth V a) v x := by
  simp only [doubleGram, apply_ite (conj : ℂ → ℂ), map_sub, map_mul, copyGram_conj]
  rfl

theorem doubleNetwork_conj [Fintype V] [DecidableRel G.Adj] (x : V → Sample ReplicaIndex) :
    conj (doubleNetwork P H r x) = doubleNetwork P H r x := by
  rw [doubleNetwork, map_sum]
  refine Finset.sum_equiv (exchangeBoth V) ?_ ?_
  · intro a
    simp [doubleConfigs, exchange_marks]
  · intro a _
    simp only [map_prod, doubleGram_conj]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

theorem markedTerm_norm_sq (x : nativeTorusSamples L 2 2)
    (v w : TorusVertex L L) (B : Finset (TorusVertex L L)) :
    (↑(‖markedTerm r x v w B‖ ^ 2) : ℂ) = markedTerm r x v w B ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, markedTerm]
  simp only [doubleNetwork_conj, sq]

/-- The two-copy coefficient built from actual marked configurations
has a finite second moment bounded by the connected spanning-set count. -/
theorem markedTerm_second_moment (hr : ‖r‖ ^ 2 ≤ 1 / 1152) (v w : TorusVertex L L)
    (hvw : v ≠ w) (B : Finset (TorusVertex L L)) :
    Integrable (fun x ↦ ‖markedTerm r x v w B‖ ^ 2) (nativeTorusLaw L 2 2) ∧
    (∫ x, ‖markedTerm r x v w B‖ ^ 2 ∂nativeTorusLaw L 2 2) ≤
      wickBound PartialSpin.model.rootCost (insert v (insert w B)) := by
  constructor
  · simpa only [norm_pow] using (markedTerm_sq_integrable r v w B).norm
  · have h := markedTerm_sq_bound r hr v w hvw B
    simp_rw [← markedTerm_norm_sq, integral_complex_ofReal, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h

end PEPSProofs.BiasConstant
