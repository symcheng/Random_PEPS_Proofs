import PEPSProofs.BiasConstantBackground
import PEPSProofs.BiasConstantMarked
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! All finite moments of the marked activity in `bias:prop:partialsix`.
The induction follows the actual recursion, before the Wick expansion. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.BiasConstant

variable {Ω R : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [NormedCommRing R]

def AllMoments (ν : Measure Ω) (f : Ω → R) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p ν

variable {f g : Ω → R}

theorem AllMoments.mul (hf : AllMoments ν f) (hg : AllMoments ν g) :
    AllMoments ν (fun x ↦ f x * g x) := by
  intro p hp
  let q := (p⁻¹ / 2)⁻¹
  have hq : q ≠ ∞ := by simp [q, hp]
  have : ENNReal.HolderTriple q q p := ⟨by simp [q, ENNReal.add_halves]⟩
  exact (hf q hq).mul (hg q hq)

theorem AllMoments.sum {I : Type*} (t : Finset I) {a : I → Ω → R}
    (h : ∀ i ∈ t, AllMoments ν (a i)) : AllMoments ν (fun x ↦ ∑ i ∈ t, a i x) := by
  intro p hp
  exact memLp_finsetSum _ fun i hi ↦ h i hi p hp

theorem AllMoments.prod [IsFiniteMeasure ν] {I : Type*} (t : Finset I) {a : I → Ω → R}
    (h : ∀ i ∈ t, AllMoments ν (a i)) : AllMoments ν (fun x ↦ ∏ i ∈ t, a i x) := by
  induction t using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact fun _ _ ↦ memLp_const _
  | cons i t hi ih =>
    simp only [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

theorem allMoments_activity {V : Type*} [DecidableEq V] {F : Ω → Finset V → ℝ}
    (h : ∀ U, AllMoments ν (fun x ↦ F x U)) (v w : V) (B : Finset V) :
    AllMoments ν (fun x ↦ activity (F x) v w B) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hg : AllMoments ν (fun x ↦ gap (F x) B v w) := fun p hp ↦
      ((h (insert v (insert w B))).mul (h B) p hp).sub
        ((h (insert v B)).mul (h (insert w B)) p hp)
    have ht : AllMoments ν (fun x ↦ ∑ C ∈ B.powerset.erase B,
        activity (F x) v w C * F x (B \ C) ^ 2) := by
      refine AllMoments.sum _ fun C hC ↦ ?_
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hC
      have hc := ih C (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hs, hne⟩)
      simp only [sq]
      exact hc.mul ((h _).mul (h _))
    intro p hp
    simp only [fun x ↦ activity_eq (F x) v w B]
    exact ((hg p hp).const_mul _).sub (ht p hp)

variable {L : ℕ} [NeZero L]

theorem allMoments_filled (μ : ℂ) (σ : ℝ) (U : Finset (TorusVertex L L))
    (v : TorusVertex L L) (s : Fin 2) (i : TorusLegs (Fin 2)) :
    AllMoments (nativeTorusLaw L 2 2) (fun x ↦ fill (sampleRows μ σ x) U v s i) := by
  intro p hp
  by_cases hv : v ∈ U
  · have h := (memLp_coordinate (s, i) p hp).comp_measurePreserving
      (measurePreserving_eval (fun _ : TorusVertex L L ↦ law (Fin 2 × TorusLegs (Fin 2))) v)
    simp only [fill, ite_eq_left hv]
    exact (memLp_const μ).add (h.const_mul (σ : ℂ))
  · simp only [fill, ite_eq_right hv]
    exact memLp_const _

theorem allMoments_meanBackground (μ : ℂ) (σ : ℝ) (U : Finset (TorusVertex L L)) :
    AllMoments (nativeTorusLaw L 2 2) (fun x ↦ meanBackground μ σ x U) := by
  have ha (s : TorusVertex L L → Fin 2) : AllMoments (nativeTorusLaw L 2 2) (fun x ↦
      torusBondNetwork (fun v ↦ fill (sampleRows μ σ x) U v (s v)) 1 1) := by
    simp only [torusBondNetwork_one]
    refine AllMoments.sum _ fun a _ ↦ AllMoments.sum _ fun b _ ↦ AllMoments.prod _ fun v _ ↦ ?_
    exact allMoments_filled μ σ U v (s v) _
  have h : AllMoments (nativeTorusLaw L 2 2) (fun x ↦
      nativeTorusSquaredNorm (fill (sampleRows μ σ x) U)) := by
    unfold nativeTorusSquaredNorm
    refine AllMoments.sum _ fun s _ ↦ ?_
    have hn : AllMoments (nativeTorusLaw L 2 2) (fun x ↦
        ‖torusBondNetwork (fun v ↦ fill (sampleRows μ σ x) U v (s v)) 1 1‖) :=
      fun p hp ↦ (ha s p hp).norm
    simp only [Complex.normSq_eq_norm_sq, sq]
    exact hn.mul hn
  intro p hp
  simp only [meanBackground, normalized, div_eq_mul_inv]
  exact ((h p hp).mul_const _).mul_const _

/-- Integrability is unconditional in the mean, noise level, and support. -/
theorem integrable_activity_sq (μ : ℂ) (σ : ℝ) (v w : TorusVertex L L)
    (B : Finset (TorusVertex L L)) :
    Integrable (fun x ↦ |activity (meanBackground μ σ x) v w B| ^ 2)
      (nativeTorusLaw L 2 2) := by
  have h := allMoments_activity (F := meanBackground μ σ) (allMoments_meanBackground μ σ) v w B
  simpa only [Real.norm_eq_abs] using (h (↑(2 : ℕ)) (by simp)).integrable_norm_pow'

end PEPSProofs.BiasConstant
