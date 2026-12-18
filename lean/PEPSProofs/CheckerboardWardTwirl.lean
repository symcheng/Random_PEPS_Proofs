import QICLean.Representation.UnitaryTwirl
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! For the Haar averages in fd:eq:checker6purity the number of copies
is at most the dimension. An injective word generates a free orbit.
This lets us read off all permutation coefficients at a single column
even when the observable is not symmetric under copy permutations. -/

open Matrix MeasureTheory PermutationRepresentation TensorPower
open scoped Matrix ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn


variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
  (φ : G →* Equiv.Perm X)

def cbWardOrbit (y a : X) : Matrix X X ℂ :=
  fun i j ↦ ∑ g, if φ g y = i ∧ φ g a = j then 1 else 0

theorem cbWard_orbit_commutes (y a : X) : cbWardOrbit φ y a ∈ commutant φ := by
  apply mem_commutant_of_apply_eq
  intro g i j
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
  simp only [show (Equiv.mulLeft g) h = g * h from rfl, map_mul,
    Equiv.Perm.mul_apply, (φ g).injective.eq_iff]

omit [Fintype X] in
theorem cbWard_orbit_column (y a i : X) (ha : Function.Injective fun g ↦ φ g a) :
    cbWardOrbit φ y a i a = if y = i then 1 else 0 := by
  unfold cbWardOrbit
  rw [Finset.sum_eq_single (1 : G)]
  · simp
  · intro g _ hg
    have hne : φ g a ≠ a := fun h ↦ hg (ha (by simpa using h))
    simp [hne]
  · simp

theorem cbWard_orbit_expansion (a : X) (ha : Function.Injective fun g ↦ φ g a)
    (M : Matrix X X ℂ) (hM : ∀ Z ∈ commutant φ, Commute M Z) :
    M = ∑ g, M (φ g a) a • permOp φ g := by
  ext i y
  have hc := (hM _ (cbWard_orbit_commutes φ y a)).eq
  have h := congrArg (fun L : Matrix X X ℂ ↦ L i a) hc
  simp only [Matrix.mul_apply, cbWard_orbit_column φ y a _ ha, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  rw [h]
  simp only [cbWardOrbit, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    permOp_apply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : φ g y = i <;> simp [hg]

theorem cbWard_orbit_coeff (a : X) (ha : Function.Injective fun g ↦ φ g a) (c : G → ℂ) (g : G) :
    (∑ h, c h • permOp φ h) (φ g a) a = c g := by
  classical
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permOp_apply_apply, ha.eq_iff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem cbWard_permutation_ext (M N : Matrix X X ℂ)
    (hm : ∃ c : G → ℂ, M = ∑ g, c g • permOp φ g)
    (hn : ∃ c : G → ℂ, N = ∑ g, c g • permOp φ g)
    (ht : ∀ g, ((permOp φ g)ᴴ * M).trace = ((permOp φ g)ᴴ * N).trace) : M = N := by
  have hzero (Y : Matrix X X ℂ) (hy : ∃ c : G → ℂ, Y = ∑ g, c g • permOp φ g) :
      (Yᴴ * (M - N)).trace = 0 := by
    obtain ⟨c, rfl⟩ := hy
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub, ht, sub_self, smul_zero]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, hzero _ hm, hzero _ hn, sub_zero]

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}

omit [Fintype Ω] [DecidableEq Ω] in
theorem cbWard_free_orbit (a : Fin k ↪ Ω) : Function.Injective fun g ↦ copyPerm Ω k g a := by
  intro g h he
  apply inv_injective
  exact Equiv.ext fun j ↦ a.injective (congrFun he j)

theorem cbWard_twirl_expansion (hk : k ≤ Fintype.card Ω)
    (A : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, unitaryTwirl A = ∑ g, c g • permOp (copyPerm Ω k) g := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card Ω by simpa using hk)
  exact ⟨_, cbWard_orbit_expansion (copyPerm Ω k) a (cbWard_free_orbit a) (unitaryTwirl A)
    (commute_of_mem_commutant_of_forall_unitary (fun _ h ↦ commute_unitaryTwirl_tensorPow A h))⟩

theorem cbWard_twirl_trace (A : Matrix (Fin k → Ω) (Fin k → Ω) ℂ)
    (σ : Equiv.Perm (Fin k)) :
    (permOp (copyPerm Ω k) σ * unitaryTwirl A).trace = (permOp (copyPerm Ω k) σ * A).trace := by
  let P := permOp (copyPerm Ω k) σ
  let T (U : unitaryGroup Ω ℂ) := tensorPow (k := k) (U : Matrix Ω Ω ℂ)
  let S (U : unitaryGroup Ω ℂ) := tensorPow (k := k) (star U : Matrix Ω Ω ℂ)
  have hint := integrable_twirlIntegrand A
  have he (x) : (P * unitaryTwirl A) x x =
      ∫ U, (P * (T U * A * S U)) x x ∂unitaryHaar Ω := by
    simpa only [Matrix.mul_one] using
      integral_mul_mul_apply P 1 _ hint (T := unitaryTwirl A) (fun _ _ ↦ rfl) x x
  have hfix (U : unitaryGroup Ω ℂ) : (P * (T U * A * S U)).trace = (P * A).trace := by
    have hI : S U * T U = 1 := by
      rw [show S U * T U = tensorPow (k := k) ((star U : Matrix Ω Ω ℂ) * (U : Matrix Ω Ω ℂ))
        from (tensorPow_mul _ _).symm, (Matrix.mem_unitaryGroup_iff').mp U.prop, tensorPow_one]
    have hc : Commute P (T U) := commute_permOp_copyPerm_tensorPow _ σ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hI, Matrix.one_mul]
  change (P * unitaryTwirl A).trace = (P * A).trace
  conv_lhs => rw [Matrix.trace]; simp only [Matrix.diag_apply, he]
  rw [← integral_finsetSum _ (fun x _ ↦ ?_)]
  · change (∫ U, (P * (T U * A * S U)).trace ∂unitaryHaar Ω) = _
    simp [hfix]
  · simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ (hint i x).const_mul _

def cbWardTwirlSystem (A : Matrix (Fin k → Ω) (Fin k → Ω) ℂ)
    (c : Equiv.Perm (Fin k) → ℂ) : Prop :=
  ∀ π, (∑ σ, c σ * (permOp (copyPerm Ω k) (π⁻¹ * σ)).trace) =
    (permOp (copyPerm Ω k) π⁻¹ * A).trace

theorem cbWard_twirl_iff (hk : k ≤ Fintype.card Ω) (A : Matrix (Fin k → Ω) (Fin k → Ω) ℂ)
    (c : Equiv.Perm (Fin k) → ℂ) :
    cbWardTwirlSystem A c ↔ unitaryTwirl A = ∑ g, c g • permOp (copyPerm Ω k) g := by
  let P := permOp (copyPerm Ω k)
  have hm (π) : ((P π)ᴴ * ∑ σ, c σ • P σ).trace =
      ∑ σ, c σ * (P (π⁻¹ * σ)).trace := by
    simp only [P, conjTranspose_permOp, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, map_mul]
  constructor
  · intro he
    refine cbWard_permutation_ext (copyPerm Ω k) _ _ (cbWard_twirl_expansion hk A) ⟨c, rfl⟩ ?_
    intro π
    rw [hm, conjTranspose_permOp, cbWard_twirl_trace]
    exact (he π).symm
  · intro he π
    rw [← hm, ← he, conjTranspose_permOp, cbWard_twirl_trace]

theorem cbWard_twirl_unique (hk : k ≤ Fintype.card Ω)
    (A : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) : ∃! c, cbWardTwirlSystem A c := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card Ω by simpa using hk)
  obtain ⟨c, hc⟩ := cbWard_twirl_expansion hk A
  refine ⟨c, (cbWard_twirl_iff hk A c).mpr hc, fun b hb ↦ ?_⟩
  have he := ((cbWard_twirl_iff hk A b).mp hb).symm.trans hc
  funext g
  rw [← cbWard_orbit_coeff (copyPerm Ω k) a (cbWard_free_orbit a) b g, he,
    cbWard_orbit_coeff (copyPerm Ω k) a (cbWard_free_orbit a)]

end PEPSProofs.ReadoutBorn
