import PEPSProofs.ReadoutDeletionEightDimerBoundary

/-! The normalized exterior state factors as the maximally mixed
state on the inactive cut legs and a trace-one state on the others. -/

open scoped Matrix MatrixOrder Kronecker BigOperators ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} {c : FrontierFive.Cut G}

abbrev ClosedBoundary (S : Finset c.BoundaryEdge) (D : ℕ) := {e // e ∈ S} → Fin D
abbrev OpenBoundary (S : Finset c.BoundaryEdge) (D : ℕ) := {e // e ∉ S} → Fin D

local instance closedDimerBoundaryFintype (S : Finset c.BoundaryEdge) : Fintype {e : c.BoundaryEdge // e ∈ S} :=
  Subtype.fintype _

local instance openDimerBoundaryFintype (S : Finset c.BoundaryEdge) : Fintype {e : c.BoundaryEdge // e ∉ S} :=
  Subtype.fintype _

/-- Split the labels on a cut into the selected closed labels and the
open labels. -/
def splitDimerBoundary (S : Finset c.BoundaryEdge) (D : ℕ) :
    (c.BoundaryEdge → Fin D) ≃ ClosedBoundary S D × OpenBoundary S D :=
  Equiv.piEquivPiSubtypeProd (fun e ↦ e ∈ S) (fun _ ↦ Fin D)

set_option maxHeartbeats 900000 in
/-- The normalized state of the actual exterior cut is maximally mixed
on each of the specified inactive boundary edges. -/
theorem cutState_closed_boundary_submatrix (A : SiteRows G D p) (U : Finset V)
    (S : Finset c.BoundaryEdge) (hD : 0 < D)
    (hTrace : (c.cutGram A U).trace ≠ 0)
    (hClosed : ∀ e ∈ S, ∀ v : c.Remaining, (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ∃ τ : Matrix (OpenBoundary S D) (OpenBoundary S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      (c.cutState A U).submatrix (splitDimerBoundary S D).symm (splitDimerBoundary S D).symm =
        ((((D : ℂ) ^ S.card)⁻¹) • (1 : Matrix (ClosedBoundary S D) (ClosedBoundary S D) ℂ)) ⊗ₖ τ := by
  classical
  let e := splitDimerBoundary S D
  let z : c.BoundaryEdge → Fin D := fun _ ↦ ⟨0, hD⟩
  let g (b : OpenBoundary S D) := e.symm ((e z).1, b)
  let ρ := c.cutState A U
  let B := ρ.submatrix g g
  let M : Matrix (ClosedBoundary S D) (ClosedBoundary S D) ℂ := 1
  let k : ℂ := (D : ℂ) ^ S.card
  have hSplit₁ (x : ClosedBoundary S D × OpenBoundary S D) (q : c.BoundaryEdge) (hq : q ∈ S) :
      e.symm x q = x.1 ⟨q, hq⟩ :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply x)) ⟨q, hq⟩
  have hSplit₂ (x : ClosedBoundary S D × OpenBoundary S D) (q : c.BoundaryEdge) (hq : q ∉ S) :
      e.symm x q = x.2 ⟨q, hq⟩ :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply x)) ⟨q, hq⟩
  have hPiece (x : ClosedBoundary S D × OpenBoundary S D) :
      (fun q ↦ if q ∈ S then z q else e.symm x q) = g x.2 := by
    funext q
    by_cases hq : q ∈ S
    · simp only [ite_eq_left hq, g, hSplit₁ _ _ hq]
      rfl
    · simp only [ite_eq_right hq, g, hSplit₂ _ _ hq]
  have hMatch (x y : ClosedBoundary S D × OpenBoundary S D) :
      (∀ q ∈ S, e.symm x q = e.symm y q) ↔ x.1 = y.1 := by
    constructor
    · intro h
      funext q
      simpa only [hSplit₁ _ _ q.property] using h q.val q.property
    · intro h q hq
      simp only [hSplit₁ _ _ hq, h]
  have hKr : ρ.submatrix e.symm e.symm = M ⊗ₖ B := by
    ext x y
    change ρ (e.symm x) (e.symm y) = M x.1 y.1 * B x.2 y.2
    have h := cutGram_closed_boundary_legs c A U S hClosed (e.symm x) (e.symm y) z
    change c.cutGram A U (e.symm x) (e.symm y) = if ∀ q ∈ S, e.symm x q = e.symm y q then
      c.cutGram A U (fun q ↦ if q ∈ S then z q else e.symm x q)
        (fun q ↦ if q ∈ S then z q else e.symm y q) else 0 at h
    by_cases hxy : x.1 = y.1
    · rw [ite_eq_left ((hMatch x y).mpr hxy), hPiece x, hPiece y] at h
      simp only [Matrix.submatrix_apply, ρ, B, cutState, Matrix.smul_apply, h, M,
        Matrix.one_apply, ite_eq_left hxy, one_mul]
    · rw [ite_eq_right (fun h' ↦ hxy ((hMatch x y).mp h'))] at h
      simp only [ρ, cutState, Matrix.smul_apply, h, M, Matrix.one_apply, ite_eq_right hxy, smul_zero, zero_mul]
  have hk : k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
  have hkN : 0 ≤ k := by
    have h : 0 ≤ ((D : ℝ) ^ S.card) := by positivity
    unfold k
    exact_mod_cast h
  have hB : B.PosSemidef := (c.cutState_posSemidef A U).submatrix _
  have hM : M.trace = k := by
    unfold M k
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  let _ : Fintype (ClosedBoundary S D × OpenBoundary S D) := instFintypeProd _ _
  have hT := congrArg Matrix.trace hKr
  rw [Matrix.trace_kronecker, hM] at hT
  have hTR : (ρ.submatrix e.symm e.symm).trace = 1 :=
    (e.symm.sum_comp (fun x ↦ ρ x x)).trans (c.cutState_trace A U hTrace)
  rw [hTR] at hT
  let τ := k • B
  refine ⟨τ, hB.smul hkN, ?_, ?_⟩
  · rw [show τ = k • B by rfl, Matrix.trace_smul, smul_eq_mul, ← hT]
  · change ρ.submatrix e.symm e.symm = (k⁻¹ • M) ⊗ₖ (k • B)
    rw [hKr, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ hk, one_smul]

end PEPSProofs.ReadoutBorn
