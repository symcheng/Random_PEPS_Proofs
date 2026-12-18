import PEPSProofs.GaugeGroupingNativeColumnPerturbation
import PEPSProofs.GaugeGroupingNativeLongColumnNorm

/-! The ordinary and exceptional columns of the actual growing reference rectangle. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

/-- A column is exceptional precisely when it lies outside the identity corridor. -/
def gaugeReferenceExceptionalColumn (s l c : ℕ) {w : ℕ} (x : Fin w) : Bool :=
  decide (x.val < 2*s+6*l ∨ 2*s+6*l+(c+1) ≤ x.val)

theorem gaugeReferenceExceptionalColumn_false {s l c w : ℕ} (x : Fin w) :
    gaugeReferenceExceptionalColumn s l c x = false ↔
      2*s+6*l ≤ x.val ∧ x.val < 2*s+6*l+(c+1) := by
  simp only [gaugeReferenceExceptionalColumn, decide_eq_false_iff_not, not_or, not_lt, not_le]

/-- Exactly the side-strip and gate columns contribute to the exceptional count. -/
theorem gaugeReferenceExceptionalColumn_count {s l c r w : ℕ} (hw : w = nativeGaugeReferenceWidth s l c r) :
    (∑ x : Fin w, if gaugeReferenceExceptionalColumn s l c x then 1 else 0 : ℕ) =
      4*s+6*l+6*r := by
  classical
  let E : {x : Fin w // ¬ gaugeReferenceExceptionalColumn s l c x = true} ≃ Fin (c+1) := by
    refine
      { toFun := fun x ↦ ⟨x.val.val-(2*s+6*l), ?_⟩
        invFun := fun j ↦ ⟨⟨2*s+6*l+j.val, ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have h := (gaugeReferenceExceptionalColumn_false x.val).mp (Bool.eq_false_of_not_eq_true x.property)
      omega
    · unfold nativeGaugeReferenceWidth at hw
      have := j.isLt
      omega
    · intro he
      unfold gaugeReferenceExceptionalColumn at he
      have h := of_decide_eq_true he
      change 2*s+6*l+j.val < 2*s+6*l ∨ 2*s+6*l+(c+1) ≤ 2*s+6*l+j.val at h
      have hj := j.isLt
      omega
    · intro x
      apply Subtype.ext
      apply Fin.ext
      have h := (gaugeReferenceExceptionalColumn_false x.val).mp (Bool.eq_false_of_not_eq_true x.property)
      change 2*s+6*l+(x.val.val-(2*s+6*l)) = x.val.val
      omega
    · intro j
      apply Fin.ext
      change 2*s+6*l+j.val-(2*s+6*l) = j.val
      omega
  have hc := Fintype.card_congr E
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin] at hc
  have hcard (x : Fin w) :
      x ∈ (Finset.univ.filter fun j : Fin w ↦ gaugeReferenceExceptionalColumn s l c j = true) ↔
      gaugeReferenceExceptionalColumn s l c x = true := by simp
  rw [Finset.sum_boole, ← Fintype.card_of_subtype _ hcard]
  change Fintype.card {x : Fin w // gaugeReferenceExceptionalColumn s l c x = true} = _
  have hle := Fintype.card_subtype_le (fun x : Fin w ↦ gaugeReferenceExceptionalColumn s l c x = true)
  rw [Fintype.card_fin] at hle
  unfold nativeGaugeReferenceWidth at hw
  omega

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- A vertical bond in the column factorization is an actual north-oriented torus bond. -/
theorem rectangleInternalVerticalBond_eq_up {a b k n : ℕ}
    (hx : a+(n+1) ≤ L) (hy : b+(k+1) ≤ L) (hn : n+1 < L) (hk : k+1 < L)
    (x : Fin (n+1)) (y : Fin k) :
    (rectangleInternalBondEquiv hx hy hn hk (.inr (x,y))).val =
      torusUpEdge ((rectangleWireGridSiteEquiv hx hy) (x,y.castSucc)).val := by
  rw [rectangleInternalBondEquiv_val]
  exact rectangleWireGridEdge_ports hk hn (a : ZMod L) (b : ZMod L) (x,y.castSucc) 0

/-- The native rectangle perturbation estimate has constants depending only on the
height and fixed gate-strip lengths, uniformly in the length of the corridor. -/
theorem nativeGaugeRectangle_columnPerturbation {p d a b l c r : ℕ} [NeZero p] [NeZero d]
    (hL : 8 ≤ L) (hp : 2 ≤ p) :
    let s := Nat.clog p d
    let w := nativeGaugeReferenceWidth s l c r
    ∀ (hx : a+w ≤ L) (hy : b+(4*s+7) ≤ L) (hfit : 4*s+7 < L) (wfit : w < L)
    (left : Fin l → PhysicalGateTileInstruction p d) (right : Fin r → PhysicalGateTileInstruction p d)
    (_ : ∀ j σ i t, ‖(left j).2 σ i t‖ ≤ 1) (_ : ∀ j σ i t, ‖(right j).2 σ i t‖ ≤ 1)
    (B : (v : TorusVertex L L) → (IncidentEdge (torusGraph L L) v → Fin d) → Fin p → ℂ)
    (K : Edge (torusGraph L L) → Matrix (Fin d) (Fin d) ℂ)
    (_ : ∀ e, ‖K e‖ ≤ 1) (_ : ∀ v, K (torusUpEdge v) = 1)
    (u : ℝ) (_ : 0 ≤ u) (_ : u ≤ 1),
    let R : Finset (TorusVertex L L) := torusContiguousRectangle a b w (4*s+7)
    let A := nativeGaugeRectangleReference hL (by omega) s hx hy left right
    (∀ v ∈ R, ∀ q σ, ‖B v q σ - A v q σ‖ ≤ u) →
    let C := gaugeColumnPerturbationConstant p d (4*s+6)
    ‖regionalPhysicalMatrix R K B - regionalPhysicalMatrix R K A‖ ≤
      Real.sqrt (Fintype.card (Fin (4*s+7) → Fin d)) *
        (w*(C*u)*(2*C)^(4*s+6*l+6*r)*(1+C*u)^w) := by
  classical
  intro s w hx hy hfit wfit left right hleft hright B K hK hvert u hu hu₁ R A hAB C
  let n := w-1
  have hW : n+1 = w := by
    unfold n w nativeGaugeReferenceWidth
    omega
  have hx' : a+(n+1) ≤ L := hW.symm ▸ hx
  have hw' : n+1 < L := hW.symm ▸ wfit
  let special : Fin (n+1) → Bool := gaugeReferenceExceptionalColumn s l c
  let F := rectangleWireGridSiteEquiv hx' hy
  let I := rectangleInternalBondEquiv hx' hy hw' hfit
  have hA (v : TorusVertex L L) (q : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) :
      ‖A v q σ‖ ≤ 1 := norm_nativeGaugeRectangleReference_le_one hL (by omega) s hx hy left right hleft hright v q σ
  have h' (v : TorusVertex L L) (hv : v ∈ torusContiguousRectangle a b (n+1) (4*s+7))
       (q : IncidentEdge (torusGraph L L) v → Fin d) (σ : Fin p) : ‖B v q σ - A v q σ‖ ≤ u := by
    apply hAB v _ q σ
    change v ∈ torusContiguousRectangle a b w (4*s+7)
    rwa [← hW]
  have hnormal (x : Fin (n+1)) (hs : special x = false) :
      ‖gaugeColumnMatrix (fun y q σ ↦ A (F (x,y)).val (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) σ)
        (fun j ↦ K (I (.inr (x,j))).val)‖ ≤ 1 := by
    have hKV : (fun (j : Fin (4*s+6)) ↦ K (I (.inr (x,j))).val) = fun _ ↦ 1 := by
      funext j
      rw [rectangleInternalVerticalBond_eq_up]
      exact hvert _
    rw [hKV]
    let x' := Fin.cast hW x
    obtain ⟨hxleft,hxright⟩ := (gaugeReferenceExceptionalColumn_false x).mp hs
    have hc : (fun (y : Fin (4*s+7)) q σ ↦ A (F (x,y)).val
      (q ∘ (torusIncidentLegEquiv (F (x,y)).val).symm) σ) =
      (fun y q σ ↦ A ((rectangleWireGridSiteEquiv hx hy) (x',y)).val
        (q ∘ (torusIncidentLegEquiv ((rectangleWireGridSiteEquiv hx hy) (x',y)).val).symm) σ) := by
      funext y q σ
      rfl
    rw [hc]
    exact norm_nativeGaugeRectangleReference_longColumn_le_one hL hp hx hy left right x' hxleft hxright
  have h := regionalPhysicalMatrix_columnPerturbation hx' hy hw' hfit A B K hK special u hu hu₁
    (fun v _ q σ ↦ hA v q σ) h' hnormal
  have hcount : (∑ j : Fin (n+1), if special j then (1 : ℕ) else 0) = 4*s+6*l+6*r :=
    gaugeReferenceExceptionalColumn_count hW
  rw [hcount, hW] at h
  exact h

end PEPSProofs.GaugeGrouping
