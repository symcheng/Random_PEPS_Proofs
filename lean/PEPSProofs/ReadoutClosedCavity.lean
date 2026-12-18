import PEPSProofs.ReadoutModel
import Mathlib.Analysis.Matrix.Order

/-! An inactive neighbor makes the adjacent virtual leg of a cavity a
scalar identity, including when the other sites carry noisy effects. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def relabelBond (e : Edge G) (p : Equiv.Perm (Fin D)) : (Edge G → Fin D) ≃ (Edge G → Fin D) :=
  Equiv.piCongrRight fun f ↦ if f = e then p else Equiv.refl _

private def relabelSite (e : Edge G) (p : Equiv.Perm (Fin D)) (v : V) : SiteIndex G D v ≃ SiteIndex G D v :=
  Equiv.piCongrRight fun f ↦ if f.val = e then p else Equiv.refl _

omit [Fintype V] in
private theorem atSite_relabelBond (e : Edge G) (p : Equiv.Perm (Fin D)) (v : V) (x : Edge G → Fin D) :
    atSite v (relabelBond e p x) = relabelSite e p v (atSite v x) := rfl

omit [Fintype V] in
private theorem relabelSite_eq_of_not_incident (e : Edge G) (p : Equiv.Perm (Fin D)) (v : V)
    (h : ¬(e.val.1 = v ∨ e.val.2 = v)) (x : SiteIndex G D v) : relabelSite e p v x = x := by
  funext f
  have hf : f.val ≠ e := fun h_eq ↦ h (h_eq ▸ f.property)
  simp only [relabelSite, Equiv.piCongrRight_apply, Pi.map_apply, hf, ite_false, Equiv.refl_apply]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem ends_of_incident_pair {v w : V} (hvw : v ≠ w) (e : IncidentEdge G v)
    (f : IncidentEdge G w) (hef : e.val = f.val) :
    ∀ u : V, (e.val.val.1 = u ∨ e.val.val.2 = u) → u = v ∨ u = w := by
  intro u hu
  have hv := e.property
  have hw : e.val.val.1 = w ∨ e.val.val.2 = w := hef.symm ▸ f.property
  rcases hv with hv | hv <;> rcases hw with hw | hw <;> rcases hu with hu | hu
  all_goals first | exfalso; exact hvw (hv.symm.trans hw) | exact Or.inl (hu.symm.trans hv) | exact Or.inr (hu.symm.trans hw)

private theorem cavityKernel_eq_zero_of_closed (M : SiteOperators G D) {v w : V} (hvw : v ≠ w)
    (e : IncidentEdge G v) (f : IncidentEdge G w) (hef : e.val = f.val) (hM : M w = 1)
    (i j : SiteIndex G D v) (hij : i e ≠ j e) : cavityKernel M v i j = 0 := by
  unfold cavityKernel
  refine Finset.sum_eq_zero fun ket _ ↦ Finset.sum_eq_zero fun bra _ ↦ ?_
  split
  · rename_i h_pin
    have h_diff : atSite w ket ≠ atSite w bra := by
      intro hh
      apply hij
      have h₁ := congrFun h_pin.1 e
      have h₂ := congrFun h_pin.2 e
      have h₃ := congrFun hh f
      change bra e.val = i e at h₁
      change ket e.val = j e at h₂
      change ket f.val = bra f.val at h₃
      rw [← hef] at h₃
      exact h₁.symm.trans (h₃.symm.trans h₂)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ _⟩)
    simp only [hM, Matrix.one_apply, h_diff, ite_false]
  · rfl

private theorem cavityKernel_relabel_closed (M : SiteOperators G D) {v w : V} (hvw : v ≠ w)
    (e : IncidentEdge G v) (f : IncidentEdge G w) (hef : e.val = f.val) (hM : M w = 1)
    (p : Equiv.Perm (Fin D)) (i j : SiteIndex G D v) :
    cavityKernel M v (relabelSite e.val p v i) (relabelSite e.val p v j) = cavityKernel M v i j := by
  unfold cavityKernel
  let r := relabelBond e.val p
  rw [← r.sum_comp]
  refine Finset.sum_congr rfl fun ket _ ↦ ?_
  rw [← r.sum_comp]
  refine Finset.sum_congr rfl fun bra _ ↦ ?_
  simp only [r, atSite_relabelBond, (relabelSite e.val p v).injective.eq_iff]
  split
  · apply Finset.prod_congr rfl
    intro u hu
    by_cases huw : u = w
    · subst u
      simp only [hM, Matrix.one_apply, (relabelSite e.val p w).injective.eq_iff]
    · have h_no : ¬(e.val.val.1 = u ∨ e.val.val.2 = u) := fun h ↦
        (ends_of_incident_pair hvw e f hef u h).elim (Finset.ne_of_mem_erase hu) huw
      rw [relabelSite_eq_of_not_incident e.val p u h_no, relabelSite_eq_of_not_incident e.val p u h_no]
  · rfl

omit [Fintype V] in
private theorem relabelSite_swap_eq_update {v : V} (e : IncidentEdge G v) (x : SiteIndex G D v)
    (a : Fin D) : relabelSite e.val (Equiv.swap (x e) a) v x = Function.update x e a := by
  funext f
  by_cases h : f = e
  · subst f
    simp [relabelSite, Equiv.piCongrRight_apply, Pi.map_apply]
  · have hf : f.val ≠ e.val := fun he ↦ h (Subtype.ext he)
    simp only [relabelSite, Equiv.piCongrRight_apply, Pi.map_apply, hf, ite_false, Equiv.refl_apply,
      Function.update_of_ne h]

/-- A cavity entry on an edge to an inactive neighbor vanishes between
distinct closed-leg labels and is constant along that leg's diagonal. -/
theorem cavityKernel_closed_leg (M : SiteOperators G D) {v w : V} (hvw : v ≠ w)
    (e : IncidentEdge G v) (f : IncidentEdge G w) (hef : e.val = f.val) (hM : M w = 1)
    (i j : SiteIndex G D v) (a : Fin D) :
    cavityKernel M v i j = if i e = j e then
      cavityKernel M v (Function.update i e a) (Function.update j e a) else 0 := by
  by_cases h : i e = j e
  · rw [ite_eq_left h]
    have heq := cavityKernel_relabel_closed M hvw e f hef hM (Equiv.swap (i e) a) i j
    have hi := relabelSite_swap_eq_update e i a
    have hj := relabelSite_swap_eq_update e j a
    rw [← h] at hj
    rw [hi, hj] at heq
    exact heq.symm
  · rw [ite_eq_right h]
    exact cavityKernel_eq_zero_of_closed M hvw e f hef hM i j h

/-- Replace the labels on the selected cavity edges by fixed labels. -/
def fillClosedLabels {v : V} (S : Finset (IncidentEdge G v)) (a i : SiteIndex G D v) : SiteIndex G D v :=
  fun e ↦ if e ∈ S then a e else i e

/-- Closing several virtual legs has the product identity rule simultaneously
on those legs. Other cavity matrix entries are still determined by the
original fixed exterior. -/
theorem cavityKernel_closed_legs (M : SiteOperators G D) (v : V) (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1)
    (i j a : SiteIndex G D v) :
    cavityKernel M v i j = if ∀ e ∈ S, i e = j e then
      cavityKernel M v (fillClosedLabels S a i) (fillClosedLabels S a j) else 0 := by
  classical
  induction S using Finset.induction_on generalizing i j with
  | empty =>
    have h_empty (x : SiteIndex G D v) : fillClosedLabels ∅ a x = x := by
      funext f
      simp [fillClosedLabels]
    simp [h_empty]
  | @insert e S he ih =>
    have h_single := hS e (Finset.mem_insert_self _ _)
    obtain ⟨w, hvw, f, hef, hM⟩ := h_single
    have h_cover : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1 :=
      fun e heS ↦ hS e (Finset.mem_insert_of_mem heS)
    rw [cavityKernel_closed_leg M hvw e f hef hM i j (a e)]
    by_cases heq : i e = j e
    · rw [ite_eq_left heq, ih h_cover]
      have h_iff : (∀ f ∈ S, Function.update i e (a e) f = Function.update j e (a e) f) ↔
          ∀ f ∈ insert e S, i f = j f := by
        constructor
        · intro h f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact heq
          · have hne : f ≠ e := fun h ↦ he (h ▸ hf)
            simpa only [Function.update_of_ne hne] using h f hf
        · intro h f hf
          have hne : f ≠ e := fun h ↦ he (h ▸ hf)
          simpa only [Function.update_of_ne hne] using h f (Finset.mem_insert_of_mem hf)
      have h_fill (x : SiteIndex G D v) :
          fillClosedLabels S a (Function.update x e (a e)) = fillClosedLabels (insert e S) a x := by
        funext f
        by_cases h : f = e
        · subst f
          simp [fillClosedLabels, he]
        · simp [fillClosedLabels, h]
      by_cases h_match : ∀ f ∈ insert e S, i f = j f
      · rw [ite_eq_left (h_iff.mpr h_match), ite_eq_left h_match, h_fill, h_fill]
      · rw [ite_eq_right (fun h ↦ h_match (h_iff.mp h)), ite_eq_right h_match]
    · have h_neq : ¬∀ f ∈ insert e S, i f = j f := fun h ↦ heq (h _ (Finset.mem_insert_self _ _))
      rw [ite_eq_right heq, ite_eq_right h_neq]

/-- The normalized cavity satisfies the same product identity rule on
all legs whose other endpoints are inactive. -/
theorem cavityState_closed_legs (M : SiteOperators G D) (v : V) (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1)
    (i j a : SiteIndex G D v) :
    cavityState M v i j = if ∀ e ∈ S, i e = j e then
      cavityState M v (fillClosedLabels S a i) (fillClosedLabels S a j) else 0 := by
  classical
  unfold cavityState
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [cavityKernel_closed_legs M v S hS i j a]
  split <;> simp

abbrev ClosedConfig {v : V} (S : Finset (IncidentEdge G v)) (D : ℕ) := {e // e ∈ S} → Fin D

abbrev OpenConfig {v : V} (S : Finset (IncidentEdge G v)) (D : ℕ) := {e // e ∉ S} → Fin D

noncomputable instance {v : V} (S : Finset (IncidentEdge G v)) (D : ℕ) : Fintype (OpenConfig S D) :=
  Fintype.ofFinite _

def closedOpenConfig {v : V} (S : Finset (IncidentEdge G v)) (D : ℕ) :
    SiteIndex G D v ≃ ClosedConfig S D × OpenConfig S D :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ ↦ Fin D)

omit [Fintype V] in
private theorem fillClosedLabels_split {v : V} (S : Finset (IncidentEdge G v)) (a i : SiteIndex G D v) :
    fillClosedLabels S a i = (closedOpenConfig S D).symm ((closedOpenConfig S D a).1, (closedOpenConfig S D i).2) := by
  funext e
  by_cases he : e ∈ S <;> simp [fillClosedLabels, closedOpenConfig, Equiv.piEquivPiSubtypeProd_symm_apply, he]

private def openCavityBlock (M : SiteOperators G D) (v : V) (S : Finset (IncidentEdge G v))
    (a : SiteIndex G D v) : Matrix (OpenConfig S D) (OpenConfig S D) ℂ :=
  (cavityState M v).submatrix (fun i ↦ (closedOpenConfig S D).symm ((closedOpenConfig S D a).1, i))
    (fun j ↦ (closedOpenConfig S D).symm ((closedOpenConfig S D a).1, j))

private theorem cavityState_eq_kronecker_openBlock (M : SiteOperators G D) (v : V)
    (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1)
    (a : SiteIndex G D v) :
    (cavityState M v).submatrix (closedOpenConfig S D).symm (closedOpenConfig S D).symm =
      (1 : Matrix (ClosedConfig S D) (ClosedConfig S D) ℂ) ⊗ₖ openCavityBlock M v S a := by
  ext i j
  let e := closedOpenConfig S D
  have h_iff : (∀ f ∈ S, (e.symm i) f = (e.symm j) f) ↔ i.1 = j.1 := by
    constructor
    · intro h
      funext f
      simpa [e, closedOpenConfig, Equiv.piEquivPiSubtypeProd_symm_apply, f.property] using h f.val f.property
    · intro h f hf
      simpa [e, closedOpenConfig, Equiv.piEquivPiSubtypeProd_symm_apply, hf] using congrFun h ⟨f, hf⟩
  change cavityState M v (e.symm i) (e.symm j) =
    (1 : Matrix (ClosedConfig S D) (ClosedConfig S D) ℂ) i.1 j.1 * openCavityBlock M v S a i.2 j.2
  rw [cavityState_closed_legs M v S hS (e.symm i) (e.symm j) a]
  simp only [Matrix.one_apply, openCavityBlock, Matrix.submatrix_apply]
  by_cases hij : i.1 = j.1
  · rw [ite_eq_left (h_iff.mpr hij), ite_eq_left hij, one_mul,
      fillClosedLabels_split, fillClosedLabels_split, e.apply_symm_apply, e.apply_symm_apply]
  · rw [ite_eq_right (fun h ↦ hij (h_iff.mp h)), ite_eq_right hij, zero_mul]

/-- Splitting the closed edges of a trace-one positive cavity gives a
maximally mixed closed register and a trace-one positive open register. -/
theorem cavityState_closed_submatrix (M : SiteOperators G D) (v : V) (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1)
    (a : SiteIndex G D v) (hD : D ≠ 0) (hτ : (cavityState M v).PosSemidef) (ht : (cavityState M v).trace = 1) :
    ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      (cavityState M v).submatrix (closedOpenConfig S D).symm (closedOpenConfig S D).symm =
        (((D : ℂ) ^ S.card)⁻¹ • (1 : Matrix (ClosedConfig S D) (ClosedConfig S D) ℂ)) ⊗ₖ τ := by
  let e := closedOpenConfig S D
  let k := openCavityBlock M v S a
  let n : ℂ := (D : ℂ) ^ S.card
  have hn : n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD)
  have hsplit := cavityState_eq_kronecker_openBlock M v S hS a
  have hk : k.PosSemidef := hτ.submatrix _
  have htrace : ((cavityState M v).submatrix e.symm e.symm).trace = (cavityState M v).trace :=
    e.symm.sum_comp (fun i ↦ cavityState M v i i)
  have hk_trace : n * k.trace = 1 := by
    rw [ht] at htrace
    change ((cavityState M v).submatrix (closedOpenConfig S D).symm (closedOpenConfig S D).symm).trace = 1 at htrace
    rw [hsplit, Matrix.trace_kronecker, Matrix.trace_one] at htrace
    simpa [n, k, ClosedConfig, Fintype.card_fun] using htrace
  refine ⟨n • k, hk.smul (by dsimp only [n]; positivity), ?_, ?_⟩
  · simpa only [Matrix.trace_smul, smul_eq_mul] using hk_trace
  · rw [hsplit, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]

end PEPSProofs.ReadoutBorn
