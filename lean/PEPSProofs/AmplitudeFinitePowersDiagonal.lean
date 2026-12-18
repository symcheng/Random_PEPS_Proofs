import PEPSProofs.AmplitudeFinitePowersPair

/-! Extract one inverse bond dimension per independent equality between the two replica labels. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

def agreesOn (B : Finset ι) (i : ι → Fin D × Fin D) : Prop :=
  ∀ e ∈ B, (i e).1 = (i e).2

instance (B : Finset ι) (i : ι → Fin D × Fin D) : Decidable (agreesOn B i) := by
  unfold agreesOn
  infer_instance

theorem diagonal_step [NeZero D] (e : ι) (f : (ι → Fin D × Fin D) → ℂ)
    (hf : ∀ i j, (∀ a, a ≠ e → i a = j a) → f i = f j) :
    (∑ i, if (i e).1 = (i e).2 then f i else 0) = (D : ℂ)⁻¹ * ∑ i, f i := by
  let E := Equiv.piSplitAt e (fun _ ↦ Fin D × Fin D)
  rw [← E.symm.sum_comp (fun i ↦ if (i e).1 = (i e).2 then f i else 0),
    ← E.symm.sum_comp f, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hu (p : Fin D × Fin D) : f (E.symm (p, g)) = f (E.symm ((0, 0), g)) := by
    apply hf
    intro a ha
    simp [E, Equiv.piSplitAt, ha]
  simp only [hu, show ∀ p, E.symm (p, g) e = p from fun p ↦
    congrArg Prod.fst (E.apply_symm_apply (p, g)), Fintype.sum_prod_type]
  have hn : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  simp [nsmul_eq_mul, ← mul_assoc, hn]

theorem diagonal_sum [NeZero D] (B : Finset ι) (f : (ι → Fin D × Fin D) → ℂ)
    (hf : ∀ i j, (∀ a, a ∉ B → i a = j a) → f i = f j) :
    (∑ i, if agreesOn B i then f i else 0) = (D : ℂ)⁻¹ ^ B.card * ∑ i, f i := by
  induction B using Finset.induction_on with
  | empty => simp [agreesOn]
  | @insert e B he ih =>
    have hh (i : ι → Fin D × Fin D) :
        (if agreesOn (insert e B) i then f i else 0) =
          if (i e).1 = (i e).2 then (if agreesOn B i then f i else 0) else 0 := by
      simp [agreesOn, ite_and]
    simp_rw [hh]
    have hB : ∀ i j, (∀ a, a ∉ B → i a = j a) → f i = f j :=
      fun i j h ↦ hf i j fun a ha ↦ h a (fun hb ↦ ha (Finset.mem_insert_of_mem hb))
    rw [diagonal_step e (fun i ↦ if agreesOn B i then f i else 0), ih hB,
      Finset.card_insert_of_notMem he, pow_succ', mul_assoc]
    intro i j h
    have ha : agreesOn B i ↔ agreesOn B j := by
      unfold agreesOn
      exact forall_congr' fun a ↦ forall_congr' fun hb ↦ by
        rw [h a (fun heq ↦ he (heq ▸ hb))]
    simp only [ha, hf i j (fun a h' ↦ h a (fun heq ↦ h' (Finset.mem_insert.mpr (Or.inl heq))))]

end PEPSProofs.AmplitudeFinitePowers
