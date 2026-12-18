import PEPSProofs.AmplitudeFinitePowersWindow

/-! The actual periodic factors come from one finite planar list by translation and active-site filtering. -/

noncomputable section

open PowerSeries

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)

/-- One finite list in the integer lattice, depending only on the desired order. -/
def templates (h : ℕ) : Finset (Term (Window (patchRadius h))) :=
  retainedTerms (hardSeries (windowGraph (patchRadius h)) Finset.univ windowWeight) h

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {Λ : Finset (TorusVertex L L)} {h : ℕ} {a : Term (TorusVertex L L)}

theorem localTerms_window (hL : 2 * patchRadius h + 3 ≤ L) (v : TV) :
    localTerms (windowSites hL v) h = (templates h).image (moveTerm (windowMap hL v)) := by
  exact retainedTerms_map (windowMap hL v) Finset.univ (localWeight_map hL v h)
    (fun B _ ↦ windowWeight_pos B) h

theorem localTerms_ambient (hh : 0 < h) :
    a ∈ localTerms Λ h ↔ a ∈ localTerms Finset.univ h ∧ sites a.2 ⊆ Λ := by
  have he (hs : sites a.2 ⊆ Λ) : a ∈ localTerms Finset.univ h ↔ a ∈ localTerms Λ h := by
    simp only [localTerms, retainedTerms, Finset.mem_sigma, MvPolynomial.mem_support_iff]
    rw [hard_log_coeff_local TG (fun B _ ↦ localWeight_pos hh B) (Finset.subset_univ Λ) hs]
  exact ⟨fun ha ↦ ⟨(he (local_retained hh ha).1).mpr ha, (local_retained hh ha).1⟩,
    fun ha ↦ (he ha.2).mp ha.1⟩

/-- All retained factors using a given site. -/
def termsThrough (Λ : Finset TV) (h : ℕ) (v : TV) :=
  (localTerms Λ h).filter fun a ↦ v ∈ sites a.2

theorem termsThrough_eq (hh : 0 < h) (hL : 2 * patchRadius h + 3 ≤ L) (v : TV) :
    termsThrough Λ h v =
      ((templates h).image (moveTerm (windowMap hL v))).filter
        fun a ↦ v ∈ sites a.2 ∧ sites a.2 ⊆ Λ := by
  rw [← localTerms_window]
  ext b
  simp only [termsThrough, Finset.mem_filter]
  constructor
  · rintro ⟨ha, hv⟩
    obtain ⟨hu, hs⟩ := (localTerms_ambient hh).mp ha
    exact ⟨(localTerms_ambient hh).mpr ⟨hu,
      (local_ball hh ha hv).trans (ball_subset_window hL v)⟩, hv, hs⟩
  · rintro ⟨ha, hv, hs⟩
    exact ⟨(localTerms_ambient hh).mpr ⟨((localTerms_ambient hh).mp ha).1, hs⟩, hv⟩

theorem termsThrough_card_le (Λ : Finset TV) (hh : 0 < h) (hL : 2 * patchRadius h + 3 ≤ L)
    (v : TV) : (termsThrough Λ h v).card ≤ (templates h).card := by
  rw [termsThrough_eq hh hL]
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem logValue_ambient (hh : 0 < h) (hs : sites a.2 ⊆ Λ) (z : Finset TV → ℝ) :
    logValue (hardSeries TG Λ (localWeight h)) z a =
      logValue (hardSeries TG Finset.univ (localWeight h)) z a := by
  unfold logValue
  rw [hard_log_coeff_local TG (fun B _ ↦ localWeight_pos hh B) (Finset.subset_univ Λ) hs]

/-- In particular the rational coefficient is independent of other active
sites. Patch values are pulled back from the same sample on the torus. -/
theorem template_value (hh : 0 < h) (hL : 2 * patchRadius h + 3 ≤ L) (v : TV)
    (z : Finset TV → ℝ) {b : Term (Window (patchRadius h))} (hb : b ∈ templates h)
    (hs : sites (moveTerm (windowMap hL v) b).2 ⊆ Λ) :
    logValue (hardSeries TG Λ (localWeight h)) z (moveTerm (windowMap hL v) b) =
      logValue (hardSeries (windowGraph (patchRadius h)) Finset.univ windowWeight)
        (z ∘ Finset.map (windowMap hL v).toEmbedding) b := by
  have ha : moveTerm (windowMap hL v) b ∈ localTerms (windowSites hL v) h := by
    rw [localTerms_window]
    exact Finset.mem_image_of_mem _ hb
  rw [logValue_ambient hh hs, ← logValue_ambient hh (local_retained hh ha).1]
  exact logValue_map (windowMap hL v) Finset.univ (localWeight_map hL v h)
    (fun B _ ↦ windowWeight_pos B) z b

theorem localTerms_eq_union (Λ : Finset TV) (hh : 0 < h) :
    localTerms Λ h = Λ.biUnion (termsThrough Λ h) := by
  ext b
  constructor
  · intro hb
    obtain ⟨hs, hc, _⟩ := local_retained hh hb
    obtain ⟨v, hv⟩ := hc.nonempty
    exact Finset.mem_biUnion.mpr ⟨v, hs hv, Finset.mem_filter.mpr ⟨hb, hv⟩⟩
  · intro hb
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hv).1

theorem localTerms_card_le (Λ : Finset TV) (hh : 0 < h) (hL : 2 * patchRadius h + 3 ≤ L) :
    (localTerms Λ h).card ≤ Λ.card * (templates h).card := by
  rw [localTerms_eq_union Λ hh]
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := Λ) (fun v _ ↦ termsThrough_card_le Λ hh hL v)

theorem patchCoeff_map {V W : Type*} (f : V ↪ W) (z : Finset W → ℝ) (A : Finset V) :
    patchCoeff z (A.map f) = patchCoeff (z ∘ Finset.map f) A := by
  unfold patchCoeff
  symm
  refine Finset.sum_bij (fun B _ ↦ B.map f) ?_ ?_ ?_ ?_
  · intro B hb
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hb))
  · exact fun _ _ _ _ e ↦ Finset.map_injective _ e
  · intro B hb
    obtain ⟨S, hs, he⟩ := subset_map_witness _ (Finset.mem_powerset.mp hb)
    exact ⟨S, Finset.mem_powerset.mpr hs, he⟩
  · intro B _
    simp only [Finset.card_map, Function.comp_apply]

theorem template_patch_value {D : ℕ} (T : SquareTorusRows L D 1)
    (hh : 0 < h) (hL : 2 * patchRadius h + 3 ≤ L) (v : TV)
    {b : Term (Window (patchRadius h))} (hb : b ∈ templates h)
    (hs : sites (moveTerm (windowMap hL v) b).2 ⊆ Λ) :
    logValue (hardSeries TG Λ (localWeight h)) (patchCoeff (unitPatchNorm T))
      (moveTerm (windowMap hL v) b) =
    logValue (hardSeries (windowGraph (patchRadius h)) Finset.univ windowWeight)
      (patchCoeff (unitPatchNorm T ∘ Finset.map (windowMap hL v).toEmbedding)) b := by
  rw [template_value hh hL v _ hb hs]
  exact congrArg (fun z ↦ logValue (hardSeries (windowGraph (patchRadius h))
    Finset.univ windowWeight) z b) (funext (patchCoeff_map _ (unitPatchNorm T)))

end PEPSProofs.AmplitudeFinitePowers
