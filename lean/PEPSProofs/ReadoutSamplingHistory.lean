import PEPSProofs.ReadoutLocal

/-! The true noisy Born marginal in the order used by a sequential sampler. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*}

/-- The sites in a history whose coordinates are indexed by the draw order. -/
def reportedSites {n : ℕ} (e : Fin n ↪ V) : Finset V := Finset.univ.map e

@[simp] theorem reportedSites_card {n : ℕ} (e : Fin n ↪ V) : (reportedSites e).card = n := by
  simp [reportedSites]

/-- Relabel a transcript by its distinct measurement sites. -/
def reportedSitesEquiv {n : ℕ} (e : Fin n ↪ V) : Fin n ≃ reportedSites e :=
  Equiv.ofBijective (fun i ↦ ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hv
      exact ⟨j, Subtype.ext hj⟩⟩

variable [LinearOrder V]

def orderedReport {n : ℕ} (e : Fin n ↪ V) (h : Fin n → Fin 2) : V → Option (Fin 2) :=
  history (reportedSites e) (h ∘ (reportedSitesEquiv e).symm)

@[simp] theorem orderedReport_apply {n : ℕ} (e : Fin n ↪ V) (h : Fin n → Fin 2) (i : Fin n) :
    orderedReport e h (e i) = some (h i) := by
  have hi : e i ∈ reportedSites e := (reportedSitesEquiv e i).property
  simp only [orderedReport, history, hi, dite_true, Function.comp_apply]
  change some (h ((reportedSitesEquiv e).symm (reportedSitesEquiv e i))) = _
  rw [Equiv.symm_apply_apply]

theorem orderedReport_eq_none {n : ℕ} (e : Fin n ↪ V) (h : Fin n → Fin 2) {v : V}
    (hv : v ∉ reportedSites e) : orderedReport e h v = none := by
  simp [orderedReport, history, hv]

omit [LinearOrder V] in
theorem last_not_mem_reportedSites {n : ℕ} (e : Fin (n + 1) ↪ V) :
    e (Fin.last n) ∉ reportedSites (Fin.castSuccEmb.trans e) := by
  intro hv
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hv
  exact Fin.castSucc_ne_last j (e.injective hj)

/-- Appending in draw order agrees with the site update in the conditional. -/
theorem orderedReport_snoc {n : ℕ} (e : Fin (n + 1) ↪ V) (h : Fin n → Fin 2) (a : Fin 2) :
    orderedReport e (Fin.snoc h a) =
      extendReport (orderedReport (Fin.castSuccEmb.trans e) h) (e (Fin.last n)) a := by
  funext v
  by_cases hv : v ∈ reportedSites e
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [extendReport]
    · have hne : e j.castSucc ≠ e (Fin.last n) := fun he ↦ Fin.castSucc_ne_last j (e.injective he)
      rw [orderedReport_apply, Fin.snoc_castSucc, extendReport, Function.update_of_ne hne]
      exact (orderedReport_apply (Fin.castSuccEmb.trans e) h j).symm
  · have hlast : v ≠ e (Fin.last n) := fun he ↦ hv (he ▸ (reportedSitesEquiv e (Fin.last n)).property)
    have hprev : v ∉ reportedSites (Fin.castSuccEmb.trans e) := by
      intro ht
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht
      exact hv (Finset.mem_map.mpr ⟨i.castSucc, Finset.mem_univ _, hi⟩)
    rw [orderedReport_eq_none _ _ hv, extendReport, Function.update_of_ne hlast,
      orderedReport_eq_none _ _ hprev]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- True probability of an ordered transcript, with no sampling approximation. -/
def orderedHistoryProbability {n : ℕ} (A : SiteRows G D 2) (q : ℝ)
    (e : Fin n ↪ V) (h : Fin n → Fin 2) : ℝ :=
  historyProbability A q (reportedSites e) (h ∘ (reportedSitesEquiv e).symm)

theorem orderedHistoryProbability_eq_contraction {n : ℕ} (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin n ↪ V) (h : Fin n → Fin 2) :
    orderedHistoryProbability A q e h = contraction A q (orderedReport e h) Finset.univ /
      ((2 : ℝ) ^ n * contraction A q (fun _ ↦ none) Finset.univ) := by
  rw [orderedHistoryProbability, historyProbability_eq_contraction A hq hq₁ hD,
    reportedSites_card, orderedReport]

/-- The step used with the full contraction samples exactly from the true
Born marginals when all contractions have positive weight. -/
theorem orderedHistoryProbability_snoc {n : ℕ} (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin (n + 1) ↪ V)
    (h : Fin n → Fin 2) (a : Fin 2)
    (hpos : ∀ r : V → Option (Fin 2), 0 < contraction A q r Finset.univ) :
    let prev := Fin.castSuccEmb.trans e
    orderedHistoryProbability A q e (Fin.snoc h a) =
      orderedHistoryProbability A q prev h *
        conditionalReport A q (orderedReport prev h) Finset.univ (e (Fin.last n)) a := by
  intro prev
  rw [orderedHistoryProbability_eq_contraction A hq hq₁ hD,
    orderedHistoryProbability_eq_contraction A hq hq₁ hD, orderedReport_snoc]
  rw [conditionalReport, ite_eq_right (hpos (orderedReport prev h)).ne', pow_succ]
  field_simp [(hpos (orderedReport prev h)).ne', (hpos (fun _ ↦ none)).ne']
  rfl

end PEPSProofs.ReadoutBorn
