import PEPSProofs.ReadoutLocal

/-! Appending a fresh report and relating the contraction ratio to the
conditional of the classical noisy Born measure. -/

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [LinearOrder V]

/-- Append a report at a site, retaining the old record everywhere else. -/
def appendHistory {H : Finset V} (h : H → Fin 2) (v : V) (a : Fin 2) (u : ↑(insert v H)) :
    Fin 2 :=
  if hu : u.val = v then a else h ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left hu⟩

theorem history_appendHistory {H : Finset V} (h : H → Fin 2) (v : V) (a : Fin 2) :
    history (insert v H) (appendHistory h v a) = extendReport (history H h) v a := by
  funext u
  by_cases huv : u = v
  · simp [huv, history, appendHistory, extendReport]
  · by_cases huH : u ∈ H
    · simp [history, appendHistory, extendReport, huv, huH]
    · simp [history, extendReport, huv, huH]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The exact conditional of the noisy Born distribution where the prefix has
positive mass. -/
theorem conditionalReport_eq_historyProbability_div (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (H : Finset V) (h : H → Fin 2)
    (v : V) (hv : v ∉ H) (a : Fin 2)
    (hFull : contraction A q (history H h) Finset.univ ≠ 0)
    (hEmpty : contraction A q (fun _ ↦ none) Finset.univ ≠ 0) :
    conditionalReport A q (history H h) Finset.univ v a =
      historyProbability A q (insert v H) (appendHistory h v a) / historyProbability A q H h := by
  rw [historyProbability_eq_contraction A hq hq₁ hD,
    historyProbability_eq_contraction A hq hq₁ hD, history_appendHistory, Finset.card_insert_of_notMem hv,
    pow_succ]
  simp only [conditionalReport, ite_eq_right hFull]
  field_simp

end PEPSProofs.ReadoutBorn
