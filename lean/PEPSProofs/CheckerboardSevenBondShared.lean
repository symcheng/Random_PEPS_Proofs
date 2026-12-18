import PEPSProofs.CheckerboardSevenBondWhite

/-! Keep both Gaussian moment bounds, comparing only their product as in Hölder. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
variable {H B C R U W : Finset (TorusVertex L L)} {black : TorusVertex L L → Bool}
  {p q : TorusVertex L L → ℕ} {A Z a z : ℝ≥0∞} {k : ℕ} {b : CheckerboardSevenBlock}

def Shared (H : Finset TV) (y : H → Fin 2) (B T W : Finset TV) (A Z : ℝ≥0∞) : Prop :=
  ∃ a z, afterSeed Γ H y B T W a z ∧ a * z ≤ A * Z

def Fits (H B T W : Finset TV) (A Z : ℝ≥0∞) : Prop :=
  ∃ a z, Cover H B T W a z ∧ a * z ≤ A * Z

theorem Fits.of_cover (h : Cover H B T W A Z) : Fits H B T W A Z := by
  exact ⟨A, Z, h, le_rfl⟩

theorem Fits.sound (h : Fits H B T W A Z) (y : H → Fin 2) : Shared H y B T W A Z := by
  obtain ⟨u, v, hc, hp⟩ := h
  exact ⟨u, v, hc.sound y, hp⟩

theorem budget_mul {u v r s : ℝ≥0∞} (h₁ : u * v ≤ a * z) (h₂ : r * s ≤ A * Z) :
    u * r * (v * s) ≤ a * A * (z * Z) := by
  rw [mul_mul_mul_comm u, mul_mul_mul_comm a]
  exact mul_le_mul' h₁ h₂

theorem Fits.append (h : Fits H B T U A Z) (g : Fits H B U W a z) :
    Fits H B T W (a * A) (z * Z) := by
  obtain ⟨u, v, hc, hp⟩ := h
  obtain ⟨r, s, gc, gp⟩ := g
  exact ⟨_, _, hc.append gc, budget_mul gp hp⟩

theorem Shared.append {y : H → Fin 2} (ht : T ⊆ U) (hu : U ⊆ W)
    (h : Shared H y B T U A Z) (g : Shared H y B U W a z) :
    Shared H y B T W (a * A) (z * Z) := by
  obtain ⟨u, v, hc, hp⟩ := h
  obtain ⟨r, s, gc, gp⟩ := g
  exact ⟨_, _, attach_block ht hu hc gc, budget_mul gp hp⟩

theorem shared_route {y : H → Fin 2} (hc : Closes black C W (Shared H y B))
    (hr : Route black C W 0 A Z) : Shared H y B C W A Z := by
  simpa only [one_mul] using route_fold (J := Shared H y B)
    ((Fits.of_cover Cover.empty).sound y)
    (fun h t u v ↦ Shared.append h t u v) hc hr
    (.empty (fun _ _ _ ↦ rfl) Relation.ReflTransGen.refl)

theorem ofReal_budget {u v r s : ℚ} (hu : 0 ≤ u) (hr : 0 ≤ (r : ℝ)) (h : u * v ≤ r * s) :
    ENNReal.ofReal (u : ℝ) * ENNReal.ofReal (v : ℝ) ≤
      ENNReal.ofReal (r : ℝ) * ENNReal.ofReal (s : ℝ) := by
  rw [← ENNReal.ofReal_mul (by exact_mod_cast hu), ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem Fits.of_rat {u v : ℚ} (h : Cover H B T W (ENNReal.ofReal (u : ℝ)) (ENNReal.ofReal (v : ℝ)))
    (hh : k ≤ b.capacity) (hu : 0 ≤ u)
    (hcost : u * v ≤ checkerboardSevenInverseEndpoint b k * tracedTarget b k) :
    Fits H B T W (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  exact ⟨_, _, h, ofReal_budget hu (operation_exp b hh).1.le hcost⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
