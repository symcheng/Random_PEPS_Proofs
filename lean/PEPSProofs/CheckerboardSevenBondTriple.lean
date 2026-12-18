import PEPSProofs.CheckerboardSevenBondExceptions

/-! Pay for a singleton recipient with slack from an earlier disjoint dimer. -/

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
open SevenDimerCertificate
variable {u : TorusVertex L L} {l : Fin 3}

theorem three_budget :
    ∀ i j l : Fin 3, i.val ≤ 1 → 0 < l.val + j.val →
      let d := dimerBlock l j
      let b : CheckerboardSevenBlock := .inl i
      0 ≤ joinedCost l j * checkerboardSevenInverseEndpoint b 0 ∧
      0 ≤ joinedCost l j * checkerboardSevenInverseEndpoint b 1 ∧
      (joinedCost l j * checkerboardSevenInverseEndpoint b 0) *
        (joinedTrace l j * tracedTarget b 0) ≤
      (joinedCost l j * checkerboardSevenInverseEndpoint b 1) *
        (tracedTarget d 0 * tracedTarget b 1) := by
  decide +kernel

theorem product_of_rat {u v a b r s t w : ℚ} (h₁ : 0 ≤ u * v) (h₂ : 0 ≤ r * s)
    (h₃ : 0 ≤ u) (h₄ : 0 ≤ a) (h₅ : 0 ≤ r) (h₆ : 0 ≤ t)
    (h : u * v * (a * b) ≤ r * s * (t * w)) :
    ENNReal.ofReal (u : ℝ) * ENNReal.ofReal (v : ℝ) *
      (ENNReal.ofReal (a : ℝ) * ENNReal.ofReal (b : ℝ)) ≤
    ENNReal.ofReal (r : ℝ) * ENNReal.ofReal (s : ℝ) *
      (ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (w : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by exact_mod_cast h₃ : 0 ≤ (u : ℝ)), ← ENNReal.ofReal_mul (by exact_mod_cast h₄ : 0 ≤ (a : ℝ)),
    ← ENNReal.ofReal_mul (by exact_mod_cast h₅ : 0 ≤ (r : ℝ)), ← ENNReal.ofReal_mul (by exact_mod_cast h₆ : 0 ≤ (t : ℝ)),
    ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_mul]
  exact ofReal_budget h₁ (by exact_mod_cast h₂) h

theorem Fits.from_dimer (hx : x ∉ T) (hi : supportDegree Γ T x = i.val + 2)
    (hr : i.val ≤ 1) (hu : u ∉ insert x T) (hv : v ∉ insert x T) (ha : (Γ).Adj u v)
    (hw : v ∉ H) (hl : supportDegree Γ (insert x T) u = l.val + 1)
    (hj : supportDegree Γ (insert x T) v = j.val + 1) (hn : 0 < l.val + j.val) :
    Fits H B T (insert u (insert v (insert x T))) (ballPairCost l j * blackPrice i 1)
      (tracePairCost * tracePrice i 1) := by
  have h₁ : Cover H B T (insert x T) (singleCost true i) (singleCost false i) :=
    .single hx hi (fun _ ↦ rfl)
  obtain ⟨hp, hq, h⟩ := three_budget i j l hr hn
  have hb : ∀ i j, 0 ≤ joinedCost i j ∧ 0 ≤ joinedTrace i j ∧
      0 ≤ tracedTarget (dimerBlock i j) 0 := by decide +kernel
  obtain ⟨hd, ht, hz⟩ := hb l j
  exact ⟨_, _, h₁.append (.pair hu hv ha hw hl hj), product_of_rat hp hq hd ht hd hz h⟩

theorem donor_table :
    ∀ l : Fin 3, 0 < l.val →
      let d := dimerBlock 0 0
      let w := checkerboardSevenInverseEndpoint (singleBlock false l) 0
      let t := checkerboardSevenInverseEndpoint (singleBlock false ⟨l.val - 1, by omega⟩) 0
      joinedCost 1 0 * t ≤ w * checkerboardSevenInverseEndpoint d 1 ∧
      joinedTrace 1 0 * t ≤ w * tracedTarget d 1 := by
  decide +kernel

theorem Cover.to_dimer (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = 1) (hj : supportDegree Γ T v = 1)
    (hu : u ∉ insert x (insert v T)) (hd : (Γ).Adj u x) (huH : u ∉ H)
    (hne : ¬ (Γ).Adj u v) (hl : supportDegree Γ (insert x (insert v T)) u = l.val + 2)
    (h : 0 < l.val) :
    Cover H B T (insert u (insert x (insert v T)))
      (singleCost false l * ENNReal.ofReal (checkerboardSevenInverseEndpoint (dimerBlock 0 0) 1 : ℝ))
      (singleCost false l * ENNReal.ofReal (tracedTarget (dimerBlock 0 0) 1 : ℝ)) := by
  have hu' : u ∉ T := fun ht ↦ hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
  have hx' : x ∉ insert u T := by simp [hd.ne.symm, hx]
  have hv' : v ∉ insert u T := by
    have hvu : v ≠ u := by rintro rfl; simp at hu
    simp [hvu, hv]
  let r : Fin 3 := ⟨l.val - 1, by omega⟩
  have hl' : supportDegree Γ T u = r.val + 2 := by
    have he : x ∉ insert v T := by simp [ha.ne, hx]
    rw [deg_add he, ite_eq_left hd.symm, deg_add hv, ite_eq_right (fun h ↦ hne h.symm)] at hl
    dsimp [r]
    omega
  have h₁ : supportDegree Γ (insert u T) x = (1 : Fin 3).val + 1 := by
    rw [deg_add hu', ite_eq_left hd, hi]; rfl
  have h₂ : supportDegree Γ (insert u T) v = (0 : Fin 3).val + 1 := by
    rw [deg_add hu', ite_eq_right hne, hj]; rfl
  have hc : Cover H B T (insert u T) (singleCost false r) (singleCost false r) :=
    .single hu' hl' (fun h ↦ (huH h).elim)
  have pos : ∀ l, 0 ≤ checkerboardSevenInverseEndpoint (singleBlock false l) 0 := by decide +kernel
  have hp : 0 ≤ (checkerboardSevenInverseEndpoint (singleBlock false l) 0 : ℝ) :=
    by exact_mod_cast pos l
  obtain ⟨ha', hz'⟩ := donor_table l h
  rw [Finset.insert_comm u x, Finset.insert_comm u v]
  refine .weaken (hc.append (.pair hx' hv' ha hw h₁ h₂)) ?_ ?_
  · exact ofReal_budget (u := joinedCost 1 0) (v := checkerboardSevenInverseEndpoint
      (singleBlock false r) 0) (by decide +kernel) hp ha'
  exact ofReal_budget (u := joinedTrace 1 0) (v := checkerboardSevenInverseEndpoint
    (singleBlock false r) 0) (by decide +kernel) hp hz'

end PEPSProofs.ReadoutBorn.CheckerboardSeven
