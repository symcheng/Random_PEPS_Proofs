import PEPSProofs.CheckerboardSevenBondMoves

/-! Simultaneous prices for both inverse ratios with one retained direction
per nonseed white site. The seed and the genuine cut integrals are separate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- The two products share every move and every pending count. Seed
integrals are excluded, since the two seeds have different Gaussian laws. -/
inductive Route (black : TV → Bool) (seed : Finset TV) :
    Finset TV → (TV → ℕ) → ℝ≥0∞ → ℝ≥0∞ → Prop
  | start {p : TV → ℕ} (hp : Pending black seed p) :
      Route black seed seed p 1 1
  | extend {T U : Finset TV} {p q : TV → ℕ} {b : CheckerboardSevenBlock}
      {k : ℕ} {A Z : ℝ≥0∞} (hp : Pending black U p)
      (hm : Move black U p T q b k) (hr : Route black seed T q A Z) :
      Route black seed U p
        (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ) * A)
        (ENNReal.ofReal (tracedTarget b k : ℝ) * Z)

variable {black : TorusVertex L L → Bool} {T seed : Finset (TorusVertex L L)}
  {p : TorusVertex L L → ℕ} {A Z : ℝ≥0∞}

theorem route_exists (hc : ∀ u v, (Γ).Adj u v → black u ≠ black v)
    (hg : CheckerboardSevenBlockGrowth seed T) (hp : Pending black T p) :
    ∃ A Z, Route black seed T p A Z := by
  induction hg generalizing p with
  | start => exact ⟨_, _, .start hp⟩
  | @add old fresh _ hd hu ih =>
    rcases move_exists p hc hd hu with he | ⟨q, b, k, hm⟩
    · rw [he] at hp ⊢
      exact ih hp
    obtain ⟨A, Z, hr⟩ := ih (move_pending hm hp)
    exact ⟨_, _, .extend hp hm hr⟩

def inversePrice (a z : ℝ≥0∞) := a ^ (3 / 8 : ℝ) * z ^ (3 / 8 : ℝ)

theorem inversePrice_mul (a z a' z' : ℝ≥0∞) :
    inversePrice (a * a') (z * z') = inversePrice a z * inversePrice a' z' := by
  unfold inversePrice
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 8),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 8)]
  ac_rfl

omit [Fact (2 < L)] in
theorem route_price (hr : Route black seed T p A Z) (hs : seed.card ≤ 4) :
    inversePrice A Z ≤ ENNReal.ofReal (Real.exp (1 + potential black T p)) := by
  induction hr with
  | @start p hp =>
    have h := seed_potential hp hs
    simpa [inversePrice] using ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (by linarith : 0 ≤ 1 + potential black seed p))
  | @extend T U p q b k A Z hp hm _ ih =>
    rw [inversePrice_mul]
    refine (mul_le_mul' (operation_price b (move_capacity hm hp)) ih).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [move_charge hm hp]))

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem seed_size (x : TV) : (checkerboardSevenFaceSites x).card ≤ 4 := by
  unfold checkerboardSevenFaceSites
  exact Finset.card_le_four

theorem exterior_route (he : 2 ∣ L) (phase : ZMod 2) {v : TV} {B S : Finset TV}
    (hv : v ∈ B) (hs : S ∈ exteriorRootComponents Γ B v) :
    ∃ x ∈ S, x ∉ B ∧ ∃ a ∈ checkerboardSevenSelectedFaces S,
      x ∈ checkerboardSevenFaceSites a ∧ ∃ A Z,
      Route (checkerboardSevenBlack he phase) (checkerboardSevenFaceSites a)
        (checkerboardSevenFaceHalo S) 0 A Z := by
  obtain ⟨hvs, _, ho⟩ := (mem_exteriorRootComponents Γ B v S).mp hs
  obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp ho
  have hne : x ≠ v := fun e ↦ hn (e.symm ▸ hv)
  have hsize := Finset.one_lt_card.mpr ⟨x, hx, v, hvs, hne⟩
  obtain ⟨a, ha, hxa, hg⟩ := checkerboardSevenBlockGrowth_at_vertex S x hx
    (connected_of_mem_exteriorRootComponents Γ hs).preconnected hsize
  exact ⟨x, hx, hn, a, ha, hxa, route_exists
    (fun _ _ ↦ checkerboardSevenBlack_adj he phase) hg (pending_zero _ _)⟩

theorem routed_bound (black : TV → Bool) (S : Finset TV) (a : TV)
    (hr : Route black (checkerboardSevenFaceSites a) (checkerboardSevenFaceHalo S) 0 A Z)
    (K : ℝ) :
    inversePrice (ENNReal.ofReal (Real.exp K) * A) (ENNReal.ofReal (Real.exp K) * Z) ≤
      ENNReal.ofReal (Real.exp (3 / 4 * K + 1 +
        coreLog black (checkerboardSevenFaceHalo S) + 5 * S.card / 1000000)) := by
  have he : Real.exp K * Real.exp K ≤ Real.exp (8 / 3 * (3 / 4 * K)) := by
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  rw [inversePrice_mul]
  refine (mul_le_mul' (paired_price (Real.exp_pos K) (Real.exp_pos K) he)
    (route_price hr (seed_size a))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [halo_potential black S]))

end PEPSProofs.ReadoutBorn.CheckerboardSeven
