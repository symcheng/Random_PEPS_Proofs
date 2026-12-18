import PEPSProofs.AmplitudeFinitePowersGridEnergy

/-! Positive correlations for products of signs in a ferromagnetic model with fixed exterior spins. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

def spinSign (v : V) (A : Finset V) : ℝ := if v ∈ A then -1 else 1

def SignCharacter (χ : Finset V → ℝ) : Prop :=
  ∃ f : V → ℝ, (∀ v, |f v| = 1) ∧ ∀ A, χ A = ∏ v ∈ A, f v

omit [Fintype V] in
theorem spin_character (v : V) : SignCharacter (spinSign v) := by
  refine ⟨fun x ↦ if v = x then -1 else 1, ?_, ?_⟩
  · intro x
    by_cases h : v = x <;> simp [h]
  intro A
  simp [spinSign, Finset.prod_ite_eq]

omit [Fintype V] [LinearOrder V] in
theorem SignCharacter.mul (hχ : SignCharacter χ) (hψ : SignCharacter ψ) :
    SignCharacter (fun A ↦ χ A * ψ A) := by
  obtain ⟨f, hf, ef⟩ := hχ
  obtain ⟨g, hg, eg⟩ := hψ
  exact ⟨fun v ↦ f v * g v, fun v ↦ by simp [abs_mul, hf, hg],
    fun A ↦ by simp only [ef, eg, Finset.prod_mul_distrib]⟩

def DominatedSigns (S : Finset V) (W Z : Finset V → ℝ) : Prop :=
  ∀ χ, SignCharacter χ → |∑ A ∈ S.powerset, χ A * W A| ≤ ∑ A ∈ S.powerset, χ A * Z A

omit [Fintype V] [LinearOrder V] in
theorem dominated_one (S : Finset V) : DominatedSigns S (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro χ ⟨f, hf, he⟩
  simp only [mul_one, he, ← Finset.prod_add_one]
  refine (abs_of_nonneg (Finset.prod_nonneg ?_)).le
  intro v _
  linarith only [neg_le_abs (f v), hf v]

variable {Z : Finset V → ℝ}

omit [Fintype V] [LinearOrder V] in
theorem DominatedSigns.step (h : DominatedSigns S W Z) (hψ : SignCharacter ψ)
    {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    DominatedSigns S (fun A ↦ (a + b * ψ A) * W A) (fun A ↦ (c + d * ψ A) * Z A) := by
  intro χ hχ
  have hs (f : Finset V → ℝ) (s t : ℝ) :
      (∑ A ∈ S.powerset, χ A * ((s + t * ψ A) * f A)) =
        s * (∑ A ∈ S.powerset, χ A * f A) +
          t * ∑ A ∈ S.powerset, χ A * ψ A * f A := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, hs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha (h _ hχ) (abs_nonneg _) ((abs_nonneg a).trans ha))
    (mul_le_mul hb (h _ (hχ.mul hψ)) (abs_nonneg _) ((abs_nonneg b).trans hb))

def spinBond (q : ℝ) (e : Edge G) (A : Finset V) :=
  if e ∈ wickBoundaryEdges G A then q else 1

def spinMark (B : Finset (Edge G)) (e : Edge G) (A : Finset V) : ℝ :=
  if (e ∈ B ↔ e ∈ wickBoundaryEdges G A) then 1 / 2 else 0

def bondSign (e : Edge G) (A : Finset V) : ℝ := spinSign e.val.1 A * spinSign e.val.2 A

theorem spinBond_eq (q : ℝ) (e : Edge G) (A : Finset V) :
    spinBond q e A = (1 + q) / 2 + (1 - q) / 2 * bondSign e A := by
  by_cases h : e.val.1 ∈ A <;> by_cases k : e.val.2 ∈ A <;>
    simp [spinBond, bondSign, spinSign, wickBoundaryEdges, h, k] <;> ring

theorem spinMark_eq (B : Finset (Edge G)) (e : Edge G) (A : Finset V) :
    spinMark B e A = 1 / 4 + (if e ∈ B then -(1 / 4) else 1 / 4) * bondSign e A := by
  by_cases h : e.val.1 ∈ A <;> by_cases k : e.val.2 ∈ A <;> by_cases hb : e ∈ B <;>
    norm_num [spinMark, bondSign, spinSign, wickBoundaryEdges, h, k, hb]

theorem dominated_bonds (S : Finset V) (hq : 0 ≤ q) (hu : q ≤ 1 / 2)
    (R B T : Finset (Edge G)) :
    DominatedSigns S (fun A ↦ ∏ e ∈ T, if e ∈ R then spinMark B e A else spinBond q e A)
      (fun A ↦ ∏ e ∈ T, spinBond q e A) := by
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using dominated_one S
  | @insert e T he ih =>
    have hχ : SignCharacter (bondSign e) := (spin_character _).mul (spin_character _)
    simp only [Finset.prod_insert he]
    by_cases hr : e ∈ R
    · simp only [hr, ↓reduceIte, spinMark_eq, spinBond_eq]
      simp only [spinMark_eq, spinBond_eq] at ih
      apply ih.step hχ
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith
      · split <;> norm_num <;> linarith
    · simp only [hr, ↓reduceIte, spinBond_eq] at ih ⊢
      apply ih.step hχ <;> exact (abs_of_nonneg (by linarith)).le

theorem bond_product (q : ℝ) (A : Finset V) :
    (∏ e : Edge G, spinBond q e A) = q ^ supportBoundaryCount G A := by
  unfold spinBond
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const, card_wickBoundaryEdges]

def magnet (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (S : Finset V) (v : V) :=
  ∑ A ∈ S.powerset, spinSign v A * q ^ supportBoundaryCount G A

theorem magnet_nonneg (S : Finset V) (v : V) (hq : 0 ≤ q) (hu : q ≤ 1 / 2) :
    0 ≤ magnet G q S v := by
  have h := dominated_bonds S hq hu ∅ ∅ (Finset.univ : Finset (Edge G)) _ (spin_character v)
  simpa only [magnet, bond_product] using (abs_nonneg _).trans h

end PEPSProofs.AmplitudeFinitePowers
