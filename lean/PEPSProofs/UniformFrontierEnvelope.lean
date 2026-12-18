import PEPSProofs.UniformFrontierCertificate

/-! The finite spectator recurrence bounds the product for arbitrary endpoint
partitions. The simple geometric bound controls the unbounded range. -/

namespace PEPSProofs.UniformFrontier

open FrontierFive (Profile rootTypes)

private theorem Reference.envelopePrefix_size (b : Reference) (o r : ℕ) :
    (b.envelopePrefix o r).size = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Reference.envelopePrefix, ih]

private theorem Reference.envelopePrefix_get (b : Reference) (o : ℕ) {s r : ℕ} (hs : s ≤ r) :
    (b.envelopePrefix o r)[s]! = b.envelope o s := by
  induction r with
  | zero =>
    have h : s = 0 := by omega
    subst s
    rfl
  | succ r ih =>
    by_cases hsr : s ≤ r
    · have hi : s < (b.envelopePrefix o r).size := by rw [b.envelopePrefix_size]; omega
      rw [Reference.envelopePrefix, getElem!_pos _ _ (by rw [Array.size_push]; omega),
        Array.getElem_push_lt hi, ← getElem!_pos (b.envelopePrefix o r) s hi]
      exact ih hsr
    · have h : s = r + 1 := by omega
      subst s
      rfl

theorem Reference.envelope_zero (b : Reference) (o : ℕ) : b.envelope o 0 = 1 := rfl

private theorem Reference.envelope_succ (b : Reference) (o r : ℕ) :
    b.envelope o (r + 1) = ((List.range (min (r + 1) o)).map
      (fun j => b.envelope o (r - j) * haar b.bond b.physical (j + 1) 0)).foldl max 0 := by
  let prev := b.envelopePrefix o r
  let next := ((List.range (min (r + 1) o)).map
      (fun j => prev[r - j]! * haar b.bond b.physical (j + 1) 0)).foldl max 0
  have hs : prev.size = r + 1 := b.envelopePrefix_size o r
  have hget : (prev.push next)[r + 1]! = next := by
    simpa only [hs] using (show (prev.push next)[prev.size]! = next by
      rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq])
  change (prev.push next)[r + 1]! = _
  rw [hget]
  dsimp only [next]
  have hf : (fun j : ℕ => prev[r - j]! * haar b.bond b.physical (j + 1) 0) =
      (fun j : ℕ => b.envelope o (r - j) * haar b.bond b.physical (j + 1) 0) := by
    funext j
    rw [b.envelopePrefix_get o (Nat.sub_le r j)]
  rw [hf]

theorem Reference.envelope_step (b : Reference) (o n : ℕ) {s : ℕ}
    (hs : 0 < s) (hso : s ≤ o) :
    b.envelope o n * haar b.bond b.physical s 0 ≤ b.envelope o (n + s) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show n + (j + 1) = (n + j) + 1 by omega, b.envelope_succ]
  let f := fun i : ℕ => b.envelope o (n + j - i) * haar b.bond b.physical (i + 1) 0
  let l := (List.range (min (n + j + 1) o)).map f
  have hmem : b.envelope o n * haar b.bond b.physical (j + 1) 0 ∈ l := by
    refine List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    dsimp [f]
    rw [Nat.add_sub_cancel]
  change _ ≤ l.foldl max 0
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hmem)]
  exact (List.le_max_of_mem hmem).trans (le_max_right _ _)

private theorem Reference.haar_nonneg_small (b : Reference) {s : ℕ} (hs : 0 < s) (h : s ≤ 4) :
    0 ≤ haar b.bond b.physical s 0 := by
  have hc : ∀ (b : Reference) (j : Fin 4), 0 ≤ haar b.bond b.physical (j.val + 1) 0 := by
    decide +kernel
  let j : Fin 4 := ⟨s - 1, by omega⟩
  have he : j.val + 1 = s := by dsimp [j]; omega
  simpa only [he] using hc b j

theorem Reference.spectatorProduct_le_envelope (b : Reference) {o : ℕ} (ho : o ≤ 4)
    (parts : List ℕ) (hparts : ∀ s ∈ parts, 0 < s ∧ s ≤ o) :
    (parts.map fun s => haar b.bond b.physical s 0).prod ≤ b.envelope o parts.sum := by
  induction parts with
  | nil => rw [List.map_nil, List.prod_nil, List.sum_nil, b.envelope_zero]
  | cons s parts ih =>
    have hs := hparts s (by simp)
    have hrest := ih (fun j hj => hparts j (by simp [hj]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      _ ≤ haar b.bond b.physical s 0 * b.envelope o parts.sum :=
        mul_le_mul_of_nonneg_left hrest (b.haar_nonneg_small hs.1 (hs.2.trans ho))
      _ ≤ b.envelope o (s + parts.sum) := by
        rw [Nat.add_comm, mul_comm]
        exact b.envelope_step o parts.sum hs.1 hs.2

theorem Reference.haar_le_sigma_pow (b : Reference) {o s : ℕ}
    (ho : o ≤ 4) (hs : 0 < s) (hso : s ≤ o) :
    haar b.bond b.physical s 0 ≤ b.sigma o ^ s := by
  let i : Fin 4 := ⟨o - 1, by omega⟩
  let j : Fin 4 := ⟨s - 1, by omega⟩
  have hij : j ≤ i := by change s - 1 ≤ o - 1; omega
  have he : i.val + 1 = o := by dsimp [i]; omega
  have hs' : j.val + 1 = s := by dsimp [j]; omega
  simpa only [he, hs'] using (b.sigma_certificate i).2.2 j hij

theorem Reference.spectatorProduct_le_sigma_pow (b : Reference) {o : ℕ} (ho : o ≤ 4)
    (hσ : 0 ≤ b.sigma o) (parts : List ℕ) (hparts : ∀ s ∈ parts, 0 < s ∧ s ≤ o) :
    (parts.map fun s => haar b.bond b.physical s 0).prod ≤ b.sigma o ^ parts.sum := by
  induction parts with
  | nil => simp
  | cons s parts ih =>
    have hs := hparts s (by simp)
    have hrest (j : ℕ) (hj : j ∈ parts) := hparts j (by simp [hj])
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    calc
      _ ≤ haar b.bond b.physical s 0 * b.sigma o ^ parts.sum :=
        mul_le_mul_of_nonneg_left (ih hrest) (b.haar_nonneg_small hs.1 (hs.2.trans ho))
      _ ≤ _ := mul_le_mul_of_nonneg_right (b.haar_le_sigma_pow ho hs.1 hs.2) (pow_nonneg hσ _)

/-- Each partition of the old selected legs is covered, including zero legs. -/
theorem Reference.spectatorProduct_le_bound (b : Reference) (root : Profile) (hroot : root ∈ rootTypes)
    (parts : List ℕ) (hparts : ∀ s ∈ parts, 0 < s ∧ s ≤ root.1) :
    (parts.map fun s => haar b.bond b.physical s 0).prod ≤ b.spectatorBound root.1 parts.sum := by
  have ho : 0 < root.1 ∧ root.1 + root.2 ≤ 4 := (Finset.mem_filter.mp hroot).2
  unfold Reference.spectatorBound
  split
  · exact b.spectatorProduct_le_envelope (by omega) parts hparts
  · exact b.spectatorProduct_le_sigma_pow (by omega) (b.sigma_le_tailRatio root hroot).1 parts hparts

end PEPSProofs.UniformFrontier
