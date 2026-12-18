import PEPSProofs.CheckerboardSevenBondLogPrice

/-! Pending directions in a reversed square growth. A white site sends one
direction to an earlier black neighbor outside its block. The potential counts
internal edges by half the degree sum. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "deg" => supportDegree Γ

def Pending (black : TV → Bool) (T : Finset TV) (p : TV → ℕ) : Prop :=
  ∀ x ∈ T, p x + deg T x ≤ 4 ∧ (black x = false → p x = 0)

def sendTo (p : TV → ℕ) (w x : TV) := p x + if w = x then 1 else 0

def siteCharge (b : Bool) : ℝ := if b then 972623 else 331580

def coreLog (black : TV → Bool) (T : Finset TV) : ℝ :=
  ((∑ x ∈ T, siteCharge (black x)) - 112545 / 2 * (∑ x ∈ T, (deg T x : ℝ))) / 10000000

def potential (black : TV → Bool) (T : Finset TV) (p : TV → ℕ) : ℝ :=
  coreLog black T + (10 * T.card - 272162 * (∑ x ∈ T, (p x : ℝ))) / 10000000

variable {black : TorusVertex L L → Bool} {p : TorusVertex L L → ℕ}
  {T U : Finset (TorusVertex L L)} {x y w : TorusVertex L L}

omit [Fact (2 < L)] in
theorem deg_add (hx : x ∉ T) (w : TV) :
    deg (insert x T) w = deg T w + if (Γ).Adj x w then 1 else 0 := by
  by_cases h : (Γ).Adj x w
  · have hn : x ∉ T.filter ((Γ).Adj w) := fun hh ↦ hx (Finset.mem_filter.mp hh).1
    simp only [supportDegree, Finset.filter_insert, h, h.symm, Finset.card_insert_of_notMem hn, ite_true]
  · have hn : ¬ (Γ).Adj w x := fun hh ↦ h hh.symm
    simp only [supportDegree, Finset.filter_insert, h, hn, ite_false, add_zero]

omit [Fact (2 < L)] in
theorem pending_shrink (hp : Pending black U p) (h : T ⊆ U) : Pending black T p := by
  intro v hv
  obtain ⟨hk, hw⟩ := hp v (h hv)
  exact ⟨le_trans (Nat.add_le_add_left (degree_mono Γ U h v) _) hk, hw⟩

omit [Fact (2 < L)] in
theorem pending_send (hp : Pending black (insert y T) p) (hy : y ∉ T)
    (hw : black w = true) (hyw : (Γ).Adj y w) : Pending black T (sendTo p w) := by
  intro x hx
  obtain ⟨hk, h0⟩ := hp x (Finset.mem_insert_of_mem hx)
  rw [deg_add hy] at hk
  by_cases h : w = x
  · subst x
    rw [ite_eq_left hyw] at hk
    simp only [sendTo, ite_true, hw, Bool.true_eq_false, false_implies, and_true]
    omega
  · simp only [sendTo, ite_eq_right h, add_zero]
    exact ⟨by omega, h0⟩

omit [Fact (2 < L)] in
theorem total_degree_add (hx : x ∉ T) :
    (∑ w ∈ insert x T, (deg (insert x T) w : ℝ)) =
      (∑ w ∈ T, (deg T w : ℝ)) + 2 * deg T x := by
  rw [Finset.sum_insert hx]
  have he : (∑ w ∈ T, if (Γ).Adj x w then (1 : ℝ) else 0) = deg T x :=
    Finset.sum_boole ((Γ).Adj x) T
  simp only [deg_add hx, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_add_distrib, he, ite_eq_right (show ¬ (Γ).Adj x x from fun h ↦ h.ne rfl)]
  ring

omit [Fact (2 < L)] in
theorem potential_add (black : TV → Bool) (p : TV → ℕ) (hx : x ∉ T) :
    potential black (insert x T) p = potential black T p +
      (siteCharge (black x) - 112545 * deg T x + 10 - 272162 * p x) / 10000000 := by
  unfold potential coreLog
  rw [total_degree_add hx, Finset.card_insert_of_notMem hx, Finset.sum_insert hx,
    Finset.sum_insert hx]
  push_cast
  ring

omit [Fact (2 < L)] in
theorem potential_send (black : TV → Bool) (p : TV → ℕ) (hw : w ∈ T) :
    potential black T (sendTo p w) = potential black T p - 272162 / 10000000 := by
  simp [potential, sendTo, Finset.sum_add_distrib, hw]
  ring

theorem pending_zero (black : TV → Bool) (T : Finset TV) : Pending black T 0 := by
  intro x _
  simpa using opened_degree T Γ le_rfl x

omit [Fact (2 < L)] in
theorem seed_potential (hp : Pending black T p) (ht : T.card ≤ 4) :
    -1 ≤ potential black T p := by
  have h₁ : 0 ≤ ∑ x ∈ T, siteCharge (black x) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    unfold siteCharge
    split <;> norm_num
  have h₂ : (∑ x ∈ T, (p x : ℝ)) + (∑ x ∈ T, (deg T x : ℝ)) ≤ 16 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ))
      fun x hx ↦ by exact_mod_cast (hp x hx).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast (show T.card * 4 ≤ 16 by omega)
  have h₃ : 0 ≤ ∑ x ∈ T, (deg T x : ℝ) := by positivity
  unfold potential coreLog
  linarith only [h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) T.card]

theorem halo_potential (black : TV → Bool) (S : Finset TV) :
    potential black (checkerboardSevenFaceHalo S) 0 ≤
      coreLog black (checkerboardSevenFaceHalo S) + 5 * S.card / 1000000 := by
  have hn : ((checkerboardSevenFaceHalo S).card : ℝ) ≤ 5 * S.card := by
    exact_mod_cast (Finset.card_le_card (checkerboardSevenFaceHalo_subset_closed S)).trans
      (closedSupportNeighborhood_card_le_five_mul Γ S (fun x ↦ torus_degree_four x))
  simp only [potential, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero]
  linarith only [hn]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
