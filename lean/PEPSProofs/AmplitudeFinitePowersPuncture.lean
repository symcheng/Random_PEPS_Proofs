import PEPSProofs.AmplitudeFinitePowersHole
import PEPSProofs.AmplitudeFinitePowersReduction
import PEPSProofs.AmplitudeFinitePowersWindow

/-! Both finite-power geometries are punctured after reinsertion, with at most n + 1 active sites. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- A rotated integer diamond splits into two squares according to parity. -/
def tiltedSquare (v : TV) (k : ℕ) : Finset TV :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).image
    fun ij ↦ torusOffset v ((ij.1 : ℤ) + ij.2 - k, (ij.1 : ℤ) - ij.2)

omit [NeZero L] [Fact (1 < L)] in
theorem tiltedSquare_card (v : TV) (k : ℕ) :
    (tiltedSquare v k).card ≤ (k + 1) ^ 2 := by
  unfold tiltedSquare
  exact Finset.card_image_le.trans_eq (by simp [sq])

omit [NeZero L] [Fact (1 < L)] in
theorem tiltedSquare_mem (v : TV) {a b : ℤ} {k : ℕ} (hb : a.natAbs + b.natAbs ≤ k)
    (he : (a + b + k) % 2 = 0) : torusOffset v (a, b) ∈ tiltedSquare v k := by
  let i := ((a + b + k) / 2).toNat
  let j := ((a - b + k) / 2).toNat
  refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, i, j]
    omega
  · refine congrArg (torusOffset v) (Prod.ext ?_ ?_) <;> dsimp [i, j] <;> omega

theorem ball_volume_le (v : TV) {r : ℕ} (hr : 1 ≤ r) :
    (torusPrefixBall v r).card ≤ 2 * r * (r + 1) + 1 := by
  have hs : torusPrefixBall v r ⊆ tiltedSquare v r ∪ tiltedSquare v (r - 1) := by
    intro u hu
    obtain ⟨a, b, hab, rfl⟩ := mem_torusPrefixBall_integer_displacement hu
    apply Finset.mem_union.mpr
    by_cases he : (a + b + r) % 2 = 0
    · exact Or.inl (tiltedSquare_mem v hab he)
    · exact Or.inr (tiltedSquare_mem v (a := a) (b := b) (k := r - 1) (by omega) (by omega))
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add (tiltedSquare_card v _) (tiltedSquare_card v _)).trans_eq ?_))
  rw [Nat.sub_add_cancel hr]
  ring

def Domain.active : Domain L → Finset TV
  | .holes v w .. => surviving v w
  | .last r .. => localRowMajorPrefix (lastIndex L) r

def Domain.root : Domain L → TV
  | .holes v .. => v
  | .last .. => lastSite L

theorem Domain.root_inactive (t : Domain L) : t.root ∉ t.active := by
  cases t with
  | holes v w _ _ _ => simp [root, active, surviving]
  | last r _ _ => simp [root, active, last_local_prefix]

theorem Domain.card_le (t : Domain L) : t.active.card ≤ t.size := by
  cases t with
  | holes v w _ hne _ => exact (surviving_card hne).le
  | last r hr _ =>
    have h : lastSite L ∈ torusPrefixBall (lastSite L) r := by simp [torusPrefixBall]
    rw [active, last_local_prefix, Finset.card_erase_of_mem h, size]
    exact Nat.sub_le_iff_le_add.mpr (ball_volume_le _ hr)

theorem Domain.punctured (t : Domain L) : ∃ w, w ∉ insert t.root t.active := by
  cases t with
  | holes v w _ hne _ => exact ⟨w, by simp [root, active, surviving, hne.symm]⟩
  | last r hr hfit =>
    have hL : 2 * r + 3 ≤ L := by omega
    have hc := (window_fitsChart hL (lastSite L)).mono (ball_subset_window hL _)
    obtain ⟨a, b, ha, _⟩ := hc
    rw [root, active, last_local_prefix, Finset.insert_erase (by simp [torusPrefixBall])]
    exact ⟨(a, b), ha b⟩

theorem Domain.side (t : Domain L) : 2 < L := by
  cases t <;> omega

theorem Domain.cavity (t : Domain L) :
    t.P D =ᵐ[law L D] cavityP t.active t.root := by
  cases t with
  | holes v w _ hne hsep =>
    exact selected_eq_cavity hne hsep (U := surviving v w) (by simp [surviving])
  | last r _ _ => exact EventuallyEq.rfl

theorem Domain.purity (t : Domain L) :
    Integrable (t.P D) (law L D) ∧ ∀ᵐ x ∂law L D, 0 ≤ t.P D x ∧ t.P D x ≤ 1 := by
  obtain ⟨hi, hr⟩ := cavityP_split (G := TG) (D := D) t.active t.root
  refine ⟨hi.congr t.cavity.symm, ?_⟩
  filter_upwards [hr, t.cavity (D := D)] with x hx he
  exact he.symm ▸ hx

theorem Domain.purity_bound (t : Domain L) :
    (∫ x, t.P D x ∂law L D) ≤ (2 : ℝ) ^ (t.active.card + 2) * (D : ℝ)⁻¹ ^ 2 := by
  have : Fact (2 < L) := ⟨t.side⟩
  obtain ⟨w, hw⟩ := t.punctured
  rw [integral_congr_ae t.cavity]
  refine (mean_cavity_le t.root_inactive).trans ?_
  refine (mul_le_mul_of_nonneg_left (punctured_energy (D := D) hw) zero_le_two).trans_eq ?_
  rw [Finset.card_insert_of_notMem t.root_inactive, ← mul_assoc, pow_succ' _ (t.active.card + 1)]

theorem Domain.purity_size (t : Domain L) :
    (∫ x, t.P D x ∂law L D) ≤ (2 : ℝ) ^ (t.size + 2) * (D : ℝ)⁻¹ ^ 2 := by
  refine t.purity_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right t.card_le _)

theorem Domain.active_le (t : Domain L) : t.active.card ≤ L ^ 2 := by
  refine (Finset.card_le_univ _).trans_eq ?_
  rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin, pow_two]

end PEPSProofs.AmplitudeFinitePowers
