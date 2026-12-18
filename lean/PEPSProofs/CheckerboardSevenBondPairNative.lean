import PEPSProofs.CheckerboardSevenBondPairBall
import PEPSProofs.CheckerboardNineNative
import PEPSProofs.ReadoutDeletionEightPlanEarlierDimer
import PEPSProofs.CheckerboardSevenDimerSmallEndpoints

/-! The full active dimer at exponent 8/3 under the sharp Gaussian law. -/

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
open ReadoutGraphDimer
open CheckerboardNine (mark)
open SevenDimerCertificate (dimerBlock)

attribute [local instance] endpointClosedFintype endpointClosedConfigFintype

theorem native_pair_price (i j : Fin 3) :
    readoutDimerDimensionMoment (7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) 7 (8 / 3) ≤
      ballPairCost i j := by
  have h₁ : (dimerBlock i j).rows = 7 ^ (i.val + 1) := one_mul _
  have h₂ : (dimerBlock i j).columns = 2 * 7 ^ (j.val + 1) := one_mul _
  rw [← h₁, ← h₂, readoutDimerDimensionMoment_eq_frobenius (by rw [h₁]; positivity)
    (by rw [h₂]; positivity) (by decide)
    (by norm_num)]
  exact SevenDimerCertificate.all_gaussianDimer_noGifts_endpoints i j

omit [Fact (1 < L)] in
theorem native_pair_dimensions (H : Finset TV) (hw : v ∉ H) (x : TV) (i j : Fin 3) :
    readoutDimerDimensionMoment ((2 - mark H x) * 7 ^ (i.val + 1))
      ((2 - mark H v) * 7 ^ (j.val + 1)) 7 (8 / 3) ≤ ballPairCost i j := by
  refine le_trans ?_ (native_pair_price i j)
  refine readoutDimerDimensionMoment_mono (by positivity) (by positivity) (by decide)
    ?_ ?_ le_rfl (by norm_num)
  · exact Nat.le_mul_of_pos_left _ (by unfold mark; split <;> decide)
  simp [mark, hw]

theorem closed_count (P : ReadoutGraphDimer Γ) (hd : Disjoint T P.sites) (a : Fin 2) :
    Fintype.card (P.EndpointClosedConfig a (P.earlierBoundary T) 7) =
      7 ^ supportDegree Γ T (P.vertex a).val := by
  simp [EndpointClosedConfig, P.earlierBoundary_card_at T hd, readoutEightEarlierDegree,
    CheckerboardPlan.degree_contacts]

theorem native_pair_cut {H B : Finset TV} (y : H → Fin 2) (P : ReadoutGraphDimer Γ)
    (hd : Disjoint T P.sites) (hb : P.sites ⊆ B) :
    ballPiece H y B T (T ∪ P.sites)
      (readoutDimerDimensionMoment ((2 - mark H P.left) * 7 ^ supportDegree Γ T P.left)
        ((2 - mark H P.right) * 7 ^ supportDegree Γ T P.right) 7 (8 / 3)) := by
  let U := B ∩ (Finset.univ \ T)
  have hu : P.sites ⊆ U := by
    intro w hw
    exact Finset.mem_inter.mpr ⟨hb hw, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h ↦ Finset.disjoint_left.mp hd h hw⟩⟩
  have ht : B ∩ (Finset.univ \ (T ∪ P.sites)) = U \ P.sites := by
    ext w
    simp [U, and_assoc]
  have he : (T ∪ P.sites) \ T = P.sites := by
    ext w
    have h : w ∈ P.sites → w ∉ T := fun h hw ↦ Finset.disjoint_left.mp hd hw h
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hm := CheckerboardNine.native_moment (by decide : 0 < 7) H y P (P.earlierBoundary T)
    U hu (fun e he w hw hwU ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwU).2).2
      (P.earlierBoundary_closed T hd e he w hw)) (8 / 3) (by norm_num)
  rw [closed_count P hd 0, closed_count P hd 1] at hm
  unfold ballPiece
  rw [he]
  filter_upwards [hm] with w hw
  refine (le_of_eq (lintegral_congr ?_)).trans hw
  intro z
  change sharpPower Γ (history H y) (B ∩ (Finset.univ \ T))
    (B ∩ (Finset.univ \ (T ∪ P.sites))) _ = _
  rw [sharpPower_factor, CheckerboardDirect.factor_eq, ht]

theorem active_pair_bound {H B : Finset TV} {a b : ℕ} {A : ℝ≥0∞} (y : H → Fin 2)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hi : supportDegree Γ T x = a) (hj : supportDegree Γ T v = b)
    (h₁ : x ∈ B) (h₂ : v ∈ B)
    (hm : readoutDimerDimensionMoment ((2 - mark H x) * 7 ^ a)
      ((2 - mark H v) * 7 ^ b) 7 (8 / 3) ≤ A) :
    ballPiece H y B T (insert x (insert v T)) A := by
  let P : ReadoutGraphDimer Γ := ⟨x, v, ha⟩
  have hd : Disjoint T P.sites := by simp [P, sites, hx, hv]
  have hb : P.sites ⊆ B := by simp [P, sites, Finset.insert_subset_iff, h₁, h₂]
  have he : T ∪ P.sites = insert x (insert v T) := by
    ext w
    simp [P, sites]
  have h := native_pair_cut y P hd hb
  rw [he, show P.left = x from rfl, show P.right = v from rfl, hi, hj] at h
  exact ReadoutCutRatioMoment.mono_cost h hm

theorem active_pair {H B : Finset TV} (y : H → Fin 2)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1)
    (h₁ : x ∈ B) (h₂ : v ∈ B) :
    ballPiece H y B T (insert x (insert v T)) (ballPairCost i j) := by
  exact active_pair_bound y hx hv ha hi hj h₁ h₂ (native_pair_dimensions H hw x i j)

theorem mixed_dimer {H : Finset TV} (y : H → Fin 2) (B : Finset TV)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1) :
    ballPiece H y B T (insert x (insert v T)) (ballPairCost i j) := by
  exact ball_pair y hx hv ha hw hi hj (active_pair y hx hv ha hw hi hj)

def SmallTrace : Prop := readoutDimerDimensionMoment 14 14 7 (8 / 3) ≤ tracePairCost

theorem trace_of_empty {U : Finset TV} {A : ℝ≥0∞}
    (h : ballPiece ∅ (fun _ ↦ 0) Finset.univ T U A) : tracePiece T U A := by
  have hh : history (∅ : Finset TV) (fun _ ↦ 0) = fun _ ↦ none := by
    funext w
    simp [history]
  simpa only [ballPiece, hh, Finset.univ_inter, tracePiece] using h

theorem trace_minimal (hs : SmallTrace) (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v)
    (hi : supportDegree Γ T x = 1) (hj : supportDegree Γ T v = 1) :
    tracePiece T (insert x (insert v T)) tracePairCost := by
  apply trace_of_empty
  exact active_pair_bound _ hx hv ha hi hj (Finset.mem_univ _) (Finset.mem_univ _)
    (by simpa [mark, SmallTrace] using hs)

theorem plain_dimer (hs : SmallTrace) {H : Finset TV} (y : H → Fin 2) (B : Finset TV)
    (hx : x ∉ T) (hv : v ∉ T) (ha : (Γ).Adj x v) (hw : v ∉ H)
    (hi : supportDegree Γ T x = i.val + 1) (hj : supportDegree Γ T v = j.val + 1) :
    afterSeed Γ H y B T (insert x (insert v T)) (ballPairCost i j)
      (ENNReal.ofReal (tracedTarget (dimerBlock i j) 0 : ℝ)) := by
  rw [tracePairCost_eq]
  refine ⟨mixed_dimer y B hx hv ha hw hi hj, trace_pair hx hv ha hi hj ?_⟩
  rintro rfl rfl
  exact trace_minimal hs hx hv ha hi hj

end PEPSProofs.ReadoutBorn.CheckerboardSeven
