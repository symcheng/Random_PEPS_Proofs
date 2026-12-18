import PEPSProofs.AmplitudeFinitePowersSixJumps
import PEPSProofs.BiasConstantLogTail

/-! Absorb at most two pins to obtain a set whose complement has no isolated sites. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj_right torusGraph_adj_up)
open ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {S : Finset (TorusVertex L L)} {v w : TorusVertex L L}

theorem ball_exterior (v : TV) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < L) :
    PairedExterior TG (torusPrefixBall v r) := by
  intro x hx
  by_cases hp : (x.1 + 1, x.2) ∈ torusPrefixBall v r
  · refine ⟨(x.1 - 1, x.2), ?_, by
      have h : x = (x.1 - 1 + 1, x.2) := by rw [sub_add_cancel]
      exact (congrArg (fun u ↦ (TG).Adj u (x.1 - 1, x.2)) h).mpr
         (torusGraph_adj_right (x.1 - 1) x.2).symm⟩
    intro hm
    obtain ⟨a, b, hab, he⟩ := mem_torusPrefixBall_integer_displacement hp
    obtain ⟨c, d, hcd, hf⟩ := mem_torusPrefixBall_integer_displacement hm
    have ha : x = torusOffset v (a - 1, b) := by
      simpa [torusOffset, ← add_sub_assoc] using congrArg (fun y : TV ↦ (y.1 - 1, y.2)) he
    have hc : x = torusOffset v (c + 1, d) := by
      simpa [torusOffset, ← add_assoc] using congrArg (fun y : TV ↦ (y.1 + 1, y.2)) hf
    have hi := torusOffset_inj_of_inBox (r := r + 1) (by omega) v
      (z := (a - 1, b)) (w := (c + 1, d)) (by simp only [inOffsetBox, abs_le]; omega)
      (by simp only [inOffsetBox, abs_le]; omega) (ha.symm.trans hc)
    simp only [Prod.mk.injEq] at hi
    have ht : (a - 1).natAbs + b.natAbs ≤ r := by omega
    have hg : (TG).Connected := TNLean.PEPS.torusGraph_connected
    apply hx
    simp only [torusPrefixBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← (hg.preconnected v x).coe_dist_eq_edist, ha]
    exact_mod_cast (BiasConstant.displacement_dist v (a - 1) b).trans ht
  exact ⟨_, hp, torusGraph_adj_right _ _⟩

theorem Domain.paired_hull (t : Domain L) :
    ∃ B : Finset TV, t.active ⊆ B ∧ B.card ≤ t.active.card + 2 ∧ PairedExterior TG B := by
  cases t with
  | holes v w hL hn ha =>
    refine ⟨Finset.univ, Finset.subset_univ _, ?_, fun x hx ↦ (hx (Finset.mem_univ _)).elim⟩
    rw [Finset.card_univ, Fintype.card_congr (rowMajorIndex L), Fintype.card_fin,
      Domain.active, surviving_card hn, pow_two]
    omega
  | last r hr hfit =>
    refine ⟨torusPrefixBall (lastSite L) r, ?_, ?_, ball_exterior _ hr hfit⟩
    · rw [Domain.active, last_local_prefix]
      exact Finset.erase_subset _ _
    · have he : lastSite L ∈ torusPrefixBall (lastSite L) r := by simp [torusPrefixBall]
      rw [Domain.active, last_local_prefix, Finset.card_erase_of_mem he]
      omega

end PEPSProofs.AmplitudeFinitePowers
