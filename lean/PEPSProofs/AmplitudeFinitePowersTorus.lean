import PEPSProofs.AmplitudeFinitePowersPartition
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Half-perimeter marking on a punctured torus. This finite algebra statement
includes winding supports. Transport of bounded planar templates is separate. -/

noncomputable section

open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)
open PEPSProofs.ReadoutBorn (supportBoundaryCount supportBoundaryCount_add_twice_internal)

namespace PEPSProofs.AmplitudeFinitePowers

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

def halfPerimeter (A : Finset (TorusVertex L L)) : ℕ :=
  supportBoundaryCount (torusGraph L L) A / 2

theorem twice_halfPerimeter (A : Finset (TorusVertex L L)) :
    2 * halfPerimeter A = supportBoundaryCount (torusGraph L L) A := by
  have he := supportBoundaryCount_add_twice_internal (torusGraph L L) A
  rw [show (∑ v ∈ A, (torusGraph L L).degree v) = 4 * A.card by
    simp [torus_degree_four, Nat.mul_comm]] at he
  unfold halfPerimeter
  omega

theorem halfPerimeter_pos {Λ : Finset (TorusVertex L L)} {v : TorusVertex L L}
    (hv : v ∉ Λ) (A : Finset (TorusVertex L L)) (hA : A ⊆ Λ) (hne : A.Nonempty) :
    0 < halfPerimeter A := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨p⟩ := torusGraph_connected.preconnected u v
  obtain ⟨e, _, he, he'⟩ := p.exists_boundary_dart (A : Set _) hu (fun h ↦ hv (hA h))
  have hb : 0 < supportBoundaryCount (torusGraph L L) A := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨e.fst, he, Finset.card_pos.mpr ?_⟩
    exact ⟨e.snd, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr e.adj, he'⟩⟩
  rw [← twice_halfPerimeter] at hb
  omega

/-- For p = 1 and any active set omitting a vertex, the polynomial corrected
using the full torus half-perimeter has no terms of weights 1 through h−1.
This includes both active-set geometries, without a claim of uniform locality. -/
theorem torus_patch_correction (T : SquareTorusRows L D 1) (hD : D ≠ 0)
    (Λ : Finset (TorusVertex L L)) {v : TorusVertex L L} (hv : v ∉ Λ)
    (hne : ∀ u ∈ Λ, partialContraction T {u} ≠ 0) {h j : ℕ} (hh : 0 < h)
    (hj : h ≤ j) (heven : Even j) :
    let P := hardCore (torusGraph L L) Λ halfPerimeter
    let z := patchCoeff (unitPatchNorm T)
    let W := markedCorrection P z h j
    let Q := P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) z) * W
    Polynomial.X ^ h ∣ Q - 1 ∧ 0 < W.eval 1 ∧
      Q.eval 1 = unitPatchNorm T Λ * W.eval 1 := by
  have hc := finite_patch_correction T hD Λ hne halfPerimeter
    (halfPerimeter_pos hv) hh hj heven
  dsimp only at hc ⊢
  refine ⟨hc.1, hc.2.1, ?_⟩
  rw [hc.2.2, markedCorrection_one]

end PEPSProofs.AmplitudeFinitePowers
