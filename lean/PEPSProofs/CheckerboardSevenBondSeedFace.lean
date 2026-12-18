import PEPSProofs.CheckerboardSevenBondSeedTrace
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! Orient the first torus face at any of its four corners outside the approximation ball. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def seedFace (a : TV) : ReadoutEightPlaquette Γ where
  a := a
  b := (a.1 + 1, a.2)
  c := (a.1 + 1, a.2 + 1)
  d := (a.1, a.2 + 1)
  ab := TNLean.PEPS.torusGraph_adj_right a.1 a.2
  bc := TNLean.PEPS.torusGraph_adj_up (a.1 + 1) a.2
  cd := (TNLean.PEPS.torusGraph_adj_right a.1 (a.2 + 1)).symm
  da := (TNLean.PEPS.torusGraph_adj_up a.1 a.2).symm
  ac := by intro h; have := congrArg Prod.fst h; simp at this
  bd := by intro h; have := congrArg Prod.fst h; simp at this

theorem seedFace_sites (a : TV) : (seedFace a).sites = checkerboardSevenFaceSites a := by
  rw [ReadoutEightPlaquette.sites, checkerboardSevenFaceSites]
  exact congrArg (insert a) (congrArg (insert (a.1 + 1, a.2)) (Finset.pair_comm _ _))

def shiftFace (P : ReadoutEightPlaquette Γ) : ReadoutEightPlaquette Γ :=
  ⟨P.b, P.c, P.d, P.a, P.bc, P.cd, P.da, P.ab, P.bd, P.ac.symm⟩

theorem shiftFace_sites (P : ReadoutEightPlaquette Γ) : (shiftFace P).sites = P.sites := by
  ext x
  simp only [ReadoutEightPlaquette.sites, shiftFace, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem orient_seed (P : ReadoutEightPlaquette Γ) {x : TV} (hx : x ∈ P.sites) :
    ∃ Q : ReadoutEightPlaquette Γ, Q.a = x ∧ Q.sites = P.sites := by
  simp only [ReadoutEightPlaquette.sites, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨P, rfl, rfl⟩
  · exact ⟨shiftFace P, rfl, shiftFace_sites _⟩
  · exact ⟨shiftFace (shiftFace P), rfl, by rw [shiftFace_sites, shiftFace_sites]⟩
  exact ⟨shiftFace (shiftFace (shiftFace P)), rfl, by simp only [shiftFace_sites]⟩

theorem seed_face_moments (H : Finset TV) (y : H → Fin 2) (B : Finset TV)
    {x a : TV} (hx : x ∉ B) (ha : x ∈ checkerboardSevenFaceSites a) :
    CutPair Γ H y B (checkerboardSevenFaceSites a)
      (ENNReal.ofReal (Real.exp seedLog)) (ENNReal.ofReal (Real.exp seedLog)) := by
  rw [← seedFace_sites] at ha ⊢
  obtain ⟨P, he, hs⟩ := orient_seed _ ha
  rw [← hs]
  exact seed_square H y B P (by rw [he]; exact hx)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
