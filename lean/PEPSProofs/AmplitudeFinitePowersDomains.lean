import PEPSProofs.AmplitudeFinitePowersGaussian
import PEPSProofs.FrontierExteriorTrace
import PEPSProofs.TorusGaussianPrefix

/-! The actual last row-major cavity and the two-hole split of the torus in `amp:thm:finitepowers`. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open FrontierFive
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ}

theorem cavity_numbering (v : V) (S : Finset V) (A : SiteRows G D 1) :
    let c := exteriorCut G {v}
    let f := (Fintype.equivFin (SiteIndex G D v)).symm.trans (c.oneHoleIndexEquiv v rfl)
    gaussianGraphCavityState A S v = (c.cutState A S).submatrix f f := by
  intro c f
  unfold gaussianGraphCavityState
  rw [← c.cutState_oneHole v rfl A S, Matrix.submatrix_submatrix]
  rfl

theorem prefixError_eq (v : V) (U S : Finset V) :
    prefixError (D := D) (exteriorCut G {v}) U S = gaussianCavityDistance U S v := by
  funext x
  let c := exteriorCut G {v}
  let f := (Fintype.equivFin (SiteIndex G D v)).symm.trans (c.oneHoleIndexEquiv v rfl)
  unfold prefixError gaussianCavityDistance
  rw [Matrix.traceDistance_comm, cavity_numbering v S, cavity_numbering v U]
  exact twice_distance (c.cutState_posSemidef _ _).isHermitian
    (c.cutState_posSemidef _ _).isHermitian f

theorem prefixPurity_eq (v : V) (S : Finset V) :
    prefixPurity (D := D) (exteriorCut G {v}) S =
      fun x ↦ purity (gaussianGraphCavityState (gaussianGraphRows x) S v) := by
  funext x
  rw [cavity_numbering, prefixPurity, purity, purity, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv]

def pairCut (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Cut G :=
  let c := exteriorCut G {v, w}
  c.restrict (c.selected.filter fun e ↦ e.2 = v) (Finset.filter_subset _ _)

theorem pairCut_selected {v w : V} (h : ¬ G.Adj v w) (a b : V) :
    (a, b) ∈ (pairCut G v w).selected ↔ G.Adj a v ∧ b = v := by
  simp only [pairCut, Cut.restrict, exteriorCut, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ha, _⟩, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, not_or.mpr ⟨ha.ne, fun he ↦ h (he ▸ ha.symm)⟩, Or.inl rfl⟩, rfl⟩

theorem pairCut_traced {v w : V} (hne : v ≠ w) (h : ¬ G.Adj v w) (a b : V) :
    (a, b) ∈ (exteriorCut G {v, w}).selected ∧ (a, b) ∉ (pairCut G v w).selected ↔
      G.Adj a w ∧ b = w := by
  rw [pairCut_selected h]
  simp only [exteriorCut, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ha, _, rfl | rfl⟩, hn⟩
    · exact (hn ⟨ha, rfl⟩).elim
    · exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, not_or.mpr ⟨fun he ↦ h (he ▸ ha), ha.ne⟩, Or.inr rfl⟩, fun hm ↦ hne hm.2.symm⟩

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def lastIndex (L : ℕ) [NeZero L] : Fin (L * L) :=
  ⟨L * L - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne _)) one_pos⟩

def lastSite (L : ℕ) [NeZero L] := (rowMajorIndex L).symm (lastIndex L)

omit [Fact (1 < L)] in
theorem last_prefix :
    rowMajorPrefix L (lastIndex L) = Finset.univ.erase (lastSite L) := by
  ext v
  rw [rowMajorPrefix, Finset.mem_filter, Finset.mem_erase]
  simp only [Finset.mem_univ, true_and, and_true, lastSite, ne_eq, Equiv.eq_symm_apply,
    Fin.ext_iff, lastIndex]
  omega

theorem last_local_prefix (r : ℕ) :
    localRowMajorPrefix (lastIndex L) r = (torusPrefixBall (lastSite L) r).erase (lastSite L) := by
  rw [localRowMajorPrefix, last_prefix]
  ext x
  simp [lastSite]

def lastPurity (r : ℕ) (x : gaussianGraphSamples TG D 1) : ℝ :=
  purity (gaussianGraphCavityState (gaussianGraphRows x) (localRowMajorPrefix (lastIndex L) r)
    (lastSite L))

def lastError (r : ℕ) (x : gaussianGraphSamples TG D 1) : ℝ :=
  gaussianCavityDistance (rowMajorPrefix L (lastIndex L)) (localRowMajorPrefix (lastIndex L) r)
    (lastSite L) x

theorem last_estimate (hD : D ≠ 0) (r : ℕ) :
    TraceEstimate (gaussianGraphLaw TG D 1) (lastPurity r) (lastError r) := by
  let c := exteriorCut TG {lastSite L}
  have hu : ∀ v : c.Remaining, v.val ∈ rowMajorPrefix L (lastIndex L) := by
    rw [last_prefix]
    exact fun v ↦ Finset.mem_erase.mpr ⟨fun he ↦ v.property (Finset.mem_singleton.mpr he),
      Finset.mem_univ _⟩
  have h := gaussian_prefix_estimate c hD hu (localRowMajorPrefix (lastIndex L) r)
  unfold c at h
  rw [prefixError_eq, prefixPurity_eq] at h
  exact h

def surviving (v w : TV) : Finset TV := Finset.univ \ {v, w}

omit [Fact (1 < L)] in
theorem surviving_card {v w : TV} (hne : v ≠ w) :
    (surviving v w).card = L ^ 2 - 2 := by
  rw [surviving, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_congr (rowMajorIndex L), Fintype.card_fin,
    Finset.card_pair hne, pow_two]

def pairPurity (v w : TV) := selectedPurity (D := D) (pairCut TG v w) (surviving v w)

def pairError (v w : TV) := splitError (D := D) (pairCut TG v w) (surviving v w)

theorem pair_estimate (hD : D ≠ 0) (v w : TV) :
    TraceEstimate (gaussianGraphLaw TG D 1) (pairPurity v w) (pairError v w) := by
  exact gaussian_split_estimate (pairCut TG v w) hD
    (fun u ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.property⟩)

end PEPSProofs.AmplitudeFinitePowers
