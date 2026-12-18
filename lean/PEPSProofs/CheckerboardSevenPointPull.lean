import PEPSProofs.CheckerboardSevenPointSample
import PEPSProofs.CheckerboardSevenPointEnergy

/-! Extract a matrix of independent coordinates using all closed and incoming labels. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

variable {a : ℕ}

def numberRows (q : Option (Fin 2)) {n : ℕ} (hc : Fintype.card K = D ^ n) :
    Fin (rowCount q * D ^ n) ≃ RowList K q :=
  (Fintype.equivFinOfCardEq (point_dim q hc)).symm

def rowSlots {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {q : Option (Fin 2)} (e : Fin a ≃ RowList K q) : Fin a × B ↪ Slots G D v where
  toFun i := (pickRow q (e i.1).2, Fintype.equivFin _ (pointIndex v (L (e i.1).1 i.2)))
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have h₁ : (e i).2 = (e j).2 := (pickRow q).injective (congrArg Prod.fst h)
    have h₂ : ((e i).1,b) = ((e j).1,c) :=
      hL (point_inj v ((Fintype.equivFin _).injective (congrArg Prod.snd h)))
    exact Prod.ext (e.injective (Prod.ext ((Prod.mk.inj h₂).1) h₁)) ((Prod.mk.inj h₂).2)

omit [Fintype K] in
theorem slots_coord {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {q : Option (Fin 2)} (e : Fin a ≃ RowList K q) (z : gaussianGraphSamples G D 2)
    (i : Fin a) (b : B) :
    star (coordinate (i,b) (siteDraw v (rowSlots hL e) z)) = pointArray L q z (e i) b := by
  exact siteDraw_coord v (rowSlots hL e) z (i,b)

def rawRows (x : Sample (Fin a × B)) (i : Fin a) (b : B) :=
  star (coordinate (i,b) x)

theorem slots_energy {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {q : Option (Fin 2)} (e : Fin a ≃ RowList K q) (z : gaussianGraphSamples G D 2)
    (ψ : Input B J) :
    energy (pointArray L q z) ψ = energy (rawRows (siteDraw v (rowSlots hL e) z)) ψ := by
  rw [energy_eq, energy_eq, ← e.sum_comp]
  simp only [rawRows, slots_coord]

def pointMoment (a : ℕ) (r : ℝ) (ψ : Input B J) :=
  ∫⁻ x, readoutInverseEnergy r (energy (rawRows x) ψ / (a : ℝ)) ∂law (Fin a × B)

theorem point_measurable (a : ℕ) (r : ℝ) (ψ : Input B J) :
    Measurable (fun x : Sample (Fin a × B) ↦
      readoutInverseEnergy r (energy (rawRows x) ψ / (a : ℝ))) := by
  apply (measurable_readoutInverseEnergy r).comp
  simp only [energy_eq, rawRows, coordinate_apply]
  fun_prop

theorem point_moment {L : K → B → Rim G {v} → Fin D} (hL : Distinct L)
    {n : ℕ} (hc : Fintype.card K = D ^ n)
    (h : V → Option (Fin 2)) (U : Finset V) (hv : v ∈ U) (r : ℝ) (ψ : Input B J) :
    moment (gaussianGraphLaw G D 2) (net {v} L (scaleAt D n) (effectWeight 0 h) U) r ψ =
      pointMoment (rowCount (h v) * D ^ n) r ψ := by
  let e := numberRows (h v) hc
  have hp := siteDraw_preserving v (rowSlots hL e)
  refine Eq.trans ?_ (hp.lintegral_comp (point_measurable _ r ψ))
  refine lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) ?_
  rw [normalized_point L n h U hv, slots_energy hL e, Nat.cast_mul, Nat.cast_pow]

end PEPSProofs.ReadoutBorn.SevenBoundary
