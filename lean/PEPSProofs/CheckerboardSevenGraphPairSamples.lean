import PEPSProofs.CheckerboardSevenGraphPairArrays
import PEPSProofs.CheckerboardSevenPointDegree

/-! The white rows use ordinary coordinates, with a factor seven for the shared internal edge. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {x y : V} {R S T : Finset V}
  {B J K M : Type*} [Fintype B] [Fintype J] [Fintype K] [Fintype M]

def whiteSlots {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    (q : Option (Fin 2)) {j : ℕ} (hc : Fintype.card K = 7 ^ j) :
    Fin (rowCount q * 7 ^ j) × Fin 7 ↪ Slots G 7 y :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin 7) Unit).symm).toEmbedding.trans
    (rowSlots hL (numberRows q hc))

def whiteSample {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    (q : Option (Fin 2)) {j : ℕ} (hc : Fintype.card K = 7 ^ j) (z : gaussianGraphSamples G 7 2) :=
  subDraw (whiteSlots hL q hc) (z y)

theorem white_preserving {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    (q : Option (Fin 2)) {j : ℕ} (hc : Fintype.card K = 7 ^ j) :
    MeasurePreserving (whiteSample hL q hc) (gaussianGraphLaw G 7 2)
      (law (Fin (rowCount q * 7 ^ j) × Fin 7)) := by
  exact (subDraw_preserving (whiteSlots hL q hc)).comp
    (measurePreserving_eval (gaussianGraphSiteLaw G 7 2) y)

theorem white_slots_energy {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    (q : Option (Fin 2)) {j : ℕ} (hc : Fintype.card K = 7 ^ j)
    (z : gaussianGraphSamples G 7 2) (φ : Input (Fin 7 × Unit) J) :
    energy (pointArray L q z) φ = energy (whiteRows (whiteSample hL q hc z)) φ := by
  rw [energy_eq, energy_eq, ← (numberRows q hc).sum_comp]
  simp only [whiteRows, whiteSample, subDraw_coord]
  rfl

theorem white_normal {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    {j : ℕ} (hc : Fintype.card K = 7 ^ j)
    (h : V → Option (Fin 2)) (U : Finset V) (hy : y ∈ U) (z : gaussianGraphSamples G 7 2)
    (φ : Input (Fin 7 × Unit) J) :
    energy (net {y} L (scaleAt 7 (j + 1)) (effectWeight 0 h) U z) φ =
      energy (whiteRows (whiteSample hL (h y) hc z)) φ /
        (((rowCount (h y) * 7 ^ j : ℕ) : ℝ) * 7) := by
  rw [normalized_point _ _ _ _ hy, white_slots_energy hL _ hc, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_succ, mul_assoc]

theorem black_normal {H : M → Fin 7 × B → Rim G {x} → Fin 7} (hH : Distinct H)
    {i : ℕ} (hm : Fintype.card M = 7 ^ i)
    (h : V → Option (Fin 2)) (U : Finset V) (hx : x ∈ U) (z : gaussianGraphSamples G 7 2)
    (φ : Input (Fin 7 × B) J) :
    energy (net {x} H (scaleAt 7 i) (effectWeight 0 h) U z) φ =
      energy (rawRows (siteDraw x (rowSlots hH (numberRows (h x) hm)) z)) φ /
        ((rowCount (h x) * 7 ^ i : ℕ) : ℝ) := by
  rw [normalized_point _ _ _ _ hx, slots_energy hH (numberRows (h x) hm),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem pair_normal {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    {j : ℕ} (hc : Fintype.card K = 7 ^ j)
    {H : M → Fin 7 × B → Rim G {x} → Fin 7} (hH : Distinct H)
    {i : ℕ} (hm : Fintype.card M = 7 ^ i)
    (h : V → Option (Fin 2)) (U : Finset V) (hy : y ∈ U) (hx : x ∈ U)
    (z t : gaussianGraphSamples G 7 2) (ψ : Input B J) :
    pairEnergy (net {y} L (scaleAt 7 (j + 1)) (effectWeight 0 h) U z)
      (net {x} H (scaleAt 7 i) (effectWeight 0 h) U t) ψ =
      arrayEnergy ψ (whiteSample hL (h y) hc z) (siteDraw x (rowSlots hH (numberRows (h x) hm)) t) := by
  rw [arrayEnergy, mul_assoc]
  exact pair_replace _ _ _ _ _ _ _ (white_normal hL hc h U hy z) (black_normal hH hm h U hx t)

theorem pull_twice {X Y P Q : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace P] [MeasurableSpace Q] {μ : Measure X} {ν : Measure Y}
    {α : Measure P} {β : Measure Q} [SFinite β]
    {f : X → P} {g : Y → Q} (hf : MeasurePreserving f μ α) (hg : MeasurePreserving g ν β)
    {F : P × Q → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ∫⁻ t, F (f z,g t) ∂ν ∂μ) = ∫⁻ w, ∫⁻ x, F (w,x) ∂β ∂α := by
  refine Eq.trans ?_ (hf.lintegral_comp (hF.lintegral_prod_right' (ν := β)))
  exact lintegral_congr fun z ↦ hg.lintegral_comp (hF.comp (measurable_prodMk_left (x := f z)))

theorem array_joint (a b : ℕ) (r : ℝ) (ψ : Input B J) :
    Measurable (fun t : Sample (Fin b × Fin 7) × Sample (Fin a × (Fin 7 × B)) ↦
      readoutInverseEnergy r (arrayEnergy ψ t.1 t.2)) := by
  apply (measurable_readoutInverseEnergy r).comp
  simp only [arrayEnergy, pairEnergy, energy_eq, rawRows, attach, emission, whiteRows,
    PiLp.toLp_apply, coordinate_apply]
  fun_prop

theorem pair_pull {L : K → Fin 7 × Unit → Rim G {y} → Fin 7} (hL : Distinct L)
    {j : ℕ} (hc : Fintype.card K = 7 ^ j)
    {H : M → Fin 7 × B → Rim G {x} → Fin 7} (hH : Distinct H)
    {i : ℕ} (hm : Fintype.card M = 7 ^ i)
    (h : V → Option (Fin 2)) (U : Finset V) (hy : y ∈ U) (hx : x ∈ U)
    (r : ℝ) (ψ : Input B J) :
    (∫⁻ z, ∫⁻ t, readoutInverseEnergy r
      (pairEnergy (net {y} L (scaleAt 7 (j + 1)) (effectWeight 0 h) U z)
      (net {x} H (scaleAt 7 i) (effectWeight 0 h) U t) ψ) ∂gaussianGraphLaw G 7 2 ∂gaussianGraphLaw G 7 2) =
      arrayMoment (rowCount (h x) * 7 ^ i) (rowCount (h y) * 7 ^ j) r ψ := by
  have hw := white_preserving hL (h y) hc
  have hb := siteDraw_preserving x (rowSlots hH (numberRows (h x) hm))
  simp_rw [pair_normal hL hc hH hm h U hy hx]
  exact pull_twice hw hb (array_joint _ _ r ψ)

end PEPSProofs.ReadoutBorn.SevenBoundary
