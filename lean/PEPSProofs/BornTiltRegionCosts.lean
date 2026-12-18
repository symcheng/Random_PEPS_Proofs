import PEPSProofs.BornTiltRegionBound
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Order.CompleteBooleanAlgebra

/-! The five Hölder choices used in the Born-tilted deletion bound.
The first site skips the target quotient and has no closed leg. Later
sites use one closed leg and distinguish traced from selected rows. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace PEPSProofs.ReadoutBorn

noncomputable section

/-- A two-factor Hölder choice for a positive moment and a negative moment. -/
structure BornDeletionGammaPair (n : ℕ) (l : ℝ) where
  beta : ℝ
  gamma : ℝ
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  conjugate : beta⁻¹ + gamma⁻¹ = 1
  positivePower : 1 ≤ l * beta
  negativePower : l * gamma < n

/-- Three Hölder powers for the target quotient and the two tilt factors. -/
structure BornDeletionGammaTriple (m n : ℕ) (q l : ℝ) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  conjugate : alpha⁻¹ + beta⁻¹ + gamma⁻¹ = 1
  positivePower : 1 ≤ l * beta
  targetPower : q * alpha < m
  negativePower : l * gamma < n

/-- The coefficient for an unselected site outside the target mask. -/
def BornDeletionGammaPair.cost {n : ℕ} {l : ℝ}
    (P : BornDeletionGammaPair n l) : ℝ≥0∞ :=
  bornGammaMeanMoment n (l * P.beta) ^ P.beta⁻¹ *
    bornGammaMeanMoment n (-(l * P.gamma)) ^ P.gamma⁻¹

/-- The joint coefficient at a target site. The middle Gamma shape is its
physical row count under the previous history. -/
def BornDeletionGammaTriple.cost {m n : ℕ} {q l : ℝ}
    (T : BornDeletionGammaTriple m n q l) (k : ℕ) : ℝ≥0∞ :=
  bornGammaMeanMoment m (-(q * T.alpha)) ^ T.alpha⁻¹ *
    bornGammaMeanMoment k (l * T.beta) ^ T.beta⁻¹ *
    bornGammaMeanMoment n (-(l * T.gamma)) ^ T.gamma⁻¹

/-- Exponents for the root, skipped vertices, ordinary target vertices,
and the two kinds of selected target vertices in a single deletion order. -/
structure BornDeletionGammaChoices (p D : ℕ) (q l : ℝ) where
  root : BornDeletionGammaPair p l
  skipped : BornDeletionGammaPair (p * D) l
  ordinary : BornDeletionGammaTriple (p * D) (p * D) q l
  current : BornDeletionGammaTriple D (p * D) q l
  previous : BornDeletionGammaTriple D (p * D) q l

/-- At the skipped root, choose the negative exponent strictly between
one and the Gamma moment cutoff. -/
def BornDeletionGammaPair.of_one_le_lt {n : ℕ} {l : ℝ}
    (hone : 1 ≤ l) (hn : l < n) : BornDeletionGammaPair n l := by
  have hl : 0 < l := zero_lt_one.trans_le hone
  have hn' : 1 < (n : ℝ) / l := (lt_div_iff₀ hl).2 (by simpa using hn)
  let g : ℝ := (1 + (n : ℝ) / l) / 2
  have hg : 1 < g := by dsimp [g]; linarith
  have hg' : g < (n : ℝ) / l := by dsimp [g]; linarith
  have hgm : 0 < g - 1 := sub_pos.mpr hg
  let b : ℝ := g / (g - 1)
  have hb : 1 ≤ b := (le_div_iff₀ hgm).2 (by linarith)
  have hg₀ : 0 < g := zero_lt_one.trans hg
  refine ⟨b, g, zero_lt_one.trans_le hb, hg₀, ?_, ?_, ?_⟩
  · dsimp only [b]
    rw [inv_div]
    field_simp [hg₀.ne']
    ring
  · calc
      1 ≤ l := hone
      _ = l * 1 := (mul_one l).symm
      _ ≤ l * b := mul_le_mul_of_nonneg_left hb hl.le
  · simpa only [mul_comm l g] using (lt_div_iff₀ hl).1 hg'

/-- A uniform cost for any selected target, whether it is already in the
history or only in the target mask. -/
def BornDeletionGammaChoices.selectedCost {p D : ℕ} {q l : ℝ}
    (C : BornDeletionGammaChoices p D q l) : ℝ≥0∞ :=
  max (C.current.cost (p * D)) (C.previous.cost D)

/-- The optimal value of the two-factor Gamma estimate. -/
def BornDeletionGammaPair.optimum (n : ℕ) (l : ℝ) : ℝ≥0∞ :=
  ⨅ P : BornDeletionGammaPair n l, P.cost

/-- The optimal value of the three-factor Gamma estimate. -/
def BornDeletionGammaTriple.optimum (m k n : ℕ) (q l : ℝ) : ℝ≥0∞ :=
  ⨅ T : BornDeletionGammaTriple m n q l, T.cost k

/-- The unit-mean Gamma moment is at least one when the power is convex.
The recurrence gives the secant slope on the unit interval, and
log-convexity bounds the two exterior secant slopes. -/
theorem one_le_bornGammaMeanMoment (n : ℕ) (hn : 0 < n) {s : ℝ}
    (hconvex : s ≤ 0 ∨ 1 ≤ s) (hshape : 0 < (n : ℝ) + s) :
    1 ≤ bornGammaMeanMoment n s := by
  let x : ℝ := n
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  let f := Real.log ∘ Real.Gamma
  have hunit : f (x + 1) - f x = Real.log x := by
    simp only [f, Function.comp_apply]
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
    ring
  have hlog : f x + s * Real.log x ≤ f (x + s) := by
    rcases hconvex with h | h
    · rcases h.eq_or_lt with rfl | h
      · simp
      · have hadj := Real.convexOn_log_Gamma.slope_mono_adjacent
          (show x + s ∈ Set.Ioi 0 from hshape) (show x + 1 ∈ Set.Ioi 0 by exact add_pos hx zero_lt_one)
          (show x + s < x by linarith) (show x < x + 1 by linarith)
        change (f x - f (x + s)) / (x - (x + s)) ≤ (f (x + 1) - f x) / (x + 1 - x) at hadj
        rw [hunit, show x + 1 - x = 1 by ring, div_one] at hadj
        have hsecant := (div_le_iff₀ (show 0 < x - (x + s) by linarith)).mp hadj
        nlinarith only [hsecant]
    · rcases h.eq_or_lt with rfl | h
      · linarith [hunit]
      · have hadj := Real.convexOn_log_Gamma.slope_mono_adjacent
          (show x ∈ Set.Ioi 0 from hx) (show x + s ∈ Set.Ioi 0 from hshape)
          (show x < x + 1 by linarith) (show x + 1 < x + s by linarith)
        change (f (x + 1) - f x) / (x + 1 - x) ≤
          (f (x + s) - f (x + 1)) / (x + s - (x + 1)) at hadj
        rw [hunit, show x + 1 - x = 1 by ring, div_one] at hadj
        have hsecant := (le_div_iff₀ (show 0 < x + s - (x + 1) by linarith)).mp hadj
        nlinarith only [hunit, hsecant]
  have hg := Real.Gamma_pos_of_pos hx
  have hpow := Real.rpow_pos_of_pos hx s
  have hden : 0 < x ^ s * Real.Gamma x := mul_pos hpow hg
  apply ENNReal.one_le_ofReal.mpr
  change 1 ≤ Real.Gamma (x + s) / (x ^ s * Real.Gamma x)
  apply (le_div_iff₀ hden).2
  rw [one_mul]
  apply (Real.strictMonoOn_log.le_iff_le hden (Real.Gamma_pos_of_pos hshape)).mp
  rw [Real.log_mul hpow.ne' hg.ne', Real.log_rpow hx, add_comm]
  exact hlog

private theorem one_le_bornGammaMeanMoment_rpow {n : ℕ} {s t : ℝ}
    (hn : 0 < n) (hs : s ≤ 0 ∨ 1 ≤ s) (hshape : 0 < (n : ℝ) + s) (ht : 0 ≤ t) :
    1 ≤ bornGammaMeanMoment n s ^ t := by
  simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow (one_le_bornGammaMeanMoment n hn hs hshape) ht

private theorem BornDeletionGammaPair.one_le_cost {n : ℕ} {l : ℝ}
    (P : BornDeletionGammaPair n l) (hn : 0 < n) (hl : 0 ≤ l) : 1 ≤ P.cost := by
  have hb := one_le_bornGammaMeanMoment_rpow hn (Or.inr P.positivePower)
    (by linarith [P.positivePower]) (inv_nonneg.mpr P.beta_pos.le)
  have hg := one_le_bornGammaMeanMoment_rpow hn (Or.inl (neg_nonpos.mpr (mul_nonneg hl P.gamma_pos.le)))
    (by linarith [P.negativePower]) (inv_nonneg.mpr P.gamma_pos.le)
  simpa only [one_mul, BornDeletionGammaPair.cost] using mul_le_mul' hb hg

private theorem BornDeletionGammaTriple.one_le_cost {m n k : ℕ} {q l : ℝ}
    (T : BornDeletionGammaTriple m n q l) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (hq : 0 ≤ q) (hl : 0 ≤ l) : 1 ≤ T.cost k := by
  have ha := one_le_bornGammaMeanMoment_rpow hm (Or.inl (neg_nonpos.mpr (mul_nonneg hq T.alpha_pos.le)))
    (by linarith [T.targetPower]) (inv_nonneg.mpr T.alpha_pos.le)
  have hb := one_le_bornGammaMeanMoment_rpow hk (Or.inr T.positivePower)
    (by linarith [T.positivePower]) (inv_nonneg.mpr T.beta_pos.le)
  have hg := one_le_bornGammaMeanMoment_rpow hn (Or.inl (neg_nonpos.mpr (mul_nonneg hl T.gamma_pos.le)))
    (by linarith [T.negativePower]) (inv_nonneg.mpr T.gamma_pos.le)
  simpa only [one_mul, BornDeletionGammaTriple.cost] using mul_le_mul' (mul_le_mul' ha hb) hg

/-- The optimized skipped-site coefficient is at least one. -/
theorem BornDeletionGammaPair.one_le_optimum {n : ℕ} {l : ℝ}
    (hn : 0 < n) (hl : 0 ≤ l) : 1 ≤ BornDeletionGammaPair.optimum n l :=
  le_iInf fun P ↦ P.one_le_cost hn hl

/-- The optimized target coefficient is at least one for either physical
row count. -/
theorem BornDeletionGammaTriple.one_le_optimum {m k n : ℕ} {q l : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    1 ≤ BornDeletionGammaTriple.optimum m k n q l :=
  le_iInf fun T ↦ T.one_le_cost hm hk hn hq hl

private theorem exists_cost_lt_of_iInf_lt {ι : Type*} (f : ι → ℝ≥0∞)
    {B : ℝ≥0∞} (hB : (⨅ i, f i) < B) : ∃ i, f i < B := by
  by_contra! h
  exact (not_lt_of_ge (le_iInf h)) hB

/-- Any strict upper bounds on the Gamma optima are witnessed by actual
Hölder exponents, including both kinds of selected target. -/
theorem exists_bornDeletionGammaChoices {p D : ℕ} {q l : ℝ}
    {br bs bo bc : ℝ≥0∞}
    (hr : BornDeletionGammaPair.optimum p l < br)
    (hs : BornDeletionGammaPair.optimum (p * D) l < bs)
    (ho : BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l < bo)
    (hc : max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
      (BornDeletionGammaTriple.optimum D D (p * D) q l) < bc) :
    ∃ C : BornDeletionGammaChoices p D q l,
      C.root.cost < br ∧ C.skipped.cost < bs ∧ C.ordinary.cost (p * D) < bo ∧ C.selectedCost < bc := by
  obtain ⟨R, hR⟩ := exists_cost_lt_of_iInf_lt (fun P : BornDeletionGammaPair p l ↦ P.cost) hr
  obtain ⟨S, hS⟩ := exists_cost_lt_of_iInf_lt (fun P : BornDeletionGammaPair (p * D) l ↦ P.cost) hs
  obtain ⟨O, hO⟩ := exists_cost_lt_of_iInf_lt
    (fun T : BornDeletionGammaTriple (p * D) (p * D) q l ↦ T.cost (p * D)) ho
  obtain ⟨C, hC⟩ := exists_cost_lt_of_iInf_lt
    (fun T : BornDeletionGammaTriple D (p * D) q l ↦ T.cost (p * D)) ((le_max_left _ _).trans_lt hc)
  obtain ⟨P, hP⟩ := exists_cost_lt_of_iInf_lt
    (fun T : BornDeletionGammaTriple D (p * D) q l ↦ T.cost D) ((le_max_right _ _).trans_lt hc)
  exact ⟨⟨R, S, O, C, P⟩, hR, hS, hO, max_lt hC hP⟩

private theorem BornDeletionGammaPair.cost_lt_top {n : ℕ} {l : ℝ}
    (P : BornDeletionGammaPair n l) : P.cost < ⊤ :=
  ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr P.beta_pos.le) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr P.gamma_pos.le) ENNReal.ofReal_ne_top)

/-- The skipped root has a finite Gamma coefficient as soon as its
negative power is below the open-cavity shape. -/
theorem BornDeletionGammaPair.optimum_lt_top_of_one_le_lt {n : ℕ} {l : ℝ}
    (hone : 1 ≤ l) (hn : l < n) : BornDeletionGammaPair.optimum n l < ⊤ := by
  let P := BornDeletionGammaPair.of_one_le_lt hone hn
  exact (iInf_le (fun T : BornDeletionGammaPair n l ↦ T.cost) P).trans_lt P.cost_lt_top

private theorem BornDeletionGammaTriple.cost_lt_top {m n : ℕ} {q l : ℝ}
    (T : BornDeletionGammaTriple m n q l) (k : ℕ) : T.cost k < ⊤ :=
  ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr T.alpha_pos.le) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr T.beta_pos.le) ENNReal.ofReal_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr T.gamma_pos.le) ENNReal.ofReal_ne_top)

private theorem le_mul_iInf_pow_mul {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞)
    (n : ℕ) {L A B : ℝ≥0∞} (hA : A < ⊤) (hB : B < ⊤)
    (h : ∀ i, L ≤ A * (f i) ^ n * B) : L ≤ A * (⨅ i, f i) ^ n * B := by
  have hp : (⨅ i, f i) ^ n = ⨅ i, (f i) ^ n := by
    rcases n with _ | n
    · simp
    · have hpow := (ENNReal.orderIsoRpow ((n + 1 : ℕ) : ℝ) (by positivity)).map_iInf f
      change (⨅ i, f i) ^ ((n + 1 : ℕ) : ℝ) = ⨅ i, (f i) ^ ((n + 1 : ℕ) : ℝ) at hpow
      simpa only [ENNReal.rpow_natCast] using hpow
  rw [hp, ENNReal.mul_iInf (fun hTop _ ↦ (hA.ne hTop).elim),
    ENNReal.iInf_mul (fun hTop _ ↦ (hB.ne hTop).elim)]
  exact le_iInf h

private theorem max_iInf_iInf_eq {ι κ : Type*} (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞) :
    (⨅ i : ι × κ, max (f i.1) (g i.2)) = max (⨅ i, f i) (⨅ i, g i) := by
  rw [show max (⨅ i, f i) (⨅ i, g i) = (⨅ i, f i) ⊔ (⨅ i, g i) from rfl]
  exact (iInf_sup_iInf (f := f) (g := g)).symm

private theorem le_optimized_gamma_product {D p : ℕ} {q l : ℝ} {L : ℝ≥0∞}
    (m n k : ℕ)
    (hr : BornDeletionGammaPair.optimum p l < ⊤)
    (hs : BornDeletionGammaPair.optimum (p * D) l < ⊤)
    (ho : BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l < ⊤)
    (hc : max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
      (BornDeletionGammaTriple.optimum D D (p * D) q l) < ⊤)
    (h : ∀ C : BornDeletionGammaChoices p D q l,
      L ≤ C.root.cost * (C.ordinary.cost (p * D)) ^ m * C.selectedCost ^ n * C.skipped.cost ^ k) :
    L ≤ BornDeletionGammaPair.optimum p l *
      (BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l) ^ m *
      (max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
        (BornDeletionGammaTriple.optimum D D (p * D) q l)) ^ n *
      (BornDeletionGammaPair.optimum (p * D) l) ^ k := by
  obtain ⟨C₀, _⟩ := exists_bornDeletionGammaChoices hr hs ho hc
  let R := BornDeletionGammaPair p l
  let S := BornDeletionGammaPair (p * D) l
  let O := BornDeletionGammaTriple (p * D) (p * D) q l
  let T := BornDeletionGammaTriple D (p * D) q l
  let _ : Nonempty R := ⟨C₀.root⟩
  let _ : Nonempty S := ⟨C₀.skipped⟩
  let _ : Nonempty O := ⟨C₀.ordinary⟩
  let _ : Nonempty T := ⟨C₀.current⟩
  let r₀ := BornDeletionGammaPair.optimum p l
  let o₀ := BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l
  let t₀ := max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
    (BornDeletionGammaTriple.optimum D D (p * D) q l)
  let t (v : T × T) := max (v.1.cost (p * D)) (v.2.cost D)
  have ht (v : T × T) : t v < ⊤ := max_lt (v.1.cost_lt_top (p * D)) (v.2.cost_lt_top D)
  have hr₀ (s : S) (o : O) (v : T × T) :
      L ≤ r₀ * (o.cost (p * D)) ^ m * t v ^ n * s.cost ^ k := by
    have hB : (o.cost (p * D)) ^ m * (t v ^ n * s.cost ^ k) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (o.cost_lt_top (p * D)))
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ht v)) (ENNReal.pow_lt_top s.cost_lt_top))
    have hb := le_mul_iInf_pow_mul (fun r : R ↦ r.cost) 1
      (L := L) (A := 1) (B := (o.cost (p * D)) ^ m * (t v ^ n * s.cost ^ k)) ENNReal.one_lt_top hB
      (fun r ↦ by
        simpa only [one_mul, pow_one, ← mul_assoc, t, BornDeletionGammaChoices.selectedCost] using
          h ⟨r, s, o, v.1, v.2⟩)
    simpa only [r₀, BornDeletionGammaPair.optimum, one_mul, pow_one, ← mul_assoc] using hb
  have ho₀ (s : S) (v : T × T) : L ≤ r₀ * o₀ ^ m * t v ^ n * s.cost ^ k := by
    have hb := le_mul_iInf_pow_mul (fun o : O ↦ o.cost (p * D)) m
      (A := r₀) (B := t v ^ n * s.cost ^ k) hr
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ht v)) (ENNReal.pow_lt_top s.cost_lt_top))
      (fun o ↦ by simpa only [mul_assoc] using hr₀ s o v)
    simpa only [o₀, BornDeletionGammaTriple.optimum, ← mul_assoc] using hb
  have ht₀ (s : S) : L ≤ r₀ * o₀ ^ m * t₀ ^ n * s.cost ^ k := by
    have hb := le_mul_iInf_pow_mul t n (A := r₀ * o₀ ^ m) (B := s.cost ^ k)
      (ENNReal.mul_lt_top hr (ENNReal.pow_lt_top ho)) (ENNReal.pow_lt_top s.cost_lt_top) (ho₀ s)
    have he : (⨅ v, t v) = t₀ :=
      max_iInf_iInf_eq (fun v : T ↦ v.cost (p * D)) (fun v : T ↦ v.cost D)
    rwa [he] at hb
  simpa only [r₀, o₀, t₀, BornDeletionGammaPair.optimum, mul_one] using le_mul_iInf_pow_mul
    (fun s : S ↦ s.cost) k (A := r₀ * o₀ ^ m * t₀ ^ n) (B := 1)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hr (ENNReal.pow_lt_top ho)) (ENNReal.pow_lt_top hc))
    ENNReal.one_lt_top (fun s ↦ by simpa only [mul_one] using ht₀ s)

variable {V : Type*} [DecidableEq V] {p D : ℕ} {q l : ℝ}

private def BornDeletionGammaChoices.siteCost (C : BornDeletionGammaChoices p D q l)
    (root : V) (X K : Finset V) (u : V) : ℝ≥0∞ :=
  if u = root then C.root.cost else
    if u ∈ X then
      if u ∈ K then C.selectedCost else C.ordinary.cost (p * D)
    else C.skipped.cost

private theorem BornDeletionGammaChoices.prod_siteCost (C : BornDeletionGammaChoices p D q l)
    (W X K : Finset V) (root : V) (hroot : root ∈ W) (hskip : root ∉ X) (hK : K ⊆ X) :
    (∏ u ∈ W, C.siteCost root X K u) =
      C.root.cost * (C.ordinary.cost (p * D)) ^ ((W ∩ X) \ K).card *
        C.selectedCost ^ (W ∩ K).card * C.skipped.cost ^ ((W \ X).erase root).card := by
  classical
  let f (u : V) : ℝ≥0∞ := if u = root then C.root.cost else 1
  let g (u : V) : ℝ≥0∞ := if u ∈ X ∧ u ∉ K then C.ordinary.cost (p * D) else 1
  let h (u : V) : ℝ≥0∞ := if u ∈ K then C.selectedCost else 1
  let j (u : V) : ℝ≥0∞ := if u ≠ root ∧ u ∉ X then C.skipped.cost else 1
  have hsplit (u : V) : C.siteCost root X K u = f u * g u * h u * j u := by
    by_cases hur : u = root
    · subst u
      have hrK : root ∉ K := fun hk ↦ hskip (hK hk)
      simp [siteCost, f, g, h, j, hskip, hrK]
    · by_cases huX : u ∈ X
      · by_cases huK : u ∈ K <;> simp [siteCost, f, g, h, j, hur, huX, huK]
      · have huK : u ∉ K := fun hk ↦ huX (hK hk)
        simp [siteCost, f, g, h, j, hur, huX, huK]
  have hf : W.filter (fun u ↦ u = root) = {root} := by
    ext u
    by_cases hu : u = root <;> simp [hu, hroot]
  have hg : W.filter (fun u ↦ u ∈ X ∧ u ∉ K) = (W ∩ X) \ K := by
    ext u
    simp [and_assoc]
  have hh : W.filter (fun u ↦ u ∈ K) = W ∩ K := by
    ext u
    simp
  have hj : W.filter (fun u ↦ u ≠ root ∧ u ∉ X) = (W \ X).erase root := by
    ext u
    simp [and_left_comm]
  have hfp : (∏ u ∈ W, f u) = C.root.cost := by
    dsimp only [f]
    rw [← Finset.prod_filter, hf, Finset.prod_singleton]
  have hgp : (∏ u ∈ W, g u) = (C.ordinary.cost (p * D)) ^ ((W ∩ X) \ K).card := by
    dsimp only [g]
    rw [← Finset.prod_filter, hg, Finset.prod_const]
  have hhp : (∏ u ∈ W, h u) = C.selectedCost ^ (W ∩ K).card := by
    dsimp only [h]
    rw [← Finset.prod_filter, hh, Finset.prod_const]
  have hjp : (∏ u ∈ W, j u) = C.skipped.cost ^ ((W \ X).erase root).card := by
    dsimp only [j]
    rw [← Finset.prod_filter, hj, Finset.prod_const]
  simp_rw [hsplit, Finset.prod_mul_distrib, hfp, hgp, hhp, hjp]

end

end PEPSProofs.ReadoutBorn

namespace PEPSProofs.ReadoutBorn.BornDeletionOrder

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {root : W}
variable {D p : ℕ} {q l : ℝ} (O : BornDeletionOrder G W root)

include O in
/-- The actual breadth-first deletion product grouped by whether and how
each site is read. Its only open-cavity factor is at the skipped root. -/
theorem weightedDeletion_lintegral_le_grouped_gamma (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V)
    (hHK : H ⊆ K) (hKX : K ⊆ X) (hroot : root.val ∉ X)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (C : BornDeletionGammaChoices p D q l) :
    (∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ W) y) *
      bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z ∂gaussianGraphLaw G D p) ≤
      C.root.cost * (C.ordinary.cost (p * D)) ^ ((W ∩ X) \ K).card *
        C.selectedCost ^ (W ∩ K).card * C.skipped.cost ^ ((W \ X).erase root.val).card := by
  classical
  have hStep (i : Fin W.card) :
      let u := (O.enumerate i).val
      let d := D ^ (O.selectedLegs i).card
      ∃ α β γ : ℝ,
        0 < β ∧ 0 < γ ∧ 1 ≤ l * β ∧ l * γ < ((p * d : ℕ) : ℝ) ∧
        (u ∈ X → 0 < α ∧ α⁻¹ + β⁻¹ + γ⁻¹ = 1 ∧
          q * α < (bornClosedSiteShape d (bornSiteProfile K a u) : ℝ)) ∧
        (u ∉ X → β⁻¹ + γ⁻¹ = 1) ∧
        O.gammaCost (D := D) H K y a X q l (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ γ) i ≤
          C.siteCost root.val X K u := by
    intro u d
    have hLocalCost (α β γ : ℝ) :
        O.gammaCost (D := D) H K y a X q l (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ γ) i =
          if u ∈ X then
            bornTiltThreeFactorCost d (bornSiteProfile K a u) (bornSiteProfile H y u) q l α β γ
          else bornTiltTwoFactorCost d (bornSiteProfile H y u) l β γ := rfl
    by_cases hr : u = root.val
    · have huX : u ∉ X := fun h ↦ hroot (hr ▸ h)
      have hrH : root.val ∉ H := fun h ↦ hroot (hKX (hHK h))
      have hz : i.val = 0 := (O.enumerate_eq_root_iff i).mp (Subtype.ext hr)
      have hd : d = 1 := by simp [d, hz]
      refine ⟨0, C.root.beta, C.root.gamma, C.root.beta_pos, C.root.gamma_pos, C.root.positivePower,
        ?_, fun h ↦ (huX h).elim, fun _ ↦ C.root.conjugate, ?_⟩
      · simpa only [hd, mul_one] using C.root.negativePower
      · simpa only [hLocalCost, hr, ite_eq_right hroot, hd, bornSiteProfile, dite_eq_right hrH,
          bornTiltTwoFactorCost, bornClosedSiteShape, mul_one, BornDeletionGammaChoices.siteCost,
          ite_true, BornDeletionGammaPair.cost] using (le_rfl : C.root.cost ≤ C.root.cost)
    · have hz : i.val ≠ 0 := fun h ↦ hr (congrArg Subtype.val ((O.enumerate_eq_root_iff i).mpr h))
      have hd : d = D := by simp [d, hz]
      by_cases huX : u ∈ X
      · by_cases huK : u ∈ K
        · by_cases huH : u ∈ H
          · refine ⟨C.previous.alpha, C.previous.beta, C.previous.gamma, C.previous.beta_pos,
              C.previous.gamma_pos, C.previous.positivePower, ?_, fun _ ↦
                ⟨C.previous.alpha_pos, C.previous.conjugate, ?_⟩, fun h ↦ (h huX).elim, ?_⟩
            · simpa only [hd] using C.previous.negativePower
            · simpa only [hd, bornSiteProfile, dite_eq_left huK, bornClosedSiteShape] using
                C.previous.targetPower
            · simpa only [hLocalCost, ite_eq_left huX, hd, bornSiteProfile, dite_eq_left huK,
                dite_eq_left huH, bornClosedSiteShape, bornTiltThreeFactorCost, bornTiltTwoFactorCost,
                BornDeletionGammaChoices.siteCost, ite_eq_right hr, ite_eq_left huK, BornDeletionGammaTriple.cost,
                mul_assoc, BornDeletionGammaChoices.selectedCost] using
                le_max_right (C.current.cost (p * D)) (C.previous.cost D)
          · refine ⟨C.current.alpha, C.current.beta, C.current.gamma, C.current.beta_pos,
              C.current.gamma_pos, C.current.positivePower, ?_, fun _ ↦
                ⟨C.current.alpha_pos, C.current.conjugate, ?_⟩, fun h ↦ (h huX).elim, ?_⟩
            · simpa only [hd] using C.current.negativePower
            · simpa only [hd, bornSiteProfile, dite_eq_left huK, bornClosedSiteShape] using
                C.current.targetPower
            · simpa only [hLocalCost, ite_eq_left huX, hd, bornSiteProfile, dite_eq_left huK,
                dite_eq_right huH, bornClosedSiteShape, bornTiltThreeFactorCost, bornTiltTwoFactorCost,
                BornDeletionGammaChoices.siteCost, ite_eq_right hr, ite_eq_left huK, BornDeletionGammaTriple.cost,
                mul_assoc, BornDeletionGammaChoices.selectedCost] using
                le_max_left (C.current.cost (p * D)) (C.previous.cost D)
        · have huH : u ∉ H := fun h ↦ huK (hHK h)
          refine ⟨C.ordinary.alpha, C.ordinary.beta, C.ordinary.gamma, C.ordinary.beta_pos,
            C.ordinary.gamma_pos, C.ordinary.positivePower, ?_, fun _ ↦
              ⟨C.ordinary.alpha_pos, C.ordinary.conjugate, ?_⟩, fun h ↦ (h huX).elim, ?_⟩
          · simpa only [hd] using C.ordinary.negativePower
          · simpa only [hd, bornSiteProfile, dite_eq_right huK, bornClosedSiteShape] using
              C.ordinary.targetPower
          · simpa only [hLocalCost, ite_eq_left huX, hd, bornSiteProfile, dite_eq_right huK,
              dite_eq_right huH, bornClosedSiteShape, bornTiltThreeFactorCost, bornTiltTwoFactorCost,
              BornDeletionGammaChoices.siteCost, ite_eq_right hr, ite_eq_right huK, BornDeletionGammaTriple.cost,
              mul_assoc] using (le_rfl : C.ordinary.cost (p * D) ≤ C.ordinary.cost (p * D))
      · have huH : u ∉ H := fun h ↦ huX (hKX (hHK h))
        refine ⟨0, C.skipped.beta, C.skipped.gamma, C.skipped.beta_pos, C.skipped.gamma_pos,
          C.skipped.positivePower, ?_, fun h ↦ (huX h).elim, fun _ ↦ C.skipped.conjugate, ?_⟩
        · simpa only [hd] using C.skipped.negativePower
        · simpa only [hLocalCost, ite_eq_right huX, hd, bornSiteProfile, dite_eq_right huH,
            bornTiltTwoFactorCost, bornClosedSiteShape, BornDeletionGammaChoices.siteCost,
            ite_eq_right hr, BornDeletionGammaPair.cost] using (le_rfl : C.skipped.cost ≤ C.skipped.cost)
  choose α β γ hβ hγ hlβ hγshape hTarget hSkip hCost using hStep
  refine (O.weightedDeletion_lintegral_le_gamma hD hp H K y a X hq hl α β γ
    hβ hγ hlβ hγshape hTarget hSkip).trans ?_
  calc
    _ ≤ ∏ i, C.siteCost root.val X K (O.enumerate i).val := by
      apply Finset.prod_le_prod
      intro i _
      exact hCost i
    _ = ∏ u ∈ W, C.siteCost root.val X K u :=
      (O.enumerate.prod_comp (fun u ↦ C.siteCost root.val X K u.val)).trans (Finset.prod_coe_sort _ _)
    _ = _ := C.prod_siteCost W X K root.val root.property hroot hKX

include O in
/-- Optimize the four regional coefficients at fixed region. In
particular the bound has the manuscript's infima even when the Hölder
exponents do not attain them. -/
theorem weightedDeletion_lintegral_le_optimized_gamma (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X : Finset V)
    (hHK : H ⊆ K) (hKX : K ⊆ X) (hroot : root.val ∉ X)
    (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : BornDeletionGammaPair.optimum p l < ⊤)
    (hs : BornDeletionGammaPair.optimum (p * D) l < ⊤)
    (ho : BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l < ⊤)
    (hc : max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
      (BornDeletionGammaTriple.optimum D D (p * D) q l) < ⊤) :
    (∫⁻ z, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ W) y) *
      bornTiltDeletionWeight H K y a X Finset.univ (Finset.univ \ W) q l z ∂gaussianGraphLaw G D p) ≤
      BornDeletionGammaPair.optimum p l *
      (BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l) ^ ((W ∩ X) \ K).card *
      (max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
        (BornDeletionGammaTriple.optimum D D (p * D) q l)) ^ (W ∩ K).card *
      (BornDeletionGammaPair.optimum (p * D) l) ^ ((W \ X).erase root.val).card :=
  le_optimized_gamma_product _ _ _ hr hs ho hc
    (O.weightedDeletion_lintegral_le_grouped_gamma hD hp H K y a X hHK hKX hroot hq hl)

end

end PEPSProofs.ReadoutBorn.BornDeletionOrder
