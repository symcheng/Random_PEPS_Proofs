import PEPSProofs.CheckerboardSevenBondTorus

/-! The local prices increase with degree on the nonroot range 1 through 4.
The lift can therefore be removed from the fourth-moment bound. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem peeled_degree_pos {V : Type*} [LinearOrder V] {J : SimpleGraph V}
    [DecidableRel J.Adj] {r : V} {S : Finset V} {k : ℕ} (ho : RootedPeeling J r S k) :
    ∀ x ∈ S.erase r, 1 ≤ supportDegree J S x := by
  induction ho with
  | root => simp
  | @append T k v _ _ hp _ ih =>
    intro x hx
    obtain ⟨hn, hx⟩ := Finset.mem_erase.mp hx
    refine le_trans ?_ (degree_mono J (insert v T) (Finset.subset_insert v T) x)
    rcases Finset.mem_insert.mp hx with rfl | ht
    · exact hp
    exact ih x (Finset.mem_erase.mpr ⟨hn, ht⟩)

theorem spinDual_mono (c : Bool) {e d : ℕ} (he : 1 ≤ e) (hed : e ≤ d) (hd : d ≤ 4) :
    spinDual c e ≤ spinDual c d := by
  have checked : ∀ b, ∀ i j : Fin 5, 1 ≤ i.val → i.val ≤ j.val →
      spinDual b i.val ≤ spinDual b j.val := by decide
  exact checked c ⟨e, by omega⟩ ⟨d, by omega⟩ he hed

theorem liftRate_mono (c : Bool) {e d : ℕ} (he : 1 ≤ e) (hed : e ≤ d) (hd : d ≤ 4) :
    liftRate c e ≤ liftRate c d := by
  have hu : (spinDual c e : ℝ) ≤ spinDual c d := by exact_mod_cast spinDual_mono c he hed hd
  unfold liftRate
  refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  linarith only [hu]

theorem seam_price {l m b n k : ℕ} (hl : 0 < l)
    (hk : 2 * m + b = 2 * k + 4) (hm : m * l ≤ 2 * n) :
    oneRate ^ k * seamMax ^ m ≤ oneRate ^ (b / 2) * (oneRate * seamMax) ^ (2 * n / l) := by
  have h₁ : 1 ≤ oneRate := Real.one_le_exp_iff.mpr (by norm_num)
  have h₂ : 1 ≤ oneRate * seamMax := one_le_mul_of_one_le_of_one_le h₁ seamMax_ge
  calc
    _ ≤ oneRate ^ (b / 2 + m) * seamMax ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega))
        (pow_nonneg (zero_le_one.trans seamMax_ge) _)
    _ = oneRate ^ (b / 2) * (oneRate * seamMax) ^ m := by rw [pow_add, mul_assoc, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₂ ((Nat.le_div_iff_mul_le hl).mpr hm))
      (pow_nonneg (zero_le_one.trans h₁) _)

def torusPrice (S : Finset TV) (r : TV) (c : TV → Bool) : ℝ :=
  16 * (37577 * (∏ x ∈ S.erase r, liftRate (c x) (supportDegree Γ S x)) *
    (oneRate ^ (supportBoundaryCount Γ S / 2) * (oneRate * seamMax) ^ (2 * S.card / L)))

theorem openedPrice_le (S : Finset TV) (r : TV) (c : TV → Bool)
    {J : SimpleGraph TV} [DecidableRel J.Adj] (hj : J ≤ Γ) {k : ℕ}
    (ho : RootedPeeling J r S k)
    (hk : 2 * (wickLostInteriorEdges Γ J S).card + supportBoundaryCount Γ S = 2 * k + 4)
    (hm : (wickLostInteriorEdges Γ J S).card * L ≤ 2 * S.card) :
    openedPrice J S r c k ≤ torusPrice S r c := by
  have hp : (∏ x ∈ S.erase r, liftRate (c x) (supportDegree J S x)) ≤
      ∏ x ∈ S.erase r, liftRate (c x) (supportDegree Γ S x) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by unfold liftRate; positivity) (fun x hx ↦ ?_)
    exact liftRate_mono (c x) (peeled_degree_pos ho x hx)
      (Finset.card_le_card (fun _ hy ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy).1, hj (Finset.mem_filter.mp hy).2⟩)) (opened_degree S Γ le_rfl x)
  have hn : 0 ≤ seamMax := zero_le_one.trans seamMax_ge
  have h₁ : 0 ≤ oneRate := (Real.exp_pos _).le
  rw [openedPrice, torusPrice, mul_assoc (37577 * _) (oneRate ^ k)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
    (seam_price (NeZero.pos L) hk hm) (by positivity) ?_) (by norm_num)
  exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ by unfold liftRate; positivity)

/-- The marked fourth moment on the original Gaussian torus. Only the
finite spin checks remain as numerical hypotheses for this estimate. -/
theorem fourth_torus_le (H : SpinChecks) (he : 2 ∣ L) (phase : ZMod 2)
    (h : TV → Option (Fin 2)) (hw : ∀ x, whiteSite he phase x = true → h x = none)
    (B S : Finset TV) (r : TV) (hr : r ∈ S) (hs : ((Γ).induce (S : Set TV)).Connected) :
    fourth 7 h B S r ≤ ENNReal.ofReal (torusPrice S r (whiteSite he phase)) := by
  obtain ⟨J, dec, k, hj, ho, hk, hm, hb⟩ := fourth_torus_opening H he phase h hw B S r hr hs
  let _ : DecidableRel J.Adj := dec
  exact hb.trans (ENNReal.ofReal_le_ofReal (openedPrice_le S r _ hj ho hk hm))

theorem supportCost_of_spinChecks (H : SpinChecks) (he : 2 ∣ L) (phase : ZMod 2)
    (h : TV → Option (Fin 2)) (hw : ∀ x, whiteSite he phase x = true → h x = none)
    (B S : Finset TV) (r : TV) (hr : r ∈ S) (hs : ((Γ).induce (S : Set TV)).Connected)
    {A Z K : ℝ≥0∞}
    (ha : ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
      0 h B (B ∩ exterior S) (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := Γ) (D := 7) (checkerboardSevenFaceHalo S)
      0 (fun _ ↦ none) Finset.univ (exterior S) (8 / 3) Z)
    (hk : holderBound (ENNReal.ofReal (torusPrice S r (whiteSite he phase))) A Z ≤ K) :
    supportCost 7 h B S r K := by
  exact ⟨_, A, Z, fourth_torus_le H he phase h hw B S r hr hs, ha, hz, hk⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
