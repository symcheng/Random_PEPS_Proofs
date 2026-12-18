import PEPSProofs.CheckerboardAdaptiveSampling

/-! Identify the probability of a stopped record with its joint projective
Born mass. All completions by dummy outcomes are summed away. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (transcript transcript_snoc stoppedRecord recordMass
  stoppedRecord_stops_or_at_limit stoppedRecord_depth_le_of_stop)

variable {m n p : ℕ}

theorem checkerboard_prefix_mass (K : ∀ t, (Fin t → Fin p) → Fin p → ℝ)
    (hK : ∀ t g, ∑ a, K t g a = 1) (h : Fin n → Fin p) (hn : n ≤ m) :
    (∑ g : Fin m → Fin p, if checkerboardHistoryPrefix g hn = h then transcript K m g else 0) =
      transcript K n h := by
  induction m, hn using Nat.le_induction with
  | base =>
    have he (g : Fin n → Fin p) : checkerboardHistoryPrefix g le_rfl = g := rfl
    simp [he]
  | succ m hm ih =>
    let e := (Equiv.prodComm (Fin m → Fin p) (Fin p)).trans
      (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin p))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← ih]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have he (a : Fin p) : checkerboardHistoryPrefix (e (g, a)) (Nat.le.step hm) =
        checkerboardHistoryPrefix g hm := by
      funext i
      change (Fin.snoc g a : Fin (m + 1) → Fin p) (i.castLE hm).castSucc = _
      rw [Fin.snoc_castSucc]
      rfl
    have hs (a : Fin p) : transcript K (m + 1) (e (g, a)) = transcript K m g * K m g a :=
      transcript_snoc K g a
    by_cases hg : checkerboardHistoryPrefix g hm = h <;>
      simp [he, hg, hs, ← Finset.mul_sum, hK]

def IsCheckerboardRecord (stop : ∀ t, (Fin t → Fin p) → Bool) (m : ℕ)
    (h : Fin n → Fin p) : Prop :=
  (n = m ∨ stop n h = true) ∧
    ∀ i : Fin n, stop i (checkerboardHistoryPrefix h (by omega)) = false

theorem checkerboard_stopped_valid (stop : ∀ t, (Fin t → Fin p) → Bool)
    (g : Fin m → Fin p) : IsCheckerboardRecord stop m (stoppedRecord stop g).2 := by
  refine ⟨(stoppedRecord_stops_or_at_limit stop g).imp_left (fun he ↦ congrArg Fin.val he), ?_⟩
  intro i
  apply Bool.eq_false_iff.mpr
  intro hs
  let j : Fin (m + 1) := ⟨i.val, lt_trans i.isLt (stoppedRecord stop g).1.isLt⟩
  exact (not_le_of_gt i.isLt) (stoppedRecord_depth_le_of_stop stop g j hs)

theorem checkerboard_stopped_iff (stop : ∀ t, (Fin t → Fin p) → Bool)
    (g : Fin m → Fin p) (t : Fin (m + 1)) (h : Fin t.val → Fin p) :
    stoppedRecord stop g = ⟨t, h⟩ ↔
      IsCheckerboardRecord stop m h ∧ checkerboardHistoryPrefix g (by omega) = h := by
  let j := (stoppedRecord stop g).1
  have he : stoppedRecord stop g = ⟨j, checkerboardHistoryPrefix g (by omega)⟩ := rfl
  constructor
  · intro hh
    have hv := checkerboard_stopped_valid stop g
    rw [hh] at hv
    have hj : j = t := congrArg Sigma.fst hh
    subst t
    rw [he] at hh
    exact ⟨hv, eq_of_heq (Sigma.mk.inj hh).2⟩
  rintro ⟨⟨hend, hall⟩, rfl⟩
  have hle : j ≤ t := by
    rcases hend with ht | hs
    · exact Fin.le_def.mpr (by omega)
    exact stoppedRecord_depth_le_of_stop stop g t hs
  have hj : j = t := by
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
    have hh := hall ⟨j, hlt⟩
    rcases stoppedRecord_stops_or_at_limit stop g with ht | hs
    · exact (not_lt_of_ge (Fin.le_last t)) (ht ▸ (show (stoppedRecord stop g).1 < t from hlt))
    exact Bool.false_ne_true (hh.symm.trans hs)
  subst t
  exact he

theorem checkerboard_stopped_mass (K : ∀ t, (Fin t → Fin p) → Fin p → ℝ)
    (hK : ∀ t g, ∑ a, K t g a = 1) (stop : ∀ t, (Fin t → Fin p) → Bool)
    (t : Fin (m + 1)) (h : Fin t.val → Fin p) :
    recordMass (stoppedRecord stop) (transcript K m) ⟨t, h⟩ =
      open Classical in if IsCheckerboardRecord stop m h then transcript K t h else 0 := by
  classical
  rw [recordMass, Finset.sum_filter]
  simp_rw [checkerboard_stopped_iff]
  by_cases hv : IsCheckerboardRecord stop m h
  · simp only [hv, true_and, ite_true]
    exact checkerboard_prefix_mass K hK h (by omega)
  simp [hv]

theorem IsCheckerboardRecord.live {stop : ∀ t, (Fin t → Fin p) → Bool}
    {h : Fin (n + 1) → Fin p} (hh : IsCheckerboardRecord stop m h) :
    checkerboardProtocolLive stop (Fin.init h) := by
  intro i
  exact hh.2 i

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero p]
variable {color : Set (TorusVertex L L)} (Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color)

/-- The projective marginal in the bases actually chosen along a valid branch.
The empty measurement has mass one. -/
def checkerboardBranchBorn (A : SquareTorusRows L D p) :
    ∀ (n : ℕ), n ≤ m → ∀ h : Fin n → Fin p, IsCheckerboardRecord Q.stop m h → ℝ
  | 0, _, _, _ => 1
  | _n + 1, hn, h, hv =>
    denseBathOrderedBasisHistoryMass (Q.bases hn (Fin.init h) hv.live) A
      (Q.sites hn (Fin.init h) hv.live) h

def checkerboardStoppedBorn (A : SquareTorusRows L D p)
    (s : Σ t : Fin (m + 1), Fin t.val → Fin p) : ℝ := by
  classical
  exact if hv : IsCheckerboardRecord Q.stop m s.2 then
    checkerboardBranchBorn Q A s.1 (by omega) s.2 hv else 0

theorem checkerboardBranchBorn_ae (hD : D ≠ 0) (hn : n ≤ m)
    (h : Fin n → Fin p) (hv : IsCheckerboardRecord Q.stop m h) :
    ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      transcript (Q.kernel (gaussianGraphRows z) none) n h =
        checkerboardBranchBorn Q (gaussianGraphRows z) n hn h hv := by
  cases n with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
  | succ n =>
    filter_upwards [Q.rotatedRows_ae_pos hn (Fin.init h) hv.live hD (NeZero.ne p)] with z hz
    exact Q.trueBornPrefix_succ _ hn h hv.live (NeZero.ne p) (fun H y ↦ hz H y Finset.univ)

/-- One almost-sure equality of the complete laws, for a protocol fixed
before the Gaussian input. It includes the empty transcript. -/
theorem checkerboardStoppedBorn_ae (hD : D ≠ 0) :
    ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) none) m) =
        checkerboardStoppedBorn Q (gaussianGraphRows z) := by
  classical
  suffices ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p, ∀ s,
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) none) m) s =
        checkerboardStoppedBorn Q (gaussianGraphRows z) s by
    filter_upwards [this] with z hz using funext hz
  apply ae_all_iff.mpr
  rintro ⟨t, h⟩
  have hm : ∀ᵐ z ∂gaussianGraphLaw (torusGraph L L) D p,
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) none) m) ⟨t, h⟩ =
      if IsCheckerboardRecord Q.stop m h then
        transcript (Q.kernel (gaussianGraphRows z) none) t h else 0 := by
    filter_upwards [Q.weights_ae_pos none hD (NeZero.ne p)] with z hz
    exact checkerboard_stopped_mass _ (fun i g ↦
      SequentialSampling.sum_normalizedMass _ (hz i g)) _ t h
  by_cases hv : IsCheckerboardRecord Q.stop m h
  · filter_upwards [hm, checkerboardBranchBorn_ae Q hD (by omega : t.val ≤ m) h hv]
      with z hz he
    simp only [checkerboardStoppedBorn, dite_eq_left hv]
    exact hz.trans ((ite_eq_left hv).trans he)
  filter_upwards [hm] with z hz
  simpa [checkerboardStoppedBorn, hv] using hz

end PEPSProofs.ReadoutBorn
