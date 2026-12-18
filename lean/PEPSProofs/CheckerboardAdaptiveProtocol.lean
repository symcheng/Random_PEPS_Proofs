import PEPSProofs.CheckerboardBallBasis

/-! Freeze the sites and bases encountered along a live branch of a protocol
fixed before the Gaussian sample. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} {p : ℕ}

/-- One projective measurement prescribed by the protocol. -/
structure CheckerboardMeasurement (V : Type*) (p : ℕ) where
  site : V
  basis : OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p))

def checkerboardHistoryPrefix {s t : ℕ} (h : Fin t → Fin p) (hs : s ≤ t) : Fin s → Fin p :=
  fun i ↦ h (i.castLE hs)

/-- No prefix, including the current one, has requested a stop. -/
def checkerboardProtocolLive (stop : ∀ t, (Fin t → Fin p) → Bool) {t : ℕ}
    (h : Fin t → Fin p) : Prop :=
  ∀ i : Fin (t + 1), stop i (checkerboardHistoryPrefix h (by omega)) = false

def checkerboardChoiceOnBranch (choose : ∀ t, (Fin t → Fin p) → CheckerboardMeasurement V p)
    {t : ℕ} (h : Fin t → Fin p) (i : Fin (t + 1)) : CheckerboardMeasurement V p :=
  choose i (checkerboardHistoryPrefix h (by omega))

/-- A finite protocol chooses a fresh site of the designated color at each
live node. The choices at and after a stopped node are unused. -/
structure CheckerboardAdaptiveProtocol (V : Type*) (p m : ℕ) (color : Set V) where
  stop : ∀ t, (Fin t → Fin p) → Bool
  choose : ∀ t, (Fin t → Fin p) → CheckerboardMeasurement V p
  fresh : ∀ t < m, ∀ h : Fin t → Fin p, checkerboardProtocolLive stop h →
    Function.Injective (fun i : Fin (t + 1) ↦ (checkerboardChoiceOnBranch choose h i).site)
  inColor : ∀ t < m, ∀ h : Fin t → Fin p, checkerboardProtocolLive stop h →
    (choose t h).site ∈ color

theorem checkerboardChoiceOnBranch_prefix
    (choose : ∀ t, (Fin t → Fin p) → CheckerboardMeasurement V p)
    {s t : ℕ} (h : Fin t → Fin p) (hs : s ≤ t) (i : Fin (s + 1)) :
    checkerboardChoiceOnBranch choose (checkerboardHistoryPrefix h hs) i =
      checkerboardChoiceOnBranch choose h (i.castLE (Nat.succ_le_succ hs)) := by
  rfl

theorem checkerboardProtocolLive_prefix (stop : ∀ t, (Fin t → Fin p) → Bool)
    {s t : ℕ} (h : Fin t → Fin p) (hs : s ≤ t) (hl : checkerboardProtocolLive stop h) :
    checkerboardProtocolLive stop (checkerboardHistoryPrefix h hs) := by
  intro i
  exact hl (i.castLE (Nat.succ_le_succ hs))

namespace CheckerboardAdaptiveProtocol

variable {m : ℕ} {color : Set V} (Q : CheckerboardAdaptiveProtocol V p m color)

/-- Freeze the order up through the next requested site. -/
def sites {t : ℕ} (ht : t < m) (h : Fin t → Fin p) (hl : checkerboardProtocolLive Q.stop h) :
    Fin (t + 1) ↪ V :=
  ⟨fun i ↦ (checkerboardChoiceOnBranch Q.choose h i).site, Q.fresh t ht h hl⟩

theorem sites_prefix {s t : ℕ} (ht : t < m) (h : Fin t → Fin p) (hs : s ≤ t)
    (hl : checkerboardProtocolLive Q.stop h) :
    Q.sites (lt_of_le_of_lt hs ht) (checkerboardHistoryPrefix h hs)
        (checkerboardProtocolLive_prefix Q.stop h hs hl) =
      sharpOrderedPrefix (Q.sites ht h hl) (Nat.succ_le_succ hs) := by
  apply Function.Embedding.ext
  intro i
  rfl

theorem sites_mem_color {t : ℕ} (ht : t < m) (h : Fin t → Fin p)
    (hl : checkerboardProtocolLive Q.stop h) (i : Fin (t + 1)) :
    Q.sites ht h hl i ∈ color := by
  exact Q.inColor i (lt_of_le_of_lt (by omega : i.val ≤ t) ht) _
    (checkerboardProtocolLive_prefix Q.stop h (by omega : i.val ≤ t) hl)

variable [LinearOrder V]

/-- Keep the prescribed bases at the frozen sites and put a computational
basis at the sites still traced in this branch. -/
def bases {t : ℕ} (ht : t < m) (h : Fin t → Fin p) (hl : checkerboardProtocolLive Q.stop h)
    (v : V) : OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)) :=
  let e := Q.sites ht h hl
  if hv : v ∈ reportedSites e then
    (checkerboardChoiceOnBranch Q.choose h ((reportedSitesEquiv e).symm ⟨v, hv⟩)).basis
  else EuclideanSpace.basisFun (Fin p) ℂ

theorem bases_sites {t : ℕ} (ht : t < m) (h : Fin t → Fin p)
    (hl : checkerboardProtocolLive Q.stop h) (i : Fin (t + 1)) :
    Q.bases ht h hl (Q.sites ht h hl i) = (checkerboardChoiceOnBranch Q.choose h i).basis := by
  let e := Q.sites ht h hl
  have hv : e i ∈ reportedSites e := (reportedSitesEquiv e i).property
  change (if hv' : e i ∈ reportedSites e then
    (checkerboardChoiceOnBranch Q.choose h ((reportedSitesEquiv e).symm ⟨e i, hv'⟩)).basis
    else EuclideanSpace.basisFun (Fin p) ℂ) = _
  rw [dite_eq_left hv]
  change (checkerboardChoiceOnBranch Q.choose h ((reportedSitesEquiv e).symm
    (reportedSitesEquiv e i))).basis = _
  rw [Equiv.symm_apply_apply]

theorem bases_prefix {s t : ℕ} (ht : t < m) (h : Fin t → Fin p) (hs : s ≤ t)
    (hl : checkerboardProtocolLive Q.stop h) :
    let ht' := lt_of_le_of_lt hs ht
    let h' := checkerboardHistoryPrefix h hs
    let hl' := checkerboardProtocolLive_prefix Q.stop h hs hl
    Set.EqOn (Q.bases ht' h' hl') (Q.bases ht h hl) (↑(reportedSites (Q.sites ht' h' hl')) : Set V) := by
  intro ht' h' hl' v hv
  change v ∈ reportedSites (Q.sites ht' h' hl') at hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  rw [Q.bases_sites]
  have he : Q.sites ht' h' hl' i = Q.sites ht h hl (i.castLE (Nat.succ_le_succ hs)) := rfl
  rw [he, Q.bases_sites]
  exact congrArg CheckerboardMeasurement.basis (checkerboardChoiceOnBranch_prefix Q.choose h hs i)

end CheckerboardAdaptiveProtocol

end PEPSProofs.ReadoutBorn
