import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripEdgeAddress
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRelabel
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRuns

/-! Relate the contour-order edge labels used for processed intervals
to the actual port addresses in the square-lattice scan. -/

namespace PEPSProofs.ReadoutBorn.Strip

open ManyBody (squareLatticeGraph)

/-- The actual strip address of an edge in the cyclic traversal. -/
def contourPort {width height m : ℕ} [NeZero m] (f : Fin m → DualCorner width height)
    (i : Fin m) : ℕ := edgeAddress s(f i, f (i + 1))

/-- The distinct edges of a simple contour get distinct strip addresses. -/
theorem contourPort_injective {width height m : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → DualCorner width height} (hf : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1))) :
    Function.Injective (contourPort f) := by
  have hCard : (cyclicEdges f).card = (Finset.univ : Finset (Fin m)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using card_cyclicEdges hm hf
  have hInj := Finset.card_image_iff.mp hCard
  intro i j hij
  apply hInj (Finset.mem_univ i) (Finset.mem_univ j)
  exact edgeAddress_inj_on_grid (hAdj i) (hAdj j) hij

private theorem extend_fin_injection {m : ℕ} {finite : Fin m → ℕ} (hf : Function.Injective finite) :
    ∃ label : ℕ → ℕ, Function.Injective label ∧ ∀ i : Fin m, label i.val = finite i := by
  let top := (Finset.univ : Finset (Fin m)).sup finite
  let label (n : ℕ) := if hn : n < m then finite ⟨n, hn⟩ else top + n + 1
  have hTop (i : Fin m) : finite i ≤ top := Finset.le_sup (f := finite) (Finset.mem_univ i)
  refine ⟨label, ?_, fun i => by simp [label, i.isLt]⟩
  intro a b hab
  by_cases ha : a < m <;> by_cases hb : b < m <;> simp only [label, ha, hb, dite_true, dite_false] at hab
  · exact congrArg Fin.val (hf hab)
  · have := hTop ⟨a, ha⟩
    omega
  · have := hTop ⟨b, hb⟩
    omega
  · omega

/-- The final contour vertex joins the two actual grid edges at the
ends of its only remaining open path. -/
theorem advance_last_contourPort_closes {width height m a b : ℕ} [NeZero m]
    (hm : 2 < m) {f : Fin m → DualCorner width height} (hf : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    {active : ℕ → Prop} (hActive : ∀ i, i < m → (active i ↔ i ≠ 0))
    (hRun : ActiveRun active m a b) :
    ∃ label : ℕ → ℕ, Function.Injective label ∧ (∀ i : Fin m, label i.val = contourPort f i) ∧
      advance (.pending (relabelPaths label (runPairs [(a, b)])))
        (.joinPaths (contourPort f ⟨m - 1, by omega⟩) (contourPort f 0)) = some .closed := by
  obtain ⟨label, hLabel, hAgrees⟩ := extend_fin_injection (contourPort_injective hm hf hAdj)
  refine ⟨label, hLabel, hAgrees, ?_⟩
  have hLast := hAgrees ⟨m - 1, by omega⟩
  have hZero : label 0 = contourPort f 0 := hAgrees 0
  rw [← hLast, ← hZero]
  change advance ((State.pending (runPairs [(a, b)])).relabel label)
    ((Move.joinPaths (m - 1) 0).relabel label) = some .closed
  rw [advance_relabel hLabel, advance_last_run_closes (by omega) hActive hRun]
  rfl

end PEPSProofs.ReadoutBorn.Strip
