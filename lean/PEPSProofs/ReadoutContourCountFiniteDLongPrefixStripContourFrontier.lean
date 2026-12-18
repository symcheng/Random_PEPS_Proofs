import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripContourChoice
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripRunFrontier

/-! Identify the grid frontier with the maximal runs of the contour before
its final vertex is scanned. -/

namespace PEPSProofs.ReadoutBorn.Strip

open ManyBody (squareLatticeGraph)

/-- Position `j` is processed just before the scanner reaches `cut`. -/
def ContourProcessed {width height size : ℕ} (f : Fin size → DualCorner width height)
    (cut j : ℕ) : Prop := ∃ i : Fin size, i.val = j ∧ vertexIndex (f i) < cut

private theorem contourProcessed_val {width height size : ℕ} (f : Fin size → DualCorner width height)
    (cut : ℕ) (j : Fin size) : ContourProcessed f cut j.val ↔ vertexIndex (f j) < cut := by
  constructor
  · rintro ⟨i, hi, hCut⟩
    rwa [Fin.ext hi] at hCut
  · exact fun h => ⟨j, rfl, h⟩

private theorem contourProcessed_next {width height size : ℕ} [NeZero size]
    (f : Fin size → DualCorner width height) (cut : ℕ) (j : Fin size)
    (hLast : cut ≤ vertexIndex (f 0)) :
    j.val + 1 < size ∧ ContourProcessed f cut (j.val + 1) ↔
      vertexIndex (f (j + 1)) < cut := by
  have hj : j.val < size := j.isLt
  by_cases hlt : j.val + 1 < size
  · simpa only [hlt, true_and, Fin.val_add_one_of_lt' hlt] using contourProcessed_val f cut (j + 1)
  · have hSize : 1 < size ∨ size = 1 := by omega
    have hNext : j + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_zero]
      rcases hSize with hBig | hOne
      · rw [Fin.val_one', Nat.mod_eq_of_lt hBig, show j.val + 1 = size by omega, Nat.mod_self]
      · exact (congrArg (fun n : ℕ => (j.val + (1 : Fin size).val) % n) hOne).trans (Nat.mod_one _)
    simpa only [hlt, false_and, hNext] using (iff_false_intro (not_lt.mpr hLast)).symm

/-- A contour-order edge label belongs to a processed run endpoint
precisely while the corresponding grid edge straddles the cut. -/
theorem crossesActive_contourPort_iff {width height size : ℕ} [NeZero size]
    (f : Fin size → DualCorner width height) (cut : ℕ) (j : Fin size)
    (hLast : cut ≤ vertexIndex (f 0))
    (hAdj : (squareLatticeGraph (width + 1) (height + 1)).Adj (f j) (f (j + 1))) :
    CrossesActive (ContourProcessed f cut) size j.val ↔
      edgeSource (contourPort f j) < cut ∧ cut ≤ edgeTarget width (contourPort f j) := by
  obtain ⟨hSource, hTarget⟩ := edgeAddress_endpoints hAdj
  unfold CrossesActive contourPort
  rw [contourProcessed_val f cut j, contourProcessed_next f cut j hLast, hSource, hTarget]
  by_cases hOrder : vertexIndex (f j) ≤ vertexIndex (f (j + 1))
  · rw [min_eq_left hOrder, max_eq_right hOrder]
    omega
  · have hReverse : vertexIndex (f (j + 1)) ≤ vertexIndex (f j) := by omega
    rw [min_eq_right hReverse, max_eq_left hReverse]
    omega

/-- All exposed matching labels are exactly the contour edges crossing
the current grid frontier. -/
theorem runMatching_contour_frontier {width height size : ℕ} [NeZero size]
    (f : Fin size → DualCorner width height) (cut : ℕ)
    (hLast : cut ≤ vertexIndex (f 0))
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    (label : ℕ → ℕ) (hAgrees : ∀ i : Fin size, label i.val = contourPort f i)
    (runs : List (ℕ × ℕ)) (hRuns : ∀ p : ℕ × ℕ, p ∈ runs ↔
      ActiveRun (ContourProcessed f cut) size p.1 p.2) (port : ℕ) :
    port ∈ ((State.pending (runPairs runs)).relabel label).ports ↔
      port ∈ (Finset.univ.image (contourPort f)) ∧ edgeSource port < cut ∧ cut ≤ edgeTarget width port := by
  have hZero : ¬ ContourProcessed f cut 0 := fun h =>
    (not_lt.mpr hLast) ((contourProcessed_val f cut 0).mp h)
  simp only [State.relabel, State.ports, exposed_relabelPaths, List.mem_map]
  constructor
  · rintro ⟨edge, hedge, rfl⟩
    have hLt := runMatching_port_lt (fun p hp => (hRuns p).mp hp) hedge
    let i : Fin size := ⟨edge, hLt⟩
    have he : label edge = contourPort f i := hAgrees i
    rw [he]
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (crossesActive_contourPort_iff f cut i hLast (hAdj i)).mp
      ((mem_runMatching_iff_crossesActive hZero hLt hRuns).mp hedge)
  · rintro ⟨hImage, hPort⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hImage
    refine ⟨i.val, ?_, hAgrees i⟩
    exact (mem_runMatching_iff_crossesActive hZero i.isLt hRuns).mpr
      ((crossesActive_contourPort_iff f cut i hLast (hAdj i)).mpr hPort)

/-- The actual contour prescribes a unique enumerated move at every
vertex up to and including its final contour vertex. -/
theorem existsUnique_gridMove_of_contour_runMatching {width height size : ℕ} [NeZero size]
    (hSize : 2 < size) {f : Fin size → DualCorner width height} (hInj : Function.Injective f)
    (hAdj : ∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1)))
    (v : DualCorner width height) (hLast : vertexIndex v ≤ vertexIndex (f 0))
    (label : ℕ → ℕ) (hAgrees : ∀ i : Fin size, label i.val = contourPort f i)
    (runs : List (ℕ × ℕ)) (hRuns : ∀ p : ℕ × ℕ, p ∈ runs ↔
      ActiveRun (ContourProcessed f (vertexIndex v)) size p.1 p.2) :
    ∃! move : Move, move ∈ gridMoves width height (vertexIndex v) ((State.pending (runPairs runs)).relabel label) ∧
      move.outputs = (outgoingPorts width height (vertexIndex v)).filter
        (fun port => decide (port ∈ Finset.univ.image (contourPort f))) :=
  existsUnique_gridMove_of_contour hSize hInj hAdj v _
    (runMatching_contour_frontier f (vertexIndex v) hLast hAdj label hAgrees runs hRuns)

end PEPSProofs.ReadoutBorn.Strip
