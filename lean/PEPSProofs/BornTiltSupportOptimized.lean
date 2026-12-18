import PEPSProofs.BornTiltSupportAssembly
import PEPSProofs.BornTiltRegionCosts
import PEPSProofs.BornTiltSupportWeights

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem supportRing_disjoint (S : Finset V) : Disjoint S (neighborhoodRing G S) := by
  apply Finset.disjoint_left.mpr
  intro u hu hB
  obtain ⟨_, _, hEdge⟩ := Finset.mem_biUnion.mp hB
  exact (Finset.mem_sdiff.mp hEdge).2 hu

/-- The Hölder split uses the actual two-hole activity and optimized
deletion coefficients from the two breadth-first orders. -/
theorem bornDefectSupportTerm_fractional_lintegral_le_optimizedGamma
    (hD : 0 < D) (hp : 1 < p) (H K : Finset V) (y : H → Fin p) (a : K → Fin p)
    (U S : Finset V) (v w : V) (hvw : v ≠ w) (hvU : v ∉ U) (hwU : w ∉ U)
    (hHK : H ⊆ K) (hKU : K ⊆ U) (hS : S ∈ crossRatioSupports G U v w)
    (hConn : (G.induce (S : Set V)).Connected)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let q := 2 * s * l
    let c := BornDeletionGammaTriple.optimum (p * D) (p * D) (p * D) q l
    let c' := BornDeletionGammaPair.optimum (p * D) l
    let c₁ := max (BornDeletionGammaTriple.optimum D (p * D) (p * D) q l)
      (BornDeletionGammaTriple.optimum D D (p * D) q l)
    let Γ := (S.erase v).erase w
    let B := neighborhoodRing G S
    let n (x : V) : ℕ := if x ∈ K then 1 else p
    let M := BornDeletionGammaPair.optimum p l *
      c ^ (1 + (Γ \ K).card + ((B ∩ U) \ K).card) * c₁ ^ ((Γ ∩ K).card + (B ∩ K).card) *
      c' ^ (B \ U).card
    c < ⊤ → c' < ⊤ → c₁ < ⊤ →
      (∫⁻ z, ENNReal.ofReal (|bornDefectSupportTerm K a U S v w z| ^ s)
        ∂gaussianGraphBornTilt (G := G) (D := D) H y) ≤
        (ENNReal.ofReal (8 / (p : ℝ) ^ 2 * (D : ℝ)⁻¹ ^ supportBoundaryCount G S *
          ∏ x ∈ Γ, bornSupportTreeMessage D (n x) / (n x : ℝ))) ^ (s / 2) *
          M ^ (1 / (2 * l)) * M ^ (1 / (2 * l)) := by
  classical
  intro l q c c' c₁ Γ B n M hc hc' hc₁
  let W := closedSupportNeighborhood G S
  let μ := gaussianGraphLaw G D p
  let E := bornSupportExteriorDensity (G := G) (D := D) H y S
  have hvK : v ∉ K := fun h ↦ hvU (hKU h)
  have hwK : w ∉ K := fun h ↦ hwU (hKU h)
  obtain ⟨hvS, hwS, _, hU⟩ := (mem_crossRatioSupports U v w S).mp hS
  have hΓU : Γ ⊆ U := by
    intro i hi
    obtain ⟨hiw, hiv, hiS⟩ := (show i ≠ w ∧ i ≠ v ∧ i ∈ S by
      simpa only [Γ, Finset.mem_erase] using hi)
    simpa only [Finset.mem_insert, hiv, hiw, false_or] using hU hiS
  have hSB := supportRing_disjoint (G := G) S
  have hΓS : Γ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hΓB : Disjoint Γ B := hSB.mono_left hΓS
  have hvB : v ∉ B := fun h ↦ Finset.disjoint_left.mp hSB hvS h
  have hwB : w ∉ B := fun h ↦ Finset.disjoint_left.mp hSB hwS h
  have hInsert : insert v (insert w Γ) = S := by
    dsimp [Γ]
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩), Finset.insert_erase hvS]
  have hW : W = insert v (insert w (Γ ∪ B)) := by
    simpa only [W, closedSupportNeighborhood, B, Finset.insert_union] using congrArg (· ∪ B) hInsert.symm
  have hW' : W = insert w (insert v (Γ ∪ B)) := hW.trans (Finset.insert_comm _ _ _)
  have hl : 0 < l := div_pos (by norm_num) (by linarith)
  have hl₁ : 1 ≤ l := (le_div_iff₀ (by linarith : 0 < 2 - s)).2 (by linarith)
  have hlp : l < (p : ℝ) := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact ((div_lt_iff₀ (by linarith : 0 < 2 - s)).2 (by linarith) : l < 2).trans_le hp₂
  have hr := BornDeletionGammaPair.optimum_lt_top_of_one_le_lt hl₁ hlp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have heq : componentExterior G S = Finset.univ \ W := by
    change componentExterior G S = (closedSupportNeighborhood G S)ᶜ
    rw [← componentExterior_compl_eq_closedSupport (G := G) S, compl_compl]
  have hBounds (u z : V) (hne : u ≠ z) (huU : u ∉ U) (hzU : z ∉ U)
      (huB : u ∉ B) (hzB : z ∉ B) (hzS : z ∈ S) (hWz : W = insert u (insert z (Γ ∪ B))) :
      (∫⁻ x, E x * bornTiltDeletionWeight H K y a (insert u U) Finset.univ
        (Finset.univ \ W) q l x ∂μ) ≤ M := by
    let O := bornClosedNeighborhoodDeletionOrder G S ⟨z, hzS⟩ hConn
    have hRoot : z ∉ insert u U := by
      simpa only [Finset.mem_insert, hne.symm, false_or] using hzU
    have hGamma := O.weightedDeletion_lintegral_le_optimized_gamma hD.ne' hp H K y a (insert u U)
      hHK (hKU.trans (Finset.subset_insert _ _)) hRoot hq hl.le hr hc' hc hc₁
    obtain ⟨hOrd, hDefect, hSkip⟩ := bornSparseSupport_deletion_counts Γ B U K u z hne
      hΓU hΓB hKU huU hzU huB hzB
    have hOrdW : ((W ∩ insert u U) \ K).card = 1 + (Γ \ K).card + ((B ∩ U) \ K).card := hWz.symm ▸ hOrd
    have hDefectW : (W ∩ K).card = (Γ ∩ K).card + (B ∩ K).card := hWz.symm ▸ hDefect
    have hSkipW : ((W \ insert u U).erase z).card = (B \ U).card := hWz.symm ▸ hSkip
    change (∫⁻ x, ENNReal.ofReal (bornTiltWeight (gaussianGraphRows x) H (Finset.univ \ W) y) *
      bornTiltDeletionWeight H K y a (insert u U) Finset.univ (Finset.univ \ W) q l x ∂μ) ≤
      BornDeletionGammaPair.optimum p l * c ^ ((W ∩ insert u U) \ K).card *
        c₁ ^ (W ∩ K).card * c' ^ ((W \ insert u U).erase z).card at hGamma
    simpa only [E, bornSupportExteriorDensity, heq, M, hOrdW, hDefectW, hSkipW] using hGamma
  refine (bornDefectSupportTerm_fractional_lintegral_le hD hp H K y a U S v w hvw hvU
    hvK hwK hS hs hs₁).trans ?_
  exact mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow (hBounds v w hvw hvU hwU hvB hwB hwS hW) (by positivity)))
    (ENNReal.rpow_le_rpow (hBounds w v hvw.symm hwU hvU hwB hvB hvS hW') (by positivity))

end PEPSProofs.ReadoutBorn
