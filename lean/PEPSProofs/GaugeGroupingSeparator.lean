import PEPSProofs.GaugeGroupingBell
import PEPSProofs.GaugeGroupingVandermonde
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! A complementary pair of three-wire tests avoiding every unit product vector. -/

open scoped BigOperators InnerProductSpace

namespace PEPSProofs.GaugeGrouping

abbrev BellLabels (d : ℕ) := ZMod d × ZMod d
abbrev ThreeWire (d : ℕ) := EuclideanSpace ℂ (Fin d × BellLabels d)
abbrev BellSlices (d : ℕ) := PiLp 2 (fun _ : BellLabels d ↦ EuclideanSpace ℂ (Fin d))

variable {d : ℕ} [NeZero d]

private def curryLinear (I J : Type*) : (I × J → ℂ) ≃ₗ[ℂ] (I → J → ℂ) where
  toFun w i j := w (i, j)
  invFun w ij := w ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def transposeLinear (I J : Type*) : (I → J → ℂ) ≃ₗ[ℂ] (J → I → ℂ) where
  toFun w j i := w i j
  invFun w i j := w j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def bellSlicesLinear (d : ℕ) [NeZero d] : ThreeWire d ≃ₗ[ℂ] BellSlices d :=
  (WithLp.linearEquiv 2 ℂ _).trans
    ((curryLinear (Fin d) (BellLabels d)).trans
    ((LinearEquiv.piCongrRight fun _ : Fin d ↦ bellLinearEquiv d).trans
    ((transposeLinear (Fin d) (BellLabels d)).trans
    ((LinearEquiv.piCongrRight fun _ : BellLabels d ↦ (WithLp.linearEquiv 2 ℂ _).symm).trans
      (WithLp.linearEquiv 2 ℂ _).symm))))

theorem bellSlicesLinear_apply (w : ThreeWire d) (j : BellLabels d) (i : Fin d) :
    bellSlicesLinear d w j i = bellCoordinates (fun k ↦ w (i,k)) j := rfl

/-- Bell coordinates of the last two wires, grouped into first-wire slices. -/
noncomputable def bellSlicesIsometry (d : ℕ) [NeZero d] : ThreeWire d ≃ₗᵢ[ℂ] BellSlices d where
  toLinearEquiv := bellSlicesLinear d
  norm_map' w := by
    have hs : ‖bellSlicesLinear d w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : BellLabels d ↦ EuclideanSpace ℂ (Fin d))]
      simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℂ), bellSlicesLinear_apply]
      rw [Finset.sum_comm]
      simp_rw [bellCoordinates_parseval]
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d × BellLabels d ↦ ℂ), Fintype.sum_prod_type]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hs

/-- A product vector in the coordinate order of the three wires. -/
def threeProduct (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d)) : ThreeWire d :=
  WithLp.toLp 2 (fun ij ↦ x ij.1 * (y ij.2.1 * z ij.2.2))

theorem bellSlicesIsometry_threeProduct (x : EuclideanSpace ℂ (Fin d))
    (y z : EuclideanSpace ℂ (ZMod d)) (j : BellLabels d) :
    bellSlicesIsometry d (threeProduct x y z) j =
      bellCoordinates (fun k ↦ y k.1 * z k.2) j • x := by
  ext i
  have hs := congrFun ((bellLinear d).map_smul (x i) (fun k ↦ y k.1 * z k.2)) j
  change bellCoordinates (fun k ↦ x i * (y k.1 * z k.2)) j =
    bellCoordinates (fun k ↦ y k.1 * z k.2) j * x i
  exact hs.trans (mul_comm _ _)


noncomputable def bellLabelCode (d : ℕ) [NeZero d] (j : BellLabels d) : ℕ :=
  (Fintype.equivFin (BellLabels d) j).val

theorem bellLabelCode_injective : Function.Injective (bellLabelCode d) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

noncomputable def separatorSlice (d : ℕ) [NeZero d] (j : BellLabels d) :
    Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
  interpolationSpace d (d / 2) (bellLabelCode d) j

/-- The orthogonal blocks of the three-wire separator each have dimension
`d / 2` on the first wire. -/
noncomputable def separatorSpace (d : ℕ) [NeZero d] : Submodule ℂ (ThreeWire d) :=
  (Submodule.pi Set.univ (separatorSlice d)).comap
    (((bellSlicesIsometry d).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).toLinearMap)

theorem mem_separatorSpace (w : ThreeWire d) :
    w ∈ separatorSpace d ↔ ∀ j, bellSlicesIsometry d w j ∈ separatorSlice d j := by
  simp [separatorSpace, Submodule.mem_pi]

private noncomputable def separatorCoordinatesEquiv (d : ℕ) [NeZero d] :
    separatorSpace d ≃ₗ[ℂ] ((j : BellLabels d) → separatorSlice d j) where
  toFun w j := ⟨bellSlicesIsometry d w.val j, (mem_separatorSpace w.val).1 w.property j⟩
  invFun w := ⟨(bellSlicesIsometry d).symm (WithLp.toLp 2 (fun j ↦ (w j).val)), by
    rw [mem_separatorSpace, LinearIsometryEquiv.apply_symm_apply]
    exact fun j ↦ (w j).property⟩
  left_inv w := by
    apply Subtype.ext
    exact (bellSlicesIsometry d).symm_apply_apply w.val
  right_inv w := by
    funext j
    apply Subtype.ext
    change bellSlicesIsometry d ((bellSlicesIsometry d).symm (WithLp.toLp 2 (fun j ↦ (w j).val))) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := by
    funext j
    apply Subtype.ext
    change bellSlicesIsometry d (x.val + y.val) j = _
    rw [map_add]
    rfl
  map_smul' a x := by
    funext j
    apply Subtype.ext
    change bellSlicesIsometry d (a • x.val) j = _
    rw [map_smul]
    rfl

theorem separatorSpace_finrank : Module.finrank ℂ (separatorSpace d) = (d / 2) * d ^ 2 := by
  rw [(separatorCoordinatesEquiv d).finrank_eq, Module.finrank_pi_fintype]
  have hs (j : BellLabels d) : Module.finrank ℂ (separatorSlice d j) = d / 2 :=
    interpolationSpace_finrank (d := d) (m := d / 2) (Nat.div_le_self d 2) bellLabelCode_injective j
  simp [hs, BellLabels, pow_two, mul_comm]

theorem mem_separatorSpace_orthogonal_slice {w : ThreeWire d} (hw : w ∈ (separatorSpace d)ᗮ)
    (j : BellLabels d) : bellSlicesIsometry d w j ∈ (separatorSlice d j)ᗮ := by
  classical
  rw [Submodule.mem_orthogonal]
  intro x hx
  let v : BellSlices d := WithLp.toLp 2 (Pi.single j x)
  let u := (bellSlicesIsometry d).symm v
  have hu : u ∈ separatorSpace d := by
    rw [mem_separatorSpace]
    intro k
    change bellSlicesIsometry d ((bellSlicesIsometry d).symm v) k ∈ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    by_cases hk : k = j
    · subst k; simpa [v] using hx
    · simp [v, Pi.single_eq_of_ne hk]
  have hInner := Submodule.inner_right_of_mem_orthogonal hu hw
  have hv : ⟪v, bellSlicesIsometry d w⟫_ℂ = 0 := by
    have hu' : bellSlicesIsometry d u = v := (bellSlicesIsometry d).apply_symm_apply v
    simpa only [hu'] using ((bellSlicesIsometry d).inner_map_map u w).trans hInner
  rw [PiLp.inner_apply] at hv
  have hsum : (∑ k, ⟪v k, bellSlicesIsometry d w k⟫_ℂ) =
      ⟪x, bellSlicesIsometry d w j⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk; simp [v, Pi.single_eq_of_ne hk]
    · simp
  exact hsum.symm.trans hv


private theorem unit_square_sum {J : Type*} [Fintype J] {x : EuclideanSpace ℂ J} (hx : ‖x‖ = 1) :
    ∑ j, ‖x j‖ ^ 2 = 1 := by
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : J ↦ ℂ), hx, one_pow]

private theorem unscale_mem {J : Type*} [Fintype J] {K : Submodule ℂ (EuclideanSpace ℂ J)}
    {a : ℂ} (ha : a ≠ 0) {x : EuclideanSpace ℂ J} (hx : a • x ∈ K) : x ∈ K := by
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using K.smul_mem a⁻¹ hx

/-- A unit product state cannot be in either of the two endpoint kernels. -/
theorem threeProduct_notMem_separator (hd : 2 ≤ d) (x : EuclideanSpace ℂ (Fin d))
    (y z : EuclideanSpace ℂ (ZMod d)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    threeProduct x y z ∉ separatorSpace d ∧ threeProduct x y z ∉ (separatorSpace d)ᗮ := by
  classical
  let amp (j : BellLabels d) := bellCoordinates (fun k ↦ y k.1 * z k.2) j
  let s := Finset.univ.filter fun j ↦ amp j ≠ 0
  have hcard : d ≤ s.card := bellCoordinates_product_support y.ofLp z.ofLp (unit_square_sum hy) (unit_square_sum hz)
  have hne : x ≠ 0 := by intro h; simp [h] at hx
  have hs (j : BellLabels d) (hj : j ∈ s) : amp j ≠ 0 := (Finset.mem_filter.mp hj).2
  constructor
  · intro h
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < d) hcard)
    have hslice (a : BellLabels d) (ha : a ∈ s) : x ∈ separatorSlice d a := by
      apply unscale_mem (hs a ha)
      have hw := (mem_separatorSpace _).1 h a
      rw [bellSlicesIsometry_threeProduct] at hw
      exact hw
    have hdis : Disjoint (separatorSlice d j) (separatorSlice d k) :=
      interpolationSpace_disjoint (m := d / 2) (by omega) bellLabelCode_injective hjk
    exact hne (Submodule.disjoint_def.mp hdis x (hslice j hj) (hslice k hk))
  · intro h
    have hslice (j : s) : x ∈ (separatorSlice d j.val)ᗮ := by
      apply unscale_mem (hs j.val j.property)
      have hw := mem_separatorSpace_orthogonal_slice h j.val
      rw [bellSlicesIsometry_threeProduct] at hw
      exact hw
    have hsup : (⨆ j : s, separatorSlice d j.val) = ⊤ :=
      iSup_interpolationSpace_eq_top (m := d / 2) bellLabelCode_injective s
        (hcard.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hh := (Submodule.mem_iInf _).2 hslice
    rw [Submodule.iInf_orthogonal, hsup, Submodule.top_orthogonal_eq_bot] at hh
    exact hne hh

omit [NeZero d] in
theorem continuous_threeProduct :
    Continuous (fun p : EuclideanSpace ℂ (Fin d) ×
        (EuclideanSpace ℂ (ZMod d) × EuclideanSpace ℂ (ZMod d)) ↦
      threeProduct p.1 p.2.1 p.2.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d × BellLabels d ↦ ℂ)).comp
  refine continuous_pi fun i ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) i.1).comp continuous_fst).mul
    (((PiLp.continuous_apply 2 (fun _ : ZMod d ↦ ℂ) i.2.1).comp continuous_snd.fst).mul
      ((PiLp.continuous_apply 2 (fun _ : ZMod d ↦ ℂ) i.2.2).comp continuous_snd.snd))

private theorem exists_euclidean_unit {I : Type*} [Fintype I] (i : I) :
    (Metric.sphere (0 : EuclideanSpace ℂ I) 1).Nonempty := by
  classical
  use PiLp.single 2 i (1 : ℂ)
  simp [PiLp.norm_single]

private theorem separatorProjection_nonzero (hd : 2 ≤ d)
    (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    (separatorSpace d).starProjection (threeProduct x y z) ≠ 0 ∧
    (separatorSpace d)ᗮ.starProjection (threeProduct x y z) ≠ 0 := by
  obtain ⟨hnS, hnT⟩ := threeProduct_notMem_separator hd x y z hx hy hz
  constructor
  · intro h
    apply hnT
    rw [← Submodule.ker_starProjection]
    exact h
  · intro h
    apply hnS
    rw [← Submodule.orthogonal_orthogonal (separatorSpace d), ← Submodule.ker_starProjection]
    exact h

private abbrev ProductFactors (d : ℕ) :=
  EuclideanSpace ℂ (Fin d) × (EuclideanSpace ℂ (ZMod d) × EuclideanSpace ℂ (ZMod d))

private noncomputable def separatorGap (d : ℕ) [NeZero d] (p : ProductFactors d) : ℝ :=
  min ‖(separatorSpace d).starProjection (threeProduct p.1 p.2.1 p.2.2)‖
      ‖(separatorSpace d)ᗮ.starProjection (threeProduct p.1 p.2.1 p.2.2)‖

private theorem continuous_separatorGap : Continuous (separatorGap d) := by
  apply Continuous.min
  · exact ((separatorSpace d).starProjection.continuous.comp
      (continuous_threeProduct (d := d))).norm
  · exact ((separatorSpace d)ᗮ.starProjection.continuous.comp
      (continuous_threeProduct (d := d))).norm

/-- Both complementary projections admit a single positive gap for unit product vectors. -/
theorem exists_separatorProjection_gap (hd : 2 ≤ d) :
    ∃ γ > (0 : ℝ), ∀ (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d)),
      ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      γ ≤ ‖(separatorSpace d).starProjection (threeProduct x y z)‖ ∧
      γ ≤ ‖(separatorSpace d)ᗮ.starProjection (threeProduct x y z)‖ := by
  let sx := Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1
  let sy := Metric.sphere (0 : EuclideanSpace ℂ (ZMod d)) 1
  let s := sx ×ˢ (sy ×ˢ sy)
  have hs : IsCompact s :=
    (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hsne : s.Nonempty := (exists_euclidean_unit (⟨0, by omega⟩ : Fin d)).prod
    ((exists_euclidean_unit (0 : ZMod d)).prod (exists_euclidean_unit (0 : ZMod d)))
  obtain ⟨p, hp, hpmin⟩ := hs.exists_isMinOn hsne
    (continuous_separatorGap (d := d)).continuousOn
  have hx : ‖p.1‖ = 1 := by simpa [sx, Metric.mem_sphere, dist_zero_right] using hp.1
  have hy : ‖p.2.1‖ = 1 := by simpa [sy, Metric.mem_sphere, dist_zero_right] using hp.2.1
  have hz : ‖p.2.2‖ = 1 := by simpa [sy, Metric.mem_sphere, dist_zero_right] using hp.2.2
  obtain ⟨hP, hQ⟩ := separatorProjection_nonzero hd p.1 p.2.1 p.2.2 hx hy hz
  refine ⟨separatorGap d p, ?_, ?_⟩
  · rw [separatorGap]
    exact lt_min (norm_pos_iff.mpr hP) (norm_pos_iff.mpr hQ)
  ·
    intro x y z hx hy hz
    have hxyz : (x, y, z) ∈ s := by
      simp [s, sx, sy, hx, hy, hz]
    have hle := hpmin hxyz
    rw [separatorGap] at hle
    exact le_min_iff.mp hle

end PEPSProofs.GaugeGrouping
