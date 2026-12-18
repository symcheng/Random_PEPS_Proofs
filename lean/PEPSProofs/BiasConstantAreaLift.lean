import PEPSProofs.BiasConstantCounts

/-! The area count used in the perimeter ranges of `bias:prop:partialsix`.
The external planar growth estimate is isolated in `PlanarPolyominoGrowth`.
All normalization, rooting and finite-size corrections are proved here. -/

open PEPSProofs.ReadoutBorn
open TNLean.PEPS (TorusVertex)
open Filter

noncomputable section

namespace PEPSProofs.BiasConstant

private theorem grid_walk_bounds {a b : ℤ × ℤ} (p : integerSquareGraph.Walk a b) :
    -(p.length : ℤ) ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ p.length ∧
    -(p.length : ℤ) ≤ b.2 - a.2 ∧ b.2 - a.2 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z e p ih =>
    rw [SimpleGraph.Walk.length_cons]
    change (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
      (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) at e
    omega

/-- Planar polyominoes counted up to translation only. Place the
lexicographically first cell at the origin. -/
def planarPolyominoes (n : ℕ) : Finset (Finset (ℤ × ℤ)) := by
  classical
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  exact (I.product I).powerset.filter fun S ↦
    S.card = n ∧ 0 ∈ S ∧ (∀ z ∈ S, toLex (0 : ℤ × ℤ) ≤ toLex z) ∧
      (integerSquareGraph.induce (S : Set (ℤ × ℤ))).Connected

/-- The finite search box loses no normalized shapes. A simple path from
the origin to any cell uses strictly fewer than `n` edges. -/
theorem mem_planarPolyominoes {S : Finset (ℤ × ℤ)} {n : ℕ} :
    S ∈ planarPolyominoes n ↔
      S.card = n ∧ 0 ∈ S ∧ (∀ z ∈ S, toLex (0 : ℤ × ℤ) ≤ toLex z) ∧
        (integerSquareGraph.induce (S : Set (ℤ × ℤ))).Connected := by
  classical
  unfold planarPolyominoes
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨hs, ho, _, hc⟩ := h
  intro z hz
  obtain ⟨p, hp⟩ := hc.exists_isPath ⟨0, ho⟩ ⟨z, hz⟩
  have hl := hp.length_lt
  change p.length < Fintype.card ↥S at hl
  rw [Fintype.card_coe, hs] at hl
  have hb := grid_walk_bounds
    (p.map (SimpleGraph.Embedding.induce (G := integerSquareGraph) (S : Set (ℤ × ℤ))).toHom)
  rw [SimpleGraph.Walk.length_map] at hb
  change -(p.length : ℤ) ≤ z.1 - 0 ∧ z.1 - 0 ≤ p.length ∧
    -(p.length : ℤ) ≤ z.2 - 0 ∧ z.2 - 0 ≤ p.length at hb
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩

/-- Distinct normalized shapes cannot differ by a translation. -/
theorem planarPolyominoes_translation_unique {S T : Finset (ℤ × ℤ)} {n : ℕ}
    (hS : S ∈ planarPolyominoes n) (hT : T ∈ planarPolyominoes n)
    (t : ℤ × ℤ) (h : S.image (· + t) = T) : S = T := by
  obtain ⟨_, hS₀, hSmin, _⟩ := mem_planarPolyominoes.mp hS
  obtain ⟨_, hT₀, hTmin, _⟩ := mem_planarPolyominoes.mp hT
  have ht := hTmin t (by rw [← h]; exact Finset.mem_image.mpr ⟨0, hS₀, zero_add _⟩)
  rw [← h] at hT₀
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hT₀
  have hx := hSmin a ha
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [Prod.Lex.toLex_le_toLex, Prod.fst_zero, Prod.snd_zero, Prod.fst_add,
    Prod.snd_add] at ht hx he₁ he₂
  have ht₀ : t = 0 := Prod.ext (by change t.1 = 0; omega) (by change t.2 = 0; omega)
  simpa [ht₀] using h

/-- Every planar support containing `o` is recovered by translating a
single cell of its normalized representative to `o`. -/
theorem exists_planarPolyomino {S : Finset (ℤ × ℤ)} {n : ℕ} {o : ℤ × ℤ}
    (ho : o ∈ S) (hs : S.card = n)
    (hc : (integerSquareGraph.induce (S : Set (ℤ × ℤ))).Connected) :
    ∃ T ∈ planarPolyominoes n, ∃ z ∈ T, T.image (· + (o - z)) = S := by
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image toLex ⟨o, ho⟩
  let T := S.image (· + -a)
  have hmem (z) (hz : z ∈ S) : z + -a ∈ T := Finset.mem_image_of_mem _ hz
  refine ⟨T, mem_planarPolyominoes.mpr ⟨?_, ?_, ?_, ?_⟩, o + -a, hmem o ho, ?_⟩
  · exact (Finset.card_image_of_injective S (add_left_injective (-a))).trans hs
  · simpa using hmem a ha
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hm := hmin x hx
    simp only [Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_zero, Prod.snd_zero] at hm ⊢
    omega
  · let f : integerSquareGraph.induce (S : Set (ℤ × ℤ)) →g
        integerSquareGraph.induce (T : Set (ℤ × ℤ)) :=
      ⟨fun z ↦ ⟨z.val + -a, hmem z.val z.property⟩,
        fun {_ _} e ↦ (integerSquareGraph_adj_translate _ _ (-a)).mpr e⟩
    apply hc.map f
    intro z
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  · rw [show o - (o + -a) = a by abel]
    unfold T
    rw [Finset.image_image]
    simp

/-- Each translation class has at most `n` placements at a prescribed
root. The injective lift therefore incurs no seam factor for area. -/
theorem rootedTorusSupport_card_le {m : ℕ} [NeZero m] [Fact (1 < m)] [Fact (2 < m)]
    (v : TorusVertex m m) (n : ℕ) :
    Fintype.card (RootedTorusSupport v n) ≤ (planarPolyominoes n).card * n := by
  classical
  obtain ⟨encode, hinj, henc⟩ := exists_injective_torus_lift v n
  let o : ℤ × ℤ := (v.1.val, v.2.val)
  let placements (T : Finset (ℤ × ℤ)) := T.image fun z ↦ T.image (· + (o - z))
  have hcover : Finset.univ.image encode ⊆ (planarPolyominoes n).biUnion placements := by
    intro R hR
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨ho, hs, hc, _⟩ := henc S
    obtain ⟨T, ht, z, hz, he⟩ := exists_planarPolyomino ho hs hc
    exact Finset.mem_biUnion.mpr ⟨T, ht, Finset.mem_image.mpr ⟨z, hz, he⟩⟩
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _T ∈ planarPolyominoes n, n :=
      Finset.sum_le_sum fun _ hT ↦ Finset.card_image_le.trans_eq (mem_planarPolyominoes.mp hT).1
    _ = _ := by simp

/-- External Barequet–Shalah input, expressed as the eventual exponential
upper bounds for the number of translation classes. The estimate on the
planar growth constant itself is not proved here. -/
def PlanarPolyominoGrowth : Prop :=
  ∀ ρ : ℝ, 4.5252 < ρ → ∀ᶠ n : ℕ in atTop, ((planarPolyominoes n).card : ℝ) ≤ ρ ^ n

/-- Enlarge the constant on the finite initial segment, uniformly in
the torus and the root. -/
theorem PlanarPolyominoGrowth.uniform (h : PlanarPolyominoGrowth) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (planarPolyominoes n).card * areaWeight n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h 4.526 (by norm_num))
  let f (n : ℕ) := (planarPolyominoes n).card * areaWeight n
  obtain ⟨D, hD⟩ := ((Set.finite_Iio N).image f).bddAbove
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact le_trans (hD ⟨n, hn, rfl⟩) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [areaWeight, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (hN n hn)

/-- The planar growth estimate implies the area input for the torus
interpolation in `bias:prop:partialsix`, with seam constant one. -/
theorem areaCount_of_planar_growth (h : PlanarPolyominoGrowth) : AreaCount := by
  obtain ⟨C, hC, hbound⟩ := h.uniform
  refine ⟨C, 1, hC, le_rfl, ?_⟩
  intro m _ _ _ _ v n
  have hcard : (Fintype.card (RootedTorusSupport v n) : ℝ) ≤
      (planarPolyominoes n).card * (n : ℝ) := by
    exact_mod_cast rootedTorusSupport_card_le v n
  have hn : (n : ℝ) ≤ contourPrefactor n := by
    unfold contourPrefactor
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hterm (S : RootedTorusSupport v n) :
      countTerm (fun i _ _ ↦ areaWeight i) S.val = areaWeight n := by
    simp only [countTerm, S.property.2.1]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, countScale,
    Real.one_rpow, one_pow, mul_one]
  refine (mul_le_mul_of_nonneg_right hcard (show 0 ≤ areaWeight n by
    unfold areaWeight; positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (hbound n) hn (Nat.cast_nonneg _) hC.le

end PEPSProofs.BiasConstant
