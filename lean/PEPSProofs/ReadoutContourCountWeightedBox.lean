import PEPSProofs.ReadoutContourCountBoxCode

/-! Weighted enumeration of actual filled contours and individual holes
in a fixed rectangular box. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

noncomputable section

abbrev PolygonWord (n : ℕ) := {word : Fin (2 * n + 2) → Fin 3 // isPolygon word}

noncomputable instance (n : ℕ) : Fintype (PolygonWord n) := Fintype.ofFinite _

theorem card_polygonWord (n : ℕ) : Fintype.card (PolygonWord n) = elementaryPolygonCount n := by
  classical
  exact Fintype.card_subtype _

theorem elementaryPolygonSeries_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ elementaryPolygonSeries z :=
  tsum_nonneg (fun _ ↦ by positivity)

theorem summable_elementaryPolygonWeights {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 32) :
    Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)) := by
  have hratio₀ : 0 ≤ 9 * z ^ 2 := by positivity
  have hratio₁ : 9 * z ^ 2 < 1 := by
    have hsq := pow_le_pow_left₀ hz hz' 2
    norm_num at hsq
    linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) ?_
    ((summable_geometric_of_lt_one hratio₀ hratio₁).mul_left (9 * z ^ 4))
  intro n
  calc
    _ ≤ (3 : ℝ) ^ (2 * n + 2) * z ^ (2 * n + 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast elementaryPolygonCount_le n) (pow_nonneg hz _)
    _ = _ := by
      rw [pow_add (3 : ℝ), pow_add z, pow_mul (3 : ℝ), pow_mul z, mul_pow]
      norm_num
      ring

variable {w h : ℕ}

noncomputable instance simpleBoxRegionFintype (w h : ℕ) : Fintype (SimpleBoxRegion w h) := Fintype.ofFinite _

private def BoxPolygonCode.fiberWord (c : BoxPolygonCode w h) {n : ℕ} (hn : c.halfPerimeterExcess = n) :
    PolygonWord n := ⟨fun i ↦ c.word (Fin.cast (by rw [hn]) i), by
      cases hn
      exact c.valid⟩

private theorem BoxPolygonCode.eq_of_fiberWord {n : ℕ} {c d : BoxPolygonCode w h}
    (hc : c.halfPerimeterExcess = n) (hd : d.halfPerimeterExcess = n) (ho : c.origin = d.origin)
    (hw : c.fiberWord hc = d.fiberWord hd) : c = d := by
  obtain ⟨o, k, u, hu⟩ := c
  obtain ⟨o', l, v, hv⟩ := d
  dsimp at hc hd ho
  subst o'
  subst k
  subst l
  have he : u = v := congrArg Subtype.val hw
  subst v
  rfl

private theorem boxPolygonCode_fiber_card_le (encode : SimpleBoxRegion w h → BoxPolygonCode w h)
    (hi : Function.Injective encode) (n : ℕ) :
    ({S : SimpleBoxRegion w h | (encode S).halfPerimeterExcess = n} : Finset _).card ≤
      Fintype.card (DualCorner w h) * elementaryPolygonCount n := by
  classical
  let fiber : Finset (SimpleBoxRegion w h) := Finset.univ.filter fun S ↦ (encode S).halfPerimeterExcess = n
  let prop (S : fiber) : (encode S.val).halfPerimeterExcess = n := (Finset.mem_filter.mp S.property).2
  let f (S : fiber) : DualCorner w h × PolygonWord n := ((encode S.val).origin, (encode S.val).fiberWord (prop S))
  have hf : Function.Injective f := by
    intro S T he
    apply Subtype.ext
    exact hi (BoxPolygonCode.eq_of_fiberWord (prop S) (prop T) (congrArg Prod.fst he) (congrArg Prod.snd he))
  calc
    _ = Fintype.card fiber := (Fintype.card_coe fiber).symm
    _ ≤ Fintype.card (DualCorner w h × PolygonWord n) := Fintype.card_le_of_injective f hf
    _ = _ := by rw [Fintype.card_prod, card_polygonWord]

/-- Each pointed polygon is counted once for every possible origin in the
box. This bounds the perimeter-weighted sum of actual connected regions
with connected exterior, including the filled shape and any single hole. -/
theorem weighted_simpleBoxRegion_le_of_summable {z : ℝ} (hz : 0 ≤ z)
    (hs : Summable (fun n : ℕ ↦ (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4))) :
    ∑ S : SimpleBoxRegion w h, z ^ boxPerimeter S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z := by
  classical
  obtain ⟨encode, hi, hp⟩ := exists_injective_boxPolygonCode (w := w) (h := h)
  let g (S : SimpleBoxRegion w h) := (encode S).halfPerimeterExcess
  let ks : Finset ℕ := Finset.univ.image g
  let a (n : ℕ) := (elementaryPolygonCount n : ℝ) * z ^ (2 * n + 4)
  simp only [hp]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ks) (g := g)
    (fun S hS ↦ Finset.mem_image_of_mem g hS)]
  calc
    _ ≤ ∑ n ∈ ks, (Fintype.card (DualCorner w h) : ℝ) * a n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      calc
        _ = ((Finset.univ.filter fun S ↦ g S = n).card : ℝ) * z ^ (2 * n + 4) := by
          calc
            _ = ∑ _ ∈ Finset.univ.filter (fun S ↦ g S = n), z ^ (2 * n + 4) := by
              exact Finset.sum_congr rfl fun S hS ↦ by
                rw [show (encode S).halfPerimeterExcess = n from (Finset.mem_filter.mp hS).2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          rw [show (Fintype.card (DualCorner w h) : ℝ) * a n =
              ((Fintype.card (DualCorner w h) * elementaryPolygonCount n : ℕ) : ℝ) * z ^ (2 * n + 4) by
            simp [a, mul_assoc]]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast boxPolygonCode_fiber_card_le encode hi n) (pow_nonneg hz _)
    _ = (Fintype.card (DualCorner w h) : ℝ) * ∑ n ∈ ks, a n := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum ks (fun n _ ↦ by dsimp only [a]; positivity))
      (by positivity)

theorem weighted_simpleBoxRegion_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 32) :
    ∑ S : SimpleBoxRegion w h, z ^ boxPerimeter S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z :=
  weighted_simpleBoxRegion_le_of_summable hz (summable_elementaryPolygonWeights hz hz')

end

end PEPSProofs.ReadoutBorn
