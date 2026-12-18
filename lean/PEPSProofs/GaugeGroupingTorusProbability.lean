import PEPSProofs.GaugeGroupingCut
import PEPSProofs.GaugeGroupingGlobalSign
import PEPSProofs.GaugeGroupingPacking
import PEPSProofs.GaugeGroupingAsymptotic
import PEPSProofs.TorusSmall

/-! From the pointwise certificate on a good rectangle to the uniform torus sign. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory Filter
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology

namespace PEPSProofs.GaugeGrouping

variable {L h w p D B : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

abbrev TorusGaugeSample (L p D : ℕ) [NeZero L] := Sample (TorusVertex L L × TorusEntry p D)

abbrev TorusGauge (L D : ℕ) [NeZero L] [Fact (1 < L)] :=
  Edge (torusGraph L L) → (Matrix (Fin D) (Fin D) ℂ)ˣ

/-- The Gaussian entries in the TNLean half-edge coordinates. -/
noncomputable def torusGaugeTensor (x : TorusGaugeSample L p D) (v : TorusVertex L L)
    (a : IncidentEdge (torusGraph L L) v → Fin D) (s : Fin p) : ℂ :=
  coordinate (v, s, nativeTorusSiteIndexEquiv v a) x

/-- The site set belonging to a rectangle of the fixed disjoint packing. -/
def packedTorusRegion (j : RectangleIndex L h w) : Finset (TorusVertex L L) :=
  Finset.univ.map ⟨fun z : RectangleSite h w ↦ torusRectanglePacking L h w (j, z),
    fun _ _ e ↦ congrArg Prod.snd ((torusRectanglePacking L h w).injective e)⟩

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem packedTorusRegion_pairwiseDisjoint :
    Pairwise (fun i j : RectangleIndex L h w ↦ Disjoint (packedTorusRegion i) (packedTorusRegion j)) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun v hi hj ↦ ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hj
  exact hij (congrArg Prod.fst ((torusRectanglePacking L h w).injective (ha.trans hb.symm)))

/-- The actual crossing bonds of the partition, on the same native labelled graph. -/
noncomputable def torusCrossingBonds {Labels : Type*} (block : TorusVertex L L → Labels) :
    Finset (Edge (torusGraph L L)) := by
  classical
  exact Finset.univ.filter fun e ↦ block e.1.1 ≠ block e.1.2

/-- The real grouped sign after contracting the blocks and resolving the crossing bonds. -/
noncomputable def torusRealGroupedSign {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) : ℝ :=
  let T := torusCrossingBonds block
  let A := torusGaugeTensor x
  (∑ j : (e : T) → Fin D, ∑ j' : (e : T) → Fin D,
      (groupedWeight (nativeGaugeAmplitude G T A) j j').re) /
    (∑ j : (e : T) → Fin D, ∑ j' : (e : T) → Fin D,
      |(groupedWeight (nativeGaugeAmplitude G T A) j j').re|)

/-- The local mathematical claim supplied by the three-wire reference rectangle. -/
def HasTorusRectangleGaugeGap {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) (j : RectangleIndex L h w) : Prop :=
  let R := packedTorusRegion j
  let A := torusGaugeTensor x
  ∃ b : Fin 3 ↪ Edge (torusGraph L L),
    (∀ u, (b u).1.1 ∈ R ∧ (b u).1.2 ∈ R) ∧
    (∀ u, b u ∈ torusCrossingBonds block) ∧
    (2 : ℂ) • ((regionalPhysicalMatrix R (fun _ ↦ 1) A)ᴴ *
        regionalPhysicalMatrix R (fun _ ↦ 1) A) ≤
      ∑ z, (regionalPhysicalMatrix R (wireRecordProjectors b G z) A)ᴴ *
        regionalPhysicalMatrix R (wireRecordProjectors b G z) A

/-- Every good rectangle contributes its factor of two to the same grouped sign. -/
theorem torusRealGroupedSign_le_exp_of_goodCount {Labels : Type*}
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (x : TorusGaugeSample L p D) (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (hgap : ∀ j, x ∈ torusRectangleGoodEvent L h w p D reference u j →
      HasTorusRectangleGaugeGap x block G j) :
    torusRealGroupedSign x block G ≤
      Real.exp (-(torusGoodRectangleCount L h w p D reference u x) * Real.log 2) := by
  classical
  let good := Finset.univ.filter fun j ↦ x ∈ torusRectangleGoodEvent L h w p D reference u j
  let site (i : Fin good.card) : RectangleIndex L h w := (good.equivFin.symm i).val
  let R (i : Fin good.card) := packedTorusRegion (site i)
  have hinj : Function.Injective site := fun _ _ e ↦ good.equivFin.symm.injective (Subtype.ext e)
  have hdis : Pairwise fun i j ↦ Disjoint (R i) (R j) :=
    fun _ _ e ↦ packedTorusRegion_pairwiseDisjoint (hinj.ne e)
  have hcert (i : Fin good.card) : HasTorusRectangleGaugeGap x block G (site i) :=
    hgap (site i) (Finset.mem_filter.mp (good.equivFin.symm i).property).2
  choose b hb hcross hgram using hcert
  let bonds : Fin good.card × Fin 3 ↪ Edge (torusGraph L L) :=
    ⟨fun z ↦ b z.1 z.2, by
      rintro ⟨i, z⟩ ⟨i', z'⟩ e
      change b i z = b i' z' at e
      have hi : i = i' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) (hb i z).1 (e ▸ (hb i' z').1)
      subst i'
      exact Prod.ext rfl ((b i).injective e)⟩
  let T := torusCrossingBonds block
  have hT : Finset.univ.map bonds ⊆ T := by
    intro e he
    obtain ⟨⟨i, z⟩, _, rfl⟩ := Finset.mem_map.mp he
    exact hcross i z
  have hsign : torusRealGroupedSign x block G ≤ ((2 : ℝ) ^ good.card)⁻¹ := by
    unfold torusRealGroupedSign
    apply nativeGaugeRealSign_le_inv_pow_of_regions R hdis bonds hb G T hT
    intro i
    have he z : rectangleRecordProjectors bonds G i z = wireRecordProjectors (b i) G z :=
      rectangleRecordProjectors_eq_wire (fun _ ↦ rfl) G z
    simp_rw [he]
    exact hgram i
  have hcount : torusGoodRectangleCount L h w p D reference u x = good.card := by
    simp [torusGoodRectangleCount, goodIndicator, Set.indicator, good, Finset.sum_boole]
  rw [hcount]
  calc
    _ ≤ ((2 : ℝ) ^ good.card)⁻¹ := hsign
    _ = (Real.exp (Real.log 2) ^ good.card)⁻¹ := by rw [Real.exp_log (by norm_num)]
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_neg, neg_mul]

/-- The lower bound on the probability of one good rectangle. -/
noncomputable def rectangleGoodMassLower (p D h w : ℕ) (u : ℝ) : ℝ :=
  (u ^ 2 / 100) ^ (p * D ^ 4 * h * w)

/-- Half the deterministic lower bound on the mean count of good rectangles. -/
noncomputable def torusGaugeCountCutoff (L h w p D : ℕ) (u : ℝ) : ℝ :=
  rectangleGoodMassLower p D h w u * packedRectangleCount L h w / 2

/-- The local certificate for all admissible partitions and all invertible gauges. -/
def TorusGaugeRectanglesValid (Labels : Type*) (B : ℕ)
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ) : Prop :=
  ∀ (x : TorusGaugeSample L p D) (block : TorusVertex L L → Labels),
    BlockComponentsBounded (torusGraph L L) block B →
    ∀ (G : TorusGauge L D) (j : RectangleIndex L h w),
      x ∈ torusRectangleGoodEvent L h w p D reference u j → HasTorusRectangleGaugeGap x block G j

/-- A sign violation means that some admissible partition and gauge exceed the threshold. -/
def torusLargeSignEvent (Labels : Type*) (B : ℕ) (v : ℝ) : Set (TorusGaugeSample L p D) :=
  {x | ∃ (block : TorusVertex L L → Labels) (G : TorusGauge L D),
    BlockComponentsBounded (torusGraph L L) block B ∧ v < torusRealGroupedSign x block G}

/-- The rectangle certificate gives the exponentially small simultaneous failure bound
under the original Gaussian law. The event is controlled by a measurable count event. -/
theorem torusLargeSignEvent_measure_le_of_local (Labels : Type*)
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (href : ∀ j i, ‖reference j i‖ ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hcert : TorusGaugeRectanglesValid Labels B reference u) :
    let g := torusGaugeCountCutoff L h w p D u
    (law (TorusVertex L L × TorusEntry p D)).real
      (torusLargeSignEvent Labels B (Real.exp (-g * Real.log 2))) ≤ Real.exp (-g / 4) := by
  intro g
  let tail : Set (TorusGaugeSample L p D) :=
    {x | torusGoodRectangleCount L h w p D reference u x ≤ g}
  have hsubset : torusLargeSignEvent Labels B (Real.exp (-g * Real.log 2)) ⊆ tail := by
    rintro x ⟨block, G, hB, hbad⟩
    have hsign := torusRealGroupedSign_le_exp_of_goodCount reference u x block G (hcert x block hB G)
    by_contra hcount
    have hg : g < torusGoodRectangleCount L h w p D reference u x := lt_of_not_ge hcount
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hg.le) (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))))
    exact (not_lt_of_ge (hsign.trans hexp)) hbad
  refine (measureReal_mono hsubset).trans ?_
  have htail := torusGoodRectangleCount_lower_tail L h w p D reference u href hu hu₁
  norm_num [tail, g, torusGaugeCountCutoff, packedRectangleCount, rectangleGoodMassLower,
    Nat.mul_comm (L / h) (L / w), div_div, neg_div] at htail ⊢
  exact htail

/-- Explicit fixed-width rates. Their constants are independent of the torus side. -/
theorem torusLargeSignEvent_measure_le_fixedWidth_of_local (Labels : Type*)
    (reference : RectangleIndex L h w → RectangleSite h w × TorusEntry p D → ℂ) (u : ℝ)
    (href : ∀ j i, ‖reference j i‖ ≤ 1) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hh : 0 < h) (hw : 0 < w) (hfit : h ≤ L) (wfit : w ≤ L)
    (hcert : TorusGaugeRectanglesValid Labels B reference u) :
    let a := rectangleGoodMassLower p D h w u / (8 * (h : ℝ) * w)
    0 < a * Real.log 2 ∧ 0 < a / 4 ∧
      (law (TorusVertex L L × TorusEntry p D)).real
          (torusLargeSignEvent Labels B (Real.exp (-(a * Real.log 2) * (L : ℝ) ^ 2))) ≤
        Real.exp (-(a / 4) * (L : ℝ) ^ 2) := by
  intro a
  let mass := rectangleGoodMassLower p D h w u
  have hmass : 0 < mass := by unfold mass rectangleGoodMassLower; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨mul_pos ha hlog, by positivity, ?_⟩
  let g := torusGaugeCountCutoff L h w p D u
  have hcut : a * (L : ℝ) ^ 2 ≤ g := calc
    _ = mass * ((L : ℝ) ^ 2 / (4 * h * w)) / 2 := by
      dsimp [a, mass]
      have hh' : (0 : ℝ) < h := by exact_mod_cast hh
      have hw' : (0 : ℝ) < w := by exact_mod_cast hw
      field_simp [hh'.ne', hw'.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (packedRectangleCount_lower L h w hh hw hfit wfit) hmass.le)
      (by norm_num)
  have hthreshold : Real.exp (-g * Real.log 2) ≤ Real.exp (-(a * Real.log 2) * (L : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    have hx := mul_le_mul_of_nonneg_right hcut hlog.le
    nlinarith only [hx]
  have hsubset : torusLargeSignEvent (L := L) (p := p) (D := D) Labels B
        (Real.exp (-(a * Real.log 2) * (L : ℝ) ^ 2)) ⊆
      torusLargeSignEvent Labels B (Real.exp (-g * Real.log 2)) := by
    rintro x ⟨block, G, hB, hbad⟩
    exact ⟨block, G, hB, hthreshold.trans_lt hbad⟩
  refine (measureReal_mono hsubset).trans ((torusLargeSignEvent_measure_le_of_local Labels
    reference u href hu.le hu₁ hcert).trans ?_)
  rw [Real.exp_le_exp]
  linarith only [hcut]

/-- The triangle inequality bounds the grouped average sign by one for every input. -/
theorem torusRealGroupedSign_le_one {Labels : Type*} (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) : torusRealGroupedSign x block G ≤ 1 := by
  let T := torusCrossingBonds block
  let A := torusGaugeTensor x
  let weight := fun (j j' : (e : T) → Fin D) ↦ (groupedWeight (nativeGaugeAmplitude G T A) j j').re
  let total := ∑ j, ∑ j', |weight j j'|
  change (∑ j, ∑ j', weight j j') / total ≤ 1
  have htotal : 0 ≤ total := by dsimp [total]; positivity
  rcases htotal.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · apply (div_le_iff₀ hpos).mpr
    simp only [one_mul, total]
    exact Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun j' _ ↦ le_abs_self (weight j j')))

/-- The witness event is the paper's supremum event at every nonnegative threshold. -/
theorem torusLargeSignEvent_eq_sSup (Labels : Type*) (B : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    torusLargeSignEvent (L := L) (p := p) (D := D) Labels B v =
      {x | v < sSup {s | ∃ (block : TorusVertex L L → Labels) (G : TorusGauge L D),
        BlockComponentsBounded (torusGraph L L) block B ∧ s = torusRealGroupedSign x block G}} := by
  ext x
  let S : Set ℝ := {s | ∃ (block : TorusVertex L L → Labels) (G : TorusGauge L D),
    BlockComponentsBounded (torusGraph L L) block B ∧ s = torusRealGroupedSign x block G}
  have hbounded : BddAbove S := ⟨1, by
    rintro _ ⟨block, G, _, rfl⟩
    exact torusRealGroupedSign_le_one x block G⟩
  change (∃ (block : TorusVertex L L → Labels) (G : TorusGauge L D),
    BlockComponentsBounded (torusGraph L L) block B ∧ v < torusRealGroupedSign x block G) ↔ v < sSup S
  constructor
  · rintro ⟨block, G, hB, hgt⟩
    exact hgt.trans_le (le_csSup hbounded (show torusRealGroupedSign x block G ∈ S from
      ⟨block, G, hB, rfl⟩))
  · intro hsup
    by_contra hbad
    by_cases hS : S.Nonempty
    · apply (not_le_of_gt hsup)
      apply csSup_le hS
      rintro _ ⟨block, G, hB, rfl⟩
      exact le_of_not_gt (fun hgt ↦ hbad ⟨block, G, hB, hgt⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty] at hsup
      exact (not_lt_of_ge hv) hsup

private theorem isOpen_torusRealGroupedSign_gt {Labels : Type*} (block : TorusVertex L L → Labels)
    (G : TorusGauge L D) {v : ℝ} (hv : 0 ≤ v) :
    IsOpen {x : TorusGaugeSample L p D | v < torusRealGroupedSign x block G} := by
  let T := torusCrossingBonds block
  let weight (j j' : (e : T) → Fin D) (x : TorusGaugeSample L p D) :=
    (groupedWeight (nativeGaugeAmplitude G T (torusGaugeTensor x)) j j').re
  let numerator (x : TorusGaugeSample L p D) := ∑ j, ∑ j', weight j j' x
  let denominator (x : TorusGaugeSample L p D) := ∑ j, ∑ j', |weight j j' x|
  have he : {x : TorusGaugeSample L p D | v < torusRealGroupedSign x block G} =
      {x | v * denominator x < numerator x} := by
    ext x
    change v < numerator x / denominator x ↔ v * denominator x < numerator x
    have hz : 0 ≤ denominator x := by unfold denominator; positivity
    rcases hz.eq_or_lt with hzero | hpos
    · rw [← hzero, div_zero, mul_zero]
      have hn : numerator x ≤ denominator x :=
        Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun j' _ ↦ le_abs_self (weight j j' x)))
      rw [← hzero] at hn
      simp [not_lt_of_ge hv, not_lt_of_ge hn]
    · exact lt_div_iff₀ hpos
  rw [he]
  have ht (z : TorusVertex L L) (a : IncidentEdge (torusGraph L L) z → Fin D) (s : Fin p) :
      Continuous (fun x : TorusGaugeSample L p D ↦ torusGaugeTensor x z a s) := by
    simp only [torusGaugeTensor, coordinate_apply]
    fun_prop
  have hamp (j : (e : T) → Fin D) (σ : TorusVertex L L → Fin p) :
      Continuous (fun x : TorusGaugeSample L p D ↦ nativeGaugeAmplitude G T (torusGaugeTensor x) j σ) := by
    unfold nativeGaugeAmplitude graphInsertedBondNetwork
    fun_prop
  have hw (j j' : (e : T) → Fin D) : Continuous (weight j j') := by
    unfold weight groupedWeight
    fun_prop
  exact isOpen_lt (by unfold denominator; fun_prop) (by unfold numerator; fun_prop)

/-- The simultaneous sign violation event is open at every nonnegative threshold. -/
theorem isOpen_torusLargeSignEvent (Labels : Type*) (B : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    IsOpen (torusLargeSignEvent (L := L) (p := p) (D := D) Labels B v) := by
  let admissible := {block : TorusVertex L L → Labels // BlockComponentsBounded (torusGraph L L) block B}
  have he : torusLargeSignEvent (L := L) (p := p) (D := D) Labels B v =
      ⋃ (block : admissible) (G : TorusGauge L D), {x | v < torusRealGroupedSign x block.val G} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, torusLargeSignEvent]
    exact ⟨fun ⟨block, G, hB, h⟩ ↦ ⟨⟨block, hB⟩, G, h⟩,
      fun ⟨block, G, h⟩ ↦ ⟨block.val, G, block.property, h⟩⟩
  rw [he]
  exact isOpen_iUnion fun block ↦ isOpen_iUnion fun G ↦ isOpen_torusRealGroupedSign_gt block.val G hv

private theorem rectangleGoodMassLower_div_width (p D h w : ℕ) (hw : 0 < w) {a : ℝ} (ha : 0 < a) :
    rectangleGoodMassLower p D h w (a / w) =
      Real.exp (-(p * (D : ℝ) ^ 4 * h) * w * (2 * Real.log w + (Real.log 100 - 2 * Real.log a))) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  let v := (a / (w : ℝ)) ^ 2 / 100
  have hv : 0 < v := by dsimp [v]; positivity
  change v ^ _ = _
  calc
    _ = Real.exp (Real.log v) ^ (p * D ^ 4 * h * w) := by rw [Real.exp_log hv]
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [v]
      rw [Real.log_div (by positivity : (a / (w : ℝ)) ^ 2 ≠ 0) (by norm_num), Real.log_pow,
        Real.log_div ha.ne' hw'.ne']
      push_cast
      ring

private theorem packedRectangleCount_sqrt_bounds (n h w : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hw : 0 < w)
    (hfit : h ≤ Nat.sqrt n) (wfit : w ≤ Nat.sqrt n) :
    (n : ℝ) / (16 * h * w) ≤ packedRectangleCount (Nat.sqrt n) h w ∧
      (packedRectangleCount (Nat.sqrt n) h w : ℝ) ≤ n := by
  let L := Nat.sqrt n
  have hL : 1 ≤ L := Nat.le_sqrt'.mpr (by simpa using hn)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnL : (n : ℝ) < ((L : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hsquare : ((L : ℝ) + 1) ^ 2 ≤ (2 * (L : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hn4 : (n : ℝ) / 4 ≤ (L : ℝ) ^ 2 := by nlinarith only [hnL, hsquare]
  constructor
  · calc
      _ = ((n : ℝ) / 4) / (4 * h * w) := by
        rw [div_div]
        congr 1
        ring
      _ ≤ (L : ℝ) ^ 2 / (4 * h * w) := div_le_div_of_nonneg_right hn4 (by positivity)
      _ ≤ _ := packedRectangleCount_lower L h w hh hw hfit wfit
  · exact_mod_cast (Nat.mul_le_mul (Nat.div_le_self L h) (Nat.div_le_self L w)).trans (Nat.sqrt_le n)

/-- For square volume `n = L²`, this is exactly the deterministic `gₙ` of the
torus probability bound. The logarithmic limit states `gₙ = n ^ (1 - o(1))`. -/
theorem torusGaugeCountCutoff_log_growth (p D h : ℕ) (hh : 0 < h)
    (w : ℕ → ℕ) (h₁ : ∀ᶠ n in atTop, 1 ≤ w n) {a : ℝ} (ha : 0 < a)
    (hsmall : Tendsto (fun n : ℕ ↦ (w n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (torusGaugeCountCutoff (Nat.sqrt n) h (w n) p D (a / w n)) /
      Real.log n) atTop (𝓝 1) := by
  let m := fun n ↦ (packedRectangleCount (Nat.sqrt n) h (w n) : ℝ)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hwidth := width_fits_sqrt w h₁ hsmall
  have hpack : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((16 * (h : ℝ)) * w n) ≤ m n ∧ m n ≤ n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (h ^ 2), hwidth, h₁]
      with n hn hnH hw hpos
    exact packedRectangleCount_sqrt_bounds n h (w n) hn hh (zero_lt_one.trans_le hpos)
      (Nat.le_sqrt'.mpr hnH) hw
  have h₁' : ∀ᶠ n in atTop, (1 : ℝ) ≤ w n := h₁.mono fun _ hx ↦ by exact_mod_cast hx
  have hlim := log_expectedGoodCount_div_log_tendsto_one (fun n ↦ w n) m (p * (D : ℝ) ^ 4 * h)
    (Real.log 100 - 2 * Real.log a) (16 * h) (by positivity) h₁' hsmall hpack
  refine hlim.congr' (h₁.mono fun n hw ↦ ?_)
  simp only [torusGaugeCountCutoff, rectangleGoodMassLower_div_width p D h (w n)
    (zero_lt_one.trans_le hw) ha, m]

/-- The growing-budget probability bound and its exponent, using the local certificate
on the actual packed rectangles at side `L`. The width is the budget plus a fixed overhead. -/
theorem torusLargeSignEvent_measure_le_growingBudget_of_local (Labels : Type*)
    (budget : ℕ → ℕ) (overhead : ℕ) (hoverhead : 0 < overhead) (hh : 0 < h)
    (hsmall : Tendsto (fun n : ℕ ↦ (budget n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (reference : RectangleIndex L h (budget (L ^ 2) + overhead) →
      RectangleSite h (budget (L ^ 2) + overhead) × TorusEntry p D → ℂ)
    (href : ∀ j i, ‖reference j i‖ ≤ 1)
    (hcert : TorusGaugeRectanglesValid Labels (budget (L ^ 2)) reference
      (a / ((budget (L ^ 2) + overhead : ℕ) : ℝ))) :
    let w := fun n ↦ budget n + overhead
    let g := fun n ↦ torusGaugeCountCutoff (Nat.sqrt n) h (w n) p D (a / w n)
    Tendsto (fun n : ℕ ↦ Real.log (g n) / Real.log n) atTop (𝓝 1) ∧
      1 - Real.exp (-(g (L ^ 2)) / 4) ≤ (law (TorusVertex L L × TorusEntry p D)).real
        (torusLargeSignEvent Labels (budget (L ^ 2)) ((2 : ℝ) ^ (-(g (L ^ 2)))))ᶜ := by
  intro w g
  have hw (n : ℕ) : 1 ≤ w n := by dsimp [w]; omega
  refine ⟨torusGaugeCountCutoff_log_growth p D h hh w (Eventually.of_forall hw) ha
    (width_add_const_small budget overhead hsmall), ?_⟩
  have hw' : (1 : ℝ) ≤ w (L ^ 2) := by exact_mod_cast hw (L ^ 2)
  have hwpos : (0 : ℝ) < w (L ^ 2) := zero_lt_one.trans_le hw'
  have hrad : 0 ≤ a / (w (L ^ 2) : ℝ) := div_nonneg ha.le hwpos.le
  have hrad₁ : a / (w (L ^ 2) : ℝ) ≤ 1 := (div_le_one₀ hwpos).mpr (ha₁.trans hw')
  have hprob := torusLargeSignEvent_measure_le_of_local Labels reference _ href hrad hrad₁ hcert
  have hscale : g (L ^ 2) = torusGaugeCountCutoff L h (w (L ^ 2)) p D (a / w (L ^ 2)) := by
    dsimp [g]
    rw [Nat.sqrt_eq']
  rw [measureReal_compl (isOpen_torusLargeSignEvent Labels _ (by positivity)).measurableSet, probReal_univ]
  apply sub_le_sub_left
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), mul_comm, hscale]
  exact hprob

end PEPSProofs.GaugeGrouping
