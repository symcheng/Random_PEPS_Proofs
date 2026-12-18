import PEPSProofs.CheckerboardWardPrices
import PEPSProofs.CheckerboardCurvatureCertificate

/-! Weighted moments in the centered singleton calculation, following
fd:eq:checker6emptysite. The two purities can come from the same draw. -/

open MeasureTheory Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  {w : J → Ω → ℝ}

/-- Weighted, unnormalized sum over the same histories as the cut. -/
structure CbCurveBound (μ : Measure Ω) (w f : J → Ω → ℝ) (a : ℝ) : Prop where
  integrable : ∀ j, Integrable (fun z ↦ f j z * w j z) μ
  bound : cbWardMass μ (fun j z ↦ f j z * w j z) ≤ a * cbWardMass μ w

variable {f g : J → Ω → ℝ} {a b : ℝ}

theorem CbCurveBound.add (hf : CbCurveBound μ w f a) (hg : CbCurveBound μ w g b) :
    CbCurveBound μ w (fun j z ↦ f j z + g j z) (a + b) := by
  have hi (j) := (hf.integrable j).add (hg.integrable j)
  constructor
  · intro j
    simp only [add_mul]
    exact hi j
  simp only [add_mul, cbWardMass]
  simp_rw [integral_add (hf.integrable _) (hg.integrable _)]
  rw [sum_add_distrib]
  exact add_le_add hf.bound hg.bound

theorem CbCurveBound.scale (hf : CbCurveBound μ w f a) {r : ℝ} (hr : 0 ≤ r) :
    CbCurveBound μ w (fun j z ↦ r * f j z) (r * a) := by
  constructor
  · intro j
    simp only [mul_assoc]
    exact (hf.integrable j).const_mul r
  simp only [cbWardMass, mul_assoc, integral_const_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hf.bound hr

theorem CbCurveBound.sum {I : Type*} {F : I → J → Ω → ℝ} {A : I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, CbCurveBound μ w (F i) (A i)) :
    CbCurveBound μ w (fun j z ↦ ∑ i ∈ s, F i j z) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp
    · simp [cbWardMass]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk ↦ h k (mem_insert_of_mem hk))

theorem CbCurveBound.mono (hg : CbCurveBound μ w g a)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    (hm : ∀ j, Measurable (f j)) (hle : ∀ j z, 0 ≤ f j z ∧ f j z ≤ g j z) :
    CbCurveBound μ w f a := by
  have hi (j) : Integrable (fun z ↦ f j z * w j z) μ := by
    refine (hg.integrable j).mono' ((hm j).aestronglyMeasurable.mul
      (hw j).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hle j z).1 (h₀ j z))]
    exact mul_le_mul_of_nonneg_right (hle j z).2 (h₀ j z)
  refine ⟨hi, le_trans ?_ hg.bound⟩
  exact sum_le_sum fun j _ ↦ integral_mono (hi j) (hg.integrable j)
    fun z ↦ mul_le_mul_of_nonneg_right (hle j z).2 (h₀ j z)

structure CbCurvePurity (μ : Measure Ω) (w p : J → Ω → ℝ) : Prop where
  measurable : ∀ j, Measurable (p j)
  range : ∀ j z, p j z ∈ Set.Icc (0 : ℝ) 1
  first : CbCurveBound μ w p (276 / 1000)
  second : CbCurveBound μ w (fun j z ↦ p j z ^ 2) (113 / 1000)

theorem cbCurve_purity (hw : ∀ j, Integrable (w j) μ) (hm : ∀ j, Measurable (f j))
    (hb : ∀ j z, f j z ∈ Set.Icc (0 : ℝ) 1) (h : cbWardPurityBounds μ w f) :
    CbCurvePurity μ w f := by
  have hi (j) := cbWard_signal (hw j) (hm j) (ae_of_all _ (hb j))
  exact ⟨hm, hb, ⟨fun j ↦ (hi j).1, h.1⟩, ⟨fun j ↦ (hi j).2, h.2⟩⟩

theorem CbCurveBound.mix (hf : CbCurveBound μ w f a) (hg : CbCurveBound μ w g a)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    CbCurveBound μ w (fun j z ↦ s * f j z + (1 - s) * g j z) a := by
  have h := (hf.scale hs.1).add (hg.scale (sub_nonneg.mpr hs.2))
  rwa [show s * a + (1 - s) * a = a by ring] at h

theorem CbCurvePurity.of_le_mix (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : J → Ω → ℝ}
    (hm : ∀ j, Measurable (p j))
    (hp : ∀ j z, 0 ≤ p j z ∧ p j z ≤ s * f j z + (1 - s) * g j z) :
    CbCurvePurity μ w p := by
  have h₁ := sub_nonneg.mpr hs.2
  refine ⟨hm, ?_, (hf.first.mix hg.first hs).mono hw h₀ hm hp,
    (hf.second.mix hg.second hs).mono hw h₀ (fun j ↦ (hm j).pow_const 2) ?_⟩
  · intro j z
    refine ⟨(hp j z).1, (hp j z).2.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hf.range j z).2 hs.1,
      mul_le_mul_of_nonneg_left (hg.range j z).2 h₁]
  · intro j z
    refine ⟨sq_nonneg _, (pow_le_pow_left₀ (hp j z).1 (hp j z).2 2).trans ?_⟩
    linarith only [mul_nonneg (mul_nonneg hs.1 h₁) (sq_nonneg (f j z - g j z))]

theorem CbCurvePurity.geometric (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z) :
    CbCurvePurity μ w (fun j z ↦ Real.sqrt (f j z * g j z)) := by
  refine hf.of_le_mix hg hw h₀ (s := 1 / 2) (by constructor <;> norm_num)
    (fun j ↦ ((hf.measurable j).mul (hg.measurable j)).sqrt) ?_
  intro j z
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith only [(hf.range j z).1, (hg.range j z).1]
  · linarith only [sq_nonneg (f j z - g j z)]

def cbCurveMoment (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then 276 / 1000 else 113 / 1000

theorem cbCurve_product (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    (l : List (J → Ω → ℝ)) (h : ∀ f ∈ l, CbCurvePurity μ w f) :
    CbCurveBound μ w (fun j z ↦ (l.map fun f ↦ f j z).prod) (cbCurveMoment l.length) := by
  match l with
  | [] =>
    constructor
    · simpa using hw
    · simp [cbCurveMoment, cbWardMass]
  | [f] => simpa [cbCurveMoment] using (h f (by simp)).first
  | f :: g :: rest =>
    have hf := h f (by simp)
    have hg := h g (by simp)
    let v := fun j z ↦ (rest.map fun r ↦ r j z).prod
    have ht (j) : Measurable (v j) ∧ ∀ z, v j z ∈ Set.Icc (0 : ℝ) 1 := by
      have hh : ∀ r ∈ rest, CbCurvePurity μ w r := fun r hr ↦ h r (by simp [hr])
      clear h
      unfold v
      induction rest with
      | nil => simp
      | cons r rs ih =>
        have hr := hh r (by simp)
        obtain ⟨hm, hb⟩ := ih fun q hq ↦ hh q (by simp [hq])
        simp only [List.map_cons, List.prod_cons]
        exact ⟨(hr.measurable j).mul hm, fun z ↦ ⟨mul_nonneg (hr.range j z).1 (hb z).1,
          (mul_le_of_le_one_left (hb z).1 (hr.range j z).2).trans (hb z).2⟩⟩
    change CbCurveBound μ w (fun j z ↦ f j z * (g j z * v j z)) (113 / 1000)
    refine (hf.second.mix hg.second (s := 1 / 2) (by constructor <;> norm_num)).mono hw h₀
      (fun j ↦ (hf.measurable j).mul ((hg.measurable j).mul (ht j).1)) ?_
    intro j z
    have hv := (ht j).2 z
    have hn := mul_nonneg (hf.range j z).1 (hg.range j z).1
    rw [← mul_assoc]
    exact ⟨mul_nonneg hn hv.1, (mul_le_of_le_one_right hn hv.2).trans
      (by linarith only [sq_nonneg (f j z - g j z)])⟩

theorem cbCurve_monomial (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z) (p i m : ℕ) :
    CbCurveBound μ w (fun j z ↦
      f j z ^ p * Real.sqrt (f j z * g j z) ^ i * g j z ^ m) (cbCurveMoment (p + i + m)) := by
  let t := fun j z ↦ Real.sqrt (f j z * g j z)
  have ht := hf.geometric hg hw h₀
  let l := List.replicate p f ++ List.replicate i t ++ List.replicate m g
  have h (r) (hr : r ∈ l) : CbCurvePurity μ w r := by
    simp only [l, List.mem_append, List.mem_replicate] at hr
    rcases hr with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact hf
    · exact ht
    · exact hg
  simpa only [l, t, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, List.length_append, List.length_replicate] using cbCurve_product hw h₀ l h

end PEPSProofs.ReadoutBorn
