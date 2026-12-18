import PEPSProofs.CheckerboardSevenBondPlacement

/-! One packing bound per translation and orientation. Only active starting windows pay an initial cost. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow

variable {h : ℕ} (p : StripKernel h) (he : 2 ∣ L) (phase : ZMod 2) (d : Bool)

def seam (K : ℝ) (S : Finset TV) (x : TV) :=
  if x ∈ readoutEightActiveWindows S then -K else 0

def siteLog (x : TV) (S : Finset TV) :=
  stripLog p (whiteSite he phase x) (CheckerboardNine.oriented S (facing d) x)

def rowLog (K : ℝ) (a : TV) (r : ℕ) (S : Finset TV) :=
  seam K S (stripPos d a r 0) +
    ∑ k ∈ Finset.range L, h * siteLog p he phase d (stripPos d a r k) S

def packingLog (K : ℝ) (a : TV) (S : Finset TV) :=
  ∑ j ∈ Finset.range (L / h + 1), rowLog p he phase d K a (h*j) S

omit [Fact (2 < L)] in
theorem oriented_free (S : Finset TV) (x : TV) (hx : x ∉ readoutEightActiveWindows S) :
    CheckerboardNine.oriented S (facing d) x = (fun _ ↦ 2) := by
  rw [CheckerboardNine.oriented, readoutEight_torusWord_eq_free_of_not_active S x hx]
  rfl

omit [Fact (2 < L)] in
theorem realize_row {K : ℝ} (hb : KernelBudget p K) (a v : TV) (n r : ℕ) :
    Realizable (follows (fun (S : RootedTorusSupport v n) k ↦
      compatibleSet (stripObs h d a r S.val k)) 0 L)
      (fun S ↦ rowLog p he phase d K a r S.val) := by
  convert realize_strip p (fun (S : RootedTorusSupport v n) ↦ stripObs h d a r S.val)
    (fun S k ↦ CheckerboardNine.oriented S.val (facing d) (stripPos d a r k))
    (fun k ↦ whiteSite he phase (stripPos d a r k))
    (strip_alternates he phase d a r)
    (fun S ↦ strip_observe p.height.2 d a r S.val) hb
    (fun S ↦ stripPos d a r 0 ∈ readoutEightActiveWindows S.val)
    (fun S ↦ oriented_free d S.val _) L using 1
  funext S
  unfold rowLog seam siteLog
  split_ifs <;> rfl

omit [Fact (2 < L)] in
theorem packing_sum {K : ℝ} (hb : KernelBudget p K) (a v : TV) (n : ℕ) :
    ∑ S : RootedTorusSupport v n, Real.exp (packingLog p he phase d K a S.val) ≤ 1 := by
  have ht := realize_family
    (fun j ↦ follows (fun (S : RootedTorusSupport v n) k ↦
      compatibleSet (stripObs h d a (h*j) S.val k)) 0 L)
    (fun j (S : RootedTorusSupport v n) ↦ rowLog p he phase d K a (h*j) S.val)
    (fun j ↦ realize_row p he phase d hb a v n (h*j)) (Finset.range (L / h + 1))
  exact realizable_sum ht (fun _ _ _ ↦ strips_unique p.height.1)

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem strip_translate (d : Bool) (r k : ℕ) (g : TV → ℝ) :
    ∑ a : TV, g (stripPos d a r k) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.addRight (axes d ((k : ZMod L), -(r : ZMod L)))) g

omit [Fact (2 < L)] in
theorem row_total (K : ℝ) (r : ℕ) (S : Finset TV) :
    ∑ a, rowLog p he phase d K a r S =
      (∑ x, seam K S x) + L * (h * ∑ x, siteLog p he phase d x S) := by
  unfold rowLog
  rw [Finset.sum_add_distrib, strip_translate, Finset.sum_comm]
  congr 1
  simp only [← Finset.mul_sum, strip_translate d r _ (fun x ↦ siteLog p he phase d x S),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

omit [Fact (2 < L)] in
theorem packing_total (K : ℝ) (S : Finset TV) :
    ∑ a, packingLog p he phase d K a S =
      ((L / h + 1 : ℕ) : ℝ) * ((∑ x, seam K S x) + L * (h * ∑ x, siteLog p he phase d x S)) := by
  unfold packingLog
  rw [Finset.sum_comm]
  simp only [row_total, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [Fact (2 < L)] in
theorem seam_le_log {K : ℝ} (hb : KernelBudget p K) (S : Finset TV) :
    ∑ x, seam K S x ≤ ∑ x, siteLog p he phase d x S := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  unfold seam siteLog
  split
  · exact hb.floor _ _
  · rename_i hx
    rw [oriented_free d S x hx, stripLog_free]

omit [Fact (2 < L)] in
theorem seam_lower {K : ℝ} (hk : 0 ≤ K) (S : Finset TV) :
    -(25 * K * S.card) ≤ ∑ x, seam K S x := by
  have ha : ((readoutEightActiveWindows S).card : ℝ) ≤ 25 * S.card := by
    exact_mod_cast card_readoutEightActiveWindows_le S
  simp only [seam, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right ha hk]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
