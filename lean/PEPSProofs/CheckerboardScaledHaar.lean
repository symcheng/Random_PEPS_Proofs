import PEPSProofs.CheckerboardScaledEndpoint
import PEPSProofs.CheckerboardScaledRows
import PEPSProofs.CheckerboardDetachedRoot

/-! Exact Haar price at the measured set, before any row count comparison.
The full endpoint product splits into a root price and the spectator
factor of the physical scalar square. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open FrontierHaar (boundaryFactor Endpoint)

variable {D p : ℕ} [NeZero D]

def retainedRows (D p : ℕ) (measured : Bool) (o t : ℕ) : ℕ :=
  (if measured then 1 else p) * D ^ (o + t)

theorem factor_eq_rowFactor (E : Endpoint D) :
    E.factor = (rowFactor D E.selected E.Dim : ℝ) := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  unfold Endpoint.factor rowFactor
  push_cast
  congr 1
  field_simp

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem startAt_dim (c : Cut G) (black : V → Bool) (hD : 7 ≤ D) (hp : 3 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (startAt c black hD hp v).Dim =
      retainedRows D p (black v.val.val) (c.profile v.val.val).1 (c.profile v.val.val).2 := by
  unfold startAt retainedRows
  rw [add_comm, pow_add]
  split
  · rw [one_mul]
    rfl
  rw [← mul_assoc]
  rfl

def siteFactor (D p : ℕ) (c : Cut G) (black : V → Bool) (x : V) : ℝ :=
  let (o, t) := c.profile x
  (rowFactor D o (retainedRows D p (black x) o t) : ℝ)

theorem startAt_factor (c : Cut G) (black : V → Bool) (hD : 7 ≤ D) (hp : 3 ≤ p)
    (v : c.AugmentedSite c.selectedEndpoints) :
    (startAt c black hD hp v).factor = siteFactor D p c black v.val.val := by
  rw [factor_eq_rowFactor, startAt_dim, (start_rows c black hD hp v).1]
  rfl

omit [DecidableRel G.Adj] in
theorem site_product (c : Cut G) (S : Finset V) (hs : ∀ x ∈ S, x ∉ c.removed)
    (f : c.AugmentedSite S → ℝ) (w : V → ℝ) (he : ∀ v, f v = w v.val.val) :
    ∏ v, f v = ∏ x ∈ S, w x := by
  let e : c.AugmentedSite S ≃ S := {
    toFun v := ⟨v.val.val, v.property⟩
    invFun x := ⟨⟨x.val, hs x.val x.property⟩, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Finset.prod_congr rfl (fun v _ ↦ he v)]
  exact (e.prod_comp fun x ↦ w x.val).trans (Finset.prod_coe_sort _ w)

theorem start_product (c : Cut G) (black : V → Bool) (hD : 7 ≤ D) (hp : 3 ≤ p) :
    boundaryFactor (startList c black hD hp) =
      ∏ x ∈ c.selectedEndpoints, siteFactor D p c black x := by
  rw [startList, boundaryFactor, Cut.haarListOfFn_eq, List.map_ofFn, List.prod_ofFn]
  refine (c.selectedSiteOrder.prod_comp (fun v ↦ (startAt c black hD hp v).factor)).trans ?_
  exact site_product c _ (fun x hx ↦ c.root_not_removed _ (c.selectedEndpoints_profile_pos x hx))
    _ _ (startAt_factor c black hD hp)

theorem mixed_product (c : Cut G) (x : V) (H : Finset V) (hD : 7 ≤ D) (hp : 3 ≤ p) :
    boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p)) =
      ∏ y ∈ c.selectedEndpoints.erase x, siteFactor D p c (fun w ↦ decide (w ∈ H)) y := by
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let I := (c.fullDeletion x).AugmentedSite S
  have hs : S = c.selectedEndpoints.erase x := checkerboardSpectatorCut_endpoints c x
  have hn : ∀ y ∈ S, y ∉ (c.fullDeletion x).removed := by
    rw [hs]
    intro y hy
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
    change y ∉ insert x c.removed
    simp [hne, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hm)]
  let f := checkerboardMixedHaarEndpointAt c x H (by omega : 1 < D) (by omega : 2 ≤ p)
  rw [checkerboardMixedHaarList, boundaryFactor, Cut.haarListOfFn_eq, List.map_ofFn, List.prod_ofFn,
    ← hs]
  refine ((Fintype.equivFin I).symm.prod_comp (fun v ↦ (f v).factor)).trans
    (site_product _ _ hn _ _ ?_)
  intro v
  have hy := Finset.mem_of_mem_erase (hs ▸ v.property : v.val.val ∈ c.selectedEndpoints.erase x)
  let y : c.AugmentedSite c.selectedEndpoints :=
    ⟨⟨v.val.val, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hy)⟩, hy⟩
  refine Eq.trans ?_ (startAt_factor c (fun w ↦ decide (w ∈ H)) hD hp y)
  simp only [f, checkerboardMixedHaarEndpointAt, startAt, y, decide_eq_true_eq]
  rfl

/-- At an unmeasured root, even of the chosen colour, all p physical rows
survive. Every other endpoint contributes exactly its mixed Haar factor. -/
theorem split_measured (c : Cut G) (x : V) (hx : x ∈ c.selectedEndpoints)
    (H : Finset V) (hD : 7 ≤ D) (hp : 3 ≤ p) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (if x ∈ H then 1 else p) * D ^ (o + t)
    boundaryFactor (startList c (fun w ↦ decide (w ∈ H)) hD hp) =
      (rowFactor D o k : ℝ) *
        boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p)) := by
  intro o t k
  rw [start_product, mixed_product c x H hD hp, ← Finset.mul_prod_erase _ _ hx]
  simp only [siteFactor, retainedRows, decide_eq_true_eq, k, o, t]

theorem single_endpoint (c : Cut G) (black : V → Bool) (hD : 7 ≤ D) (hp : 3 ≤ p)
    (x : V) (hs : c.selectedEndpoints = {x}) :
    ∃ E : Endpoint D, startList c black hD hp = [E] ∧
      E.factor = siteFactor D p c black x ∧
      E.Dim = retainedRows D p (black x) (c.profile x).1 (c.profile x).2 := by
  have hx : x ∈ c.selectedEndpoints := hs.symm ▸ Finset.mem_singleton_self x
  let v : c.AugmentedSite c.selectedEndpoints :=
    ⟨⟨x, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hx)⟩, hx⟩
  have hc : Fintype.card (c.AugmentedSite c.selectedEndpoints) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨v, fun w ↦ Subtype.ext (Subtype.ext ?_)⟩
    exact Finset.mem_singleton.mp (hs ▸ w.property : w.val.val ∈ ({x} : Finset V))
  refine ⟨_, ?_, startAt_factor c black hD hp v, startAt_dim c black hD hp v⟩
  have hl : (startList c black hD hp).length = 1 := by
    rw [startList, Cut.haarListOfFn_eq, List.length_ofFn, hc]
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hl
  have hv : startAt c black hD hp v ∈ startList c black hD hp := by
    rw [startList, Cut.haarListOfFn_eq, List.mem_ofFn]
    exact ⟨c.selectedSiteOrder.symm v, by simp⟩
  rw [he, List.mem_singleton] at hv
  rw [hv, he]

/-- Restricting to the root changes the cut type. Its factor and trace
correction can nevertheless be evaluated in the original cut. -/
theorem root_only_price (c : Cut G) (black : V → Bool) (hD : 7 ≤ D) (hp : 3 ≤ p)
    (x : V) (hx : x ∈ c.selectedEndpoints) :
    let v : c.AugmentedSite c.selectedEndpoints :=
      ⟨⟨x, c.root_not_removed _ (c.selectedEndpoints_profile_pos _ hx)⟩, hx⟩
    let E := startAt c black hD hp v
    ∃ e : Endpoint D, startList (checkerboardRootOnly c x) black hD hp = [e] ∧
      e.factor * (1 - 1 / (e.Dim : ℝ)) = E.factor * (1 - 1 / (E.Dim : ℝ)) := by
  intro v E
  obtain ⟨hs, hprof⟩ := checkerboard_rootOnly_data c x hx
  obtain ⟨e, he, hf, hd⟩ := single_endpoint _ black hD hp x hs
  refine ⟨e, he, ?_⟩
  unfold E
  rw [hf, hd, startAt_factor, startAt_dim]
  simp only [siteFactor, v, hprof]

end PEPSProofs.ReadoutBorn.CheckerboardScale
