import PEPSProofs.CheckerboardSevenSpliceWire

/-! Propagate the site rotation through the internal sum of the open TNLean network. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V} {v : V}

attribute [local instance] looseIndices

variable {a : Seam G R S} {u : R}

theorem sum_twist {I : Type*} [Fintype I] (A : Rotation D) (s : I → ℂ)
    (f g : I → Leg D → ℂ) (h : ∀ i l, f i l = ∑ j, A.valᴴ l j * g i j) (l : Leg D) :
    (∑ i, s i * f i l) = ∑ j, A.valᴴ l j * ∑ i, s i * g i j := by
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem prod_twist {I : Type*} [Fintype I] (A : Rotation D) (t : I)
    (f g : I → Leg D → ℂ) (h : ∀ l, f t l = ∑ j, A.valᴴ l j * g t j)
    (ho : ∀ i ≠ t, ∀ l j, f i l = g i j) (l : Leg D) :
    (∏ i, f i l) = ∑ j, A.valᴴ l j * ∏ i, g i j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase _ (fun i ↦ g i j) (Finset.mem_univ t), mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun i hi ↦ ?_))
  exact ho i (Finset.mem_erase.mp hi).1 l j

omit [Fintype V] in
theorem physical_away (u : R) (k : OtherRows G D u)
    {y : R} (hy : y ≠ u) (p : Fin 2) :
    (rowSlot G D u).symm (.inl p,k) y = k ⟨y,hy⟩ := by
  exact congrFun (congrArg Prod.snd ((rowSlot G D u).apply_symm_apply (.inl p,k))) ⟨y,hy⟩

def atLeg (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (k : OtherRows G D u) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (y : R) (l : Leg D) :=
  physicalField (weightedRows (gaussianGraphRows z) w) U y.val
    (wire hd b η θ y l.2) ((rowSlot G D u).symm (.inl l.1,k) y)

theorem leg_twist (hd : Disjoint R S) (b : Loose (others a) D) (η : Core G R → Fin D)
    (θ : Rim G R → Fin D) (k : OtherRows G D u) (w : V → Fin 2 → ℝ) (U : Finset V)
    (e : IncidentEdge G u.val) (he : e.val = a.val) (hu : u.val ∈ U)
    (hw : ∀ p, w u.val p = w u.val 0) (A : Rotation D) (z : gaussianGraphSamples G D 2) (l : Leg D) :
    (∏ y, atLeg hd b η θ k w U (turnSite e A z) y l) =
      ∑ j, A.valᴴ l j * ∏ y, atLeg hd b η θ k w U z y j := by
  refine prod_twist A u (atLeg hd b η θ k w U (turnSite e A z)) (atLeg hd b η θ k w U z) ?_ ?_ l
  · intro t
    have hon (p : Fin 2) : (rowSlot G D u).symm (.inl p,k) u = .inl p :=
      congrArg Prod.fst ((rowSlot G D u).apply_symm_apply (.inl p,k))
    simp only [atLeg, hon]
    exact physical_swivel e A z w U hu hw (wire hd b η θ u) (wire_on hd b η θ e he)
      (fun f hf ↦ wire_off hd b η θ f fun h ↦ hf (Subtype.ext (h.trans he.symm))) t
  intro y hy t j
  have hne : y.val ≠ u.val := fun h ↦ hy (Subtype.ext h)
  rw [atLeg, atLeg, physical_away u k hy, physical_away u k hy,
    wire_away hd b η θ e he hy t.2 j.2]
  have hrow : weightedRows (gaussianGraphRows (turnSite e A z)) w y.val =
      weightedRows (gaussianGraphRows z) w y.val := by
    funext p i
    rw [weightedRows, gaussianGraphRows, turnSite_off _ _ _ hne]
    rfl
  simp only [physicalField, partialAmplitude, hrow]

variable {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

omit [Fintype K] [Fintype B] in
theorem net_twist (hd : Disjoint R S) (b : Loose (others a) D)
    (L : K → B → Rim G R → Fin D) (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (e : IncidentEdge G u.val) (he : e.val = a.val) (hu : u.val ∈ U)
    (hw : ∀ p, w u.val p = w u.val 0) (A : Rotation D) (z : gaussianGraphSamples G D 2)
    (m : K) (k : OtherRows G D u) (i : B) (l : Leg D) :
    net R (feed R S L) s w U (turnSite e A z) (m,(rowSlot G D u).symm (.inl l.1,k))
      ((sortBonds hd a D).symm (b,l.2),i) =
      ∑ j : Leg D, A.valᴴ l j * net R (feed R S L) s w U z (m,(rowSlot G D u).symm (.inl j.1,k))
        ((sortBonds hd a D).symm (b,j.2),i) := by
  let F (x : gaussianGraphSamples G D 2) (η : Core G R → Fin D) (j : Leg D) :=
    ∏ y, atLeg hd b η (L m i) k w U x y j
  have h := sum_twist A (fun _ ↦ s) (F (turnSite e A z)) (F z)
    (fun η ↦ leg_twist hd b η (L m i) k w U e he hu hw A z) l
  simp only [net, graphOpenRegionNetwork_eq_sum_internal]
  simp only [← Finset.mul_sum] at h
  exact h

end PEPSProofs.ReadoutBorn.SevenBoundary
