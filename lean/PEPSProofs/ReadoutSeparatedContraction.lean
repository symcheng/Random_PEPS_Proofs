import PEPSProofs.ReadoutConnected

/-! Multiplicativity of the normalized contraction on separated supports.
Reindexing the edge labels of two networks accounts for every identity
factor, including the edges touching neither supported set. -/

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev PairLabels (G : SimpleGraph V) (D : ℕ) := ReplicaLabels G D × ReplicaLabels G D

omit [Fintype V] [DecidableRel G.Adj] in
private def exchangeOn (U : Finset V) (x : PairLabels G D) : PairLabels G D :=
  (fun e ↦ if edgeTouches U e then x.2 e else x.1 e,
    fun e ↦ if edgeTouches U e then x.1 e else x.2 e)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem exchangeOn_involutive (U : Finset V) :
    Function.Involutive (exchangeOn (G := G) (D := D) U) := by
  intro x
  apply Prod.ext <;> funext e <;> by_cases he : edgeTouches U e <;> simp [exchangeOn, he]

omit [Fintype V] [DecidableRel G.Adj] in
private def exchangeEquiv (U : Finset V) : PairLabels G D ≃ PairLabels G D :=
  (exchangeOn_involutive U).toPerm _

omit [Fintype V] in
private theorem replicaAtSite_eq_iff (v : V) (x y : ReplicaLabels G D) :
    replicaAtSite v x = replicaAtSite v y ↔ ∀ e : IncidentEdge G v, x e.val = y e.val := by
  constructor
  · intro h e
    exact Prod.ext (congrFun (congrArg Prod.fst h) e) (congrFun (congrArg Prod.snd h) e)
  · intro h
    exact Prod.ext (funext fun e ↦ congrArg Prod.fst (h e)) (funext fun e ↦ congrArg Prod.snd (h e))

omit [Fintype V] in
private theorem exchangeAtSite_outside (U : Finset V) (v : V)
    (hv : ∀ e : IncidentEdge G v, ¬edgeTouches U e.val) (x : PairLabels G D) :
    replicaAtSite v (exchangeOn U x).1 = replicaAtSite v x.1 ∧
      replicaAtSite v (exchangeOn U x).2 = replicaAtSite v x.2 := by
  constructor <;> apply (replicaAtSite_eq_iff _ _ _).mpr <;> intro e <;> simp [exchangeOn, hv e]

omit [Fintype V] in
private theorem exchangeAtSite_inside (U : Finset V) (v : V) (hv : v ∈ U) (x : PairLabels G D) :
    replicaAtSite v (exchangeOn U x).1 = replicaAtSite v x.2 ∧
      replicaAtSite v (exchangeOn U x).2 = replicaAtSite v x.1 := by
  constructor <;> apply (replicaAtSite_eq_iff _ _ _).mpr <;> intro e
  all_goals
    have he : edgeTouches U e.val := (incidentToTouch (G := G) ⟨v, hv⟩ e).property
    simp only [exchangeOn, he, ite_true]

omit [Fintype V] in
private theorem exchangeAtSite_identity_iff (U : Finset V) (v : V) (x y : PairLabels G D) :
    (replicaAtSite v (exchangeOn U x).1 = replicaAtSite v (exchangeOn U y).1 ∧
      replicaAtSite v (exchangeOn U x).2 = replicaAtSite v (exchangeOn U y).2) ↔
    (replicaAtSite v x.1 = replicaAtSite v y.1 ∧ replicaAtSite v x.2 = replicaAtSite v y.2) := by
  have hc (x y : PairLabels G D) :
      (replicaAtSite v x.1 = replicaAtSite v y.1 ∧ replicaAtSite v x.2 = replicaAtSite v y.2) →
      (replicaAtSite v (exchangeOn U x).1 = replicaAtSite v (exchangeOn U y).1 ∧
        replicaAtSite v (exchangeOn U x).2 = replicaAtSite v (exchangeOn U y).2) := by
    simp only [replicaAtSite_eq_iff]
    rintro ⟨h₁, h₂⟩
    constructor <;> intro e <;> by_cases he : edgeTouches U e.val <;> simp [exchangeOn, he, h₁ e, h₂ e]
  refine ⟨fun h ↦ ?_, hc x y⟩
  have := hc (exchangeOn U x) (exchangeOn U y) h
  rwa [exchangeOn_involutive U x, exchangeOn_involutive U y] at this

private theorem exchangeAtSite_identity_mul (U : Finset V) (v : V) (x y : PairLabels G D) :
    let I : Matrix (ReplicaIndex G D v) (ReplicaIndex G D v) ℂ := 1
    I (replicaAtSite v (exchangeOn U x).1) (replicaAtSite v (exchangeOn U y).1) *
      I (replicaAtSite v (exchangeOn U x).2) (replicaAtSite v (exchangeOn U y).2) =
    I (replicaAtSite v x.1) (replicaAtSite v y.1) * I (replicaAtSite v x.2) (replicaAtSite v y.2) := by
  intro I
  have h_eq (i j k l : ReplicaIndex G D v) : I i j * I k l = if i = j ∧ k = l then 1 else 0 := by
    simp only [I, Matrix.one_apply]
    split_ifs <;> simp_all
  rw [h_eq, h_eq]
  simp only [exchangeAtSite_identity_iff]

set_option maxHeartbeats 500000 in
private theorem replicaContraction_mul_as_sum (A B : ReplicaOperators G D) :
    replicaContraction A * replicaContraction B =
      ∑ x : PairLabels G D, ∑ y : PairLabels G D, ∏ v,
        A v (replicaAtSite v x.1) (replicaAtSite v y.1) * B v (replicaAtSite v x.2) (replicaAtSite v y.2) := by
  simp only [replicaContraction, Fintype.sum_prod_type, Finset.prod_mul_distrib]
  let a (x y : ReplicaLabels G D) := ∏ v, A v (replicaAtSite v x) (replicaAtSite v y)
  let b (x y : ReplicaLabels G D) := ∏ v, B v (replicaAtSite v x) (replicaAtSite v y)
  change (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, a x y) *
      (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, b x y) =
    ∑ x₁ : ReplicaLabels G D, ∑ x₂ : ReplicaLabels G D,
      ∑ y₁ : ReplicaLabels G D, ∑ y₂ : ReplicaLabels G D, a x₁ y₁ * b x₂ y₂
  calc
    _ = ∑ x₁ : ReplicaLabels G D, ∑ y₁ : ReplicaLabels G D,
        a x₁ y₁ * (∑ x : ReplicaLabels G D, ∑ y : ReplicaLabels G D, b x y) := by
      simp only [Finset.sum_mul]
    _ = ∑ x₁ : ReplicaLabels G D, ∑ y₁ : ReplicaLabels G D,
        ∑ x₂ : ReplicaLabels G D, ∑ y₂ : ReplicaLabels G D, a x₁ y₁ * b x₂ y₂ := by
      simp only [Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- On separated supports, the unnormalized product has exactly one extra
identity contraction. This equality uses a finite bijection of edge labels. -/
theorem replicaContraction_factor (A B : ReplicaOperators G D) (S T : Finset V)
    (h_disj : Disjoint S T) (hA : ∀ v, v ∉ S → A v = 1) (hB : ∀ v, v ∉ T → B v = 1)
    (h_sep : ∀ v ∈ S, ∀ e : IncidentEdge G v, ¬edgeTouches T e.val) :
    replicaContraction A * replicaContraction B =
      replicaContraction (fun v ↦ if v ∈ S then A v else B v) *
        replicaContraction (G := G) (D := D) (fun _ ↦ 1) := by
  let M : ReplicaOperators G D := fun v ↦ if v ∈ S then A v else B v
  let I : ReplicaOperators G D := fun _ ↦ 1
  let e : PairLabels G D ≃ PairLabels G D := exchangeEquiv T
  let f (X Y : ReplicaOperators G D) (x y : PairLabels G D) (v : V) :=
    X v (replicaAtSite v x.1) (replicaAtSite v y.1) * Y v (replicaAtSite v x.2) (replicaAtSite v y.2)
  have hsite (x y : PairLabels G D) (v : V) : f A B (e x) (e y) v = f M I x y v := by
    by_cases hvS : v ∈ S
    · have hvT : v ∉ T := fun h ↦ (Finset.disjoint_left.mp h_disj hvS h).elim
      obtain ⟨hx₁, hx₂⟩ := exchangeAtSite_outside T v (h_sep v hvS) x
      obtain ⟨hy₁, hy₂⟩ := exchangeAtSite_outside T v (h_sep v hvS) y
      change A v (replicaAtSite v (exchangeOn T x).1) (replicaAtSite v (exchangeOn T y).1) *
          B v (replicaAtSite v (exchangeOn T x).2) (replicaAtSite v (exchangeOn T y).2) = f M I x y v
      simp only [hx₁, hx₂, hy₁, hy₂, hB v hvT, f, M, I, hvS, ite_true]
    · by_cases hvT : v ∈ T
      · obtain ⟨hx₁, hx₂⟩ := exchangeAtSite_inside T v hvT x
        obtain ⟨hy₁, hy₂⟩ := exchangeAtSite_inside T v hvT y
        change A v (replicaAtSite v (exchangeOn T x).1) (replicaAtSite v (exchangeOn T y).1) *
            B v (replicaAtSite v (exchangeOn T x).2) (replicaAtSite v (exchangeOn T y).2) = f M I x y v
        simp only [hx₁, hx₂, hy₁, hy₂, hA v hvS, f, M, I, hvS, ite_false, mul_comm]
      · simpa only [f, M, I, e, exchangeEquiv, Function.Involutive.toPerm, Equiv.coe_fn_mk,
          hA v hvS, hB v hvT, hvS, ite_false] using exchangeAtSite_identity_mul T v x y
  rw [replicaContraction_mul_as_sum, replicaContraction_mul_as_sum]
  change (∑ x : PairLabels G D, ∑ y : PairLabels G D, ∏ v, f A B x y v) =
    ∑ x : PairLabels G D, ∑ y : PairLabels G D, ∏ v, f M I x y v
  calc
    _ = ∑ x : PairLabels G D, ∑ y : PairLabels G D, ∏ v, f A B (e x) (e y) v := by
      rw [← e.sum_comp (fun x ↦ ∑ y : PairLabels G D, ∏ v, f A B x y v)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (e.sum_comp (fun y ↦ ∏ v, f A B (e x) y v)).symm
    _ = _ := by simp only [hsite]

private theorem doubleContraction_identity :
    doubleContraction (G := G) (D := D) (fun _ ↦ 1) = (D : ℂ) ^ Fintype.card (Edge G) := by
  classical
  have h_product (x y : Edge G → Fin D) :
      (∏ v : V, (1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) (atSite v x) (atSite v y)) =
      if x = y then 1 else 0 := by
    by_cases h : x = y
    · simp [h, Matrix.one_apply]
    · rw [ite_eq_right h]
      obtain ⟨e, he⟩ := not_forall.mp (fun hc ↦ h (funext hc))
      have h_site : atSite e.val.1 x ≠ atSite e.val.1 y := fun hs ↦
        he (congrFun hs (⟨e, Or.inl rfl⟩ : IncidentEdge G e.val.1))
      apply Finset.prod_eq_zero (Finset.mem_univ e.val.1)
      simp only [Matrix.one_apply, h_site, ite_false]
  simp only [doubleContraction, h_product, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_one, Nat.cast_pow]

theorem replicaContraction_identity :
    replicaContraction (G := G) (D := D) (fun _ ↦ 1) = ((D : ℂ) ^ Fintype.card (Edge G)) ^ 2 := by
  let M : SiteOperators G D := fun _ ↦ 1
  have h : (fun v ↦ replicaTensor (M v) (M v)) = (fun _ ↦ 1 : ReplicaOperators G D) :=
    funext (fun _ ↦ replicaTensor_one)
  rw [← h, replicaContraction_tensor]
  change doubleContraction (G := G) (D := D) (fun _ ↦ 1) *
    doubleContraction (G := G) (D := D) (fun _ ↦ 1) = _
  rw [doubleContraction_identity, pow_two]

/-- Each copy contributes the same bond normalization as `F_h`. -/
def normalizedReplicaContraction (A : ReplicaOperators G D) : ℂ :=
  replicaContraction A / ((D : ℂ) ^ Fintype.card (Edge G)) ^ 2

theorem normalizedReplicaContraction_factor (A B : ReplicaOperators G D) (S T : Finset V)
    (hD : D ≠ 0) (h_disj : Disjoint S T) (hA : ∀ v, v ∉ S → A v = 1) (hB : ∀ v, v ∉ T → B v = 1)
    (h_sep : ∀ v ∈ S, ∀ e : IncidentEdge G v, ¬edgeTouches T e.val) :
    normalizedReplicaContraction (fun v ↦ if v ∈ S then A v else B v) =
      normalizedReplicaContraction A * normalizedReplicaContraction B := by
  have h := replicaContraction_factor A B S T h_disj hA hB h_sep
  rw [replicaContraction_identity] at h
  have h_den : ((D : ℂ) ^ Fintype.card (Edge G)) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD))
  rw [normalizedReplicaContraction, normalizedReplicaContraction, normalizedReplicaContraction,
    div_mul_div_comm, h, mul_div_mul_right _ _ h_den]

theorem normalizedReplicaContraction_tensor (M N : SiteOperators G D) :
    normalizedReplicaContraction (fun v ↦ replicaTensor (M v) (N v)) =
      (doubleContraction M / (D : ℂ) ^ Fintype.card (Edge G)) *
        (doubleContraction N / (D : ℂ) ^ Fintype.card (Edge G)) := by
  rw [normalizedReplicaContraction, replicaContraction_tensor, div_mul_div_comm, pow_two]

end PEPSProofs.ReadoutBorn
