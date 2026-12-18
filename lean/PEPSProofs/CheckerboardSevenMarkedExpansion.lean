import PEPSProofs.CheckerboardSevenMarkedTorus

/-! The coefficient determinant and its exact exterior-support expansion.
Coefficients have one basis index per bond. Identifying them with the
normalized site operators is a separate change-of-basis step. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} [NeZero K]

/-- The value of the network in bond coefficients, with one edge index. -/
def contract (f : Coefficients G K) : ℂ :=
  ∑ a : Edge G → Fin K, ∏ v, f v (atSite v a)

omit [NeZero K] in
theorem contract_pair (f g : Coefficients G K) :
    contract f * contract g =
      ∑ l : ReplicaLabels G K, ∏ v, f v (replicaAtSite v l).1 * g v (replicaAtSite v l).2 := by
  let e := Equiv.arrowProdEquivProdArrow (Edge G) (fun _ ↦ Fin K) (fun _ ↦ Fin K)
  let p (a : Edge G → Fin K) := ∏ v, f v (atSite v a)
  let q (a : Edge G → Fin K) := ∏ v, g v (atSite v a)
  simp_rw [Finset.prod_mul_distrib]
  change (∑ a, p a) * (∑ a, q a) = ∑ l, p (e l).1 * q (e l).2
  rw [e.sum_comp (fun a ↦ p a.1 * q a.2), Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

variable (f k : Coefficients G K) (B : Finset V) (r : V)

def restrictTo : Coefficients G K :=
  fun v i ↦ if v ∈ B then f v i else unitCoeff v i

def paired (l : ReplicaLabels G K) (v : V) : ℂ :=
  f v (replicaAtSite v l).1 * restrictTo f B v (replicaAtSite v l).2

def insertion (l : ReplicaLabels G K) : ℂ :=
  let i := replicaAtSite r l
  k r i.1 * f r i.2 - f r i.1 * k r i.2

def det : ℂ :=
  contract (Function.update f r (k r)) * contract (restrictTo f B) -
    contract f * contract (Function.update (restrictTo f B) r (k r))

theorem det_eq (hr : r ∈ B) :
    det f k B r =
      ∑ l : ReplicaLabels G K, (∏ v ∈ Finset.univ.erase r, paired f B l v) * insertion f k r l := by
  rw [det, contract_pair, contract_pair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
      ← Finset.prod_erase_mul _ (fun v ↦ f v (replicaAtSite v l).1 *
        Function.update (restrictTo f B) r (k r) v (replicaAtSite v l).2) (Finset.mem_univ r)]
  have ha (v : V) (hv : v ∈ Finset.univ.erase r) :
      Function.update f r (k r) v = f v :=
    Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
  have hb (v : V) (hv : v ∈ Finset.univ.erase r) :
      Function.update (restrictTo f B) r (k r) v = restrictTo f B v :=
    Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
  simp only [Function.update_self, insertion, mul_sub, paired]
  congr 2
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [ha v hv]
  · simp only [restrictTo, ite_eq_left hr]
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [hb v hv]

theorem expand_at_label (l : ReplicaLabels G K) :
    (∏ v ∈ Finset.univ.erase r, paired f B l v) * insertion f k r l =
      ∑ T ∈ (Finset.univ.erase r).powerset, weight f k B (insert r T) r l := by
  let p := paired f B l
  let u (v : V) := unitCoeff v (replicaAtSite v l).1 * unitCoeff v (replicaAtSite v l).2
  let P := Finset.univ.erase r
  have hp : ∏ v ∈ P, p v = ∏ v ∈ P, (p v - u v + u v) := by simp
  change (∏ v ∈ P, p v) * _ = _
  rw [hp, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  let a (v : V) := factor f k B (insert r T) r v (replicaAtSite v l)
  change _ * insertion f k r l = ∏ v, a v
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), ← Finset.prod_sdiff (f := a)
    (Finset.mem_powerset.mp hT), mul_comm (∏ v ∈ P \ T, a v)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hn := Finset.ne_of_mem_erase (Finset.mem_powerset.mp hT hv)
    simp only [a, factor, ite_eq_right hn, Finset.mem_insert_of_mem hv, ite_true]
    rfl
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨hvP, hvT⟩ := Finset.mem_sdiff.mp hv
    have hn := Finset.ne_of_mem_erase hvP
    simp only [a, factor, Finset.mem_insert, hn, hvT, or_self, ite_false, u]
  · simp only [a, factor, ite_true, insertion]

theorem det_expand (hr : r ∈ B) :
    det f k B r = ∑ T ∈ (Finset.univ.erase r).powerset,
      ∑ l, weight f k B (insert r T) r l := by
  rw [det_eq f k B r hr]
  simp_rw [expand_at_label]
  rw [Finset.sum_comm]

omit [DecidableRel G.Adj] [NeZero K] in
theorem sum_root_masks (g : Finset V → ℂ) :
    ∑ T ∈ (Finset.univ.erase r).powerset, g (insert r T) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset V ↦ r ∈ A), g A := by
  refine Finset.sum_bij' (fun T _ ↦ insert r T) (fun A _ ↦ A.erase r) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
  · intro A _
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.subset_univ A))
  · intro T hT
    exact Finset.erase_insert (fun hr ↦ Finset.notMem_erase _ _ (Finset.mem_powerset.mp hT hr))
  · intro A hA
    exact Finset.insert_erase (Finset.mem_filter.mp hA).2

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- Regroup the determinant by the surviving supports and then by the
paired labels. The innermost sum is exactly the fiber in support_masks. -/
theorem det_survivors (f k : Coefficients Γ K) (B : Finset TV) (r : TV) (hr : r ∈ B) :
    det f k B r = ∑ S ∈ exteriorRootComponents Γ B r, ∑ l : ReplicaLabels Γ K,
      ∑ A ∈ Finset.univ.filter (fun A ↦ r ∈ A ∧ support A r l = S), weight f k B A r l := by
  rw [det_expand f k B r hr, sum_root_masks r (fun A ↦ ∑ l, weight f k B A r l)]
  let R := Finset.univ.filter fun A : Finset TV ↦ r ∈ A
  calc
    _ = ∑ A ∈ R, ∑ S ∈ exteriorRootComponents Γ B r,
          ∑ l ∈ Finset.univ.filter (fun l ↦ support A r l = S), weight f k B A r l :=
      Finset.sum_congr rfl fun _ hA ↦ sum_survivors f k (Finset.mem_filter.mp hA).2 B
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp_rw [Finset.sum_filter]
      unfold R
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_filter]
      simp only [ite_and]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
