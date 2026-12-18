import PEPSProofs.CheckerboardSevenBondReport

/-! Reality before taking the fourth power (main.tex 9250–9254).
The right end of each bond uses the transpose. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
open scoped ComplexConjugate

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : ℕ} [NeZero D]

theorem kernel_conj (j : Fin (D ^ 2)) (x : Pair D) :
    conj (bondKernel j x) = bondKernel j x.swap := by
  have h : conj (bondObservable j x.1 x.2) = bondObservable j x.2 x.1 :=
    (bondObservable_hermitian j).apply x.2 x.1
  simp only [bondKernel, map_mul, map_inv₀, map_natCast, h, Prod.fst_swap, Prod.snd_swap]

theorem leg_conj (v : V) (e : IncidentEdge G v) (j : Fin (D ^ 2)) (x : Pair D) :
    conj (leg v e j x) = leg v e j x.swap := by
  unfold leg
  split <;> exact kernel_conj _ _

variable [Fintype V] [DecidableRel G.Adj]

def reversePairs (G : SimpleGraph V) (D : ℕ) (v : V) : Equiv.Perm (LocalPair G D v) :=
  Equiv.piCongrRight (fun _ ↦ Equiv.prodComm _ _)

theorem change_conj (v : V) (i : SiteIndex G (D ^ 2) v) (q : LocalPair G D v) :
    conj (localChange v i q) = localChange v i (reversePairs G D v q) := by
  rw [localChange, map_prod]
  exact Finset.prod_congr rfl fun e _ ↦ leg_conj _ _ _ _

omit [Fintype V] [NeZero D] in
theorem entry_conj (A : SiteRows G D 2) (u : V → Fin 2 → ℝ) (v : V) (q : LocalPair G D v) :
    conj (siteEntry (weightedGram A u) v q) =
      siteEntry (weightedGram A u) v (reversePairs G D v q) := by
  simp only [siteEntry, weightedGram, Matrix.of_apply, map_sum, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
  exact mul_comm _ _

theorem coefficients_conj (A : SiteRows G D 2) (u : V → Fin 2 → ℝ)
    (v : V) (i : SiteIndex G (D ^ 2) v) :
    conj (coefficients (weightedGram A u) v i) = coefficients (weightedGram A u) v i := by
  simp only [coefficients, map_sum, map_mul, change_conj, entry_conj]
  exact Equiv.sum_comp (reversePairs G D v) (fun q ↦
    localChange v i q * siteEntry (weightedGram A u) v q)

theorem factor_conj (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) (w : V) (i : ReplicaIndex G (D ^ 2) w) :
    conj (factor (readout A h) (report A a) B S v w i) =
      factor (readout A h) (report A a) B S v w i := by
  have hu (j : SiteIndex G (D ^ 2) w) : conj (unitCoeff w j) = unitCoeff w j := by
    unfold unitCoeff
    split <;> simp
  simp only [factor, readout, report, apply_ite (conj : ℂ →+* ℂ),
    map_sub, map_mul, coefficients_conj, hu]

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem markedActivity_real (A : SiteRows Γ D 2) (h : TV → Option (Fin 2))
    (B S : Finset TV) (v : TV) (a : Fin 2) :
    ((markedActivity A h B S v a).re : ℂ) = markedActivity A h B S v a := by
  apply Complex.conj_eq_iff_re.mp
  simp only [markedActivity, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold coreWeight
  split
  · simp only [weight, map_prod, factor_conj]
  exact map_zero _

end PEPSProofs.ReadoutBorn.CheckerboardSeven
