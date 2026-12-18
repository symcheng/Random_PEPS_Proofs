import PEPSProofs.CheckerboardSevenBondNetwork
import PEPSProofs.CheckerboardSevenMarkedSplit
import PEPSProofs.ReadoutPositive

/-! The marked determinant for the original sharp binary readout, with one
sample shared by the four contractions and both exterior factors. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

def readout (A : SiteRows G D 2) (h : V → Option (Fin 2)) :=
  coefficients (weightedGram A (effectWeight 0 h))

def report (A : SiteRows G D 2) (a : Fin 2) :=
  coefficients (weightedGram A (fun _ ↦ flipWeight 0 a))

theorem contract_binary (A : SiteRows G D 2) (h : V → Option (Fin 2)) (U : Finset V) :
    contract (coefficients (weightedOperators A (effectWeight 0 h) U)) = (contraction A 0 h U : ℂ) := by
  apply Complex.ext
  · exact normalized_coefficients _
  · rw [contract_coefficients, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_im,
      doubleContraction_weightedOperators_im A _ (effectWeight_nonneg le_rfl zero_le_one h),
      zero_div, Complex.ofReal_im]

theorem contract_restrict (A : SiteRows G D 2) (h : V → Option (Fin 2)) (U : Finset V) :
    contract (restrictTo (readout A h) U) = (contraction A 0 h U : ℂ) := by
  rw [readout, ← coefficients_restrict]
  exact contract_binary A h U

theorem restrict_univ (f : Coefficients G (D ^ 2)) :
    restrictTo f Finset.univ = f := by
  funext v i
  exact ite_eq_left (Finset.mem_univ _)

theorem report_insert (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (U : Finset V) (v : V) (hv : v ∈ U) (a : Fin 2) :
    Function.update (restrictTo (readout A h) U) v (report A a v) =
      restrictTo (readout A (extendReport h v a)) U := by
  rw [readout, readout, report, ← coefficients_restrict, ← coefficients_restrict,
    ← coefficients_update]
  apply congrArg coefficients
  funext w
  by_cases hw : w = v
  · subst w
    simp only [Function.update_self, hv, ite_true, weightedGram, effectWeight, extendReport, Option.elim_some]
  · simp only [Function.update_of_ne hw, weightedGram, effectWeight, extendReport]

/-- The sign agrees with the full report minus the report within B. -/
theorem det_readout (A : SiteRows G D 2) (h : V → Option (Fin 2))
    (B : Finset V) (v : V) (hv : v ∈ B) (a : Fin 2) :
    let F := contraction A 0 h
    let J := contraction A 0 (extendReport h v a)
    det (readout A h) (report A a) B v =
      ((J Finset.univ * F B - F Finset.univ * J B : ℝ) : ℂ) := by
  intro F J
  have he := report_insert A h Finset.univ v (Finset.mem_univ _) a
  simp only [restrict_univ] at he
  have hu (u : V → Option (Fin 2)) : contract (readout A u) = (contraction A 0 u Finset.univ : ℂ) := by
    simpa only [restrict_univ] using contract_restrict A u Finset.univ
  rw [det, he, report_insert A h B v hv a, hu, hu, contract_restrict, contract_restrict,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def markedActivity (A : SiteRows Γ D 2) (h : TV → Option (Fin 2))
    (B S : Finset TV) (v : TV) (a : Fin 2) : ℂ :=
  ∑ l, coreWeight (readout A h) (report A a) B S v l

/-- The original, unconditioned rows occur in every factor. The two copies
use different exterior regions and the same history. -/
theorem determinant_exterior (A : SiteRows Γ D 2) (h : TV → Option (Fin 2))
    (B : Finset TV) (v : TV) (hv : v ∈ B) (a : Fin 2) :
    let F := contraction A 0 h
    let J := contraction A 0 (extendReport h v a)
    J Finset.univ * F B - F Finset.univ * J B =
      ∑ S ∈ exteriorRootComponents Γ B v, (markedActivity A h B S v a).re *
        (F (exterior S) * F (B ∩ exterior S)) := by
  intro F J
  have eqn := det_factor (readout A h) (report A a) hv
  rw [det_readout A h B v hv a] at eqn
  have hreal := congrArg Complex.re eqn
  simp only [Complex.ofReal_re, Complex.re_sum, contract_restrict, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hreal
  simpa only [markedActivity, Complex.re_sum] using hreal

theorem markedActivity_congr {A A' : SiteRows Γ D 2} {h h' : TV → Option (Fin 2)}
    (B S : Finset TV) (v : TV) (a : Fin 2) (hv : v ∈ S)
    (hA : ∀ w ∈ S, A w = A' w) (hh : ∀ w ∈ S, h w = h' w) :
    markedActivity A h B S v a = markedActivity A' h' B S v a := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold coreWeight
  refine if_congr Iff.rfl ?_ rfl
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ S
  · have hf : readout A h w = readout A' h' w := by
      apply coefficients_congr
      simp only [weightedGram, effectWeight, hA w hw, hh w hw]
    have hk : report A a w = report A' a w := by
      apply coefficients_congr
      simp only [weightedGram, hA w hw]
    simp only [factor, hf, hk]
  · have hn : w ≠ v := fun e ↦ hw (e.symm ▸ hv)
    simp only [factor, hn, hw, ite_false]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
