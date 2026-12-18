import PEPSProofs.CheckerboardSevenBondMasks

/-! Join four labeled replicas on the same sample in the manuscript's slot order. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open ManyBody (Edge)
open MeasureTheory
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]

theorem fixedNetwork_join {p t : ℕ}
    (w : V → Fin p → Fin 2 → ℝ) (u : V → Fin t → Fin 2 → ℝ)
    (m : V → Finset (Fin p)) (n : V → Finset (Fin t))
    (i : Edge G → Fin p → Fin (D ^ 2)) (j : Edge G → Fin t → Fin (D ^ 2))
    (z : gaussianGraphSamples G D 2) :
    fixedNetwork w m i z * fixedNetwork u n j z =
      fixedNetwork (wickJoinWeights w u) (wickJoinMasks m n)
        (fun e ↦ Fin.append (i e) (j e)) z := by
  unfold fixedNetwork
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  unfold slotProduct
  rw [Fin.prod_univ_add (a := p) (b := t)]
  have h₁ := mem_wickJoinMasks_first m n v
  have h₂ := mem_wickJoinMasks_second m n v
  simp only [wickJoinWeights, h₁, h₂, Fin.append_left, Fin.append_right]

def packEight {K : ℕ} (l : Fin 4 → ReplicaLabels G K) (e : Edge G) : Fin 8 → Fin K :=
  Fin.append (Fin.append (packPair (l 0) e) (packPair (l 1) e))
    (Fin.append (packPair (l 2) e) (packPair (l 3) e))

def weightsEight (w : Fin 4 → V → Fin 2 → Fin 2 → ℝ) :=
  wickJoinWeights (wickJoinWeights (w 0) (w 1)) (wickJoinWeights (w 2) (w 3))

def masksEight (m : Fin 4 → V → Finset (Fin 2)) :=
  wickEightMasks (m 0) (m 1) (m 2) (m 3)

theorem fixedNetwork_four (w : Fin 4 → V → Fin 2 → Fin 2 → ℝ)
    (m : Fin 4 → V → Finset (Fin 2)) (l : Fin 4 → ReplicaLabels G (D ^ 2))
    (z : gaussianGraphSamples G D 2) :
    ∏ k, fixedNetwork (w k) (m k) (packPair (l k)) z =
      fixedNetwork (weightsEight w) (masksEight m) (packEight l) z := by
  rw [Fin.prod_univ_four]
  rw [mul_assoc (_ * _), fixedNetwork_join, fixedNetwork_join, fixedNetwork_join]
  rfl

open TNLean.PEPS (TorusVertex torusGraph)
variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "Labels" => ReplicaLabels Γ (D ^ 2)
local notation "Z" => gaussianGraphSamples Γ D 2

abbrev TermIndex (D : ℕ) (B S : Finset TV) (r : TV) :=
  ReplicaLabels Γ (D ^ 2) × Fin 2 × Masks B S r

def signedMark (S : Finset TV) (r : TV) (l : Labels) (k : Fin 2) : ℂ :=
  if support S r l = S then (if k = 0 then 1 else -1) else 0

def term (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2)
    (u : TermIndex D B S r) (z : Z) :=
  signedMark S r u.1 u.2.1 *
    fixedNetwork (wickRootWeights 0 h r a u.2.1) (fun v ↦ (u.2.2 v).val) (packPair u.1) z

theorem marked_sum (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2)
    (z : Z) :
    markedActivity (gaussianGraphRows z) h B S r a =
      ∑ u : TermIndex D B S r, term h B S r a u z := by
  rw [markedActivity, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coreWeight, weight_masks, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [term, ← Finset.mul_sum]
  by_cases he : support S r l = S
  · simp [signedMark, he, oriented, sub_eq_add_neg]
  simp [signedMark, he]

variable {B S : Finset (TorusVertex L L)} {r : TorusVertex L L}
local notation "Tuple" => Fin 4 → TermIndex D B S r

def marks (u : Tuple) := ∏ k, signedMark S r (u k).1 (u k).2.1
def weights (h : TV → Option (Fin 2)) (a : Fin 2) (u : Tuple) :=
  weightsEight (fun k ↦ wickRootWeights 0 h r a (u k).2.1)
def active (u : Tuple) := masksEight (fun k v ↦ ((u k).2.2 v).val)
def indices (u : Tuple) := packEight (fun k ↦ (u k).1)

def fourTerm (h : TV → Option (Fin 2)) (a : Fin 2) (u : Tuple) (z : Z) :=
  marks u * fixedNetwork (weights h a u) (active u) (indices u) z

theorem term_product (h : TV → Option (Fin 2)) (a : Fin 2) (u : Tuple) (z : Z) :
    ∏ k, term h B S r a (u k) z = fourTerm h a u z := by
  unfold term fourTerm
  rw [Finset.prod_mul_distrib]
  exact congrArg (marks u * ·) (fixedNetwork_four
    (fun k ↦ wickRootWeights 0 h r a (u k).2.1) (fun k v ↦ ((u k).2.2 v).val)
    (fun k ↦ (u k).1) z)

theorem fourth_expand (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2)
    (z : Z) :
    markedActivity (gaussianGraphRows z) h B S r a ^ 4 =
      ∑ u : Fin 4 → TermIndex D B S r, fourTerm h a u z := by
  rw [marked_sum, Fintype.sum_pow]
  exact Finset.sum_congr rfl fun u _ ↦ term_product h a u z

theorem fourTerm_integrable (h : TV → Option (Fin 2)) (a : Fin 2) (u : Tuple) :
    Integrable (fourTerm h a u) (gaussianGraphLaw Γ D 2) := by
  exact (fixedNetwork_integrable (weights h a u) (active u) (indices u)).const_mul (marks u)

theorem fourTerm_integral (h : TV → Option (Fin 2)) (a : Fin 2) (u : Tuple) :
    (∫ z, fourTerm h a u z ∂gaussianGraphLaw Γ D 2) =
      marks u * fixedSum (weights h a u) (active u) (indices u) := by
  unfold fourTerm
  rw [integral_const_mul, fixedNetwork_integral]

def spinMoment (D : ℕ) [NeZero D] (h : TV → Option (Fin 2))
    (B S : Finset TV) (r : TV) (a : Fin 2) : ℂ :=
  ∑ u : Fin 4 → TermIndex D B S r, marks u * fixedSum (weights h a u) (active u) (indices u)

theorem fourth_integrable (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2) :
    Integrable (fun z ↦ markedActivity (gaussianGraphRows z) h B S r a ^ 4)
      (gaussianGraphLaw Γ D 2) := by
  simp_rw [fourth_expand]
  exact integrable_finsetSum _ fun u _ ↦ fourTerm_integrable h a u

theorem fourth_integral (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2) :
    (∫ z, markedActivity (gaussianGraphRows z) h B S r a ^ 4 ∂gaussianGraphLaw Γ D 2) =
      spinMoment D h B S r a := by
  simp_rw [fourth_expand]
  rw [integral_finsetSum _ fun u _ ↦ fourTerm_integrable h a u]
  exact Finset.sum_congr rfl fun u _ ↦ fourTerm_integral h a u

end PEPSProofs.ReadoutBorn.CheckerboardSeven
