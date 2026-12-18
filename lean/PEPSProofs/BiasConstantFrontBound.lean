import PEPSProofs.BiasConstantFrontPotential
import PEPSProofs.BiasConstantMarkedIdentity

/-! Prove the count at rate 0.99 directly on the torus by evaluating the frontier potential. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant.Front

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {P R : Finset (TorusVertex L L)} {y : TorusVertex L L}

def potential (P R : Finset TV) : ℝ := scaledShape P * current P R

omit [Fact (2 < L)] in
theorem potential_nonneg (P R : Finset TV) : 0 ≤ potential P R := by
  exact mul_nonneg (scaledShape_nonneg P) (price_nonneg TG _ _ _ _)

omit [Fact (2 < L)] in
theorem price_le (A B F U : Finset TV) : price TG A B F U ≤ f ^ F.card := by
  unfold price f t r s u
  repeat' first
    | apply le_refl
    | refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_

theorem current_root (v : TV) : current {v} ∅ ≤ 100 := by
  have hf : front TG {v} ∅ ⊆ (TG).neighborFinset v := by
    intro z hz
    obtain ⟨_,_,p,hp,ha⟩ := mem_front.mp hz
    rw [Finset.mem_singleton] at hp
    subst p
    exact (mem_neighborFinset _ _ _).mpr ha.symm
  have hcard : (front TG {v} ∅).card ≤ 4 :=
    (Finset.card_le_card hf).trans_eq ((card_neighborFinset_eq_degree _ _).trans
      (torus_degree_four v))
  refine (price_le _ _ _ _).trans ?_
  exact (pow_le_pow_right₀ (show 1 ≤ f by norm_num [f]) hcard).trans (by norm_num [f])

omit [Fact (2 < L)] in
theorem potential_closed (hf : front TG P R = ∅) : scaledShape P ≤ potential P R := by
  have hi : innerEdges TG ∅ = 0 := by
    have h := twice_innerEdges TG ∅
    simpa [links] using h
  simp [potential, current, hf, price, overlap, links, hi]

theorem potential_step (hL : 4 ≤ L) (hd : Disjoint P R) (hy : y ∈ front TG P R) :
    potential P (insert y R) + potential (insert y P) R ≤ potential P R := by
  have hs : scaledShape (insert y P) ≤ scaledShape P * (a * c ^ (deg TG P y - 1)) :=
    scaledShape_insert P y (mem_front.mp hy).1 (contacts_pos TG hy)
  unfold potential
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hs
    (price_nonneg TG (insert y P) R _ _))).trans ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (current_step hL hd hy) (scaledShape_nonneg P)

theorem frontBound (hL : 4 ≤ L) : FrontBound L := by
  refine ⟨potential, potential_nonneg, ?_, fun _ _ _ h ↦ potential_closed h,
    fun _ _ h _ hy ↦ potential_step hL h hy⟩
  intro v
  have hn : 0 ≤ current {v} ∅ := price_nonneg TG _ _ _ _
  exact (mul_le_of_le_one_left hn (scaledShape_singleton_le_one v)).trans (current_root v)

end PEPSProofs.BiasConstant.Front
