import PEPSProofs.CheckerboardSevenBondSymmetry
import PEPSProofs.ReadoutWickEightSixGaugeData
import PEPSProofs.ReadoutWickEightIntegerRows

/-! Rows in checkerboard_seven_check.spin_columns. The 148 orbits depend only on
the replica pairs. Both gauges are new, one for each color. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

abbrev GaugeTable := Bool → WickEightSixOrbitIndex → ℕ
local notation "rep" => wickEightSixRepresentative

/-- False is black (possibly reported). True is white (always traced). -/
def spinDimension (c : Bool) : ℕ := if c then 2 else 1

def gaugeEntry (g : GaugeTable) (c : Bool) (a : WickEightSixOrbitIndex) : ℚ :=
  (g c a : ℚ) / 10000000

def gauge (g : GaugeTable) (c : Bool) (x : WickEightSpin) : ℚ :=
  ∑ a : WickEightSixOrbitIndex,
    if x ∈ wickEightOrbit (rep a) then gaugeEntry g c a else 0

variable (g : GaugeTable) (c : Bool) (d i : ℕ)

theorem gauge_orbit {a : WickEightSixOrbitIndex} {x : WickEightSpin}
    (hx : x ∈ wickEightOrbit (rep a)) :
    gauge g c x = gaugeEntry g c a := by
  rw [gauge, Finset.sum_eq_single a, ite_eq_left hx]
  · intro b _ hba
    exact ite_eq_right (fun hb ↦ Finset.disjoint_left.mp
      (wickEightSixOrbits_pairwiseDisjoint (Finset.mem_univ b) (Finset.mem_univ a) hba) hb hx)
  simp

theorem gauge_pos (hg : ∀ a, 0 < g c a)
    {x : WickEightSpin} (hx : x ∈ wickEightSpinStates) : 0 < gauge g c x := by
  obtain ⟨a, ha⟩ := wickEightSixOrbits_cover hx
  rw [gauge_orbit g c ha, gaugeEntry]
  exact div_pos (Nat.cast_pos.mpr (hg a)) (by norm_num)

theorem gauge_relabel (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    {x : WickEightSpin} (hx : x ∈ wickEightSpinStates) :
    gauge g c (MulAut.conj (wickEightPairRelabel p u) x) = gauge g c x := by
  obtain ⟨a, ha⟩ := wickEightSixOrbits_cover hx
  rw [gauge_orbit g c ha]
  apply gauge_orbit
  rw [← wickEightOrbit_eq_of_mem ha]
  exact mem_wickEightOrbit_iff.mpr ⟨p, u, rfl⟩

def rowFactor (c : Bool) (d i s : ℕ) (v : ℚ) : ℚ :=
  ((spinDimension c : ℚ)⁻¹) ^ s * ((7 : ℚ)⁻¹) ^ ((s - 2) * (4 - d)) * v ^ (d - i)

def markedRow (g : GaugeTable) (c : Bool) (d i : ℕ) (x : WickEightSpin) : ℚ :=
  ∑ y ∈ wickEightSpinStates,
    rowFactor c d i (wickSpinLength y) (gauge g c y) * kernelValue 7 x y ^ i

theorem markedRow_relabel (p : Equiv.Perm (Fin 4)) (u : Fin 4 → Equiv.Perm (Fin 2))
    (x : WickEightSpin) :
    markedRow g c d i (MulAut.conj (wickEightPairRelabel p u) x) = markedRow g c d i x := by
  symm
  unfold markedRow
  refine Finset.sum_equiv (MulAut.conj (wickEightPairRelabel p u)).toEquiv
    (fun y ↦ (wickEightSpinStates_conj_iff p u y).symm) (fun y hy ↦ ?_)
  let f := MulAut.conj (wickEightPairRelabel p u)
  change _ = rowFactor c d i (wickSpinLength (f y)) (gauge g c (f y)) * kernelValue 7 (f x) (f y) ^ i
  unfold f
  rw [wickSpinLength_conj, gauge_relabel g c p u hy, kernelValue_relabel]

/-- Parent and child have opposite colors. The power counts previously removed neighbors. -/
theorem markedRows_iff (t : ℚ) :
    (∀ x ∈ wickEightSpinStates, markedRow g c d i x ≤ t * gauge g (!c) x ^ i) ↔
    ∀ a, markedRow g c d i (rep a) ≤ t * gaugeEntry g (!c) a ^ i := by
  constructor
  · intro h a
    have H := h _ (wickEightSixRepresentative_mem a)
    rwa [gauge_orbit g (!c) (wickEightOrbit_self (rep a))] at H
  intro h x hx
  obtain ⟨a, ha⟩ := wickEightSixOrbits_cover hx
  rw [gauge_orbit g (!c) ha]
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp ha
  rw [markedRow_relabel]
  exact h a

/-- Raising the kernel to the predecessor count precedes the sum over the child orbit. -/
def orbitMass (i : ℕ) (a b : WickEightSixOrbitIndex) : ℚ :=
  ∑ y ∈ wickEightOrbit (rep b), (7 ^ 14 * kernelValue 7 (rep a) y) ^ i

theorem markedRow_grouped (a : WickEightSixOrbitIndex) :
    (7 : ℚ) ^ (14 * i) * markedRow g c d i (rep a) =
      ∑ b : WickEightSixOrbitIndex,
        rowFactor c d i (wickSpinLength (rep b)) (gaugeEntry g c b) * orbitMass i a b := by
  rw [markedRow, ← wickEightSixOrbits_union,
    Finset.sum_biUnion wickEightSixOrbits_pairwiseDisjoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [orbitMass, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [gauge_orbit g c hy]
  obtain ⟨p, u, rfl⟩ := mem_wickEightOrbit_iff.mp hy
  rw [wickSpinLength_conj, mul_pow, ← pow_mul, mul_left_comm]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
