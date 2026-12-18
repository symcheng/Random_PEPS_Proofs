import PEPSProofs.AmplitudeFinitePowersMarkedCut
import PEPSProofs.AmplitudeFinitePowersLocalCut

/-! Adjacent magnetizations differ by a relative O(D⁻⁴) on the square torus. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {q : ℝ} {W χ ψ : Finset V → ℝ}

omit [Fintype V] [DecidableRel G.Adj] in
/-- Propagate a lower bound from the pinned exterior. Peel a boundary
vertex at each step, so even embedded small domains cost only their volume. -/
theorem propagate (hc : G.Preconnected) (f : V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ v w, G.Adj v w → f w ≤ Real.exp a * f v)
    (U : Finset V) {w : V} (hw : w ∉ U) {b : ℝ}
    (hp : ∀ u ∉ U, Real.exp (-b) ≤ f u) (v : V) :
    Real.exp (-(b + U.card * a)) ≤ f v := by
  induction U using Finset.strongInductionOn generalizing b with
  | _ U ih =>
    by_cases hev : v ∈ U
    · obtain ⟨p⟩ := hc v w
      obtain ⟨e, _, he, hout⟩ := p.exists_boundary_dart (U : Set _) hev hw
      have hs : Real.exp (-(b + a)) ≤ f e.fst := by
        have h := (hp _ hout).trans (hstep _ _ e.adj)
        rw [neg_add, Real.exp_add, Real.exp_neg a, ← div_eq_mul_inv]
        exact (div_le_iff₀' (Real.exp_pos _)).mpr h
      have hnext : ∀ u ∉ U.erase e.fst, Real.exp (-(b + a)) ≤ f u := by
        intro u hu
        by_cases h : u = e.fst
        · exact h.symm ▸ hs
        exact le_trans (Real.exp_le_exp.mpr (by linarith))
          (hp u (fun hm ↦ hu (Finset.mem_erase.mpr ⟨h, hm⟩)))
      have hi := ih _ (Finset.erase_ssubset he) (fun h ↦ hw (Finset.mem_erase.mp h).2) hnext
      rw [show b + U.card * a = b + a + (U.erase e.fst).card * a by
        have hh : U.card = (U.erase e.fst).card + 1 := (Finset.card_erase_add_one he).symm
        rw [hh, Nat.cast_add, Nat.cast_one]; ring]
      exact hi
    · exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right
        (mul_nonneg (by positivity) ha)))) (hp v hev)

theorem magnet_exterior (hq : 0 ≤ q) {v : V} (hv : v ∉ S) :
    1 ≤ magnet G q S v := by
  have hs (A : Finset V) (ha : A ∈ S.powerset) : spinSign v A = 1 := by
    have hn : v ∉ A := fun h ↦ hv (Finset.mem_powerset.mp ha h)
    simp [spinSign, hn]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun A ↦ spinSign v A * q ^ supportBoundaryCount G A)
    (fun A ha ↦ by rw [hs A ha]; positivity) (Finset.empty_mem_powerset S))
  simp [spinSign, supportBoundaryCount]

open TNLean.PEPS (TorusVertex torusGraph torusGraph_connected)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def stepCost (q : ℝ) := 2 * ((2 : ℝ) ^ 100) ^ 2 * q ^ 4

theorem torus_step (hL : 7 ≤ L) (hq : 0 ≤ q) (hu : q ≤ 1 / 2) (U : Finset TV)
    (v w : TV) (h : (TG).Adj v w) :
    magnet TG q U w ≤ Real.exp (stepCost q) * magnet TG q U v := by
  let e := Edge.ofAdj h
  let R := nearby 2 e.val.1
  have hk (A : Finset TV) (he : e ∈ wickBoundaryEdges TG A) :
      4 ≤ (R ∩ wickBoundaryEdges TG A).card := by
    rw [Finset.inter_comm]
    exact four_edges hL he
  have hc : R.card ≤ 100 := by
    refine (nearby_card_le e.val.1 2).trans ?_
    norm_num [integerOffsetBox, Int.card_Icc]
  have hm := magnet_nonneg (G := TG) U v hq hu
  have hs := magnet_step h (nearby_center e) hk U hq hu
  have hd : 2 * ((2 : ℝ) ^ R.card) ^ 2 * q ^ 4 ≤ stepCost q := by
    unfold stepCost
    gcongr
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hm)
  have hb := hs.trans (mul_le_mul_of_nonneg_right hd hm)
  linarith only [neg_le_abs (magnet TG q U v - magnet TG q U w), hb]

theorem torus_magnet_lower (hL : 7 ≤ L) (hq : 0 ≤ q) (hu : q ≤ 1 / 2)
    {U : Finset TV} {w : TV} (hw : w ∉ U) (v : TV) :
    Real.exp (-(U.card * stepCost q)) ≤ magnet TG q U v := by
  have hp (u : TV) (ho : u ∉ U) : Real.exp (-(0 : ℝ)) ≤ magnet TG q U u := by
    simpa using magnet_exterior (G := TG) hq ho
  simpa only [zero_add] using propagate torusGraph_connected.preconnected _
    (by unfold stepCost; positivity) (torus_step hL hq hu U) U hw hp v

theorem coarse_step (hq : 0 ≤ q) (hu : q ≤ 1 / 2) (U : Finset V)
    (v w : V) (h : G.Adj v w) :
    magnet G q U w ≤ Real.exp 4 * magnet G q U v := by
  let e := Edge.ofAdj h
  have he : e ∈ ({e} : Finset (Edge G)) := by simp
  have hk (A : Finset V) (ha : e ∈ wickBoundaryEdges G A) :
      1 ≤ (({e} : Finset (Edge G)) ∩ wickBoundaryEdges G A).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, ha⟩⟩
  have hs := magnet_step h he hk U hq hu
  rw [Finset.card_singleton, pow_one, pow_one] at hs
  have hm := magnet_nonneg (G := G) U v hq hu
  have hd : (2 : ℝ) * 2 ^ 2 * q ≤ 4 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hm)
  have hb := hs.trans (mul_le_mul_of_nonneg_right hd hm)
  linarith only [neg_le_abs (magnet G q U v - magnet G q U w), hb]

theorem magnet_lower (hq : 0 ≤ q) (hu : q ≤ 1 / 2)
    {U : Finset TV} {w : TV} (hw : w ∉ U) (v : TV) :
    Real.exp (-(144 + U.card * stepCost q)) ≤ magnet TG q U v := by
  by_cases hL : 7 ≤ L
  · exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left (by norm_num))))
      (torus_magnet_lower hL hq hu hw v)
  have hp (u : TV) (ho : u ∉ U) : Real.exp (-(0 : ℝ)) ≤ magnet TG q U u := by
    simpa using magnet_exterior (G := TG) hq ho
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (propagate torusGraph_connected.preconnected
    _ (by norm_num : (0 : ℝ) ≤ 4) (coarse_step hq hu U) U hw hp v)
  have hc := U.card_le_univ
  rw [Fintype.card_congr (rowMajorIndex L), Fintype.card_fin] at hc
  have ht : (U.card : ℝ) ≤ 36 := by
    exact_mod_cast hc.trans (Nat.mul_le_mul (by omega : L ≤ 6) (by omega : L ≤ 6))
  have hz : 0 ≤ (U.card : ℝ) * stepCost q := by unfold stepCost; positivity
  linarith

end PEPSProofs.AmplitudeFinitePowers
