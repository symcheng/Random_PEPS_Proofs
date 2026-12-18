import PEPSProofs.CheckerboardSevenGraphPairStep
import PEPSProofs.CheckerboardSevenPointClose

/-! An actual two-site segment with no pending inputs needs no positive-arrival hypotheses. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenDimerCertificate (dimerBlock)
open SevenGiftCertificate.TracedDimer CheckerboardSeven

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {T W : Finset V} {i j : Fin 3}

theorem empty_pair_net (hy : Disjoint ({y} : Finset V) T) (hx : Disjoint ({x} : Finset V) T)
    (ha : G.Adj y x) (h : V → Option (Fin 2)) :
    initial G 7 ({y} ∪ {x}) T (effectWeight 0 h) Finset.univ (8 / 3) =
      arrayMoment (rowCount (h x) * 7 ^ supportDegree G T x)
        (rowCount (h y) * 7 ^ supportDegree G T y) (8 / 3) vacuum := by
  have hd : Disjoint ({y} : Finset V) {x} := by simp [ha.ne]
  have he : initial G 7 ({y} ∪ {x}) T (effectWeight 0 h) Finset.univ (8 / 3) =
      moment (gaussianGraphLaw G 7 2) (net ({y} ∪ {x}) (merge (start {y} T) (start {x} T))
        (scaleAt 7 (powers G ({y} ∪ {x}) T)) (effectWeight 0 h) Finset.univ) (8 / 3)
          (attach vacuum vacuum) :=
    lintegral_congr fun z ↦ congrArg _ (initial_energy hy hx hd (effectWeight 0 h) Finset.univ z)
  rw [he, scaleAt_union hy hx hd, point_powers, point_powers, point_degree G y T,
    point_degree G x T, adjacent_count ha]
  refine graph_pair_moment hd ha (start_distinct hy) (start_distinct hx) ?_ ?_
    (card_records G 7 y T) (card_records G 7 x T) h _ (Finset.mem_univ _) (Finset.mem_univ _) _ _
  · intro k b f hf
    exact dite_eq_right (cross_prior hx hy hd.symm (cross_reverse hd hf))
  · intro k b f hf
    exact dite_eq_right (cross_prior hy hx hd hf)

theorem empty_pair_charge (hW : W \ T = {y} ∪ {x}) (ha : G.Adj y x)
    (hi : supportDegree G T x = i.val + 1) (hj : supportDegree G T y = j.val + 1)
    (h : V → Option (Fin 2)) (hw : h y = none) :
    charge G T W h Finset.univ = dimerMoment (rowCount (h x) * 7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) 0 := by
  have ht : Disjoint ({y} ∪ {x}) T := hW ▸ Finset.sdiff_disjoint
  obtain ⟨hy,hx⟩ := Finset.disjoint_union_left.mp ht
  rw [charge_initial, hW, empty_pair_net hy hx ha, hi, hj, hw]
  exact zero_array (Nat.mul_pos (rows_pos _) (by positivity)) (Nat.mul_pos (rows_pos _) (by positivity))

theorem active_pair_two (hW : W \ T = {y} ∪ {x}) (ha : G.Adj y x)
    (hi : supportDegree G T x = i.val + 1) (hj : supportDegree G T y = j.val + 1)
    (h : V → Option (Fin 2)) (hw : h y = none) :
    activePair G T W h ≤ pairRate (dimerBlock i j) 0 := by
  rw [activePair, empty_pair_charge hW ha hi hj h hw,
    empty_pair_charge hW ha hi hj (fun _ ↦ none) rfl]
  have hk : 0 ≤ (dimerBlock i j).capacity := Nat.zero_le _
  exact mul_le_mul' ((pair_mixed_rows hk (h x)).trans (mixed_zero i j))
    ((pair_trace_rows i j 0).le.trans (native_bound _ hk))

end PEPSProofs.ReadoutBorn.SevenBoundary
