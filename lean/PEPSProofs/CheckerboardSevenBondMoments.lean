import PEPSProofs.CheckerboardSevenBondTransform
import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Combine one cached orbit traversal for both moments with the smaller-orbit triangle. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "enc" => wickEightPermCode
local notation "rep" => wickEightSixRepresentative
local notation "OI" => WickEightSixOrbitIndex

attribute [local irreducible] wickEightPermCode wickEightSixData wickEightSixRepresentative
  wickEightOrbit wickEightPackedOrbitCodes wickEightPackedRelabelingData wickEightSixCachedOrbit
  packEnd packedMoment massNumerator

def orbitWords (b : OI) : List ℕ :=
  (wickEightPackedOrbitCodes wickEightPackedRelabelingData (enc (rep b))).dedup

theorem orbitWords_sum (b : OI) (f : ℕ → ℕ × ℕ) :
    ((orbitWords b).map f).sum = ∑ y ∈ wickEightOrbit (rep b), f (enc y) := by
  have h : (wickEightOrbitCodes (rep b)).toFinset = (wickEightOrbit (rep b)).image enc := by
    ext n
    rw [List.mem_toFinset, Finset.mem_image, mem_wickEightOrbitCodes]
  rw [orbitWords, wickEightPackedOrbitCodes_data_eq, ← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup, h, Finset.sum_image (fun _ _ _ _ e ↦ wickEightPermCode_injective e)]

def packedMoments (a : OI) (ws : List ℕ) : ℕ × ℕ :=
  let left := packEnd true (enc (rep a))
  (ws.map fun w ↦ packedMoment left (packEnd false w)).sum

theorem packedMoments_eq (a b : OI) : packedMoments a (orbitWords b) = momentPair a b := by
  unfold packedMoments
  rw [orbitWords_sum]
  simp only [packedMoment_eq]
  unfold momentPair massNumerator
  apply Prod.ext
  · rw [Prod.fst_sum]
  rw [Prod.snd_sum]

def pairCheck (M : OI → OI → ℕ × ℕ) (a b : OI) : Bool :=
  if triangleSide a b then M a b == packedMoments a (wickEightSixCachedOrbit b) else true

theorem pairCheck_sound {M : OI → OI → ℕ × ℕ} {a b : OI}
    (hc : wickEightSixCachedOrbit b = orbitWords b) (ht : pairCheck M a b = true)
    (h : triangleSide a b = true) : M a b = momentPair a b := by
  rw [pairCheck, ite_eq_left h, beq_iff_eq, hc, packedMoments_eq] at ht
  exact ht

def spinRowTest (M : OI → OI → ℕ × ℕ) (a : OI) : Bool :=
  decide (∀ z ∈ spinColumns, triangleTest M z.1 z.2.1 z.2.2 a = true)

theorem spinChecks_of_packed {M : OI → OI → ℕ × ℕ}
    (hc : ∀ b, wickEightSixCachedOrbit b = orbitWords b)
    (hp : ∀ a b, pairCheck M a b = true)
    (hr : ∀ a, spinRowTest M a = true) : SpinChecks := by
  refine spinChecks_of_triangle (M := M) (fun a b ↦ pairCheck_sound (hc b) (hp a b)) ?_
  exact fun z hz a ↦ of_decide_eq_true (hr a) z hz

end PEPSProofs.ReadoutBorn.CheckerboardSeven
