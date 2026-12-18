import PEPSProofs.GaugeGroupingColumnDiagonal
import PEPSProofs.GaugeGroupingColumnOperator
import PEPSProofs.GaugeGroupingCorridorTensor

/-! The long columns are straight identity wires with inward digit relays at both ends. -/

open Matrix
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- The three active corridor rows, expressed in the full height including both relays. -/
def longColumnTrackRow (s : ℕ) : Fin 3 ↪ Fin (4*s+7) where
  toFun i := ⟨2*s + (gateTrackRow i).val, by have := (gateTrackRow i).isLt; omega⟩
  inj' := fun _ _ he ↦ gateTrackRow.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))

open Classical in
/-- The reference site of a long column. Vertical exterior strips carry digits inward.
The interior copies only its three horizontal track labels. -/
noncomputable def longColumnSiteTensor {p d w : ℕ} [NeZero p] [NeZero d]
    (hp : 0 < p) (s : ℕ) (x : Fin w) (y : Fin (4*s+7)) (t : Fin 4 → Fin d) (σ : Fin p) : ℂ :=
  let path := boundaryWirePosition s y
  if path = none then
    if σ = 0 ∧ t 0 = 0 ∧ t 2 = 0 ∧
      (if y ∈ Set.range (longColumnTrackRow s) then t 1 = t 3 else t 1 = 0 ∧ t 3 = 0)
    then 1 else 0
  else
    if t 1 = 0 ∧ t 3 = 0 ∧
      boundaryWireConstraint hp (4*s+7) x.val 0 path σ (t 2) (t 0) ∧
      (¬ boundaryWireEmits (4*s+7) x.val 0 path → σ = 0)
    then 1 else 0

/-- Both exterior labels are recoverable from their disjoint physical digit sites. -/
def longColumnDigitSites (s x : ℕ) : Bool × Fin s ↪ Fin (4*s+7) where
  toFun u := checkerboardDigitCoordinate (by omega : 4*s ≤ 4*s+7) u.1 x 0 u.2
  inj' := checkerboardDigitCoordinate_injective (by omega) x 0


/-- The expected column physical configuration is its pair of boundary digit words. -/
noncomputable def longColumnPhysicalDigits {p d : ℕ} [NeZero p] (hp : 2 ≤ p)
    (x : ℕ) (bottom top : Fin d) : Fin (4 * Nat.clog p d + 7) → Fin p :=
  boundaryDigitsSiteEmbedding hp (longColumnDigitSites (Nat.clog p d) x)
    (fun side ↦ if side then top else bottom)

/-- A complete reference column records both boundary labels and preserves the full west label,
on its allowed input subspace. The other horizontal labels are projected to zero. -/
noncomputable def longColumnOutputEmbedding {p d : ℕ} [NeZero p] (hp : 2 ≤ p) (x : ℕ) :
    ((Fin (4 * Nat.clog p d + 7) → Fin d) × Fin d × Fin d) ↪
      ((Fin (4 * Nat.clog p d + 7) → Fin d) × (Fin (4 * Nat.clog p d + 7) → Fin p)) where
  toFun i := (i.1, longColumnPhysicalDigits hp x i.2.1 i.2.2)
  inj' := by
    rintro ⟨west,bottom,top⟩ ⟨west',bottom',top'⟩ he
    obtain ⟨hw,hpword⟩ := Prod.mk.inj he
    have h := (boundaryDigitsSiteEmbedding hp (longColumnDigitSites (Nat.clog p d) x)).injective hpword
    have hb : bottom = bottom' := congrFun h false
    have ht : top = top' := congrFun h true
    exact Prod.ext hw (Prod.ext hb ht)

/-- The only condition on a valid incoming horizontal configuration. -/
def LongColumnSupported {d s : ℕ} [NeZero d] (a : Fin (4*s+7) → Fin d) : Prop :=
  ∀ y, y ∉ Set.range (longColumnTrackRow s) → a y = 0

end PEPSProofs.GaugeGrouping
