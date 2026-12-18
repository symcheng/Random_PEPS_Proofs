import PEPSProofs.GaugeGroupingCut
import PEPSProofs.GaugeGroupingTrackSeam
import PEPSProofs.GaugeGroupingTorusProbability
import TNLean.PEPS.TorusEdgeBlockingCrossing

/-! The three long identity wires supply distinct internal record bonds in every admissible grouping. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- Three straight tracks of length B+1 in a coordinate rectangle contain distinct crossing bonds. -/
theorem exists_rectangleCorridor_crossings {Labels : Type*} {a b h w x y B : ℕ}
    (ha : a + w ≤ L) (hb : b + h ≤ L) (hx : x + B + 1 ≤ w) (hy : y + 7 ≤ h)
    (block : TorusVertex L L → Labels)
    (hblock : BlockComponentsBounded (torusGraph L L) block B) :
    ∃ c : Fin 3 → Fin B, ∃ e : Fin 3 ↪ Edge (torusGraph L L),
      (∀ k, e k = torusRightEdge ((a + x + (c k).val : ℕ), (b + y + (gateTrackRow k).val : ℕ))) ∧
      (∀ k, (e k).val.1 ∈ torusContiguousRectangle a b w h ∧
        (e k).val.2 ∈ torusContiguousRectangle a b w h) ∧
      (∀ k, block (e k).val.1 ≠ block (e k).val.2) := by
  let : Fact (2 < L) := ⟨by omega⟩
  have row_lt (k : Fin 3) : b + y + (gateTrackRow k).val < L := by
    have := (gateTrackRow k).isLt
    omega
  let row : Fin 3 ↪ ZMod L := ⟨fun i ↦ (b + y + (gateTrackRow i).val : ℕ), by
    intro i j he
    apply gateTrackRow.injective
    apply Fin.ext
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (row_lt i), ZMod.val_natCast_of_lt (row_lt j)] at hv
    omega⟩
  have hfit : B + 1 ≤ L := by omega
  obtain ⟨c, hc⟩ := exists_three_torus_crossings hfit block hblock ((a + x : ℕ) : ZMod L) row
  let v (k : Fin 3) : TorusVertex L L := ((a + x + (c k).val : ℕ), row k)
  let e : Fin 3 ↪ Edge (torusGraph L L) :=
    ⟨fun k ↦ torusRightEdge (v k), by
      intro i j hij
      have he : torusEdgeEquiv (.inl (v i)) = torusEdgeEquiv (.inl (v j)) := hij
      exact row.injective (congrArg Prod.snd (Sum.inl.inj (torusEdgeEquiv.injective he)))⟩
  have hval (k : Fin 3) : (v k).1.val = a + x + (c k).val :=
    ZMod.val_natCast_of_lt (by have := (c k).isLt; omega)
  have hend (k : Fin 3) : (e k).val.1 = v k ∧ (e k).val.2 = ((v k).1 + 1, (v k).2) :=
    torusRightEdge_endpoints_of_lt (p := v k) (by rw [hval]; have := (c k).isLt; omega)
  refine ⟨c, e, fun _ ↦ rfl, ?_, ?_⟩
  · intro k
    have hyval : (v k).2.val = b + y + (gateTrackRow k).val := ZMod.val_natCast_of_lt (row_lt k)
    have hshift : ((v k).1 + 1).val = a + x + (c k).val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [hval, ZMod.val_one]; have := (c k).isLt; omega),
        hval, ZMod.val_one]
    rw [(hend k).1, (hend k).2, mem_torusContiguousRectangle, mem_torusContiguousRectangle]
    change (a ≤ (v k).1.val ∧ (v k).1.val < a + w ∧ b ≤ (v k).2.val ∧ (v k).2.val < b + h) ∧
      (a ≤ ((v k).1 + 1).val ∧ ((v k).1 + 1).val < a + w ∧
        b ≤ (v k).2.val ∧ (v k).2.val < b + h)
    rw [hval, hyval, hshift]
    have := (c k).isLt
    have := (gateTrackRow k).isLt
    omega
  · intro k
    rw [(hend k).1, (hend k).2]
    have hleft : torusHorizontalWire hfit ((a + x : ℕ) : ZMod L) (row k) (c k).castSucc = v k := by
      change (((a + x : ℕ) : ZMod L) + ((c k).val : ZMod L), row k) = _
      rw [← Nat.cast_add]
    have hright : torusHorizontalWire hfit ((a + x : ℕ) : ZMod L) (row k) (c k).succ =
        ((v k).1 + 1, (v k).2) := by
      change (((a + x : ℕ) : ZMod L) + (((c k).val + 1 : ℕ) : ZMod L), row k) = _
      rw [Nat.cast_add _ 1, Nat.cast_one, ← add_assoc, ← Nat.cast_add]
    simpa only [hleft, hright] using hc k

variable [Fact (2 < L)]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem packedRectangleBound {n : ℕ} (i : Fin (L / n)) :
    n * i.val + n ≤ L := by
  calc
    _ = n * (i.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ n * (L / n) := Nat.mul_le_mul_left n i.isLt
    _ ≤ L := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self L n

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The packed native site set uses the same natural rectangle coordinates as the gate strip. -/
theorem packedTorusRegion_eq_coordinateRectangle {h w : ℕ} (j : RectangleIndex L h w) :
    packedTorusRegion j = torusContiguousRectangle (w * j.1.val) (h * j.2.val) w h := by
  have hx := packedRectangleBound j.1
  have hy := packedRectangleBound j.2
  ext v
  rw [mem_torusContiguousRectangle]
  constructor
  · intro hv
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_map.mp hv
    have hx' : w * j.1.val + x.val < L := by have := x.isLt; omega
    have hy' : h * j.2.val + y.val < L := by have := y.isLt; omega
    change _ ≤ (((w * j.1.val + x.val : ℕ) : ZMod L)).val ∧
      (((w * j.1.val + x.val : ℕ) : ZMod L)).val < _ ∧
      _ ≤ (((h * j.2.val + y.val : ℕ) : ZMod L)).val ∧
      (((h * j.2.val + y.val : ℕ) : ZMod L)).val < _
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy']
    have := x.isLt
    have := y.isLt
    omega
  · rintro ⟨hx₁, hx₂, hy₁, hy₂⟩
    let x : Fin w := ⟨v.1.val - w * j.1.val, by omega⟩
    let y : Fin h := ⟨v.2.val - h * j.2.val, by omega⟩
    refine Finset.mem_map.mpr ⟨(x, y), Finset.mem_univ _, ?_⟩
    apply torusVertex_eq_of_val_eq
    · change (((w * j.1.val + x.val : ℕ) : ZMod L)).val = v.1.val
      rw [ZMod.val_natCast_of_lt (by dsimp [x]; omega)]
      dsimp [x]
      omega
    · change (((h * j.2.val + y.val : ℕ) : ZMod L)).val = v.2.val
      rw [ZMod.val_natCast_of_lt (by dsimp [y]; omega)]
      dsimp [y]
      omega

omit [Fact (2 < L)] in
/-- The chosen bonds are internal to the packed reference rectangle and present among
the crossing records of the input-dependent grouping. -/
theorem exists_packedCorridor_crossings {Labels : Type*} {h w x y B : ℕ}
    (j : RectangleIndex L h w) (hx : x + B + 1 ≤ w) (hy : y + 7 ≤ h)
    (block : TorusVertex L L → Labels) (hblock : BlockComponentsBounded (torusGraph L L) block B) :
    ∃ c : Fin 3 → Fin B, ∃ e : Fin 3 ↪ Edge (torusGraph L L),
      (∀ k, e k = torusRightEdge ((w * j.1.val + x + (c k).val : ℕ),
        (h * j.2.val + y + (gateTrackRow k).val : ℕ))) ∧
      (∀ k, (e k).val.1 ∈ packedTorusRegion j ∧ (e k).val.2 ∈ packedTorusRegion j) ∧
      (∀ k, e k ∈ torusCrossingBonds block) := by
  classical
  obtain ⟨c, e, he, hint, hcross⟩ := exists_rectangleCorridor_crossings
    (packedRectangleBound j.1) (packedRectangleBound j.2) hx hy block hblock
  exact ⟨c, e, he, by simpa only [packedTorusRegion_eq_coordinateRectangle] using hint,
    fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross k⟩⟩

end PEPSProofs.GaugeGrouping
