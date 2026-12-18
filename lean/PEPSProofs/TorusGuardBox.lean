import PEPSProofs.TorusPrefixGeometry
import PEPSProofs.GraphSupport
import Mathlib.Data.Int.Interval

/-! Integer coordinates on a ball and its one-site guard. Edges incident to
the core box can be read before reducing the coordinates modulo the period. -/

namespace PEPSProofs

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj)
open ManyBody (Edge)

def inOffsetBox (r : ℕ) (z : ℤ × ℤ) : Prop :=
  |z.1| ≤ (r : ℤ) ∧ |z.2| ≤ (r : ℤ)

/-- The finite integer offsets enumerated when constructing a guarded support. -/
def integerOffsetBox (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) r).product (Finset.Icc (-(r : ℤ)) r)

@[simp] theorem mem_integerOffsetBox {r : ℕ} {z : ℤ × ℤ} :
    z ∈ integerOffsetBox r ↔ inOffsetBox r z := by
  simp [integerOffsetBox, inOffsetBox, abs_le]

def torusOffset {L : ℕ} (v : TorusVertex L L) (z : ℤ × ℤ) : TorusVertex L L :=
  (v.1 + z.1, v.2 + z.2)

/-- Enumerate the offsets in the box and retain those that reduce to a given vertex. -/
def torusGuardOffsetCandidates {L : ℕ} (root : TorusVertex L L) (r : ℕ)
    (v : TorusVertex L L) : Finset (ℤ × ℤ) :=
  (integerOffsetBox r).filter fun z => torusOffset root z = v

private theorem int_eq_of_cast_zmod_eq {L : ℕ} {a b : ℤ} (hsize : |b - a| < (L : ℤ))
    (h : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp h) hsize
  omega

theorem torusOffset_inj_of_inBox {L r : ℕ} (hL : 2 * r < L) (v : TorusVertex L L)
    {z w : ℤ × ℤ} (hz : inOffsetBox r z) (hw : inOffsetBox r w)
    (h : torusOffset v z = torusOffset v w) : z = w := by
  obtain ⟨hzx, hzy⟩ := hz
  obtain ⟨hwx, hwy⟩ := hw
  simp only [abs_le] at hzx hzy hwx hwy
  apply Prod.ext <;> apply int_eq_of_cast_zmod_eq (L := L)
  · rw [abs_lt]; omega
  · exact add_left_cancel (congrArg Prod.fst h)
  · rw [abs_lt]; omega
  · exact add_left_cancel (congrArg Prod.snd h)

theorem torusPrefixBall_fits_offsetBox {L : ℕ} [NeZero L] [Fact (1 < L)]
    {v w : TorusVertex L L} {r : ℕ} (hw : w ∈ torusPrefixBall v r) :
    ∃ z, inOffsetBox r z ∧ torusOffset v z = w := by
  obtain ⟨a, b, hab, h⟩ := mem_torusPrefixBall_integer_displacement hw
  have ha := Int.natCast_natAbs a
  have hb := Int.natCast_natAbs b
  exact ⟨(a, b), ⟨by dsimp; omega, by dsimp; omega⟩, h.symm⟩

/-- Unwrapped square-lattice adjacency. -/
def coordinateAdjacent (z w : ℤ × ℤ) : Prop :=
  (z.2 = w.2 ∧ (z.1 + 1 = w.1 ∨ w.1 + 1 = z.1)) ∨
  (z.1 = w.1 ∧ (z.2 + 1 = w.2 ∨ w.2 + 1 = z.2))

/-- A core vertex and a guarded vertex see the same bonds in either torus
provided its period is at least `2r+3`. -/
theorem torusOffset_adj_iff {L r : ℕ} [NeZero L] [Fact (1 < L)]
    (hL : 2 * r + 3 ≤ L) (v : TorusVertex L L) {z w : ℤ × ℤ}
    (hz : inOffsetBox r z) (hw : inOffsetBox (r + 1) w) :
    (torusGraph L L).Adj (torusOffset v z) (torusOffset v w) ↔ coordinateAdjacent z w := by
  obtain ⟨hzx, hzy⟩ := hz
  obtain ⟨hwx, hwy⟩ := hw
  simp only [abs_le] at hzx hzy hwx hwy
  rw [torusGraph_adj]
  constructor
  · rintro (⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩)
    · refine Or.inl ⟨int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
        (add_left_cancel hy), Or.inl ?_⟩
      apply int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
      exact add_left_cancel (by simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using hx)
    · refine Or.inl ⟨int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
        (add_left_cancel hy), Or.inr ?_⟩
      apply int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
      exact add_left_cancel (by simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using hx)
    · refine Or.inr ⟨int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
        (add_left_cancel hx), Or.inl ?_⟩
      apply int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
      exact add_left_cancel (by simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using hy)
    · refine Or.inr ⟨int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
        (add_left_cancel hx), Or.inr ?_⟩
      apply int_eq_of_cast_zmod_eq (L := L) (by rw [abs_lt]; omega)
      exact add_left_cancel (by simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using hy)
  · rintro (⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩)
    · exact Or.inl ⟨by simp [torusOffset, hy], Or.inl (by
        simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using
          congrArg (fun t : ℤ ↦ v.1 + (t : ZMod L)) hx)⟩
    · exact Or.inl ⟨by simp [torusOffset, hy], Or.inr (by
        simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using
          congrArg (fun t : ℤ ↦ v.1 + (t : ZMod L)) hx)⟩
    · exact Or.inr ⟨by simp [torusOffset, hx], Or.inl (by
        simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using
          congrArg (fun t : ℤ ↦ v.2 + (t : ZMod L)) hy)⟩
    · exact Or.inr ⟨by simp [torusOffset, hx], Or.inr (by
        simpa only [torusOffset, Int.cast_add, Int.cast_one, ← add_assoc] using
          congrArg (fun t : ℤ ↦ v.2 + (t : ZMod L)) hy)⟩

private theorem inOffsetBox_mono {r s : ℕ} {z : ℤ × ℤ} (hrs : r ≤ s)
    (hz : inOffsetBox r z) : inOffsetBox s z :=
  ⟨hz.1.trans (by exact_mod_cast hrs), hz.2.trans (by exact_mod_cast hrs)⟩

/-- The torus vertices with an integer displacement in the given offset box. -/
abbrev TorusOffsetGuard {L : ℕ} (root : TorusVertex L L) (r : ℕ) :=
  {v : TorusVertex L L // ∃ z, inOffsetBox r z ∧ torusOffset root z = v}

/-- Reduction modulo the period is a bijection on the guard coordinates. -/
noncomputable def torusOffsetGuardEquiv {L r : ℕ} (h : 2 * r < L) (root : TorusVertex L L) :
    {z // inOffsetBox r z} ≃ TorusOffsetGuard root r :=
  Equiv.ofBijective (fun z => ⟨torusOffset root z.1, z.1, z.2, rfl⟩) (by
    constructor
    · intro z w h_eq
      exact Subtype.ext (torusOffset_inj_of_inBox h root z.2 w.2 (congrArg Subtype.val h_eq))
    · rintro ⟨v, z, hz, h_eq⟩
      exact ⟨⟨z, hz⟩, Subtype.ext h_eq⟩)

@[simp] theorem torusOffsetGuardEquiv_apply_val {L r : ℕ} (h : 2 * r < L)
    (root : TorusVertex L L) (z : {z // inOffsetBox r z}) :
    (torusOffsetGuardEquiv h root z).1 = torusOffset root z.1 := rfl

theorem torusOffsetGuardEquiv_symm_offset {L r : ℕ} (h : 2 * r < L)
    (root : TorusVertex L L) (v : TorusOffsetGuard root r) :
    torusOffset root ((torusOffsetGuardEquiv h root).symm v).1 = v.1 :=
  congrArg Subtype.val ((torusOffsetGuardEquiv h root).apply_symm_apply v)

/-- Finite search recovers the unique guard coordinates. -/
theorem torusGuardOffsetCandidates_eq_singleton {L r : ℕ} (h : 2 * r < L)
    (root : TorusVertex L L) (v : TorusOffsetGuard root r) :
    torusGuardOffsetCandidates root r v.1 = {((torusOffsetGuardEquiv h root).symm v).1} := by
  ext z
  simp only [torusGuardOffsetCandidates, Finset.mem_filter, mem_integerOffsetBox,
    Finset.mem_singleton]
  let lift := (torusOffsetGuardEquiv h root).symm v
  have hlift : torusOffset root lift.1 = v.1 := torusOffsetGuardEquiv_symm_offset h root v
  change inOffsetBox r z ∧ torusOffset root z = v.1 ↔ z = lift.1
  constructor
  · rintro ⟨hz, he⟩
    exact torusOffset_inj_of_inBox h root hz lift.2 (he.trans hlift.symm)
  · rintro rfl
    exact ⟨lift.2, hlift⟩

/-- Translate the common guard coordinates from one torus to another. -/
noncomputable def torusGuardTransport {L M r : ℕ} (hL : 2 * r < L) (hM : 2 * r < M)
    (root : TorusVertex L L) (target : TorusVertex M M) :
    TorusOffsetGuard root r ≃ TorusOffsetGuard target r :=
  (torusOffsetGuardEquiv hL root).symm.trans (torusOffsetGuardEquiv hM target)

/-- The closed radius-`r` box and all neighbors of its vertices lie in the one-site guard. -/
theorem torusOffset_adj_into_guard {L r : ℕ} [NeZero L] [Fact (1 < L)]
    (root : TorusVertex L L) {z : ℤ × ℤ} {w : TorusVertex L L} (hz : inOffsetBox r z)
    (h_adj : (torusGraph L L).Adj (torusOffset root z) w) :
    ∃ y, inOffsetBox (r + 1) y ∧ torusOffset root y = w := by
  let walk : (torusGraph L L).Walk (torusOffset root z) w := .cons h_adj .nil
  obtain ⟨a, b, hab, he⟩ := torus_walk_integer_displacement walk
  have hab' : a.natAbs + b.natAbs ≤ 1 := by simpa [walk] using hab
  have ha_nat : a.natAbs ≤ 1 := by omega
  have hb_nat : b.natAbs ≤ 1 := by omega
  have ha : |a| ≤ (1 : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha_nat
  have hb : |b| ≤ (1 : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat
  obtain ⟨hx, hy⟩ := hz
  refine ⟨(z.1 + a, z.2 + b), ?_, ?_⟩
  · constructor
    · dsimp
      rw [abs_le] at hx ha ⊢
      omega
    · dsimp
      rw [abs_le] at hy hb ⊢
      omega
  · simpa only [torusOffset, Int.cast_add, add_assoc] using he.symm

/-- A finite set of lifted offsets interpreted as active torus sites. -/
def torusOffsetSupport {L : ℕ} (root : TorusVertex L L) (Z : Finset (ℤ × ℤ)) :
    Finset (TorusVertex L L) := Z.image (torusOffset root)

private theorem torusOffsetSupport_in_guard {L r : ℕ} {root : TorusVertex L L}
    {Z : Finset (ℤ × ℤ)} (hZ : ∀ z ∈ Z, inOffsetBox r z)
    {v : TorusVertex L L} (hv : v ∈ torusOffsetSupport root Z) :
    ∃ z, inOffsetBox (r + 1) z ∧ torusOffset root z = v := by
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hv
  exact ⟨z, inOffsetBox_mono (Nat.le_succ _) (hZ z hz), he⟩

private theorem torusGuard_active_iff {L r : ℕ} {root : TorusVertex L L}
    (h : 2 * (r + 1) < L) {Z : Finset (ℤ × ℤ)} (hZ : ∀ z ∈ Z, inOffsetBox r z)
    (v : TorusOffsetGuard root (r + 1)) :
    v.1 ∈ torusOffsetSupport root Z ↔ ((torusOffsetGuardEquiv h root).symm v).1 ∈ Z := by
  constructor
  · intro hv
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hv
    let z' : {z // inOffsetBox (r + 1) z} := ⟨z, inOffsetBox_mono (Nat.le_succ _) (hZ z hz)⟩
    have he' : torusOffsetGuardEquiv h root z' = v := Subtype.ext he
    rw [← he', Equiv.symm_apply_apply]
    exact hz
  · intro hv
    exact Finset.mem_image.mpr ⟨_, hv, torusOffsetGuardEquiv_symm_offset h root v⟩

private theorem torusGuardTransport_active_iff {L M r : ℕ} {root : TorusVertex L L}
    {target : TorusVertex M M} (hL : 2 * (r + 1) < L) (hM : 2 * (r + 1) < M)
    {Z : Finset (ℤ × ℤ)} (hZ : ∀ z ∈ Z, inOffsetBox r z) (v : TorusOffsetGuard root (r + 1)) :
    v.1 ∈ torusOffsetSupport root Z ↔ (torusGuardTransport hL hM root target v).1 ∈ torusOffsetSupport target Z := by
  rw [torusGuard_active_iff hL hZ, torusGuard_active_iff hM hZ]
  simp only [torusGuardTransport, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem torusGuardTransport_adj_iff {L M r : ℕ} [NeZero L] [NeZero M]
    [Fact (1 < L)] [Fact (1 < M)] (hL : 2 * r + 3 ≤ L) (hM : 2 * r + 3 ≤ M)
    (root : TorusVertex L L) (target : TorusVertex M M) {Z : Finset (ℤ × ℤ)}
    (hZ : ∀ z ∈ Z, inOffsetBox r z) (a b : TorusOffsetGuard root (r + 1))
    (h : a.1 ∈ torusOffsetSupport root Z ∨ b.1 ∈ torusOffsetSupport root Z) :
    let f := torusGuardTransport (show 2 * (r + 1) < L by omega) (show 2 * (r + 1) < M by omega) root target
    (torusGraph L L).Adj a.1 b.1 ↔ (torusGraph M M).Adj (f a).1 (f b).1 := by
  intro f
  have hL' : 2 * (r + 1) < L := by omega
  have hM' : 2 * (r + 1) < M := by omega
  have h_core (a b : TorusOffsetGuard root (r + 1)) (ha : a.1 ∈ torusOffsetSupport root Z) :
      (torusGraph L L).Adj a.1 b.1 ↔ (torusGraph M M).Adj (f a).1 (f b).1 := by
    let z := (torusOffsetGuardEquiv hL' root).symm a
    let w := (torusOffsetGuardEquiv hL' root).symm b
    have hz : inOffsetBox r z.1 := hZ _ ((torusGuard_active_iff hL' hZ a).mp ha)
    have ha_src : torusOffset root z.1 = a.1 := torusOffsetGuardEquiv_symm_offset hL' root a
    have hb_src : torusOffset root w.1 = b.1 := torusOffsetGuardEquiv_symm_offset hL' root b
    have ha_dst : (f a).1 = torusOffset target z.1 := rfl
    have hb_dst : (f b).1 = torusOffset target w.1 := rfl
    rw [← ha_src, ← hb_src, ha_dst, hb_dst, torusOffset_adj_iff hL root hz w.2,
      torusOffset_adj_iff hM target hz w.2]
  rcases h with ha | hb
  · exact h_core a b ha
  · exact ((torusGraph L L).adj_comm a.1 b.1).trans
      ((h_core b a hb).trans ((torusGraph M M).adj_comm (f b).1 (f a).1))

private theorem torusOffsetSupport_edge_in_guard {L r : ℕ} [NeZero L] [Fact (1 < L)]
    (root : TorusVertex L L) {Z : Finset (ℤ × ℤ)} (hZ : ∀ z ∈ Z, inOffsetBox r z)
    (e : TouchEdge (torusGraph L L) (torusOffsetSupport root Z)) :
    (∃ z, inOffsetBox (r + 1) z ∧ torusOffset root z = e.1.1.1) ∧
    (∃ z, inOffsetBox (r + 1) z ∧ torusOffset root z = e.1.1.2) := by
  rcases e.2 with h_left | h_right
  · have h_ad := e.1.2.2
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h_left
    rw [← he] at h_ad
    exact ⟨torusOffsetSupport_in_guard hZ h_left, torusOffset_adj_into_guard root (hZ z hz) h_ad⟩
  · have h_ad := e.1.2.2.symm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h_right
    rw [← he] at h_ad
    exact ⟨torusOffset_adj_into_guard root (hZ z hz) h_ad, torusOffsetSupport_in_guard hZ h_right⟩

/-- The guarded neighborhoods of the same offsets in two tori agree on all active bonds. -/
noncomputable def torusOffsetSupportIso {L M r : ℕ} [NeZero L] [NeZero M]
    [Fact (1 < L)] [Fact (1 < M)] (hL : 2 * r + 3 ≤ L) (hM : 2 * r + 3 ≤ M)
    (root : TorusVertex L L) (target : TorusVertex M M) (Z : Finset (ℤ × ℤ))
    (hZ : ∀ z ∈ Z, inOffsetBox r z) :
    SupportIncidenceIso (torusGraph L L) (torusOffsetSupport root Z)
      (torusGraph M M) (torusOffsetSupport target Z) := by
  have hL' : 2 * (r + 1) < L := by omega
  have hM' : 2 * (r + 1) < M := by omega
  let g : GuardedSupportTransport (torusGraph L L) (torusOffsetSupport root Z)
      (torusGraph M M) (torusOffsetSupport target Z)
      {x | ∃ z, inOffsetBox (r + 1) z ∧ torusOffset root z = x}
      {x | ∃ z, inOffsetBox (r + 1) z ∧ torusOffset target z = x} :=
    { vertices := torusGuardTransport hL' hM' root target
      source_active := fun _ h => torusOffsetSupport_in_guard hZ h
      target_active := fun _ h => torusOffsetSupport_in_guard hZ h
      source_edges := torusOffsetSupport_edge_in_guard root hZ
      target_edges := torusOffsetSupport_edge_in_guard target hZ
      active_iff := torusGuardTransport_active_iff hL' hM' hZ
      adjacency_iff := torusGuardTransport_adj_iff hL hM root target hZ }
  exact g.toSupportIncidenceIso

/-- Enumerate the finite offset box and keep the offsets of active sites. -/
def torusSupportOffsets {L : ℕ} (root : TorusVertex L L) (r : ℕ)
    (U : Finset (TorusVertex L L)) : Finset (ℤ × ℤ) :=
  (integerOffsetBox r).filter fun z => torusOffset root z ∈ U

theorem torusSupportOffsets_inBox {L r : ℕ} {root : TorusVertex L L}
    {U : Finset (TorusVertex L L)} {z : ℤ × ℤ}
    (hz : z ∈ torusSupportOffsets root r U) : inOffsetBox r z :=
  mem_integerOffsetBox.mp (Finset.mem_filter.mp hz).1

theorem torusOffsetSupport_supportOffsets {L r : ℕ} {root : TorusVertex L L}
    {U : Finset (TorusVertex L L)}
    (hU : ∀ u ∈ U, ∃ z, inOffsetBox r z ∧ torusOffset root z = u) :
    torusOffsetSupport root (torusSupportOffsets root r U) = U := by
  ext v
  constructor
  · intro hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hz).2
  · intro hv
    obtain ⟨z, hz, he⟩ := hU v hv
    exact Finset.mem_image.mpr ⟨z,
      Finset.mem_filter.mpr ⟨mem_integerOffsetBox.mpr hz, he ▸ hv⟩, he⟩

/-- Identify the support with the image of its enumerated offsets on the guarded torus. -/
noncomputable def guardedTorusSupportIso {L r : ℕ} [NeZero L] [Fact (1 < L)]
    [NeZero (2 * r + 3)] [Fact (1 < 2 * r + 3)] (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (target : TorusVertex (2 * r + 3) (2 * r + 3))
    (U : Finset (TorusVertex L L)) (hU : U ⊆ torusPrefixBall root r) :
    SupportIncidenceIso (torusGraph L L) U (torusGraph (2 * r + 3) (2 * r + 3))
      (torusOffsetSupport target (torusSupportOffsets root r U)) := by
  have h_support : torusOffsetSupport root (torusSupportOffsets root r U) = U :=
    torusOffsetSupport_supportOffsets (fun _ hu => torusPrefixBall_fits_offsetBox (hU hu))
  let iso := torusOffsetSupportIso hL le_rfl root target (torusSupportOffsets root r U)
    (fun _ hz => torusSupportOffsets_inBox hz)
  exact cast (congrArg (fun S => SupportIncidenceIso (torusGraph L L) S
    (torusGraph (2 * r + 3) (2 * r + 3))
    (torusOffsetSupport target (torusSupportOffsets root r U))) h_support) iso

/-- The support in a radius-`r` ball has the same incidence in a torus of period `2r+3`.
The identification depends on the support and the centers of the two tori. -/
theorem exists_guarded_torus_support_iso {L r : ℕ} [NeZero L] [Fact (1 < L)]
    [NeZero (2 * r + 3)] [Fact (1 < 2 * r + 3)] (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (target : TorusVertex (2 * r + 3) (2 * r + 3))
    (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    ∃ S : Finset (TorusVertex (2 * r + 3) (2 * r + 3)),
      Nonempty (SupportIncidenceIso (torusGraph L L) U (torusGraph (2 * r + 3) (2 * r + 3)) S) := by
  exact ⟨torusOffsetSupport target (torusSupportOffsets root r U),
    ⟨guardedTorusSupportIso hL root target U hU⟩⟩

/-- Contract the explicitly enumerated guarded support using transported rows. -/
theorem partialContraction_eq_guarded_torus {L r D p : ℕ} [NeZero L] [Fact (1 < L)]
    [NeZero (2 * r + 3)] [Fact (1 < 2 * r + 3)] (hL : 2 * r + 3 ≤ L) (hD : D ≠ 0)
    (root : TorusVertex L L) (target : TorusVertex (2 * r + 3) (2 * r + 3))
    (A : SiteRows (torusGraph L L) D p) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    partialContraction A U =
      partialContraction ((guardedTorusSupportIso hL root target U hU).transportRows A)
        (torusOffsetSupport target (torusSupportOffsets root r U)) :=
  partialContraction_transportRows (guardedTorusSupportIso hL root target U hU) A hD

/-- A partial contraction supported in a radius-`r` ball can be transferred to a
square torus of period `2r+3`, preserving the normalized value. -/
theorem partialContraction_reduce_guarded_torus {L r D p : ℕ} [NeZero L] [Fact (1 < L)]
    [NeZero (2 * r + 3)] [Fact (1 < 2 * r + 3)] (hL : 2 * r + 3 ≤ L) (hD : D ≠ 0)
    (root : TorusVertex L L) (target : TorusVertex (2 * r + 3) (2 * r + 3))
    (A : SiteRows (torusGraph L L) D p) (U : Finset (TorusVertex L L))
    (hU : U ⊆ torusPrefixBall root r) :
    ∃ (S : Finset (TorusVertex (2 * r + 3) (2 * r + 3)))
      (B : SiteRows (torusGraph (2 * r + 3) (2 * r + 3)) D p),
      partialContraction A U = partialContraction B S := by
  exact ⟨_, _, partialContraction_eq_guarded_torus hL hD root target A U hU⟩

end PEPSProofs
