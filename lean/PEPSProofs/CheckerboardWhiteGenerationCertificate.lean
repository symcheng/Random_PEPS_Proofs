import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Finite arithmetic for Proposition `fd:prop:checkerwhitegeneration`.
The local matrix and scalar inputs are the tariffs in the manuscript.
The outer sites are classified as ordinary, already selected, or deleted.

Applying the arithmetic to the squared Hilbert–Schmidt error still uses
the common-output factorization, the protected local matrix, scalar and
centered tariffs under the same-sample Born tilt, and the eight source
estimates. The finite arm patterns are written in planar coordinates. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private abbrev Point := ℤ × ℤ
private abbrev CutType := ℕ × ℕ

private def scale : ℕ := 10 ^ 13
private def limit : ℕ := 9999 * (scale / 10000)
private def farCharge : ℚ := 889 / 1000

private def cutTypes : List CutType :=
  [(1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)]

def endpointWeight (black : Bool) (s t : ℕ) : ℚ :=
  if s = 0 then 1
  else
    let table := if black then
      #[8778281, 1528139, 266021, 46310, 8914147, 1551792, 270139, 9052117, 1575810, 9192224]
      else #[7466411, 999720, 152175, 23164, 5831699, 887687, 135122, 5178173, 788209, 4597884]
    (table.getD (cutTypes.idxOf (s,t)) 0 : ℚ) / 10 ^ 7

private def rowCount (black : Bool) : ℕ := if black then 1 else 2

def beta (black : Bool) (s t : ℕ) : ℚ :=
  if s = 0 then 1 else
    let a := rowCount black * 6 ^ t
    ((a * 35 ^ s : ℕ) : ℚ) / (((a * 6 ^ s : ℕ) : ℚ) ^ 2 - 1)

private def roundedRoot (q : ℚ) : ℚ :=
  let unit : ℕ := 10 ^ 15
  let x := q * (unit : ℚ) ^ 2
  let n := Nat.sqrt (x.num.toNat / x.den)
  ((n + if ((n * n : ℕ) : ℚ) < x then 1 else 0 : ℕ) : ℚ) / unit

private def inverseSecond (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 / (((n : ℚ) - 1) * ((n : ℚ) - 2))

private def charges (black : Bool) (s t : ℕ) : ℚ × ℚ :=
  if black && s == 1 && t == 0 then (1076 / 1000, 210 / 1000) else
    let a := rowCount black * 6 ^ t
    let k := a * 6 ^ s
    let full := 2 * 6 ^ (s + t)
    (roundedRoot (inverseSecond k * inverseSecond full) * (35 / 36 : ℚ) ^ s / a,
     roundedRoot (inverseSecond k * inverseSecond full * (1 + 2 / (k : ℚ)) * (1 + 2 / (full : ℚ))) *
       beta black s t / k)

private def blackMatrix (t : ℕ) : ℚ :=
  if t = 3 then beta true 1 t * (1 - 1 / ((6 : ℚ) ^ (1 + t)))
  else (charges true 1 t).1

private def singleton (black : Bool) (s t : ℕ) : ℚ :=
  if (s, t) = (1, 0) then
    if black then 1164 / 1000 else 72339 / 100000
  else
    let k := rowCount black * 6 ^ (s + t)
    let (a, b) := charges black s t
    a * (1 + 3 / ((k : ℚ) + 1)) + (1 - 1 / (k : ℚ)) * b

private def scaledCeil (q : ℚ) : ℕ :=
  (q.num.toNat * scale + q.den - 1) / q.den

private def gridRoot (q : ℕ) : ℕ :=
  let n := Nat.sqrt (q * scale)
  n + if n * n < q * scale then 1 else 0

private def gridMul (x y : ℕ) : ℕ := (x * y + scale - 1) / scale

private theorem le_quotient_ceiling (m d : ℕ) (hd : 0 < d) :
    m ≤ d * ((m + d - 1) / d) := by
  have hr := Nat.mod_lt (m + d - 1) hd
  have he := Nat.mod_add_div (m + d - 1) d
  omega

theorem gridMul_rounds_up (x y : ℕ) : x * y ≤ scale * gridMul x y :=
  le_quotient_ceiling _ _ (by decide)

theorem scaledCeil_rounds_up {x : ℚ} (hx : 0 ≤ x) : x ≤ (scaledCeil x : ℚ) / scale := by
  have hNum : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have h := le_quotient_ceiling (x.num.toNat * scale) x.den x.den_pos
  have h' : (x.num.toNat : ℚ) * (scale : ℚ) ≤ (scaledCeil x : ℚ) * x.den := by
    dsimp only [scaledCeil]
    exact_mod_cast (by simpa only [mul_comm x.den] using h :
      x.num.toNat * scale ≤ ((x.num.toNat * scale + x.den - 1) / x.den) * x.den)
  conv_lhs => rw [← Rat.num_div_den x]
  rw [div_le_div_iff₀ (by exact_mod_cast x.den_pos) (by decide), ← hNum]
  exact h'

theorem gridRoot_rounds_up (x : ℕ) : x * scale ≤ gridRoot x * gridRoot x := by
  dsimp only [gridRoot]
  split
  · exact (Nat.lt_succ_sqrt _).le
  · simpa using Nat.le_of_not_gt ‹¬_›

theorem roundedRoot_rounds_up {x : ℚ} (hx : 0 ≤ x) : x ≤ roundedRoot x ^ 2 := by
  let unit : ℕ := 10 ^ 15
  let y := x * (unit : ℚ) ^ 2
  let n := Nat.sqrt (y.num.toNat / y.den)
  have hY : 0 ≤ y := by dsimp only [y]; positivity
  have hNum : ((y.num.toNat : ℕ) : ℚ) = (y.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hY)
  have hNat : y.num.toNat < (n + 1) ^ 2 * y.den :=
    (Nat.div_lt_iff_lt_mul y.den_pos).mp (Nat.lt_succ_sqrt' _)
  have hRat : (y.num.toNat : ℚ) < ((n : ℚ) + 1) ^ 2 * y.den := by exact_mod_cast hNat
  have hUpper : y < ((n : ℚ) + 1) ^ 2 := by
    rw [← Rat.num_div_den y, div_lt_iff₀ (by exact_mod_cast y.den_pos), ← hNum]
    exact hRat
  change x ≤ (((n + if ((n * n : ℕ) : ℚ) < y then 1 else 0 : ℕ) : ℚ) / (unit : ℚ)) ^ 2
  rw [div_pow, le_div_iff₀ (by positivity)]
  change y ≤ _
  split
  · exact (by push_cast; exact hUpper.le)
  · rename_i hn
    have h : y ≤ ((n * n : ℕ) : ℚ) := le_of_not_gt hn
    simpa only [Nat.add_zero, Nat.cast_mul, pow_two] using h

/-- The far-spectator bound and the detached white bound, checked for
every cut type including the types with no surviving input. -/
theorem detached_and_far_certificate :
    cutTypes.all (fun (s,t) ↦
      if s + t < 4 then decide (beta false s t ≤ farCharge * endpointWeight false s t)
      else decide (beta false s t * (1 - 1 / (2 * (6 : ℚ) ^ 4)) <
        (9999 / 10000 : ℚ) * endpointWeight false s t)) = true := by decide +kernel

private theorem cutType_mem {s t : ℕ} (hs : 0 < s) (ht : s + t ≤ 4) : (s,t) ∈ cutTypes := by
  have hs₄ : s ≤ 4 := by omega
  have ht₃ : t ≤ 3 := by omega
  interval_cases s <;> interval_cases t <;> simp_all [cutTypes]

/-- Every non-detached old white spectator costs at most (0.889) of
its tabulated weight when moved to the scalar part. -/
theorem white_far_spectator_le {s t : ℕ} (hs : 0 < s) (ht : s + t < 4) :
    beta false s t ≤ (889 / 1000 : ℚ) * endpointWeight false s t := by
  have h := List.all_eq_true.mp detached_and_far_certificate (s,t) (cutType_mem hs ht.le)
  change (if s + t < 4 then decide (beta false s t ≤ farCharge * endpointWeight false s t)
    else decide (beta false s t * (1 - 1 / (2 * (6 : ℚ) ^ 4)) <
      (9999 / 10000 : ℚ) * endpointWeight false s t)) = true at h
  rw [ite_eq_left ht] at h
  exact of_decide_eq_true h

/-- When no inputs survive, the common normalized white output has the
claimed strict contraction relative to its tabulated weight. -/
theorem white_detached_rate_lt {s t : ℕ} (hs : 0 < s) (ht : s + t = 4) :
    beta false s t * (1 - 1 / (2 * (6 : ℚ) ^ 4)) <
      (9999 / 10000 : ℚ) * endpointWeight false s t := by
  have h := List.all_eq_true.mp detached_and_far_certificate (s,t) (cutType_mem hs ht.le)
  simpa [ht] using h

/-- White endpoint weights are positive on the legal cuts. -/
theorem white_endpointWeight_pos {s t : ℕ} (hCut : s + t ≤ 4) :
    0 < endpointWeight false s t := by
  have hs : s ≤ 4 := by omega
  have ht : t ≤ 4 := by omega
  interval_cases s <;> interval_cases t <;> first | omega | decide +kernel

/-- White trace factors are positive on the legal cuts. -/
theorem white_beta_pos {s t : ℕ} (hCut : s + t ≤ 4) :
    0 < beta false s t := by
  have hs : s ≤ 4 := by omega
  have ht : t ≤ 4 := by omega
  interval_cases s <;> interval_cases t <;> first | omega | decide +kernel

/-- Adding traced legs to a legal white cut can only decrease its endpoint weight. -/
theorem white_endpointWeight_trace_antitone {s t t' : ℕ} (hTrace : t ≤ t')
    (hCut : s + t' ≤ 4) : endpointWeight false s t' ≤ endpointWeight false s t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [endpointWeight]
  · have hs₄ : s ≤ 4 := by omega
    have ht₃ : t ≤ 3 := by omega
    have ht'₃ : t' ≤ 3 := by omega
    interval_cases s <;> interval_cases t <;> interval_cases t' <;> first | omega | decide +kernel

/-- Adding traced legs to a legal white cut can only decrease its trace factor. -/
theorem white_beta_trace_antitone {s t t' : ℕ} (hTrace : t ≤ t')
    (hCut : s + t' ≤ 4) : beta false s t' ≤ beta false s t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [beta]
  · have hs₄ : s ≤ 4 := by omega
    have ht₃ : t ≤ 3 := by omega
    have ht'₃ : t' ≤ 3 := by omega
    interval_cases s <;> interval_cases t <;> interval_cases t' <;> first | omega | decide +kernel

private def axes : List Point := [(1,0), (0,1), (-1,0), (0,-1)]
private def king : List Point := [(1,0), (1,1), (0,1), (-1,1), (-1,0), (-1,-1), (0,-1), (1,-1)]
private def halfspace : List Point :=
  [(1,2), (2,1), (2,-1), (1,-2), (-1,-2), (-2,-1), (-2,1), (-1,2)]

private def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
private def neighbors (p : Point) : List Point := axes.map (add p)

private def source (black : Bool) (center : Point) (legs : List Point) : ℚ :=
  let prices : Array ℕ := #[771, 1072, 1214, 806, 424, 1402, 1424, 1460]
  let kind := match legs with
    | [_] => 0
    | [a,b] => if add a b = add center center then 1 else 2
    | [_,_,_] => 3
    | _ => 8
  (prices.getD ((if black then 4 else 0) + kind) 0 : ℚ) / 20000 *
    endpointWeight black 1 0 ^ legs.length

def terminalSum (g : ℕ → ℕ → ℚ) (s t d : ℕ) : ℚ :=
  ((List.range (d + 1)).map fun j ↦
    (d.choose j : ℚ) / (6 : ℚ) ^ (d - j) * g (s + j) (t + d - j)).sum

private def allowed (selected : Bool) (old arms : ℕ) : List CutType :=
  let cap := 4 - arms
  ((List.range (cap + 1)).flatMap fun s ↦ (List.range (cap + 1 - s)).map fun t ↦ (s,t)).filter
    fun (s,t) ↦ decide (0 < s) == selected && decide (old ≤ s + t)

def matrixFactor (selected : Bool) (old arms d : ℕ) : ℚ :=
  (((allowed selected old arms).map fun (s,t) ↦
    terminalSum (endpointWeight false) s t d / endpointWeight false s t).foldl max 0)

def scalarFactor (selected : Bool) (old arms d : ℕ) (extra : Bool := false) : ℚ :=
  (((allowed selected old arms).map fun (s,t) ↦
    (terminalSum (beta false) s t d / endpointWeight false s t) *
      if extra then endpointWeight false 1 (s + t + d) else 1).foldl max 0)

private theorem allowed_mem {s t h arms : ℕ} (hOld : h ≤ s + t) (hCap : s + t ≤ 4 - arms) :
    (s, t) ∈ allowed (decide (0 < s)) h arms := by
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hOld]⟩
  exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem whiteFoldMax_ge_init (xs : List ℚ) (v : ℚ) : v ≤ xs.foldl max v := by
  induction xs generalizing v with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left _ _) (ih _)

private theorem whiteFoldMax_ge_mem {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) (v : ℚ) :
    x ≤ xs.foldl max v := by
  induction xs generalizing v with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right v x).trans (whiteFoldMax_ge_init ys (max v x))
    · exact ih hx (max v y)

/-- An eligible old white cut contributes a matrix factor at most the
maximum used in the generation certificate. -/
theorem matrixFactor_ge_terminal {s t h arms d : ℕ} (hOld : h ≤ s + t)
    (hCap : s + t ≤ 4 - arms) :
    terminalSum (endpointWeight false) s t d / endpointWeight false s t ≤
      matrixFactor (decide (0 < s)) h arms d :=
  whiteFoldMax_ge_mem (List.mem_map.mpr ⟨(s, t), allowed_mem hOld hCap, rfl⟩) 0

/-- An eligible old white cut contributes a scalar factor at most the
maximum used in the generation certificate, including its terminal
weight when the scalar exit keeps a leg at this site. -/
theorem scalarFactor_ge_terminal {s t h arms d : ℕ} (extra : Bool) (hOld : h ≤ s + t)
    (hCap : s + t ≤ 4 - arms) :
    (terminalSum (beta false) s t d / endpointWeight false s t) *
        (if extra then endpointWeight false 1 (s + t + d) else 1) ≤
      scalarFactor (decide (0 < s)) h arms d extra :=
  whiteFoldMax_ge_mem (List.mem_map.mpr ⟨(s, t), allowed_mem hOld hCap, rfl⟩) 0

private structure OuterWhite where
  spot : Point
  state : ℕ
  old : ℕ
  incident : List Point
  deriving BEq

private def OuterWhite.count (v : OuterWhite) (prior : List Point) : ℕ :=
  (v.incident.filter (fun b ↦ prior.contains b)).length

private def OuterWhite.matrix (v : OuterWhite) (prior : List Point) : ℚ :=
  matrixFactor (v.state == 1) v.old v.incident.length (v.count prior)

private def OuterWhite.scalar (v : OuterWhite) (prior : List Point) (extra : Bool := false) : ℚ :=
  scalarFactor (v.state == 1) v.old v.incident.length (v.count prior) extra

private def choiceWeight (n j : ℕ) : ℚ := 1 / (6 : ℚ) ^ (n - j)

private structure BranchPrice where
  count : ℕ
  matrix : ℕ
  emissions : List ℕ

private def forest (arms : List Point) (outer : List OuterWhite) (empty : Bool) :
    Option (List BranchPrice × ℚ) := do
  let active := outer.filter fun v ↦ v.state != 2
  let pre (b : Point) := (outer.filter fun v ↦ v.state == 2 && v.incident.contains b).length
  let old := (active.map fun v ↦ v.scalar []).prod
  let mut rows := []
  for order in arms.sublists do
    let mut prior : List Point := []
    let mut matrixPrefix : ℚ := 1
    let mut emissions : List ℕ := []
    for b in order do
      let col := pre b
      let rest := order.drop (prior.length + 1)
      let children := active.filter fun v ↦ v.incident.contains b
      let mut scalar : ℚ := 0
      if col < 3 then
        let remaining := (rest.map fun v ↦ beta true 1 (pre v)).prod
        let spectator := (active.map fun v ↦ v.scalar prior).prod
        let mut actual : ℚ := 0
        let mut stars : ℚ := 0
        for selected in children.sublists do
          if !selected.isEmpty then
            let dropWeight := choiceWeight children.length selected.length
            let mut actualProd := (active.map fun v ↦ v.scalar prior (selected.contains v)).prod
            let seeded := source false b (selected.map OuterWhite.spot)
            let mut sourceProd := seeded * spectator
            if empty && rest.isEmpty then
              let omitted := choiceWeight ((active.map fun v ↦ v.count prior).sum) 0
              actualProd := actualProd -
                omitted * (selected.map fun v ↦ endpointWeight false 1 (v.old + v.count prior)).prod
              sourceProd := sourceProd - omitted * seeded
            if actualProd < 0 || sourceProd < 0 then none else pure ()
            actual := actual + dropWeight * actualProd
            stars := stars + dropWeight * sourceProd
        scalar := matrixPrefix * remaining * (charges true 1 col).2 * min actual stars
      emissions := scaledCeil scalar :: emissions
      prior := b :: prior
      matrixPrefix := matrixPrefix * blackMatrix col
    let mut matrix := matrixPrefix * (active.map fun v ↦ v.matrix order).prod
    if empty then
      matrix := matrix - matrixPrefix * choiceWeight ((active.map fun v ↦ v.count order).sum) 0
      if let some b := order.getLast? then
        if pre b < 3 then
          let prev := order.dropLast
          let omitted := choiceWeight ((active.map fun v ↦ v.count prev).sum) 0
          let children := active.filter fun v ↦ v.incident.contains b
          let fresh := ((children.sublists.filter fun choice ↦ !choice.isEmpty).map fun choice ↦
            choiceWeight children.length choice.length *
              (choice.map fun v ↦ endpointWeight false 1 (v.old + v.count prev)).prod).sum
          let extra := singleton true 1 (pre b) - blackMatrix (pre b)
          if extra < 0 then none else pure ()
          matrix := matrix + matrixPrefix / blackMatrix (pre b) * extra * omitted * fresh
    if matrix < 0 then none else pure ()
    rows := ⟨order.length, scaledCeil matrix, emissions⟩ :: rows
  let blackSource := (arms.sublists.map fun choice ↦
    choiceWeight arms.length choice.length * source true (0,0) choice).sum
  return (rows, blackSource * old)

private def price (s t arms : ℕ) (data : List BranchPrice × ℚ) (oldCount localCount : ℕ) : ℕ :=
  let (rows, blackSource) := data
  let far := farCharge ^ (oldCount - localCount)
  let farUp := scaledCeil far
  let total := (rows.map fun row ↦
    let norm := gridRoot row.matrix + (row.emissions.map fun e ↦ gridRoot (gridMul e farUp)).sum
    let d := 6 ^ (arms - row.count)
    (gridMul norm norm + d - 1) / d).sum
  let matrix := gridMul total (scaledCeil (1 / endpointWeight false s t))
  if oldCount = 0 then gridMul matrix (scaledCeil (singleton false s t)) else
    let (a,b) := charges false s t
    let scalar := scaledCeil (blackSource * far / endpointWeight false s t)
    let k := 2 * 6 ^ (s + t)
    let cross := min (gridRoot (gridMul (scaledCeil a) (scaledCeil b)))
      (scaledCeil ((373 / (100 * (k : ℚ))) * a))
    gridMul (scaledCeil a) matrix + gridMul (scaledCeil b) scalar +
      2 * gridMul cross (gridRoot (gridMul matrix scalar))

private theorem scaledCeil_of_nonpos {x : ℚ} (hx : x ≤ 0) : scaledCeil x = 0 := by
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hn : (x.num : ℚ) ≤ 0 := by
    have h : (x.num : ℚ) / x.den ≤ 0 := (Rat.num_div_den x).trans_le hx
    rwa [div_le_iff₀ hd, zero_mul] at h
  have hZ : x.num.toNat = 0 := Int.toNat_of_nonpos (by exact_mod_cast hn)
  change (x.num.toNat * scale + x.den - 1) / x.den = 0
  rw [hZ, zero_mul, zero_add]
  exact Nat.div_eq_of_lt (by have := x.den_pos; omega)

private theorem scaledCeil_mono {x y : ℚ} (h : x ≤ y) : scaledCeil x ≤ scaledCeil y := by
  by_cases hx : x ≤ 0
  · rw [scaledCeil_of_nonpos hx]
    exact Nat.zero_le _
  · have hx' := lt_of_not_ge hx
    have hy := hx'.trans_le h
    have hScale : (0 : ℚ) < scale := by decide
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have hNum : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx'.le)
    have hBound := h.trans (scaledCeil_rounds_up hy.le)
    have hRatio : (x.num : ℚ) / x.den ≤ (scaledCeil y : ℚ) / scale := (Rat.num_div_den x).trans_le hBound
    have hNat : x.num.toNat * scale ≤ scaledCeil y * x.den := by
      exact_mod_cast (show (x.num.toNat : ℚ) * scale ≤ scaledCeil y * x.den by
        rw [hNum]
        exact (div_le_div_iff₀ hd hScale).mp hRatio)
    change (x.num.toNat * scale + x.den - 1) / x.den ≤ scaledCeil y
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul x.den_pos).mpr
    rw [Nat.succ_mul]
    have := x.den_pos
    omega

private theorem scaledCeil_mul_mono (k : ℚ) {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) :
    scaledCeil (k * x) ≤ scaledCeil (k * y) := by
  by_cases hk : 0 ≤ k
  · exact scaledCeil_mono (mul_le_mul_of_nonneg_left h hk)
  · have hk' := le_of_not_ge hk
    rw [scaledCeil_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk' hx),
      scaledCeil_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk' (hx.trans h))]

private theorem gridRoot_mono {x y : ℕ} (h : x ≤ y) : gridRoot x ≤ gridRoot y := by
  let x₀ := Nat.sqrt (x * scale)
  let y₀ := Nat.sqrt (y * scale)
  have hMul := Nat.mul_le_mul_right scale h
  have hRoot : x₀ ≤ y₀ := Nat.sqrt_le_sqrt hMul
  change x₀ + (if x₀ * x₀ < x * scale then 1 else 0) ≤
    y₀ + (if y₀ * y₀ < y * scale then 1 else 0)
  rcases eq_or_lt_of_le hRoot with heq | hlt
  · rw [heq]
    by_cases h : y₀ * y₀ < x * scale
    · rw [ite_eq_left h, ite_eq_left (h.trans_le hMul)]
    · rw [ite_eq_right h, Nat.add_zero]
      exact Nat.le_add_right _ _
  · have hRound : (if x₀ * x₀ < x * scale then 1 else 0) ≤ 1 := by
      split <;> decide
    exact (Nat.add_le_add_left hRound x₀).trans
      ((Nat.succ_le_of_lt hlt).trans (Nat.le_add_right _ _) : x₀ + 1 ≤
        y₀ + (if y₀ * y₀ < y * scale then 1 else 0))

private theorem gridMul_mono {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    gridMul x y ≤ gridMul x' y' := by
  change (x * y + scale - 1) / scale ≤ (x' * y' + scale - 1) / scale
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul hx hy) scale) 1)

private theorem nonSingletonPrice_oldCount_le (s t armCount : ℕ) (data : List BranchPrice × ℚ)
    {old₁ old₂ localCount : ℕ} (h₁ : 0 < old₁) (h₂ : old₁ ≤ old₂) :
    price s t armCount data old₂ localCount ≤
      price s t armCount data old₁ localCount := by
  rcases data with ⟨rows, blackSource⟩
  let far₁ := farCharge ^ (old₁ - localCount)
  let far₂ := farCharge ^ (old₂ - localCount)
  have hZero : 0 ≤ farCharge := by norm_num [farCharge]
  have hOne : farCharge ≤ 1 := by norm_num [farCharge]
  have hFarPos : 0 ≤ far₂ := pow_nonneg hZero _
  have hFar : far₂ ≤ far₁ := pow_le_pow_of_le_one hZero hOne (Nat.sub_le_sub_right h₂ _)
  let rowNorm (far : ℚ) (row : BranchPrice) :=
    gridRoot row.matrix + (row.emissions.map fun emission ↦
      gridRoot (gridMul emission (scaledCeil far))).sum
  let matrix (far : ℚ) := gridMul ((rows.map fun row ↦
    let norm := rowNorm far row
    let d := 6 ^ (armCount - row.count)
    (gridMul norm norm + d - 1) / d).sum) (scaledCeil (1 / endpointWeight false s t))
  let scalar (far : ℚ) := scaledCeil (blackSource * far / endpointWeight false s t)
  let a := (charges false s t).1
  let b := (charges false s t).2
  let k : ℚ := 2 * 6 ^ (s + t)
  let cross := min (gridRoot (gridMul (scaledCeil a) (scaledCeil b)))
    (scaledCeil ((373 / (100 * k)) * a))
  let answer (far : ℚ) := gridMul (scaledCeil a) (matrix far) + gridMul (scaledCeil b) (scalar far) +
    2 * gridMul cross (gridRoot (gridMul (matrix far) (scalar far)))
  have hNorm (row : BranchPrice) : rowNorm far₂ row ≤ rowNorm far₁ row := by
    apply Nat.add_le_add_left
    exact List.sum_le_sum fun emission _ ↦
      gridRoot_mono (gridMul_mono (le_refl emission) (scaledCeil_mono hFar))
  have hMatrix : matrix far₂ ≤ matrix far₁ := by
    apply gridMul_mono _ (le_refl _)
    apply List.sum_le_sum
    intro row _
    dsimp only
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (gridMul_mono (hNorm row) (hNorm row)) _) 1)
  have hScalar : scalar far₂ ≤ scalar far₁ := by
    dsimp only [scalar]
    rw [mul_div_right_comm blackSource far₂, mul_div_right_comm blackSource far₁]
    exact scaledCeil_mul_mono _ hFarPos hFar
  have hAnswer : answer far₂ ≤ answer far₁ :=
    Nat.add_le_add (Nat.add_le_add (gridMul_mono (le_refl _) hMatrix)
      (gridMul_mono (le_refl _) hScalar)) (Nat.mul_le_mul_left 2
        (gridMul_mono (le_refl _) (gridRoot_mono (gridMul_mono hMatrix hScalar))))
  have hPrice (old : ℕ) (hOld : old ≠ 0) :
      price s t armCount (rows, blackSource) old localCount =
        answer (farCharge ^ (old - localCount)) := by
    change (if old = 0 then _ else _) = _
    rw [ite_eq_right hOld]
  rw [hPrice old₂ (by omega), hPrice old₁ (by omega)]
  exact hAnswer

private def states : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (states n).flatMap fun prior ↦ [0,1,2].map (fun i ↦ i :: prior)

private def kingBit (p : Point) : ℕ := 2 ^ king.idxOf p
private def whiteCoords (p : Point) : Point := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

private def canonicalMask (mask : ℕ) : ℕ :=
  (List.range 4).foldl (fun best r ↦
    let rotated := ((List.range 8).map fun j ↦ if mask.testBit ((2 * r + j) % 8) then 2 ^ j else 0).sum
    let reflected := ((List.range 8).map fun j ↦ if mask.testBit ((2 * r + 8 - j) % 8) then 2 ^ j else 0).sum
    min (min best rotated) reflected) mask

private def sizes : Array ℕ := #[1, 2, 3, 4, 5, 22]
private def initialTable : Array (Array ℕ) := Array.replicate sizes.size (Array.replicate 256 0)

private def armChoices (n : ℕ) : List (List Point) :=
  if n = 2 then [[(1,0),(0,1)], [(1,0),(-1,0)]] else [axes.take n]

private def outerPositions (arms : List Point) : List Point :=
  ((arms.flatMap neighbors).filter (· != (0,0))).eraseDups

private def labelOuter (arms : List Point) (p : Point) (f : ℕ) : OuterWhite :=
  ⟨p, f, ((axes.filter fun v ↦ !arms.contains v).filter fun v ↦ (neighbors p).contains v).length,
    arms.filter fun v ↦ (neighbors p).contains v⟩

private def localTable (s t : ℕ) (arms : List Point) : Option (ℕ × Array (Array ℕ)) := do
  let outside := outerPositions arms
  let visible := (outside.map (kingBit ∘ whiteCoords)).sum
  let mut table := initialTable
  for flags in states outside.length do
    let outer := (outside.zip flags).map fun (p, f) ↦ labelOuter arms p f
    let selected := outer.filter fun p ↦ p.state == 1
    let mask := (selected.map fun p ↦ kingBit (whiteCoords p.spot)).sum
    let full ← forest arms outer false
    let empty ← if selected.isEmpty then forest arms outer true else pure full
    for i in List.range sizes.size do
      let m := sizes.getD i 0
      if selected.length < m then
        let val := price s t arms.length (if m == 1 then empty else full) (m - 1) selected.length
        table := table.modify i fun row ↦ row.modify mask (max val)
  return (visible, table)

private def evaluate : Option (Array (Array ℕ)) := do
  let mut table := initialTable
  for (s,t) in cutTypes do
    let n := 4 - s - t
    if n > 0 then
      for arms in armChoices n do
        let (visible, temp) ← localTable s t arms
        for i in List.range sizes.size do
          let row := temp.getD i #[]
          let mut target := table.getD i #[]
          for mask in List.range 256 do
            let key := canonicalMask mask
            let val := row.getD (mask &&& visible) 0
            target := target.modify key (max val)
          table := table.set! i target
  return table

private def normalize (points : List Point) : List Point :=
  let lo := points.foldl (fun low p ↦ (min low.1 p.1, min low.2 p.2)) (0,0)
  points.map fun p ↦ (p.1 - lo.1, p.2 - lo.2)

private def animals : ℕ → List (List Point)
  | 0 => [[(0,0)]]
  | n + 1 => ((animals n).flatMap fun points ↦
      points.flatMap fun p ↦
        ((king.map (add p)).filter fun q ↦ !points.contains q).map fun q ↦ normalize (q :: points)).eraseDups

private def maskAt (animal : List Point) (p : Point) : ℕ :=
  ((List.range 8).map fun j ↦
    if animal.contains (add p (king[j]?.getD (0,0))) then 2 ^ j else 0).sum

private def partitions : ℕ → List (List ℕ)
  | 1 => [[1]]
  | 2 => [[2], [1,1]]
  | 3 => [[3], [2,1], [1,1,1]]
  | 4 => [[4], [3,1], [2,2], [2,1,1], [1,1,1,1]]
  | _ => []

private def componentWorst (row : Array ℕ) (m : ℕ) : ℕ :=
  ((animals (m - 1)).map fun pts ↦
    ((pts.map fun p ↦ row.getD (canonicalMask (maskAt pts p)) 0).foldl min scale)).foldl max 0

private def smallWorst (row : Array ℕ) (m : ℕ) : ℕ :=
  ((partitions m).map fun parts ↦ (parts.map (componentWorst row)).foldl min scale).foldl max 0

def fitsHalfspace (mask : ℕ) : Bool :=
  halfspace.any fun a ↦ (List.range 8).all fun j ↦
    let p := king[j]?.getD (0,0)
    !mask.testBit j || decide (a.1 * p.1 + a.2 * p.2 < 0)

/-- Every strict linear half-plane of king neighbors is contained in one
of the eight discrete half-planes tested by the certificate. The linear
functional may have zero coefficient or pass through unused neighbors. -/
theorem king_halfplane_is_discrete (mask : ℕ) (a b : ℝ)
    (h : ∀ j ∈ List.range 8, mask.testBit j = true →
      let p := king[j]?.getD (0,0)
      a * (p.1 : ℝ) + b * (p.2 : ℝ) < 0) :
    fitsHalfspace mask = true := by
  have trial (u : Point) (hu : u ∈ halfspace)
      (hTrial : ∀ j ∈ List.range 8, mask.testBit j = true →
        let p := king[j]?.getD (0,0)
        u.1 * p.1 + u.2 * p.2 < 0) : fitsHalfspace mask = true := by
    refine List.any_eq_true.mpr ⟨u, hu, List.all_eq_true.mpr ?_⟩
    intro j hj
    by_cases hb : mask.testBit j = true
    · simpa only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hTrial j hj hb
    · have hfalse : mask.testBit j = false := Bool.eq_false_iff.mpr hb
      simp only [hfalse, Bool.not_false, Bool.true_or]
  let u : Point :=
    if 0 ≤ a then
      if 0 ≤ b then (if a ≤ b then (1,2) else (2,1))
      else (if a + b ≤ 0 then (1,-2) else (2,-1))
    else
      if 0 ≤ b then (if a + b ≤ 0 then (-2,1) else (-1,2))
      else (if a ≤ b then (-2,-1) else (-1,-2))
  have hu : u ∈ halfspace := by
    dsimp only [u]
    split_ifs <;> decide
  refine trial u hu ?_
  intro j hj hbit
  have hNeg := h j hj hbit
  have hj' := List.mem_range.mp hj
  dsimp only [u]
  split_ifs <;> interval_cases j <;> norm_num [king] at hNeg ⊢ <;> linarith

private def halfspaceWorst (row : Array ℕ) : ℕ :=
  ((List.range 256).filter fitsHalfspace).foldl
    (fun worst mask ↦ max worst (row.getD (canonicalMask mask) 0)) 0

/-- Integer maxima in units of (10^{-13}) for sizes (1,2,3,4),
(5)–(21), and at least (22). A failed local nonnegativity check
returns `none`. -/
def generationMaxima : Option (List ℕ) := do
  let table ← evaluate
  return (List.range 4).map (fun i ↦ smallWorst (table.getD i #[]) (i + 1)) ++
    [halfspaceWorst (table.getD 4 #[]), (table.getD 5 #[]).foldl max 0]

def generationPasses : Bool :=
  match generationMaxima with
  | none => false
  | some bounds => bounds.all fun bound ↦ decide (bound < limit)

private def isolatedPrice (s t : ℕ) (arms : List Point) (mask : ℕ) : Option ℕ := do
  let outside := outerPositions arms
  let outer := outside.zipIdx.map fun (p,j) ↦ labelOuter arms p (if mask.testBit j then 2 else 0)
  let data ← forest arms outer true
  return price s t arms.length data 0 0

private def activeCases : Array (CutType × List Point) := #[
  ((1,0), axes.take 3), ((1,1), [(1,0),(0,1)]), ((1,1), [(1,0),(-1,0)]), ((1,2), axes.take 1),
  ((2,0), [(1,0),(0,1)]), ((2,0), [(1,0),(-1,0)]), ((2,1), axes.take 1), ((3,0), axes.take 1)]

/-- The root profile and canonical fresh-arm offsets for an active cut. -/
def activeCase (i : Fin 8) : (ℕ × ℕ) × List (ℤ × ℤ) := activeCases.getD i.val ((1,0), [])

/-- The outer white positions for one of the eight active cut geometries,
in the same order used by the local price calculation. -/
def generationOuterPositions (c : Fin 8) : List (ℤ × ℤ) :=
  outerPositions (activeCase c).2

/-- The singleton recurrence uses the centered price on its exceptional
last arm. Bit `j` records deletion of the `j`th outer position. -/
def generationIsolatedPrice (c : Fin 8) (mask : ℕ) : Option ℕ :=
  isolatedPrice (activeCase c).1.1 (activeCase c).1.2 (activeCase c).2 mask

/-- Run the non-singleton price calculation for one outer configuration.
The flags are ordinary, selected and deleted, numbered (0,1,2). -/
def generationLocalPrice (c : Fin 8) (oldCount : ℕ) (flags : List ℕ) : Option ℕ := do
  let ((s,t),arms) := activeCase c
  let outer := ((generationOuterPositions c).zip flags).map fun (p,f) ↦ labelOuter arms p f
  let data ← forest arms outer false
  return price s t arms.length data oldCount (flags.count 1)

/-- The proof of soundness uses exactly the operations evaluated by the
certificate. These aliases keep its implementation names local. -/
abbrev Layout.unit := scale
abbrev Layout.far := farCharge
abbrev Layout.rates := charges
abbrev Layout.centered := singleton
abbrev Layout.black := blackMatrix
abbrev Layout.ceil := scaledCeil
abbrev Layout.sqrt := gridRoot
abbrev Layout.mul := gridMul
abbrev Layout.sourcePrice := source
abbrev Layout.weight := choiceWeight
abbrev Layout.Site := OuterWhite
abbrev Layout.spot := OuterWhite.spot
abbrev Layout.state := OuterWhite.state
abbrev Layout.old := OuterWhite.old
abbrev Layout.incident := OuterWhite.incident
abbrev Layout.hits := OuterWhite.count
abbrev Layout.matrixFactorAt := OuterWhite.matrix
abbrev Layout.scalarFactorAt := OuterWhite.scalar
abbrev Layout.label := labelOuter
abbrev Layout.adjacent := neighbors
abbrev Layout.directions := axes
abbrev Layout.Branch := BranchPrice
abbrev Layout.branch := BranchPrice.mk
abbrev Layout.count := BranchPrice.count
abbrev Layout.matrix := BranchPrice.matrix
abbrev Layout.emissions := BranchPrice.emissions
abbrev Layout.runForest := forest
abbrev Layout.totalPrice := price

theorem Layout.div_rounds_up (m d : ℕ) (hd : 0 < d) :
    m ≤ d * ((m + d - 1) / d) :=
  le_quotient_ceiling m d hd

/-- Invisible selected sites affect the local price only through their
multiplicative far charge. -/
theorem generationLocalPrice_moreOld_le (c : Fin 8) (flags : List ℕ)
    {old₁ old₂ x : ℕ} (h₁ : 0 < old₁) (h₂ : old₁ ≤ old₂)
    (hx : generationLocalPrice c old₁ flags = some x) :
    ∃ y, generationLocalPrice c old₂ flags = some y ∧ y ≤ x := by
  rcases hCase : activeCase c with ⟨⟨s,t⟩, arms⟩
  let outer := ((generationOuterPositions c).zip flags).map fun (p,f) ↦
    labelOuter arms p f
  have hUnfold (old : ℕ) : generationLocalPrice c old flags = (do
      let data ← forest arms outer false
      return price s t arms.length data old (flags.count 1)) := by
    simp only [generationLocalPrice, hCase, outer]
  rw [hUnfold] at hx ⊢
  cases hForest : forest arms outer false with
  | none =>
    rw [hForest] at hx
    change (none : Option ℕ) = some x at hx
    contradiction
  | some data =>
    rw [hForest] at hx
    change some (price s t arms.length data old₁ (flags.count 1)) = some x at hx
    exact ⟨_, rfl, (nonSingletonPrice_oldCount_le s t arms.length data h₁ h₂).trans_eq (Option.some.inj hx)⟩

private def isolatedChunk (c b : Fin 8) : Bool :=
  let (cut, arms) := activeCase c
  (List.range 16).all fun i ↦
    let mask := 16 * b.val + i
    if mask < 2 ^ (outerPositions arms).length then
      match isolatedPrice cut.1 cut.2 arms mask with
      | none => false
      | some cost => decide (cost ≤ 2303816725416)
    else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem isolatedChunk_checked (c b : Fin 8) : isolatedChunk c b = true := by
  fin_cases c <;> fin_cases b <;> decide +kernel

/-- For each axial arm geometry, the complete singleton recurrence
has the first reported upper bound. Any outer mask declares which of the
at most seven remaining white sites have already been deleted. -/
theorem isolated_white_generation_certificate (c : Fin 8) (mask : ℕ)
    (hmask : mask < 2 ^ (outerPositions (activeCase c).2).length) :
    ∃ cost, isolatedPrice (activeCase c).1.1 (activeCase c).1.2 (activeCase c).2 mask = some cost ∧
      cost ≤ 2303816725416 := by
  have hlen : (outerPositions (activeCase c).2).length ≤ 7 := by fin_cases c <;> decide +kernel
  have h128 : mask < 128 := hmask.trans_le (Nat.pow_le_pow_right (by decide) hlen)
  let block : Fin 8 := ⟨mask / 16, by omega⟩
  have hMem : mask % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (isolatedChunk_checked c block) (mask % 16) hMem
  have hDecompose : 16 * block.val + mask % 16 = mask := by
    have hq := Nat.mod_add_div mask 16
    dsimp only [block]
    omega
  change (if 16 * block.val + mask % 16 < 2 ^ (outerPositions (activeCase c).2).length then
    match isolatedPrice (activeCase c).1.1 (activeCase c).1.2 (activeCase c).2
        (16 * block.val + mask % 16) with
    | none => false
    | some cost => decide (cost ≤ 2303816725416)
    else true) = true at h
  rw [hDecompose, ite_eq_left hmask] at h
  cases he : isolatedPrice (activeCase c).1.1 (activeCase c).1.2 (activeCase c).2 mask with
  | none => rw [he] at h; contradiction
  | some cost => rw [he] at h; exact ⟨cost, rfl, of_decide_eq_true h⟩

private theorem large_matrixFactor_nonneg (selected : Bool) (old arms used : ℕ) :
    0 ≤ matrixFactor selected old arms used :=
  whiteFoldMax_ge_init _ 0

private theorem large_scalarFactor_nonneg (selected : Bool) (old arms used : ℕ) (extra : Bool) :
    0 ≤ scalarFactor selected old arms used extra :=
  whiteFoldMax_ge_init _ 0

set_option maxHeartbeats 0 in
private theorem large_matrixFactor_le_one (selected : Bool) (old arms used : ℕ)
    (hOld : old ≤ 3) (hArms : arms ≤ 2) (hUsed : used ≤ arms) :
    matrixFactor selected old arms used ≤ 1 := by
  have hUsed' := hUsed.trans hArms
  interval_cases arms <;> interval_cases old <;> interval_cases used <;>
    cases selected <;> first | omega | decide +kernel

set_option maxHeartbeats 0 in
private theorem large_scalarFactor_le_one (selected : Bool) (old arms used : ℕ)
    (hOld : old ≤ 3) (hArms : arms ≤ 2) (hUsed : used ≤ arms) :
    scalarFactor selected old arms used false ≤ 1 := by
  have hUsed' := hUsed.trans hArms
  interval_cases arms <;> interval_cases old <;> interval_cases used <;>
    cases selected <;> first | omega | decide +kernel

private theorem large_blackMatrix_bounds {col : ℕ} (hCol : col ≤ 3) :
    0 ≤ blackMatrix col ∧ blackMatrix col ≤ (1076 : ℚ) / 1000 ∧
      (0 < col → blackMatrix col ≤ (1076 : ℚ) / 6000) := by
  interval_cases col <;> decide +kernel

private theorem large_blackBeta_bounds {col : ℕ} (hCol : col ≤ 3) :
    0 ≤ beta true 1 col ∧ beta true 1 col ≤ 1 := by
  interval_cases col <;> decide +kernel

private theorem large_blackScalar_bounds {col : ℕ} (hCol : col ≤ 3) :
    0 ≤ (charges true 1 col).2 ∧ (charges true 1 col).2 ≤ (210 : ℚ) / 1000 := by
  interval_cases col <;> decide +kernel

private theorem large_weightedSubsetSum {α : Type*} (xs : List α) :
    ((xs.sublists.map fun K ↦ choiceWeight xs.length K.length).sum) = ((7 : ℚ) / 6) ^ xs.length := by
  induction xs with
  | nil => norm_num [List.sublists, choiceWeight]
  | cons x xs ih =>
    rw [List.sublists_cons, List.length_cons, pow_succ, ← ih]
    let wt (K : List α) := choiceWeight (xs.length + 1) K.length
    have hExpand (ys : List (List α)) :
        ((ys.flatMap fun K ↦ [K, x :: K]).map wt).sum =
          (ys.map fun K ↦ wt K + wt (x :: K)).sum := by
      induction ys <;> simp [*, add_assoc]
    change ((xs.sublists.flatMap fun K ↦ [K, x :: K]).map wt).sum = _
    rw [hExpand, List.sum_map_add]
    have hCons : (xs.sublists.map fun K ↦ wt (x :: K)).sum =
        (xs.sublists.map fun K ↦ choiceWeight xs.length K.length).sum := by
      congr 1
      apply List.map_congr_left
      intro K _
      dsimp only [wt, List.length_cons, choiceWeight]
      rw [show xs.length + 1 - (K.length + 1) = xs.length - K.length by omega]
    rw [hCons]
    have hWt (K : List α) (hK : K ∈ xs.sublists) :
        wt K = (1 / 6 : ℚ) * choiceWeight xs.length K.length := by
      have hLen := (List.mem_sublists.mp hK).length_le
      have hExp : xs.length + 1 - K.length = (xs.length - K.length) + 1 := by omega
      simp only [wt, choiceWeight, hExp, pow_succ, one_div, mul_inv_rev]
    have hNotCons :
        (xs.sublists.map fun K ↦ wt K).sum =
          (1 / 6 : ℚ) * (xs.sublists.map fun K ↦ choiceWeight xs.length K.length).sum := by
      let ys := xs.sublists
      have hi : ∀ K ∈ ys, wt K = (1 / 6 : ℚ) * choiceWeight xs.length K.length := hWt
      change (ys.map wt).sum = _
      change _ = (1 / 6 : ℚ) * (ys.map fun K ↦ choiceWeight xs.length K.length).sum
      change ∀ K ∈ ys, _ at hi
      clear_value ys
      clear hWt hExpand hCons ih
      induction ys with
      | nil => simp
      | cons K ys j =>
        simp only [List.map_cons, List.sum_cons]
        rw [hi K (by simp), j (fun q hq ↦ hi q (List.mem_cons_of_mem K hq)), mul_add]
    rw [hNotCons]
    ring

private theorem white_forIn_sum_invariant {α : Type*}
    (xs : List α) (cost : α → ℚ) (finish : α → ℚ × ℚ → Option (ForInStep (ℚ × ℚ)))
    (step : ∀ a ∈ xs, ∀ b : ℚ × ℚ, 0 ≤ b.1 → 0 ≤ b.2 →
      ∃ next, finish a b = some (.yield next) ∧ 0 ≤ next.1 ∧ 0 ≤ next.2 ∧ next.2 ≤ b.2 + cost a)
    (init : ℚ × ℚ) (hA : 0 ≤ init.1) (hB : 0 ≤ init.2) :
    ∃ out, forIn xs init finish = some out ∧ 0 ≤ out.1 ∧ 0 ≤ out.2 ∧
      out.2 ≤ init.2 + (xs.map cost).sum := by
  induction xs generalizing init with
  | nil => exact ⟨init, rfl, hA, hB, by simp⟩
  | cons a xs ih =>
    obtain ⟨next, hStep, hNextA, hNextB, hNextLe⟩ := step a (by simp) init hA hB
    obtain ⟨out, hOut, hOutA, hOutB, hOutLe⟩ :=
      ih (fun a ha ↦ step a (List.mem_cons_of_mem _ ha)) next hNextA hNextB
    refine ⟨out, ?_, hOutA, hOutB, ?_⟩
    · rw [List.forIn_cons, hStep]
      exact hOut
    · simp only [List.map_cons, List.sum_cons]
      linarith

private theorem large_source_bounds (black : Bool) (b : Point) (legs : List Point) :
    0 ≤ source black b legs ∧ source black b legs ≤ (if black then 1460 / 20000 else 1214 / 20000 : ℚ) := by
  cases black <;> rcases legs with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩ <;>
    norm_num [source, endpointWeight, cutTypes]
  all_goals split <;> norm_num

-- Name the nested loops of the non-singleton forest just for their invariants.
private def whiteLargeExitStep (b : Point) (active : List OuterWhite) (prior : List Point)
    (children selected : List OuterWhite) (state : ℚ × ℚ) : Option (ForInStep (ℚ × ℚ)) := do
  if !selected.isEmpty then
    let dropWeight := choiceWeight children.length selected.length
    let actual := (active.map fun v ↦ v.scalar prior (selected.contains v)).prod
    let seeded := source false b (selected.map OuterWhite.spot)
    let star := seeded * (active.map fun v ↦ v.scalar prior).prod
    if actual < 0 || star < 0 then none else
      return .yield (state.1 + dropWeight * actual, state.2 + dropWeight * star)
  else return .yield state

private def whiteLargeOrderStep (order : List Point) (active : List OuterWhite)
    (pre : Point → ℕ) (b : Point) (state : List Point × ℚ × List ℕ) :
    Option (ForInStep (List Point × ℚ × List ℕ)) := do
  let (prior, matrixPrefix, emissions) := state
  let col := pre b
  let rest := order.drop (prior.length + 1)
  let children := active.filter fun v ↦ v.incident.contains b
  let scalar ← if col < 3 then do
      let remaining := (rest.map fun v ↦ beta true 1 (pre v)).prod
      let out ← forIn children.sublists (0,0) (whiteLargeExitStep b active prior children)
      pure (matrixPrefix * remaining * (charges true 1 col).2 * min out.1 out.2)
    else pure 0
  return .yield (b :: prior, matrixPrefix * blackMatrix col, scaledCeil scalar :: emissions)

private def whiteLargeForestStep (active : List OuterWhite) (pre : Point → ℕ)
    (order : List Point) (rows : List BranchPrice) : Option (ForInStep (List BranchPrice)) := do
  let (_, matrixPrefix, emissions) ← forIn order ([],1,[]) (whiteLargeOrderStep order active pre)
  let matrix := matrixPrefix * (active.map fun v ↦ v.matrix order).prod
  if matrix < 0 then none else return .yield (⟨order.length, scaledCeil matrix, emissions⟩ :: rows)

private def whiteLargeForest (arms : List Point) (outer : List OuterWhite) :
    Option (List BranchPrice × ℚ) := do
  let active := outer.filter fun v ↦ v.state != 2
  let pre (b : Point) := (outer.filter fun v ↦ v.state == 2 && v.incident.contains b).length
  let old := (active.map fun v ↦ v.scalar []).prod
  let rows ← forIn arms.sublists [] (whiteLargeForestStep active pre)
  let blackSource := (arms.sublists.map fun choice ↦
    choiceWeight arms.length choice.length * source true (0,0) choice).sum
  return (rows, blackSource * old)

private theorem whiteLargeForest_eq (arms : List Point) (outer : List OuterWhite) :
    forest arms outer false = whiteLargeForest arms outer := by
  simp only [forest, whiteLargeForest, Bool.false_and, Bool.false_eq_true, ite_false]
  congr 1

private def whiteOuterBounded (v : OuterWhite) : Prop := v.old ≤ 3 ∧ v.incident.length ≤ 2

private theorem large_outerScalar_nonneg (v : OuterWhite) (prior : List Point) (extra : Bool) :
    0 ≤ v.scalar prior extra := large_scalarFactor_nonneg _ _ _ _ _

private theorem large_outerScalar_le_one (v : OuterWhite) (hv : whiteOuterBounded v) (prior : List Point) :
    v.scalar prior ≤ 1 :=
  large_scalarFactor_le_one _ _ _ _ hv.1 hv.2 (List.length_filter_le _ _)

private theorem large_outerMatrix_nonneg (v : OuterWhite) (prior : List Point) :
    0 ≤ v.matrix prior := large_matrixFactor_nonneg _ _ _ _

private theorem large_outerMatrix_le_one (v : OuterWhite) (hv : whiteOuterBounded v) (order : List Point) :
    v.matrix order ≤ 1 :=
  large_matrixFactor_le_one _ _ _ _ hv.1 hv.2 (List.length_filter_le _ _)

private theorem whiteLarge_weight_nonneg (n k : ℕ) : 0 ≤ choiceWeight n k := by
  unfold choiceWeight
  positivity

private theorem whiteLarge_prod_map_nonneg {α : Type*} (xs : List α) (f : α → ℚ)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).prod := by
  apply List.prod_nonneg
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact h x hx

private theorem whiteLarge_prod_map_le_one {α : Type*} (xs : List α) (f : α → ℚ)
    (h : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ 1) : (xs.map f).prod ≤ 1 := by
  have hOne : (xs.map fun _ ↦ (1 : ℚ)).prod = 1 := by
    clear h f
    induction xs <;> simp [*]
  exact (List.prod_map_le_prod_map₀ f (fun _ ↦ (1 : ℚ))
    (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2)).trans_eq hOne

private theorem whiteLarge_exit_bound (b : Point) (active : List OuterWhite) (prior : List Point)
    (children : List OuterWhite)
    (hActive : ∀ v ∈ active, whiteOuterBounded v) :
    ∃ out, forIn children.sublists (0,0) (whiteLargeExitStep b active prior children) = some out ∧
      0 ≤ out.1 ∧ 0 ≤ out.2 ∧ out.2 ≤ (1214 : ℚ) / 20000 * ((7 : ℚ) / 6) ^ children.length := by
  let tariff : ℚ := 1214 / 20000
  let cost (vs : List OuterWhite) := choiceWeight children.length vs.length * tariff
  have hTariff : 0 ≤ tariff := by norm_num [tariff]
  have hStep (vs : List OuterWhite) (_ : vs ∈ children.sublists) (st : ℚ × ℚ)
      (hActual : 0 ≤ st.1) (hStars : 0 ≤ st.2) :
      ∃ next, whiteLargeExitStep b active prior children vs st = some (.yield next) ∧
        0 ≤ next.1 ∧ 0 ≤ next.2 ∧ next.2 ≤ st.2 + cost vs := by
    unfold whiteLargeExitStep
    split
    · let actual := (active.map fun v ↦ v.scalar prior (vs.contains v)).prod
      let star := source false b (vs.map OuterWhite.spot) * (active.map fun v ↦ v.scalar prior).prod
      have hActualPos : 0 ≤ actual :=
        whiteLarge_prod_map_nonneg _ _ fun v _ ↦ large_outerScalar_nonneg v prior _
      have hSeed := large_source_bounds false b (vs.map OuterWhite.spot)
      have hProd₀ : 0 ≤ (active.map fun v ↦ v.scalar prior).prod :=
        whiteLarge_prod_map_nonneg _ _ fun v _ ↦ large_outerScalar_nonneg v prior false
      have hProd₁ : (active.map fun v ↦ v.scalar prior).prod ≤ 1 :=
        whiteLarge_prod_map_le_one _ _ fun v hv ↦
          ⟨large_outerScalar_nonneg v prior false, large_outerScalar_le_one v (hActive v hv) prior⟩
      have hStarPos : 0 ≤ star := mul_nonneg hSeed.1 hProd₀
      have hStarLe : star ≤ tariff := (mul_le_of_le_one_right hSeed.1 hProd₁).trans hSeed.2
      have hWt : 0 ≤ choiceWeight children.length vs.length := whiteLarge_weight_nonneg _ _
      have hNot : (decide (actual < 0) || decide (star < 0)) ≠ true := by
        simp [not_lt.mpr hActualPos, not_lt.mpr hStarPos]
      rw [ite_eq_right hNot]
      exact ⟨_, rfl, add_nonneg hActual (mul_nonneg hWt hActualPos),
        add_nonneg hStars (mul_nonneg hWt hStarPos), add_le_add (le_refl st.2) (mul_le_mul_of_nonneg_left hStarLe hWt)⟩
    · exact ⟨st, rfl, hActual, hStars, le_add_of_nonneg_right
        (mul_nonneg (whiteLarge_weight_nonneg _ _) hTariff)⟩
  obtain ⟨out, hOut, hA, hB, hLe⟩ :=
    white_forIn_sum_invariant children.sublists cost _ hStep (0,0) (by norm_num) (by norm_num)
  refine ⟨out, hOut, hA, hB, hLe.trans_eq ?_⟩
  change 0 + (children.sublists.map cost).sum = _
  rw [zero_add, ← large_weightedSubsetSum]
  let ys := children.sublists
  change (ys.map fun vs ↦ choiceWeight children.length vs.length * tariff).sum =
    tariff * (ys.map fun vs ↦ choiceWeight children.length vs.length).sum
  clear_value ys
  induction ys with
  | nil => simp
  | cons vs ys ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem white_forIn_prefix_invariant {α β : Type*}
    (before todo : List α) (finish : α → β → Option (ForInStep β)) (P : List α → β → Prop)
    (step : ∀ pre a tail, pre ++ a :: tail = before ++ todo → ∀ state, P pre state →
      ∃ next, finish a state = some (.yield next) ∧ P (pre ++ [a]) next)
    (init : β) (hInit : P before init) :
    ∃ out, forIn todo init finish = some out ∧ P (before ++ todo) out := by
  induction todo generalizing before init with
  | nil => exact ⟨init, rfl, by simpa using hInit⟩
  | cons a todo ih =>
    obtain ⟨next, hNext, hP⟩ := step before a todo rfl init hInit
    have hSame : (before ++ [a]) ++ todo = before ++ a :: todo := by simp
    obtain ⟨out, hOut, hOutP⟩ := ih (before ++ [a])
      (fun pre b tail h ↦ step pre b tail (h.trans hSame)) next hP
    refine ⟨out, ?_, hSame ▸ hOutP⟩
    rw [List.forIn_cons, hNext]
    exact hOut

-- A chosen arm touching a deleted site lowers the matrix prefix by at least a factor of six.
private def whiteLargeMatrixCap (bad : Point) (order : List Point) : ℚ :=
  ((1076 : ℚ) / 1000) ^ order.length * if bad ∈ order then 1 / 6 else 1

-- The scalar exits use one uniform bound independent of which sites were deleted.
private def whiteLargeEmissionCap : ℚ :=
  ((1076 : ℚ) / 1000) ^ 3 * (210 / 1000) * (1214 / 20000) * ((7 : ℚ) / 6) ^ 3

private theorem whiteLargeMatrixCap_le_pow (bad : Point) (order : List Point) :
    whiteLargeMatrixCap bad order ≤ ((1076 : ℚ) / 1000) ^ order.length := by
  unfold whiteLargeMatrixCap
  apply mul_le_of_le_one_right (by positivity)
  split <;> norm_num

private theorem whiteLargeMatrixCap_mul (bad : Point) (before : List Point) (b : Point) (col : ℕ)
    (hCol : col ≤ 3) (hBad : b = bad → 0 < col) :
    whiteLargeMatrixCap bad before * blackMatrix col ≤ whiteLargeMatrixCap bad (before ++ [b]) := by
  obtain ⟨h₀,h₁,h₂⟩ := large_blackMatrix_bounds hCol
  have hA : (0 : ℚ) ≤ 1076 / 1000 := by norm_num
  have hP : 0 ≤ ((1076 : ℚ) / 1000) ^ before.length := pow_nonneg hA _
  by_cases hPast : bad ∈ before
  · have hBoth : bad ∈ before ++ [b] := by simp [hPast]
    unfold whiteLargeMatrixCap
    rw [ite_eq_left hPast, ite_eq_left hBoth, List.length_append, List.length_singleton, pow_succ]
    calc
      ((1076 : ℚ) / 1000) ^ before.length * (1 / 6) * blackMatrix col ≤
          ((1076 : ℚ) / 1000) ^ before.length * (1 / 6) * (1076 / 1000) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = ((1076 : ℚ) / 1000) ^ before.length * (1076 / 1000) * (1 / 6) := by ring
  · by_cases hb : b = bad
    · subst b
      have hBoth : bad ∈ before ++ [bad] := by simp
      unfold whiteLargeMatrixCap
      rw [ite_eq_right hPast, ite_eq_left hBoth, mul_one, List.length_append, List.length_singleton, pow_succ]
      calc
        ((1076 : ℚ) / 1000) ^ before.length * blackMatrix col ≤
            ((1076 : ℚ) / 1000) ^ before.length * (1076 / 6000) :=
          mul_le_mul_of_nonneg_left (h₂ (hBad rfl)) hP
        _ = ((1076 : ℚ) / 1000) ^ before.length * (1076 / 1000) * (1 / 6) := by ring
    · have hBoth : bad ∉ before ++ [b] := by simp [hPast, Ne.symm hb]
      unfold whiteLargeMatrixCap
      rw [ite_eq_right hPast, ite_eq_right hBoth, mul_one, mul_one,
        List.length_append, List.length_singleton, pow_succ]
      exact mul_le_mul_of_nonneg_left h₁ hP

private def whiteLargePartialOrder (bad : Point)
    (before : List Point) (state : List Point × ℚ × List ℕ) : Prop :=
  state.1 = before.reverse ∧ 0 ≤ state.2.1 ∧ state.2.1 ≤ whiteLargeMatrixCap bad before ∧
    state.2.2.length = before.length ∧ ∀ e ∈ state.2.2, e ≤ scaledCeil whiteLargeEmissionCap

private theorem whiteLarge_order_bound (order : List Point)
    (active : List OuterWhite) (pre : Point → ℕ) (bad : Point)
    (hLen : order.length ≤ 3) (hBad : 0 < pre bad) (hCol : ∀ b ∈ order, pre b ≤ 3)
    (hActive : ∀ v ∈ active, whiteOuterBounded v)
    (hChildren : ∀ b ∈ order, (active.filter fun v ↦ v.incident.contains b).length ≤ 3) :
    ∃ out, forIn order ([],1,[]) (whiteLargeOrderStep order active pre) = some out ∧
      whiteLargePartialOrder bad order out := by
  have hInit : whiteLargePartialOrder bad [] ([],1,[]) := by simp [whiteLargePartialOrder, whiteLargeMatrixCap]
  have hStep (before : List Point) (b : Point) (tail : List Point)
      (hOrder : before ++ b :: tail = [] ++ order) (st : List Point × ℚ × List ℕ)
      (hP : whiteLargePartialOrder bad before st) :
      ∃ next, whiteLargeOrderStep order active pre b st = some (.yield next) ∧
        whiteLargePartialOrder bad (before ++ [b]) next := by
    obtain ⟨prior,pref,emissions⟩ := st
    obtain ⟨hPrior,hNN,hPref,hEL,hEm⟩ := hP
    have hb : b ∈ order := by
      rw [← List.nil_append order, ← hOrder]
      simp
    have hLength := congrArg List.length hOrder
    simp only [List.length_append, List.length_cons, List.nil_append] at hLength
    have hBefore : before.length ≤ 3 := by omega
    have hBlack := large_blackMatrix_bounds (hCol b hb)
    have hNewPref : 0 ≤ pref * blackMatrix (pre b) ∧
        pref * blackMatrix (pre b) ≤ whiteLargeMatrixCap bad (before ++ [b]) :=
      ⟨mul_nonneg hNN hBlack.1, (mul_le_mul_of_nonneg_right hPref hBlack.1).trans
        (whiteLargeMatrixCap_mul bad before b (pre b) (hCol b hb) (fun he ↦ he ▸ hBad))⟩
    have hNext (emission : ℚ) (hEmission : emission ≤ whiteLargeEmissionCap) :
        whiteLargePartialOrder bad (before ++ [b])
          (b :: prior, pref * blackMatrix (pre b), scaledCeil emission :: emissions) := by
      refine ⟨?_, hNewPref.1, hNewPref.2, ?_, ?_⟩
      · simpa [List.reverse_append] using congrArg (List.cons b) hPrior
      · simp only [List.length_cons, List.length_append, List.length_nil, zero_add, hEL]
      · change ∀ e ∈ scaledCeil emission :: emissions, e ≤ scaledCeil whiteLargeEmissionCap
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact scaledCeil_mono hEmission
        · exact hEm e he
    unfold whiteLargeOrderStep
    dsimp only
    split
    · let rest := order.drop (prior.length + 1)
      let children := active.filter fun v ↦ v.incident.contains b
      obtain ⟨out, hOut, hOutA, hOutB, hOutLe⟩ := whiteLarge_exit_bound b active prior children hActive
      rw [hOut]
      let remaining := (rest.map fun v ↦ beta true 1 (pre v)).prod
      have hRemaining (v : Point) (hv : v ∈ rest) := large_blackBeta_bounds (hCol v (List.mem_of_mem_drop hv))
      have hRemaining₁ : remaining ≤ 1 := whiteLarge_prod_map_le_one _ _ hRemaining
      have hPref₁ : pref ≤ ((1076 : ℚ) / 1000) ^ 3 :=
        hPref.trans ((whiteLargeMatrixCap_le_pow bad before).trans
          (pow_le_pow_right₀ (by norm_num) hBefore))
      have hCharge := large_blackScalar_bounds (hCol b hb)
      have hTerminal : min out.1 out.2 ≤ (1214 : ℚ) / 20000 * ((7 : ℚ) / 6) ^ 3 :=
        (min_le_right _ _).trans (hOutLe.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hChildren b hb)) (by norm_num)))
      have hEmit : pref * remaining * (charges true 1 (pre b)).2 * min out.1 out.2 ≤ whiteLargeEmissionCap := by
        unfold whiteLargeEmissionCap
        have hFirst : pref * remaining ≤ ((1076 : ℚ) / 1000) ^ 3 := by
          exact (mul_le_of_le_one_right hNN hRemaining₁).trans hPref₁
        have hProd := mul_le_mul (mul_le_mul hFirst hCharge.2 hCharge.1 (by positivity)) hTerminal
          (le_min hOutA hOutB) (by positivity)
        convert hProd using 1
        ring
      exact ⟨_, rfl, hNext _ hEmit⟩
    · exact ⟨_, rfl, hNext 0 (by norm_num [whiteLargeEmissionCap])⟩
  simpa only [List.nil_append] using white_forIn_prefix_invariant [] order
    (whiteLargeOrderStep order active pre) (whiteLargePartialOrder bad) hStep ([],1,[]) hInit

private def whiteLargeRowCap (bad : Point) (order : List Point) : BranchPrice :=
  ⟨order.length, scaledCeil (whiteLargeMatrixCap bad order),
    List.replicate order.length (scaledCeil whiteLargeEmissionCap)⟩

private def whiteLargeBlackSourceCap : ℚ := (1460 : ℚ) / 20000 * ((7 : ℚ) / 6) ^ 3

private def whiteLargeForestCap (arms : List Point) (bad : Point) : List BranchPrice × ℚ :=
  ((arms.sublists.map (whiteLargeRowCap bad)).reverse, whiteLargeBlackSourceCap)

private def whiteLargeBranchLE (x y : BranchPrice) : Prop :=
  x.count = y.count ∧ x.matrix ≤ y.matrix ∧ List.Forall₂ (· ≤ ·) x.emissions y.emissions

private theorem whiteLarge_forall2_replicate (xs : List ℕ) (cap : ℕ)
    (h : ∀ x ∈ xs, x ≤ cap) : List.Forall₂ (· ≤ ·) xs (List.replicate xs.length cap) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem whiteLarge_forest_bound (arms : List Point) (outer : List OuterWhite) (bad : Point)
    (hLen : arms.length ≤ 3) (hOuter : ∀ v ∈ outer, whiteOuterBounded v)
    (hChildren : ∀ b ∈ arms, (outer.filter fun v ↦ v.incident.contains b).length ≤ 3)
    (hBad : 0 < (outer.filter fun v ↦ v.state == 2 && v.incident.contains bad).length) :
    ∃ data, forest arms outer false = some data ∧
      List.Forall₂ whiteLargeBranchLE data.1 (whiteLargeForestCap arms bad).1 ∧
      data.2 ≤ whiteLargeBlackSourceCap := by
  rw [whiteLargeForest_eq]
  let active := outer.filter fun v ↦ v.state != 2
  let pre (b : Point) := (outer.filter fun v ↦ v.state == 2 && v.incident.contains b).length
  have hActive (v : OuterWhite) (hv : v ∈ active) : whiteOuterBounded v :=
    hOuter v (List.mem_of_mem_filter hv)
  have hPre (b : Point) (hb : b ∈ arms) : pre b ≤ 3 := by
    apply le_trans _ (hChildren b hb)
    unfold pre
    rw [← List.filter_filter]
    exact List.length_filter_le _ _
  have hKid (b : Point) (hb : b ∈ arms) : (active.filter fun v ↦ v.incident.contains b).length ≤ 3 :=
    (List.Sublist.length_le (((List.filter_sublist : List.Sublist active outer)).filter _)).trans (hChildren b hb)
  let P (completed : List (List Point)) (rows : List BranchPrice) : Prop :=
    List.Forall₂ whiteLargeBranchLE rows ((completed.map (whiteLargeRowCap bad)).reverse)
  have hStep (before : List (List Point)) (order : List Point) (tail : List (List Point))
      (he : before ++ order :: tail = [] ++ arms.sublists) (rows : List BranchPrice) (hP : P before rows) :
      ∃ next, whiteLargeForestStep active pre order rows = some (.yield next) ∧ P (before ++ [order]) next := by
    have hMem : order ∈ arms.sublists := by rw [← List.nil_append arms.sublists, ← he]; simp
    have hSub := List.mem_sublists.mp hMem
    have hLength := hSub.length_le.trans hLen
    obtain ⟨data, hVal, hData⟩ := whiteLarge_order_bound order active pre bad hLength hBad
      (fun b hb ↦ hPre b (hSub.subset hb)) hActive (fun b hb ↦ hKid b (hSub.subset hb))
    unfold whiteLargeForestStep
    rw [hVal]
    obtain ⟨_,hMat₀,hMat,hEL,hEm⟩ := hData
    let matrix := data.2.1 * (active.map fun v ↦ v.matrix order).prod
    have hProduct₀ : 0 ≤ (active.map fun v ↦ v.matrix order).prod :=
      whiteLarge_prod_map_nonneg _ _ fun v _ ↦ large_outerMatrix_nonneg v order
    have hProduct₁ : (active.map fun v ↦ v.matrix order).prod ≤ 1 :=
      whiteLarge_prod_map_le_one _ _ fun v hv ↦
        ⟨large_outerMatrix_nonneg v order, large_outerMatrix_le_one v (hActive v hv) order⟩
    have hMatrix₀ : 0 ≤ matrix := mul_nonneg hMat₀ hProduct₀
    have hMatrix₁ : matrix ≤ whiteLargeMatrixCap bad order :=
      (mul_le_of_le_one_right hMat₀ hProduct₁).trans hMat
    change ∃ next : List BranchPrice, (if matrix < 0 then _ else _) = some (ForInStep.yield next) ∧ _
    rw [ite_eq_right (not_lt.mpr hMatrix₀)]
    refine ⟨_, rfl, ?_⟩
    dsimp only [P]
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton, List.singleton_append]
    refine .cons ⟨rfl, scaledCeil_mono hMatrix₁, ?_⟩ hP
    change List.Forall₂ (· ≤ ·) data.2.2 (List.replicate order.length (scaledCeil whiteLargeEmissionCap))
    rw [← hEL]
    exact whiteLarge_forall2_replicate _ _ hEm
  obtain ⟨rows, hOut, hDone⟩ := white_forIn_prefix_invariant [] arms.sublists
    (whiteLargeForestStep active pre) P hStep [] List.Forall₂.nil
  let blackSource := (arms.sublists.map fun choice ↦
    choiceWeight arms.length choice.length * source true (0,0) choice).sum
  let old := (active.map fun v ↦ v.scalar []).prod
  exact ⟨(rows, blackSource * old), by
    change (do
      let rs ← forIn arms.sublists [] (whiteLargeForestStep active pre)
      return (rs, blackSource * old)) = _
    rw [hOut]
    rfl, hDone, by
    have hBlack₀ : 0 ≤ blackSource := List.sum_nonneg fun x hx ↦ by
      obtain ⟨choice,_,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (whiteLarge_weight_nonneg _ _) (large_source_bounds _ _ _).1
    have hOld : old ≤ 1 := whiteLarge_prod_map_le_one _ _ fun v hv ↦
      ⟨large_outerScalar_nonneg v [] false, large_outerScalar_le_one v (hActive v hv) []⟩
    have hBlack : blackSource ≤ (arms.sublists.map fun choice ↦ choiceWeight arms.length choice.length *
        ((1460 : ℚ) / 20000)).sum := by
      exact List.sum_le_sum fun choice _ ↦ mul_le_mul_of_nonneg_left
        (large_source_bounds true (0,0) choice).2 (whiteLarge_weight_nonneg _ _)
    have hSum : (arms.sublists.map fun choice ↦ choiceWeight arms.length choice.length *
          ((1460 : ℚ) / 20000)).sum = ((1460 : ℚ) / 20000) * ((7 : ℚ) / 6)^arms.length := by
      rw [← large_weightedSubsetSum]
      let ys := arms.sublists
      change (ys.map fun choice ↦ choiceWeight arms.length choice.length * ((1460 : ℚ) / 20000)).sum = _
      change _ = ((1460 : ℚ) / 20000) * (ys.map fun choice ↦ choiceWeight arms.length choice.length).sum
      clear_value ys
      induction ys with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    calc
      blackSource * old ≤ blackSource := mul_le_of_le_one_right hBlack₀ hOld
      _ ≤ ((1460 : ℚ) / 20000) * ((7 : ℚ) / 6)^arms.length := hBlack.trans_eq hSum
      _ ≤ whiteLargeBlackSourceCap := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hLen) (by norm_num)⟩

private def checkedLargeForestCap (c : Fin 8) (i : Fin 3) : Bool :=
  let ((s,t),arms) := activeCase c
  match arms[i.val]? with
  | none => true
  | some bad => decide (price s t arms.length (whiteLargeForestCap arms bad) 21 7 ≤ 8253712165761)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteLarge_forest_cap_checks (c : Fin 8) (i : Fin 3) :
    checkedLargeForestCap c i = true := by fin_cases c <;> fin_cases i <;> decide +kernel

private theorem whiteLarge_price_inputs_le (s t armCount : ℕ) (older : List BranchPrice × ℚ)
    (newer : List BranchPrice × ℚ) (hRows : List.Forall₂ whiteLargeBranchLE older.1 newer.1)
    (hSource : older.2 ≤ newer.2) (oldCount visible₁ visible₂ : ℕ)
    (hOld : oldCount ≠ 0) (hCount : visible₁ ≤ visible₂) (hWeight : 0 < endpointWeight false s t) :
    price s t armCount older oldCount visible₁ ≤ price s t armCount newer oldCount visible₂ := by
  rcases older with ⟨rows₁,black₁⟩
  rcases newer with ⟨rows₂,black₂⟩
  let far (visible : ℕ) := farCharge ^ (oldCount - visible)
  have hZero : 0 ≤ farCharge := by norm_num [farCharge]
  have hOne : farCharge ≤ 1 := by norm_num [farCharge]
  have hFar : far visible₁ ≤ far visible₂ :=
    pow_le_pow_of_le_one hZero hOne (Nat.sub_le_sub_left hCount oldCount)
  let rowCost (vis : ℕ) (row : BranchPrice) : ℕ :=
    let norm := gridRoot row.matrix + (row.emissions.map fun e ↦
      gridRoot (gridMul e (scaledCeil (far vis)))).sum
    let d := 6 ^ (armCount - row.count)
    (gridMul norm norm + d - 1) / d
  have hRowsBound : List.Forall₂ (· ≤ ·) (rows₁.map (rowCost visible₁)) (rows₂.map (rowCost visible₂)) := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    refine hRows.imp fun a b h ↦ ?_
    obtain ⟨hC,hM,hE⟩ := h
    have hEach : List.Forall₂ (· ≤ ·)
        (a.emissions.map fun e ↦ gridRoot (gridMul e (scaledCeil (far visible₁))))
        (b.emissions.map fun e ↦ gridRoot (gridMul e (scaledCeil (far visible₂)))) := by
      apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      exact hE.imp fun x y h ↦ gridRoot_mono (gridMul_mono h (scaledCeil_mono hFar))
    have hNorm := Nat.add_le_add (gridRoot_mono hM) hEach.sum_le_sum
    dsimp only [rowCost]
    rw [hC]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (gridMul_mono hNorm hNorm) _) 1)
  let matrix (rows : List BranchPrice) (vis : ℕ) :=
    gridMul (rows.map (rowCost vis)).sum (scaledCeil (1 / endpointWeight false s t))
  let scalar (black : ℚ) (vis : ℕ) := scaledCeil (black * far vis / endpointWeight false s t)
  have hMatrix : matrix rows₁ visible₁ ≤ matrix rows₂ visible₂ :=
    gridMul_mono hRowsBound.sum_le_sum (le_refl _)
  have hScalar : scalar black₁ visible₁ ≤ scalar black₂ visible₂ := by
    by_cases hBlack : 0 ≤ black₂
    · apply scaledCeil_mono
      apply div_le_div_of_nonneg_right _ hWeight.le
      exact mul_le_mul hSource hFar (pow_nonneg hZero _) hBlack
    · dsimp only [scalar]
      rw [scaledCeil_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hSource.trans (le_of_not_ge hBlack)) (pow_nonneg hZero _)) hWeight.le)]
      exact Nat.zero_le _
  let a := (charges false s t).1
  let b := (charges false s t).2
  let k : ℚ := 2 * 6 ^ (s + t)
  let cross := min (gridRoot (gridMul (scaledCeil a) (scaledCeil b)))
    (scaledCeil ((373 / (100 * k)) * a))
  let result (m u : ℕ) :=
    gridMul (scaledCeil a) m + gridMul (scaledCeil b) u + 2 * gridMul cross (gridRoot (gridMul m u))
  have hPrice (rows : List BranchPrice) (black : ℚ) (vis : ℕ) :
      price s t armCount (rows, black) oldCount vis = result (matrix rows vis) (scalar black vis) := by
    change (if oldCount = 0 then _ else _) = _
    rw [ite_eq_right hOld]
  rw [hPrice, hPrice]
  exact Nat.add_le_add
    (Nat.add_le_add (gridMul_mono (le_refl _) hMatrix) (gridMul_mono (le_refl _) hScalar))
    (Nat.mul_le_mul_left 2 (gridMul_mono (le_refl _) (gridRoot_mono (gridMul_mono hMatrix hScalar))))

private theorem whiteLarge_active_case_bounds (c : Fin 8) :
    let ((s,t),arms) := activeCase c
    arms.length ≤ 3 ∧ (generationOuterPositions c).length ≤ 7 ∧
      0 < endpointWeight false s t ∧
      (arms.all fun b ↦ decide (((generationOuterPositions c).filter
        fun p ↦ (neighbors p).contains b).length ≤ 3)) = true ∧
      ((generationOuterPositions c).all fun p ↦
        let v := labelOuter arms p 0
        decide (v.old ≤ 3 ∧ v.incident.length ≤ 2 ∧ v.incident ≠ [])) = true := by
  fin_cases c <;> decide +kernel

private theorem whiteLarge_outer_incident (arms : List Point) (b p : Point) (f : ℕ) (hb : b ∈ arms) :
    (labelOuter arms p f).incident.contains b = (neighbors p).contains b := by
  apply Bool.eq_iff_iff.mpr
  simp [labelOuter, hb]

private theorem whiteLarge_filter_outside (arms : List Point) (spots : List Point) (flags : List ℕ)
    (hLen : spots.length ≤ flags.length) (b : Point) (hb : b ∈ arms) :
    (((spots.zip flags).map fun (p,f) ↦ labelOuter arms p f).filter
        fun v ↦ v.incident.contains b).length =
      (spots.filter fun p ↦ (neighbors p).contains b).length := by
  have hProj := List.map_fst_zip hLen
  conv_rhs => rw [← hProj]
  simp only [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro pf _
  exact whiteLarge_outer_incident arms b pf.1 pf.2 hb

private theorem whiteLarge_deleted_arm (c : Fin 8) (arms : List Point)
    (flags : List ℕ) (hLen : flags.length ≤ (generationOuterPositions c).length)
    (hPos : ∀ p ∈ generationOuterPositions c, (labelOuter arms p 0).incident ≠ [])
    (hDeleted : 2 ∈ flags) :
    ∃ bad ∈ arms, 0 < ((((generationOuterPositions c).zip flags).map
      fun (p,f) ↦ labelOuter arms p f).filter
        (fun v ↦ v.state == 2 && v.incident.contains bad)).length := by
  have hZip := List.map_snd_zip hLen
  have h2 : 2 ∈ (((generationOuterPositions c).zip flags).map Prod.snd) := hZip.symm ▸ hDeleted
  obtain ⟨⟨p,f⟩,hp,hf⟩ := List.mem_map.mp h2
  change f = 2 at hf
  subst f
  have hp' := (List.of_mem_zip hp).1
  have hNot := hPos p hp'
  let incoming := (labelOuter arms p 0).incident
  have hIncoming : ∃ b, b ∈ incoming := by
    cases hCases : incoming with
    | nil => exact False.elim (hNot hCases)
    | cons b bs => exact ⟨b, by simp⟩
  obtain ⟨bad, hb⟩ := hIncoming
  have hb' : bad ∈ arms := List.mem_of_mem_filter hb
  refine ⟨bad,hb',?_⟩
  let v := labelOuter arms p 2
  have hv : v ∈ (((generationOuterPositions c).zip flags).map fun (p,f) ↦ labelOuter arms p f) :=
    List.mem_map.mpr ⟨(p,2),hp,rfl⟩
  let charged := (((generationOuterPositions c).zip flags).map
    fun (p,f) ↦ labelOuter arms p f).filter (fun v ↦ v.state == 2 && v.incident.contains bad)
  have hMem : v ∈ charged := List.mem_filter.mpr ⟨hv, by
    change (true && (labelOuter arms p 0).incident.contains bad) = true
    simpa using hb⟩
  exact List.length_pos_of_mem hMem

/-- In a non-detached white generation at 22 endpoints, any deletion
among the outer sites gives a uniform strict upper bound. -/
theorem generationLocalPrice_deleted_le (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hDeleted : 2 ∈ flags) :
    ∃ cost, generationLocalPrice c 21 flags = some cost ∧ cost ≤ 8253712165761 := by
  rcases hCase : activeCase c with ⟨⟨s,t⟩,arms⟩
  have hGeom := whiteLarge_active_case_bounds c
  rw [hCase] at hGeom
  obtain ⟨hArms,hMax,hWeight,hKids,hSites⟩ := hGeom
  let outer := ((generationOuterPositions c).zip flags).map fun (p,f) ↦ labelOuter arms p f
  have hSite (p : Point) (hp : p ∈ generationOuterPositions c) :
      whiteOuterBounded (labelOuter arms p 0) ∧ (labelOuter arms p 0).incident ≠ [] := by
    have h := of_decide_eq_true (List.all_eq_true.mp hSites p hp)
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have hOuter (v : OuterWhite) (hv : v ∈ outer) : whiteOuterBounded v := by
    obtain ⟨⟨p,f⟩, hPair, rfl⟩ := List.mem_map.mp hv
    exact (hSite p (List.of_mem_zip hPair).1).1
  have hChildren (b : Point) (hb : b ∈ arms) :
      (outer.filter fun v ↦ v.incident.contains b).length ≤ 3 := by
    rw [show (outer.filter fun v ↦ v.incident.contains b).length =
      ((generationOuterPositions c).filter fun p ↦ (neighbors p).contains b).length from
        whiteLarge_filter_outside arms (generationOuterPositions c) flags hLen.ge b hb]
    exact of_decide_eq_true (List.all_eq_true.mp hKids b hb)
  obtain ⟨bad, hBadArm, hBad⟩ := whiteLarge_deleted_arm c arms flags hLen.le
    (fun p hp ↦ (hSite p hp).2) hDeleted
  obtain ⟨data,hData,hRows,hSource⟩ := whiteLarge_forest_bound arms outer bad hArms hOuter hChildren hBad
  have hVisible : flags.count 1 ≤ 7 := List.count_le_length.trans (hLen.trans_le hMax)
  have hP := whiteLarge_price_inputs_le s t arms.length data (whiteLargeForestCap arms bad) hRows
    hSource 21 (flags.count 1) 7 (by decide) hVisible hWeight
  obtain ⟨i,hi,hGet⟩ := List.mem_iff_getElem.mp hBadArm
  have hCap := whiteLarge_forest_cap_checks c ⟨i,hi.trans_le hArms⟩
  unfold checkedLargeForestCap at hCap
  rw [hCase] at hCap
  change (match arms[i]? with
    | none => true
    | some b => decide (price s t arms.length (whiteLargeForestCap arms b) 21 7 ≤ 8253712165761)) = true at hCap
  rw [List.getElem?_eq_getElem hi,hGet] at hCap
  refine ⟨price s t arms.length data 21 (flags.count 1), ?_, hP.trans (of_decide_eq_true hCap)⟩
  unfold generationLocalPrice
  rw [hCase]
  change (do
    let rows ← forest arms outer false
    return price s t arms.length rows 21 (flags.count 1)) = _
  rw [hData]
  rfl

end PEPSProofs.CheckerboardWhiteGeneration
