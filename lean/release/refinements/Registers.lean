import PEPSProofs.CircuitSampling
import PEPSProofs.CircuitCertificate

/-! A finite list of register instructions for the arithmetic certificates.
The operand syntax only refers to input coordinates, fixed complex constants,
registers, and free real projections. Each instruction appends one scalar.
The implementation uses TNLean's arithmetic counter at the real-scalar level.
Division checks the squared modulus before either real quotient is taken. -/

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)

noncomputable section
namespace PEPSProofs.Circuit.Registers

/-- Primitives for the real implementation. A division carries evidence
of a nonzero denominator. A comparison selects two fixed values. -/
inductive Primitive where
  | add (x y : ℝ)
  | sub (x y : ℝ)
  | mul (x y : ℝ)
  | div (x y : ℝ) (hy : y ≠ 0)
  | threshold (t u v x : ℝ)

def Primitive.result : Primitive → ℝ
  | .add x y => x + y
  | .sub x y => x - y
  | .mul x y => x * y
  | .div x y _ => x / y
  | .threshold t u v x => if t ≤ x then u else v

def pay (g : Primitive) : Arithmetic ℝ :=
  WriterT.mk (g.result, Multiplicative.ofAdd 1)

/-- One zero test. Only the nonzero branch can call the supplied division. -/
def test (d : ℝ) (k : d ≠ 0 → Arithmetic ℂ) : Arithmetic ℂ :=
  if h : d = 0 then WriterT.mk (0, Multiplicative.ofAdd 1)
  else WriterT.mk ((k h).run.1, Multiplicative.ofAdd 1 * (k h).run.2)

def quotient (x y : ℂ) (d : ℝ) (hd : d ≠ 0) : Arithmetic ℂ := do
  let a ← pay (.mul x.re y.re)
  let b ← pay (.mul x.im y.im)
  let c ← pay (.mul x.im y.re)
  let e ← pay (.mul x.re y.im)
  let re ← pay (.add a b)
  let im ← pay (.sub c e)
  let u ← pay (.div re d hd)
  let v ← pay (.div im d hd)
  return ⟨u, v⟩

def divide (x y : ℂ) : Arithmetic ℂ := do
  let a ← pay (.mul y.re y.re)
  let b ← pay (.mul y.im y.im)
  let d ← pay (.add a b)
  test d (quotient x y d)

theorem quotient_run (x y : ℂ) (d : ℝ) (hd : d ≠ 0) :
    (quotient x y d hd).run =
      (⟨(x.re * y.re + x.im * y.im) / d, (x.im * y.re - x.re * y.im) / d⟩,
        Multiplicative.ofAdd 8) := by
  rfl

/-- The implementation agrees with total complex division, uses four
real operations at zero, and uses twelve elsewhere. -/
theorem divide_run (x y : ℂ) :
    (divide x y).run = (x / y, Multiplicative.ofAdd (if y = 0 then 4 else 12)) := by
  simp only [divide, run_bind, pay, WriterT.run_mk, Primitive.result, ← Complex.normSq_apply]
  by_cases h : y = 0
  · rw [h, div_zero, ite_eq_left rfl]
    simp only [test, dite_eq_left Complex.normSq_zero, WriterT.run_mk]
    rfl
  · have hd : Complex.normSq y ≠ 0 := mt Complex.normSq_eq_zero.mp h
    simp only [test, dite_eq_right hd, quotient_run, WriterT.run_mk, ite_eq_right h]
    refine Prod.ext ?_ rfl
    exact Complex.ext ((add_div _ _ _).trans (Complex.div_re x y).symm)
      ((sub_div _ _ _).trans (Complex.div_im x y).symm)

inductive Op where
  | add | sub | mul | div | conj
  | threshold (t u v : ℝ)

def Op.value : Op → ℂ → ℂ → ℂ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .conj, x, _ => star x
  | .threshold t u v, x, _ => if t ≤ x.re then (u : ℂ) else (v : ℂ)

def Op.execute : Op → ℂ → ℂ → Arithmetic ℂ
  | .add, x, y => do
    let re ← pay (.add x.re y.re)
    let im ← pay (.add x.im y.im)
    return ⟨re, im⟩
  | .sub, x, y => do
    let re ← pay (.sub x.re y.re)
    let im ← pay (.sub x.im y.im)
    return ⟨re, im⟩
  | .mul, x, y => do
    let a ← pay (.mul x.re y.re)
    let b ← pay (.mul x.im y.im)
    let c ← pay (.mul x.re y.im)
    let d ← pay (.mul x.im y.re)
    let re ← pay (.sub a b)
    let im ← pay (.add c d)
    return ⟨re, im⟩
  | .div, x, y => divide x y
  | .conj, x, _ => do
    let im ← pay (.sub 0 x.im)
    return ⟨x.re, im⟩
  | .threshold t u v, x, _ => do
    let re ← pay (.threshold t u v x.re)
    return (re : ℂ)

/-- Every complex instruction is realized with a positive real cost. -/
theorem Op.correct (op : Op) (x y : ℂ) :
    (op.execute x y).run.1 = op.value x y ∧
      1 ≤ (op.execute x y).run.2.toAdd ∧ (op.execute x y).run.2.toAdd ≤ 12 := by
  cases op with
  | add | sub => exact ⟨rfl, (by decide : 1 ≤ 2), (by decide : 2 ≤ 12)⟩
  | mul => exact ⟨rfl, (by decide : 1 ≤ 6), (by decide : 6 ≤ 12)⟩
  | div =>
    rw [Op.execute, divide_run, Op.value]
    split
    · exact ⟨rfl, (by decide : 1 ≤ 4), (by decide : 4 ≤ 12)⟩
    · exact ⟨rfl, (by decide : 1 ≤ 12), le_refl 12⟩
  | conj =>
    refine ⟨?_, (le_refl 1), (by decide : 1 ≤ 12)⟩
    change (⟨x.re, 0 - x.im⟩ : ℂ) = star x
    rw [zero_sub]
    rfl
  | threshold t u v =>
    refine ⟨?_, (le_refl 1), (by decide : 1 ≤ 12)⟩
    change ((if t ≤ x.re then u else v : ℝ) : ℂ) = _
    rw [Op.value]
    split <;> rfl

/-- The indices of inputs are chosen before the tensor is supplied.
A register that has not yet been written reads as the constant zero. -/
inductive Arg (ι : Type) where
  | input (i : ι)
  | literal (c : ℂ)
  | reg (i : ℕ)
  | re (a : Arg ι)

structure Instruction (ι : Type) where
  op : Op
  left : Arg ι
  right : Arg ι

variable {ι : Type}

def Arg.read (X : ι → ℂ) (s : List ℂ) : Arg ι → ℂ
  | .input i => X i
  | .literal c => c
  | .reg i => s[i]?.getD 0
  | .re a => (((Arg.read X s a).re) : ℂ)

abbrev Code (ι : Type) := List (Instruction ι)

def step (X : ι → ℂ) (s : List ℂ) (g : Instruction ι) : List ℂ :=
  s ++ [g.op.value (g.left.read X s) (g.right.read X s)]

def eval (X : ι → ℂ) (s : List ℂ) (P : Code ι) : List ℂ :=
  P.foldl (step X) s

def execute (X : ι → ℂ) (s : List ℂ) : Code ι → Arithmetic (List ℂ)
  | [] => pure s
  | g :: gs => do
    let z ← g.op.execute (g.left.read X s) (g.right.read X s)
    execute X (s ++ [z]) gs

/-- Running the real operations preserves every register, including
shared intermediates. The cost lies between one and twelve per instruction. -/
theorem execute_correct (X : ι → ℂ) (s : List ℂ) (P : Code ι) :
    (execute X s P).run.1 = eval X s P ∧ P.length ≤ (execute X s P).run.2.toAdd ∧
      (execute X s P).run.2.toAdd ≤ 12 * P.length := by
  induction P generalizing s with
  | nil => exact ⟨rfl, le_refl 0, le_refl 0⟩
  | cons g gs ih =>
    obtain ⟨he, hlo, hhi⟩ := g.op.correct (g.left.read X s) (g.right.read X s)
    simp only [execute, run_bind, he, toAdd_mul, List.length_cons]
    obtain ⟨hv, hl, hh⟩ := ih (step X s g)
    change _ = eval X (step X s g) gs ∧ _
    refine ⟨hv, ?_, ?_⟩ <;> unfold step at hl hh <;> omega

/-- Appending instructions leaves the existing registers intact. -/
theorem eval_append_data (X : ι → ℂ) (s : List ℂ) (P : Code ι) :
    ∃ l, eval X s P = s ++ l ∧ l.length = P.length := by
  induction P generalizing s with
  | nil => exact ⟨[], (List.append_nil _).symm, rfl⟩
  | cons g gs ih =>
    obtain ⟨l, hl, hlen⟩ := ih (step X s g)
    refine ⟨g.op.value (g.left.read X s) (g.right.read X s) :: l, ?_, by simp [hlen]⟩
    change eval X (step X s g) gs = _
    rw [hl]
    simp only [step, List.append_assoc, List.cons_append, List.nil_append]

variable {Ω : Type} {X : Ω → ι → ℂ} {s : Ω → List ℂ}
  {Γ Δ Λ : Set (Wire Ω)} {n m : ℕ}

/-- Readouts are fixed over the input space and remain valid when further
instructions append registers. -/
def Covers (X : Ω → ι → ℂ) (s : Ω → List ℂ) (Γ : Set (Wire Ω)) : Prop :=
  ∀ f ∈ Γ, ∃ a : Arg ι, ∀ x tail, a.read (X x) (s x ++ tail) = f x

def state (X : Ω → ι → ℂ) (s : Ω → List ℂ) (P : Code ι) : Ω → List ℂ :=
  fun x ↦ eval (X x) (s x) P

theorem Covers.retain (h : Covers X s Γ) (P : Code ι) : Covers X (state X s P) Γ := by
  intro f hf
  obtain ⟨a, ha⟩ := h f hf
  refine ⟨a, ?_⟩
  intro x tail
  obtain ⟨l, hl, _⟩ := eval_append_data (X x) (s x) P
  rw [state, hl, List.append_assoc]
  exact ha x _

theorem Covers.union (h : Covers X s Γ) (k : Covers X s Δ) : Covers X s (Γ ∪ Δ) := by
  intro f hf
  exact hf.elim (h f) (k f)

/-- Starting with any bank of registers of known length, one fixed
instruction sequence suffices for all outputs simultaneously. -/
def Compiles (X : Ω → ι → ℂ) (Γ : Set (Wire Ω)) (n : ℕ) (Δ : Set (Wire Ω)) : Prop :=
  ∀ (s : Ω → List ℂ) (b : ℕ), (∀ x, (s x).length = b) → Covers X s Γ →
    ∃ P : Code ι, P.length ≤ n ∧ Covers X (state X s P) Δ

theorem Compiles.thenKeep (h : Compiles X Γ n Δ) (k : Compiles X (Γ ∪ Δ) m Λ) :
    Compiles X Γ (n + m) (Δ ∪ Λ) := by
  intro s b hlen hs
  obtain ⟨P, hp, ha⟩ := h s b hlen hs
  have hl : ∀ x, (state X s P x).length = b + P.length := by
    intro x
    obtain ⟨l, ht, hl⟩ := eval_append_data (X x) (s x) P
    rw [state, ht, List.length_append, hlen, hl]
  obtain ⟨Q, hq, hb⟩ := k _ _ hl ((hs.retain P).union ha)
  have he : state X s (P ++ Q) = state X (state X s P) Q := by
    funext x
    simp only [state, eval, List.foldl_append]
  refine ⟨P ++ Q, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hp hq
  · rw [he]
    exact (ha.retain Q).union hb

theorem Compiles.inputs (h : Compiles X Γ n Δ) (hΓ : Γ ⊆ Λ) :
    Compiles X Λ n Δ := by
  intro s b hl hs
  exact h s b hl (fun f hf ↦ hs f (hΓ hf))

theorem Compiles.outputs (h : Compiles X Γ n Δ) (hΔ : Λ ⊆ Δ) :
    Compiles X Γ n Λ := by
  intro s b hl hs
  obtain ⟨P, hp, hc⟩ := h s b hl hs
  exact ⟨P, hp, fun f hf ↦ hc f (hΔ hf)⟩

theorem Compiles.both (h : Compiles X Γ n Δ) (k : Compiles X Γ m Λ) :
    Compiles X Γ (n + m) (Δ ∪ Λ) := by
  exact h.thenKeep (k.inputs Set.subset_union_left)

variable {f g : Wire Ω}

/-- The two arguments are available on the same bank. One instruction
can now read either or both without recomputing them. -/
theorem Compiles.binary (op : Op) (h : Compiles X Γ n {f}) (k : Compiles X Γ m {g}) :
    Compiles X Γ (n + m + 1) {fun x ↦ op.value (f x) (g x)} := by
  intro s b hlen hs
  obtain ⟨P, hp, hc⟩ := h.both k s b hlen hs
  obtain ⟨u, hu⟩ := hc f (Or.inl rfl)
  obtain ⟨v, hv⟩ := hc g (Or.inr rfl)
  let j : Instruction ι := ⟨op, u, v⟩
  have he (x : Ω) :
      state X s (P ++ [j]) x = state X s P x ++ [op.value (f x) (g x)] := by
    have h₁ := hu x []
    have h₂ := hv x []
    rw [List.append_nil] at h₁ h₂
    change (P ++ [j]).foldl (step (X x)) (s x) = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change state X s P x ++ [op.value (u.read (X x) (state X s P x))
      (v.read (X x) (state X s P x))] = _
    rw [h₁, h₂]
  refine ⟨P ++ [j], by simpa using Nat.add_le_add_right hp 1, ?_⟩
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  refine ⟨.reg (b + P.length), ?_⟩
  intro x tail
  obtain ⟨l, hl, hll⟩ := eval_append_data (X x) (s x) P
  have hLen : (state X s P x).length = b + P.length := by
    rw [state, hl, List.length_append, hlen, hll]
  rw [he, List.append_assoc, Arg.read, List.getElem?_append_right hLen.le, hLen, Nat.sub_self]
  rfl

theorem Compiles.constant (z : ℂ) : Compiles X Γ 0 {fun _ ↦ z} := by
  intro s _ _ _
  refine ⟨[], le_refl 0, ?_⟩
  intro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact ⟨.literal z, fun _ _ ↦ rfl⟩

/-- All circuit rules, including sharing, simultaneous outputs and
weakening of the input set, preserve realizability by a finite program. -/
theorem compiles (X : Ω → ι → ℂ) (h : Builds Γ n Δ) : Compiles X Γ n Δ := by
  induction h with
  | read h =>
    intro s _ _ hs
    exact ⟨[], le_refl 0, fun f hf ↦ hs f (h hf)⟩
  | const c => exact Compiles.constant c
  | add _ _ ih ik => exact Compiles.binary .add ih ik
  | sub _ _ ih ik => exact Compiles.binary .sub ih ik
  | mul _ _ ih ik => exact Compiles.binary .mul ih ik
  | div _ _ ih ik => exact Compiles.binary .div ih ik
  | conj _ ih => exact Compiles.binary .conj ih (.constant 0)
  | re _ ih =>
    intro s b hl hs
    obtain ⟨P, hp, hc⟩ := ih s b hl hs
    obtain ⟨a, ha⟩ := hc _ rfl
    refine ⟨P, hp, ?_⟩
    intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    refine ⟨.re a, ?_⟩
    intro x tail
    rw [Arg.read, ha]
  | threshold t u v _ ih => exact Compiles.binary (.threshold t u v) ih (.constant 0)
  | both _ _ ih ik => exact ih.both ik
  | seq _ _ ih ik => exact (ih.thenKeep ik).outputs Set.subset_union_right
  | inputs _ hsub ih => exact ih.inputs hsub
  | outputs _ hsub ih => exact ih.outputs hsub
  | bound _ hle ih =>
    intro s b hl hs
    obtain ⟨P, hp, hc⟩ := ih s b hl hs
    exact ⟨P, hp.trans hle, hc⟩

/-- A single program and its execution before any subsequent instructions. -/
def Realizes (X : Ω → ι → ℂ) (s : Ω → List ℂ) (P : Code ι)
    (n : ℕ) (Δ : Set (Wire Ω)) : Prop :=
  P.length ≤ n ∧
  (∀ x, P.length ≤ (execute (X x) (s x) P).run.2.toAdd ∧
    (execute (X x) (s x) P).run.2.toAdd ≤ 12 * n) ∧
  Covers X (fun x ↦ (execute (X x) (s x) P).run.1) Δ

theorem Compiles.realize (h : Compiles X Γ n Δ)
    (b : ℕ) (hlen : ∀ x, (s x).length = b) (hs : Covers X s Γ) :
    ∃ P : Code ι, Realizes X s P n Δ := by
  obtain ⟨P, hp, hc⟩ := h s b hlen hs
  refine ⟨P, hp, ?_, ?_⟩
  · intro x
    obtain ⟨_, ha, hb⟩ := execute_correct (X x) (s x) P
    exact ⟨ha, hb.trans (Nat.mul_le_mul_left 12 hp)⟩
  · have he : (fun x ↦ (execute (X x) (s x) P).run.1) = state X s P :=
      funext fun x ↦ (execute_correct (X x) (s x) P).1
    rw [he]
    exact hc

/-- The input array has precisely the allowed wires as coordinates.
The port label is fixed across inputs. For rows and nativeRows each
label denotes a raw tensor coordinate. -/
def ports (Γ : Set (Wire Ω)) (x : Ω) (i : Γ) : ℂ := i.val x

theorem inputs_ready (Γ : Set (Wire Ω)) (s : Ω → List ℂ) :
    Covers (ports Γ) s Γ := by
  intro f hf
  exact ⟨.input ⟨f, hf⟩, fun _ _ ↦ rfl⟩

/-- Soundness of the cost model. Before seeing any input one obtains a
program of length at most n, computing all outputs with a common register
bank. Each output uses a single fixed readout for every possible input. -/
theorem program (h : Builds Γ n Δ) :
    ∃ P : Code Γ, Realizes (ports Γ) (fun _ ↦ []) P n Δ := by
  exact (compiles (ports Γ) h).realize 0 (fun _ ↦ rfl) (inputs_ready Γ _)

/-- The returned real number is a fixed readout from the actual execution,
and its single reported budget controls the program on every input. -/
theorem estimator {E : Ω → Arithmetic ℝ} (h : RealEval Γ E) :
    ∃ (P : Code Γ) (a : Arg Γ), ∀ x,
      let r := (execute (ports Γ x) [] P).run
      a.read (ports Γ x) r.1 = ((E x).run.1 : ℂ) ∧
        P.length ≤ (E x).run.2.toAdd ∧
        P.length ≤ r.2.toAdd ∧ r.2.toAdd ≤ 12 * (E x).run.2.toAdd := by
  obtain ⟨n, hn, hb⟩ := h
  obtain ⟨P, hp, hcost, hread⟩ := program hb
  obtain ⟨a, ha⟩ := hread _ rfl
  refine ⟨P, a, ?_⟩
  intro x r
  rw [hn]
  refine ⟨?_, hp, hcost x⟩
  simpa only [List.append_nil] using ha x []

variable {p : ℕ}

/-- A conditional vector consists of one program and p output readouts.
The registers computed by the preprocessing stage are read-only here. -/
structure Draw (Γ : Set (Wire Ω)) (p : ℕ) where
  code : Code Γ
  out : Fin p → Arg Γ

def Draw.run (d : Draw Γ p) (x : Ω) (bank : List ℂ) : (Fin p → ℝ) × ℕ :=
  let r := (execute (ports Γ x) bank d.code).run
  (fun i ↦ ((d.out i).read (ports Γ x) r.1).re, r.2.toAdd)

theorem draw_program {E : Ω → Arithmetic (Vector ℝ p)}
    (hb : VectorEval (Γ ∪ Δ) E) (b : ℕ) (hlen : ∀ x, (s x).length = b)
    (hs : Covers (ports Γ) s Δ) :
    ∃ d : Draw Γ p, ∀ x,
      (d.run x (s x)).1 = (fun i : Fin p ↦ (E x).run.1[i.val]) ∧
      (d.run x (s x)).2 ≤ 12 * (E x).run.2.toAdd := by
  obtain ⟨n, hn, he⟩ := hb
  obtain ⟨P, _, hcost, hread⟩ := (compiles (ports Γ) he).realize b hlen
    ((inputs_ready Γ s).union hs)
  have ha (i : Fin p) := hread _ (Set.mem_range_self i)
  choose a ha using ha
  refine ⟨⟨P, a⟩, ?_⟩
  intro x
  refine ⟨?_, ?_⟩
  · funext i
    simpa only [Draw.run, List.append_nil, Complex.ofReal_re] using
      congrArg Complex.re (ha i x [])
  · rw [hn]
    exact (hcost x).2

/-- A program at each history. Only histories of length less than m are
used in a run of length m. The family is fixed before the input and seeds. -/
abbrev Policy (Γ : Set (Wire Ω)) (p : ℕ) :=
  ∀ t : ℕ, (Fin t → Fin p) → Draw Γ p

def Implements (s : Ω → List ℂ) (F : Policy Γ p) (m : ℕ) (K : Ω → Kernel p) : Prop :=
  ∀ t < m, ∀ h x,
    ((F t h).run x (s x)).1 = (fun i : Fin p ↦ (K x t h).run.1[i.val]) ∧
    ((F t h).run x (s x)).2 ≤ 12 * (K x t h).run.2.toAdd

theorem policy {K : Ω → Kernel p} (hK : ∀ t < m, ∀ h,
      VectorEval (Γ ∪ Δ) (fun x ↦ K x t h)) (b : ℕ)
    (hlen : ∀ x, (s x).length = b) (hs : Covers (ports Γ) s Δ) :
    ∃ F : Policy Γ p, Implements s F m K := by
  have chooseDraw (t : ℕ) (h : Fin t → Fin p) :
      ∃ d : Draw Γ p, t < m → ∀ x,
        (d.run x (s x)).1 = (fun i : Fin p ↦ (K x t h).run.1[i.val]) ∧
        (d.run x (s x)).2 ≤ 12 * (K x t h).run.2.toAdd := by
    by_cases ht : t < m
    · obtain ⟨d, hd⟩ := draw_program (hK t ht h) b hlen hs
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨⟨[], fun _ ↦ .literal 0⟩, fun hlt ↦ (ht hlt).elim⟩
  choose F hF using chooseDraw
  exact ⟨F, fun t ht h ↦ hF t h ht⟩

variable [NeZero p]

/-- A run reads exactly its prefix of independent uniform coordinates.
It carries the counter for the vector and for the actual scan, including
endpoint and padding cases. -/
def runDraws (F : Policy Γ p) (x : Ω) (bank : List ℂ) :
    (n : ℕ) → (Fin n → unitInterval) → (Fin n → Fin p) × ℕ
  | 0, _ => (Fin.elim0, 0)
  | n + 1, u =>
    let past := runDraws F x bank n (Fin.init u)
    let w := (F n past.1).run x bank
    let pick := scan p w.1 (u (Fin.last n))
    (Fin.snoc past.1 (pick.1.getD 0), past.2 + (w.2 + pick.2))

theorem Implements.run {F : Policy Γ p} {K : Ω → Kernel p}
    (h : Implements s F m K) (x : Ω) {n : ℕ} (hn : n ≤ m) (u : Fin n → unitInterval) :
    (runDraws F x (s x) n u).1 = (branch (K x) n u).1 ∧
      n ≤ (runDraws F x (s x) n u).2 ∧
      (runDraws F x (s x) n u).2 ≤ 12 * (branch (K x) n u).2 := by
  induction n with
  | zero => exact ⟨rfl, le_refl 0, le_refl 0⟩
  | succ n ih =>
    obtain ⟨he, hlow, hhigh⟩ := ih (Nat.le_of_succ_le hn) (Fin.init u)
    let past := (branch (K x) n (Fin.init u)).1
    obtain ⟨hv, hcost⟩ := h n hn past x
    have hpick := scan_pos (fun i : Fin p ↦ (K x n past).run.1[i.val]) (u (Fin.last n))
    dsimp only [past] at hv hcost hpick
    simp only [runDraws, branch, he]
    rw [hv]
    refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- A fixed preprocessing program and fixed history-indexed programs
reproduce the actual return on every seed. The real arithmetic count
includes the preprocessing once, every visited conditional vector, and
all scan operations. No nonempty transcript can cost zero. -/
theorem sampler {R : Type} {post : (Fin m → Fin p) → R}
    {E : Ω → (Fin m → unitInterval) → Arithmetic R} (h : SamplingEval Γ post E) :
    ∃ (P : Code Γ) (F : Policy Γ p), ∀ x u,
      let pre := (execute (ports Γ x) [] P).run
      let z := runDraws F x pre.1 m u
      post z.1 = (E x u).run.1 ∧
        m ≤ pre.2.toAdd + z.2 ∧ pre.2.toAdd + z.2 ≤ 12 * (E x u).run.2.toAdd := by
  obtain ⟨k, Δ, K, hb, hK, hrun⟩ := h
  obtain ⟨P, _, hpre, hs⟩ := program hb
  let s (x : Ω) := (execute (ports Γ x) [] P).run.1
  have hlen (x : Ω) : (s x).length = P.length := by
    obtain ⟨l, hl, hll⟩ := eval_append_data (ports Γ x) [] P
    rw [show s x = eval (ports Γ x) [] P from (execute_correct _ _ _).1, hl, List.nil_append, hll]
  obtain ⟨F, hF⟩ := policy hK _ hlen hs
  refine ⟨P, F, ?_⟩
  intro x u pre z
  obtain ⟨he, hlo, hhi⟩ := hF.run x le_rfl u
  have hp := (hpre x).2
  rw [hrun]
  refine ⟨congrArg post he, hlo.trans (Nat.le_add_left _ _), ?_⟩
  change (execute (ports Γ x) [] P).run.2.toAdd + (runDraws F x (s x) m u).2 ≤
    12 * (k + (branch (K x) m u).2)
  rw [Nat.mul_add]
  exact Nat.add_le_add hp hhi

end PEPSProofs.Circuit.Registers

#print axioms PEPSProofs.Circuit.Registers.quotient_run
#print axioms PEPSProofs.Circuit.Registers.divide_run
#print axioms PEPSProofs.Circuit.Registers.Op.correct
#print axioms PEPSProofs.Circuit.Registers.execute_correct
#print axioms PEPSProofs.Circuit.Registers.eval_append_data
#print axioms PEPSProofs.Circuit.Registers.Covers.retain
#print axioms PEPSProofs.Circuit.Registers.Covers.union
#print axioms PEPSProofs.Circuit.Registers.Compiles.thenKeep
#print axioms PEPSProofs.Circuit.Registers.Compiles.inputs
#print axioms PEPSProofs.Circuit.Registers.Compiles.outputs
#print axioms PEPSProofs.Circuit.Registers.Compiles.both
#print axioms PEPSProofs.Circuit.Registers.Compiles.binary
#print axioms PEPSProofs.Circuit.Registers.Compiles.constant
#print axioms PEPSProofs.Circuit.Registers.compiles
#print axioms PEPSProofs.Circuit.Registers.Compiles.realize
#print axioms PEPSProofs.Circuit.Registers.inputs_ready
#print axioms PEPSProofs.Circuit.Registers.program
#print axioms PEPSProofs.Circuit.Registers.estimator
#print axioms PEPSProofs.Circuit.Registers.draw_program
#print axioms PEPSProofs.Circuit.Registers.policy
#print axioms PEPSProofs.Circuit.Registers.Implements.run
#print axioms PEPSProofs.Circuit.Registers.sampler
