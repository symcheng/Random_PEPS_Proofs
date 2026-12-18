import Lean

/-! Generate finite certificate data for the sixteen-step return
restriction. The mathematical checker verifies the generated tables
independently of this program. -/

namespace PEPSProofs.ReadoutBorn.LongRateGenerator

private def latticeSide : Nat := 35
private def initialPosition : Nat := latticeSide * latticeSide / 2

private def move (p h : Nat) : Nat :=
  match h with
  | 0 => p + 1
  | 1 => p + latticeSide
  | 2 => p - 1
  | _ => p - latticeSide

private def nextHeading (h r : Nat) : Nat := (h + r + 3) % 4

/-- Word encoding appends the newest turn at the least significant
two bits. A leading one marks the end of the word. -/
private def appendTurn (code r : Nat) : Nat := 4 * code + r

private def terminalWords : Nat → Nat → Nat → Nat → Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, _, _, _, found => found
  | fuel + 1, p, h, code, visited, found => Id.run do
    let mut found := found
    for r in [0:3] do
      let d := nextHeading h r
      let q := move p d
      let nextCode := appendTurn code r
      if q == initialPosition then
        found := found.insert nextCode
      else if !visited.testBit q then
        found := terminalWords fuel q d nextCode (visited ||| (1 <<< q)) found
    return found

private def properPrefixes (terminal : Std.HashSet Nat) (limit : Nat) : Array Nat := Id.run do
  let mut prefixes : Std.HashSet Nat := ({} : Std.HashSet Nat).insert 1
  for w in terminal.toArray do
    let mut p := w / 4
    for _ in [0:limit] do
      if p == 0 then break
      prefixes := prefixes.insert p
      p := p / 4
  return prefixes.toArray.qsort

private def suffix (code length : Nat) : Nat :=
  let marker := 1 <<< (2 * length)
  marker + code % marker

private def returnLength (terminal : Std.HashSet Nat) (code limit : Nat) : Nat := Id.run do
  let available := code.log2 / 2
  for i in [0:limit / 2] do
    let length := limit - 2 * i
    if length ≤ available && terminal.contains (suffix code length) then
      return length
  return 0

private def suffixState (index : Std.HashMap Nat Nat) (code limit : Nat) : Nat := Id.run do
  let available := code.log2 / 2
  for i in [0:min limit available + 1] do
    let length := min limit available - i
    if let some s := index[suffix code length]? then
      return s
  return 0

private structure SuffixRows where
  next : Array Nat
  witnessLength : Array Nat

private def suffixRows (prefixes : Array Nat) (terminal : Std.HashSet Nat) (limit : Nat) : SuffixRows :=
  Id.run do
    let mut index : Std.HashMap Nat Nat := {}
    for i in [0:prefixes.size] do
      index := index.insert prefixes[i]! i
    let mut next := #[]
    let mut witnessLength := #[]
    for code in prefixes do
      for r in [0:3] do
        let extended := appendTurn code r
        let witness := returnLength terminal extended limit
        witnessLength := witnessLength.push witness
        next := next.push (if witness == 0 then suffixState index extended (limit - 1) else prefixes.size)
    return ⟨next, witnessLength⟩

private def sortedTriple (a b c : Nat) : Nat × Nat × Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

private def classTriple (n : Nat) (next classes : Array Nat) (s : Nat) : Nat × Nat × Nat :=
  let code := fun a ↦
    let t := next[3 * s + a]!
    if t < n then classes[t]! else 0
  sortedTriple (code 0) (code 1) (code 2)

private def refineClasses (n : Nat) (next classes : Array Nat) : Array Nat × Nat := Id.run do
  let mut ordinals : Std.HashMap (Nat × Nat × Nat) Nat := {}
  let mut refined := #[]
  for s in [0:n] do
    let row := classTriple n next classes s
    if let some ordinal := ordinals[row]? then
      refined := refined.push ordinal
    else
      let ordinal := ordinals.size + 1
      refined := refined.push ordinal
      ordinals := ordinals.insert row ordinal
  return (refined, ordinals.size)

private def countClasses (n : Nat) (next : Array Nat) : Array Nat × Nat := Id.run do
  let mut classes := Array.replicate n 1
  let mut count := 1
  for _ in [0:24] do
    let (refined, size) := refineClasses n next classes
    if refined == classes then return (refined, size)
    classes := refined
    count := size
  return (classes, count)

private def countRows (n count : Nat) (next classes : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut quotient := Array.replicate count (0, 0, 0)
  for s in [0:n] do
    quotient := quotient.set! (classes[s]! - 1) (classTriple n next classes s)
  return quotient

private def layerCounts (quotient : Array (Nat × Nat × Nat)) (seed : Nat) : Array Nat := Id.run do
  let mut previous := Array.replicate quotient.size 1
  let mut rows := previous
  for _ in [0:seed] do
    let lookup := fun i : Nat ↦ if i == 0 then 0 else previous[i - 1]!
    previous := quotient.map fun (a, b, c) ↦ lookup a + lookup b + lookup c
    rows := rows ++ previous
  return rows

/-- Layout consumed by the packed-table emitter.
A raw record holds the word code, counting class, and three
(next state, return length / 2) pairs. -/
structure CandidateData where
  raw : Array Nat
  quotient : Array Nat
  seedRows : Array Nat
  rootClass : Nat
  seed : Nat
  deriving Inhabited

private def packRaw (prefixes classes : Array Nat) (edges : SuffixRows) : Array Nat :=
  Array.ofFn fun i : Fin prefixes.size ↦
    let code := prefixes[i]!
    let label := classes[i]! - 1
    let edge := fun r : Nat ↦ edges.next[3 * i.val + r]! +
      ((edges.witnessLength[3 * i.val + r]! / 2) <<< 19)
    code + (label <<< 32) + (edge 0 <<< 48) + (edge 1 <<< 71) + (edge 2 <<< 94)

/-- Construct the suffix transitions, their counting projection and
the exact finite seed layers. -/
def generate (limit seed : Nat) : CandidateData := Id.run do
  let terminal := terminalWords limit initialPosition 0 1 (1 <<< initialPosition) {}
  let prefixes := properPrefixes terminal limit
  let edges := suffixRows prefixes terminal limit
  let (classes, count) := countClasses prefixes.size edges.next
  let quotient := countRows prefixes.size count edges.next classes
  let packedQuotient := quotient.map fun (a, b, c) ↦ a + (b <<< 16) + (c <<< 32)
  return ⟨packRaw prefixes classes edges, packedQuotient, layerCounts quotient seed, classes[0]! - 1, seed⟩

end PEPSProofs.ReadoutBorn.LongRateGenerator
