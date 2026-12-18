import PEPSProofs.ReadoutDeletionEightPlanCore

/-! Bookkeeping of starting blocks, ordinary sites and closed edges.
The balance keeps all powers natural for later comparison with the
support perimeter. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

structure ReadoutEightCoreTally where
  seedPairs : ℕ
  startupSingles : ℕ
  ordinarySites : ℕ
  ordinaryEdges : ℕ

def ReadoutEightCoreTally.add (x y : ReadoutEightCoreTally) : ReadoutEightCoreTally :=
  ⟨x.seedPairs + y.seedPairs, x.startupSingles + y.startupSingles,
    x.ordinarySites + y.ordinarySites, x.ordinaryEdges + y.ordinaryEdges⟩

def ReadoutEightCoreTally.startupSites (t : ReadoutEightCoreTally) : ℕ :=
  2 * t.seedPairs + t.startupSingles

def ReadoutEightCoreTally.startupFactor (t : ReadoutEightCoreTally) : ℝ≥0∞ :=
  (readoutEightStartupDimerMoment ^ (3 / 4 : ℝ)) ^ t.seedPairs *
    (readoutEightStartupSingletonMoment ^ (3 / 4 : ℝ)) ^ t.startupSingles

def ReadoutEightCoreBlock.tally {R C : Finset V} (block : ReadoutEightCoreBlock G R C) : ReadoutEightCoreTally :=
  match block with
  | .seed _ => ⟨1, 0, 0, 0⟩
  | .startup .. => ⟨0, 1, 0, 0⟩
  | .singleton _ S .. => ⟨0, 0, 1, S.card⟩
  | .dimer _ _ i j .. => ⟨0, 0, 2, i + j + 1⟩

def ReadoutEightCoreOrder.tally {R C : Finset V} (order : ReadoutEightCoreOrder G R C) : ReadoutEightCoreTally :=
  match order with
  | .done _ => ⟨0, 0, 0, 0⟩
  | .step block _ tail => block.tally.add tail.tally

private theorem startupFactor_add (x y : ReadoutEightCoreTally) :
    (x.add y).startupFactor = x.startupFactor * y.startupFactor := by
  simp only [ReadoutEightCoreTally.startupFactor, ReadoutEightCoreTally.add, pow_add]
  ac_rfl

omit [Fintype V] [DecidableRel G.Adj] in
private theorem card_dimer_sites (P : ReadoutGraphDimer G) : P.sites.card = 2 :=
  Finset.card_pair_eq_two_iff.mpr (G.ne_of_adj P.adjacent)

theorem ReadoutEightCoreBlock.tally_sites {R C : Finset V} (block : ReadoutEightCoreBlock G R C) :
    block.tally.startupSites + block.tally.ordinarySites = C.card := by
  cases block <;> simp [ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupSites, card_dimer_sites]

theorem ReadoutEightCoreOrder.tally_sites {R C : Finset V} (order : ReadoutEightCoreOrder G R C) :
    order.tally.startupSites + order.tally.ordinarySites = C.card := by
  induction order with
  | done R => simp [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.startupSites]
  | step block hAC tail ih =>
    have hB := block.tally_sites
    rw [Finset.card_union_of_disjoint hAC]
    simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, ReadoutEightCoreTally.startupSites] at *
    omega

private theorem singleton_balance (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 4) :
    ENNReal.ofReal (readoutEightSingletonTariff i) * (ENNReal.ofReal (41 / 40 : ℝ)) ^ i =
      ENNReal.ofReal (5273 / 5000 : ℝ) * (ENNReal.ofReal (41 / 40 : ℝ)) ^ 2 := by
  have hTar : 0 ≤ readoutEightSingletonTariff i := by unfold readoutEightSingletonTariff; positivity
  rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (41 / 40 : ℝ)),
    ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (41 / 40 : ℝ)),
    ← ENNReal.ofReal_mul hTar, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5273 / 5000 : ℝ))]
  congr 1
  interval_cases i <;> norm_num [readoutEightSingletonTariff]

private theorem dimer_balance (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) :
    ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) *
        (ENNReal.ofReal (41 / 40 : ℝ)) ^ (i + j + 1) =
      (ENNReal.ofReal (5273 / 5000 : ℝ)) ^ 2 * (ENNReal.ofReal (41 / 40 : ℝ)) ^ 4 := by
  have hTar : 0 ≤ (EightDimerCertificate.dimerTariff i j : ℝ) := by
    unfold EightDimerCertificate.dimerTariff
    push_cast
    positivity
  rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (41 / 40 : ℝ)),
    ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (41 / 40 : ℝ)),
    ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (5273 / 5000 : ℝ)),
    ← ENNReal.ofReal_mul hTar, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5273 / 5000 : ℝ) ^ 2)]
  congr 1
  have hi' : i ≤ 3 := hij.trans hj
  have hj' : 1 ≤ j := hi.trans hij
  interval_cases i <;> interval_cases j <;> norm_num [EightDimerCertificate.dimerTariff]

private theorem block_balance {R C : Finset V} (block : ReadoutEightCoreBlock G R C) :
    block.tariff * (ENNReal.ofReal (41 / 40 : ℝ)) ^ block.tally.ordinaryEdges =
      block.tally.startupFactor * (ENNReal.ofReal (5273 / 5000 : ℝ)) ^ block.tally.ordinarySites *
        (ENNReal.ofReal (41 / 40 : ℝ)) ^ (2 * block.tally.ordinarySites) := by
  cases block with
  | seed _ => simp [ReadoutEightCoreBlock.tariff, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupFactor]
  | startup _ _ _ _ => simp [ReadoutEightCoreBlock.tariff, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupFactor]
  | singleton v S hS hi hi' =>
    simpa [ReadoutEightCoreBlock.tariff, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupFactor]
      using singleton_balance S.card hi hi'
  | dimer P S i j hi hij hj hcL hcR hS =>
    simpa [ReadoutEightCoreBlock.tariff, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupFactor]
      using dimer_balance i j hi hij hj

/-- The product of the site tariffs in the geometric order, with
previously closed edges counted exactly as charged. -/
theorem ReadoutEightCoreOrder.tariff_balance {R C : Finset V} (order : ReadoutEightCoreOrder G R C) :
    order.tariff * (ENNReal.ofReal (41 / 40 : ℝ)) ^ order.tally.ordinaryEdges =
      order.tally.startupFactor * (ENNReal.ofReal (5273 / 5000 : ℝ)) ^ order.tally.ordinarySites *
        (ENNReal.ofReal (41 / 40 : ℝ)) ^ (2 * order.tally.ordinarySites) := by
  induction order with
  | done R =>
    simp [ReadoutEightCoreOrder.tariff, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.startupFactor]
  | step block hAC tail ih =>
    let J := ENNReal.ofReal (41 / 40 : ℝ)
    calc
      _ = (block.tariff * J ^ block.tally.ordinaryEdges) * (tail.tariff * J ^ tail.tally.ordinaryEdges) := by
        simp only [ReadoutEightCoreOrder.tariff, ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, pow_add, J]
        ac_rfl
      _ = _ := by
        unfold J
        rw [block_balance, ih]
        rw [ReadoutEightCoreOrder.tally, startupFactor_add]
        simp only [ReadoutEightCoreTally.add, mul_add, pow_add]
        ac_rfl

end PEPSProofs.ReadoutBorn
