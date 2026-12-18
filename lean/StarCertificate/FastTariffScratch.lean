import PEPSProofs.CheckerboardStarTariffs

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

structure IntegerTariff where
  weight : ℕ
  haar : ℕ
  detached : ℕ
  matrix : ℕ
  scalar : ℕ
  cross : ℕ
  signed : ℕ
  deriving DecidableEq

def integerTariff (b : Bool) (o c : ℕ) : IntegerTariff :=
  ⟨roundUp (weight b o c), roundUp (haar b o c), roundUp (detached b o c),
    roundUp (matrixPrice b o c), roundUp (scalarPrice b o c), roundUp (crossPrice b o c),
    roundUp (signedPrice b o c)⟩

private def integerRows (b : Bool) : Array IntegerTariff := if b then #[
  ⟨8778281000, 10000000000, 8333333334, 10760000000, 2100000000, 9507050016, 11640000000⟩,
  ⟨1528139000, 1621621622, 1576576577, 1727020988, 50005815, 359796040, 1915666481⟩,
  ⟨266021000, 270067517, 268817205, 272898760, 1272218, 9475652, 277937882⟩,
  ⟨46310000, 45010315, 44975585, 45088541, 34831, 260930, 45227636⟩,
  ⟨8914147000, 9459459460, 9196696697, 10074289094, 291700586, 2098810228, 11174721137⟩,
  ⟨1551792000, 1575393849, 1568100359, 1591909430, 7421271, 55274633, 1621304307⟩,
  ⟨270139000, 262560171, 262357578, 263016488, 203180, 1522087, 263827876⟩,
  ⟨9052117000, 9189797450, 9147252091, 9286138339, 43290746, 322435359, 9457608458⟩,
  ⟨1575810000, 1531600992, 1530419202, 1534262846, 1185216, 8878836, 1538995944⟩,
  ⟨9192224000, 8934339120, 8927445340, 8949866602, 6913758, 51793210, 8977476335⟩
] else #[
  ⟨7466411000, 4895104896, 4487179488, 6363636364, 623013351, 3977272728, 7233877234⟩,
  ⟨999720000, 810341502, 799086758, 845070423, 12065447, 88028170, 891697216⟩,
  ⟨152175000, 135031588, 134719015, 135973669, 316213, 2360654, 137231231⟩,
  ⟨23164000, 22505148, 22496465, 22531216, 8700, 65195, 22565979⟩,
  ⟨5831699000, 4726992090, 4661339422, 4929577465, 70381774, 513497653, 5201567089⟩,
  ⟨887687000, 787684262, 785860919, 793179734, 1844575, 13770482, 800515510⟩,
  ⟨135122000, 131280027, 131229379, 131432089, 50746, 380302, 131634877⟩,
  ⟨5178173000, 4594824861, 4584188693, 4626881779, 10760018, 80327809, 4669673806⟩,
  ⟨788209000, 765800154, 765504707, 766687182, 296019, 2218424, 767870113⟩,
  ⟨4597884000, 4467167565, 4465444121, 4472341891, 1726773, 12940805, 4479242322⟩
]

def cachedIntegerTariff (b : Bool) (o c : ℕ) : IntegerTariff :=
  if 0 < o ∧ o + c ≤ 4 then
    let index := (#[0, 0, 4, 7, 9] : Array ℕ)[o]?.getD 0 + c
    (integerRows b)[index]?.getD (integerTariff b o c)
  else integerTariff b o c

theorem cachedIntegerTariff_eq (b : Bool) (o c : ℕ) :
    cachedIntegerTariff b o c = integerTariff b o c := by
  by_cases h : 0 < o ∧ o + c ≤ 4
  · have ho : o ≤ 4 := by omega
    interval_cases o <;> have hc : c ≤ 3 := by omega
    all_goals interval_cases c <;> first | omega | (cases b <;> decide +kernel)
  · simp [cachedIntegerTariff, h]

#print axioms cachedIntegerTariff_eq

end PEPSProofs.ReadoutBorn.CheckerboardStar
